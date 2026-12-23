/-
Complex cochains and their products on small cycles.
-/
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Duality.UniversalCoefficient
import Mathlib.Analysis.Complex.Basic

/-!
# Complex cochains and their products on small cycles

For two open sets covering the space, the product of a relative primitive and a relative cocycle
does not see the choice of a cycle small for the cover, and complex cochains killed by every
rational functional are zero.

## Main results

* `FarTopology.Rank.Base.exists_finer_cycle`: a small cycle is replaced by a finer one.
* `FarTopology.Rank.Base.linearCombination_cup_eq_of_small`: the invariance.
* `FarTopology.Rank.Base.exists_coboundary_eq_complex`: relative coboundaries over `ℂ`.
-/

open Set AlgebraicTopology

noncomputable section

namespace FarTopology.Rank.Base

variable {X : Type} [TopologicalSpace X] {U V U' V' : Set X}

/-- A small cycle is, up to boundaries of small chains, a cycle small for a finer cover. -/
theorem exists_finer_cycle (hU : IsOpen U) (hV : IsOpen V) (hU' : IsOpen U') (hV' : IsOpen V')
    (hcov : U' ∪ V' = univ) (hUU : U' ⊆ U) (hVV : V' ⊆ V) {n : ℕ} {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0)
    (hzs : z ∈ singularChainsIn X U n ⊔ singularChainsIn X V n) :
    ∃ z₁ ∈ singularChainsIn X U' n ⊔ singularChainsIn X V' n,
      ∃ wU ∈ singularChainsIn X U (n + 1), ∃ wV ∈ singularChainsIn X V (n + 1),
        singularChainBoundary X (n + 1) wU + singularChainBoundary X (n + 1) wV = z - z₁ := by
  have huniv : ∀ {m : ℕ} (c : singularChain X m), c ∈ singularChainsIn X univ m := fun c =>
    (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _
  obtain ⟨e, -, cU, hcU, cV, hcV, he⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU' hV' (c := z) (hcov.symm ▸ huniv z) (by rw [hz]; exact Submodule.zero_mem _)
  refine ⟨cU + cV, Submodule.add_mem_sup hcU hcV, ?_⟩
  have hUV : U ∪ V = univ := univ_subset_iff.1 (hcov ▸ union_subset_union hUU hVV)
  obtain ⟨g, -, wU, hwU, wV, hwV, hg⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    hU hV (c := e) (hUV.symm ▸ huniv e) (by
      rw [he, show z - cU - cV = z - (cU + cV) from sub_sub _ _ _]
      exact Submodule.sub_mem _ hzs (Submodule.add_mem_sup
        (singularChainsIn_mono hUU n hcU) (singularChainsIn_mono hVV n hcV)))
  refine ⟨wU, hwU, wV, hwV, ?_⟩
  have h := singularChainBoundary_singularChainBoundary_succ (n + 1) g
  rw [hg, map_sub, map_sub, sub_sub, sub_eq_zero, he] at h
  rw [← h, sub_sub]

variable {R : Type} [CommRing R] {p q n : ℕ}

/-- A cochain which vanishes on two sets has the value zero on the sums of their chains. -/
theorem linearCombination_eq_zero_of_mem_sup {f : singularCochain X R n}
    (hU : IsVanishingOn f U) (hV : IsVanishingOn f V) {z : singularChain X n}
    (hz : z ∈ singularChainsIn X U n ⊔ singularChainsIn X V n) :
    Finsupp.linearCombination ℤ f z = 0 := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, hU.linearCombination_eq_zero ha, hV.linearCombination_eq_zero hb, add_zero]

/-- A coboundary times a cocycle has the value zero on a cycle. -/
theorem linearCombination_coboundary_cup_eq_zero {f : singularCochain X R p}
    {v : singularCochain X R q} (hv : singularCoboundary R X R q v = 0) (hn : n = p + q + 1)
    {z : singularChain X n} (hz : singularChainBoundary X n z = 0) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul R R) (p + 1) q n
      (singularCoboundary R X R p f) v) z = 0 := by
  have h := linearCombination_cochainCupAux_boundary (R := R) (LinearMap.mul R R) hn f v z
  rw [hz, map_zero, hv, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h
  exact h.symm

/-- A relative primitive times a coboundary relative to the other set has the value zero on a
small cycle. -/
theorem linearCombination_cup_coboundary_eq_zero {l : singularCochain X R p}
    (hl : IsVanishingOn (singularCoboundary R X R p l) U) {η : singularCochain X R q}
    (hη : IsVanishingOn η V) (hn : n = p + q + 1) {z : singularChain X n}
    (hz : singularChainBoundary X n z = 0)
    (hzs : z ∈ singularChainsIn X U n ⊔ singularChainsIn X V n) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul R R) p (q + 1) n l
      (singularCoboundary R X R q η)) z = 0 := by
  have h := linearCombination_cochainCupAux_boundary (R := R) (LinearMap.mul R R) hn l η z
  rw [hz, map_zero, linearCombination_eq_zero_of_mem_sup
    (IsVanishingOn.cochainCupAux_left (LinearMap.mul R R) q n η hl)
    (IsVanishingOn.cochainCupAux_right (LinearMap.mul R R) (p + 1) n _ hη) hzs, zero_add] at h
  have h' := congrArg (fun x => ((-1 : ℤ) ^ p) • x) h.symm
  simp only [smul_smul, ← pow_add, smul_zero] at h'
  rwa [← two_mul, pow_mul, neg_one_sq, one_pow, one_smul] at h'

/-- **Invariance.**  The product of a relative primitive with a relative cocycle has equal values
on two cycles which differ by boundaries of small chains. -/
theorem linearCombination_cup_eq_of_small {l : singularCochain X R p}
    (hl : IsVanishingOn (singularCoboundary R X R p l) U) {w : singularCochain X R q}
    (hw : singularCoboundary R X R q w = 0) (hwV : IsVanishingOn w V) (hn : n = p + q)
    {z z₁ : singularChain X n} {wU wV : singularChain X (n + 1)}
    (hwU : wU ∈ singularChainsIn X U (n + 1)) (hwV' : wV ∈ singularChainsIn X V (n + 1))
    (h : singularChainBoundary X (n + 1) wU + singularChainBoundary X (n + 1) wV = z - z₁) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul R R) p q n l w) z =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul R R) p q n l w) z₁ := by
  have key : ∀ {S : Set X}, (IsVanishingOn (singularCoboundary R X R p l) S ∨ IsVanishingOn w S) →
      ∀ c ∈ singularChainsIn X S (n + 1), Finsupp.linearCombination ℤ
        (cochainCupAux (LinearMap.mul R R) p q n l w) (singularChainBoundary X (n + 1) c) = 0 := by
    intro S hS c hc
    have h1 := linearCombination_cochainCupAux_boundary (R := R) (LinearMap.mul R R)
      (show n + 1 = p + q + 1 by omega) l w c
    rw [hw, map_zero, linearCombination_zero_cochain, smul_zero, add_zero] at h1
    refine h1.trans ?_
    rcases hS with hS | hS
    · exact (IsVanishingOn.cochainCupAux_left (LinearMap.mul R R) q (n + 1) w
        hS).linearCombination_eq_zero hc
    · exact (IsVanishingOn.cochainCupAux_right (LinearMap.mul R R) (p + 1) (n + 1) _
        hS).linearCombination_eq_zero hc
  have h' := congrArg (Finsupp.linearCombination ℤ
    (cochainCupAux (LinearMap.mul R R) p q n l w)) h
  rw [map_add, key (Or.inl hl) _ hwU, key (Or.inr hwV) _ hwV', add_zero, map_sub] at h'
  exact sub_eq_zero.1 h'.symm

/-- A rational cochain read in the complex numbers. -/
def complexify (φ : singularCochain X ℚ n) : singularCochain X ℂ n := fun σ => (φ σ : ℂ)

/-- The value on a chain of a cochain read in the complex numbers. -/
theorem linearCombination_complexify (φ : singularCochain X ℚ n) (c : singularChain X n) :
    Finsupp.linearCombination ℤ (complexify φ) c = (Finsupp.linearCombination ℤ φ c : ℂ) :=
  linearCombination_comp_addMonoidHom (Rat.castHom ℂ).toAddMonoidHom φ c

/-- Reading in the complex numbers commutes with the coboundary. -/
theorem singularCoboundary_complexify (φ : singularCochain X ℚ n) :
    singularCoboundary ℂ X ℂ n (complexify φ) =
      complexify (singularCoboundary ℚ X ℚ n φ) :=
  singularCoboundary_comp_addMonoidHom_ringChange ℚ ℂ (Rat.castHom ℂ).toAddMonoidHom φ

/-- Reading in the complex numbers keeps the sets of vanishing. -/
theorem isVanishingOn_complexify {φ : singularCochain X ℚ n} (h : IsVanishingOn φ U) :
    IsVanishingOn (complexify φ) U := fun σ hσ => by
  simp [complexify, h σ hσ]

/-- Reading in the complex numbers commutes with products. -/
theorem cup_complexify (φ : singularCochain X ℚ p) (ψ : singularCochain X ℚ q) :
    cochainCupAux (LinearMap.mul ℂ ℂ) p q n (complexify φ) (complexify ψ) =
      complexify (cochainCupAux (LinearMap.mul ℚ ℚ) p q n φ ψ) := by
  funext σ
  simp [complexify, cochainCupAux_apply]

/-- The rational functional `f` on the values of a complex cochain. -/
def ratPart (f : ℂ →ₗ[ℚ] ℚ) (φ : singularCochain X ℂ n) : singularCochain X ℚ n := fun σ => f (φ σ)

/-- The value on a chain of a rational part. -/
theorem linearCombination_ratPart (f : ℂ →ₗ[ℚ] ℚ) (φ : singularCochain X ℂ n)
    (c : singularChain X n) :
    Finsupp.linearCombination ℤ (ratPart f φ) c = f (Finsupp.linearCombination ℤ φ c) :=
  linearCombination_comp_addMonoidHom f.toAddMonoidHom φ c

/-- Rational parts commute with the coboundary. -/
theorem singularCoboundary_ratPart (f : ℂ →ₗ[ℚ] ℚ) (φ : singularCochain X ℂ n) :
    singularCoboundary ℚ X ℚ n (ratPart f φ) = ratPart f (singularCoboundary ℂ X ℂ n φ) :=
  singularCoboundary_comp_addMonoidHom_ringChange ℂ ℚ f.toAddMonoidHom φ

/-- A complex cochain whose value on every relative cycle is killed by every rational functional
is the coboundary of a relative cochain. -/
theorem exists_coboundary_eq_complex {φ : singularCochain X ℂ (n + 1)}
    (h : ∀ f : ℂ →ₗ[ℚ] ℚ, ∀ c, singularChainBoundary X (n + 1) c ∈ singularChainsIn X U n →
      f (Finsupp.linearCombination ℤ φ c) = 0) :
    ∃ η : singularCochain X ℂ n, IsVanishingOn η U ∧ singularCoboundary ℂ X ℂ n η = φ :=
  exists_isVanishingOn_coboundary_eq (Module.Baer.of_divisible ℂ) fun c hc =>
    (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => h f c hc

/-- Without first rational cohomology complex 1-cocycles are coboundaries. -/
theorem exists_coboundary_eq_of_cocycle [Subsingleton (singularCohomologyB ℚ X ℚ 1)]
    {ξ : singularCochain X ℂ 1} (hξ : singularCoboundary ℂ X ℂ 1 ξ = 0) :
    ∃ g : singularCochain X ℂ 0, singularCoboundary ℂ X ℂ 0 g = ξ := by
  obtain ⟨g, -, hg⟩ := exists_coboundary_eq_complex (U := ∅) (φ := ξ) fun f c hc => by
    have hc0 : singularChainBoundary X 1 c = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      exact (mem_singularChainsIn_iff _).1 hc σ hσ (stdSimplex.vertex 0)
    have hcoc : ratPart f ξ ∈ singularCocyclesB ℚ X ℚ 1 := by
      rw [singularCocyclesB, LinearMap.mem_ker, singularCoboundary_ratPart, hξ]
      funext σ
      exact map_zero f
    have hzero : (Submodule.Quotient.mk ⟨ratPart f ξ, hcoc⟩ :
        singularCohomologyB ℚ X ℚ 1) = 0 :=
      Subsingleton.elim (α := singularCohomologyB ℚ X ℚ 1) _ _
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero _).1 hzero
    change _ = ratPart f ξ at hv
    rw [← linearCombination_ratPart, ← hv, linearCombination_singularCoboundary_eq (R := ℚ), hc0,
      map_zero]
  exact ⟨g, hg⟩

end FarTopology.Rank.Base

end
