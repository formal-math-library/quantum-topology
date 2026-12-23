/-
From spans in an infinite cyclic covering to the values at a character on the quotient.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CyclicBound
import Canon.Lemmas.TopologicalTheories.CG.Piece.ClassesSignature

/-!
# Values at a character

Let `E` be an infinite cyclic covering of an invariant set `U` of a space with an action of a
finite group, let a self map `f` of `E` lie over the element `t`, and let a polynomial `F` in `f`
kill `H₁(E)` and move `H₂(E)` into the span of the translates of some cycles.  Every cycle of `U`
lifts after one factor `F`, so a closed cochain that kills the translates of these cycles has, at
each character `χ` with `F(χ t) ≠ 0`, value zero on every cycle of `U`.

## Main results

* `FarTopology.CG.exists_cycle_lift_of_comm`: lifting after a factor.
* `FarTopology.CG.sum_character_eq_zero_of_span`: the values at the character.
-/

open CategoryTheory AlgebraicTopology Polynomial CassonGordon CyclicCovering
open scoped Polynomial ComplexConjugate

noncomputable section

namespace FarTopology.CG

/-- The finitely supported chain of a chain. -/
def finiteChain (X : Type) [TopologicalSpace X] (k : ℕ) :
    (singularChainComplexB ℤ X).X k →+ singularChain X k :=
  (singularChainLinearEquivFinsupp ℤ X k).toAddEquiv.toAddMonoidHom

/-- Finitely supported chains are natural. -/
theorem singularChainPush_finiteChain {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (f : C(X, X')) (k : ℕ) (x : (singularChainComplexB ℤ X).X k) :
    singularChainPush k f (finiteChain X k x) = finiteChain X' k (chainPush f k x) :=
  LinearMap.congr_fun (lmapDomain_comp_singularChainLinearEquivFinsupp f k) x

/-- The boundary of finitely supported chains. -/
theorem singularChainBoundary_finiteChain {X : Type} [TopologicalSpace X] (k : ℕ)
    (x : (singularChainComplexB ℤ X).X (k + 1)) :
    singularChainBoundary X (k + 1) (finiteChain X (k + 1) x) =
      finiteChain X k (chainD X k x) :=
  LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp k) x

/-- A polynomial in a multiplication is the multiplication by its value. -/
theorem aeval_mulLeft_apply {R : Type*} [CommRing R] (c : R) (F : ℤ[X]) (x : R) :
    aeval (AddMonoid.End.mulLeft c) F x = aeval c F * x := by
  induction F using Polynomial.induction_on' generalizing x with
  | add P Q hP hQ =>
    rw [map_add, map_add, add_mul, ← hP, ← hQ]
    rfl
  | monomial n b =>
    have hn : ∀ (n : ℕ) (x : R), ((AddMonoid.End.mulLeft c) ^ n) x = c ^ n * x := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ, pow_succ, mul_assoc]
        exact ih (c * x)
    rw [aeval_monomial, aeval_monomial, eq_intCast, eq_intCast, ← zsmul_eq_mul, ← zsmul_eq_mul,
      smul_mul_assoc, ← hn]
    rfl

variable {E U : Type} [TopologicalSpace E] [TopologicalSpace U] [AddAction ℤ E] {ρ : E → U}
  (hρ : IsAddQuotientCoveringMap ρ ℤ)

/-- **Lifting after a factor.**  If a polynomial in a self map of the covering that commutes with
the deck transformations kills `H₁`, it moves every cycle of degree two of the base into the
image of the cycles. -/
theorem exists_cycle_lift_of_comm (f : C(E, E)) (h : C(U, U))
    (hfd : ∀ x, f ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ f x) (hfh : ∀ x, ρ (f x) = h (ρ x)) {F : ℤ[X]}
    (hF : ∀ x, aeval (shiftHom f 1) F x = 0) (z : (singularChainComplexB ℤ U).X 2)
    (hz : chainD U 1 z = 0) :
    ∃ u, chainD E 1 u = 0 ∧ chainPush (proj hρ) 2 u = aeval (chainShift h 2) F z := by
  have hpush : ∀ k x, chainPush (proj hρ) k (chainShift f k x) =
      chainShift h k (chainPush (proj hρ) k x) := fun k x => by
    show chainPush _ k (chainPush f k x) = chainPush h k (chainPush _ k x)
    rw [← chainPush_comp, ← chainPush_comp]
    congr 2
    ext y
    exact hfh y
  have hdeck : ∀ k x, chainPush (deck hρ 1) k (chainShift f k x) =
      chainShift f k (chainPush (deck hρ 1) k x) := fun k x => by
    show chainPush _ k (chainPush f k x) = chainPush f k (chainPush _ k x)
    rw [← chainPush_comp, ← chainPush_comp]
    congr 2
    ext y
    exact (hfd y).symm
  obtain ⟨u, hu⟩ := surjective_singularChainMap_proj hρ 2 z
  obtain ⟨x, hx⟩ := exists_eq_deck_sub_of_singularChainMap_proj_eq_zero hρ 1 (chainD E 1 u) (by
    show chainPush (proj hρ) 1 (chainD E 1 u) = 0
    rw [chainPush_chainD, show chainPush (proj hρ) 2 u = _ from hu, hz])
  have hx0 : chainD E 0 x = 0 := eq_zero_of_singularChainMap_deck_eq hρ _ _ (by
    have h := congrArg (chainD E 0) hx
    rw [chainD_chainD, map_sub] at h
    exact (chainPush_chainD (deck hρ 1) 0 x).trans (sub_eq_zero.1 h.symm))
  have hFx : aeval (chainShift f 1) F x ∈ (chainD E 0).ker := by
    rw [AddMonoidHom.mem_ker, chainD_aeval, hx0, map_zero]
  obtain ⟨w, hw⟩ := exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, hFx⟩)
    ((classHom_aeval f F 0 ⟨x, hx0⟩ hFx).trans (hF _))
  refine ⟨aeval (chainShift f 2) F u - (chainPush (deck hρ 1) 2 w - w), ?_, ?_⟩
  · rw [map_sub, map_sub, chainD_aeval, ← chainPush_chainD, hw,
      show chainD E 1 u = chainPush (deck hρ 1) 1 x - x from hx, map_sub,
      map_aeval_apply (chainPush (deck hρ 1) 1) (hdeck 1) F x]
    exact sub_self _
  · rw [map_sub, map_sub, map_aeval_apply _ (hpush 2), show chainPush (proj hρ) 2 u = z from hu,
      show chainPush (proj hρ) 2 (chainPush (deck hρ 1) 2 w) = chainPush (proj hρ) 2 w from
        singularChainMap_proj_deck hρ 2 w, sub_self, sub_zero]

variable {Y : Type} [TopologicalSpace Y] {G : Type} [CommGroup G] [Fintype G] [MulAction G Y]
  [ContinuousConstSMul G Y] {A : Set Y}

/-- **The values at a character.**  If a polynomial `F` kills `H₁` of the covering of an invariant
set and moves `H₂` into the span of translates of cycles lying over translates, then at every
character `χ` with `F (χ t) ≠ 0` a closed cochain which kills the translates of the cycles has
value zero on every cycle of the set. -/
theorem sum_character_eq_zero_of_span {σ : E → ↥A} (hσ : IsAddQuotientCoveringMap σ ℤ)
    (hinv : ∀ g : G, ∀ x ∈ A, g • x ∈ A) (f : C(E, E))
    (hfd : ∀ x, f ((1 : ℤ) +ᵥ x) = (1 : ℤ) +ᵥ f x) {t : G}
    (hft : ∀ x, (σ (f x) : Y) = t • (σ x : Y)) {κ J : Type*} (z : κ → (chainD E 1).ker)
    (m : J → C(E, E)) (v : J → κ) (γ : J → G) (hm : ∀ j x, (σ (m j x) : Y) = γ j • (σ x : Y))
    {F : ℤ[X]} (hF₁ : ∀ x, aeval (shiftHom f 1) F x = 0)
    (hF₂ : ∀ x, aeval (shiftHom f 2) F x ∈ AddSubgroup.closure (Set.range fun j =>
      classHom E 1 ⟨_, chainPush_mem_ker (m j) (z (v j)).2⟩))
    (χ : G →* Circle) (hχ : aeval (χ t : ℂ) F ≠ 0) (a : singularCochain Y ℝ 2)
    (ha : IsVanishingOn (singularCoboundary ℝ Y ℝ 2 a) A)
    (hvan : ∀ l g, Finsupp.linearCombination ℤ a (translate (G := G) g 2 (singularChainPush 2
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥A, Y)).comp (proj hσ))
        (finiteChain E 2 (z l).1))) = 0)
    (c : singularChain Y 2) (hcA : c ∈ singularChainsIn Y A 2)
    (hc : singularChainBoundary Y 2 c = 0) :
    ∑ g, (χ g : ℂ).re * Finsupp.linearCombination ℤ a (translate g 2 c) = 0 := by
  classical
  set ι : C(↥A, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the translation by `t` on the set
  let h : C(↥A, ↥A) := ⟨fun y => ⟨t • (y : Y), hinv t y y.2⟩,
    ((continuous_const_smul t).comp continuous_subtype_val).subtype_mk _⟩
  let T : ∀ k, (singularChainComplexB ℤ ↥A).X k →+ singularChain Y k := fun k =>
    (singularChainPush k ι).toAddMonoidHom.comp (finiteChain ↥A k)
  let val : G → singularChain Y 2 →+ ℂ := fun g =>
    (AddMonoidHom.mulLeft (χ g : ℂ)).comp ((algebraMap ℝ ℂ).toAddMonoidHom.comp
      ((Finsupp.linearCombination ℤ a).toAddMonoidHom.comp (translate g 2).toAddMonoidHom))
  let Φ : (singularChainComplexB ℤ ↥A).X 2 →+ ℂ := (∑ g, val g).comp (T 2)
  have hΦ : ∀ x, Φ x = ∑ g, (χ g : ℂ) *
      (Finsupp.linearCombination ℤ a (translate g 2 (T 2 x)) : ℝ) := fun x => by
    show (∑ g, val g) (T 2 x) = _
    rw [AddMonoidHom.finsetSum_apply]
    rfl
  have hTpush : ∀ (k : ℕ) (g : C(E, ↥A)) x,
      T k (chainPush g k x) = singularChainPush k (ι.comp g) (finiteChain E k x) := fun k g x => by
    show singularChainPush k ι (finiteChain ↥A k (chainPush g k x)) = _
    rw [← singularChainPush_finiteChain, ← singularChainPush_comp]
  have hTA : ∀ k x, T k x ∈ singularChainsIn Y A k := fun k x => by
    rw [singularChainsIn_eq_range_singularChainPush]
    exact ⟨finiteChain ↥A k x, rfl⟩
  have htr : ∀ (g g' : G) (w : singularChain Y 2),
      translate g 2 (translate g' 2 w) = translate (g * g') 2 w := fun g g' w => by
    rw [← singularChainPush_comp]
    congr 2
    ext y
    exact (mul_smul g g' y).symm
  have hbd : ∀ w, Φ (chainD ↥A 2 w) = 0 := fun w => by
    rw [hΦ]
    refine Finset.sum_eq_zero fun g _ => ?_
    have hin : translate g 3 (T 3 w) ∈ singularChainsIn Y A 3 := by
      let hg : C(↥A, ↥A) := ⟨fun y => ⟨g • (y : Y), hinv g y y.2⟩,
        ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
      rw [show translate g 3 (T 3 w) = singularChainPush 3 (ι.comp hg) (finiteChain ↥A 3 w) from
        (singularChainPush_comp 3 _ ι _).symm]
      rw [singularChainPush_comp, singularChainPush_finiteChain]
      exact hTA 3 _
    have he : translate g 2 (T 2 (chainD ↥A 2 w)) =
        singularChainBoundary Y 3 (translate g 3 (T 3 w)) := by
      rw [singularChainBoundary_singularChainPush]
      congr 1
      show singularChainPush 2 ι (finiteChain ↥A 2 (chainD ↥A 2 w)) =
        singularChainBoundary Y 3 (singularChainPush 3 ι (finiteChain ↥A 3 w))
      rw [singularChainBoundary_singularChainPush, singularChainBoundary_finiteChain]
    rw [he, ← linearCombination_singularCoboundary_eq (R := ℝ), ha.linearCombination_eq_zero hin]
    simp
  have hh : ∀ x, Φ (chainShift h 2 x) = (χ t : ℂ)⁻¹ * Φ x := fun x => by
    have hT : T 2 (chainPush h 2 x) = translate t 2 (T 2 x) := by
      show singularChainPush 2 ι (finiteChain ↥A 2 (chainPush h 2 x)) =
        singularChainPush 2 _ (singularChainPush 2 ι (finiteChain ↥A 2 x))
      rw [← singularChainPush_finiteChain, ← singularChainPush_comp, ← singularChainPush_comp]
      rfl
    show Φ (chainPush h 2 x) = _
    rw [hΦ, hΦ, hT, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun g => ?_
    rw [htr, Equiv.coe_mulRight, map_mul, Circle.coe_mul]
    field_simp [Circle.coe_ne_zero]
  have hgen : ∀ j, Φ (chainPush (proj hσ) 2 (chainPush (m j) 2 (z (v j)).1)) = 0 := fun j => by
    rw [hΦ]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [← chainPush_comp, hTpush, show ι.comp ((proj hσ).comp (m j)) =
      ((Homeomorph.smul (γ j) : Y ≃ₜ Y) : C(Y, Y)).comp (ι.comp (proj hσ)) from
        ContinuousMap.ext (hm j), singularChainPush_comp]
    show (χ g : ℂ) * ((Finsupp.linearCombination ℤ a
      (translate g 2 (translate (γ j) 2 _)) : ℝ) : ℂ) = 0
    rw [htr, hvan (v j)]
    simp
  -- the cycle as a chain of the set
  rw [singularChainsIn_eq_range_singularChainPush] at hcA
  obtain ⟨c₁, rfl⟩ := hcA
  obtain ⟨c₀, rfl⟩ : ∃ c₀, finiteChain ↥A 2 c₀ = c₁ :=
    (singularChainLinearEquivFinsupp ℤ ↥A 2).surjective c₁
  have hc₀ : chainD ↥A 1 c₀ = 0 := by
    have h1 : singularChainPush 1 ι (finiteChain ↥A 1 (chainD ↥A 1 c₀)) = 0 := by
      rw [← singularChainBoundary_finiteChain]
      exact (singularChainBoundary_singularChainPush 2 ι _).symm.trans hc
    refine (singularChainLinearEquivFinsupp ℤ ↥A 1).map_eq_zero_iff.1
      ((singularChainPush_injective 1 (f := ι) Subtype.val_injective) ?_)
    rw [map_zero]
    exact h1
  obtain ⟨u, hu, hu'⟩ := exists_cycle_lift_of_comm hσ f h hfd (fun x => Subtype.ext (hft x)) hF₁
    c₀ hc₀
  have hFu : aeval (chainShift f 2) F u ∈ (chainD E 1).ker := by
    rw [AddMonoidHom.mem_ker, chainD_aeval, hu, map_zero]
  have hmem := hF₂ (classHom E 1 ⟨u, hu⟩)
  rw [← classHom_aeval f F 1 ⟨u, hu⟩ hFu, show (Set.range fun j =>
      classHom E 1 ⟨_, chainPush_mem_ker (m j) (z (v j)).2⟩) = classHom E 1 '' Set.range fun j =>
        (⟨_, chainPush_mem_ker (m j) (z (v j)).2⟩ : (chainD E 1).ker) from Set.range_comp _ _,
    ← AddMonoidHom.map_closure] at hmem
  obtain ⟨s, hs, hsu⟩ := hmem
  obtain ⟨e, he⟩ := exists_chainD_eq_of_classHom_eq_zero (c := ⟨_, hFu⟩ - s)
    (by rw [map_sub, hsu, sub_self])
  have hs0 : Φ (chainPush (proj hσ) 2 s.1) = 0 := by
    clear he hsu
    induction hs using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hgen j
    | zero => rw [AddSubgroup.coe_zero, map_zero, map_zero]
    | add x y _ _ hx hy => rw [AddSubgroup.coe_add, map_add, map_add, hx, hy, add_zero]
    | neg x _ hx => rw [AddSubgroup.coe_neg, map_neg, map_neg, hx, neg_zero]
  have hfin : Φ (aeval (chainShift h 2) F (aeval (chainShift h 2) F c₀)) = 0 := by
    have hpush : ∀ x, chainPush (proj hσ) 2 (chainShift f 2 x) =
        chainShift h 2 (chainPush (proj hσ) 2 x) := fun x => by
      show chainPush _ 2 (chainPush f 2 x) = chainPush h 2 (chainPush _ 2 x)
      rw [← chainPush_comp, ← chainPush_comp]
      congr 2
      ext y
      exact hft y
    rw [← hu', ← map_aeval_apply _ hpush F u, ← sub_add_cancel (aeval (chainShift f 2) F u) s.1,
      show aeval (chainShift f 2) F u - s.1 = chainD E 2 e from he.symm, map_add, map_add,
      chainPush_chainD, hbd, zero_add, hs0]
  rw [map_aeval_apply Φ (t := AddMonoid.End.mulLeft (χ t : ℂ)⁻¹) hh,
    map_aeval_apply Φ (t := AddMonoid.End.mulLeft (χ t : ℂ)⁻¹) hh,
    aeval_mulLeft_apply, aeval_mulLeft_apply] at hfin
  have hne : aeval ((χ t : ℂ)⁻¹) F ≠ 0 := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    intro h0
    refine hχ ((map_eq_zero (starRingEnd ℂ)).1 ?_)
    rw [← h0, aeval_def, aeval_def, hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hzero : Φ c₀ = 0 :=
    (mul_eq_zero.1 ((mul_eq_zero.1 hfin).resolve_left hne)).resolve_left hne
  have hre := congrArg Complex.re (hzero ▸ (hΦ c₀).symm)
  rw [Complex.re_sum, Complex.zero_re] at hre
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) hre
  rw [Complex.re_mul_ofReal]
  rfl

end FarTopology.CG

end
