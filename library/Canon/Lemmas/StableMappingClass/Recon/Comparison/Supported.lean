/-
Classes with compact support in an open set on which a cycle gives duality.
-/
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ComplexDuality
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Supported classes and duality

Let the pairing with a cycle `z` represent the rational functionals on the cohomology with
compact support of an open set `W`.  A complex combination `y` of simplices which kills the
coboundaries with compact support is then the pairing with a complex cocycle of degree `0` on
`W`: expand the coefficients of `y` in a basis of `ℂ` over `ℚ`.  Under duality an integral cycle
of the subspace `W` has a dual class with compact support, tested by the complex cocycles of the
subspace.  The cup product of a relative cocycle with a cocycle commutes up to a relative
coboundary.

## Main results

* `StableMappingClass.Moduli.RepresentsFunctionalsOn.exists_cocycle_eq`: top functionals.
* `StableMappingClass.Moduli.IsCycleDualityOn.exists_dual_subspace`: duals of cycles of `W`.
* `StableMappingClass.Moduli.IsCycleDualityOn.linearCombination_eq_zero_of_lt`: no homology
  above the degree of the cycle.
* `StableMappingClass.cochainCupAux_sub_mem_relativeCoboundaries_of_left`: graded commutativity.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set

universe u v w

noncomputable section

namespace StableMappingClass

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {S : Set X}
  {A : Type v} [AddCommGroup A] [Module R A] {B : Type v} [AddCommGroup B] [Module R B]
  {C : Type v} [AddCommGroup C] [Module R C]

/-- A cocycle is a relative cocycle of the pair with the empty subset. -/
theorem mem_relativeCocycles_empty {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ singularCocyclesB R X A n) : φ ∈ relativeCocycles R X A ∅ n :=
  ⟨mem_relativeCochains_iff_forall.2 fun _ hs => (hs (Classical.arbitrary _)).elim, hφ⟩

/-- **The cup product of a relative cocycle and a cocycle is commutative up to sign and a
relative coboundary.** -/
theorem cochainCupAux_sub_mem_relativeCoboundaries_of_left (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    {φ : singularCochain X A p} (hφ : φ ∈ relativeCocycles R X A S p)
    {ψ : singularCochain X B q} (hψ : ψ ∈ singularCocyclesB R X B q) :
    cochainCupAux m p q (p + q) φ ψ - (-1 : ℤ) ^ (p * q) • cochainCupAux m.flip q p (p + q) ψ φ ∈
      relativeCoboundaries R X C S (p + q) := by
  have hψ₀ := mem_relativeCocycles_empty hψ
  have key : ∀ {k l : ℕ} {a : singularCochain X B k} {b : singularCochain X A l} (N : ℕ),
      N = k + l →
      (a ∈ relativeCoboundaries R X B ∅ k ∧ b ∈ relativeCocycles R X A S l ∨
        a ∈ relativeCocycles R X B ∅ k ∧ b ∈ relativeCoboundaries R X A S l) →
      cochainCupAux m.flip k l N a b ∈ relativeCoboundaries R X C S N := by
    rintro k l a b N rfl (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left m.flip ha hb
      exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩
    · obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_right m.flip ha hb
      exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩
  have hχ : cochainCupAux m p q (p + q) φ ψ ∈ relativeCocycles R X C S (p + q) :=
    ⟨cochainCup_mem_relativeCochains_left m q hφ.1 ψ,
      cochainCup_mem_singularCocycles m hφ.2 hψ⟩
  have h1 := reversal_sub_mem_relativeCoboundaries hχ
  rw [reversal_cochainCupAux] at h1
  have h2 := Submodule.add_mem _
    (key (p + q) (Nat.add_comm p q) (Or.inr ⟨reversal_mem_relativeCocycles hψ₀,
      reversal_sub_mem_relativeCoboundaries hφ⟩))
    (key (p + q) (Nat.add_comm p q) (Or.inl ⟨reversal_sub_mem_relativeCoboundaries hψ₀, hφ⟩))
  convert Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ ((-1 : ℤ) ^ (p * q)) h2) h1
    using 1
  rw [map_sub, map_sub, LinearMap.sub_apply, smul_add, smul_sub, smul_sub]
  abel

end StableMappingClass

namespace StableMappingClass.Moduli

section TopFunctional

variable {X : Type u} [TopologicalSpace X] [T2Space X] {n : ℕ} {z : singularChain X n} {W : Set X}

/-- **Top functionals.**  A complex combination of simplices of degree `n` which kills the
coboundaries with compact support in `W` is, on the complex cocycles with compact support in
`W`, the pairing with a complex cocycle of degree `0` on `W`. -/
theorem RepresentsFunctionalsOn.exists_cocycle_eq (h : RepresentsFunctionalsOn z W)
    (hz : singularChainBoundary X n z = 0) (hW : IsOpen W)
    {y : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ}
    (hy : ∀ η ∈ compactSupportCoboundaries W n,
      Finsupp.linearCombination ℂ (fun σ => (η σ : ℂ)) y = 0) :
    ∃ Ψ : singularCochain X ℂ 0, IsVanishingOn (singularCoboundary ℂ X ℂ 0 Ψ) W ∧
      ∀ (u : singularCochain X ℂ n) (K : Set X) (c : singularChain X n),
        singularCoboundary ℂ X ℂ n u = 0 → IsCompact K → K ⊆ W → IsVanishingOn u Kᶜ →
        c ∈ singularChainsIn X W n → HomologousRel Kᶜ z c →
          Finsupp.linearCombination ℂ u y =
            Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 0 n n Ψ u) c := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  let I := y.support.biUnion fun σ => (b.repr (y σ)).support
  -- the coordinates of `y` are rational functionals which kill the coboundaries
  let F : singularCochain X ℚ n →ₗ[ℚ] ℂ := ∑ σ ∈ y.support, (LinearMap.proj σ).smulRight (y σ)
  have hF : ∀ η : singularCochain X ℚ n,
      F η = Finsupp.linearCombination ℂ (fun σ => (η σ : ℂ)) y := fun η => by
    simp only [F, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      Finsupp.linearCombination_apply, Finsupp.sum, Rat.smul_def, smul_eq_mul, mul_comm]
  have hψ : ∀ i, ∃ ψ ∈ cocyclesOn W 0, ∀ φ ∈ compactSupportCocycles W n,
      cyclePairing z W ψ φ = b.coord i (F φ) := fun i =>
    h (zero_add n) (b.coord i ∘ₗ F) fun η hη => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hF, hy η hη, map_zero]
  choose ψ hψW hψ using hψ
  refine ⟨fun τ => ∑ i ∈ I, b i * (ψ i τ : ℂ), fun σ hσ => ?_,
    fun u K c hu hK hKW huK hc hcK => ?_⟩
  · have h0 : ∀ i, ∑ j : Fin 2, (-1 : ℤ) ^ (j : ℕ) • (ψ i
        ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) : ℂ) = 0 := fun i => by
      have h1 := congrArg (fun r : ℚ => (r : ℂ)) (mem_cocyclesOn.1 (hψW i) σ hσ)
      simp only [singularCoboundary_apply_eq_sum, zsmul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Rat.cast_intCast, Rat.cast_zero] at h1
      simpa only [zsmul_eq_mul] using h1
    simp only [singularCoboundary_apply_eq_sum, Finset.smul_sum, ← mul_smul_comm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero]
  -- expand both sides along the basis
  have hexp : ∀ σ ∈ y.support, y σ = ∑ i ∈ I, (b.repr (y σ) i : ℂ) * b i := fun σ hσ => by
    conv_lhs => rw [← b.linearCombination_repr (y σ), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun σ => (b.repr (y σ)).support) hσ) _
      fun i _ => zero_smul ℚ (b i)]
    exact Finset.sum_congr rfl fun i _ => Rat.smul_def _ _
  have hcup : cochainCupAux (LinearMap.mul ℂ ℂ) 0 n n (fun τ => ∑ i ∈ I, b i * (ψ i τ : ℂ)) u =
      ∑ i ∈ I, b i • cochainCupAux (LinearMap.mul ℂ ℂ) 0 n n (fun τ => (ψ i τ : ℂ)) u := by
    funext σ
    simp only [Finset.sum_apply, Pi.smul_apply, cochainCupAux, LinearMap.mk₂_apply,
      LinearMap.mul_apply', Finset.sum_mul, smul_eq_mul, mul_assoc]
  have key : ∀ i, ∑ σ ∈ y.support, (b.repr (y σ) i : ℂ) * u σ = Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul ℂ ℂ) 0 n n (fun τ => (ψ i τ : ℂ)) u) c := fun i => by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_)
    have hfu : f ∘ u ∈ compactSupportCocycles W n := mem_compactSupportCocycles.2
      ⟨⟨K, hK, hKW, fun σ hσ => by rw [Function.comp_apply, huK σ hσ, map_zero]⟩, by
        rw [singularCoboundary_comp_linearMap, hu]
        exact funext fun _ => map_zero f⟩
    rw [map_sub, sub_eq_zero, ← linearCombination_comp_linearMap, comp_cochainCupAux_cast_left,
      ← cyclePairing_eq hz hW (zero_add n) (hψW i) (mem_compactSupportCocycles.1 hfu).2 hK hKW
        (fun σ hσ => by rw [Function.comp_apply, huK σ hσ, map_zero]) hc hcK, hψ i _ hfu]
    simp only [F, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, map_sum,
      map_smul, Module.Basis.coord_apply, ← Rat.smul_def, Function.comp_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
  calc Finsupp.linearCombination ℂ u y
      = ∑ σ ∈ y.support, ∑ i ∈ I, b i * ((b.repr (y σ) i : ℂ) * u σ) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        rw [smul_eq_mul]
        conv_lhs => rw [hexp σ hσ]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ I, b i * ∑ σ ∈ y.support, (b.repr (y σ) i : ℂ) * u σ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = _ := by
        rw [hcup, Finsupp.linearCombination_apply, Finsupp.sum]
        simp only [key, Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum,
          Finset.sum_apply, Pi.smul_apply, Finset.smul_sum, smul_eq_mul, mul_smul_comm]
        exact Finset.sum_comm

end TopFunctional

section Subspace

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ} {z : singularChain X n} {W : Set X}
  (hz : singularChainBoundary X n z = 0) (hW : IsOpen W) (h : IsCycleDualityOn z W) {l : ℕ}
  {w : singularChain W l} (hw : singularChainBoundary W l w = 0)

omit [T2Space X] in
/-- The extension by zero of a cocycle of the subspace is a cocycle on the subset. -/
theorem extendByZero_mem_cocyclesOn {γ : singularCochain W ℚ l}
    (hγ : singularCoboundary ℚ W ℚ l γ = 0) :
    (extendByZero W γ : singularCochain X ℚ l) ∈ cocyclesOn W l := by
  refine mem_cocyclesOn.2 ((isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_)
  have h1 := congrFun
    (singularCochainMap_singularCoboundary ℚ ℚ l (subsetInclusion W) (extendByZero W γ)) τ
  rw [show singularCochainMap ℚ ℚ l (subsetInclusion W) (extendByZero W γ) = γ from
    funext (extendByZero_singularSimplexMap γ), hγ] at h1
  exact h1

include hz hW h hw

/-- **The dual class with compact support of a cycle of an open subspace**, tested by the complex
cocycles of the subspace. -/
theorem IsCycleDualityOn.exists_dual_subspace {q : ℕ} (hlq : l + q = n) :
    ∃ φ ∈ compactSupportCocycles W q, ∀ K : Set X, IsCompact K → K ⊆ W → IsVanishingOn φ Kᶜ →
      ∀ c : singularChain W n,
        HomologousRel Kᶜ z (singularChainPush n (subsetInclusion W) c) →
        ∀ γ : singularCochain W ℂ l, singularCoboundary ℂ W ℂ l γ = 0 →
          Finsupp.linearCombination ℤ γ w =
            Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) l q n γ
              (singularCochainMap ℂ ℂ q (subsetInclusion W) fun σ => (φ σ : ℂ))) c := by
  obtain ⟨φ, hφ, hdual⟩ := h.exists_compactSupport_dual hz hW hlq
    (singularChainPush_mem_singularChainsIn_of_forall l (subsetInclusion W) (fun v => v.2) w)
    (by rw [singularChainBoundary_singularChainPush, hw, map_zero])
  refine ⟨φ, hφ, fun K hK hKW hφK c hc γ hγ => ?_⟩
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_)
  have hfγ : singularCoboundary ℚ W ℚ l (f ∘ γ) = 0 := by
    rw [singularCoboundary_comp_linearMap, hγ]
    exact funext fun _ => map_zero f
  have hext : singularCochainMap ℚ ℚ l (subsetInclusion W) (extendByZero W (f ∘ γ)) = f ∘ γ :=
    funext (extendByZero_singularSimplexMap _)
  have h1 := hdual _ (extendByZero_mem_cocyclesOn hfγ)
  rw [cyclePairing_eq hz hW hlq (extendByZero_mem_cocyclesOn hfγ)
      (mem_compactSupportCocycles.1 hφ).2 hK hKW hφK
      (singularChainPush_mem_singularChainsIn_of_forall n (subsetInclusion W) (fun v => v.2) c) hc,
    linearCombination_singularChainPush, linearCombination_singularChainPush] at h1
  subst hlq
  change Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ (l + q) (subsetInclusion W)
    (cochainCup (LinearMap.mul ℚ ℚ) l q (extendByZero W (f ∘ γ)) φ)) c =
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ l (subsetInclusion W)
        (extendByZero W (f ∘ γ))) w at h1
  rw [singularCochainMap_cochainCup, hext] at h1
  rw [map_sub, sub_eq_zero, ← linearCombination_comp_linearMap,
    ← linearCombination_comp_linearMap, ← h1]
  exact congrArg (fun g => Finsupp.linearCombination ℤ g c) (comp_cochainCupAux_cast_right f γ
    (singularCochainMap ℚ ℚ q (subsetInclusion W) φ)).symm

omit [T2Space X] hz hW in
/-- Above the degree of the cycle every complex cocycle of the subspace vanishes on cycles. -/
theorem IsCycleDualityOn.linearCombination_eq_zero_of_lt (hnl : n < l)
    {γ : singularCochain W ℂ l} (hγ : singularCoboundary ℂ W ℂ l γ = 0) :
    Finsupp.linearCombination ℤ γ w = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => ?_
  have hfγ : singularCoboundary ℚ W ℚ l (f ∘ γ) = 0 := by
    rw [singularCoboundary_comp_linearMap, hγ]
    exact funext fun _ => map_zero f
  have h1 := linearCombination_eq_zero_of_mem_coboundariesOn
    (h.mem_coboundariesOn (extendByZero_mem_cocyclesOn hfγ) fun q hq => absurd hq (by omega))
    (singularChainPush_mem_singularChainsIn_of_forall l (subsetInclusion W) (fun v => v.2) w)
    (by rw [singularChainBoundary_singularChainPush, hw, map_zero])
  rw [linearCombination_singularChainPush,
    show extendByZero W (f ∘ γ) ∘ singularSimplexMap l (subsetInclusion W) = f ∘ γ from
      funext (extendByZero_singularSimplexMap _)] at h1
  rwa [← linearCombination_comp_linearMap]

end Subspace

end StableMappingClass.Moduli
