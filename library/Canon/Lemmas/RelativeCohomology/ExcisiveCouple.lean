/-
Singular cochains and excisive couples.
-/
import Canon.AlgebraicTopology.RelativeCupProduct
import Canon.Lemmas.SingularHomology.ExcisiveCouple

/-!
# Cochains vanishing on the two sets of an excisive couple

Let `{S, T}` be an excisive couple of subsets of a space `X`.  The cochains of `X` that vanish on
`S` and on `T` and the cochains that vanish on `S ∪ T` have the same cohomology; in terms of
cochains:

* `AlgebraicTopology.isVanishingOn_union_zero`: a `0`-cochain that vanishes on `S` and on `T`
  vanishes on `S ∪ T`, for all subsets `S` and `T`;
* `AlgebraicTopology.exists_isVanishingOn_sub_coboundary_union_of_isExcisiveCouple`: a cochain of
  positive degree that vanishes on `S` and on `T` and whose coboundary vanishes on `S ∪ T` is, up
  to a cochain vanishing on `S ∪ T`, the coboundary of a cochain vanishing on `S` and on `T`;
* `AlgebraicTopology.triadCohomology.bijective_ofUnion_of_isExcisiveCouple`: the inclusion of the
  cochains vanishing on `S ∪ T` induces a bijection in cohomology.
-/

open CategoryTheory Simplicial Opposite

universe u v w

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {R : Type w} [CommRing R] {A : Type v}
  [AddCommGroup A] [Module R A] {S T : Set X}

/-- A `0`-cochain that vanishes on `S` and on `T` vanishes on `S ∪ T`: a `0`-simplex is a
point. -/
theorem isVanishingOn_union_zero {φ : singularCochain X A 0} (hS : IsVanishingOn φ S)
    (hT : IsVanishingOn φ T) : IsVanishingOn φ (S ∪ T) := by
  intro σ hσ
  have hone : ∀ s t : stdSimplex ℝ (Fin 1), s = t := fun s t => Subsingleton.elim s t
  rcases hσ (stdSimplex.vertex 0) with h | h
  · exact hS σ fun s => hone _ s ▸ h
  · exact hT σ fun s => hone _ s ▸ h

/-- A simplex of `X` that lies in `S`, as a simplex of the subspace `S ∪ T`, is a chain of `S`. -/
theorem single_restrictSimplex_mem_sumChains_left {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (hσ : ∀ t, SingularSimplex.toMap σ t ∈ S)
    (h : ∀ t, SingularSimplex.toMap σ t ∈ S ∪ T) :
    Finsupp.single (restrictSimplex σ h) 1 ∈ sumChains S T k := by
  refine Submodule.mem_sup_left ⟨Finsupp.single (restrictSimplex σ hσ) 1, ?_⟩
  exact Finsupp.mapDomain_single

/-- A simplex of `X` that lies in `T`, as a simplex of the subspace `S ∪ T`, is a chain of `T`. -/
theorem single_restrictSimplex_mem_sumChains_right {k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (hσ : ∀ t, SingularSimplex.toMap σ t ∈ T)
    (h : ∀ t, SingularSimplex.toMap σ t ∈ S ∪ T) :
    Finsupp.single (restrictSimplex σ h) 1 ∈ sumChains S T k := by
  refine Submodule.mem_sup_right ⟨Finsupp.single (restrictSimplex σ hσ) 1, ?_⟩
  exact Finsupp.mapDomain_single

/-- The restriction to `S ∪ T` of a cochain that vanishes on `S` and on `T` takes the value zero on
the sums of a chain of `S` and a chain of `T`. -/
theorem linearCombination_eq_zero_of_mem_sumChains {k : ℕ} {φ : singularCochain X A k}
    (hS : IsVanishingOn φ S) (hT : IsVanishingOn φ T) {c : singularChain ↥(S ∪ T) k}
    (hc : c ∈ sumChains S T k) :
    Finsupp.linearCombination ℤ (singularCochainMap R A k (subsetInclusion (S ∪ T)) φ) c = 0 := by
  obtain ⟨_, ⟨a₁, rfl⟩, _, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain]
  have h1 : (singularCochainMap R A k (subsetInclusion (S ∪ T)) φ) ∘
      (TopCat.toSSet.map (TopCat.subsetInclusion (s := S) (t := S ∪ T)
        Set.subset_union_left)).app (op ⦋k⦌) = 0 :=
    funext fun τ => hS _ fun t => (SingularSimplex.toMap τ t).2
  have h2 : (singularCochainMap R A k (subsetInclusion (S ∪ T)) φ) ∘
      (TopCat.toSSet.map (TopCat.subsetInclusion (s := T) (t := S ∪ T)
        Set.subset_union_right)).app (op ⦋k⦌) = 0 :=
    funext fun τ => hT _ fun t => (SingularSimplex.toMap τ t).2
  rw [h1, h2]
  simp

/-- **Cochains of an excisive couple.**  Let `{S, T}` be an excisive couple.  A cochain `φ` of
positive degree that vanishes on `S` and on `T` and whose coboundary vanishes on `S ∪ T` differs
from the coboundary of a cochain vanishing on `S` and on `T` by a cochain vanishing on `S ∪ T`. -/
theorem exists_isVanishingOn_sub_coboundary_union_of_isExcisiveCouple
    (h : TopCat.IsExcisiveCouple S T) {m : ℕ} (φ : singularCochain X A (m + 1))
    (hS : IsVanishingOn φ S) (hT : IsVanishingOn φ T)
    (hd : IsVanishingOn (singularCoboundary R X A (m + 1) φ) (S ∪ T)) :
    ∃ ζ : singularCochain X A m, IsVanishingOn ζ S ∧ IsVanishingOn ζ T ∧
      IsVanishingOn (φ - singularCoboundary R X A m ζ) (S ∪ T) := by
  obtain ⟨D, hD, hD'⟩ := exists_sumChains_operator h
  set θ := singularCochainMap R A (m + 1) (subsetInclusion (S ∪ T)) φ with hθ
  have hdθ : singularCoboundary R ↥(S ∪ T) A (m + 1) θ = 0 := by
    rw [hθ, ← singularCochainMap_singularCoboundary]
    exact funext fun τ => (isVanishingOn_iff_comp_singularSimplexMap _).1 hd τ
  refine ⟨extendByZero (S ∪ T) (cochainComp θ (D m)), fun σ hσ => ?_, fun σ hσ => ?_, ?_⟩
  · have hu : ∀ t, SingularSimplex.toMap σ t ∈ S ∪ T := fun t => Set.mem_union_left T (hσ t)
    rw [extendByZero_apply_of_mem _ σ hu, cochainComp,
      hD m _ (single_restrictSimplex_mem_sumChains_left σ hσ hu), map_zero]
  · have hu : ∀ t, SingularSimplex.toMap σ t ∈ S ∪ T := fun t => Set.mem_union_right S (hσ t)
    rw [extendByZero_apply_of_mem _ σ hu, cochainComp,
      hD m _ (single_restrictSimplex_mem_sumChains_right σ hσ hu), map_zero]
  · refine (isVanishingOn_iff_comp_singularSimplexMap _).2 fun τ => ?_
    have hext : singularCochainMap R A m (subsetInclusion (S ∪ T))
        (extendByZero (S ∪ T) (cochainComp θ (D m))) = cochainComp θ (D m) :=
      funext fun τ => extendByZero_singularSimplexMap _ τ
    have h1 : (singularCochainMap R A (m + 1) (subsetInclusion (S ∪ T)) (φ -
        singularCoboundary R X A m (extendByZero (S ∪ T) (cochainComp θ (D m))))) τ =
          θ τ - singularCoboundary R ↥(S ∪ T) A m (cochainComp θ (D m)) τ := by
      rw [map_sub, singularCochainMap_singularCoboundary, hext]
      rfl
    refine h1.trans (sub_eq_zero.2 ?_)
    have h2 := linearCombination_eq_zero_of_mem_sumChains (R := R) hS hT
      (hD' m (Finsupp.single τ 1))
    rw [← hθ, map_sub, map_sub, Finsupp.linearCombination_single, one_smul] at h2
    have h3 : Finsupp.linearCombination ℤ θ (unionBoundary S T (m + 1)
        (D (m + 1) (Finsupp.single τ 1))) = 0 := by
      rw [unionBoundary, ← singularChainBoundary_succ_eq_intBoundary,
        ← linearCombination_singularCoboundary_eq (R := R), hdθ]
      simp
    rw [h3, sub_zero, sub_eq_zero] at h2
    rw [h2, singularCoboundary_apply_eq_linearCombination, linearCombination_cochainComp]
    rfl

/-- **The comparison for an excisive couple.**  The inclusion of the cochains vanishing on `S ∪ T`
into the cochains vanishing on `S` and on `T` induces a bijection in cohomology when `{S, T}` is an
excisive couple. -/
theorem triadCohomology.bijective_ofUnion_of_isExcisiveCouple (h : TopCat.IsExcisiveCouple S T)
    (n : ℕ) : Function.Bijective (triadCohomology.ofUnion R X A S T n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨χ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change (χ : singularCochain X A n) ∈ relativeCoboundaries R X A (S ∪ T) n
    have hc' : Submodule.inclusion (relativeCocycles_union_le_triadCocycles n) χ ∈
        (triadCoboundaries R X A S T n).submoduleOf (triadCocycles R X A S T n) :=
      (Submodule.Quotient.mk_eq_zero _).1 hc
    replace hc' : (χ : singularCochain X A n) ∈ triadCoboundaries R X A S T n := hc'
    match n, χ, hc' with
    | 0, χ, hc' => exact hc'
    | 1, χ, ⟨θ, hθ, hd⟩ =>
      exact ⟨θ, mem_relativeCochains_iff_isVanishingOn.2 (isVanishingOn_union_zero
        (mem_relativeCochains_iff_isVanishingOn.1 hθ.1)
        (mem_relativeCochains_iff_isVanishingOn.1 hθ.2)), hd⟩
    | m + 2, χ, ⟨θ, hθ, hd⟩ =>
      obtain ⟨ζ, -, -, hζ⟩ := exists_isVanishingOn_sub_coboundary_union_of_isExcisiveCouple
        (R := R) h θ (mem_relativeCochains_iff_isVanishingOn.1 hθ.1)
        (mem_relativeCochains_iff_isVanishingOn.1 hθ.2)
        (hd ▸ mem_relativeCochains_iff_isVanishingOn.1 χ.2.1)
      refine ⟨θ - singularCoboundary R X A m ζ, mem_relativeCochains_iff_isVanishingOn.2 hζ, ?_⟩
      rw [map_sub, singularCoboundary_singularCoboundary, sub_zero, hd]
  · intro c
    obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hS := mem_relativeCochains_iff_isVanishingOn.1 ξ.2.1.1
    have hT := mem_relativeCochains_iff_isVanishingOn.1 ξ.2.1.2
    match n, ξ, hS, hT with
    | 0, ξ, hS, hT =>
      exact ⟨Submodule.Quotient.mk ⟨ξ, mem_relativeCochains_iff_isVanishingOn.2
        (isVanishingOn_union_zero hS hT), ξ.2.2⟩, rfl⟩
    | m + 1, ξ, hS, hT =>
      have hdξ : singularCoboundary R X A (m + 1) (ξ : singularCochain X A (m + 1)) = 0 := ξ.2.2
      obtain ⟨ζ, hζS, hζT, hζ⟩ := exists_isVanishingOn_sub_coboundary_union_of_isExcisiveCouple
        (R := R) h (ξ : singularCochain X A (m + 1)) hS hT (by
          rw [hdξ]
          exact isVanishingOn_zero _ _)
      refine ⟨Submodule.Quotient.mk ⟨(ξ : singularCochain X A (m + 1)) -
        singularCoboundary R X A m ζ, mem_relativeCochains_iff_isVanishingOn.2 hζ, ?_⟩, ?_⟩
      · change singularCoboundary R X A (m + 1) ((ξ : singularCochain X A (m + 1)) -
          singularCoboundary R X A m ζ) = 0
        rw [map_sub, hdξ, singularCoboundary_singularCoboundary, sub_zero]
      · refine (Submodule.Quotient.eq _).2 ?_
        refine ⟨-ζ, Submodule.neg_mem _ ⟨mem_relativeCochains_iff_isVanishingOn.2 hζS,
          mem_relativeCochains_iff_isVanishingOn.2 hζT⟩, ?_⟩
        change singularCoboundary R X A m (-ζ) = (ξ : singularCochain X A (m + 1)) -
          singularCoboundary R X A m ζ - ξ
        rw [map_neg]
        abel

end AlgebraicTopology
