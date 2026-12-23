import Canon.Lemmas.SingularHomology.CellAttachment

/-!
# Local homology is carried by open embeddings

For a closed subset `A` of a space `X`, the relative homology `H_n(X, X ∖ A; R)` only depends on
a neighbourhood of `A`.  This file gives this fact in the form used to move computations between
a manifold and its model space: an open embedding `g : W → X` whose range contains `A` induces
isomorphisms `H_n(W, W ∖ g⁻¹(A); R) → H_n(X, X ∖ A; R)`.

## Main results

* `AlgebraicTopology.relativeHomology.isZero_of_quasiIso`: the relative homology of a pair
  vanishes when the inclusion of the subspace induces isomorphisms on singular homology.
* `AlgebraicTopology.relativeHomology.isIso_map_of_isOpenEmbedding_of_closure_subset`,
  `AlgebraicTopology.relativeHomology.isIso_map_of_isOpenEmbedding`: the isomorphism induced by an
  open embedding on homology relative to the complement of a set whose closure lies in its range,
  for instance a closed set inside its range.
* `AlgebraicTopology.relativeHomology.isZero_compl_of_isOpenEmbedding`: transport of vanishing along
  two open embeddings of one space (a chart and the inclusion of its domain).
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {X W Z : Type u} [TopologicalSpace X] [TopologicalSpace W]
  [TopologicalSpace Z]

/-- If the inclusion of a subset `B` in a subset `A` of a space induces isomorphisms on singular
homology in all degrees, then the relative homology `H_n(A, B; R)` vanishes. -/
theorem relativeHomology.isZero_of_quasiIso {A B : Set X} (h : B ⊆ A)
    (hq : QuasiIso (singularChainMap R (restrictPair (ContinuousMap.id X)
      (fun _ hx => h hx : Set.MapsTo (ContinuousMap.id X) B A)))) (n : ℕ) :
    IsZero (relativeHomology R A B h n) := by
  have := relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id X) (le_refl B) h
    (fun _ hx => h hx) (fun _ hx => hx) hq (quasiIso_singularChainMap_restrictPair_id_self R _) n
  exact (relativeHomology.isZero_of_subset R (le_refl B) (le_refl B) n).of_iso
    (asIso (relativeHomology.map R (ContinuousMap.id X) (le_refl B) h (fun _ hx => h hx)
      (fun _ hx => hx) n)).symm

/-- The relative homology of a pair of contractible subspaces vanishes. -/
theorem relativeHomology.isZero_of_contractibleSpace {A B : Set X} (h : B ⊆ A)
    [ContractibleSpace ↥A] [ContractibleSpace ↥B] (n : ℕ) :
    IsZero (relativeHomology R A B h n) :=
  relativeHomology.isZero_of_quasiIso R h (quasiIso_singularChainMap_of_contractibleSpace R _) n

/-- **Local homology is carried by open embeddings.**  Let `g : W → X` be an open embedding and
let `A` be a subset of `X` whose closure is contained in the range of `g`.  Then `g` induces
isomorphisms `H_n(W, W ∖ g⁻¹(A); R) → H_n(X, X ∖ A; R)`: the pair `(W, W ∖ g⁻¹(A))` is
homeomorphic to the pair `(g(W), g(W) ∖ A)`, which is obtained from `(X, X ∖ A)` by excising the
closed set `X ∖ g(W)`, which lies in the interior of `X ∖ A`. -/
theorem relativeHomology.isIso_map_of_isOpenEmbedding_of_closure_subset (g : C(W, X))
    (hg : Topology.IsOpenEmbedding g) {A : Set X} (hAg : closure A ⊆ range g)
    {B : Set W} (hB : B = (g ⁻¹' A)ᶜ) (hBm : Set.MapsTo g B Aᶜ) (n : ℕ) :
    IsIso (relativeHomology.map R g (subset_univ B) (subset_univ Aᶜ) (mapsTo_univ g univ)
      hBm n) := by
  subst hB
  -- the homeomorphism of `W` onto the range of `g`
  let e : W ≃ₜ ↥(range g) := hg.isEmbedding.toHomeomorph
  let g' : C(W, ↥(range g)) := ⟨e, e.continuous⟩
  have hsub : range g \ A ⊆ range g := sdiff_subset
  have hB' : Set.MapsTo g' (g ⁻¹' A)ᶜ {y : ↥(range g) | (y : X) ∈ range g \ A} :=
    fun w hw => ⟨mem_range_self w, hw⟩
  -- step 1: the homeomorphism of pairs
  have hinv : ∀ y : ↥{y : ↥(range g) | (y : X) ∈ range g \ A}, e.symm y.1 ∈ (g ⁻¹' A)ᶜ := by
    intro y
    have hy : (e (e.symm y.1) : X) ∉ A := by
      rw [e.apply_symm_apply]
      exact y.2.2
    exact hy
  let eB : ↥((g ⁻¹' A)ᶜ) ≃ₜ ↥{y : ↥(range g) | (y : X) ∈ range g \ A} :=
    { toFun := fun w => ⟨e w.1, hB' w.2⟩
      invFun := fun y => ⟨e.symm y.1, hinv y⟩
      left_inv := fun w => Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have h1 : IsIso (relativeHomology.map R g' (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ {y : ↥(range g) | (y : X) ∈ range g \ A}) (mapsTo_univ g' univ) hB' n) :=
    relativeHomology.isIso_map_of_quasiIso R _ _ _ _ _
      (quasiIso_singularChainMap_of_homotopyEquiv R _
        ((Homeomorph.Set.univ W).trans
          (e.trans (Homeomorph.Set.univ ↥(range g)).symm)).toHomotopyEquiv (fun _ => rfl))
      (quasiIso_singularChainMap_of_homotopyEquiv R _ eB.toHomotopyEquiv (fun _ => rfl)) n
  -- step 2: change of the ambient space
  have h2 := relativeHomology.isIso_map_subtype_val R hsub n
  -- step 3: excision of the complement of the range
  have h3 : IsIso (relativeHomology.map R (ContinuousMap.id X) hsub (subset_univ Aᶜ)
      (mapsTo_univ _ _) (fun _ hx => hx.2) n) :=
    relativeHomology.isIso_map_excision' R (Z := (range g)ᶜ) (O := (closure A)ᶜ)
      (subset_univ Aᶜ) hsub (by ext x; simp) (by ext x; simp [and_comm])
      isClosed_closure.isOpen_compl
      (by
        rw [hg.isOpen_range.isClosed_compl.closure_eq, inter_univ]
        exact compl_subset_compl.2 hAg)
      (by
        rw [inter_univ]
        exact compl_subset_compl.2 subset_closure) (mapsTo_univ _ _) (fun _ hx => hx.2) n
  have hcomp : relativeHomology.map R g (subset_univ (g ⁻¹' A)ᶜ) (subset_univ Aᶜ)
      (mapsTo_univ g univ) hBm n =
      relativeHomology.map R g' (subset_univ (g ⁻¹' A)ᶜ)
        (subset_univ {y : ↥(range g) | (y : X) ∈ range g \ A}) (mapsTo_univ g' univ) hB' n ≫
      relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), X))
        (subset_univ {y : ↥(range g) | (y : X) ∈ range g \ A}) hsub (fun y _ => y.2)
        (fun _ hy => hy) n ≫
      relativeHomology.map R (ContinuousMap.id X) hsub (subset_univ Aᶜ)
        (mapsTo_univ _ _) (fun _ hx => hx.2) n := by
    have hv : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), X)) univ
        (range g) := fun y _ => y.2
    have hv' : Set.MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), X))
        {y : ↥(range g) | (y : X) ∈ range g \ A} (range g \ A) := fun _ hy => hy
    have e1 := relativeHomology.map_comp R g'
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), X)) (subset_univ (g ⁻¹' A)ᶜ)
      (subset_univ {y : ↥(range g) | (y : X) ∈ range g \ A}) hsub (mapsTo_univ g' univ) hB' hv hv' n
    have e2 := relativeHomology.map_comp R
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range g), X)).comp g') (ContinuousMap.id X)
      (subset_univ (g ⁻¹' A)ᶜ) hsub (subset_univ Aᶜ) (hv.comp (mapsTo_univ g' univ))
      (hv'.comp hB') (mapsTo_univ _ _) (fun _ hx => hx.2) n
    rw [← Category.assoc, ← e1, ← e2]
    exact relativeHomology.map_congr R rfl _ _ _ _ _ _ n
  rw [hcomp]
  infer_instance

/-- **Local homology along a closed set is carried by open embeddings.**  Let `g : W → X` be an
open embedding and let `A` be a closed subset of `X` contained in the range of `g`.  Then `g`
induces isomorphisms `H_n(W, W ∖ g⁻¹(A); R) → H_n(X, X ∖ A; R)`. -/
theorem relativeHomology.isIso_map_of_isOpenEmbedding (g : C(W, X))
    (hg : Topology.IsOpenEmbedding g) {A : Set X} (hA : IsClosed A) (hAg : A ⊆ range g)
    {B : Set W} (hB : B = (g ⁻¹' A)ᶜ) (hBm : Set.MapsTo g B Aᶜ) (n : ℕ) :
    IsIso (relativeHomology.map R g (subset_univ B) (subset_univ Aᶜ) (mapsTo_univ g univ)
      hBm n) :=
  relativeHomology.isIso_map_of_isOpenEmbedding_of_closure_subset R g hg
    (hA.closure_eq.symm ▸ hAg) hB hBm n

/-- **Transport of vanishing along charts.**  Let `g₁ : W → X` and `g₂ : W → Z` be open embeddings
of one space, and let `A₁ ⊆ X` and `A₂ ⊆ Z` be closed sets inside their ranges with the same
preimage in `W`.  If `H_n(Z, Z ∖ A₂; R)` vanishes, then so does `H_n(X, X ∖ A₁; R)`. -/
theorem relativeHomology.isZero_compl_of_isOpenEmbedding (g₁ : C(W, X))
    (hg₁ : Topology.IsOpenEmbedding g₁) (g₂ : C(W, Z)) (hg₂ : Topology.IsOpenEmbedding g₂)
    {A₁ : Set X} (hA₁ : IsClosed A₁) (h₁ : A₁ ⊆ range g₁) {A₂ : Set Z} (hA₂ : IsClosed A₂)
    (h₂ : A₂ ⊆ range g₂) (h : g₁ ⁻¹' A₁ = g₂ ⁻¹' A₂) (n : ℕ)
    (hz : IsZero (relativeHomology R (univ : Set Z) A₂ᶜ (subset_univ _) n)) :
    IsZero (relativeHomology R (univ : Set X) A₁ᶜ (subset_univ _) n) := by
  have hm₁ : Set.MapsTo g₁ (g₁ ⁻¹' A₁)ᶜ A₁ᶜ := fun _ hw => hw
  have hm₂ : Set.MapsTo g₂ (g₁ ⁻¹' A₁)ᶜ A₂ᶜ := by
    rw [h]
    exact fun _ hw => hw
  have i₁ := relativeHomology.isIso_map_of_isOpenEmbedding R g₁ hg₁ hA₁ h₁ rfl hm₁ n
  have i₂ := relativeHomology.isIso_map_of_isOpenEmbedding R g₂ hg₂ hA₂ h₂
    (congrArg compl h) hm₂ n
  exact (hz.of_iso (asIso (relativeHomology.map R g₂ (subset_univ (g₁ ⁻¹' A₁)ᶜ)
    (subset_univ A₂ᶜ) (mapsTo_univ g₂ univ) hm₂ n))).of_iso
    (asIso (relativeHomology.map R g₁ (subset_univ (g₁ ⁻¹' A₁)ᶜ) (subset_univ A₁ᶜ)
      (mapsTo_univ g₁ univ) hm₁ n)).symm

end AlgebraicTopology
