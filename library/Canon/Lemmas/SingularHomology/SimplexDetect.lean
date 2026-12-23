import Canon.Lemmas.SingularHomology.SurfaceClass

/-!
# Detecting the class of a singular simplex by a local degree

Let `σ` be a singular simplex of dimension `d + 1` in a space `X`, and let `f` be a continuous map
from `X` to a Hausdorff space `Y` such that `f ∘ σ` is an embedding whose image is a neighbourhood
of the image `y` of a suitable interior point of the simplex.  If an open set `A` contains the
simplex and the part `N` of the fibre of `f` over `y` that lies in `A` is closed in `X`, then the
relative homology of `X` modulo any set `U` that misses `N` carries an integral linear form that
takes the value `1` on the class of `σ` and vanishes on the class of every simplex that misses
`N`.  The form is the composite of the map to the homology of `X` modulo the complement of `N`,
the inverse of the excision isomorphism from the homology of `A` modulo `A \ N`, the map induced
by `f` to the local homology of `Y` at `y`, and the coordinate of that infinite cyclic group with
respect to the class of `f ∘ σ`
(`AlgebraicTopology.relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds`).

## Main results

* `AlgebraicTopology.relativeHomology.ofSimplex_eq_zero_of_mem`: the class modulo `B` of a
  simplex of `B` vanishes.
* `AlgebraicTopology.relativeHomology.exists_linearMap_ofSimplex_eq_one`: the linear form
  described above.
-/

universe u v

open CategoryTheory Topology Set

namespace AlgebraicTopology

section Zero

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The class modulo `B` of a singular simplex with image in `B` vanishes. -/
theorem relativeHomology.ofSimplex_eq_zero_of_mem (A B : Set X) (h : B ⊆ A) (n : ℕ)
    (s : C(stdSimplex ℝ (Fin (n + 1)), X)) (hs : ∀ x, s x ∈ B) :
    relativeHomology.ofSimplex R A B h n s = 0 := by
  rw [relativeHomology.ofSimplex_of_mem R A B h n s (fun x => h (hs x)),
    ← inclusionChainMap_ofSimplex R A B h n s hs, toRelativeChainComplex_inclusionChainMap_apply]
  exact cycleClass_zero R n

end Zero

/-- **A linear form that detects a simplex.**  The standard simplex of dimension `d + 1` has a
point `b`, none of whose barycentric coordinates vanishes, with the following property.  Let `σ`
be a singular simplex of a space `X` with image in an open set `A`, and `f` a continuous map from
`X` to a Hausdorff space such that `f ∘ σ` is a topological embedding whose image is a
neighbourhood of `f (σ b)`, and such that the set `N` of the points of `A` that `f` maps to
`f (σ b)` is closed in `X`.  Then for every set `U` that contains the faces of `σ` and misses
`N` there is an integral linear form on the relative homology of `X` modulo `U` in degree
`d + 1` with value `1` on the class of `σ` and value `0` on the class of every singular simplex
with faces in `U` that misses `N`. -/
theorem relativeHomology.exists_linearMap_ofSimplex_eq_one (d : ℕ) :
    ∃ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) ∧
      ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
        (σ : C(stdSimplex ℝ (Fin (d + 2)), X)) (f : C(X, Y)) (A U : Set X),
        IsOpen A → (∀ x, σ x ∈ A) → IsEmbedding (f.comp σ) → range (f.comp σ) ∈ 𝓝 (f (σ b)) →
        IsClosed (A ∩ f ⁻¹' {f (σ b)}) → Disjoint U (A ∩ f ⁻¹' {f (σ b)}) →
        (∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), σ (stdFace i x) ∈ U) →
        ∃ F : relativeHomology ℤ Set.univ U (Set.subset_univ _) (d + 1) →ₗ[ℤ] ℤ,
          F (relativeHomology.ofSimplex ℤ Set.univ U (Set.subset_univ _) (d + 1) σ) = 1 ∧
          ∀ τ : C(stdSimplex ℝ (Fin (d + 2)), X),
            (∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))), τ (stdFace i x) ∈ U) →
            (∀ x, τ x ∉ A ∩ f ⁻¹' {f (σ b)}) →
            F (relativeHomology.ofSimplex ℤ Set.univ U (Set.subset_univ _) (d + 1) τ) = 0 := by
  obtain ⟨b, hb, hloc⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds.{u} d
  refine ⟨b, hb, fun {X Y} _ _ _ σ f A U hA hσA hemb hnhds hN hUN hface => ?_⟩
  have hbij : Function.Bijective fun r : ℤ =>
      r • relativeHomology.ofSimplex ℤ Set.univ {f (σ b)}ᶜ (Set.subset_univ _) (d + 1)
        (f.comp σ) :=
    hloc (f.comp σ) hemb hnhds
  have hUN' : Set.MapsTo (ContinuousMap.id X) U (A ∩ f ⁻¹' {f (σ b)})ᶜ := fun p hp hpN =>
    Set.disjoint_left.1 hUN hp hpN
  have hB' : A \ (A ∩ f ⁻¹' {f (σ b)}) ⊆ A := sdiff_subset
  have hB'N : Set.MapsTo (ContinuousMap.id X) (A \ (A ∩ f ⁻¹' {f (σ b)}))
      (A ∩ f ⁻¹' {f (σ b)})ᶜ := fun p hp => hp.2
  have hB'f : Set.MapsTo f (A \ (A ∩ f ⁻¹' {f (σ b)})) {f (σ b)}ᶜ := fun p hp hp' =>
    hp.2 ⟨hp.1, hp'⟩
  -- the three maps
  have iso2 : IsIso (relativeHomology.map ℤ (ContinuousMap.id X) hB'
      (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) (fun _ _ => mem_univ _) hB'N (d + 1)) :=
    relativeHomology.isIso_map_excision' ℤ (Z := Aᶜ) (O := (A ∩ f ⁻¹' {f (σ b)})ᶜ)
      (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) hB' (by simp)
      (by ext p; simp only [mem_sdiff, mem_compl_iff, not_not]; tauto) hN.isOpen_compl
      (fun p hp => by
        rw [hA.isClosed_compl.closure_eq] at hp
        exact fun hpN => hp.1 hpN.1)
      (fun _ hp => hp.1) (fun _ _ => mem_univ _) hB'N (d + 1)
  have hb2 : Function.Bijective (relativeHomology.map ℤ (ContinuousMap.id X) hB'
      (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) (fun _ _ => mem_univ _) hB'N (d + 1)).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hbij' : Function.Bijective (LinearMap.toSpanSingleton ℤ _
      (relativeHomology.ofSimplex ℤ Set.univ {f (σ b)}ᶜ (Set.subset_univ _) (d + 1)
        (f.comp σ))) := by
    convert hbij using 1
    funext r
    exact int_smul_eq_zsmul _ _ _
  -- the classes of the simplex
  have hfaceAN : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))),
      σ (stdFace i x) ∈ A \ (A ∩ f ⁻¹' {f (σ b)}) := fun i x =>
    ⟨hσA _, fun hpN => Set.disjoint_left.1 hUN (hface i x) hpN⟩
  have hm1 := relativeHomology.map_ofSimplex ℤ (subset_univ U) (d + 1) (ContinuousMap.id X)
    (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) (fun _ _ => mem_univ _) hUN' σ (fun x => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ d σ (fun x => mem_univ _) hface)
  have hm2 := relativeHomology.map_ofSimplex ℤ hB' (d + 1) (ContinuousMap.id X)
    (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) (fun _ _ => mem_univ _) hB'N σ hσA
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ d σ hσA hfaceAN)
  have hm3 := relativeHomology.map_ofSimplex ℤ hB' (d + 1) f
    (subset_univ ({f (σ b)}ᶜ : Set Y)) (fun _ _ => mem_univ _) hB'f σ hσA
    (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ d σ hσA hfaceAN)
  rw [ContinuousMap.id_comp] at hm1 hm2
  refine ⟨(LinearEquiv.ofBijective _ hbij').symm.toLinearMap ∘ₗ
    (relativeHomology.map ℤ f hB' (subset_univ ({f (σ b)}ᶜ : Set Y)) (fun _ _ => mem_univ _)
      hB'f (d + 1)).hom ∘ₗ (LinearEquiv.ofBijective _ hb2).symm.toLinearMap ∘ₗ
    (relativeHomology.map ℤ (ContinuousMap.id X) (subset_univ U)
      (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) (fun _ _ => mem_univ _) hUN' (d + 1)).hom, ?_, ?_⟩
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [hm1, ← hm2]
    erw [LinearEquiv.symm_apply_apply]
    rw [hm3, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
      LinearMap.toSpanSingleton_apply]
    exact (@one_smul ℤ _ _ (ModuleCat.isModule _).toMulAction _).symm
  · intro τ hτface hτN
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    have hτ1 := relativeHomology.map_ofSimplex ℤ (subset_univ U) (d + 1) (ContinuousMap.id X)
      (subset_univ (A ∩ f ⁻¹' {f (σ b)})ᶜ) (fun _ _ => mem_univ _) hUN' τ (fun x => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex ℤ _ _ _ d τ (fun x => mem_univ _) hτface)
    rw [ContinuousMap.id_comp] at hτ1
    rw [hτ1, relativeHomology.ofSimplex_eq_zero_of_mem ℤ _ _ _ _ τ hτN]
    simp

end AlgebraicTopology
