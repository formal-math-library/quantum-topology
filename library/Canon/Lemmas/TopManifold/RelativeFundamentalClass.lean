/-
Relative fundamental classes: the orientation of the interior carried by a class.
-/
import Canon.TopManifold.Boundary
import Canon.TopManifold.ROrientation
import Canon.Lemmas.SingularHomology.DetectionGenerator

/-!
# Relative fundamental classes and orientations of the interior

Let `B` be a closed subset of a space `M`, for instance the boundary of a manifold.  The
inclusion of the open set `M ∖ B` induces bijections
`H_i(M ∖ B | x; R) → H_i(M | x; R)` at its closed points, by excision.  A class of
`H_n(M, B; R)` whose images in the modules `H_n(M | x; R)`, `x` off `B`, are generators
therefore carries one generator of `H_n(M ∖ B | x; R)` at every point, and on a regular space
these generators form an `R`-orientation of `M ∖ B`.

## Main results

* `AlgebraicTopology.relativeHomology.bijective_map_val_compl_singleton`: the comparison of the
  local homology of `M ∖ B` and of `M` at a point off `B`.
* `TopManifold.exists_rOrientation_of_span_map_eq_top`: the `R`-orientation of `M ∖ B` carried by
  a class of `H_n(M, B; R)` which restricts to generators.
-/

open CategoryTheory Set

universe u v

section Linear

variable {R : Type*} [Ring R] {H H' : Type*} [AddCommGroup H] [Module R H] [AddCommGroup H']
  [Module R H']

/-- A surjective linear map carries a generator of a module to a generator. -/
theorem LinearMap.span_singleton_apply_eq_top (f : H →ₗ[R] H') (hf : Function.Surjective f)
    {z : H} (hz : Submodule.span R {z} = ⊤) : Submodule.span R {f z} = ⊤ := by
  rw [← Set.image_singleton, ← Submodule.map_span, hz, Submodule.map_top,
    LinearMap.range_eq_top.2 hf]

/-- An element whose image under an injective linear map is a generator is a generator. -/
theorem LinearMap.span_singleton_eq_top_of_apply (f : H →ₗ[R] H') (hf : Function.Injective f)
    {z : H} (hz : Submodule.span R {f z} = ⊤) : Submodule.span R {z} = ⊤ := by
  rw [eq_top_iff]
  intro w _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hz ▸ Submodule.mem_top : f w ∈ _)
  refine Submodule.mem_span_singleton.2 ⟨a, hf ?_⟩
  rw [LinearMap.map_smul]
  exact ha

end Linear

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Square

variable {X Y Y' Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Z]

/-- Two composable pairs of maps of pairs with the same composite induce the same composite on
relative homology. -/
theorem relativeHomology.map_comp_map_eq (f : C(X, Y)) (g : C(Y, Z)) (f' : C(X, Y'))
    (g' : C(Y', Z)) (hfg : g.comp f = g'.comp f') {A B : Set X} {A₁ B₁ : Set Y}
    {A₂ B₂ : Set Y'} {A₃ B₃ : Set Z} (h : B ⊆ A) (h₁ : B₁ ⊆ A₁) (h₂ : B₂ ⊆ A₂) (h₃ : B₃ ⊆ A₃)
    (hA : MapsTo f A A₁) (hB : MapsTo f B B₁) (hA₁ : MapsTo g A₁ A₃) (hB₁ : MapsTo g B₁ B₃)
    (hA' : MapsTo f' A A₂) (hB' : MapsTo f' B B₂) (hA₂ : MapsTo g' A₂ A₃)
    (hB₂ : MapsTo g' B₂ B₃) (n : ℕ) :
    relativeHomology.map R f h h₁ hA hB n ≫ relativeHomology.map R g h₁ h₃ hA₁ hB₁ n =
      relativeHomology.map R f' h h₂ hA' hB' n ≫ relativeHomology.map R g' h₂ h₃ hA₂ hB₂ n := by
  rw [← relativeHomology.map_comp, ← relativeHomology.map_comp]
  exact relativeHomology.map_congr R hfg _ _ _ _ _ _ n

end Square

section Complement

variable {M : Type u} [TopologicalSpace M] {B : Set M}

/-- The identity of `M` maps a set `B` into the complement of a point off `B`. -/
theorem mapsTo_id_compl_singleton_val (x : ↥Bᶜ) :
    MapsTo (ContinuousMap.id M) B ({(x : M)}ᶜ : Set M) :=
  fun _ hy hyx => x.2 (mem_singleton_iff.1 hyx ▸ hy)

/-- The inclusion of a subset maps the complement of a point into the complement of the
point. -/
theorem mapsTo_val_compl_singleton (x : ↥Bᶜ) :
    MapsTo (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M)) ({x}ᶜ : Set ↥Bᶜ)
      ({(x : M)}ᶜ : Set M) :=
  fun _ hy hyx => hy (Subtype.ext hyx)

/-- **Excision of a closed set.**  For a closed subset `B` of `M` and a closed point `x` off `B`,
the inclusion of `M ∖ B` induces a bijection `H_i(M ∖ B | x; R) → H_i(M | x; R)`. -/
theorem relativeHomology.bijective_map_val_compl_singleton (hB : IsClosed B) (x : ↥Bᶜ)
    (hx : IsClosed ({(x : M)} : Set M)) (i : ℕ) :
    Function.Bijective (relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M))
      (subset_univ ({x}ᶜ : Set ↥Bᶜ)) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton x) i).hom :=
  homologyAlong.bijective_map_singleton_of_isOpenEmbedding R
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M)) hB.isOpen_compl.isOpenEmbedding_subtypeVal
    x hx (mapsTo_val_compl_singleton x) i

end Complement

end AlgebraicTopology

namespace TopManifold

open AlgebraicTopology

variable {R : Type v} [CommRing R] {M : Type u} [TopologicalSpace M]

/-- **The orientation carried by a class.**  Let `B` be a closed subset of a regular space `M`
with closed points, and `z` a class of `H_n(M, B; R)` whose image in `H_n(M | x; R)` is a
generator for every point `x` off `B`.  Then there is an `R`-orientation `μ` of `M ∖ B` such that
`μ_x` and `z` have the same image in `H_n(M | x; R)` for every point `x` off `B`. -/
theorem exists_rOrientation_of_span_map_eq_top [T1Space M] [RegularSpace M] {B : Set M}
    (hB : IsClosed B) {n : ℕ} (z : relativeHomology R (univ : Set M) B (subset_univ _) n)
    (hz : ∀ x : ↥Bᶜ, Submodule.span R {(relativeHomology.map R (ContinuousMap.id M)
      (subset_univ B) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_id_compl_singleton_val x) n).hom z} = ⊤) :
    ∃ μ : ROrientation R n ↥Bᶜ, ∀ x : ↥Bᶜ,
      (relativeHomology.map R (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M))
        (subset_univ ({x}ᶜ : Set ↥Bᶜ)) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
        (mapsTo_val_compl_singleton x) n).hom (μ.toFun x).val =
      (relativeHomology.map R (ContinuousMap.id M) (subset_univ B)
        (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
        (mapsTo_id_compl_singleton_val x) n).hom z := by
  set ι : C(↥Bᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
  have hιo : Topology.IsOpenEmbedding ι := hB.isOpen_compl.isOpenEmbedding_subtypeVal
  have hbij := fun x : ↥Bᶜ =>
    relativeHomology.bijective_map_val_compl_singleton R hB x isClosed_singleton n
  choose m hm using fun x : ↥Bᶜ => (hbij x).2 ((relativeHomology.map R (ContinuousMap.id M)
    (subset_univ B) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
    (mapsTo_id_compl_singleton_val x) n).hom z)
  have hgen : ∀ x, Submodule.span R {m x} = ⊤ := fun x =>
    LinearMap.span_singleton_eq_top_of_apply _ (hbij x).1 (by rw [hm x]; exact hz x)
  refine ⟨⟨fun x => ⟨m x, hgen x⟩, fun x => ?_⟩, hm⟩
  -- a closed neighbourhood of `x` off `B`, and the class along it
  obtain ⟨A, hAn, hAc, hAB⟩ := exists_mem_nhds_isClosed_subset (hB.isOpen_compl.mem_nhds x.2)
  have hAr : A ⊆ range ι := fun y hy => ⟨⟨y, hAB hy⟩, rfl⟩
  have hm₁ : MapsTo ι (ι ⁻¹' A)ᶜ Aᶜ := fun _ hy => hy
  have hm₂ : MapsTo (ContinuousMap.id M) B Aᶜ := fun y hy hyA => hAB hyA hy
  have hiso := relativeHomology.isIso_map_of_isOpenEmbedding R ι hιo hAc hAr rfl hm₁ n
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (relativeHomology.map R ι
    (subset_univ (ι ⁻¹' A)ᶜ) (subset_univ Aᶜ) (mapsTo_univ _ _) hm₁ n)).2
    ((relativeHomology.map R (ContinuousMap.id M) (subset_univ B) (subset_univ Aᶜ)
      (mapsTo_univ _ _) hm₂ n).hom z)
  have hxU : x ∈ interior (ι ⁻¹' A) :=
    mem_interior_iff_mem_nhds.2 (ι.continuous.continuousAt hAn)
  have key : ∀ y (hy : y ∈ interior (ι ⁻¹' A)),
      (homologyAlong.restrict R (singleton_subset_iff.2 hy) n).hom
        ((homologyAlong.restrict R interior_subset n).hom w) = m y := by
    intro y hy
    apply (hbij y).1
    rw [hm y, homologyAlong.restrict_restrict]
    have hyA : y ∈ ι ⁻¹' A := interior_subset hy
    have hm₃ : MapsTo (ContinuousMap.id M) Aᶜ ({(y : M)}ᶜ : Set M) := by
      intro v h1 h2
      have h3 : v = (y : M) := mem_singleton_iff.1 h2
      exact h1 (h3 ▸ hyA)
    have hm₄ : MapsTo (ContinuousMap.id ↥Bᶜ) (ι ⁻¹' A)ᶜ ({y}ᶜ : Set ↥Bᶜ) := by
      intro v h1 h2
      have h3 : v = y := mem_singleton_iff.1 h2
      exact h1 (h3 ▸ hyA)
    have e1 := congrArg (fun φ => φ.hom w) (relativeHomology.map_comp_map_eq R
      (ContinuousMap.id ↥Bᶜ) ι ι (ContinuousMap.id M) rfl (subset_univ (ι ⁻¹' A)ᶜ)
      (subset_univ ({y}ᶜ : Set ↥Bᶜ)) (subset_univ Aᶜ) (subset_univ ({(y : M)}ᶜ : Set M))
      (mapsTo_univ _ _) hm₄ (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton y) (mapsTo_univ _ _) hm₁ (mapsTo_univ _ _) hm₃ n)
    have e2 := congrArg (fun φ => φ.hom z) (relativeHomology.map_id_comp_map_id R
      (subset_univ B) (subset_univ Aᶜ) (subset_univ ({(y : M)}ᶜ : Set M)) (mapsTo_univ _ _) hm₂
      (mapsTo_univ _ _) hm₃ (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val y) n)
    exact e1.trans ((congrArg _ hw).trans e2)
  exact ⟨interior (ι ⁻¹' A), isOpen_interior, hxU,
    (homologyAlong.restrict R interior_subset n).hom w,
    fun y hy => by rw [key y hy]; exact hgen y, key⟩

end TopManifold
