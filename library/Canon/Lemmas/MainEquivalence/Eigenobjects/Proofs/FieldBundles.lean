import Canon.Lemmas.MainEquivalence.Eigenobjects.FieldSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SystemForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Vector bundles on the spectrum of a field

On an affine prestack whose functions are a field, vector bundles are free.  So the tensor product
with a vector bundle is a finite sum of copies of the identity, as a functor.  Direct images commute
with tensor products with vector bundles.

## Main results

* `SatakeTheory.MainEquivalence.isSumOfCopies_tensorClass`
* `SatakeTheory.MainEquivalence.nonempty_rightAdjoint_tensorClass_iso`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Preadditive

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours monoidalPreadditiveColours

/-- Tensor products with sums of copies of the unit are sums of copies of the identity. -/
theorem isSumOfCopies_tensorRight {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {E : C} (h : IsSumOfCopies (𝟙_ C) E) :
    IsSumOfCopies (𝟭 C) (tensorRight E) := by
  have : (tensoringRight C).Additive := ⟨fun {X Y f g} => by
    ext Z
    exact MonoidalPreadditive.whiskerLeft_add f g⟩
  exact (h.map (tensoringRight C)).of_iso (rightUnitorNatIso C) (Iso.refl _)

variable {k : Type u} [Field k] [CharZero k] {T : Prestack k}

/-- **Tensor products with vector bundles** on the spectrum of a field are finite sums of copies of
the identity. -/
theorem isSumOfCopies_tensorClass {v : (dgPoints T : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    (hT : ∀ f : unitObject T ⟶ unitObject T, f ≠ 0 → IsIso f) {w : SheafClasses T}
    (hw : w ∈ bundleClasses T) : IsSumOfCopies
      (𝟭 (StableHomotopy (isStableCategory_qcoh T))) (Tori.tensorClass w) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨O, rfl⟩ := exists_sheafClass_eq w
  obtain ⟨K', ⟨_⟩, h₁, h₂⟩ := exists_exactPairing_of_mem_bundleClasses
    (hm := hm) (O := objColour (C := qcohMonoidal hm T) O) hw
  obtain ⟨n, ψ, s, h⟩ := exists_affineDualBasis hv h₁ h₂ (Iso.refl _)
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm T
  obtain ⟨T₀, hT₀⟩ := exists_tensorProduct (qcohMonoidal hm T)
  obtain ⟨i⟩ := nonempty_tensorRight_iso hT₀ O
  obtain ⟨i'⟩ := Tori.nonempty_twist_iso_tensorClass hm hT₀ O
  let U := toColours hm T
  -- the vector bundle is free
  have h' := isSumOfCopies_of_summand (fun f hf => by
    obtain ⟨g, hg⟩ := U.map_surjective (e.hom ≫ f ≫ e.inv)
    have : IsIso g := hT g fun h₀ => hf (by
      rw [h₀, U.map_zero] at hg
      rw [← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, ← hg]
      simp)
    have : IsIso (e.hom ≫ f ≫ e.inv) := hg ▸ inferInstance
    have : IsIso (f ≫ e.inv) := IsIso.of_isIso_comp_left e.hom _
    exact IsIso.of_isIso_comp_right f e.inv) s ψ h.symm
  refine .of_map (F := (Functor.whiskeringRight _ _ _).obj U) ?_
  exact ((isSumOfCopies_tensorRight h').map ((Functor.whiskeringLeft _ _ _).obj U)).of_iso
    (U.rightUnitor ≪≫ U.leftUnitor.symm) (i ≪≫ Functor.isoWhiskerRight i' U)

/-- **Projection formula**: direct images commute with tensor products with vector bundles. -/
theorem nonempty_rightAdjoint_tensorClass_iso {Y : Prestack k} {σ : T ⟶ Y}
    {G : StableHomotopy (isStableCategory_qcoh T) ⥤ StableHomotopy (isStableCategory_qcoh Y)}
    (adj : hoPull σ ⊣ G) {w : SheafClasses Y} (hw : w ∈ bundleClasses Y) :
    Nonempty (G ⋙ Tori.tensorClass w ≅ Tori.tensorClass (pullbackClass σ w) ⋙ G) := by
  obtain ⟨-, o, o', ⟨_⟩, rfl, -⟩ := hw
  let _ : ExactPairing o' o := BraidedCategory.exactPairing_swap o o'
  let F := LanglandsSpectral.colourPullback σ
  let _ : ExactPairing (F.obj o') (F.obj o) := Functor.Monoidal.mapExactPairing F o' o
  obtain ⟨adj₁⟩ := nonempty_adjunction_tensorClass o' o
  obtain ⟨adj₂⟩ := nonempty_adjunction_tensorClass (F.obj o') (F.obj o)
  rw [Tori.toSkeleton_colourPullback, Tori.toSkeleton_colourPullback] at adj₂
  obtain ⟨i⟩ := Tori.nonempty_tensorClass_comp_sheafPullback_iso σ (toSkeleton o')
  exact ⟨(adj₁.comp adj).rightAdjointUniq ((adj.comp adj₂).ofNatIsoLeft i.symm)⟩

end SatakeTheory.MainEquivalence

end
