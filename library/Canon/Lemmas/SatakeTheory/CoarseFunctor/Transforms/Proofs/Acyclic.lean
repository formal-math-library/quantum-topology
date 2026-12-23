import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Frame.Proofs.PointwisePushforward
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.DirectImages

/-!
# Crystals without cohomology along an affine space

Let `E` be the product of an affine space with a prestack `W`.  A crystal on `E` has no cohomology
along the affine space if no crystal pulled back from `W` maps to it.  Such crystals stay so after
base change and after tensor products with crystals pulled back from `W`.

## Main definitions and results

* `SatakeTheory.Transforms.IsAcyclic`: crystals without cohomology along a map.
* `SatakeTheory.Transforms.IsAcyclic.exterior`: exterior products.
* `SatakeTheory.Transforms.IsAcyclic.baseChange`: base change.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack SatakeTheory.CoarseFunctor.Frame
open AlgebraicGeometry (Spec algSpec)
open InfinityCat.Operators (isIso_projectionMapRight isLeftAdjoint_colourFunctor)

namespace SatakeTheory.Transforms

section Products

variable {k : Type u} [CommRing k] {X E W E' W' : ClassicalPrestack k}
  {u : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {w : E.toBasedCategory ⥤ᵇ W.toBasedCategory}
  (h : IsProduct u w)

include h

/-- The second projection of a product is a left fibration. -/
theorem IsProduct.leftFibrations_snd : SSet.leftFibrations (pointsMap w) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) h X.leftFibrations_pointsProjection

/-- Products stay products after base change. -/
theorem IsProduct.of_isCartesian {a : E'.toBasedCategory ⥤ᵇ E.toBasedCategory}
    {w' : E'.toBasedCategory ⥤ᵇ W'.toBasedCategory} {b : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
    (sq : IsCartesian a w' w b) : IsProduct (a.comp u) w' := by
  have h' := IsPullback.paste_horiz sq h
  rwa [pointsMap_pointsProjection] at h'

end Products

variable {k : Type u} [Field k] [CharZero k]

section Acyclic

variable {E W : ClassicalPrestack k} (w : E.toBasedCategory ⥤ᵇ W.toBasedCategory)

/-- A crystal has no cohomology along a map if no pullback maps to it. -/
def IsAcyclic (M : Crystals E) : Prop :=
  ∀ N : Crystals W, Subsingleton ((Crystals.pull w).obj N ⟶ M)

variable {w} in
/-- Crystals without cohomology are those with zero pushforward. -/
theorem isAcyclic_iff_isZero {Γ : Crystals E ⥤ Crystals W} (adj : Crystals.pull w ⊣ Γ)
    {M : Crystals E} : IsAcyclic w M ↔ IsZero (Γ.obj M) := by
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).2 ?_, fun h N => ⟨fun f g => ?_⟩⟩
  · have := h (Γ.obj M)
    exact (adj.homEquiv _ _).symm.injective (Subsingleton.elim _ _)
  · exact (adj.homEquiv _ _).injective (h.eq_of_tgt _ _)

end Acyclic

variable (k) in
/-- The affine space. -/
abbrev affineSpace (n : ℕ) : Over (Spec (.of k)) :=
  (algSpec (.of k)).obj (op (.of k (MvPolynomial (Fin n) k)))

variable {n : ℕ} {E W : ClassicalPrestack k}
  {u : E.toBasedCategory ⥤ᵇ (schemePoints (affineSpace k n)).toBasedCategory}
  {w : E.toBasedCategory ⥤ᵇ W.toBasedCategory}

omit [CharZero k] in
/-- The de Rham prestack of a product with an affine space. -/
theorem IsProduct.isSliceProduct (h : IsProduct u w) :
    IsSliceProduct (schemePoints (affineSpace k n)).deRham (deRhamMap w)
      (leftFibrations_points_deRhamMap w h.leftFibrations_snd) :=
  .of_isPullback_toPoint _ (isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap_toPoint h)
    (toPoint_ext _ _))

section BaseChange

variable (h : IsProduct u w)

include h

/-- **Cohomology along an affine space** is right adjoint to pullback. -/
theorem IsProduct.isLeftAdjoint_pull : (Crystals.pull w).IsLeftAdjoint := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hG⟩ := exists_pushforward_affineSpace hq n
  obtain ⟨Γ, adj, -⟩ := exists_pushforward_of_isSliceProduct hq h.isSliceProduct adjq hG
  exact isLeftAdjoint_colourFunctor _ adj

variable {E' W' : ClassicalPrestack k} {a : E'.toBasedCategory ⥤ᵇ E.toBasedCategory}
  {w' : E'.toBasedCategory ⥤ᵇ W'.toBasedCategory} {b : W'.toBasedCategory ⥤ᵇ W.toBasedCategory}
  (sq : IsCartesian a w' w b)

include sq

/-- **Base change** of the cohomology along an affine space. -/
theorem IsProduct.nonempty_comp_pull_iso {Γ : Crystals E ⥤ Crystals W} (A : Crystals.pull w ⊣ Γ)
    {Γ' : Crystals E' ⥤ Crystals W'} (A' : Crystals.pull w' ⊣ Γ') :
    Nonempty (Γ ⋙ Crystals.pull b ≅ Crystals.pull a ⋙ Γ') := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hG⟩ := exists_pushforward_affineSpace hq n
  obtain ⟨Λ, adj, -⟩ := exists_pushforward_of_isSliceProduct hq h.isSliceProduct adjq hG
  obtain ⟨Λ', adj', -⟩ :=
    exists_pushforward_of_isSliceProduct hq (h.of_isCartesian sq).isSliceProduct adjq hG
  have hw := sq.deRhamMap_comp
  obtain ⟨e, he⟩ := exists_colourSquare_isIso_exchangeMap hq
    (leftFibrations_points_deRhamMap w h.leftFibrations_snd)
    (hasPointwisePushforward_of_isSliceProduct hq h.isSliceProduct adjq hG) hw
    (isPullback_dgPointsMap_of_points (isPullback_points_deRhamMap sq hw) hw) adj adj' A A'
  exact ⟨NatIso.ofComponents (fun M => @asIso _ _ _ _ _ (he M)) (A.exchangeMap_naturality A' e.hom)⟩

/-- Base change of the cohomology of one crystal. -/
theorem IsProduct.nonempty_obj_iso {Γ : Crystals E ⥤ Crystals W} (A : Crystals.pull w ⊣ Γ)
    {Γ' : Crystals E' ⥤ Crystals W'} (A' : Crystals.pull w' ⊣ Γ') (M : Crystals E) :
    Nonempty ((Crystals.pull b).obj (Γ.obj M) ≅ Γ'.obj ((Crystals.pull a).obj M)) :=
  (h.nonempty_comp_pull_iso sq A A').map (·.app M)

/-- Cohomology along an affine space vanishes on a part when the crystal has none there. -/
theorem IsProduct.isZero_pull_obj_iff {Γ : Crystals E ⥤ Crystals W} (A : Crystals.pull w ⊣ Γ)
    (M : Crystals E) :
    IsZero ((Crystals.pull b).obj (Γ.obj M)) ↔ IsAcyclic w' ((Crystals.pull a).obj M) := by
  have := (h.of_isCartesian sq).isLeftAdjoint_pull
  let A' := Adjunction.ofIsLeftAdjoint (Crystals.pull w')
  obtain ⟨e⟩ := h.nonempty_obj_iso sq A A' M
  exact e.isZero_iff.trans (isAcyclic_iff_isZero A').symm

/-- **Crystals without cohomology along an affine space** stay so after base change. -/
theorem IsAcyclic.baseChange {M : Crystals E} (hM : IsAcyclic w M) :
    IsAcyclic w' ((Crystals.pull a).obj M) := by
  have := h.isLeftAdjoint_pull
  let A := Adjunction.ofIsLeftAdjoint (Crystals.pull w)
  exact (h.isZero_pull_obj_iff sq A M).1
    ((Crystals.pull b).map_isZero ((isAcyclic_iff_isZero A).1 hM))

end BaseChange

/-- **Exterior products** with a crystal without cohomology on an affine space have no cohomology
along it. -/
theorem IsAcyclic.exterior (h : IsProduct u w) {Q : Crystals (schemePoints (affineSpace k n))}
    (hQ : IsAcyclic (schemePoints (affineSpace k n)).toFinal Q) (N : Crystals W) :
    IsAcyclic w ((Crystals.pull u).obj Q ⊗ (Crystals.pull w).obj N) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hG⟩ := exists_pushforward_affineSpace hq n
  obtain ⟨Γ, adj, hΓ⟩ := exists_pushforward_of_isSliceProduct hq h.isSliceProduct adjq hG
  have : (Crystals.pull w).IsLeftAdjoint := isLeftAdjoint_colourFunctor _ adj
  let A := Adjunction.ofIsLeftAdjoint (Crystals.pull w)
  have h₀ : IsProduct (BasedFunctor.id _) (schemePoints (affineSpace k n)).toFinal :=
    have : IsIso (base k).pointsProjection := inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat k))))
    have : IsIso (ClassicalPrestack.pointsMap
      (BasedFunctor.id (schemePoints (affineSpace k n)).toBasedCategory)) :=
      inferInstanceAs (IsIso (𝟙 _))
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hQ' := (isAcyclic_iff_isZero A).1 (hQ.baseChange h₀ (a := u) (w' := w) (b := W.toFinal) h)
  exact (isAcyclic_iff_isZero A).2 (((tensorRight N).map_isZero hQ').of_iso
    (@asIso _ _ _ _ _ (isIso_projectionMapRight _ adj hΓ A ((Crystals.pull u).obj Q) N)).symm)

end SatakeTheory.Transforms

end
