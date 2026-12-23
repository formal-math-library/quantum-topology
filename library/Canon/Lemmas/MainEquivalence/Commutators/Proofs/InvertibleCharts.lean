import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedUnits
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison

/-!
# Invertible crystals are seen at points

Let a family of morphisms of prestacks in groupoids reach every point of the target over a reduced
algebra smooth locally.  A crystal on the target with invertible pullbacks has perfect values at the
points that are reached, so it is dualisable by descent; and its evaluation and coevaluation are
isomorphisms, since the pullbacks detect isomorphisms jointly.  For example, a crystal is invertible
if its restrictions to enough points are.

## Main results

* `SatakeTheory.MainEquivalence.isUnit_toSkeleton_of_family`: a family of morphisms.
* `SatakeTheory.MainEquivalence.isUnit_toSkeleton_of_reached_charts`: restrictions to points.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  LanglandsSpectral MonoidalCategory Simplicial SSet Opposite
open DerivedGeometry.ClassicalPrestack (pointFunctor sliceToScheme sliceSection
  sliceSection_comp full_faithful_surjective_sliceToScheme pointSpec)
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

namespace SatakeTheory.MainEquivalence

/-- A monoidal functor that makes an object invertible makes its evaluation and its coevaluation
isomorphisms. -/
theorem isIso_map_evaluation_coevaluation {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] {X Y : C} [ExactPairing X Y]
    (h : IsUnit (toSkeleton (F.obj X))) : IsIso (F.map (ε_ X Y)) ∧ IsIso (F.map (η_ X Y)) := by
  obtain ⟨Z, ⟨e₁⟩, ⟨e₂⟩⟩ := (isUnit_toSkeleton_iff _).1 h
  let q : ExactPairing (F.obj X) (F.obj Y) := Functor.Monoidal.mapExactPairing F X Y
  obtain ⟨hε, hη⟩ := ExactPairing.isIso_of_tensorIso (p := q) e₁ e₂
  have hε' : IsIso (Functor.LaxMonoidal.μ F Y X ≫ F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F) := hε
  have hη' : IsIso (Functor.LaxMonoidal.ε F ≫ F.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F X Y) := hη
  have h₁ : IsIso (F.map (ε_ X Y) ≫ Functor.OplaxMonoidal.η F) :=
    IsIso.of_isIso_comp_left (Functor.LaxMonoidal.μ F Y X) _
  have h₃ : IsIso (F.map (η_ X Y) ≫ Functor.OplaxMonoidal.δ F X Y) :=
    IsIso.of_isIso_comp_left (Functor.LaxMonoidal.ε F) _
  exact ⟨IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.η F),
    IsIso.of_isIso_comp_right _ (Functor.OplaxMonoidal.δ F X Y)⟩

section Family

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {ι : Type (u + 1)}
  {Z : ι → ClassicalPrestack k} (G : ∀ i, (Z i).toBasedCategory ⥤ᵇ X.toBasedCategory)
  (hG : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : ι) (z : (Z i).obj) (b : X.obj) (m : x ⟶ b), Nonempty ((G i).obj z ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))

include hG

/-- Isomorphisms of crystals are seen on a family that reaches the points smooth locally. -/
theorem isIso_of_forall_colourPullback {A B : sheafColours X.deRham} (f : A ⟶ B)
    (hf : ∀ i, IsIso ((colourPullback (ClassicalPrestack.deRhamMap (G i))).map f)) : IsIso f := by
  suffices key : ∀ {a b : qcohHo.obj (op X.deRham)} (n : a ⟶ b),
      (∀ i, IsIso ((colourPullback (ClassicalPrestack.deRhamMap (G i))).map
        ((toSheafColours X.deRham).map n))) → IsIso n by
    have : (toSheafColours X.deRham).IsEquivalence := isEquivalence_underlyingToColours _
    let e := (toSheafColours X.deRham).objObjPreimageIso
    have := key ((toSheafColours X.deRham).preimage ((e A).hom ≫ f ≫ (e B).inv)) fun i => by
      have := hf i
      simp only [Functor.map_preimage, Functor.map_comp]
      infer_instance
    have h : f = (e A).inv ≫ (toSheafColours X.deRham).map
        ((toSheafColours X.deRham).preimage ((e A).hom ≫ f ≫ (e B).inv)) ≫ (e B).hom := by simp
    rw [h]
    infer_instance
  intro a b n hn
  have := Prestack.quasicategory_qcoh X.deRham
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective a
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective b
  obtain ⟨c, rfl⟩ := TwoCells.exists_homMk_eq n
  refine (isInvertibleEdge_iff_isIso_class c).1
    (isInvertibleEdge_of_forall_dmodPullback G hG c fun i => ?_)
  have := Prestack.quasicategory_qcoh (Z i).deRham
  have : (toSheafColours (Z i).deRham).IsEquivalence := isEquivalence_underlyingToColours _
  have hr : (toSheafColours (Z i).deRham).ReflectsIsomorphisms := inferInstance
  refine (isInvertibleEdge_iff_isIso_class _).2 ?_
  have h := (NatIso.isIso_map_iff (toSheafColoursIso (ClassicalPrestack.deRhamMap (G i))) _).2
    (hn i)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (toSheafColours _) h hr

/-- A crystal with dualisable pullbacks to a family that reaches the points smooth locally is
dualisable. -/
theorem isDualisable_of_family {x : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ i, IsDualisable (qcohProj (Z i).deRham)
      ((underlyingPullback (ClassicalPrestack.deRhamMap (G i))).app _ x)) :
    IsDualisable (qcohProj X.deRham) x := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints X.deRham
  refine isDualisable_of_descends_along (fun _ _ h => h.isDualisable) X.deRham _
    (X.descends_reachedPoints (fun z : Σ i, (Z i).obj => (G z.1).obj z.2) fun x hx p =>
      let ⟨i, z, b, m, hm⟩ := hG x hx p
      ⟨⟨i, z⟩, b, m, hm⟩) fun w => ?_
  obtain ⟨⟨i, z⟩, ⟨g⟩⟩ := (vertex_mem_fullSubcomplex_iff w.1).1 w.2
  obtain ⟨z₀, ⟨e⟩⟩ := ClassicalPrestack.exists_edge_dgPointsMap (G i) w.1 g
  exact isPerfect_evaluation_of_edge e (isPerfect_evaluation_dgPointsMap
    (ClassicalPrestack.deRhamMap (G i)) (isPerfectObject_of_isDualisable _ (h i)) z₀)

/-- **A crystal is invertible** if its pullbacks to a family that reaches the points smooth locally
are. -/
theorem isUnit_toSkeleton_of_family (M : qcohHo.obj (op X.deRham))
    (h : ∀ i, IsUnit (toSkeleton ((toSheafColours _).obj
      ((sheafPullback (ClassicalPrestack.deRhamMap (G i))).obj M)))) :
    IsUnit (toSkeleton ((toSheafColours _).obj M)) := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨Y, ⟨p⟩⟩ := (isDualisable_iff_exactPairing (C := sheafTensor X.deRham)).1
    (isDualisable_of_family G hG fun i =>
      let ⟨B, p, _⟩ := (exists_exactPairing_isIso_iff _).2 ((isUnit_toSkeleton_iff _).1 (h i))
      (isDualisable_iff_exactPairing (C := sheafTensor (Z i).deRham)).2 ⟨B, ⟨p⟩⟩)
  let N : sheafColours X.deRham := (toSheafColours X.deRham).obj (.mk x)
  have : ExactPairing N Y := p
  have h' := fun i => isIso_map_evaluation_coevaluation
    (colourPullback (ClassicalPrestack.deRhamMap (G i))) (X := N) (Y := Y)
    ((congrArg IsUnit (congr_toSkeleton_of_iso
      ((toSheafColoursIso (ClassicalPrestack.deRhamMap (G i))).app (.mk x)))).mp (h i))
  have := isIso_of_forall_colourPullback G hG _ fun i => (h' i).1
  have := isIso_of_forall_colourPullback G hG _ fun i => (h' i).2
  exact (isUnit_toSkeleton_iff _).2 ⟨Y, ⟨(asIso (η_ _ Y)).symm⟩, ⟨asIso (ε_ _ Y)⟩⟩

end Family

/-- **A crystal is invertible** if its restrictions to points that reach every reduced point smooth
locally are. -/
theorem isUnit_toSkeleton_of_reached_charts {k : Type u} [Field k] [CharZero k]
    {Z : ClassicalPrestack k} (M : StableHomotopy (isStableCategory_qcoh Z.deRham))
    (h : ∀ z : Z.obj, IsReduced (Z.p.obj z) → ∀ p : PrimeSpectrum (Z.p.obj z),
      ∃ (y : Z.obj) (m : z ⟶ y),
        (∃ (b : Z.obj) (_ : b ⟶ y), IsUnit (toSkeleton ((toSheafColours _).obj
          ((chartRestriction b).obj M)))) ∧ (Z.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (Z.p.map m).hom.toRingHom)) :
    IsUnit (toSkeleton ((toSheafColours _).obj M)) := by
  refine isUnit_toSkeleton_of_family (ι := {b : Z.obj // IsUnit (toSkeleton
    ((toSheafColours _).obj ((chartRestriction b).obj M)))})
    (fun b => pointFunctor Z (𝟙 (pointSpec b.1))) (fun z hz p => ?_) M fun b => b.2
  obtain ⟨y, m, ⟨b, g, hb⟩, hm⟩ := h z hz p
  obtain ⟨_, -, -⟩ := full_faithful_surjective_sliceToScheme Z (𝟙 (pointSpec b))
  let w : (Z.mapsFrom b).Elements := ⟨y, ULift.up g⟩
  let φ : (sliceSection Z (𝟙 (pointSpec b))).obj
      ((sliceToScheme Z (𝟙 (pointSpec b))).obj w) ⟶ w :=
    (sliceToScheme Z (𝟙 (pointSpec b))).preimage
      (eqToHom (Functor.congr_obj (sliceSection_comp Z (𝟙 (pointSpec b))) _))
  exact ⟨⟨b, hb⟩, (sliceToScheme Z (𝟙 (pointSpec b))).obj w, y, m,
    ⟨(CategoryOfElements.π (Z.mapsFrom b)).map φ⟩, hm⟩

end SatakeTheory.MainEquivalence

end
