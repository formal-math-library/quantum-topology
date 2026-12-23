import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.FurtherTheory.Yoneda.DiscreteValueFibre
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres

/-!
# Values, constant functors and corepresented functors seen on classified left fibrations

The fibre over `b` of the left fibration classified by `F` is the space of maps from the point to
`F b`.  A constant functor classifies a product.  A functor is corepresented by `b`, in the sense
that it classifies the slice under `b`, exactly when its left fibration has an initial object
over `b`.

## Main results

* `SatakeTheory.ClassifiedFibration.exists_iso_fibre`
* `SatakeTheory.ClassifiedFibration.exists_iso_const`
* `SatakeTheory.ClassifiedFibration.isClassifiedBySpaces_slice_iff`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
  InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.ClassifiedFibration

variable {B : SSet.{w + 1}}

/-- The fibre over `b` of the left fibration classified by `F` is the space of maps from the
point to `F b`. -/
theorem exists_iso_fibre (F : B ⟶ kanComplexNerve.{w}) (b : B _⦋0⦌) :
    Nonempty (pullback (classifiedFibration.proj F) (SSet.const b : Δ[0] ⟶ B) ≅
      SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point (F.app _ b)) := by
  obtain ⟨θ, hθ⟩ :=
    FurtherTheory.exists_isIso_mapSpace_fibre_pointedSpacesProjection (F.app _ b)
  obtain ⟨ρ⟩ := FurtherTheory.exists_iso_fibre_pullback F pointedSpacesProjection.{w} b
  exact ⟨ρ ≪≫ asIso θ⟩

/-- The base change of a map along a constant map is the product with the fibre. -/
theorem exists_iso_pullback_const {S Y : SSet.{u}} (B : SSet.{u}) (q : Y ⟶ S) (z : S _⦋0⦌) :
    ∃ e : pullback (SSet.const z : B ⟶ S) q ≅ B ⊗ (fibre q z : SSet.{u}),
      e.hom ≫ fst _ _ = pullback.fst _ _ := by
  let p : pullback (SSet.const z : B ⟶ S) q ⟶ (fibre q z : SSet.{u}) :=
    Subcomplex.lift (pullback.snd _ _)
      (range_le_fibre _ z _ (pullback.condition.symm.trans (SSet.comp_const _ _)))
  have hp : p ≫ (fibre q z).ι = pullback.snd _ _ := Subcomplex.lift_ι _ _
  refine ⟨⟨lift (pullback.fst _ _) p, pullback.lift (fst _ _) (snd _ _ ≫ (fibre q z).ι) (by
      rw [Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const]),
    pullback.hom_ext ?_ ?_, CartesianMonoidalCategory.hom_ext _ _ ?_
      ((cancel_mono (fibre q z).ι).1 ?_)⟩, lift_fst _ _⟩
  · rw [Category.assoc, pullback.lift_fst, lift_fst, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, lift_snd_assoc, Category.id_comp, hp]
  · rw [Category.assoc, lift_fst, pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc, Category.assoc, lift_snd_assoc, hp, Category.id_comp, pullback.lift_snd]

/-- The left fibration classified by the constant functor at `K` is the product of the base with
the fibre over `K` of the universal left fibration. -/
theorem exists_iso_const (B : SSet.{w + 1}) (K : kanComplexNerve.{w} _⦋0⦌) :
    ∃ e : classifiedFibration (SSet.const K : B ⟶ kanComplexNerve.{w}) ≅
        B ⊗ (fibre pointedSpacesProjection.{w} K : SSet.{w + 1}),
      e.hom ≫ fst _ _ = classifiedFibration.proj _ :=
  exists_iso_pullback_const B _ K

/-- Two left fibrations, the first with an initial object over `b`, are equivalent over the base
exactly when the second has one. -/
theorem exists_isEquivalenceOver_iff {S X Y : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S}
    (hp : leftFibrations p) (hq : leftFibrations q) {x : X _⦋0⦌} (hx : IsStronglyInitial x) :
    (∃ e, IsEquivalenceOver p q e) ↔ ∃ y, q.app _ y = p.app _ x ∧ IsStronglyInitial y := by
  have := hp.innerFibration
  have := hq.innerFibration
  have := quasicategory_of_innerFibration p
  have := quasicategory_of_innerFibration q
  refine ⟨fun ⟨e, he⟩ => ⟨e.app _ x, congrArg (fun f => f.app _ x) he.1,
    he.isEquivalence.isStronglyInitial_app hx⟩, fun ⟨y, hy, hy'⟩ => ?_⟩
  obtain ⟨f, hf, hfx⟩ := hq.exists_map_of_isStronglyInitial p hx y hy
  obtain ⟨g, hg, hgy⟩ := hp.exists_map_of_isStronglyInitial q hy' x hy.symm
  have key : ∀ {Z : SSet.{u}} {r : Z ⟶ S} (_ : leftFibrations r) {z : Z _⦋0⦌}
      (_ : IsStronglyInitial z) (a b : Z ⟶ Z) (_ : a ≫ r = b ≫ r) (_ : a.app _ z = b.app _ z),
      AreNaturallyEquivalentOver r a b := fun {Z r} hr _ hz a b hab h => by
    obtain ⟨H, h₀, h₁, hH⟩ := hr.exists_homotopy_of_isStronglyInitial hz a b hab h
    have := hr.innerFibration
    have := quasicategory_of_innerFibration r
    refine areNaturallyEquivalentOver_of_transformation H h₀ h₁ hH fun k =>
      (isInvertibleEdge_iff_edge _).2 (hr.isInvertibleEdge_of_map ?_)
    change SSet.IsInvertibleEdge _ (r.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    rw [app_component_eq hH k]
    exact (isInvertibleEdge_iff_edge (Edge.id _)).1 (isInvertibleEdge_id _)
  refine ⟨f, hf, g, hg, key hp hx _ _ ?_ ?_, key hq hy' _ _ ?_ ?_⟩
  · rw [Category.id_comp, Category.assoc, hg, hf]
  · exact (hgy.symm.trans (congrArg (g.app _) hfx.symm))
  · rw [Category.id_comp, Category.assoc, hf, hg]
  · exact (congrArg (f.app _) hgy).trans hfx

/-- The degenerate edge is an initial object of the slice under `b`. -/
theorem isStronglyInitial_id {S : SSet.{u}} [Quasicategory S] (b : S _⦋0⦌) :
    (altSlice.forget (SSet.const b : (Δ[0] : SSet.{u}) ⟶ S)).app _ (altSliceUnder.id b) = b ∧
      IsStronglyInitial (altSliceUnder.id b) := by
  have := (altSlice.leftFibrations_forget
    (SSet.const b : (Δ[0] : SSet.{u}) ⟶ S)).innerFibration
  have : Quasicategory (altSliceUnder b) := quasicategory_of_innerFibration (altSlice.forget _)
  obtain ⟨φ, h₀, h₁, hid, -⟩ := altSliceUnder.exists_contraction b
  refine ⟨?_, isStronglyInitial_of_contraction ((β_ Δ[1] (altSliceUnder b)).hom ≫ φ) ?_ ?_ ?_⟩
  · rw [altSliceUnder.forget_app, altSliceUnder.edge_id]
    exact InfinityCat.const_app_vertex _ _
  · rw [← h₀]; rfl
  · rw [← h₁]; rfl
  · exact Eq.trans rfl hid

/-- The left fibration classified by a functor is a left fibration. -/
theorem leftFibrations_proj (F : B ⟶ kanComplexNerve.{w}) :
    leftFibrations (classifiedFibration.proj F) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  exact MorphismProperty.pullback_fst (P := leftHornInclusions.{w + 1}.rlp) _ _
    (altSlice.leftFibrations_forget _)

/-- A functor classifies the slice under `b`, so it is corepresented by `b`, exactly when its left
fibration has an initial object over `b`. -/
theorem isClassifiedBySpaces_slice_iff [Quasicategory B] (F : B ⟶ kanComplexNerve.{w})
    (b : B _⦋0⦌) :
    IsClassifiedBySpaces (altSlice.forget (SSet.const b : (Δ[0] : SSet.{w + 1}) ⟶ B)) F ↔
      ∃ v, (classifiedFibration.proj F).app _ v = b ∧ IsStronglyInitial v := by
  have hb := isStronglyInitial_id b
  have hp := altSlice.leftFibrations_forget (SSet.const b : (Δ[0] : SSet.{w + 1}) ⟶ B)
  refine (and_iff_right hp).trans
    ((exists_isEquivalenceOver_iff hp (leftFibrations_proj F) hb.2).trans ?_)
  rw [hb.1]

end SatakeTheory.ClassifiedFibration
