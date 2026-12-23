import Canon.Lemmas.MainEquivalence.Truncation.Proofs.OpenVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalVanishing
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartCover

/-!
# Crystals that vanish over a class of points

Let a class of points of a prestack in groupoids be closed under maps.  A crystal vanishes over it
exactly when its restrictions to the affine schemes of these points are zero.  So its vanishing is
seen on prestacks that reach all points smooth locally.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_iff_forall_isZero`: restrictions to points.
* `SatakeTheory.MainEquivalence.zeroOver_elements`: covers.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.OneLabel (ZeroOver HoldsSmoothLocally)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals that vanish over a class of points** closed under maps are those that are zero at its
points. -/
theorem zeroOver_iff_forall_isZero {X : ClassicalPrestack k} {U : ObjectProperty X.obj}
    (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b)
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)} :
    ZeroOver {a | U a} F ↔ ∀ c, U c → IsZero ((chartRestriction c).obj F) := by
  refine ⟨fun h c => isZero_chartRestriction hU h, fun h => ?_⟩
  let ι := restrictPointsι X U hU
  let G (c : {c : X.obj // U c}) := restrictPointsLift (P := U) (hP := hU)
    (pointFunctor X (𝟙 (pointSpec c.1)))
    fun z => hU ((sliceSection X (𝟙 (pointSpec c.1))).obj z).2.down c.2
  have h₀ := isZero_of_forall_zeroOver G (N := (StableHomotopy.map _ (isStableCategory_qcoh _)
    (underlyingPullback (deRhamMap ι))).obj F) (fun x _ p => ?_) fun c y ⟨z, hz⟩ =>
      zeroOver_pullback_iff.2
        (fun y hy => (isZero_pullback_iff (pointFunctor X _) F).1 (h c.1 c.2) y hy.1)
        y ⟨z, congrArg ι.obj hz⟩
  · exact fun y hy => (isZero_pullback_iff ι F).1 h₀ y ⟨⟨_, hy⟩, rfl⟩
  obtain ⟨_, -, -⟩ := full_faithful_surjective_sliceToScheme X (𝟙 (pointSpec x.obj))
  let w : (X.mapsFrom x.obj).Elements := ⟨x.obj, ULift.up (𝟙 _)⟩
  let φ : (sliceSection X (𝟙 (pointSpec x.obj))).obj
      ((sliceToScheme X (𝟙 (pointSpec x.obj))).obj w) ⟶ w :=
    (sliceToScheme X (𝟙 (pointSpec x.obj))).preimage
      (eqToHom (Functor.congr_obj (sliceSection_comp X (𝟙 (pointSpec x.obj))) _))
  refine ⟨⟨x.obj, x.property⟩, (sliceToScheme X (𝟙 (pointSpec x.obj))).obj w, x, 𝟙 x,
    ⟨U.homMk ((CategoryOfElements.π (X.mapsFrom x.obj)).map φ)⟩, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact ⟨RingHom.Smooth.id _, p, rfl⟩

/-- **A crystal vanishes over points with elements** if its inverse image on a cover is zero at the
points with such elements. -/
theorem zeroOver_elements {R B : ClassicalPrestack k} {T : R.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hT : HoldsSmoothLocally (Tori.reached T)) {K : B.obj ⥤ Type u}
    {O : ObjectProperty (elementsPrestack B K).obj}
    (hO : ∀ {a b : (elementsPrestack B K).obj}, (a ⟶ b) → O a → O b)
    {N : StableHomotopy (isStableCategory_qcoh B.deRham)}
    {M : StableHomotopy (isStableCategory_qcoh R.deRham)} (j : (hoPull (deRhamMap T)).obj N ≅ M)
    (hM : ∀ (c : R.obj) (n : K.obj (T.obj c)), O ⟨T.obj c, n⟩ →
      IsZero ((chartRestriction c).obj M)) :
    ZeroOver {y | O y} ((hoPull (deRhamMap (elementsProj B K))).obj N) := by
  let Φ := elementsTransport T (𝟙 (T.toFunctor ⋙ K))
  have hΦ : CoversLocus Φ Set.univ :=
    hT.coversLocus_univ.elementsTransport _ fun _ => Function.surjective_id
  let Q := elementsProj R (T.toFunctor ⋙ K)
  have e : hoPull (deRhamMap (elementsProj B K)) ⋙ hoPull (deRhamMap Φ) =
      hoPull (deRhamMap T) ⋙ hoPull (deRhamMap Q) :=
    (hoPull_comp (deRhamMap_comp_eq Φ (elementsProj B K))).trans
      (hoPull_comp (deRhamMap_comp_eq Q T)).symm
  let i : (hoPull (deRhamMap Q)).obj M ≅
      (hoPull (deRhamMap Φ)).obj ((hoPull (deRhamMap (elementsProj B K))).obj N) :=
    (hoPull (deRhamMap Q)).mapIso j.symm ≪≫ eqToIso (Functor.congr_obj e N).symm
  let U : ObjectProperty R.obj := fun c => ∃ n : K.obj (T.obj c), O ⟨T.obj c, n⟩
  have hU {c c' : R.obj} (f : c ⟶ c') : U c → U c' := fun ⟨n, hn⟩ =>
    ⟨K.map (T.map f) n, hO (CategoryOfElements.homMk _ _ (T.map f) rfl) hn⟩
  exact .of_pullback_iso (Ψ := Q) (O := {c | U c}) hΦ hO i (fun b hb => ⟨b.2, hb⟩)
    ((zeroOver_iff_forall_isZero hU).2 fun c ⟨n, hn⟩ => hM c n hn)

end SatakeTheory.MainEquivalence

end
