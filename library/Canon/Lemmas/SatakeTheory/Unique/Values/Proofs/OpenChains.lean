import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChartMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedGrassmannian
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.ChartedOpen
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFrames
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TorsorPoints

/-!
# Maps of crystals on the chains over an open of the curve

The chains of one step over an affine open of the curve with a coordinate have frames smooth
locally, which are a torsor under arcs, and the chains with a frame are the points of the
Grassmannian over the open.  So maps of crystals on the chains are maps of their pullbacks to the
Grassmannian over the open, and to its points with a chart with spinors.

## Main definitions

* `SatakeTheory.LocalHecke.openFrames`: points of the Grassmannian as chains with a frame.
* `SatakeTheory.LocalHecke.openChains`: the chains of the charted points.

## Main results

* `SatakeTheory.LocalHecke.bijective_hoPullback_openChains`: maps of crystals.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat DerivedGeometry SSet Simplicial
  LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra
open DerivedGeometry.ClassicalPrestack (dmodPullback elementsPrestack restrictPointsι)
open SatakeTheory.OpenWindow

noncomputable section

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] in
/-- The frame of a point of the Grassmannian. -/
def startFrame (A : RootedGrassmannianPoint k H X 0) : StartFrame A.point.chain :=
  ⟨A.operation_eq ▸ isConnectedHecke_identity, A.frame, A.frame_proj⟩

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {V : X.left.Opens}

variable (V) in
/-- The points of the Grassmannian over an open as chains with a frame. -/
def openFrames : (openGrassmannian H V).toBasedCategory ⥤ᵇ
    (elementsPrestack (chainsIn hL V) (framesIn hL V)).toBasedCategory where
  obj a := ⟨⟨(grassmannianChains hL 0).obj a.obj, a.property⟩, startFrame a.obj.obj⟩
  map {a b} f := CategoryOfElements.homMk _ _
    (ObjectProperty.homMk ((grassmannianChains hL 0).map f.hom))
    (StartFrame.eq_push (s := startFrame a.obj.obj) (t := startFrame b.obj.obj)
      (hf := keepsStart_of_fiber hL ((grassmannianChains hL 0).map f.hom) a.obj.obj.isHecke)
      f.hom.hom.frame_eq).symm
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH in
/-- **Points of the Grassmannian over an open** are the chains with a frame. -/
theorem isEquivalence_openFrames : (openFrames hL V).toFunctor.IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (RootedGrassmannianPoint.Hom.ext (congrArg (fun φ => φ.1.hom.1) h)))⟩
  full := ⟨fun {a _} φ => ⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨φ.1.hom.1,
    fiber_map_fst (RootedChainPoint.toBase k H X) φ.1.hom,
      (startFrame a.obj.obj).hom_comp_of_push_eq
        (hf := keepsStart_of_fiber hL φ.1.hom a.obj.obj.isHecke) φ.2⟩), rfl⟩⟩
  essSurj := ⟨fun e => ⟨⟨(toGrassmannian hL hH 0).obj ⟨e.1.obj, e.2⟩, e.1.property⟩,
    ⟨Iso.refl _⟩⟩⟩

variable (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

/-- The chains of the points of the Grassmannian over an open with a chart with spinors. -/
def openChains : (chartedOpen V 𝒜 F hH).toBasedCategory ⥤ᵇ (chainsIn hL V).toBasedCategory where
  toFunctor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙
    (grassmannianChains hL 0).toFunctor) fun a => a.obj.property
  w := rfl

/-- **Maps of crystals on the chains over an open are those on the Grassmannian over it**, for a
class of targets that is closed under coproducts and loops. -/
theorem bijective_hoPullback_openChains_of_mem {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s)
    {𝒩 : Set ((Prestack.QCoh (chartedOpen V 𝒜 F hH).deRham : SSet.{u + 1}) _⦋0⦌)}
    (hsum : ∀ (J : Type u)
      (N : J → (Prestack.QCoh (chartedOpen V 𝒜 F hH).deRham : SSet.{u + 1}) _⦋0⦌)
      (N' : (Prestack.QCoh (chartedOpen V 𝒜 F hH).deRham : SSet.{u + 1}) _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N',
          Nonempty (Limits.IsColimit (Limits.Cofan.mk (hoObj N') c))) → N' ∈ 𝒩)
    (hloop : ∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩)
    {M N : (Prestack.QCoh (chainsIn hL V).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (openChains hL hH 𝒜 F)).app _ M ∈ leftOrthogonal _ 𝒩)
    (hN : (dmodPullback (openChains hL hH 𝒜 F)).app _ N ∈ 𝒩) :
    Function.Bijective ((hoPullback (openChains hL hH 𝒜 F)).map : (hoObj M ⟶ hoObj N) → _) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨B, hB, _, act, hact, hnat⟩ := exists_framesAction (hL := hL) (V := V) hV hs
  have := isEquivalence_openFrames (V := V) hL hH
  exact bijective_hoPullback_comp_elementsProj (framesIn hL V)
    (fun x _ p => exists_smooth_framesIn hL x p) B hB act hact hnat
    (r := (restrictPointsι (openGrassmannian H V) (isChartedIn V 𝒜 F) (isChartedIn.map hH)).comp
      (openFrames hL V)) (dmodPullback_comp_eq _ (openFrames hL V) ▸
        (isEquivalence_dmodPullback_of_isEquivalence _).comp (isEquivalence_chartedOpen hH))
    hsum hloop hM hN

/-- **Maps of perverse crystals on the chains over an open** are those on the Grassmannian over
it. -/
theorem bijective_hoPullback_openChains {s : Γ(X.left, V)} (hV : IsAffineOpen V)
    (hs : IsCoordinate X.hom s) {M N : (Prestack.QCoh (chainsIn hL V).deRham : SSet.{u + 1}) _⦋0⦌}
    (hM : (dmodPullback (openChains hL hH 𝒜 F)).app _ M ∈
      leftOrthogonal _ (perverseCoconnective (chartedOpen V 𝒜 F hH)))
    (hN : (dmodPullback (openChains hL hH 𝒜 F)).app _ N ∈
      perverseCoconnective (chartedOpen V 𝒜 F hH)) :
    Function.Bijective ((hoPullback (openChains hL hH 𝒜 F)).map : (hoObj M ⟶ hoObj N) → _) := by
  have h (N) := mem_perverseCoconnective_iff_hasChartBound (chartedOpen V 𝒜 F hH) N
  exact bijective_hoPullback_openChains_of_mem hL hH 𝒜 F hV hs
    (fun J N N' hN ⟨c, ⟨hc⟩⟩ => (h N').2 (hasChartBound_of_isColimit (fun j => (h _).1 (hN j)) hc))
    (fun N N' hN hN' => (h N').2 (((h N).1 hN).of_isSuspension hN')) hM hN

end SatakeTheory.LocalHecke

end
