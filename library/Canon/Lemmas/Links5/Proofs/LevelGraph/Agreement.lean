/-
Agreement of the two notions of intersection graphs.
-/
import Canon.Lemmas.Links5.Proofs.LevelGraph.Essential
import Canon.Lemmas.Links5.Proofs.LevelGraph.Punctured
import Canon.Lemmas.Links5.Proofs.LevelGraph.ToSphere

/-!
# Agreement of the two notions of intersection graphs

Two knots in the 3-sphere with a common exterior, or in two closed 3-manifolds, have levels:
collared spheres that meet a tube about the knot in meridian discs.  The private notions of good
levels and of the labelled graphs of their intersection live on these spheres, the official ones on
the meridional surfaces that they leave in the exterior.  They agree: the surfaces of transverse
levels meet essentially exactly when the levels are good, and the labelled graphs are the same.

## Main results

* `Links5.LevelGraph.exists_isPunctured`: the meridional surfaces in the common exterior.
* `Links5.LevelGraph.meetEssentially_sphere`, `Links5.LevelGraph.exists_goodLevels_sphere`: good
  levels in the 3-sphere.
* `Links5.LevelGraph.exists_intersectionGraphs_sphere`: the labelled graphs of good levels in the
  3-sphere.

For levels in closed 3-manifolds these are `Links5.LevelGraph.meetEssentially`,
`Links5.LevelGraph.exists_goodLevels` and `Links5.LevelGraph.exists_intersectionGraphs`.
-/

open Set Topology Metric Function
open Canon (coreCircle SphereThree)
open Canon.SpherePair (Gluing)
open Canon.GordonLuecke (SphereLevel SurgeryPair)
open Published5 (IsTube MeridionalSurface)
open Published5.MeridionalSurface (MeetEssentially IntersectionGraphs)
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

noncomputable section

namespace Links5.LevelGraph

/-- **Two sphere levels have meridional surfaces in the common exterior.** -/
theorem exists_isPunctured (S : Gluing) (L : Canon.SpherePair.SphereLevel S.tube)
    (L' : Canon.SpherePair.SphereLevel S.dualTube) :
    ∃ (P : MeridionalSurface (halfTube S.tube) (IsTube.Exterior (halfTube S.tube)))
      (Q : MeridionalSurface (halfTube S.dualTube) (IsTube.Exterior (halfTube S.tube))),
      IsPunctured (fun x : IsTube.Exterior (halfTube S.tube) => (x : S.source.carrier)) L P ∧
        IsPunctured (fun x : IsTube.Exterior (halfTube S.tube) => S.map x) L' Q :=
  ⟨_, _,
    isPunctured_pullSurface S.tube_isOpenEmbedding S.tube_isLocalDiffeomorph L (Homeomorph.refl _),
    isPunctured_pullSurface S.dualTube_isOpenEmbedding S.dualTube_isLocalDiffeomorph L'
      (exteriorMap S)⟩

section Sphere

variable {S : SurgeryPair}

/-- A level of the knot in the 3-sphere as a level of the gluing. -/
def knotLevel (L : SphereLevel S.tube) : Canon.SpherePair.SphereLevel (toGluing S).tube :=
  toLevel S.seifert.1.isOpenEmbedding.continuous L

/-- A level of the dual knot in the 3-sphere as a level of the gluing. -/
def dualLevel (L' : SphereLevel S.dualTube) : Canon.SpherePair.SphereLevel (toGluing S).dualTube :=
  toLevel S.dual_seifert.1.isOpenEmbedding.continuous L'

variable {X : Type*} [TopologicalSpace X] {e : X → (toGluing S).source.carrier}
  {P : MeridionalSurface (halfTube (toGluing S).tube) X}
  {Q : MeridionalSurface (halfTube (toGluing S).dualTube) X}

/-- **The meridional surfaces of good levels in the 3-sphere meet essentially.** -/
theorem meetEssentially_sphere (L : S.GoodLevels) (hP : IsPunctured e (knotLevel L.level) P)
    (hQ : IsPunctured (fun x => (toGluing S).map (e x)) (dualLevel L.dualLevel) Q) :
    MeetEssentially P Q :=
  meetEssentially (toGoodLevels L) hP hQ

/-- **Transverse levels in the 3-sphere are good if their meridional surfaces meet
essentially.** -/
theorem exists_goodLevels_sphere {L : SphereLevel S.tube} {L' : SphereLevel S.dualTube}
    (h : ∀ x ∉ coreCircle S.tube, L.side x = 0 → L'.side (S.map x) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (L.side y, L'.side (S.map y))) x))
    (hP : IsPunctured e (knotLevel L) P)
    (hQ : IsPunctured (fun x => (toGluing S).map (e x)) (dualLevel L') Q)
    (hPQ : MeetEssentially P Q) : ∃ G : S.GoodLevels, G.level = L ∧ G.dualLevel = L' := by
  obtain ⟨G, hG, hG'⟩ := exists_goodLevels hP hQ hPQ fun x hx h0 h1 =>
    have h0' := (side_toLevel_eq_zero_iff _ L x).1 h0
    have h1' := (side_toLevel_eq_zero_iff _ L' (S.map x)).1 h1
    surjective_mfderiv_toLevel _ L S.dual_seifert.1.isOpenEmbedding.continuous L'
      ((S.isReciprocalGluing.isLocalDiffeomorphAt hx).mdifferentiableAt (by simp)) h0' h1'
      (h x hx h0' h1')
  exact ⟨ofGoodLevels L L' h G hG hG', rfl, rfl⟩

/-- **The labelled graphs of good levels in the 3-sphere are the intersection graphs of their
meridional surfaces.** -/
theorem exists_intersectionGraphs_sphere {L : S.GoodLevels} (D : L.Drawing)
    (hP : IsPunctured e (knotLevel L.level) P)
    (hQ : IsPunctured (fun x => (toGluing S).map (e x)) (dualLevel L.dualLevel) Q) :
    ∃ G : IntersectionGraphs P Q (ZMod L.level.points.card) (ZMod L.dualLevel.points.card)
      (S.framing.natAbs * L.dualLevel.points.card) (S.framing.natAbs * L.level.points.card),
        IsReading (-S.framing) G.graph D.knotMap ∧ IsReading S.framing G.dual D.dualMap :=
  exists_intersectionGraphs (toDrawing D) hP hQ

end Sphere

end Links5.LevelGraph

end
