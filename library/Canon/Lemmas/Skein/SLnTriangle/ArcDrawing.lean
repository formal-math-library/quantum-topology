/-
Arcs of the thickened half-plane given by coordinates, as webs, and their deformations.
-/
import Canon.Lemmas.SLnSkein.WebCurve
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Canon.Lemmas.Skein.SLnCut.ModelCurve

/-!
# Arcs of the thickened half-plane in coordinates

An arc is given by its position `g` and its framing `φ` on `[0, 1]`, both in the coordinates
`EuclideanSpace ℝ (Fin 2) × ℝ` of the thickened half-plane.

## Main definitions

* `Skein.SLnTriangle.IsArcDrawing g φ`: the arc is an edge between two end points on the wall.
* `Skein.SLnTriangle.arcWeb`: the web that it gives, with two states.

## Main results

* `Skein.SLnTriangle.arcWeb_eq_of_framing`: rescaled framings give the same web.
* `Skein.SLnTriangle.isotopic_arcWeb`: a family of arcs gives an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SLnTriangle

open WebPicture

/-- The position `g` and the framing `φ` on `[0, 1]` draw an edge of the thickened half-plane
between two end points on the wall at different heights, with upward vertical framing there. -/
structure IsArcDrawing (g φ : ℝ → ModelVec) : Prop where
  /-- The position is smooth. -/
  smooth : ContDiffOn ℝ ∞ g (Icc 0 1)
  /-- The framing is continuous. -/
  continuous_framing : ContinuousOn φ (Icc 0 1)
  /-- The ends lie over the boundary line. -/
  ends : ∀ b, (g (endTime b)).1 0 = 0
  /-- The other points lie over the interior. -/
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (g t).1 0
  /-- The two ends have different heights. -/
  height_ne : (g 0).2 ≠ (g 1).2
  /-- The arc is embedded. -/
  injOn : InjOn g (Icc 0 1)
  /-- The framing is independent of the velocity. -/
  independent : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![derivWithin g (Icc 0 1) t, φ t]
  /-- At the ends the framing is upward vertical. -/
  upward : ∀ b, ∃ r : ℝ, 0 < r ∧ φ (endTime b) = (0, r)

/-- The times of the ends lie in `[0, 1]`. -/
theorem endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

namespace IsArcDrawing

variable {g φ : ℝ → ModelVec}

/-- The first coordinate of an arc is not negative. -/
theorem nonneg (hA : IsArcDrawing g φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ (g t).1 0 := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    exact (hA.ends false).symm.le
  rcases eq_or_lt_of_le ht.2 with h' | h'
  · subst h'
    exact (hA.ends true).symm.le
  exact (hA.interior t ⟨h, h'⟩).le

/-- The velocity of the edge is the derivative of the position. -/
theorem velocity_eq (hA : IsArcDrawing g φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    @Eq ModelVec (curveVelocity (modelCurve g φ) (Icc 0 1) t) (derivWithin g (Icc 0 1) t) :=
  curveVelocity_modelCurve ((hA.smooth t ht).differentiableWithinAt (by simp))
    (fun _ h => hA.nonneg h) ht

/-- The coordinates of the point of the arc at a time. -/
theorem coe_fst (hA : IsArcDrawing g φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (modelPoint (g t)).1.1 = (g t).1 :=
  congrArg Prod.fst (coe_modelPoint (hA.nonneg ht))

/-- The ends of the edge are on the wall. -/
theorem endFrame_boundary (hA : IsArcDrawing g φ) (x : Fin 1 × Bool) :
    (endFrame (fun _ : Fin 1 => modelCurve g φ) x).proj.1 ∈
      (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [mem_boundary_halfPlane]
  show (modelPoint (g (endTime x.2))).1.1 0 = 0
  rw [hA.coe_fst (endTime_mem _)]
  exact hA.ends x.2

/-- An arc drawing is an edge of a web. -/
theorem isWebParam (hA : IsArcDrawing g φ) (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ →
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
      (fun _ : Fin 1 => modelCurve g φ) := by
  refine ⟨fun i => i.elim0, fun _ => ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' h => Or.inl ?_,
    fun x _ => ?_, fun x y _ _ _ h => ?_, fun x hx => ?_⟩
  · exact contMDiffOn_modelPoint_comp hA.smooth fun t ht => hA.nonneg ht
  · exact continuousOn_modelCurve hA.smooth.continuousOn hA.continuous_framing
  · have h := hA.independent t ht
    rw [← hA.velocity_eq ht] at h
    exact h
  · rw [mem_interior_halfPlane]
    show 0 < (modelPoint (g t)).1.1 0
    rw [hA.coe_fst (Ioo_subset_Icc_self ht)]
    exact hA.interior t ht
  · exact ⟨Subsingleton.elim _ _, hA.injOn ht ht' <|
      modelPoint_injOn (hA.nonneg ht) (hA.nonneg ht') h⟩
  · obtain ⟨r, hr, h⟩ := hA.upward x.2
    exact ⟨r, hr, h⟩
  · obtain ⟨i, b⟩ := x
    obtain ⟨i', b'⟩ := y
    obtain rfl := Subsingleton.elim i i'
    have h' : (g (endTime b)).2 = (g (endTime b')).2 := h
    cases b <;> cases b'
    · rfl
    · exact absurd h' hA.height_ne
    · exact absurd h'.symm hA.height_ne
    · rfl
  · exact absurd (hA.endFrame_boundary x)
      (by rwa [← ModelWithCorners.compl_interior, mem_compl_iff, not_not])

/-- The web of an arc, with the state `s` at its tail and `t` at its head. -/
def arcWeb (hA : IsArcDrawing g φ) {n : ℕ} (s t : Fin n) :
    FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => modelCurve g φ)
  vertices := webVertices (fun _ : Fin 1 => modelCurve g φ)
  states := webStates (fun _ : Fin 1 => modelCurve g φ) fun _ b => bif b then t else s
  exists_param := ⟨_, _, _, _, _, hA.isWebParam n, rfl, rfl, rfl⟩

/-- The oriented framed points of the web of an arc. -/
theorem frames_arcWeb (hA : IsArcDrawing g φ) {n : ℕ} (s t : Fin n) :
    (hA.arcWeb s t).frames = framedPoints (modelCurve g φ) (Icc 0 1) := by
  show (⋃ i : Fin 0, _) ∪ (⋃ _ : Fin 1, framedPoints (modelCurve g φ) (Icc 0 1)) = _
  rw [iUnion_of_empty, empty_union, iUnion_const]

/-- The web of an arc has no vertex. -/
theorem vertices_arcWeb (hA : IsArcDrawing g φ) {n : ℕ} (s t : Fin n) :
    (hA.arcWeb s t).vertices = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, x, hx⟩ => ?_
  have h := hA.endFrame_boundary x
  rw [hx, ← ModelWithCorners.compl_interior] at h
  exact h hp

end IsArcDrawing

variable {g g' φ φ' : ℝ → ModelVec} {n : ℕ}

/-- Arcs with the same position and with framings that differ by positive factors give the same
web. -/
theorem arcWeb_eq_of_framing (hA : IsArcDrawing g φ) (hA' : IsArcDrawing g' φ')
    (hg : EqOn g' g (Icc 0 1)) {b : ℝ → ℝ} (hb : ∀ r ∈ Icc (0 : ℝ) 1, 0 < b r)
    (hφ : ∀ r ∈ Icc (0 : ℝ) 1, φ' r = b r • φ r) (s t : Fin n) :
    hA'.arcWeb s t = hA.arcWeb s t := by
  have hp : ∀ r ∈ Icc (0 : ℝ) 1, (modelCurve g' φ' r).proj = (modelCurve g φ r).proj :=
    fun r hr => congrArg modelPoint (hg hr)
  have he : ∀ x, (endFrame (fun _ : Fin 1 => modelCurve g' φ') x).proj =
      (endFrame (fun _ : Fin 1 => modelCurve g φ) x).proj := fun x => hp _ (endTime_mem x.2)
  refine FramedWeb.ext ?_ ?_ ?_
  · rw [hA'.frames_arcWeb, hA.frames_arcWeb]
    refine framedPoints_eq_of_framing (a := fun _ => 0) hb hp fun r hr => ?_
    exact (hφ r hr).trans ((congrArg (b r • φ r + ·) (zero_smul ℝ _)).trans (add_zero _)).symm
  · rw [hA'.vertices_arcWeb, hA.vertices_arcWeb]
  · funext k
    ext p
    simp only [IsArcDrawing.arcWeb, webStates, mem_ofPred_eq, he]

/-- A family of arcs gives an isotopy between the webs of its first and of its last member. -/
theorem isotopic_arcWeb {G Φ : ℝ → ℝ → ModelVec}
    (hG : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hΦ : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, IsArcDrawing (G u) (Φ u)) (s t : Fin n) :
    ((hA 0 ⟨le_rfl, zero_le_one⟩).arcWeb s t).Isotopic
      ((hA 1 ⟨zero_le_one, le_rfl⟩).arcWeb s t) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hm : MapsTo (fun p : ℝ × ℝ => (σ p.1, p.2)) (univ ×ˢ Icc (0 : ℝ) 1)
      (Icc 0 1 ×ˢ Icc 0 1) := fun p hp => ⟨hσ p.1, hp.2⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hG' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => G (σ p.1) p.2) (univ ×ˢ Icc 0 1) :=
    hG.comp hs.contDiffOn hm
  refine .rel _ _ ⟨0, 1, fun _ => Fin.elim0, fun u _ => modelCurve (G (σ u)) (Φ (σ u)),
    fun _ b => bif b then t else s, fun i => i.elim0, fun _ => ⟨?_, ?_⟩,
    fun u _ => (hA _ (hσ u)).isWebParam n, ?_⟩
  · exact contMDiffOn_modelPoint_comp hG' fun p hp => (hA _ (hσ p.1)).nonneg hp.2
  · exact continuousOn_modelCurve hG'.continuousOn (hΦ.comp hs.continuous.continuousOn hm)
  · simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Skein.SLnTriangle

end
