import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# Pictures on bordisms in new positions

When the positions of a framed bordism in `ℝ^∞` are changed by a map with a smooth inverse on the
image, the pictures on it go along.

## Main results

* `Supplements.IsPicture.image`: the picture on the bordism in its new position.
-/

open scoped ContDiff Matrix Topology
open Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l : ℕ} {k : Fin 3 → ℕ} {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)}
  {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}

/-- The map `Φ` of graphs changes the positions of a family of framed bordisms with the graph `G`
and keeps times, parameters and frames; the map `b` is a left inverse on the points, each of whose
coordinates is a smooth function of finitely many, compatibly with the vectors. -/
structure IsRepositioning (G : Set (FramedGraph l)) (Φ : FramedGraph l → FramedGraph l)
    (φ b : TotalInf 3 l → TotalInf 3 l) : Prop where
  point : ∀ w ∈ G, (Φ w).1.1 = φ w.1.1
  time : ∀ w ∈ G, (Φ w).1.2.2 = w.1.2.2
  frame : ∀ w ∈ G, (Φ w).2 = w.2
  snd_eq : ∀ x, (φ x).2 = x.2
  continuous_inverse : Continuous b
  inverse_apply : ∀ x ∈ FramedGraph.support G, b (φ x) = x
  smooth : ∀ r, ∃ (R : ℕ) (B : Ambient R 3 l → Ambient r 3 l), ContDiff ℝ ∞ B ∧
    (∀ y, headPoint r (b y) = B (headPoint R y)) ∧
    ∀ w ∈ G, fderiv ℝ B (headPoint R (φ w.1.1)) (headVector l R (Φ w).1.2) =
      headVector l r w.1.2

namespace IsRepositioning

variable {Φ : FramedGraph l → FramedGraph l} {φ b : TotalInf 3 l → TotalInf 3 l}
  (h : IsRepositioning G Φ φ b)

include h

/-- The points of the bordism in its new position. -/
theorem support_image : FramedGraph.support (Φ '' G) = φ '' FramedGraph.support G := by
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w.1.1, ⟨w, hw, rfl⟩, (h.point w hw).symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, h.point w hw⟩

/-- The new positions determine the old points. -/
theorem injOn : Set.InjOn φ (FramedGraph.support G) :=
  Set.LeftInvOn.injOn (f₁' := b) h.inverse_apply

/-- Over the new position of a point lie the old pairs of an image and a path. -/
theorem mem_image_iff (hP : ∀ z ∈ P, z.1 ∈ FramedGraph.support G) {x : TotalInf 3 l}
    (hx : x ∈ FramedGraph.support G) (u) :
    (φ x, u) ∈ (fun z : PicturePoint l => (φ z.1, z.2)) '' P ↔ (x, u) ∈ P := by
  constructor
  · rintro ⟨z, hz, e⟩
    have e₁ : z.1 = x := h.injOn (hP z hz) hx (congrArg Prod.fst e)
    have e₂ : z.2 = u := congrArg Prod.snd e
    exact e₁ ▸ e₂ ▸ hz
  · exact fun hu => ⟨_, hu, rfl⟩

end IsRepositioning

/-- **The picture on a bordism in its new position.** -/
theorem IsPicture.image {Φ : FramedGraph l → FramedGraph l} {φ b : TotalInf 3 l → TotalInf 3 l}
    (h : IsPicture J θ I G P) (hΦ : IsRepositioning G Φ φ b) :
    IsPicture J θ I (Φ '' G) ((fun z : PicturePoint l => (φ z.1, z.2)) '' P) := by
  have hcut : ∀ i x, InCut I i (φ x) ↔ InCut I i x := fun i x => by
    rw [InCut, InCut, hΦ.snd_eq]
  have htarget : ∀ z : PicturePoint l, PicturePoint.target θ (φ z.1, z.2) = z.target θ :=
    fun z => by rw [PicturePoint.target, PicturePoint.target, hΦ.snd_eq]
  refine ⟨?support, ?smooth, ?mapsTo, ?det_pos, ?path_one, ?submersion, ?singular, ?avoids, ?cut,
    ?collapse⟩
  case support =>
    rintro _ ⟨z, hz, rfl⟩
    rw [hΦ.support_image]
    exact ⟨_, h.support z hz, rfl⟩
  case smooth =>
    rintro _ ⟨z, hz, rfl⟩
    have hzG := h.support z hz
    obtain ⟨r, ψ, A, hψ, hA, hloc, hd⟩ := h.smooth z hz
    obtain ⟨R, B, hB, hbB, hBd⟩ := hΦ.smooth r
    have hbz : b (φ z.1) = z.1 := hΦ.inverse_apply _ hzG
    have hBz : B (headPoint R (φ z.1)) = headPoint r z.1 := by rw [← hbB, hbz]
    refine ⟨R, fun e => ψ (B e), fun y => A (b y), ?_, ?_, ?_, ?_⟩
    · filter_upwards [hB.continuous.continuousAt.eventually (hBz ▸ hψ)] with e he
      exact he.comp e hB.contDiffAt
    · exact ContinuousAt.comp (g := A) (hbz ▸ hA) hΦ.continuous_inverse.continuousAt
    · have hc := hΦ.continuous_inverse.continuousAt (x := φ z.1)
      rw [ContinuousAt, hbz] at hc
      filter_upwards [hc.eventually hloc] with y hy hyG u
      rw [hΦ.support_image] at hyG
      obtain ⟨x, hx, rfl⟩ := hyG
      rw [hΦ.inverse_apply x hx] at hy
      rw [hΦ.mem_image_iff h.support hx, hy hx, ← hbB, hΦ.inverse_apply x hx]
    · rintro _ ⟨w, hw, rfl⟩ hwz
      have hwz' : w.1.1 = z.1 :=
        hΦ.injOn ⟨w, hw, rfl⟩ hzG ((hΦ.point w hw).symm.trans hwz)
      have hψz : HasFDerivAt ψ (fderiv ℝ ψ (headPoint r z.1)) (B (headPoint R (φ z.1))) :=
        hBz ▸ (hψ.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
      have hc : fderiv ℝ (fun e => ψ (B e)) (headPoint R (φ z.1)) = _ :=
        (hψz.comp (headPoint R (φ z.1)) (hB.differentiable (by simp) _).hasFDerivAt).fderiv
      have hv := hBd w hw
      rw [hwz'] at hv
      change fderiv ℝ (fun e => ψ (B e)) (headPoint R (φ z.1)) (headVector l R (Φ w).1.2) = _
      rw [hc, ContinuousLinearMap.comp_apply, hv, hd w hw hwz', frameValue, frameValue,
        hΦ.frame w hw]
  case mapsTo =>
    rintro _ ⟨z, hz, rfl⟩
    exact (htarget z).symm ▸ h.mapsTo z hz
  case det_pos =>
    rintro _ ⟨z, hz, rfl⟩
    exact h.det_pos z hz
  case path_one =>
    rintro _ ⟨z, hz, rfl⟩
    exact h.path_one z hz
  case submersion =>
    rintro _ ⟨z, hz, rfl⟩
    exact h.submersion z hz
  case singular =>
    rintro _ ⟨z, hz, rfl⟩ h0
    exact (htarget z).symm ▸ h.singular z hz h0
  case avoids =>
    rintro _ ⟨z, hz, rfl⟩
    rw [hcut, hcut]
    exact h.avoids z hz
  case cut =>
    rintro _ ⟨z, hz, rfl⟩ hz2
    obtain ⟨h₁, h₂, h₃⟩ := h.cut z hz ((hcut 2 z.1).1 hz2)
    refine ⟨(htarget z).symm ▸ h₁, ?_, fun u => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ hwz hw2
      rw [frameValue, hΦ.frame w hw]
      refine h₂ w hw (hΦ.injOn ⟨w, hw, rfl⟩ (h.support z hz) ((hΦ.point w hw).symm.trans hwz)) ?_
      rwa [hΦ.time w hw] at hw2
    · obtain ⟨w, hw, hwz, hw2, hu⟩ := h₃ u
      refine ⟨_, ⟨w, hw, rfl⟩, (hΦ.point w hw).trans (congrArg φ hwz), ?_, ?_⟩
      · rw [hΦ.time w hw, hw2]
      · rw [frameValue, hΦ.frame w hw]
        exact hu
  case collapse =>
    intro y hy hoff O hO hslab
    rw [hΦ.support_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hc := hΦ.continuous_inverse.continuousAt (x := φ x)
    rw [ContinuousAt, hΦ.inverse_apply x hx] at hc
    filter_upwards [hc.eventually (h.collapse x hx
      (fun z hz hzx => hoff _ ⟨z, hz, rfl⟩ (congrArg φ hzx)) O hO hslab)] with y hy'
    rintro _ ⟨z, hz, rfl⟩ hzy
    rw [htarget]
    refine hy' z hz ?_
    rw [← hzy]
    exact (hΦ.inverse_apply _ (h.support z hz)).symm

end Supplements
