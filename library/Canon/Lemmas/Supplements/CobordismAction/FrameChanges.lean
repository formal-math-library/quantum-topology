import Canon.Lemmas.Supplements.CobordismAction.PictureFunctor

/-!
# Changes of the framing of bordisms with pictures

The framing of a bordism can be followed by any continuous family of regular matrices.  If the
bordism has a picture, the paths that join the derivative of the picture to the identity must change
along with the framing.  Here this is done for matrices and paths that depend on the points of the
picture and do nothing near the intervals of the first two directions of the cell.  The change is
natural in the family, the intervals and the number of bordisms.

## Main definitions

* `Supplements.IsFrameChange B N`: the matrices `B` and the paths `N` are a change of the framing
  and of the paths of a picture.
* `Supplements.PictureTuple.turned`: the bordisms with pictures after the change.
-/

open scoped ContDiff Matrix Topology
open CategoryTheory Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' : Fin 3 → ℕ}

section Turn

/-- The framing at the point `x` followed by the matrix `B x`. -/
def turnFrame (B : TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ) (w : FramedGraph l) : FramedGraph l :=
  (w.1, TotalSpace.mk' _ w.2.proj (WithLp.toLp 2 (B w.1.1 *ᵥ frameValue w)))

/-- The unit matrices change nothing. -/
theorem turnFrame_one (w : FramedGraph l) : turnFrame 1 w = w := by
  refine Prod.ext rfl ?_
  simp [turnFrame, frameValue]

/-- Turning the frames changes no points. -/
theorem support_image_turnFrame (B : TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ)
    (G : Set (FramedGraph l)) :
    FramedGraph.support (turnFrame B '' G) = FramedGraph.support G :=
  Set.image_image _ _ _

/-- The linear automorphism of `ℝ³` of a regular matrix. -/
def matrixEquiv {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : IsUnit A.det) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (WithLp.linearEquiv 2 ℝ _).trans ((Matrix.toLinearEquiv' A (A.invertibleOfIsUnitDet hA)).trans
    (WithLp.linearEquiv 2 ℝ _).symm)

/-- The framing of a family of bordisms can be followed by a continuous family of regular
matrices. -/
theorem exists_turnFrame {r : ℕ} (σ : StrSimplex (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l)
    {B : TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ}
    (hB : ContinuousOn B (FramedGraph.support σ.graphInf))
    (hdet : ∀ x ∈ FramedGraph.support σ.graphInf, IsUnit (B x).det) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin 3))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) r 3 3 k l, τ.I = σ.I ∧
      τ.graphInf = turnFrame B '' σ.graphInf := by
  have hs : ∀ x : σ.M, x.1.toInf ∈ FramedGraph.support σ.graphInf := fun x =>
    ⟨_, ⟨⟨(x.1, 0), x.2, Submodule.zero_mem _⟩, rfl⟩, rfl⟩
  refine ⟨StrSimplex.ofContinuous σ.toPBordSimplex σ.base σ.continuous_base
    (fun x => (σ.triv x).trans (matrixEquiv (hdet _ (hs x)))) ?_, rfl, ?_⟩
  · have hi : Continuous (Total.toInf : Total r 3 l → TotalInf 3 l) := by
      refine (continuous_pi fun i => ?_).prodMk continuous_snd
      unfold extendZero
      split
      · exact (continuous_apply _).comp continuous_fst
      · exact continuous_const
    have h₁ : Continuous fun p : verticalBundle σ.M => B p.1.1.toInf :=
      hB.comp_continuous (hi.comp (continuous_fst.comp continuous_subtype_val))
        fun p => hs ⟨_, p.2.1⟩
    have h₂ : Continuous fun p : verticalBundle σ.M => WithLp.ofLp (σ.total p).snd :=
      (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp
        ((Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin 3))).continuous.comp
          σ.continuous_triv))
    rw [(Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin 3))).continuous_iff]
    exact (continuous_const (y := PUnit.unit)).prodMk
      ((PiLp.continuous_toLp 2 _).comp (h₁.matrix_mulVec h₂))
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨-, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, rfl⟩

/-- A tuple of framed bordisms whose framings are followed by continuous families of regular
matrices. -/
def turnTuple (p : FramedTuple m k l) (B : Fin m → TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ)
    (hB : ∀ β, ContinuousOn (B β) (FramedGraph.support (p.1.2 β)))
    (hdet : ∀ β, ∀ x ∈ FramedGraph.support (p.1.2 β), IsUnit (B β x).det) : FramedTuple m k l :=
  ⟨(p.1.1, fun β => turnFrame (B β) '' p.1.2 β), by
    obtain ⟨⟨r, h⟩, hdisj⟩ := p.2
    refine ⟨⟨r, fun β => ?_⟩, fun β β' hββ' => ?_⟩
    · obtain ⟨ρ, hI, hG⟩ := h β
      obtain ⟨τ, hτI, hτG⟩ := exists_turnFrame ρ (hG ▸ hB β) (hG ▸ hdet β)
      exact ⟨τ, hτI.trans hI, hτG.trans (congrArg _ hG)⟩
    · exact (congrArg₂ Disjoint (support_image_turnFrame (B β) (p.1.2 β))
        (support_image_turnFrame (B β') (p.1.2 β'))).mpr (hdisj hββ')⟩

/-- Turning the frames of a family pulled back along a map of simplices. -/
theorem preimage_image_turnFrame (f : Fin (l' + 1) → Fin (l + 1))
    (B : TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ) (G : Set (FramedGraph l)) :
    GraphInf.map f ⁻¹' (turnFrame B '' G) =
      turnFrame (fun x => B (TotalInf.map f x)) '' (GraphInf.map f ⁻¹' G) := by
  ext w
  constructor
  · rintro ⟨w₀, hw₀, h⟩
    have h₁ : w₀.1 = (GraphInf.map f w).1 := congrArg (fun w => w.1) h
    have h₂ : GraphInf.map f ((w.1, w₀.2) : FramedGraph l') = w₀ := Prod.ext h₁.symm rfl
    refine ⟨(w.1, w₀.2), h₂.symm ▸ hw₀, Prod.ext rfl ?_⟩
    have h₃ : (turnFrame B w₀).2 = w.2 := congrArg (fun w => w.2) h
    rw [← h₃, ← h₂]
    rfl
  · rintro ⟨w₀, hw₀, rfl⟩
    exact ⟨_, hw₀, rfl⟩

/-- The turned frames depend only on the matrices at the points of the bordism. -/
theorem image_turnFrame_congr {B B' : TotalInf 3 l → Matrix (Fin 3) (Fin 3) ℝ}
    {G : Set (FramedGraph l)} (h : ∀ w ∈ G, B w.1.1 = B' w.1.1) :
    turnFrame B '' G = turnFrame B' '' G :=
  Set.image_congr fun w hw => by rw [turnFrame, h w hw, turnFrame]

end Turn

section Picture

variable {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)} {I : ∀ i : Fin 3, IntSimplex (k i) l}
  {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}

/-- The point of space under a point of a picture depends continuously on it. -/
theorem continuous_target (θ : Fin (l + 1) →o Fin (J.dim + 1)) :
    Continuous (PicturePoint.target θ) :=
  (continuous_fst.comp continuous_snd).prodMk ((ExtSimplex.continuous_map θ).comp
    (continuous_snd.comp (continuous_snd.comp continuous_fst)))

/-- A picture has one image and one path over every point. -/
theorem IsPicture.snd_eq (hP : IsPicture J θ I G P) {z z' : PicturePoint l}
    (hz : z ∈ P) (hz' : z' ∈ P) (h : z'.1 = z.1) : z' = z := by
  obtain ⟨r, ψ, A, -, -, hloc, -⟩ := hP.smooth z hz
  have key := hloc.self_of_nhds (hP.support z hz)
  exact Prod.ext h (((key z'.2).1 (h ▸ hz')).trans ((key z.2).1 hz).symm)

/-- Near a point of a picture the points of the picture depend continuously on those of the
bordism. -/
theorem IsPicture.exists_section (hP : IsPicture J θ I G P)
    {z : PicturePoint l} (hz : z ∈ P) :
    ∃ (r : ℕ) (ψ : Ambient r 3 l → Fin 3 → ℝ) (p : TotalInf 3 l → PicturePoint l),
      (∀ᶠ e in 𝓝 (headPoint r z.1), ContDiffAt ℝ ∞ ψ e) ∧ ContinuousAt p z.1 ∧ p z.1 = z ∧
      (∀ x, (p x).1 = x ∧ (p x).2.1 = ψ (headPoint r x)) ∧
      (∀ᶠ x in 𝓝 z.1, x ∈ FramedGraph.support G → p x ∈ P) ∧
      ∀ w ∈ G, w.1.1 = z.1 →
        fderiv ℝ ψ (headPoint r z.1) (headVector l r w.1.2) = z.2.2 0 *ᵥ frameValue w := by
  obtain ⟨r, ψ, A, hψ, hA, hzA, hloc, hd⟩ := hP.exists_graph hz
  exact ⟨r, ψ, fun x => (x, ψ (headPoint r x), A x), hψ,
    continuousAt_id.prodMk ((ContinuousAt.comp (g := ψ) hψ.self_of_nhds.continuousAt
      (continuous_headPoint r).continuousAt).prodMk hA), Prod.ext rfl hzA.symm,
    fun x => ⟨rfl, rfl⟩, hloc.mono fun x hx h => (hx h _).2 rfl, hd⟩

end Picture

/-- The matrices `B` follow the framing of a bordism with the picture `P`, and the paths `N` take
the place of the paths of the picture, over the cell `J`. -/
structure IsFrameChange (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (P : Set (PicturePoint l))
    (B : PicturePoint l → Matrix (Fin 3) (Fin 3) ℝ)
    (N : PicturePoint l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)) : Prop where
  /-- The matrices depend continuously on the point. -/
  continuousAt_frame : ∀ z ∈ P, ContinuousAt B z
  /-- The paths depend continuously on the point. -/
  continuousAt_path : ∀ z ∈ P, ContinuousAt N z
  /-- The matrices are regular. -/
  isUnit_det : ∀ z ∈ P, IsUnit (B z).det
  /-- The new path begins at the derivative of the picture, written in the new framing. -/
  path_zero : ∀ z ∈ P, N z 0 * B z = z.2.2 0
  /-- After the time zero the new paths run through matrices of positive determinant. -/
  det_pos : ∀ z ∈ P, ∀ t, 0 < t → 0 < (N z t).det
  /-- The new paths end at the identity. -/
  path_one : ∀ z ∈ P, N z 1 = 1
  /-- Next to the intervals of the first two directions the framing is kept. -/
  exists_isOpen : ∃ O, IsOpen O ∧ (∀ y ∈ boxFamily J.I, J.InSlab 0 y ∨ J.InSlab 1 y → y ∈ O) ∧
    ∀ z ∈ P, z.target θ ∈ O → B z = 1

section Turn

variable (B : PicturePoint l → Matrix (Fin 3) (Fin 3) ℝ)
  (N : PicturePoint l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ))

open Classical in
/-- The matrix at the point `x` when the picture has there the images and paths in `S`, of which
there is one at most. -/
def frameAt (x : TotalInf 3 l)
    (S : Set ((Fin 3 → ℝ) × C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ))) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if h : S.Nonempty then B (x, h.some) else 1

/-- The matrices that follow the framing of a bordism with the picture `P`. -/
def frameOver (P : Set (PicturePoint l)) (x : TotalInf 3 l) : Matrix (Fin 3) (Fin 3) ℝ :=
  frameAt B x {u | (x, u) ∈ P}

/-- A point of a picture with its new path. -/
def withPath (z : PicturePoint l) : PicturePoint l :=
  (z.1, z.2.1, N z)

variable {B N} {J : Cell} {θ : Fin (l + 1) →o Fin (J.dim + 1)} {I : ∀ i : Fin 3, IntSimplex (k i) l}
  {G : Set (FramedGraph l)} {P P' : Set (PicturePoint l)}

/-- The matrix at a point with a picture. -/
theorem frameOver_eq (hP : IsPicture J θ I G P) {z : PicturePoint l} (hz : z ∈ P) :
    frameOver B P z.1 = B z := by
  have h : {u | (z.1, u) ∈ P}.Nonempty := ⟨z.2, hz⟩
  rw [frameOver, frameAt, dif_pos h, hP.snd_eq hz h.some_mem rfl]

/-- Off the picture the framing is kept. -/
theorem frameOver_eq_one {x : TotalInf 3 l} (hx : ∀ z ∈ P, z.1 ≠ x) : frameOver B P x = 1 :=
  dif_neg fun ⟨_, hu⟩ => hx _ hu rfl

/-- The matrix at a point depends only on the points of the picture over it. -/
theorem frameOver_congr {x : TotalInf 3 l} (h : ∀ u, (x, u) ∈ P ↔ (x, u) ∈ P') :
    frameOver B P x = frameOver B P' x :=
  congrArg (frameAt B x) (Set.ext h)

namespace IsFrameChange

/-- The matrices that follow the framing are regular. -/
theorem isUnit_det_frameOver (h : IsFrameChange J θ P B N) (hP : IsPicture J θ I G P)
    (x : TotalInf 3 l) : IsUnit (frameOver B P x).det := by
  by_cases hx : ∃ z ∈ P, z.1 = x
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [frameOver_eq hP hz]
    exact h.isUnit_det z hz
  · rw [frameOver_eq_one fun z hz hzx => hx ⟨z, hz, hzx⟩]
    simp

/-- The matrices that follow the framing depend continuously on the point of the bordism. -/
theorem continuousOn_frameOver (h : IsFrameChange J θ P B N) (hP : IsPicture J θ I G P) :
    ContinuousOn (frameOver B P) (FramedGraph.support G) := by
  intro x hx
  by_cases hxP : ∃ z ∈ P, z.1 = x
  · obtain ⟨z, hz, rfl⟩ := hxP
    obtain ⟨_, _, p, -, hp, hpz, hpx, hpP, -⟩ := hP.exists_section hz
    refine (ContinuousAt.comp (g := B) (hpz.symm ▸ h.continuousAt_frame z hz)
      hp).continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds hpP, self_mem_nhdsWithin] with x' h₁ h₂
      simpa [(hpx x').1] using frameOver_eq (B := B) hP (h₁ h₂)
    · simpa [(hpx z.1).1] using frameOver_eq (B := B) hP (hpP.self_of_nhds hx)
  · obtain ⟨O, hO, hslab, hB⟩ := h.exists_isOpen
    have := hP.collapse x hx (fun z hz hzx => hxP ⟨z, hz, hzx⟩) O hO hslab
    refine (continuousAt_const (y := (1 : Matrix (Fin 3) (Fin 3) ℝ))).congr ?_ |>.continuousWithinAt
    filter_upwards [this] with x' hx'
    by_cases h' : ∃ z ∈ P, z.1 = x'
    · obtain ⟨z, hz, rfl⟩ := h'
      rw [frameOver_eq hP hz, hB z hz (hx' z hz rfl)]
    · exact (frameOver_eq_one fun z hz hzx => h' ⟨z, hz, hzx⟩).symm

/-- The new path before the new coordinates of a vector is the old path before the old ones. -/
theorem mulVec_frameValue (h : IsFrameChange J θ P B N) (hP : IsPicture J θ I G P)
    {z : PicturePoint l} (hz : z ∈ P) {w : FramedGraph l} (hwz : w.1.1 = z.1) :
    N z 0 *ᵥ frameValue (turnFrame (frameOver B P) w) = z.2.2 0 *ᵥ frameValue w := by
  change _ *ᵥ (frameOver B P w.1.1 *ᵥ frameValue w) = _
  rw [hwz, frameOver_eq hP hz, Matrix.mulVec_mulVec, h.path_zero z hz]

/-- **The picture on the bordism with the new framing.** -/
theorem isPicture (h : IsFrameChange J θ P B N) (hP : IsPicture J θ I G P) :
    IsPicture J θ I (turnFrame (frameOver B P) '' G) (withPath N '' P) where
  support := by
    rintro _ ⟨z, hz, rfl⟩
    rw [support_image_turnFrame]
    exact hP.support z hz
  smooth := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨r, ψ, p, hψ, hp, hpz, hpx, hpP, hd⟩ := hP.exists_section hz
    refine ⟨r, ψ, fun x => N (p x), hψ,
      ContinuousAt.comp (g := N) (hpz.symm ▸ h.continuousAt_path z hz) hp, ?_, ?_⟩
    · filter_upwards [hpP] with x hx hxG u
      rw [support_image_turnFrame] at hxG
      constructor
      · rintro ⟨z', hz', e⟩
        obtain rfl : z' = p x := hP.snd_eq (hx hxG) hz' ((congrArg Prod.fst e).trans (hpx x).1.symm)
        exact (congrArg Prod.snd e).symm.trans (Prod.ext (hpx x).2 rfl)
      · rintro rfl
        exact ⟨p x, hx hxG, Prod.ext (hpx x).1 (Prod.ext (hpx x).2 rfl)⟩
    · rintro _ ⟨w, hw, rfl⟩ hwz
      exact (hd w hw hwz).trans (h.mulVec_frameValue (w := w) hP hz hwz).symm
  mapsTo := by
    rintro _ ⟨z, hz, rfl⟩
    exact hP.mapsTo z hz
  det_pos := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.det_pos z hz
  path_one := by
    rintro _ ⟨z, hz, rfl⟩
    exact h.path_one z hz
  submersion := by
    rintro _ ⟨z, hz, rfl⟩ w
    obtain ⟨v, hv⟩ := hP.submersion z hz w
    refine ⟨B z *ᵥ v, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact (h.path_zero z hz).symm ▸ hv
  singular := by
    rintro _ ⟨z, hz, rfl⟩ h₀
    have h₀' : (N z 0).det = 0 := h₀
    obtain ⟨h₁, h₂⟩ := hP.singular z hz (by
      rw [← h.path_zero z hz, Matrix.det_mul, h₀', zero_mul])
    refine ⟨h₁, fun v => ?_⟩
    have := h₂ ((B z)⁻¹ *ᵥ v)
    rwa [← h.path_zero z hz, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv_cancel_right _ _ (h.isUnit_det z hz)] at this
  avoids := by
    rintro _ ⟨z, hz, rfl⟩
    exact hP.avoids z hz
  cut := by
    rintro _ ⟨z, hz, rfl⟩ hcut
    obtain ⟨h₁, h₂, h₃⟩ := hP.cut z hz hcut
    refine ⟨h₁, ?_, fun u => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ hwz h0
      exact (congrFun (h.mulVec_frameValue (w := w) hP hz hwz) 2).trans (h₂ w hw hwz h0)
    · obtain ⟨w, hw, hwz, h0, hu⟩ := h₃ u
      have := h.mulVec_frameValue (w := w) hP hz hwz
      exact ⟨_, ⟨w, hw, rfl⟩, hwz, h0, (congrFun this 0).trans hu.1, (congrFun this 1).trans hu.2⟩
  collapse x hx hoff O hO hslab := by
    rw [support_image_turnFrame] at hx
    have hoff' : ∀ z ∈ P, z.1 ≠ x := fun z hz => hoff (withPath N z) ⟨z, hz, rfl⟩
    filter_upwards [hP.collapse x hx hoff' O hO hslab] with x' hx'
    rintro _ ⟨z, hz, rfl⟩
    exact hx' z hz

end IsFrameChange

end Turn

namespace PictureTuple

variable {J : Cell} {B : PicturePoint l → Matrix (Fin 3) (Fin 3) ℝ}
  {N : PicturePoint l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}

/-- The bordisms with pictures after a change of the framing and of the paths. -/
def turned (p : PictureTuple J m k l) (B : PicturePoint l → Matrix (Fin 3) (Fin 3) ℝ)
    (N : PicturePoint l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ))
    (h : ∀ β, IsFrameChange J p.1.1 (p.1.2.2 β) B N) : PictureTuple J m k l :=
  ⟨(p.1.1, turnTuple p.1.2.1 (fun β => frameOver B (p.1.2.2 β))
      (fun β => (h β).continuousOn_frameOver (p.2 β))
      (fun β x _ => (h β).isUnit_det_frameOver (p.2 β) x),
    fun β => withPath N '' p.1.2.2 β), fun β => (h β).isPicture (p.2 β)⟩

/-- The same change of equal tuples. -/
theorem turned_congr {p p' : PictureTuple J m k l} (e : p = p')
    (h : ∀ β, IsFrameChange J p.1.1 (p.1.2.2 β) B N)
    (h' : ∀ β, IsFrameChange J p'.1.1 (p'.1.2.2 β) B N) : p.turned B N h = p'.turned B N h' := by
  subst e
  rfl

/-- A change that does nothing at the points of the pictures does nothing. -/
theorem turned_eq_self (p : PictureTuple J m k l) (h : ∀ β, IsFrameChange J p.1.1 (p.1.2.2 β) B N)
    (hB : ∀ β, ∀ z ∈ p.1.2.2 β, B z = 1) (hN : ∀ β, ∀ z ∈ p.1.2.2 β, N z = z.2.2) :
    p.turned B N h = p := by
  refine ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => ?_))) (funext fun β => ?_)
  · refine (image_turnFrame_congr (B' := 1) fun w hw => ?_).trans
      ((congrArg (· '' _) (funext turnFrame_one)).trans (Set.image_id _))
    by_cases hx : ∃ z ∈ p.1.2.2 β, z.1 = w.1.1
    · obtain ⟨z, hz, hzw⟩ := hx
      exact hzw ▸ (frameOver_eq (p.2 β) hz).trans (hB β z hz)
    · exact frameOver_eq_one fun z hz hzx => hx ⟨z, hz, hzx⟩
  · have h' : ∀ z ∈ p.1.2.2 β, withPath N z = id z := fun z hz =>
      congrArg (fun a => (z.1, z.2.1, a)) (hN β z hz)
    exact (Set.image_congr h').trans (Set.image_id _)

/-- The change commutes with the spatial structure maps. -/
theorem turned_spatial (f : Fin (l' + 1) →o Fin (l + 1)) (p : PictureTuple J m k l)
    (h : ∀ β, IsFrameChange J p.1.1 (p.1.2.2 β) B N)
    {B' : PicturePoint l' → Matrix (Fin 3) (Fin 3) ℝ}
    {N' : PicturePoint l' → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)}
    (h' : ∀ β, IsFrameChange J (p.spatial f).1.1 ((p.spatial f).1.2.2 β) B' N')
    (hB : ∀ z, B' z = B (TotalInf.map f z.1, z.2)) (hN : ∀ z, N' z = N (TotalInf.map f z.1, z.2)) :
    (p.turned B N h).spatial f = (p.spatial f).turned B' N' h' := by
  refine ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => ?_))) (funext fun β => ?_)
  · refine (preimage_image_turnFrame f _ _).trans (image_turnFrame_congr fun w hw => ?_)
    simp only [frameOver, frameAt, hB]
    rfl
  · ext z
    constructor
    · rintro ⟨z₀, hz₀, e⟩
      have e₁ : (TotalInf.map f z.1, z₀.2) = z₀ := Prod.ext (congrArg Prod.fst e).symm rfl
      have e₂ : N' (z.1, z₀.2) = N z₀ := (hN _).trans (congrArg N e₁)
      have e₃ : (z₀.2.1, N z₀) = z.2 := congrArg Prod.snd e
      refine ⟨(z.1, z₀.2), e₁.symm ▸ hz₀, Prod.ext rfl (Eq.trans ?_ e₃)⟩
      exact congrArg (Prod.mk z₀.2.1) e₂
    · rintro ⟨z₀, hz₀, rfl⟩
      exact ⟨_, hz₀, Prod.ext rfl (Prod.ext rfl (hN z₀).symm)⟩

/-- The change commutes with the simplicial structure maps. -/
theorem turned_reindex (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (p : PictureTuple J m k l) (h : ∀ β, IsFrameChange J p.1.1 (p.1.2.2 β) B N)
    (h' : ∀ β, IsFrameChange J (p.reindex g).1.1 ((p.reindex g).1.2.2 β) B N) :
    (p.turned B N h).reindex g = (p.reindex g).turned B N h' := by
  refine ext rfl (Subtype.ext (Prod.ext rfl (funext fun β => ?_))) (funext fun β => ?_)
  · refine (Set.image_inter_preimage _ _ _).symm.trans (image_turnFrame_congr fun w hw => ?_)
    exact frameOver_congr fun u => ⟨fun h => ⟨h, hw.2⟩, fun h => h.1⟩
  · exact (Set.image_inter_preimage _ _ _).symm

/-- The change commutes with the action of pointed maps. -/
theorem turned_gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : PictureTuple J m k l)
    (h : ∀ β, IsFrameChange J p.1.1 (p.1.2.2 β) B N)
    (h' : ∀ j, IsFrameChange J (p.gamma f).1.1 ((p.gamma f).1.2.2 j) B N) :
    (p.turned B N h).gamma f = (p.gamma f).turned B N h' := by
  refine ext rfl (Subtype.ext (Prod.ext rfl (funext fun j => ?_))) (funext fun j => ?_)
  · refine Eq.trans ?_ (Set.image_iUnion₂ _ _).symm
    refine Set.iUnion₂_congr fun β hβ => image_turnFrame_congr fun w hw => ?_
    refine frameOver_congr fun u => ⟨fun h => Set.mem_iUnion₂.2 ⟨β, hβ, h⟩, fun h => ?_⟩
    obtain ⟨γ, -, h⟩ := Set.mem_iUnion₂.1 h
    obtain rfl : γ = β := by
      by_contra hγ
      exact Set.disjoint_left.1 (p.1.2.1.2.2 hγ) ((p.2 γ).support _ h) ⟨w, hw, rfl⟩
    exact h
  · exact (Set.image_iUnion₂ _ _).symm

end PictureTuple

end Supplements
