import Canon.Lemmas.FurtherTheory.RotationPictures
import Canon.Lemmas.Supplements.CobordismAction.PictureBord

/-!
# Composing pictures on bordisms with pictures of cells

A picture on a framed bordism to a cell `J` and a picture from `J` to a cell `K` have a composite, a
picture to `K` on the same bordism: the maps are composed and the paths of matrices multiplied.  If
the picture of cells has rotations, then these turn the framing of the bordism.  So the framed
bordisms with pictures are a functor on the category of pictures of cells.

## Main definitions

* `Supplements.PictureTuple.push`: the composition with a picture of cells.
* `Supplements.pictureBord`: the framed bordisms with pictures, as a functor on pictures of cells.
-/

open scoped ContDiff Matrix Topology
open CategoryTheory Opposite Bundle HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' : Fin 3 → ℕ} {J K N : Cell}

section Tube

/-- The set of the points of a box that a tube does not take out of an open set which contains the
intervals of the first two directions is open: off its set a tube collapses onto these. -/
theorem isOpen_setOf_toTarget_mem (f : TubeMap J K) {O : Set (SpacePoint K.dim)} (hO : IsOpen O)
    (hslab : ∀ y ∈ boxFamily K.I, K.InSlab 0 y ∨ K.InSlab 1 y → y ∈ O) :
    IsOpen {y | y ∈ boxFamily J.I ∧ (y ∈ f.U → f.toTarget y ∈ O)} := by
  have hcl : IsClosed {x : Fin (J.dim + 1) → ℝ | ∑ i, x i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have : LocallyCompactSpace (ExtSimplex J.dim) :=
    hcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  by_cases hyU : y ∈ f.U
  · have h : f.toTarget ⁻¹' O ∈ 𝓝 y :=
      (f.continuousOn_toTarget.continuousAt (f.isOpen.mem_nhds hyU)) (hO.mem_nhds (hy.2 hyU))
    filter_upwards [J.isOpen_box.mem_nhds hy.1, h] with z hz hz'
    exact ⟨hz, fun _ => hz'⟩
  · obtain ⟨L, hL, hLJ, hLc⟩ := local_compact_nhds (J.isOpen_box.mem_nhds hy.1)
    obtain ⟨L', hL', hLc', hbd⟩ := f.bounded L hLJ hLc
    have hW : L' \ O ⊆ K.tubeSpace := fun z hz =>
      ⟨hL' hz.1, fun h => hz.2 (hslab z (hL' hz.1) (.inl h)),
        fun h => hz.2 (hslab z (hL' hz.1) (.inr h))⟩
    have hC := f.proper L hLJ hLc _ hW (hLc'.diff hO)
    filter_upwards [hL, hC.isClosed.isOpen_compl.mem_nhds fun h => hyU h.1] with z hz hz'
    refine ⟨hLJ hz, fun hzU => ?_⟩
    by_contra h
    exact hz' ⟨hzU, hz, hbd z hzU hz, h⟩

/-- The derivative of the extension of a tube map to `ℝ³ × ℝ^(l+1)` in the directions of space. -/
theorem fderiv_tube_apply (f : TubeMap J K) {y : SpacePoint J.dim} (hy : y ∈ f.U)
    (u : Fin 3 → ℝ) :
    fderiv ℝ (fun v => f.ψ (spaceRetract v)) (y.1, y.2.1) (u, 0) = spaceJacobian f.ψ y *ᵥ u := by
  have h : HasFDerivAt (fun v => f.ψ (spaceRetract v))
      (fderiv ℝ (fun v => f.ψ (spaceRetract v)) (y.1, y.2.1)) (y.1, y.2.1) :=
    ((f.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have h' := h.comp y.1 ((hasFDerivAt_id (𝕜 := ℝ) y.1).prodMk (hasFDerivAt_const y.2.1 y.1))
  have e : (fun v => f.ψ (spaceRetract v)) ∘ (fun x : Fin 3 → ℝ => (id x, y.2.1)) =
      fun x => f.ψ (x, y.2) := funext fun x => by
    simp [spaceRetract, retractToSimplex_val]
  rw [e] at h'
  rw [spaceJacobian, h'.fderiv, LinearMap.toMatrix'_mulVec]
  rfl

end Tube

section Path

/-- The path of matrices of a picture of cells at a point; it is zero off the tube. -/
def picturePath (f : Picture J K) (y : SpacePoint J.dim) :
    C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ) :=
  ⟨f.frame y, by
    by_cases hy : y ∈ f.tube.U
    · exact f.continuousOn_frame.comp_continuous (continuous_const.prodMk continuous_id)
        fun t => ⟨hy, trivial⟩
    · exact continuous_const.congr fun t => (f.frame_eq_zero y hy t).symm⟩

/-- The paths of matrices depend continuously on the points of the tube. -/
theorem continuousOn_picturePath (f : Picture J K) : ContinuousOn (picturePath f) f.tube.U := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact f.continuousOn_frame.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun q => ⟨q.1.2, trivial⟩

/-- The rotations of a picture of cells, over the parameters of a family. -/
def turnBy (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1)) :
    C(ExtSimplex l, Matrix.orthogonalGroup (Fin 3) ℝ) :=
  ⟨fun s => f.rot (ExtSimplex.map θ s), continuous_subtype_val.comp
    (f.rot.continuous.comp (ExtSimplex.continuous_map θ))⟩

/-- A point of a picture, moved along a picture of cells: the image point is moved by the tube, and
the path of matrices is multiplied by that of the tube and by the inverse rotation. -/
def pushPoint (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (z : PicturePoint l) :
    PicturePoint l :=
  (z.1, f.tube.ψ (z.target θ), picturePath f (z.target θ) * z.2.2 *
    ContinuousMap.const _ (rotationMatrix (f.rot (ExtSimplex.map θ z.1.2.2))⁻¹))

/-- The picture composed with a picture of cells: the points which go to its tube, moved. -/
def pushPicture (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (P : Set (PicturePoint l)) :
    Set (PicturePoint l) :=
  pushPoint f θ '' {z ∈ P | z.target θ ∈ f.tube.U}

/-- The point of the cell under a moved point of a picture. -/
theorem target_pushPoint (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    (z : PicturePoint l) :
    (pushPoint f θ z).target (f.tube.param.comp θ) = f.tube.toTarget (z.target θ) :=
  Prod.ext rfl (ExtSimplex.map_comp θ f.tube.param z.1.2.2)

/-- The matrix of a rotation times that of its inverse. -/
theorem rotationMatrix_mul_inv (g : Matrix.rotationGroup 3) :
    rotationMatrix g * rotationMatrix g⁻¹ = 1 :=
  congrArg (fun h : Matrix.rotationGroup 3 => rotationMatrix h) (mul_inv_cancel g)

/-- The matrix of the inverse of a rotation times that of the rotation. -/
theorem rotationMatrix_inv_mul (g : Matrix.rotationGroup 3) :
    rotationMatrix g⁻¹ * rotationMatrix g = 1 :=
  congrArg (fun h : Matrix.rotationGroup 3 => rotationMatrix h) (inv_mul_cancel g)

/-- Turning a framing multiplies the coordinates of the vectors by the rotation. -/
theorem frameValue_rotate (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin 3) ℝ)
    (w : FramedGraph l) : frameValue (GraphInf.post (rotateTotal γ) w) =
      (γ w.1.1.2.2 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ frameValue w := rfl

/-- The coordinates of the turned vectors, read through a moved path of matrices. -/
theorem pushPoint_mulVec_frameValue (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    {z : PicturePoint l} {w : FramedGraph l} (hwz : w.1.1 = z.1) :
    (pushPoint f θ z).2.2 0 *ᵥ frameValue (GraphInf.post (rotateTotal (turnBy f θ)) w) =
      f.frame (z.target θ) 0 *ᵥ (z.2.2 0 *ᵥ frameValue w) := by
  have h : (turnBy f θ w.1.1.2.2 : Matrix (Fin 3) (Fin 3) ℝ) =
      rotationMatrix (f.rot (ExtSimplex.map θ z.1.2.2)) := by
    rw [hwz]
    rfl
  rw [frameValue_rotate, h]
  change (f.frame (z.target θ) 0 * z.2.2 0 * rotationMatrix _⁻¹) *ᵥ _ = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, rotationMatrix_inv_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec]

end Path

section Push

/-- Near each of its points a picture on the bordisms has one image point over each point. -/
theorem IsPicture.exists_graph {θ : Fin (l + 1) →o Fin (J.dim + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}
    (h : IsPicture J θ I G P) {z : PicturePoint l} (hz : z ∈ P) :
    ∃ (r : ℕ) (ψ : Ambient r 3 l → Fin 3 → ℝ)
      (A : TotalInf 3 l → C(unitInterval, Matrix (Fin 3) (Fin 3) ℝ)),
      (∀ᶠ e in 𝓝 (headPoint r z.1), ContDiffAt ℝ ∞ ψ e) ∧ ContinuousAt A z.1 ∧
      z.2 = (ψ (headPoint r z.1), A z.1) ∧
      (∀ᶠ x in 𝓝 z.1, x ∈ FramedGraph.support G →
        ∀ u, (x, u) ∈ P ↔ u = (ψ (headPoint r x), A x)) ∧
      ∀ w ∈ G, w.1.1 = z.1 →
        fderiv ℝ ψ (headPoint r z.1) (headVector l r w.1.2) = z.2.2 0 *ᵥ frameValue w := by
  obtain ⟨r, ψ, A, hψ, hA, hloc, hd⟩ := h.smooth z hz
  exact ⟨r, ψ, A, hψ, hA, (hloc.self_of_nhds (h.support z hz) z.2).1 hz, hloc, hd⟩

/-- The first coordinates of a point depend continuously on it. -/
theorem continuous_headPoint (r : ℕ) : Continuous (headPoint (l := l) r) :=
  (continuous_pi fun i : Fin r => (continuous_apply (i : ℕ)).comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))

/-- The point of a cell under a point of a bordism depends continuously on it. -/
theorem continuousAt_target {d r : ℕ} (θ : Fin (l + 1) →o Fin (d + 1))
    {ψ : Ambient r 3 l → Fin 3 → ℝ} {x : TotalInf 3 l} (hψ : ContinuousAt ψ (headPoint r x)) :
    ContinuousAt (fun x : TotalInf 3 l =>
      ((ψ (headPoint r x), ExtSimplex.map θ x.2.2) : SpacePoint d)) x :=
  (ContinuousAt.comp (g := ψ) hψ (continuous_headPoint r).continuousAt).prodMk
    ((ExtSimplex.continuous_map θ).comp (continuous_snd.comp continuous_snd)).continuousAt

/-- Turning the framings keeps the bordisms. -/
theorem support_post_rotateTotal (γ : ExtSimplex l → Matrix.orthogonalGroup (Fin 3) ℝ)
    (G : Set (FramedGraph l)) :
    FramedGraph.support (GraphInf.post (rotateTotal γ) '' G) = FramedGraph.support G :=
  GraphInf.support_image_post _ _

/-- The picture composed with a picture of cells is smooth. -/
theorem IsPicture.isSmoothPictureAt_push (f : Picture J K) {θ : Fin (l + 1) →o Fin (J.dim + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}
    (h : IsPicture J θ I G P) {z : PicturePoint l} (hz : z ∈ P) (hzU : z.target θ ∈ f.tube.U) :
    IsSmoothPictureAt (GraphInf.post (rotateTotal (turnBy f θ)) '' G) (pushPicture f θ P)
      (pushPoint f θ z) := by
  obtain ⟨r, ψ, A, hψn, hA, hzA, hloc, hd⟩ := h.exists_graph hz
  have hψ := hψn.self_of_nhds
  have hy : z.target θ = (ψ (headPoint r z.1), ExtSimplex.map θ z.1.2.2) := by
    rw [PicturePoint.target, hzA]
  have hcont := continuousAt_target θ hψ.continuousAt
  have hyU : ((ψ (headPoint r z.1), ExtSimplex.map θ z.1.2.2) : SpacePoint J.dim) ∈ f.tube.U :=
    hy ▸ hzU
  have hU : ∀ᶠ x in 𝓝 z.1,
      ((ψ (headPoint r x), ExtSimplex.map θ x.2.2) : SpacePoint J.dim) ∈ f.tube.U :=
    hcont.eventually (f.tube.isOpen.mem_nhds hyU)
  have hinner : ∀ e, ContDiffAt ℝ ∞ ψ e →
      ContDiffAt ℝ ∞ (fun e : Ambient r 3 l => (ψ e, ExtSimplex.pushforward θ e.2.2)) e :=
    fun e he => he.prodMk ((ExtSimplex.pushforward θ).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffAt
  have houter : ContDiffAt ℝ ∞ (fun v => f.tube.ψ (spaceRetract v))
      (ψ (headPoint r z.1), ExtSimplex.pushforward θ (headPoint r z.1).2.2) :=
    f.tube.contDiffAt hyU
  have hret : ∀ x : TotalInf 3 l,
      spaceRetract (ψ (headPoint r x), ExtSimplex.pushforward θ (headPoint r x).2.2) =
        (ψ (headPoint r x), ExtSimplex.map θ x.2.2) := fun x =>
    Prod.ext rfl (retractToSimplex_val (ExtSimplex.map θ x.2.2))
  refine ⟨r, fun e => f.tube.ψ (spaceRetract (ψ e, ExtSimplex.pushforward θ e.2.2)),
    fun x => picturePath f (ψ (headPoint r x), ExtSimplex.map θ x.2.2) * A x *
      ContinuousMap.const _ (rotationMatrix (f.rot (ExtSimplex.map θ x.2.2))⁻¹), ?_, ?_, ?_, ?_⟩
  · have hmem := (hinner _ hψ).continuousAt.eventually (f.tube.isOpen_preimage.mem_nhds
      (Set.mem_preimage.2 ((hret z.1).symm ▸ hyU)))
    filter_upwards [hψn, hmem] with e he he'
    exact ContDiffAt.comp (g := fun v => f.tube.ψ (spaceRetract v)) _
      (f.tube.smooth.contDiffAt (f.tube.isOpen_preimage.mem_nhds he')) (hinner e he)
  · have h₁ : ContinuousAt (fun x : TotalInf 3 l =>
        picturePath f (ψ (headPoint r x), ExtSimplex.map θ x.2.2)) z.1 :=
      ContinuousAt.comp (g := picturePath f)
        ((continuousOn_picturePath f).continuousAt (f.tube.isOpen.mem_nhds hyU)) hcont
    have h₂ : Continuous fun x : TotalInf 3 l =>
        ContinuousMap.const unitInterval (rotationMatrix (f.rot (ExtSimplex.map θ x.2.2))⁻¹) :=
      ContinuousMap.continuous_const'.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp ((f.rot.continuous.comp ((ExtSimplex.continuous_map θ).comp
          (continuous_snd.comp continuous_snd))).inv)))
    exact (h₁.mul hA).mul h₂.continuousAt
  · filter_upwards [hloc, hU] with x hx hxU hxG u
    have hx' := hx (support_post_rotateTotal _ G ▸ hxG)
    constructor
    · rintro ⟨z₁, ⟨hz₁, -⟩, he⟩
      have e₁ : z₁.1 = x := congrArg Prod.fst he
      subst e₁
      have e₂ : z₁.2 = (ψ (headPoint r z₁.1), A z₁.1) := (hx' z₁.2).1 hz₁
      have e₃ := (congrArg Prod.snd he).symm
      refine e₃.trans ?_
      rw [pushPoint, PicturePoint.target, e₂, hret]
    · rintro rfl
      refine ⟨(x, ψ (headPoint r x), A x), ⟨(hx' _).2 rfl, hxU⟩, ?_⟩
      rw [pushPoint, PicturePoint.target, hret]
  · rintro _ ⟨w, hw, rfl⟩ hwz
    have hwz' : w.1.1 = z.1 := hwz
    rw [pushPoint_mulVec_frameValue f θ hwz', ← hd w hw hwz', f.frame_zero _ hzU,
      ← fderiv_tube_apply f.tube hzU, hy]
    have hc := (houter.differentiableAt (by simp)).hasFDerivAt.comp (headPoint r z.1)
      ((hψ.differentiableAt (by simp)).hasFDerivAt.prodMk
        ((ExtSimplex.pushforward θ).hasFDerivAt.comp (headPoint r z.1)
          (hasFDerivAt_snd.comp (headPoint r z.1) hasFDerivAt_snd)))
    have hc' := congrArg (fun D => D (headVector l r w.1.2)) hc.fderiv
    refine hc'.trans ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    refine congrArg _ (Prod.ext rfl ?_)
    simp [headVector]

/-- A rotation is onto. -/
theorem exists_rotationMatrix_mulVec (g : Matrix.rotationGroup 3) (v : Fin 3 → ℝ) :
    ∃ u, rotationMatrix g *ᵥ u = v :=
  ⟨rotationMatrix g⁻¹ *ᵥ v, by
    rw [Matrix.mulVec_mulVec, rotationMatrix_mul_inv, Matrix.one_mulVec]⟩

/-- The matrix of a moved point at the time zero, applied to a vector. -/
theorem pushPoint_mulVec (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    {z : PicturePoint l} (hz : z.target θ ∈ f.tube.U) (v : Fin 3 → ℝ) :
    (pushPoint f θ z).2.2 0 *ᵥ (rotationMatrix (f.rot (ExtSimplex.map θ z.1.2.2)) *ᵥ v) =
      spaceJacobian f.tube.ψ (z.target θ) *ᵥ (z.2.2 0 *ᵥ v) := by
  rw [← f.frame_zero _ hz, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change (f.frame (z.target θ) 0 * z.2.2 0 * rotationMatrix _⁻¹ * _) *ᵥ v = _
  rw [Matrix.mul_assoc, rotationMatrix_inv_mul, Matrix.mul_one]

/-- A picture on framed bordisms, composed with a picture of cells. -/
theorem IsPicture.push (f : Picture J K) {θ : Fin (l + 1) →o Fin (J.dim + 1)}
    {I : ∀ i : Fin 3, IntSimplex (k i) l} {G : Set (FramedGraph l)} {P : Set (PicturePoint l)}
    (h : IsPicture J θ I G P) :
    IsPicture K (f.tube.param.comp θ) I (GraphInf.post (rotateTotal (turnBy f θ)) '' G)
      (pushPicture f θ P) := by
  refine ⟨?support, ?smooth, ?mapsTo, ?det_pos, ?path_one, ?submersion, ?singular, ?avoids, ?cut,
    ?collapse⟩
  case support =>
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    rw [support_post_rotateTotal]
    exact h.support z hz
  case smooth =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    exact h.isSmoothPictureAt_push f hz hzU
  case mapsTo =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    rw [target_pushPoint]
    exact f.tube.mapsTo _ hzU
  case det_pos =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩ t ht
    change 0 < (f.frame (z.target θ) t * z.2.2 t * rotationMatrix _⁻¹).det
    rw [Matrix.det_mul, Matrix.det_mul, Ribbon.det_rotationMatrix, mul_one]
    exact mul_pos (f.det_frame_pos _ hzU t ht) (h.det_pos z hz t ht)
  case path_one =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    change f.frame (z.target θ) 1 * z.2.2 1 * rotationMatrix _⁻¹ = 1
    rw [h.path_one z hz, Matrix.mul_one, f.frame_one _ hzU]
    exact rotationMatrix_mul_inv _
  case submersion =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩ w
    suffices ∃ v, (spaceJacobian f.tube.ψ (z.target θ) *ᵥ (z.2.2 0 *ᵥ v)) 0 = w 0 ∧
        (spaceJacobian f.tube.ψ (z.target θ) *ᵥ (z.2.2 0 *ᵥ v)) 1 = w 1 by
      obtain ⟨v, hv⟩ := this
      exact ⟨_, (pushPoint_mulVec f θ hzU v).symm ▸ hv⟩
    rcases eq_or_ne (z.2.2 0).det 0 with h0 | h0
    · obtain ⟨hs, hz2⟩ := h.singular z hz h0
      obtain ⟨-, -, hsur⟩ := f.tube.cut _ hzU hs
      obtain ⟨u, hu, hu'⟩ := hsur w
      obtain ⟨v, hv0, hv1⟩ := h.submersion z hz u
      have : z.2.2 0 *ᵥ v = u := by
        ext i
        fin_cases i
        exacts [hv0, hv1, (hz2 v).trans hu.symm]
      exact ⟨v, this ▸ hu'⟩
    · obtain ⟨u, hu⟩ := f.tube.submersion _ hzU w
      obtain ⟨v, hv⟩ := TubeMap.exists_mulVec_eq h0 u
      exact ⟨v, hv ▸ hu⟩
  case singular =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩ h0
    rw [target_pushPoint]
    suffices K.InSlab 2 (f.tube.toTarget (z.target θ)) ∧
        ∀ v, (spaceJacobian f.tube.ψ (z.target θ) *ᵥ (z.2.2 0 *ᵥ v)) 2 = 0 by
      refine ⟨this.1, fun v => ?_⟩
      obtain ⟨u, rfl⟩ := exists_rotationMatrix_mulVec (f.rot (ExtSimplex.map θ z.1.2.2)) v
      rw [pushPoint_mulVec f θ hzU]
      exact this.2 u
    change (f.frame (z.target θ) 0 * z.2.2 0 * rotationMatrix _⁻¹).det = 0 at h0
    rw [Matrix.det_mul, Matrix.det_mul, Ribbon.det_rotationMatrix, mul_one, mul_eq_zero,
      f.frame_zero _ hzU] at h0
    rcases h0 with h0 | h0
    · exact ⟨(f.tube.singular _ hzU h0).1, fun v => (f.tube.singular _ hzU h0).2 _⟩
    · obtain ⟨hs, hz2⟩ := h.singular z hz h0
      obtain ⟨hs', hz', -⟩ := f.tube.cut _ hzU hs
      exact ⟨hs', fun v => hz' _ (hz2 v)⟩
  case avoids =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
    exact h.avoids z hz
  case cut =>
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩ hcut
    obtain ⟨hs, hz2, hsur⟩ := h.cut z hz hcut
    obtain ⟨hs', hz', hsur'⟩ := f.tube.cut _ hzU hs
    rw [target_pushPoint]
    refine ⟨hs', ?_, fun u => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ hwz hw2
      rw [pushPoint_mulVec_frameValue f θ (z := z) (w := w) hwz, f.frame_zero _ hzU]
      exact hz' _ (hz2 w hw hwz hw2)
    · obtain ⟨v, hv, hv'⟩ := hsur' u
      obtain ⟨w, hw, hwz, hw2, hw0, hw1⟩ := hsur v
      refine ⟨_, ⟨w, hw, rfl⟩, hwz, hw2, ?_⟩
      have : z.2.2 0 *ᵥ frameValue w = v := by
        ext i
        fin_cases i
        exacts [hw0, hw1, (hz2 w hw hwz hw2).trans hv.symm]
      rw [pushPoint_mulVec_frameValue f θ hwz, f.frame_zero _ hzU, this]
      exact hv'
  case collapse =>
    intro x hx hoff O hO hslab
    rw [support_post_rotateTotal] at hx
    have hO' := isOpen_setOf_toTarget_mem f.tube hO hslab
    have key : ∀ᶠ x' in 𝓝 x, ∀ z ∈ P, z.1 = x' → z.target θ ∈
        {y | y ∈ boxFamily J.I ∧ (y ∈ f.tube.U → f.tube.toTarget y ∈ O)} := by
      by_cases hP : ∃ z ∈ P, z.1 = x
      · obtain ⟨z, hz, rfl⟩ := hP
        have hzU : z.target θ ∉ f.tube.U := fun hzU => hoff _ ⟨z, ⟨hz, hzU⟩, rfl⟩ rfl
        obtain ⟨r, ψ, A, hψ, -, hzA, hloc, -⟩ := h.exists_graph hz
        have hcont := continuousAt_target θ hψ.self_of_nhds.continuousAt
        have hmem : ((ψ (headPoint r z.1), ExtSimplex.map θ z.1.2.2) : SpacePoint J.dim) ∈
            {y | y ∈ boxFamily J.I ∧ (y ∈ f.tube.U → f.tube.toTarget y ∈ O)} := by
          rw [PicturePoint.target, hzA] at hzU
          have := h.mapsTo z hz
          rw [PicturePoint.target, hzA] at this
          exact ⟨this.1, fun h' => (hzU h').elim⟩
        filter_upwards [hloc, hcont.eventually (hO'.mem_nhds hmem)] with x' hx' hx'' z₁ hz₁ hzx
        subst hzx
        rw [PicturePoint.target, (hx' (h.support z₁ hz₁) z₁.2).1 hz₁]
        exact hx''
      · exact h.collapse x hx (fun z hz hzx => hP ⟨z, hz, hzx⟩) _ hO' fun y hy hy' => ⟨hy,
          fun hyU => (hy'.elim (f.tube.subset hyU).2.1 (f.tube.subset hyU).2.2).elim⟩
    filter_upwards [key] with x' hx'
    rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩ hzx
    rw [target_pushPoint]
    exact (hx' z hz hzx).2 hzU

/-- Composition with the identity picture changes no point of a picture. -/
theorem pushPoint_id (θ : Fin (l + 1) →o Fin (J.dim + 1)) {z : PicturePoint l}
    (hz : z.target θ ∈ J.tubeSpace) : pushPoint (Picture.id J) θ z = z := by
  refine Prod.ext rfl (Prod.ext (TubeMap.id_ψ J hz) (ContinuousMap.ext fun t => ?_))
  change J.tubeSpace.indicator (1 : SpacePoint J.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
    (z.target θ) t * z.2.2 t * rotationMatrix (1 : Matrix.rotationGroup 3)⁻¹ = z.2.2 t
  rw [Set.indicator_of_mem hz, inv_one]
  exact (mul_one _).trans (one_mul _)

/-- Moving a point along two pictures of cells is moving it along their composite. -/
theorem pushPoint_comp (f : Picture J K) (g : Picture K N) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    {z : PicturePoint l} (hz : z.target θ ∈ TubeMap.compSet f.tube g.tube) :
    pushPoint (f.comp g) θ z = pushPoint g (f.tube.param.comp θ) (pushPoint f θ z) := by
  have ht := target_pushPoint f θ z
  refine Prod.ext rfl (Prod.ext ?_ (ContinuousMap.ext fun t => ?_))
  · change TubeMap.compMap f.tube g.tube (z.target θ) = g.tube.ψ _
    rw [TubeMap.compMap_of_mem f.tube g.tube hz, ht]
  · change Picture.compFrame f g (z.target θ) t * z.2.2 t * rotationMatrix
        (g.rot (ExtSimplex.map f.tube.param (ExtSimplex.map θ z.1.2.2)) *
          f.rot (ExtSimplex.map θ z.1.2.2))⁻¹ =
      g.frame ((pushPoint f θ z).target (f.tube.param.comp θ)) t *
        (f.frame (z.target θ) t * z.2.2 t *
          rotationMatrix (f.rot (ExtSimplex.map θ z.1.2.2))⁻¹) *
        rotationMatrix (g.rot (ExtSimplex.map (f.tube.param.comp θ) z.1.2.2))⁻¹
    rw [ht, Picture.compFrame_of_mem f g hz, OrderHom.comp_coe, ExtSimplex.map_comp, mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rfl

namespace PictureTuple

/-- A simplex of the bordisms with pictures, composed with a picture of cells: the framings are
turned by the rotations of the picture. -/
def push (f : Picture J K) (q : PictureTuple J m k l) : PictureTuple K m k l :=
  ⟨(f.tube.param.comp q.1.1, q.1.2.1.rotate (turnBy f q.1.1),
    fun β => pushPicture f q.1.1 (q.1.2.2 β)), fun β => (q.2 β).push f⟩

/-- Composition with the identity picture is the identity. -/
theorem push_id (q : PictureTuple J m k l) : q.push (Picture.id J) = q :=
  ext rfl (StableStrTuple.rotate_one q.1.2.1) (funext fun β => Set.ext fun z => by
    constructor
    · rintro ⟨z', ⟨hz', -⟩, rfl⟩
      rwa [pushPoint_id _ ((q.2 β).mapsTo _ hz')]
    · intro hz
      have hzJ := (q.2 β).mapsTo _ hz
      exact ⟨z, ⟨hz, (TubeMap.id_U J).ge hzJ⟩, pushPoint_id _ hzJ⟩)

/-- Composition with a composite picture is composing twice. -/
theorem push_comp (f : Picture J K) (g : Picture K N) (q : PictureTuple J m k l) :
    q.push (f.comp g) = (q.push f).push g := by
  refine ext rfl ?_ (funext fun β => Set.ext fun z => ?_)
  · refine Eq.trans ?_ (StableStrTuple.rotate_mul (turnBy g (f.tube.param.comp q.1.1))
      (turnBy f q.1.1) q.1.2.1)
    refine congrArg (fun γ => q.1.2.1.rotate γ) (ContinuousMap.ext fun s => ?_)
    exact congrArg (fun t => ((g.rot t * f.rot (ExtSimplex.map q.1.1 s) :
      Matrix.rotationGroup 3) : Matrix.orthogonalGroup (Fin 3) ℝ))
        (ExtSimplex.map_comp q.1.1 f.tube.param s).symm
  · constructor
    · rintro ⟨z', ⟨hz', hU⟩, rfl⟩
      exact ⟨_, ⟨⟨z', ⟨hz', hU.1⟩, rfl⟩, (target_pushPoint f _ z').symm ▸ hU.2⟩,
        (pushPoint_comp f g _ hU).symm⟩
    · rintro ⟨_, ⟨⟨z', ⟨hz', hU⟩, rfl⟩, hU'⟩, rfl⟩
      have hU'' : z'.target q.1.1 ∈ TubeMap.compSet f.tube g.tube :=
        ⟨hU, (target_pushPoint f q.1.1 z') ▸ hU'⟩
      exact ⟨z', ⟨hz', hU''⟩, pushPoint_comp f g _ hU''⟩

/-- Composition with a picture of cells commutes with the spatial structure maps. -/
theorem push_spatial (f : Picture J K) (e : Fin (l' + 1) →o Fin (l + 1))
    (q : PictureTuple J m k l) : (q.push f).spatial e = (q.spatial e).push f := by
  have key : ∀ z : PicturePoint l', pushPoint f q.1.1 (TotalInf.map e z.1, z.2) =
      (TotalInf.map e z.1, (pushPoint f (q.1.1.comp e) z).2) := fun z => by
    rw [pushPoint, pushPoint, target_map, OrderHom.comp_coe, ExtSimplex.map_comp]
    rfl
  refine ext rfl ?_ (funext fun β => Set.ext fun z => ?_)
  · refine (StableStrTuple.rotate_spatial (turnBy f q.1.1) e q.1.2.1).trans
      (congrArg (fun γ => (q.1.2.1.spatial e).rotate γ) (ContinuousMap.ext fun s => ?_))
    exact congrArg (fun t => ((f.rot t : Matrix.rotationGroup 3) :
      Matrix.orthogonalGroup (Fin 3) ℝ)) (ExtSimplex.map_comp e q.1.1 s).symm
  · constructor
    · rintro ⟨z', ⟨hz', hU⟩, he⟩
      have e₀ : z'.1 = TotalInf.map e z.1 :=
        congrArg (fun y : PicturePoint l => y.1) he
      have e₁ : z' = (TotalInf.map e z.1, z'.2) := Prod.ext e₀ rfl
      have e₂ : (pushPoint f (q.1.1.comp e) (z.1, z'.2)).2 = z.2 :=
        congrArg (fun y : PicturePoint l => y.2)
          ((key (z.1, z'.2)).symm.trans ((congrArg _ e₁.symm).trans he))
      refine ⟨(z.1, z'.2), ⟨?_, ?_⟩, Prod.ext rfl e₂⟩
      · exact e₁ ▸ hz'
      · change PicturePoint.target (q.1.1.comp e) (z.1, z'.2) ∈ _
        rw [target_map]
        exact e₁ ▸ hU
    · rintro ⟨z', ⟨hz', hU⟩, rfl⟩
      exact ⟨_, ⟨hz', target_map e z' ▸ hU⟩, key z'⟩

/-- Composition with a picture of cells commutes with the simplicial structure maps. -/
theorem push_reindex (f : Picture J K) (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (q : PictureTuple J m k l) : (q.push f).reindex g = (q.reindex g).push f := by
  refine ext rfl (StableStrTuple.rotate_reindex (turnBy f q.1.1) g q.1.2.1)
    (funext fun β => Set.ext fun z => ?_)
  constructor
  · rintro ⟨⟨z', ⟨hz', hU⟩, rfl⟩, hbox⟩
    exact ⟨z', ⟨⟨hz', hbox⟩, hU⟩, rfl⟩
  · rintro ⟨z', ⟨⟨hz', hbox⟩, hU⟩, rfl⟩
    exact ⟨⟨z', ⟨hz', hU⟩, rfl⟩, hbox⟩

/-- Composition with a picture of cells commutes with the action of pointed maps. -/
theorem push_gamma (f : Picture J K) (g : Fin (m + 1) → Fin (m' + 1))
    (q : PictureTuple J m k l) : (q.push f).gamma g = (q.gamma g).push f := by
  refine ext rfl (StableStrTuple.rotate_gamma (turnBy f q.1.1) g q.1.2.1)
    (funext fun j => Set.ext fun z => ?_)
  constructor
  · intro hz
    obtain ⟨β, hβ, z', ⟨hz', hU⟩, rfl⟩ := Set.mem_iUnion₂.1 hz
    exact ⟨z', ⟨Set.mem_iUnion₂.2 ⟨β, hβ, hz'⟩, hU⟩, rfl⟩
  · rintro ⟨z', ⟨hz', hU⟩, rfl⟩
    obtain ⟨β, hβ, hz'⟩ := Set.mem_iUnion₂.1 hz'
    exact Set.mem_iUnion₂.2 ⟨β, hβ, z', ⟨hz', hU⟩, rfl⟩

end PictureTuple

/-- The framed bordisms with pictures, as a functor on the category of pictures of cells: a picture
of cells turns the framings by its rotations and is composed with the pictures. -/
def pictureBord : PictureCell ⥤ HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{0} 3 where
  obj J := pictureGamma J.cell
  map f :=
    { app := fun m =>
        { app := fun K =>
            { app := fun L => TypeCat.ofHom (PictureTuple.push f)
              naturality := fun L L' e => by
                ext q : 3
                exact (PictureTuple.push_spatial f e.unop.toOrderHom q).symm }
          naturality := fun K K' g => by
            ext L q : 4
            exact (PictureTuple.push_reindex f (fun i => (g.unop i).toOrderHom) q).symm }
      naturality := fun m m' g => by
        ext K L q : 6
        exact (PictureTuple.push_gamma f g.hom.toFun q).symm }
  map_id J := by
    ext m K L q : 8
    exact PictureTuple.push_id q
  map_comp f g := by
    ext m K L q : 8
    exact PictureTuple.push_comp f g q

end Push

section Empty

/-- The empty set is a picture on every family of framed bordisms. -/
theorem isPicture_empty (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1))
    (I : ∀ i : Fin 3, IntSimplex (k i) l) (G : Set (FramedGraph l)) : IsPicture J θ I G ∅ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ =>
    Filter.Eventually.of_forall fun _ z hz => hz.elim⟩ <;> exact fun z hz => hz.elim

/-- The tuples of framed bordisms with the empty pictures. -/
def PictureTuple.empty (J : Cell) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (p : FramedTuple m k l) :
    PictureTuple J m k l :=
  ⟨(θ, p, fun _ => ∅), fun _ => isPicture_empty J θ _ _⟩

namespace PictureTuple

/-- The empty pictures pull back to the empty pictures. -/
theorem spatial_empty (θ : Fin (l + 1) →o Fin (J.dim + 1)) (p : FramedTuple m k l)
    (e : Fin (l' + 1) →o Fin (l + 1)) :
    (empty J θ p).spatial e = empty J (θ.comp e) (p.spatial e) := rfl

/-- The empty pictures on a part of the box are empty. -/
theorem reindex_empty (θ : Fin (l + 1) →o Fin (J.dim + 1)) (p : FramedTuple m k l)
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) :
    (empty J θ p).reindex g = empty J θ (p.reindex g) :=
  ext rfl rfl (funext fun _ => Set.empty_inter _)

/-- Unions of empty pictures are empty. -/
theorem gamma_empty (θ : Fin (l + 1) →o Fin (J.dim + 1)) (p : FramedTuple m k l)
    (g : Fin (m + 1) → Fin (m' + 1)) : (empty J θ p).gamma g = empty J θ (p.gamma g) :=
  ext rfl rfl (funext fun _ => by simp [empty, gamma])

/-- The composite of an empty picture with a picture of cells is empty. -/
theorem push_empty (f : Picture J K) (θ : Fin (l + 1) →o Fin (J.dim + 1)) (p : FramedTuple m k l) :
    (empty J θ p).push f = empty K (f.tube.param.comp θ) (p.rotate (turnBy f θ)) :=
  ext rfl rfl (funext fun _ => by simp [empty, push, pushPicture])

end PictureTuple

end Empty

end Supplements
