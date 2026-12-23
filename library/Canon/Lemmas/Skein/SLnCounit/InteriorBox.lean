/-
The box of an interior relation in standard position.
-/
import Canon.Skein.SLn.Relations
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane
import Canon.Lemmas.Skein.SLnWeb.StandardBall
import Canon.Lemmas.Skein.SLnCounit.FramedDrawings
import Canon.Lemmas.Skein.SLnCounit.InteriorPictures

/-!
# The box of an interior relation

In standard position the ball of an interior relation is an axis-parallel box in the coordinates
of the cube.  The oriented framed points of a web in the box are the images of those of the
picture under an affine map, and the figure that they form is the one of the picture in the cube,
pushed into the box.

## Main definitions

* `Skein.SLnCounit.boxMap`, `Skein.SLnCounit.box`: the box.
* `Skein.SLnCounit.boxFigure`: the picture in the box.

## Main results

* `Skein.SLnCounit.isSurfaceCube_boxMap`: the box is an embedded cube.
* `Skein.SLnCounit.cubeFrames_inter_box`: the framed points of a web in the box.
-/

open CategoryTheory Set RibbonGraphB TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The cube as the box about `(1/2, 1/2, 1/4)` with the edge `6 r`. -/
def boxMap (r : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (6 * r) • (p - (1 / 2, 1 / 2, 1 / 2)) + (1 / 2, 1 / 2, 1 / 4)

/-- The box. -/
def box (r : ℝ) : Set (ℝ × ℝ × ℝ) :=
  boxMap r '' Icc 0 1

/-- The map onto the box in coordinates. -/
theorem boxMap_apply (r : ℝ) (p : ℝ × ℝ × ℝ) :
    boxMap r p = (1 / 2 + 6 * r * (p.1 - 1 / 2), 1 / 2 + 6 * r * (p.2.1 - 1 / 2),
      1 / 4 + 6 * r * (p.2.2 - 1 / 2)) := by
  simp only [boxMap, Prod.smul_def, Prod.fst_sub, Prod.snd_sub, smul_eq_mul, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The map onto the box is affine. -/
theorem hasFDerivAt_boxMap (r : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (boxMap r) ((6 * r) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
  (((hasFDerivAt_id p).sub_const _).const_smul (6 * r)).add_const _

/-- The map onto the box is smooth. -/
theorem contDiff_boxMap (r : ℝ) : ContDiff ℝ ∞ (boxMap r) :=
  ((contDiff_id.sub contDiff_const).const_smul _).add contDiff_const

/-- The derivative of the map onto the box. -/
theorem fderiv_boxMap (r : ℝ) (p w : ℝ × ℝ × ℝ) : fderiv ℝ (boxMap r) p w = (6 * r) • w := by
  rw [(hasFDerivAt_boxMap r p).fderiv]
  rfl

/-- The map onto the box is injective. -/
theorem boxMap_injective {r : ℝ} (hr : r ≠ 0) : Function.Injective (boxMap r) := fun p q h =>
  sub_left_injective (smul_right_injective _ (mul_ne_zero (by norm_num) hr)
    (add_right_cancel (show boxMap r p = boxMap r q from h)))

/-- The box in coordinates. -/
theorem mem_box_iff {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ × ℝ} :
    p ∈ box r ↔ |p.1 - 1 / 2| ≤ 3 * r ∧ |p.2.1 - 1 / 2| ≤ 3 * r ∧ |p.2.2 - 1 / 4| ≤ 3 * r := by
  constructor
  · rintro ⟨q, ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩, rfl⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2 c1 c2
    simp only [boxMap_apply, add_sub_cancel_left, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨ha, hb, hc⟩
    have key : ∀ {x c : ℝ}, |x - c| ≤ 3 * r → 0 ≤ 1 / 2 + (x - c) / (6 * r) ∧
        1 / 2 + (x - c) / (6 * r) ≤ 1 := fun {x c} h => by
      obtain ⟨h1, h2⟩ := abs_le.1 h
      have e1 : -(1 / 2) ≤ (x - c) / (6 * r) := (le_div_iff₀ (by positivity)).2 (by linarith)
      have e2 : (x - c) / (6 * r) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
      exact ⟨by linarith, by linarith⟩
    refine ⟨(1 / 2 + (p.1 - 1 / 2) / (6 * r), 1 / 2 + (p.2.1 - 1 / 2) / (6 * r),
      1 / 2 + (p.2.2 - 1 / 4) / (6 * r)), ⟨⟨(key ha).1, (key hb).1, (key hc).1⟩,
      (key ha).2, (key hb).2, (key hc).2⟩, ?_⟩
    rw [boxMap_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> field_simp <;> ring

/-- The box is closed. -/
theorem isClosed_box (r : ℝ) : IsClosed (box r) :=
  (isCompact_Icc.image (contDiff_boxMap r).continuous).isClosed

/-- The box does not reach the wall. -/
theorem box_lt_half {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32) {p : ℝ × ℝ × ℝ} (hp : p ∈ box r) :
    p.2.2 < 1 / 2 := by
  have := (abs_le.1 ((mem_box_iff hr).1 hp).2.2).2
  linarith

/-- A point of the frontier of the box is on one of its faces. -/
theorem le_abs_of_mem_frontier_box {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ frontier (box r)) :
    3 * r ≤ |p.1 - 1 / 2| ∨ 3 * r ≤ |p.2.1 - 1 / 2| ∨ 3 * r ≤ |p.2.2 - 1 / 4| := by
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨ha, hb, hc⟩ := h
  refine hp.2 (mem_interior.2 ⟨{q | |q.1 - 1 / 2| < 3 * r ∧ |q.2.1 - 1 / 2| < 3 * r ∧
    |q.2.2 - 1 / 4| < 3 * r}, fun q hq => (mem_box_iff hr).2 ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩,
    ?_, ha, hb, hc⟩)
  have h : ∀ f : ℝ × ℝ × ℝ → ℝ, ∀ c, Continuous f → IsOpen {q | |f q - c| < 3 * r} :=
    fun f c hf => isOpen_lt ((hf.sub continuous_const).abs) continuous_const
  exact (h _ _ continuous_fst).inter
    ((h _ _ continuous_snd.fst).inter (h _ _ continuous_snd.snd))

/-- The box as a cube of the plane times the line. -/
theorem isSurfaceCube_boxMap {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 32) :
    IsSurfaceCube openSquareOpens (surfacePt ∘ boxMap r) := by
  have hs := contDiff_boxMap r
  refine ⟨contMDiff_iff_contDiff.2 (hs.fst.prodMk hs.snd.fst), hs.snd.snd,
    fun x _ y _ h => boxMap_injective hr.ne' (surfacePt_injective h), fun x hx => ?_⟩
  obtain ⟨ha, hb, hc⟩ := (mem_box_iff hr).1 (mem_image_of_mem (boxMap r) hx)
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · show 0 < (boxMap r x).1; linarith
  · show (boxMap r x).1 < 1; linarith
  · show 0 < (boxMap r x).2.1; linarith
  · show (boxMap r x).2.1 < 1; linarith
  · show 0 ≤ (boxMap r x).2.2; linarith
  · show (boxMap r x).2.2 ≤ 1; linarith
  · have hd : ∀ w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ boxMap r) x w =
        fderiv ℝ (boxMap r) x w :=
      fun w => spaceDeriv_plane (hasFDerivAt_boxMap r x).differentiableAt w
    rw [hd, hd, hd]
    simp only [fderiv_boxMap, det3, Prod.smul_mk, smul_eq_mul]
    ring_nf
    positivity

/-! ### Webs in standard position -/

/-- The standard ball goes into the cube. -/
theorem ballCube_mem_Icc {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ standardBall) :
    ballCube z ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨z0, z0'⟩ := abs_le.1 (hz 0)
  obtain ⟨z1, z1'⟩ := abs_le.1 (hz 1)
  obtain ⟨z2, z2'⟩ := abs_le.1 (hz 2)
  rw [ballCube_apply]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] <;> linarith

/-- The image of a framed point of the picture in the box. -/
def boxFrame (r : ℝ) (x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (boxMap r (ballCube x.1), (6 * r) • ballCubeLin x.2.1, (6 * r) • ballCubeLin x.2.2)

/-- The ball in standard position is the box. -/
theorem image_standardBall_eq {r : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ}
    (hφ : ∀ z ∈ standardBall,
      cubeCoord (φ z) = (1 / 2 + r * z 2, 1 / 2 - r * z 1, 1 / 4 + r * z 0)) :
    φ '' standardBall = cubeCoord ⁻¹' box r := by
  have h : ∀ z, boxMap r (ballCube z) = (1 / 2 + r * z 2, 1 / 2 - r * z 1, 1 / 4 + r * z 0) :=
    fun z => by
      rw [boxMap_apply, ballCube_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨ballCube z, ballCube_mem_Icc hz, (h z).trans (hφ z hz).symm⟩
  · rintro ⟨q, ⟨⟨a1, b1, c1⟩, a2, b2, c2⟩, e⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at a1 a2 b1 b2 c1 c2
    set z : EuclideanSpace ℝ (Fin 3) := !₂[6 * q.2.2 - 3, 3 - 6 * q.2.1, 6 * q.1 - 3]
    have hz : z ∈ standardBall := fun k => by
      fin_cases k <;> simp [z, abs_le] <;> constructor <;> linarith
    refine ⟨z, hz, injective_cubeCoord ?_⟩
    rw [hφ z hz, ← e, boxMap_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [z] <;> ring

variable {n : ℕ}

/-- **The framed points of a web in the box** are the images of those of the picture. -/
theorem cubeFrames_inter_box {r : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ}
    (hφs : ContMDiff (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ φ)
    (hφ : ∀ z ∈ standardBall,
      cubeCoord (φ z) = (1 / 2 + r * z 2, 1 / 2 - r * z 1, 1 / 4 + r * z 0))
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))} {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : W.HasPicture φ standardBall A V fun _ => ∅) :
    cubeFrames W ∩ {z | z.1 ∈ box r} = boxFrame r '' (A ∩ pairsOver standardBall) := by
  have key : ∀ x ∈ (pairsOver standardBall : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))),
      cubeFrame (tangentPairMap φ x) = boxFrame r x := by
    intro x hx
    have h1 := (hasMFDerivAt_cubeCoord (φ x.1)).comp x.1
      ((hφs.mdifferentiable (by simp)) x.1).hasMFDerivAt
    have h2 : HasFDerivAt (boxMap r ∘ ballCube)
        ((6 * r) • ballCubeLin) x.1 := by
      refine ((hasFDerivAt_boxMap r _).comp x.1
        (ballCubeLin.hasFDerivAt.add_const (1 / 2, 1 / 2, 1 / 2))).congr_fderiv ?_
      ext1 w
      rfl
    have e : EqOn (cubeCoord ∘ φ) (boxMap r ∘ ballCube) standardBall := fun z hz => by
      simp only [Function.comp_apply, hφ z hz, boxMap_apply, ballCube_apply]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
    have hD := (uniqueMDiffOn_standardBall x.1 hx).eq h1.hasMFDerivWithinAt
      (h2.hasMFDerivAt.hasMFDerivWithinAt.congr_mono e (e hx) subset_rfl)
    have hw : ∀ w, cubeDeriv (φ x.1) (mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ x.1 w) =
        (6 * r) • ballCubeLin w := fun w => congrArg (fun L => L w) hD
    exact Prod.ext (e hx) (Prod.ext (hw _) (hw _))
  have hball := image_standardBall_eq hφ
  ext z
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hz⟩
    have hp' : p ∈ W.frames ∩ pairsOver (φ '' standardBall) :=
      ⟨hp, show p.1 ∈ φ '' standardBall from hball ▸ hz⟩
    rw [hW.1] at hp'
    obtain ⟨x, hx, rfl⟩ := hp'
    exact ⟨x, hx, (key x hx.2).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have hp := hW.1.symm ▸ mem_image_of_mem (tangentPairMap φ) hx
    exact ⟨⟨_, hp.1, key x hx.2⟩, mem_image_of_mem _ (ballCube_mem_Icc hx.2)⟩

/-- A web with a picture without vertices has no special point in the box. -/
theorem notMem_box_of_hasPicture {r : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 2 × ℝ}
    (hφ : ∀ z ∈ standardBall,
      cubeCoord (φ z) = (1 / 2 + r * z 2, 1 / 2 - r * z 1, 1 / 4 + r * z 0))
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))}
    (hW : W.HasPicture φ standardBall A ∅ fun _ => ∅) :
    ∀ p ∈ specialPoints W, p ∉ box r := by
  rintro _ ⟨q, hq, rfl⟩ hp
  have hq' : q ∈ φ '' standardBall := image_standardBall_eq hφ ▸ hp
  rcases hq with hq | hq
  · have : q ∈ W.vertices ∩ φ '' standardBall := ⟨hq, hq'⟩
    rw [hW.2.1] at this
    simp at this
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hq
    have : q ∈ W.states k ∩ φ '' standardBall := ⟨hk, hq'⟩
    rw [hW.2.2 k] at this
    simp at this

/-! ### The figure in the box -/

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- The picture in the box, coloured. -/
def boxFigure (r : ℝ) (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    Figure (VectorCat R n v) :=
  ((fun z => (z.1, z.2.1, z.2.2, colour v)) '' (boxFrame r '' (A ∩ pairsOver standardBall)), ∅)

/-- The picture in the box is that in the cube, moved. -/
theorem boxFigure_eq_map (r : ℝ) (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) :
    boxFigure (n := n) v r A = Figure.map (boxMap r) (ballCubeFigure v A, ∅) := by
  refine Prod.ext ?_ (image_empty _).symm
  simp only [boxFigure, Figure.map, ballCubeFigure, boxFrame, image_image, fderiv_boxMap]

/-- **The picture in the box as a figure of the plane times the line** lies in the box. -/
theorem boxFigure_toSurface {r : ℝ} (A : Set (TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))))
    {T : Figure (VectorCat R n v)} (hT : T = (ballCubeFigure v A, ∅)) :
    (boxFigure (n := n) v r A).toSurface.inside ((surfacePt ∘ boxMap r) '' Icc 0 1) =
        T.push (surfacePt ∘ boxMap r) ∧
      (boxFigure (n := n) v r A).toSurface.outside ((surfacePt ∘ boxMap r) '' Icc 0 1) = (∅, ∅) := by
  subst hT
  have hd : ∀ x w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ boxMap r) x w = fderiv ℝ (boxMap r) x w :=
    fun x w => spaceDeriv_plane (hasFDerivAt_boxMap r x).differentiableAt w
  have e : (boxFigure (n := n) v r A).toSurface =
      Figure.push (surfacePt ∘ boxMap r) (ballCubeFigure v A, ∅) := by
    rw [boxFigure_eq_map]
    simp only [Figure.toSurface, Figure.map, Figure.push, image_empty, image_image,
      Function.comp_apply, hd, surfacePt]
  have hmem : ∀ z ∈ (Figure.push (M := ℝ × ℝ) (surfacePt ∘ boxMap r)
      (ballCubeFigure (n := n) v A, ∅)).1, z.1 ∈ (surfacePt ∘ boxMap r) '' Icc 0 1 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨ballCube x.1, ballCube_mem_Icc hx.2, rfl⟩
  rw [e]
  refine ⟨Prod.ext (sep_eq_self_iff_mem_true.2 hmem) ?_, Prod.ext ?_ ?_⟩
  · simp [SurfaceFigure.inside, Figure.push]
  · exact eq_empty_iff_forall_notMem.2 fun z hz => hz.2 (hmem z hz.1)
  · simp [SurfaceFigure.outside, Figure.push]

end Skein.SLnCounit

end
