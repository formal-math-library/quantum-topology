import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.Presentation
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Normal.SwitchLayout
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.ChartStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Slab.GermPlacement

/-!
# Y-graphs in position for switches

After an ambient isotopy of space the box about both arcs of every Y-graph is seen coordinate by
coordinate: the three coordinates are increasing functions of the tilted coordinates of the
handlebody, the ordinates of different Y-graphs differ. So the link of a bracket carries a layout
of pairs of crossings, whose heights give the links that present the members.

## Main definitions

* `Canon.YGraphModel.switchBox`: the box.

## Main results

* `Canon.YGraphModel.IsSpatialFamily.exists_straightened`
* `Canon.YGraphModel.exists_switchLayout`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.YGraphModel

private abbrev V := EuclideanSpace ℝ (Fin 3)

/-- The lower ends of the sides of the box. -/
def boxLow : Fin 3 → ℝ := ![-(3 / 5), -(7 / 5), -(1 / 5)]

/-- The upper ends of the sides of the box. -/
def boxHigh : Fin 3 → ℝ := ![21 / 10, 7 / 5, 6 / 5]

/-- The box that holds, in the tilted coordinates, both arcs and the lift. -/
def switchBox : Set V := {p | ∀ k, p k ∈ Icc (boxLow k) (boxHigh k)}

/-- The sides are intervals. -/
theorem boxLow_lt_boxHigh (k : Fin 3) : boxLow k < boxHigh k := by
  fin_cases k <;> norm_num [boxLow, boxHigh]

/-- The box is compact. -/
theorem isCompact_switchBox : IsCompact switchBox := by
  have h : switchBox =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm '' Icc boxLow boxHigh := by
    ext p
    rw [ContinuousLinearEquiv.image_symm_eq_preimage]
    simp [switchBox, Pi.le_def, forall_and]
  rw [h]
  exact isCompact_Icc.image (ContinuousLinearEquiv.continuous _)

/-- The box lies in the handlebody. -/
theorem untilt_image_switchBox_subset : untilt '' switchBox ⊆ yGraphDomain := by
  rintro _ ⟨p, hp, rfl⟩
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  simp only [boxLow, boxHigh, mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  exact untilt_mem_domain (by linarith) (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)

/-- A map of the line onto the interval between `a` and `b`. -/
private def squash (a b y : ℝ) : ℝ := (a + b) / 2 + (b - a) / π * arctan y

/-- The way back. -/
private def unsquash (a b x : ℝ) : ℝ := tan (π / (b - a) * (x - (a + b) / 2))

private theorem squash_mem {a b : ℝ} (h : a < b) (y : ℝ) : squash a b y ∈ Ioo a b := by
  have hc : 0 < (b - a) / π := div_pos (sub_pos.2 h) pi_pos
  have h1 := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two y) hc
  have h2 := mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan y) hc
  rw [show (b - a) / π * (π / 2) = (b - a) / 2 by field_simp] at h1
  rw [show (b - a) / π * (-(π / 2)) = -((b - a) / 2) by field_simp] at h2
  constructor <;> unfold squash <;> linarith

private theorem unsquash_arg_mem {a b x : ℝ} (hx : x ∈ Ioo a b) :
    π / (b - a) * (x - (a + b) / 2) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hba : 0 < b - a := sub_pos.2 (hx.1.trans hx.2)
  have hc : 0 < π / (b - a) := div_pos pi_pos hba
  have h1 := mul_lt_mul_of_pos_left (show -((b - a) / 2) < x - (a + b) / 2 by linarith [hx.1]) hc
  have h2 := mul_lt_mul_of_pos_left (show x - (a + b) / 2 < (b - a) / 2 by linarith [hx.2]) hc
  rw [show π / (b - a) * -((b - a) / 2) = -(π / 2) by field_simp] at h1
  rw [show π / (b - a) * ((b - a) / 2) = π / 2 by field_simp] at h2
  exact ⟨h1, h2⟩

private theorem squash_unsquash {a b x : ℝ} (hx : x ∈ Ioo a b) :
    squash a b (unsquash a b x) = x := by
  have hm := unsquash_arg_mem hx
  have hba : b - a ≠ 0 := (sub_pos.2 (hx.1.trans hx.2)).ne'
  unfold squash unsquash
  rw [arctan_tan hm.1 hm.2]
  field_simp
  ring

private theorem hasDerivAt_squash (a b y : ℝ) :
    HasDerivAt (squash a b) ((b - a) / π * (1 / (1 + y ^ 2))) y :=
  ((hasDerivAt_arctan y).const_mul _).const_add _

private theorem hasDerivAt_unsquash {a b x : ℝ} (hx : x ∈ Ioo a b) :
    HasDerivAt (unsquash a b)
      (1 / cos (π / (b - a) * (x - (a + b) / 2)) ^ 2 * (π / (b - a))) x := by
  have hm := unsquash_arg_mem hx
  have h1 : HasDerivAt (fun u : ℝ => π / (b - a) * (u - (a + b) / 2)) (π / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub_const ((a + b) / 2)).const_mul (π / (b - a))
  exact (hasDerivAt_tan (cos_pos_of_mem_Ioo hm).ne').comp x h1

/-- Infinite sets have distinct representatives. -/
private theorem exists_injective_mem_infinite {α : Type*} :
    ∀ {n : ℕ} {T : Fin n → Set α}, (∀ i, (T i).Infinite) →
      ∃ y : Fin n → α, Injective y ∧ ∀ i, y i ∈ T i
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, T, hT => by
    obtain ⟨y, hy, hm⟩ := exists_injective_mem_infinite fun i => hT i.succ
    obtain ⟨z, hz, hzy⟩ := ((hT 0).sdiff (finite_range y)).nonempty
    exact ⟨Fin.cons z y, Fin.cons_injective_iff.2 ⟨hzy, hy⟩, Fin.cases hz hm⟩

/-- The coordinates of the handlebody undone preserve orientation. -/
theorem det_fderiv_untilt_pos (q : V) : 0 < (fderiv ℝ untilt q).toLinearMap.det := by
  let π' : Fin 3 → V →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hd := (contDiff_untilt.differentiable (by simp) q).hasFDerivAt
  set f : ℝ → ℝ := fun x => (1 - tiltSlope x)⁻¹ with hf
  have hfd : DifferentiableAt ℝ f (q 0) :=
    ((contDiff_tiltSlope.differentiable (by simp) _).const_sub 1).inv
      (one_sub_tiltSlope_pos _).ne'
  have k : ∀ i : Fin 3, i ≠ 1 → ∀ v, fderiv ℝ untilt q v i = v i := fun i hi v =>
    DFunLike.congr_fun (((π' i).hasFDerivAt.comp q hd).unique
      ((π' i).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun w => by
        fin_cases i <;> simp [π', untilt] at hi ⊢))) v
  have k1 : ∀ v, fderiv ℝ untilt q v 1 = q 1 * (deriv f (q 0) * v 0) + f (q 0) * v 1 := fun v => by
    have h := ((π' 1).hasFDerivAt (x := q)).mul
      (hfd.hasDerivAt.comp_hasFDerivAt q ((π' 0).hasFDerivAt (x := q)))
    have := DFunLike.congr_fun (((π' 1).hasFDerivAt.comp q hd).unique
      (h.congr_of_eventuallyEq (.of_forall fun w => by simp [π', untilt, hf, div_eq_mul_inv]))) v
    simpa [π'] using this
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, k 0 (by decide), k 2 (by decide), k1]
  exact inv_pos.2 (one_sub_tiltSlope_pos _)

namespace IsSpatialFamily

variable {K : Link} {d : ℕ} {W : Set V} {E : Fin d → V → V}

/-- An isotopy carries the boxes of the Y-graphs to places where each coordinate is an increasing
function of the tilted one, different Y-graphs at different ordinates. -/
theorem exists_straightened (hE : IsSpatialFamily K W E) (hB : untilt '' switchBox ⊆ W) :
    ∃ (ψ : AmbientIsotopy) (G : Fin d → Fin 3 → ℝ → ℝ),
      (∀ i k, ∀ x ∈ Icc (boxLow k) (boxHigh k), ∃ a, 0 < a ∧ HasDerivAt (G i k) a x) ∧
      (∀ i, ∀ p ∈ switchBox, ∀ k, ψ.toFun 1 (E i (untilt p)) k = G i k (p k)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ Icc (boxLow 1) (boxHigh 1), ∀ y ∈ Icc (boxLow 1) (boxHigh 1),
        G i 1 x ≠ G j 1 y := by
  obtain ⟨δ, hδ, hδW⟩ := isCompact_switchBox.exists_thickening_subset_open
    (hE.isOpen.preimage contDiff_untilt.continuous) (image_subset_iff.1 hB)
  let a : Fin 3 → ℝ := fun k => boxLow k - δ / 2
  let b : Fin 3 → ℝ := fun k => boxHigh k + δ / 2
  have hab : ∀ k, a k < b k := fun k => by simp only [a, b]; linarith [boxLow_lt_boxHigh k]
  have hside : ∀ {k x}, x ∈ Icc (boxLow k) (boxHigh k) → x ∈ Ioo (a k) (b k) := fun hx =>
    ⟨by simp only [a]; linarith [hx.1], by simp only [b]; linarith [hx.2]⟩
  let κ : V → V := fun y => WithLp.toLp 2 fun k => squash (a k) (b k) (y k)
  have hκW : ∀ y, untilt (κ y) ∈ W := by
    intro y
    refine hδW (Metric.mem_thickening_iff.2 ⟨WithLp.toLp 2 fun k =>
      max (boxLow k) (min (boxHigh k) (κ y k)), fun k => ⟨le_max_left _ _,
        max_le (boxLow_lt_boxHigh k).le (min_le_left _ _)⟩, ?_⟩)
    have h : ∀ k, (κ y k - max (boxLow k) (min (boxHigh k) (κ y k))) ^ 2 ≤ (δ / 2) ^ 2 := by
      intro k
      have hm := squash_mem (hab k) (y k)
      rw [show squash (a k) (b k) (y k) = κ y k from rfl] at hm
      simp only [a, b, mem_Ioo] at hm
      refine sq_le_sq' ?_ ?_ <;>
        rcases max_choice (boxLow k) (min (boxHigh k) (κ y k)) with e | e <;>
        rcases min_choice (boxHigh k) (κ y k) with e' | e' <;>
        linarith [hm.1, hm.2, le_max_left (boxLow k) (min (boxHigh k) (κ y k)),
          le_max_right (boxLow k) (min (boxHigh k) (κ y k)), min_le_left (boxHigh k) (κ y k),
          min_le_right (boxHigh k) (κ y k)]
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
    simp only [Real.dist_eq, sq_abs]
    nlinarith [h 0, h 1, h 2]
  have hκs : ContDiff ℝ ∞ κ := contDiff_euclidean.2 fun k =>
    contDiff_const.add (contDiff_const.mul
      (contDiff_arctan.comp (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff))
  have hκi : Injective κ := fun y z e => by
    ext k
    have := congrArg (fun w : V => w k) e
    simp [κ, squash, (sub_pos.2 (hab k)).ne', pi_ne_zero] at this
    exact this
  have hκd : ∀ y, 0 < (fderiv ℝ κ y).toLinearMap.det := by
    intro y
    have hd := (hκs.differentiable (by simp) y).hasFDerivAt
    have key : ∀ (k : Fin 3) (v : V),
        fderiv ℝ κ y v k = (b k - a k) / π * (1 / (1 + y k ^ 2)) * v k := fun k v =>
      DFunLike.congr_fun (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp y hd).unique
        (((hasDerivAt_squash (a k) (b k) (y k)).comp_hasFDerivAt y
          (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).congr_of_eventuallyEq
            (.of_forall fun w => rfl))) v
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
      Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, key]
    have : ∀ k, 0 < (b k - a k) / π * (1 + y k ^ 2)⁻¹ := fun k =>
      mul_pos (div_pos (sub_pos.2 (hab k)) pi_pos) (by positivity)
    exact mul_pos (mul_pos (this 0) (this 1)) (this 2)
  let f : Fin d → V → V := fun i y => E i (untilt (κ y))
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => contDiff_iff_contDiffAt.2 fun y =>
    (hE.contDiffAt i (hκW y)).comp y ((contDiff_untilt.comp hκs).contDiffAt)
  have hfd : ∀ i y, 0 < (fderiv ℝ (f i) y).toLinearMap.det := by
    intro i y
    have h1 := ((contDiff_untilt.differentiable (by simp) (κ y)).hasFDerivAt.comp y
      (hκs.differentiable (by simp) y).hasFDerivAt)
    have h2 := ((hE.contDiffAt i (hκW y)).differentiableAt (by simp)).hasFDerivAt
    have h3 : 0 < (fderiv ℝ (E i) (untilt (κ y))).toLinearMap.det := by
      have := (preservesOrientation_self_iff_det_pos _ _).1 (hE.orientation i _ (hκW y))
      rwa [Skein.Closure.differential_eq_fderiv] at this
    show 0 < (fderiv ℝ (E i ∘ untilt ∘ κ) y).toLinearMap.det
    rw [(h2.comp y h1).fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos h3 (mul_pos (det_fderiv_untilt_pos _) (hκd y))
  have hfe : ∀ i, Skein.IsPositiveEmbedding (standardOrientation 3) (f i) := fun i =>
    isPositiveEmbedding_of_det_fderiv_pos (hfs i) (fun y z e =>
      hκi (by simpa using congrArg tilt (hE.injOn i (hκW y) (hκW z) e))) (hfd i)
  obtain ⟨c, hc, hv⟩ := exists_injective_mem_infinite (T := fun i => range fun y => f i y 1) <| by
    intro i hfin
    have ho : IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) '' range (f i)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).isOpenMap (fun x =>
        ⟨EuclideanSpace.single 1 x, by simp⟩) _ (hfe i).1.isOpen_range
    rw [← range_comp] at ho
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ho _ ⟨0, rfl⟩
    exact (Ioo_infinite (show f i 0 1 - r < f i 0 1 + r by linarith))
      (hfin.subset (by rw [← Real.ball_eq_Ioo]; exact hball))
  choose v hv using hv
  let φ : Fin d → V → V := fun i y => f i (y + v i)
  have hφ : ∀ i, Skein.IsPositiveEmbedding (standardOrientation 3) (φ i) := fun i =>
    isPositiveEmbedding_of_det_fderiv_pos ((hfs i).comp (contDiff_id.add contDiff_const))
      ((hfe i).1.injective.comp (add_left_injective _)) fun y => by
        rw [show fderiv ℝ (φ i) y = fderiv ℝ (f i) (y + v i) from fderiv_comp_add_right _]
        exact hfd i _
  have hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)) := fun i j hij =>
    (hE.disjoint hij).mono (range_subset_iff.2 fun y => mem_image_of_mem (E i) (hκW (y + v i)))
      (range_subset_iff.2 fun y => mem_image_of_mem (E j) (hκW (y + v j)))
  let g : Fin d → V → V := fun i p =>
    WithLp.toLp 2 fun k => unsquash (a k) (b k) (p k) - v i k
  have hg : ∀ i, ContinuousOn (g i) switchBox := fun i =>
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k p hp =>
      (((hasDerivAt_unsquash (hside (hp k))).continuousAt.comp (f := fun q : V => q k)
        (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt).continuousWithinAt).sub
        continuousWithinAt_const)
  have hφg : ∀ i, ∀ p ∈ switchBox, φ i (g i p) = E i (untilt p) := fun i p hp => by
    refine congrArg (fun q => E i (untilt q)) ?_
    ext k
    simp [κ, g, squash_unsquash (hside (hp k))]
  let c₀ : Fin d → Fin 3 → ℝ := fun i k => φ i 0 k
  let G : ℝ → Fin d → Fin 3 → ℝ → ℝ := fun ε i k x =>
    c₀ i k + ε * (unsquash (a k) (b k) x - v i k)
  have hc₀ : ∀ i, c₀ i 1 = c i := fun i => by simpa [c₀, φ] using hv i
  have hsep : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      ∀ x ∈ Icc (boxLow 1) (boxHigh 1), ∀ y ∈ Icc (boxLow 1) (boxHigh 1),
        G ε i 1 x ≠ G ε j 1 y := by
    refine mem_nhdsWithin_of_mem_nhds (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    by_cases hij : i = j
    · exact .of_forall fun ε h => absurd hij h
    refine ((isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun ε (q : ℝ × ℝ) => G ε i 1 q.1 ≠ G ε j 1 q.2) fun q hq => ?_).mono
      fun ε h _ x hx y hy => h (x, y) ⟨hx, hy⟩
    have h1 := (hasDerivAt_unsquash (hside hq.1)).continuousAt
    have h2 := (hasDerivAt_unsquash (hside hq.2)).continuousAt
    have hi : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => G z.1 i 1 z.2.1) (0, q) :=
      continuousAt_const.add (continuousAt_fst.mul
        ((h1.comp_of_eq (continuousAt_fst.comp continuousAt_snd) rfl).sub continuousAt_const))
    have hj : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => G z.1 j 1 z.2.2) (0, q) :=
      continuousAt_const.add (continuousAt_fst.mul
        ((h2.comp_of_eq (continuousAt_snd.comp continuousAt_snd) rfl).sub continuousAt_const))
    refine ((hi.sub hj).eventually_ne (?_ : _ ≠ (0 : ℝ))).mono fun z hz => sub_ne_zero.1 hz
    simp [G, hc₀, sub_eq_zero, hc.ne hij]
  obtain ⟨ε, ⟨hε : 0 < ε, hG⟩, ψ, hψ⟩ := (((eventually_mem_nhdsWithin).and hsep).and
    (AmbientIsotopy.exists_straighten_charts hφ hd
      (isCompact_iUnion fun i => isCompact_switchBox.image_of_continuousOn (hg i))
      (fun _ => ContinuousLinearMap.id ℝ V) fun _ => by simp [ContinuousLinearMap.det])).exists
  refine ⟨ψ, G ε, fun i k x hx => ⟨_, ?_,
    (((hasDerivAt_unsquash (hside hx)).sub_const (v i k)).const_mul ε).const_add (c₀ i k)⟩,
    fun i p hp k => ?_, hG⟩
  · have h1 := cos_pos_of_mem_Ioo (unsquash_arg_mem (hside hx))
    have h2 : 0 < b k - a k := sub_pos.2 (hab k)
    positivity
  · rw [← hφg i p hp, hψ i _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩)]
    simp [G, g, c₀]

end IsSpatialFamily

/-- Where it may be lifted the first ellipse is well inside the box. -/
private theorem tilt_liftedEllipse_mem {h t : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (ht : |cos (2 * π * t)| ≤ 1 / 4) (k : Fin 3) :
    tilt (liftedEllipse h t) k ∈ Ioo (boxLow k) (boxHigh k) := by
  obtain ⟨c₁, c₂⟩ := abs_le.1 ht
  fin_cases k <;> simp [tilt, liftedEllipse, boxLow, boxHigh]
  · constructor <;> linarith
  · have hs : |tiltSlope (2 * cos (2 * π * t))| ≤ 1 / 4 := by
      have h1 : (1 : ℝ) ≤ √(1 + (2 * cos (2 * π * t)) ^ 2) :=
        one_le_sqrt.2 (by nlinarith)
      rw [tiltSlope, abs_div,
        abs_of_pos (by linarith : (0 : ℝ) < 2 * √(1 + (2 * cos (2 * π * t)) ^ 2)),
        div_le_iff₀ (by linarith), abs_mul, abs_two]
      linarith
    have hp : |sin (2 * π * t) * (1 - tiltSlope (2 * cos (2 * π * t)))| ≤ 5 / 4 := by
      rw [abs_mul]
      have h2 : |1 - tiltSlope (2 * cos (2 * π * t))| ≤ 5 / 4 := by
        obtain ⟨s₁, s₂⟩ := abs_le.1 hs
        exact abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_sin_le_one (2 * π * t), abs_nonneg (sin (2 * π * t)),
        abs_nonneg (1 - tiltSlope (2 * cos (2 * π * t)))]
    obtain ⟨p₁, p₂⟩ := abs_le.1 hp
    constructor <;> linarith
  · have h1 := profile_mem (cos (2 * π * t))
    have h2 : h * profile (cos (2 * π * t)) ≤ 1 := mul_le_one₀ hh.2 h1.1 h1.2
    have h3 := mul_nonneg hh.1 h1.1
    constructor <;> linarith

/-- The arc of the first ellipse between the crossings is well inside the box. -/
private theorem tilt_liftedEllipse_zero_mem {t : ℝ} (ht : |t| ≤ 1 / 4) (k : Fin 3) :
    tilt (liftedEllipse 0 t) k ∈ Ioo (boxLow k) (boxHigh k) := by
  have hθ : |2 * π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [pi_pos]
  obtain ⟨θ₁, θ₂⟩ := abs_le.1 hθ
  have hc := cos_nonneg_of_mem_Icc (x := 2 * π * t) ⟨θ₁, θ₂⟩
  fin_cases k <;> simp [tilt, liftedEllipse, boxLow, boxHigh] <;> norm_num
  · constructor <;> linarith [cos_le_one (2 * π * t)]
  · have hs : 0 ≤ tiltSlope (2 * cos (2 * π * t)) := div_nonneg (by linarith) (by positivity)
    have hp : |sin (2 * π * t) * (1 - tiltSlope (2 * cos (2 * π * t)))| ≤ 1 := by
      rw [abs_mul]
      refine mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) ?_
      rw [abs_of_pos (one_sub_tiltSlope_pos _)]
      linarith
    obtain ⟨p₁, p₂⟩ := abs_le.1 hp
    constructor <;> linarith

/-- The arc of the next ellipse between the crossings is well inside the box. -/
private theorem tilt_nextEllipse_mem {t : ℝ} (ht : |t| ≤ 1 / 12) (k : Fin 3) :
    tilt (nextEllipse t) k ∈ Ioo (boxLow k) (boxHigh k) := by
  have hθ : |2 * π * t| ≤ π / 6 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [pi_pos]
  obtain ⟨θ₁, θ₂⟩ := abs_le.1 hθ
  have hc := cos_nonneg_of_mem_Icc (x := 2 * π * t)
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h1 : sin (2 * π * t) ≤ 1 / 2 := sin_pi_div_six ▸
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) θ₂
  have h2 : -(1 / 2) ≤ sin (2 * π * t) := by
    rw [← sin_pi_div_six, ← sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) θ₁
  fin_cases k <;> simp [tilt, nextEllipse, tiltSlope, boxLow, boxHigh] <;> norm_num
  · constructor <;> linarith
  · constructor <;> linarith [cos_le_one (2 * π * t)]

/-- A point over the lifted part meets only the next ellipse, at the crossings. -/
private theorem stateCurve_eq_column {c : Bool × Fin 3} {s t u : ℝ}
    (ht : |cos (2 * π * t)| < 1 / 4) (hu : u ∈ Ioo (0 : ℝ) 1)
    (e : stateCurve 0 c s = !₂[2 * cos (2 * π * t), sin (2 * π * t), u]) :
    c = (false, 1) ∧ ∃ b : Bool,
      (∃ k : ℤ, t = (if b then 1 / 4 else -(1 / 4) : ℝ) + k) ∧
      ∃ k : ℤ, s = (if b then 1 / 12 else -(1 / 12) : ℝ) + k := by
  have hne : sin (2 * π * t) ≠ 0 := fun h => by
    have := sin_sq_add_cos_sq (2 * π * t)
    have := sq_lt_sq' (abs_lt.1 ht).1 (abs_lt.1 ht).2
    rw [h] at *
    linarith
  have e' : ∀ i, stateCurve 0 c s i = (!₂[2 * cos (2 * π * t), sin (2 * π * t), u] : V) i :=
    fun i => by rw [e]
  obtain ⟨_ | _, j⟩ := c <;> fin_cases j
  · have := e' 2
    simp [stateCurve_first, liftedEllipse] at this
    linarith [hu.1]
  · refine ⟨rfl, ?_⟩
    have h0 := e' 0
    have h1 := e' 1
    have h2 := e' 2
    simp [stateCurve_next, nextEllipse] at h0 h1 h2
    have hst : sin (2 * π * t) = 1 ∨ sin (2 * π * t) = -1 := sq_eq_one_iff.1 (by
      have := sin_sq_add_cos_sq (2 * π * t)
      rw [h0] at this
      simpa using this)
    have hcs : cos (2 * π * s) = √3 / 2 := by
      have h3 := sin_sq_add_cos_sq (2 * π * s)
      have h4 : cos (2 * π * s) ^ 2 = (√3 / 2) ^ 2 := by
        rw [div_pow, sq_sqrt (by norm_num)]
        rcases hst with h | h <;> rw [h] at h1 <;> nlinarith
      exact (pow_left_inj₀ (by linarith [hu.1]) (by positivity) (by norm_num)).1 h4
    have hrim : ∀ {x y : ℝ}, cos (2 * π * x) = cos (2 * π * y) →
        sin (2 * π * x) = sin (2 * π * y) → ∃ k : ℤ, x = y + k := fun {x y} hc hs => by
      obtain ⟨k, hk⟩ := rimPoint_eq_imp (Complex.ext (z := rimPoint y) (w := rimPoint x)
        (by rw [(rimPoint_re_im y).1, (rimPoint_re_im x).1, hc])
        (by rw [(rimPoint_re_im y).2, (rimPoint_re_im x).2, hs]))
      exact ⟨k, hk⟩
    rcases hst with h | h <;> rw [h] at h1
    · refine ⟨true, hrim ?_ ?_, hrim ?_ ?_⟩ <;>
        simp only [if_true, show 2 * π * (1 / 4) = π / 2 by ring,
          show 2 * π * (1 / 12) = π / 6 by ring, cos_pi_div_two, sin_pi_div_two,
          cos_pi_div_six, sin_pi_div_six] <;> linarith
    · refine ⟨false, hrim ?_ ?_, hrim ?_ ?_⟩ <;>
        simp only [Bool.false_eq_true, if_false, show 2 * π * -(1 / 4) = -(π / 2) by ring,
          show 2 * π * -(1 / 12) = -(π / 6) by ring, cos_neg, sin_neg, cos_pi_div_two,
          sin_pi_div_two, cos_pi_div_six, sin_pi_div_six] <;> linarith
  all_goals exfalso
  · have := e' 1
    simp [stateCurve, stateDisc, placed, lift] at this
    exact hne this.symm
  · have := e' 1
    simp [stateCurve, leafPoint, placed] at this
    exact hne this.symm
  · have := e' 2
    simp [stateCurve, leafPoint, placed] at this
    linarith [hu.1]
  · have := e' 2
    have hb := neg_one_le_cos (2 * π * s)
    simp [stateCurve, leafPoint, placed, (rimPoint_re_im s).1] at this
    linarith [hu.2]

section Positioned

variable {K : Link} {d : ℕ} {W : Set V} {E : Fin d → V → V} {ψ : AmbientIsotopy}
  {G : Fin d → Fin 3 → ℝ → ℝ}

/-- The curves of a Y-graph in the box are seen by the increasing functions. -/
private theorem read_curve
    (hψ : ∀ i, ∀ p ∈ switchBox, ∀ k, ψ.toFun 1 (E i (untilt p)) k = G i k (p k))
    (i : Fin d) {h : Fin d → ℝ} {a : Bool × Fin 3} {t : ℝ}
    (ht : ∀ k, tilt (stateCurve (h i) a t) k ∈ Ioo (boxLow k) (boxHigh k)) (k : Fin 3) :
    ψ.toFun 1 (stateComponents K E h (.inr (i, a)) t) k =
      G i k (tilt (stateCurve (h i) a t) k) := by
  rw [← hψ i _ (fun k => Ioo_subset_Icc_self (ht k)) k, untilt_tilt]
  rfl

/-- The first ellipse in the box is seen by the increasing functions. -/
private theorem read_first
    (hψ : ∀ i, ∀ p ∈ switchBox, ∀ k, ψ.toFun 1 (E i (untilt p)) k = G i k (p k))
    (i : Fin d) (h : Fin d → ℝ) {t : ℝ}
    (ht : ∀ k, tilt (liftedEllipse (h i) t) k ∈ Ioo (boxLow k) (boxHigh k)) (k : Fin 3) :
    ψ.toFun 1 (stateComponents K E h (.inr (i, false, 0)) t) k =
      G i k (tilt (liftedEllipse (h i) t) k) := by
  rw [read_curve hψ i (by simpa only [stateCurve_first] using ht), stateCurve_first]

/-- The next ellipse in the box is seen by the increasing functions. -/
private theorem read_next
    (hψ : ∀ i, ∀ p ∈ switchBox, ∀ k, ψ.toFun 1 (E i (untilt p)) k = G i k (p k))
    (i : Fin d) (h : Fin d → ℝ) {t : ℝ} (ht : |t| ≤ 1 / 12) (k : Fin 3) :
    ψ.toFun 1 (stateComponents K E h (.inr (i, false, 1)) t) k =
      G i k (tilt (nextEllipse t) k) := by
  rw [read_curve hψ i (by simpa only [stateCurve_next] using tilt_nextEllipse_mem ht),
    stateCurve_next]

/-- In the box the coordinates of a curve move with those of the handlebody. -/
private theorem hasDerivAt_read
    (hG : ∀ i k, ∀ x ∈ Icc (boxLow k) (boxHigh k), ∃ a, 0 < a ∧ HasDerivAt (G i k) a x)
    (hψ : ∀ i, ∀ p ∈ switchBox, ∀ k, ψ.toFun 1 (E i (untilt p)) k = G i k (p k))
    (i : Fin d) {a : Bool × Fin 3} {t : ℝ}
    (ht : ∀ k, tilt (stateCurve 0 a t) k ∈ Ioo (boxLow k) (boxHigh k)) (k : Fin 3) :
    ∃ α, 0 < α ∧
      HasDerivAt (fun u => ψ.toFun 1 (stateComponents K E (fun _ => 0) (.inr (i, a)) u) k)
        (α * deriv (fun u => tilt (stateCurve 0 a u) k) t) t := by
  have hs : ∀ k : Fin 3, ContDiff ℝ ∞ fun u => tilt (stateCurve 0 a u) k := fun k =>
    contDiff_euclidean.1 (contDiff_tilt.comp (contDiff_stateCurve_apply 0 a)) k
  obtain ⟨α, hα, hd⟩ := hG i k _ (Ioo_subset_Icc_self (ht k))
  refine ⟨α, hα,
    (hd.comp t ((hs k).differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_all.2 fun k =>
    (hs k).continuous.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (ht k))] with u hu
  exact read_curve hψ i hu k

/-- Only the lifted parts of the first ellipses depend on the lift. -/
private theorem stateComponents_eq_zero {h : Fin d → ℝ}
    {x : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3)} {t : ℝ}
    (hx : ∀ i, h i ≠ 0 → x = .inr (i, false, 0) → 1 / 4 ≤ |cos (2 * π * t)|) :
    stateComponents K E h x t = stateComponents K E (fun _ => 0) x t := by
  rcases x with n | ⟨i, b, j⟩
  · rfl
  by_cases hi : h i = 0
  · simp [stateComponents, hi]
  rcases b with _ | _
  · fin_cases j
    · simp [stateComponents, stateCurve_first, liftedEllipse,
        profile_eq_zero (hx i hi rfl)]
    all_goals simp [stateComponents, stateCurve, stateDisc, lift]
  · simp [stateComponents, stateCurve]

/-- A point over the lifted part between its two heights is one of the next ellipse of the same
Y-graph at a crossing. -/
private theorem exists_crossing_above (hE : IsSpatialFamily K W E) (hsW : stateRegion ⊆ W)
    (hB : untilt '' switchBox ⊆ W)
    (hG : ∀ i k, ∀ x ∈ Icc (boxLow k) (boxHigh k), ∃ a, 0 < a ∧ HasDerivAt (G i k) a x)
    (hψ : ∀ i, ∀ p ∈ switchBox, ∀ k, ψ.toFun 1 (E i (untilt p)) k = G i k (p k))
    {i : Fin d} {x : Fin K.numComponents ⊕ (Fin d × Bool × Fin 3)} {s t : ℝ}
    (ht : |cos (2 * π * t)| < 1 / 4)
    (hcol : ∀ k : Fin 3, k ≠ 2 → ψ.toFun 1 (stateComponents K E (fun _ => 0) x s) k =
      G i k (tilt (liftedEllipse 0 t) k))
    (h₂ : ψ.toFun 1 (stateComponents K E (fun _ => 0) x s) 2 ∈
      Ioo (G i 2 0) (G i 2 (profile (cos (2 * π * t))))) :
    x = .inr (i, false, 1) ∧ ∃ b : Bool,
      (∃ k : ℤ, t = (if b then 1 / 4 else -(1 / 4) : ℝ) + k) ∧
      ∃ k : ℤ, s = (if b then 1 / 12 else -(1 / 12) : ℝ) + k := by
  have hm := profile_mem (cos (2 * π * t))
  obtain ⟨u, hu, hGu⟩ := intermediate_value_Ioo hm.1 (fun y hy =>
    (hG i 2 y ⟨by simp [boxLow]; linarith [hy.1],
      by simp [boxHigh]; linarith [hy.2, hm.2]⟩).choose_spec.2.continuousAt.continuousWithinAt) h₂
  set X : V := !₂[2 * cos (2 * π * t), sin (2 * π * t), u]
  have hXb : tilt X ∈ switchBox := fun k => by
    fin_cases k
    · simpa [X, tilt, liftedEllipse] using
        Ioo_subset_Icc_self (tilt_liftedEllipse_mem (h := 0) (by simp) ht.le 0)
    · simpa [X, tilt, liftedEllipse] using
        Ioo_subset_Icc_self (tilt_liftedEllipse_mem (h := 0) (by simp) ht.le 1)
    · simp [X, tilt, boxLow, boxHigh]
      constructor <;> linarith [hu.1, hu.2, hm.2]
  have hXW : X ∈ W := untilt_tilt X ▸ hB (mem_image_of_mem _ hXb)
  have e : stateComponents K E (fun _ => 0) x s = E i X := by
    refine ψ.injective_at 1 ?_
    ext k
    conv_rhs => rw [← untilt_tilt X, hψ i _ hXb k]
    fin_cases k
    · simpa [X, tilt, liftedEllipse] using hcol 0 (by decide)
    · simpa [X, tilt, liftedEllipse] using hcol 1 (by decide)
    · simpa [X, tilt] using hGu.symm
  rcases x with n | ⟨j, c⟩
  · exact (hE.notMem i X hXW (mem_iUnion.2 ⟨n, s, e⟩)).elim
  have hmem : stateCurve 0 c s ∈ W := hsW (stateCurve_mem_region (by simp) _ _)
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hE.disjoint hij) (mem_image_of_mem (E i) hXW)
      (e ▸ mem_image_of_mem (E j) hmem)
  obtain ⟨rfl, h⟩ :=
    stateCurve_eq_column ht ⟨hu.1, hu.2.trans_le hm.2⟩ (hE.injOn i hmem hXW e)
  exact ⟨rfl, h⟩

/-- The sines and cosines at the crossings. -/
private theorem sin_cos_crossing (b : Bool) :
    sin (2 * π * if b then 1 / 4 else -(1 / 4)) = (if b then 1 else -1) ∧
      cos (2 * π * if b then 1 / 4 else -(1 / 4)) = 0 ∧
      sin (2 * π * if b then 1 / 12 else -(1 / 12)) = (if b then 1 / 2 else -(1 / 2)) ∧
      cos (2 * π * if b then 1 / 12 else -(1 / 12)) = √3 / 2 := by
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    simp only [show 2 * π * (1 / 4) = π / 2 by ring, show 2 * π * (1 / 12) = π / 6 by ring,
      show 2 * π * -(1 / 4) = -(π / 2) by ring, show 2 * π * -(1 / 12) = -(π / 6) by ring,
      cos_neg, sin_neg, cos_pi_div_two, sin_pi_div_two, cos_pi_div_six, sin_pi_div_six,
      and_self]

/-- The first coordinate of the first ellipse and its slope. -/
private theorem deriv_tilt_liftedEllipse_fst (t : ℝ) :
    deriv (fun u => tilt (stateCurve 0 (false, 0) u) 0) t = -(4 * π * sin (2 * π * t)) := by
  have hl : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  rw [show (fun u => tilt (stateCurve 0 (false, 0) u) 0) = fun u => 2 * cos (2 * π * u) from
    funext fun u => by simp [stateCurve_first, tilt, liftedEllipse], (hl.cos.const_mul 2).deriv]
  ring

end Positioned

/-- The curves of the Y-graphs of a bracket, read in space, carry a layout of pairs of crossings
whose heights present the members. -/
theorem exists_switchLayout {M : OrientedHomologySphere} {d : ℕ}
    {e : Fin d → V → M.carrier} {τ : Fin d × Bool × Fin 3 → Circle × ℂ → M.carrier}
    {N : Finset (Fin d) → OrientedHomologySphere}
    (hY : IsYGraphSurgeryLink M.orientation e τ)
    (hN : ∀ S, IsFramedSurgery M.orientation (N S).orientation
      fun c : {c : Fin d × Bool × Fin 3 // c.1 ∈ S} => τ c) :
    ∃ (L : Link) (P : L.SwitchLayout d) (φ : Fin L.numComponents → ℤ),
      ∀ (S : Finset (Fin d)) (F : SpatialFramedLink)
        (ε : Fin L.numComponents ≃ Fin F.numComponents),
        (∀ c, F.curve (ε c) = P.raised S c ∧ F.framingNumber (ε c) = φ c) →
          F.IsSurgeryPresentation (N S).orientation := by
  classical
  obtain ⟨K, W, E, φ₀, hE, hsW, hBW, hpres⟩ := exists_spatial_presentations hY hN
    (isCompact_switchBox.image contDiff_untilt.continuous) untilt_image_switchBox_subset
  obtain ⟨ψ, G, hG, hψ, hsep⟩ := hE.exists_straightened hBW
  let hS : Finset (Fin d) → Fin d → ℝ := fun S i => if i ∈ S then 0 else 1
  have hh : ∀ S i, hS S i = 0 ∨ hS S i = 1 := fun S i => by simp only [hS]; split_ifs <;> simp
  have hI : ∀ S i, hS S i ∈ Icc (0 : ℝ) 1 := fun S i => by rcases hh S i with h | h <;> simp [h]
  obtain ⟨F₀, e₀, he₀⟩ := hE.exists_isStateLink hsW (h := fun _ => 0) (fun _ => .inl rfl) φ₀
    Finset.univ
  choose FS hFS using fun S => hE.exists_isStateLink hsW (hh S) φ₀ Finset.univ
  choose eS heS using hFS
  let L : Link := (F₀.stage ψ 1).toLink
  let idx : Fin L.numComponents → Fin K.numComponents ⊕ (Fin d × Bool × Fin 3) := fun c =>
    (e₀.symm c).map id Subtype.val
  let comp : Fin d × Bool × Fin 3 → Fin L.numComponents := fun a =>
    e₀ (.inr ⟨a, Finset.mem_univ a⟩)
  have hcomp : ∀ a, idx (comp a) = .inr a := fun a => by simp [idx, comp]
  have hidx : Injective idx :=
    (Sum.map_injective.2 ⟨injective_id, Subtype.val_injective⟩).comp e₀.symm.injective
  let R : Finset (Fin d) → Fin L.numComponents → ℝ → V := fun S c t =>
    ψ.toFun 1 (stateComponents K E (hS S) (idx c) t)
  have hR : ∀ S c, R S c = ((FS S).stage ψ 1).curve (eS S (e₀.symm c)) := fun S c =>
    funext fun t => congrArg (ψ.toFun 1) (congrFun (heS S (e₀.symm c)).1 t).symm
  have hL : ∀ c t, L.curve c t = ψ.toFun 1 (stateComponents K E (fun _ => 0) (idx c) t) :=
    fun c t => congrArg (ψ.toFun 1)
      ((congrFun (congrArg F₀.curve (e₀.apply_symm_apply c).symm) t).trans
        (congrFun (he₀ (e₀.symm c)).1 t))
  -- the coordinates in the box
  have hmono : ∀ i k, StrictMonoOn (G i k) (Icc (boxLow k) (boxHigh k)) := fun i k =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hG i k x hx).choose_spec.2.continuousAt.continuousWithinAt)
      fun x hx => by
        obtain ⟨a, ha, hd⟩ := hG i k x (interior_subset hx)
        rwa [hd.deriv]
  have hcurve : ∀ a t, L.curve (comp a) t =
      ψ.toFun 1 (stateComponents K E (fun _ => 0) (.inr a) t) := fun a t => by rw [hL, hcomp]
  have hderiv : ∀ i a t, (∀ k, tilt (stateCurve 0 a t) k ∈ Ioo (boxLow k) (boxHigh k)) →
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ deriv (L.shadow (comp (i, a))) t =
        (α * deriv (fun u => tilt (stateCurve 0 a u) 0) t,
          β * deriv (fun u => tilt (stateCurve 0 a u) 1) t) := by
    intro i a t ht
    obtain ⟨α, hα, hd₀⟩ := hasDerivAt_read (K := K) hG hψ i ht 0
    obtain ⟨β, hβ, hd₁⟩ := hasDerivAt_read (K := K) hG hψ i ht 1
    refine ⟨α, β, hα, hβ, ((hd₀.prodMk hd₁).congr_of_eventuallyEq ?_).deriv⟩
    exact .of_forall fun u => by simp only [Link.shadow, hcurve]
  -- what moves
  have hstatic : ∀ S c t, R S c t = L.curve c t ∨
      ∃ i ∉ S, c = comp (i, false, 0) ∧ |cos (2 * π * t)| < 1 / 4 := by
    intro S c t
    refine or_iff_not_imp_right.2 fun h => ?_
    simp only [R, hL]
    refine congrArg _ (stateComponents_eq_zero fun i hi hc => not_lt.1 fun ht =>
      h ⟨i, fun hiS => hi (by simp [hS, hiS]), hidx (hc.trans (hcomp _).symm), ht⟩)
  have hmove : ∀ S c t, (∀ᶠ u in 𝓝 t, R S c u 2 = L.curve c u 2) ∨
      ∃ i ∉ S, c = comp (i, false, 0) ∧ |cos (2 * π * t)| ≤ 1 / 4 := by
    intro S c t
    refine or_iff_not_imp_right.2 fun h => ?_
    by_cases hc : ∃ i ∉ S, c = comp (i, false, 0)
    · obtain ⟨i, hi, hc⟩ := hc
      have ht : 1 / 4 < |cos (2 * π * t)| := not_le.1 fun ht => h ⟨i, hi, hc, ht⟩
      filter_upwards [((continuous_cos.comp (continuous_const.mul continuous_id)).abs.tendsto
        t).eventually_const_lt ht] with u hu
      rcases hstatic S c u with h' | ⟨-, -, -, hu'⟩
      · rw [h']
      · exact absurd hu' (not_lt.2 hu.le)
    · refine .of_forall fun u => ?_
      rcases hstatic S c u with h' | ⟨i, hi, hc', -⟩
      · rw [h']
      · exact absurd ⟨i, hi, hc'⟩ hc
  have hmove' : ∀ S c t, R S c t 2 = L.curve c t 2 ∨
      ∃ i ∉ S, c = comp (i, false, 0) ∧ |cos (2 * π * t)| < 1 / 4 := fun S c t =>
    (hstatic S c t).imp_left fun h => by rw [h]
  have hmoving : ∀ {S i t}, i ∉ S → |cos (2 * π * t)| < 1 / 4 → ∀ k,
      L.curve (comp (i, false, 0)) t k = G i k (tilt (liftedEllipse 0 t) k) ∧
      R S (comp (i, false, 0)) t k = G i k (tilt (liftedEllipse 1 t) k) := fun {S i t} hi ht k => by
    simp only [R, hcurve, hcomp]
    rw [read_first hψ i (hS S) (tilt_liftedEllipse_mem (hI S i) ht.le),
      read_first hψ i (fun _ => 0) (tilt_liftedEllipse_mem (by simp) ht.le)]
    simp [hS, hi]
  have hshadow : ∀ S c t (k : Fin 3), k ≠ 2 → R S c t k = L.curve c t k := by
    intro S c t k hk
    rcases hstatic S c t with h | ⟨i, hi, rfl, ht⟩
    · rw [h]
    · rw [(hmoving hi ht k).1, (hmoving hi ht k).2]
      fin_cases k <;> simp [tilt, liftedEllipse] at hk ⊢
  let ut : Bool → ℝ := fun b => if b then 1 / 12 else -(1 / 12)
  let lt' : Bool → ℝ := fun b => if b then 1 / 4 else -(1 / 4)
  have hsin : ∀ b, sin (2 * π * lt' b) = (if b then 1 else -1) ∧ cos (2 * π * lt' b) = 0 ∧
      sin (2 * π * ut b) = (if b then 1 / 2 else -(1 / 2)) ∧ cos (2 * π * ut b) = √3 / 2 :=
    sin_cos_crossing
  have hlt : ∀ b, |lt' b| ≤ 1 / 4 := fun b => by cases b <;> simp [lt']
  have hut : ∀ b, |ut b| ≤ 1 / 12 := fun b => by cases b <;> simp [ut]
  have hlow : ∀ i b, (∀ S, ∀ k, R S (comp (i, false, 0)) (lt' b) k = G i k
      (tilt (liftedEllipse (hS S i) (lt' b)) k)) ∧
      (∀ k, L.curve (comp (i, false, 0)) (lt' b) k = G i k (tilt (liftedEllipse 0 (lt' b)) k)) ∧
      ∀ k, L.curve (comp (i, false, 1)) (ut b) k = G i k (tilt (nextEllipse (ut b)) k) := by
    intro i b
    refine ⟨fun S k => ?_, fun k => ?_, fun k => ?_⟩ <;> simp only [R, hcurve, hcomp]
    · exact read_first hψ i (hS S)
        (tilt_liftedEllipse_mem (hI S i) (by rw [(hsin b).2.1]; norm_num)) k
    · exact read_first hψ i (fun _ => 0) (tilt_liftedEllipse_zero_mem (hlt b)) k
    · exact read_next hψ i (fun _ => 0) (hut b) k
  have htimes : ∀ b, ∀ k : Fin 3, k ≠ 2 →
      tilt (nextEllipse (ut b)) k = tilt (liftedEllipse 0 (lt' b)) k := fun b k hk => by
    obtain ⟨s₁, s₂, s₃, -⟩ := hsin b
    fin_cases k <;> simp [tilt, nextEllipse, liftedEllipse, s₁, s₂, s₃] at hk ⊢
  refine ⟨L,
    { upper := fun i => comp (i, false, 1)
      lower := fun i => comp (i, false, 0)
      upperTime := fun _ => ut
      lowerTime := fun _ => lt'
      height := fun S c t => R S c t 2
      ne := fun i h => by simpa [hcomp] using congrArg idx h
      upper_lt := fun i => by norm_num [ut]
      upper_lt_add_one := fun i => by norm_num [ut]
      lower_lt := fun i => by norm_num [lt']
      lower_lt_add_one := fun i => by norm_num [lt']
      shadow_eq := fun i b => Prod.ext
        (((hlow i b).2.2 0).trans ((congrArg _ (htimes b 0 (by decide))).trans
          ((hlow i b).2.1 0).symm))
        (((hlow i b).2.2 1).trans ((congrArg _ (htimes b 1 (by decide))).trans
          ((hlow i b).2.1 1).symm))
      higher := fun i b => by
        rw [(hlow i b).2.2, (hlow i b).2.1]
        refine hmono i 2 (Ioo_subset_Icc_self (tilt_liftedEllipse_zero_mem (hlt b) 2))
          (Ioo_subset_Icc_self (tilt_nextEllipse_mem (hut b) 2)) ?_
        simp [tilt, nextEllipse, liftedEllipse, (hsin b).2.2.2]
      cross_mul_cross_neg := fun i => ?_
      rise_upper := fun i t ht => ?_
      rise_lower := fun i t ht => ?_
      ordinate_ne := fun i j hij => ?_
      contDiff_height := fun S c => by
        rw [hR]; exact contDiff_euclidean.1 (((FS S).stage ψ 1).smooth _) 2
      periodic_height := fun S c t => by
        simp only [hR]
        exact congrArg (fun v : V => v 2) (((FS S).stage ψ 1).periodic _ t)
      height_eq_or_immersed := fun S c t => ?_
      height_ne := fun S p q h₁ h₂ => ?_
      switched := fun S i hi b => ?_
      flipped := fun S p q hpq hlt₀ hlt₁ => ?_ },
    fun c => φ₀ (idx c), fun S F ε hF => ?_⟩
  · show Link.planeCross (deriv (L.shadow _) (ut false)) (deriv (L.shadow _) (lt' false)) *
      Link.planeCross (deriv (L.shadow _) (ut true)) (deriv (L.shadow _) (lt' true)) < 0
    have hu : ∀ b, ∃ β, 0 < β ∧ deriv (L.shadow (comp (i, false, 1))) (ut b) = (0, β) := fun b => by
      obtain ⟨α, β, -, hβ, h⟩ := hderiv i (false, 1) (ut b) fun k => by
        rw [stateCurve_next]; exact tilt_nextEllipse_mem (hut b) k
      refine ⟨_, ?_, h.trans (Prod.ext (by simp [stateCurve_next, tilt, nextEllipse]) rfl)⟩
      refine mul_pos hβ ?_
      simp only [stateCurve_next]
      exact deriv_tilt_nextEllipse_pos ((hut b).trans_lt (by norm_num))
    have hl : ∀ b, ∃ α x, 0 < α ∧ deriv (L.shadow (comp (i, false, 0))) (lt' b) =
        (α * -(4 * π * (if b then 1 else -1)), x) := fun b => by
      obtain ⟨α, β, hα, -, h⟩ := hderiv i (false, 0) (lt' b) fun k => by
        rw [stateCurve_first]; exact tilt_liftedEllipse_zero_mem (hlt b) k
      exact ⟨α, _, hα, by rw [h, deriv_tilt_liftedEllipse_fst, (hsin b).1]⟩
    obtain ⟨β₀, hβ₀, hu₀⟩ := hu false
    obtain ⟨β₁, hβ₁, hu₁⟩ := hu true
    obtain ⟨α₀, x₀, hα₀, hl₀⟩ := hl false
    obtain ⟨α₁, x₁, hα₁, hl₁⟩ := hl true
    rw [hu₀, hu₁, hl₀, hl₁]
    simp only [Link.planeCross, Bool.false_eq_true, if_false, if_true]
    nlinarith [mul_pos (mul_pos hβ₀ hα₀) (mul_pos hβ₁ hα₁), mul_pos pi_pos pi_pos,
      mul_pos (mul_pos (mul_pos hβ₀ hα₀) (mul_pos hβ₁ hα₁)) (mul_pos pi_pos pi_pos)]
  · have hb : |t| ≤ 1 / 12 := abs_le.2 (by simpa [ut] using ht)
    obtain ⟨α, β, -, hβ, h⟩ := hderiv i (false, 1) t fun k => by
      rw [stateCurve_next]; exact tilt_nextEllipse_mem hb k
    rw [h]
    refine mul_pos hβ ?_
    simp only [stateCurve_next]
    exact deriv_tilt_nextEllipse_pos (hb.trans_lt (by norm_num))
  · have hb : |t| ≤ 1 / 4 := abs_le.2 (by simpa [lt'] using ht)
    obtain ⟨α, β, -, hβ, h⟩ := hderiv i (false, 0) t fun k => by
      rw [stateCurve_first]; exact tilt_liftedEllipse_zero_mem hb k
    rw [h]
    refine mul_pos hβ ?_
    simp only [stateCurve_first]
    exact deriv_tilt_liftedEllipse_pos 0 hb
  · have hval : ∀ i, ∀ P ∈ L.shadow (comp (i, false, 1)) '' Icc (ut false) (ut true) ∪
        L.shadow (comp (i, false, 0)) '' Icc (lt' false) (lt' true),
        ∃ x ∈ Icc (boxLow 1) (boxHigh 1), P.2 = G i 1 x := by
      rintro i _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · have hb : |t| ≤ 1 / 12 := abs_le.2 (by simpa [ut] using ht)
        refine ⟨_, Ioo_subset_Icc_self (tilt_nextEllipse_mem hb 1), ?_⟩
        show L.curve _ t 1 = _
        rw [hcurve]
        exact read_next hψ i (fun _ => 0) hb 1
      · have hb : |t| ≤ 1 / 4 := abs_le.2 (by simpa [lt'] using ht)
        refine ⟨_, Ioo_subset_Icc_self (tilt_liftedEllipse_zero_mem hb 1), ?_⟩
        show L.curve _ t 1 = _
        rw [hcurve]
        exact read_first hψ i (fun _ => 0) (tilt_liftedEllipse_zero_mem hb) 1
    intro P hP Q hQ
    obtain ⟨x, hx, hPx⟩ := hval i P hP
    obtain ⟨y, hy, hQy⟩ := hval j Q hQ
    rw [hPx, hQy]
    exact hsep i j hij x hx y hy
  · rcases hmove S c t with h | ⟨i, -, rfl, ht⟩
    · exact .inl h
    refine .inr ?_
    obtain ⟨α, β, hα, -, h⟩ := hderiv i (false, 0) t fun k => by
      rw [stateCurve_first]; exact tilt_liftedEllipse_mem (by simp) ht k
    rw [h, deriv_tilt_liftedEllipse_fst]
    intro h0
    have := congrArg Prod.fst h0
    simp [hα.ne', pi_ne_zero] at this
    have h3 := sin_sq_add_cos_sq (2 * π * t)
    rw [this] at h3
    nlinarith [abs_le.1 ht, sq_abs (cos (2 * π * t)), abs_nonneg (cos (2 * π * t))]
  · have hxy : R S p.1 p.2 = R S q.1 q.2 := by
      ext k
      fin_cases k
      · rw [hshadow S _ _ _ (by decide), hshadow S _ _ _ (by decide)]
        exact congrArg Prod.fst h₁
      · rw [hshadow S _ _ _ (by decide), hshadow S _ _ _ (by decide)]
        exact congrArg Prod.snd h₁
      · exact h₂
    rw [hR, hR] at hxy
    obtain ⟨hpq, hk⟩ := ((FS S).stage ψ 1).eq_imp _ _ _ _ hxy
    exact ⟨e₀.symm.injective ((eS S).injective hpq), hk⟩
  · show R S (comp (i, false, 0)) (lt' b) 2 > R S (comp (i, false, 1)) (ut b) 2
    rcases hmove' S (comp (i, false, 1)) (ut b) with h | ⟨j, -, hj, -⟩
    swap
    · simpa [hcomp] using congrArg idx hj
    rw [h, (hlow i b).2.2, (hlow i b).1]
    refine hmono i 2 (Ioo_subset_Icc_self (tilt_nextEllipse_mem (hut b) 2))
      (Ioo_subset_Icc_self (tilt_liftedEllipse_mem (hI S i)
        (by rw [(hsin b).2.1]; norm_num) 2)) ?_
    simp [tilt, nextEllipse, liftedEllipse, (hsin b).2.1, (hsin b).2.2.2, hS, hi]
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), sqrt_nonneg (3 : ℝ)]
  · obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    dsimp only at hpq hlt₀ hlt₁ ⊢
    rcases hmove' S p₁ p₂ with hp | ⟨i, hi, rfl, hti⟩
    · rcases hmove' S q₁ q₂ with hq | ⟨j, hj, rfl, htj⟩
      · rw [hp, hq] at hlt₁; linarith
      · have hup : L.curve (comp (j, false, 0)) q₂ 2 ≤ R S (comp (j, false, 0)) q₂ 2 := by
          rw [(hmoving hj htj 2).1, (hmoving hj htj 2).2]
          exact (hmono j 2).monotoneOn
            (Ioo_subset_Icc_self (tilt_liftedEllipse_mem (by simp) htj.le 2))
            (Ioo_subset_Icc_self (tilt_liftedEllipse_mem (by simp) htj.le 2))
            (by simp [tilt, liftedEllipse, (profile_mem _).1])
        rw [hp] at hlt₁
        linarith
    · rcases hmove' S q₁ q₂ with hq | ⟨j, hj, rfl, htj⟩
      swap
      · have h1 : L.curve (comp (i, false, 0)) p₂ 1 = L.curve (comp (j, false, 0)) q₂ 1 :=
          congrArg Prod.snd hpq
        rw [(hmoving hi hti 1).1, (hmoving hj htj 1).1] at h1
        obtain rfl : i = j := by
          by_contra hij
          exact hsep i j hij _ (Ioo_subset_Icc_self (tilt_liftedEllipse_mem (by simp) hti.le 1)) _
            (Ioo_subset_Icc_self (tilt_liftedEllipse_mem (by simp) htj.le 1)) h1
        rw [(hmoving hi hti 2).1, (hmoving hi htj 2).1] at hlt₀
        simp [tilt, liftedEllipse] at hlt₀
      rw [hq, (hmoving hi hti 2).2] at hlt₁
      rw [(hmoving hi hti 2).1] at hlt₀
      simp [tilt, liftedEllipse] at hlt₀ hlt₁
      rw [hL] at hlt₀ hlt₁
      obtain ⟨hq₁, b, hb⟩ := exists_crossing_above hE hsW hBW hG hψ hti (x := idx q₁) (s := q₂)
        (fun k hk => by
          rw [← (hmoving hi hti k).1, ← hL]
          fin_cases k
          · exact (congrArg Prod.fst hpq).symm
          · exact (congrArg Prod.snd hpq).symm
          · exact absurd rfl hk)
        ⟨hlt₀, hlt₁⟩
      exact ⟨i, hi, b, ⟨rfl, hb.1⟩, hidx (hq₁.trans (hcomp _).symm), hb.2⟩
  · have hP : F.IsIsotopicUnoriented (FS S) := by
      refine (SpatialFramedLink.isIsotopicUnoriented_of_image
        ((eS S).symm.trans (e₀.trans ε)) ψ (fun k => ?_) fun k => ?_).symm
      · obtain ⟨x, rfl⟩ := (eS S).surjective k
        rw [show ((eS S).symm.trans (e₀.trans ε)) (eS S x) = ε (e₀ x) from
          congrArg (fun y => ε (e₀ y)) ((eS S).symm_apply_apply x), (hF (e₀ x)).1, ← range_comp]
        refine congrArg range (funext fun t => ?_)
        ext k
        have hkey : ψ.toFun 1 ((FS S).curve (eS S x) t) = R S (e₀ x) t := by
          simp [R, idx, (heS S x).1]
        rw [comp_apply, hkey]
        fin_cases k
        · exact hshadow S _ t 0 (by decide)
        · exact hshadow S _ t 1 (by decide)
        · rfl
      · obtain ⟨x, rfl⟩ := (eS S).surjective k
        rw [show ((eS S).symm.trans (e₀.trans ε)) (eS S x) = ε (e₀ x) from
          congrArg (fun y => ε (e₀ y)) ((eS S).symm_apply_apply x), (hF (e₀ x)).2, (heS S x).2]
        exact congrArg (fun y => φ₀ (Sum.map id Subtype.val y)) (e₀.symm_apply_apply x)
    exact (hpres S (hS S) (FS S) (fun i hi => by simp [hS, hi]) (fun i hi => by simp [hS, hi])
      ⟨eS S, heS S⟩).of_isIsotopicUnoriented hP

end Canon.YGraphModel

end
