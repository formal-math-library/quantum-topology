/-
Planar surfaces with boundary: the closed disc with round holes is a surface of genus zero.
-/
import Canon.Lemmas.Surface.DiscType
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The disc with `k` holes has type `(0, k + 1, 0)`

Remove from the closed unit disc of the plane `k` open round discs whose closures are pairwise
disjoint and lie in the open unit disc.  What is left is a surface of genus zero with `k + 1`
boundary circles (`Surface.isOfType_closedBall_diff_balls`); so is the disc without topological
discs (`Surface.isOfType_closedBall_diff_discs`).  For `k = 1` this is a closed
annulus (`Surface.isOfType_annulus`) and for `k = 2` a pair of pants (`Surface.isOfType_pants`).

The proof places the closed unit disc on the closed lower hemisphere of the unit sphere by the
inverse stereographic projection `Surface.stereoPlane`.  The removed discs of the sphere are
then the open upper hemisphere, which is the image of the open unit disc under the mirror image
of the same projection, and the images of the `k` holes, each of which is the image of the open
unit disc under the projection composed with an affine map of the plane.
-/

open Set Metric Topology

noncomputable section

namespace Surface

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of the standard surface of genus zero. -/
def mirrorZero : standard 0 ≃ₜ standard 0 where
  toFun q := ⟨point₃ ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    (-(q : EuclideanSpace ℝ (Fin 3)) 2), by
      apply point₃_mem_standard_zero
      have := mem_standard_zero.1 q.2
      linarith⟩
  invFun q := ⟨point₃ ((q : EuclideanSpace ℝ (Fin 3)) 0) ((q : EuclideanSpace ℝ (Fin 3)) 1)
    (-(q : EuclideanSpace ℝ (Fin 3)) 2), by
      apply point₃_mem_standard_zero
      have := mem_standard_zero.1 q.2
      linarith⟩
  left_inv q := by
    apply Subtype.ext
    simp only [point₃_zero, point₃_one, point₃_two, neg_neg]
    exact point₃_eta _
  right_inv q := by
    apply Subtype.ext
    simp only [point₃_zero, point₃_one, point₃_two, neg_neg]
    exact point₃_eta _
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_point₃ ?_ ?_ ?_) _
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val
    · exact ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg

/-- The reflection changes the sign of the third coordinate. -/
theorem mirrorZero_two (q : standard 0) :
    (mirrorZero q : EuclideanSpace ℝ (Fin 3)) 2 = -(q : EuclideanSpace ℝ (Fin 3)) 2 :=
  rfl

/-- The reflection is an involution. -/
theorem mirrorZero_mirrorZero (q : standard 0) : mirrorZero (mirrorZero q) = q :=
  mirrorZero.left_inv q

/-- The mirror image of the inverse stereographic projection: an open embedding of the plane
into the standard surface of genus zero that misses the pole `(0, 0, -1)`. -/
def stereoUpper (x : EuclideanSpace ℝ (Fin 2)) : standard 0 := mirrorZero (stereoPlane x)

/-- The mirror image of the inverse stereographic projection is an open embedding. -/
theorem isOpenEmbedding_stereoUpper : IsOpenEmbedding stereoUpper :=
  mirrorZero.isOpenEmbedding.comp isOpenEmbedding_stereoPlane

/-- The image of the closed unit disc under the inverse stereographic projection is the closed
lower hemisphere. -/
theorem image_stereoPlane_closedBall :
    stereoPlane '' closedBall 0 1 = {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0} :=
  image_stereo_closedBall _

/-- The image of the open unit disc under the mirrored projection is the open upper
hemisphere. -/
theorem image_stereoUpper_ball :
    stereoUpper '' ball 0 1 = {q : standard 0 | 0 < (q : EuclideanSpace ℝ (Fin 3)) 2} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : stereoPlane x ∈ stereoPlane '' ball 0 1 := ⟨x, hx, rfl⟩
    rw [image_stereoPlane_ball] at h
    have h' : (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 < 0 := h
    show 0 < (mirrorZero (stereoPlane x) : EuclideanSpace ℝ (Fin 3)) 2
    rw [mirrorZero_two]
    linarith
  · intro hq
    have hq' : 0 < (q : EuclideanSpace ℝ (Fin 3)) 2 := hq
    have h : mirrorZero q ∈ stereoPlane '' ball 0 1 := by
      rw [image_stereoPlane_ball]
      show (mirrorZero q : EuclideanSpace ℝ (Fin 3)) 2 < 0
      rw [mirrorZero_two]
      linarith
    obtain ⟨x, hx, hxq⟩ := h
    refine ⟨x, hx, ?_⟩
    show mirrorZero (stereoPlane x) = q
    rw [hxq, mirrorZero_mirrorZero]

/-- The image of the closed unit disc under the mirrored projection is the closed upper
hemisphere. -/
theorem image_stereoUpper_closedBall :
    stereoUpper '' closedBall 0 1 =
      {q : standard 0 | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2} := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : stereoPlane x ∈ stereoPlane '' closedBall 0 1 := ⟨x, hx, rfl⟩
    rw [image_stereoPlane_closedBall] at h
    have h' : (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := h
    show 0 ≤ (mirrorZero (stereoPlane x) : EuclideanSpace ℝ (Fin 3)) 2
    rw [mirrorZero_two]
    linarith
  · intro hq
    have hq' : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 := hq
    have h : mirrorZero q ∈ stereoPlane '' closedBall 0 1 := by
      rw [image_stereoPlane_closedBall]
      show (mirrorZero q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0
      rw [mirrorZero_two]
      linarith
    obtain ⟨x, hx, hxq⟩ := h
    refine ⟨x, hx, ?_⟩
    show mirrorZero (stereoPlane x) = q
    rw [hxq, mirrorZero_mirrorZero]

/-- The affine map `x ↦ c + r x` carries the open unit disc onto the open disc of radius `r`
about `c`. -/
theorem image_affine_ball (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (fun x : EuclideanSpace ℝ (Fin 2) => c + r • x) '' ball 0 1 = ball c r := by
  ext y
  simp only [mem_image, mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖x‖ < r * 1 := mul_lt_mul_of_pos_left hx hr
      _ = r := mul_one r
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr, mul_one]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The affine map `x ↦ c + r x` carries the closed unit disc onto the closed disc of radius
`r` about `c`. -/
theorem image_affine_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (fun x : EuclideanSpace ℝ (Fin 2) => c + r • x) '' closedBall 0 1 = closedBall c r := by
  ext y
  simp only [mem_image, mem_closedBall, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    calc r * ‖x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hx hr.le
      _ = r := mul_one r
  · intro hy
    refine ⟨r⁻¹ • (y - c), ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
      exact hy
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

/-- The affine map `x ↦ c + r x` with `r > 0` is an open embedding of the plane. -/
theorem isOpenEmbedding_affine (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin 2) => c + r • x :=
  ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)).isOpenEmbedding

/-- **The disc with topological holes.**  The closed unit disc of the plane minus the images of
the open unit disc under `k` open embeddings of the plane, whose images of the closed unit disc
are pairwise disjoint and lie in the open unit disc, is a surface of genus zero with `k + 1`
boundary circles and no punctures. -/
theorem isOfType_closedBall_diff_discs {k : ℕ}
    (f : Fin k → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hf : ∀ i, IsOpenEmbedding (f i)) (hsub : ∀ i, f i '' closedBall 0 1 ⊆ ball 0 1)
    (hdisj : Pairwise fun i j => Disjoint (f i '' closedBall 0 1) (f j '' closedBall 0 1)) :
    IsOfType ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, f i '' ball 0 1) 0 (k + 1)
      0 := by
  have hinj : Function.Injective stereoPlane := isOpenEmbedding_stereoPlane.injective
  set D : Fin (k + 1) → EuclideanSpace ℝ (Fin 2) → standard 0 :=
    Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin 2) → standard 0) stereoUpper
      (fun i x => stereoPlane (f i x)) with hD
  have hDlast : D (Fin.last k) = stereoUpper := by
    rw [hD, Fin.lastCases_last]
  have hDcast : ∀ i : Fin k, D i.castSucc = fun x => stereoPlane (f i x) := fun i => by
    rw [hD, Fin.lastCases_castSucc]
  have hball : ∀ i : Fin k, D i.castSucc '' ball 0 1 = stereoPlane '' (f i '' ball 0 1) := by
    intro i
    rw [hDcast, image_image]
  have hcball : ∀ i : Fin k,
      D i.castSucc '' closedBall 0 1 = stereoPlane '' (f i '' closedBall 0 1) := by
    intro i
    rw [hDcast, image_image]
  -- the closed hole discs lie in the open lower hemisphere, off the closed upper one
  have hlow : ∀ i : Fin k,
      Disjoint (stereoUpper '' closedBall 0 1) (stereoPlane '' (f i '' closedBall 0 1)) := by
    intro i
    rw [image_stereoUpper_closedBall, Set.disjoint_left]
    rintro q hq ⟨x, hx, rfl⟩
    have h : stereoPlane x ∈ stereoPlane '' ball 0 1 := ⟨x, hsub i hx, rfl⟩
    rw [image_stereoPlane_ball] at h
    have h1 : (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 < 0 := h
    have h2 : 0 ≤ (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 := hq
    linarith
  refine ⟨D, ∅, ?_, ?_, ?_, rfl, ?_⟩
  · intro j
    induction j using Fin.lastCases with
    | last =>
      rw [hDlast]
      exact isOpenEmbedding_stereoUpper
    | cast i =>
      rw [hDcast]
      exact isOpenEmbedding_stereoPlane.comp (hf i)
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j =>
        show Disjoint (D (Fin.last k) '' closedBall 0 1) (D j.castSucc '' closedBall 0 1)
        rw [hDlast, hcball]
        exact hlow j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        show Disjoint (D i.castSucc '' closedBall 0 1) (D (Fin.last k) '' closedBall 0 1)
        rw [hDlast, hcball]
        exact (hlow i).symm
      | cast j =>
        show Disjoint (D i.castSucc '' closedBall 0 1) (D j.castSucc '' closedBall 0 1)
        rw [hcball, hcball]
        exact disjoint_image_of_injective hinj
          (hdisj fun h => hij (congrArg Fin.castSucc h))
  · intro j
    simp
  · -- the lower hemisphere minus the images of the holes
    have hemb : IsEmbedding (fun x : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        ⋃ i, f i '' ball 0 1) => stereoPlane x) :=
      isOpenEmbedding_stereoPlane.isEmbedding.comp IsEmbedding.subtypeVal
    refine ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩
    ext q
    simp only [mem_range, Subtype.exists, Set.mem_sdiff, mem_iUnion, not_exists, exists_prop,
      Finset.coe_empty, union_empty, mem_compl_iff]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩ j
      induction j using Fin.lastCases with
      | last =>
        rw [hDlast, image_stereoUpper_ball]
        have h : stereoPlane x ∈ stereoPlane '' closedBall 0 1 := ⟨x, hx1, rfl⟩
        rw [image_stereoPlane_closedBall] at h
        have h1 : (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := h
        intro h2
        have h3 : 0 < (stereoPlane x : EuclideanSpace ℝ (Fin 3)) 2 := h2
        linarith
      | cast i =>
        rw [hball]
        rintro ⟨y, hy, hyx⟩
        exact hx2 i (hinj hyx ▸ hy)
    · intro hq
      have h1 : q ∈ stereoPlane '' closedBall 0 1 := by
        rw [image_stereoPlane_closedBall]
        have h := hq (Fin.last k)
        rw [hDlast, image_stereoUpper_ball] at h
        have h' : ¬ 0 < (q : EuclideanSpace ℝ (Fin 3)) 2 := h
        exact not_lt.1 h'
      obtain ⟨x, hx, rfl⟩ := h1
      refine ⟨x, ⟨hx, fun i hxi => ?_⟩, rfl⟩
      have h := hq i.castSucc
      rw [hball] at h
      exact h ⟨x, hxi, rfl⟩

/-- **The disc with holes.** The closed unit disc of the plane minus `k` open round discs,
whose closures are pairwise disjoint and lie in the open unit disc, is a surface of genus zero
with `k + 1` boundary circles and no punctures. -/
theorem isOfType_closedBall_diff_balls {k : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin 2))
    (r : Fin k → ℝ) (hr : ∀ i, 0 < r i) (hsub : ∀ i, closedBall (c i) (r i) ⊆ ball 0 1)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :
    IsOfType ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ⋃ i, ball (c i) (r i)) 0 (k + 1)
      0 := by
  have h := isOfType_closedBall_diff_discs (fun i x => c i + r i • x)
    (fun i => isOpenEmbedding_affine (c i) (hr i))
    (fun i => (image_affine_closedBall (c i) (hr i)).trans_subset (hsub i))
    fun i j hij => by
      show Disjoint (_ '' closedBall 0 1) (_ '' closedBall 0 1)
      rw [image_affine_closedBall (c i) (hr i), image_affine_closedBall (c j) (hr j)]
      exact hdisj hij
  rw [show (⋃ i, (fun x => c i + r i • x) '' ball 0 1) = ⋃ i, ball (c i) (r i) from
    iUnion_congr fun i => image_affine_ball (c i) (hr i)] at h
  exact h

/-- **Concentric annuli.** The closed unit disc minus the open disc of radius `r < 1` about its
centre is a surface of genus zero with two boundary circles. -/
theorem isOfType_closedBall_diff_ball {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    IsOfType ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ball 0 r) 0 2 0 := by
  have h := isOfType_closedBall_diff_balls (k := 1) (fun _ => 0) (fun _ => r)
    (fun _ => hr) (fun _ => closedBall_subset_ball hr1)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ⋃ _i : Fin 1, ball (0 : EuclideanSpace ℝ (Fin 2)) r
      = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ball 0 r := by
    rw [iUnion_const]
  exact h.of_homeomorph (Homeomorph.setCongr hset)

/-- **The annulus.** The closed unit disc minus the open disc of radius `1/2` about its centre
is a surface of genus zero with two boundary circles. -/
theorem isOfType_annulus :
    IsOfType ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ball 0 (1 / 2)) 0 2 0 :=
  isOfType_closedBall_diff_ball (by norm_num) (by norm_num)

/-- The distance between two points of the first coordinate axis of the plane. -/
theorem dist_axis_point (a b : ℝ) :
    dist (!₂[a, 0] : EuclideanSpace ℝ (Fin 2)) !₂[b, 0] = |a - b| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- **The pair of pants.** The closed unit disc minus the open discs of radius `1/4` about the
points `(-1/2, 0)` and `(1/2, 0)` is a surface of genus zero with three boundary circles. -/
theorem isOfType_pants :
    IsOfType ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      (ball !₂[-(1 / 2), 0] (1 / 4) ∪ ball !₂[1 / 2, 0] (1 / 4))) 0 3 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by
    ext i
    fin_cases i <;> rfl
  have hsub : ∀ i : Fin 2, closedBall
      ((![!₂[-(1 / 2), 0], !₂[1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i) (1 / 4)
        ⊆ ball 0 1 := by
    intro i
    refine closedBall_subset_ball' ?_
    fin_cases i
    · show (1 / 4 : ℝ) + dist (!₂[-(1 / 2), 0] : EuclideanSpace ℝ (Fin 2)) 0 < 1
      rw [h0, dist_axis_point]
      norm_num [abs_of_nonneg]
    · show (1 / 4 : ℝ) + dist (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 < 1
      rw [h0, dist_axis_point]
      norm_num [abs_of_nonneg]
  have hdisj : Pairwise fun i j : Fin 2 => Disjoint
      (closedBall ((![!₂[-(1 / 2), 0], !₂[1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i)
        (1 / 4))
      (closedBall ((![!₂[-(1 / 2), 0], !₂[1 / 2, 0]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) j)
        (1 / 4)) := by
    intro i j hij
    refine closedBall_disjoint_closedBall ?_
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · show (1 / 4 : ℝ) + 1 / 4
        < dist (!₂[-(1 / 2), 0] : EuclideanSpace ℝ (Fin 2)) !₂[1 / 2, 0]
      rw [dist_axis_point]
      norm_num [abs_of_nonneg]
    · show (1 / 4 : ℝ) + 1 / 4
        < dist (!₂[1 / 2, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-(1 / 2), 0]
      rw [dist_axis_point]
      norm_num [abs_of_nonneg]
    · exact (hij rfl).elim
  have h := isOfType_closedBall_diff_balls (k := 2) ![!₂[-(1 / 2), 0], !₂[1 / 2, 0]]
    (fun _ => 1 / 4) (fun _ => by norm_num) hsub hdisj
  have hset : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ⋃ i : Fin 2, ball ((![!₂[-(1 / 2), 0], !₂[1 / 2, 0]] :
        Fin 2 → EuclideanSpace ℝ (Fin 2)) i) (1 / 4)
      = closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
        (ball !₂[-(1 / 2), 0] (1 / 4) ∪ ball !₂[1 / 2, 0] (1 / 4)) := by
    congr 1
    ext x
    simp [Fin.exists_fin_two]
  exact h.of_homeomorph (Homeomorph.setCongr hset)

/-- The cylinder `Circle × [0, 1]` is homeomorphic to the closed unit disc minus the open disc
of radius `1/2`: the point `(z, t)` goes to the point `(1 + t) / 2 · z` of the plane. -/
theorem nonempty_homeomorph_cylinder_annulus :
    Nonempty (Circle × unitInterval ≃ₜ
      ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \ ball 0 (1 / 2))) := by
  set ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hnorm : ∀ (z : Circle) (t : unitInterval),
      ‖(((1 : ℝ) + t) / 2) • ι (z : ℂ)‖ = (1 + t) / 2 := by
    intro z t
    have ht := t.2.1
    rw [norm_smul, ι.norm_map, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]
  let f : Circle × unitInterval → ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 \
      ball 0 (1 / 2)) := fun p => ⟨(((1 : ℝ) + p.2) / 2) • ι (p.1 : ℂ), by
    have h0 := p.2.2.1
    have h1 := p.2.2.2
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, hnorm]
    constructor <;> linarith⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous fun p : Circle × unitInterval => ((1 : ℝ) + p.2) / 2 :=
      (continuous_const.add (continuous_subtype_val.comp continuous_snd)).div_const 2
    have h2 : Continuous fun p : Circle × unitInterval => ι (p.1 : ℂ) :=
      ι.continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact h1.smul h2
  have hinj : Function.Injective f := by
    rintro ⟨z, t⟩ ⟨z', t'⟩ h
    have h' : (((1 : ℝ) + t) / 2) • ι (z : ℂ) = (((1 : ℝ) + t') / 2) • ι (z' : ℂ) :=
      congrArg Subtype.val h
    have hn := congrArg norm h'
    rw [hnorm, hnorm] at hn
    have htt : (t : ℝ) = t' := by linarith
    have ht0 := t'.2.1
    rw [htt] at h'
    have hz : ι (z : ℂ) = ι (z' : ℂ) :=
      smul_right_injective _ (by linarith : ((1 : ℝ) + t') / 2 ≠ 0) h'
    exact Prod.ext (Circle.coe_injective (ι.injective hz)) (Subtype.ext htt)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hx
    have hx0 : ‖x‖ ≠ 0 := by linarith [hx.2]
    have hw : ‖(‖x‖ : ℂ)⁻¹ * ι.symm x‖ = 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x),
        ι.symm.norm_map, inv_mul_cancel₀ hx0]
    refine ⟨(⟨(‖x‖ : ℂ)⁻¹ * ι.symm x, mem_sphere_zero_iff_norm.2 hw⟩,
      ⟨2 * ‖x‖ - 1, by constructor <;> linarith [hx.1, hx.2]⟩), Subtype.ext ?_⟩
    show (((1 : ℝ) + (2 * ‖x‖ - 1)) / 2) • ι ((‖x‖ : ℂ)⁻¹ * ι.symm x) = x
    have e1 : ((1 : ℝ) + (2 * ‖x‖ - 1)) / 2 = ‖x‖ := by ring
    have e2 : (‖x‖ : ℂ)⁻¹ * ι.symm x = (‖x‖⁻¹ : ℝ) • ι.symm x := by
      rw [Complex.real_smul, Complex.ofReal_inv]
    rw [e1, e2, map_smul, ι.apply_symm_apply, smul_smul, mul_inv_cancel₀ hx0, one_smul]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf⟩

/-- **The cylinder.** The product of the circle and the unit interval is a surface of genus
zero with two boundary circles. -/
theorem isOfType_cylinder : IsOfType (Circle × unitInterval) 0 2 0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_cylinder_annulus
  exact isOfType_annulus.of_homeomorph e.symm

end Surface
