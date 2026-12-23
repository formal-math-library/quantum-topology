import Canon.Other.Proofs.Lemmas.Manifold.FullTwist
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TwistStep
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Twists along discs in three-manifolds

A copy of space in a three-manifold carries the full twist of the cylinder over the unit disc to a
map of the manifold, the identity outside the cylinder and smooth off its wall. It keeps a part of
the manifold that meets the cylinder in a coaxial cylinder of smaller radius, and on the boundary
of that part it is the twist along the band round the cylinder: the twist along a band whose core
bounds a disc extends over the disc.

## Main definitions

* `Canon.twistCylinder`, `Canon.cylinderTwist`

## Main results

* `Canon.cylinderTwist_band`
* `Canon.exists_isCarriedBy_cylinderTwist`
-/

noncomputable section

open Set Function Filter Topology Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed cylinder over the unit disc of height two, whose side is `twistWall`. -/
def twistCylinder : Set E3 := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1 ∧ |p 2| ≤ 1}

/-- The cylinder is compact. -/
lemma isCompact_twistCylinder : IsCompact twistCylinder := by
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
    ((isClosed_le (by fun_prop : Continuous fun p : E3 => p 0 ^ 2 + p 1 ^ 2) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun p : E3 => |p 2|) continuous_const)) fun p hp => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hp.1, (sq_abs (p 2)).symm.trans_le (pow_le_one₀ (abs_nonneg _) hp.2)]

/-- The full twist fixes the points outside the cylinder. -/
lemma fullTwist_of_notMem_twistCylinder (k : ℤ) {p : E3} (hp : p ∉ twistCylinder) :
    fullTwist k p = p := by
  rcases not_and_or.1 hp with h | h
  exacts [fullTwist_of_one_le_radius k (not_le.1 h).le, fullTwist_of_one_le_abs k (not_le.1 h).le]

/-- The full twist fixes the axis. -/
lemma fullTwist_of_axis (k : ℤ) {p : E3} (h0 : p 0 = 0) (h1 : p 1 = 0) : fullTwist k p = p := by
  unfold fullTwist
  split
  · ext i
    fin_cases i <;> simp [rotateVertical, h0, h1]
  · rfl

variable {X : Type*}

/-- The `k` full twists of the cylinder carried to a space by a copy `φ` of space, the identity
outside the copy. -/
def cylinderTwist (φ : E3 → X) (k : ℤ) : X → X := extend φ (φ ∘ fullTwist k) id

variable {φ : E3 → X}

/-- In the copy the twist is the full twist. -/
lemma cylinderTwist_apply (hinj : Injective φ) (k : ℤ) (p : E3) :
    cylinderTwist φ k (φ p) = φ (fullTwist k p) :=
  hinj.extend_apply _ _ p

/-- Outside the cylinder the twist is the identity. -/
lemma cylinderTwist_of_notMem (hinj : Injective φ) (k : ℤ) {x : X}
    (hx : x ∉ φ '' twistCylinder) : cylinderTwist φ k x = x := by
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    rw [cylinderTwist_apply hinj,
      fullTwist_of_notMem_twistCylinder k fun hp => hx ⟨p, hp, rfl⟩]
  · exact extend_apply' _ _ _ hr

/-- Twists add their numbers of turns. -/
lemma cylinderTwist_cylinderTwist (hinj : Injective φ) (j k : ℤ) (x : X) :
    cylinderTwist φ j (cylinderTwist φ k x) = cylinderTwist φ (j + k) x := by
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    simp [cylinderTwist_apply hinj, fullTwist_fullTwist]
  · simp only [cylinderTwist, extend_apply' _ _ _ hr, id_eq]

/-- The twist by no turns is the identity. -/
lemma cylinderTwist_zero (hinj : Injective φ) (x : X) : cylinderTwist φ 0 x = x := by
  by_cases hr : x ∈ range φ
  · obtain ⟨p, rfl⟩ := hr
    simp [cylinderTwist_apply hinj]
  · exact extend_apply' _ _ _ hr

/-- A twist is a bijection, inverse to the opposite one. -/
lemma leftInverse_cylinderTwist (hinj : Injective φ) (k : ℤ) :
    LeftInverse (cylinderTwist φ (-k)) (cylinderTwist φ k) := fun x => by
  rw [cylinderTwist_cylinderTwist hinj, neg_add_cancel, cylinderTwist_zero hinj]

/-- A twist is bijective. -/
lemma bijective_cylinderTwist (hinj : Injective φ) (k : ℤ) : Bijective (cylinderTwist φ k) :=
  ⟨(leftInverse_cylinderTwist hinj k).injective, fun x => ⟨cylinderTwist φ (-k) x, by
    simpa using leftInverse_cylinderTwist hinj (-k) x⟩⟩

/-- A part of the space that meets the cylinder in a coaxial cylinder is kept. -/
lemma cylinderTwist_mem_iff (hinj : Injective φ) (k : ℤ) {W : Set X} {ρ : ℝ}
    (hW : ∀ p ∈ twistCylinder, φ p ∈ W ↔ p 0 ^ 2 + p 1 ^ 2 ≤ ρ ^ 2) (x : X) :
    cylinderTwist φ k x ∈ W ↔ x ∈ W := by
  by_cases hx : x ∈ φ '' twistCylinder
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [cylinderTwist_apply hinj, hW p hp, hW _ ⟨by rw [fullTwist_radius]; exact hp.1,
      by rw [fullTwist_apply_two]; exact hp.2⟩, fullTwist_radius]
  · rw [cylinderTwist_of_notMem hinj k hx]

/-- Such a part of radius less than one misses the wall. -/
lemma disjoint_twistWall_image {W : Set X} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hW : ∀ p ∈ twistCylinder, φ p ∈ W ↔ p 0 ^ 2 + p 1 ^ 2 ≤ ρ ^ 2) :
    Disjoint W (φ '' twistWall) := by
  refine disjoint_right.2 ?_
  rintro _ ⟨p, hp, rfl⟩ h
  have := (hW p ⟨hp.1.le, hp.2⟩).1 h
  rw [hp.1] at this
  nlinarith [hρ.1, hρ.2]

/-- Twists of disjoint cylinders commute. -/
lemma cylinderTwist_comm {ψ : E3 → X} (hinj : Injective φ) (hψ : Injective ψ)
    (hd : Disjoint (φ '' twistCylinder) (ψ '' twistCylinder)) (j k : ℤ) (x : X) :
    cylinderTwist φ j (cylinderTwist ψ k x) = cylinderTwist ψ k (cylinderTwist φ j x) := by
  have hmem : ∀ {χ : E3 → X}, Injective χ → ∀ (l : ℤ), ∀ y ∈ χ '' twistCylinder,
      cylinderTwist χ l y ∈ χ '' twistCylinder := fun {χ} hχ l y hy => by
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨_, ⟨by rw [fullTwist_radius]; exact hp.1, by rw [fullTwist_apply_two]; exact hp.2⟩,
      (cylinderTwist_apply hχ l p).symm⟩
  by_cases hx : x ∈ φ '' twistCylinder
  · rw [cylinderTwist_of_notMem hψ k (disjoint_left.1 hd hx),
      cylinderTwist_of_notMem hψ k (disjoint_left.1 hd (hmem hinj j x hx))]
  by_cases hx' : x ∈ ψ '' twistCylinder
  · rw [cylinderTwist_of_notMem hinj j hx,
      cylinderTwist_of_notMem hinj j (disjoint_right.1 hd (hmem hψ k x hx'))]
  · rw [cylinderTwist_of_notMem hψ k hx', cylinderTwist_of_notMem hinj j hx,
      cylinderTwist_of_notMem hψ k hx']

variable [TopologicalSpace X] [T2Space X] [ChartedSpace E3 X]

omit [T2Space X] in
/-- Near a point of the copy the twist is the full twist read in the copy. -/
private lemma eventuallyEq_comp (hφ : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ p)
    (hinj : Injective φ) (k : ℤ) (p : E3) :
    cylinderTwist φ k =ᶠ[𝓝 (φ p)] φ ∘ fullTwist k ∘ (hφ p).localInverse := by
  filter_upwards [(hφ p).localInverse.open_source.mem_nhds (hφ p).localInverse_mem_source] with x hx
  conv_lhs => rw [← (hφ p).localInverse_right_inv hx]
  rw [cylinderTwist_apply hinj]
  rfl

omit [ChartedSpace E3 X] in
/-- Outside the cylinder the twist is the identity near every point. -/
lemma cylinderTwist_eventuallyEq_id (hφ : Continuous φ) (hinj : Injective φ) (k : ℤ) {x : X}
    (hx : x ∉ φ '' twistCylinder) : cylinderTwist φ k =ᶠ[𝓝 x] id :=
  eventually_of_mem ((isCompact_twistCylinder.image hφ).isClosed.isOpen_compl.mem_nhds hx)
    fun _ hy => cylinderTwist_of_notMem hinj k hy

variable (hφ : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ p) (hinj : Injective φ)
include hφ hinj

omit hinj in
/-- The wall of the copy is closed. -/
lemma isOpen_compl_image_twistWall : IsOpen (φ '' twistWall)ᶜ :=
  (((isCompact_twistCylinder.of_isClosed_subset ((isClosed_eq (by fun_prop :
    Continuous fun p : E3 => p 0 ^ 2 + p 1 ^ 2) continuous_const).inter (isClosed_le
      (by fun_prop : Continuous fun p : E3 => |p 2|) continuous_const))
        fun _ hp => ⟨hp.1.le, hp.2⟩)).image
    (continuous_iff_continuousAt.2 fun p => (hφ p).contMDiffAt.continuousAt)).isClosed.isOpen_compl

omit hφ [T2Space X] [TopologicalSpace X] [ChartedSpace E3 X] in
/-- The twist takes no point onto the wall from off it. -/
lemma cylinderTwist_notMem_twistWall (k : ℤ) {x : X} (hx : x ∉ φ '' twistWall) :
    cylinderTwist φ k x ∉ φ '' twistWall := by
  rintro ⟨p, hp, h⟩
  have := leftInverse_cylinderTwist hinj k x
  rw [← h, cylinderTwist_apply hinj] at this
  exact hx ⟨_, (fullTwist_mem_twistWall_iff _ _).2 hp, this⟩

/-- The twist is smooth off the wall. -/
theorem contMDiffAt_cylinderTwist (k : ℤ) {x : X} (hx : x ∉ φ '' twistWall) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φ k) x := by
  by_cases hr : x ∈ φ '' twistCylinder
  · obtain ⟨p, -, rfl⟩ := hr
    have hl := (hφ p).localInverse_left_inv (hφ p).localInverse_mem_target
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventuallyEq_comp hφ hinj k p)
    refine ((hφ _).contMDiffAt).comp (φ p) ?_
    refine ContMDiffAt.comp (φ p) ?_ (hφ p).localInverse_contMDiffAt
    rw [hl]
    exact (contDiffAt_fullTwist k fun hp => hx ⟨p, hp, rfl⟩).contMDiffAt
  · exact contMDiffAt_id.congr_of_eventuallyEq (cylinderTwist_eventuallyEq_id
      (continuous_iff_continuousAt.2 fun p => (hφ p).contMDiffAt.continuousAt) hinj k hr)

/-- The twist is a local diffeomorphism off the wall. -/
theorem isLocalDiffeomorphAt_cylinderTwist [IsManifold (𝓡 3) ∞ X] (k : ℤ) {x : X}
    (hx : x ∉ φ '' twistWall) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φ k) x := by
  have : Nonempty X := ⟨x⟩
  have hU := isOpen_compl_image_twistWall hφ
  exact isLocalDiffeomorphAt_of_injOn hU
    (fun y hy => (contMDiffAt_cylinderTwist hφ hinj k hy).contMDiffWithinAt)
    (bijective_cylinderTwist hinj k).injective.injOn
    (fun y hy => bijective_differential_of_leftInverse (I := 𝓡 3)
      ((contMDiffAt_cylinderTwist hφ hinj k hy).mdifferentiableAt (by simp))
      ((contMDiffAt_cylinderTwist hφ hinj (-k)
        (cylinderTwist_notMem_twistWall hinj k hy)).mdifferentiableAt (by simp))
      (leftInverse_cylinderTwist hinj k)) hx

/-- The twist preserves orientations off the wall. -/
theorem preservesOrientationAt_cylinderTwist [IsManifold (𝓡 3) ∞ X]
    {o : ManifoldOrientation (𝓡 3) X}
    (ho : IsOrientationPreserving (standardOrientation 3) o φ) (k : ℤ) {x : X}
    (hx : x ∉ φ '' twistWall) : PreservesOrientationAt o o (cylinderTwist φ k) x := by
  by_cases hr : x ∈ φ '' twistCylinder
  · obtain ⟨p, -, rfl⟩ := hr
    have hp : p ∉ twistWall := fun h => hx ⟨p, h, rfl⟩
    have hF : PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (fullTwist k)
        p := by
      have hd : differential (𝓡 3) (𝓡 3) (fullTwist k) p = fderiv ℝ (fullTwist k) p :=
        mfderiv_eq_fderiv
      show PreservesOrientation (differential (𝓡 3) (𝓡 3) (fullTwist k) p).toLinearMap
        (euclideanOrientation 3) (euclideanOrientation 3)
      rw [hd]
      refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
      show 0 < (fderiv ℝ (fullTwist k) p).det
      rw [det_fderiv_fullTwist k hp]
      exact one_pos
    refine PreservesOrientationAt.of_comp_right (ho p) (PreservesOrientationAt.congr
      (PreservesOrientationAt.comp (ho (fullTwist k p)) hF ((hφ _).mdifferentiableAt (by simp))
        ((contDiffAt_fullTwist k hp).differentiableAt (by simp)).mdifferentiableAt) ?_)
      ((contMDiffAt_cylinderTwist hφ hinj k hx).mdifferentiableAt (by simp))
      ((hφ _).mdifferentiableAt (by simp))
    exact .of_forall fun q => cylinderTwist_apply hinj k q
  · exact PreservesOrientationAt.congr (preservesOrientationAt_id x)
      (cylinderTwist_eventuallyEq_id
        (continuous_iff_continuousAt.2 fun p => (hφ p).contMDiffAt.continuousAt) hinj k hr)

omit hφ [T2Space X] [ChartedSpace E3 X] [TopologicalSpace X] in
/-- **The twist along a band bounding a disc extends.** Where a surface meets the cylinder only in
the middle strip of a band, run round the cylinder of radius `ρ`, the twist along the band is the
twist of the cylinder. -/
theorem cylinderTwist_band {F : Type*} [TopologicalSpace F] {H : Type*} [TopologicalSpace H]
    [ChartedSpace H F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : ModelWithCorners ℝ E H} {e : ℝ × ℝ → F} (he : IsAnnularBand I e) {ι : F → X}
    (hι : Injective ι) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hband : ∀ x, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      ι (e (x, s)) = φ !₂[ρ * cos (2 * π * x), ρ * sin (2 * π * x), 2 * s])
    (hsurf : ∀ p ∈ twistCylinder, φ p ∈ range ι → p 0 ^ 2 + p 1 ^ 2 = ρ ^ 2)
    (n : ℤ) (p : F) : cylinderTwist φ n (ι p) = ι (Band.twist e n p) := by
  by_cases hp : ∃ q : ℝ × ℝ, q.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) ∧ e q = p
  · obtain ⟨⟨x, s⟩, hs, rfl⟩ := hp
    rw [Band.twist_apply he, hband x s hs, cylinderTwist_apply hinj,
      show Band.shear n (x, s) = (x + n * Band.step s, s) from rfl, hband _ s hs]
    congr 1
    rw [fullTwist, if_pos]
    · rw [show ((!₂[ρ * cos (2 * π * x), ρ * sin (2 * π * x), 2 * s] : E3) 2 + 1) / 2 = s + 1 / 2
        by simp; ring]
      ext i
      fin_cases i <;>
        simp [rotateVertical, Band.step, mul_add, cos_add, sin_add, mul_assoc] <;> ring
    · simp
      calc (ρ * cos (2 * π * x)) ^ 2 + (ρ * sin (2 * π * x)) ^ 2
          = ρ ^ 2 * (sin (2 * π * x) ^ 2 + cos (2 * π * x) ^ 2) := by ring
        _ < 1 := by rw [sin_sq_add_cos_sq, mul_one]; nlinarith [hρ.1, hρ.2]
  · have hfix : Band.twist e n p = p := by
      by_cases hr : p ∈ range e
      · obtain ⟨q, rfl⟩ := hr
        exact Band.twist_apply_of_notMem_Icc he n fun hq => hp ⟨q, hq, rfl⟩
      · exact Band.twist_of_notMem hr n
    rw [hfix, cylinderTwist_of_notMem hinj]
    rintro ⟨v, hv, hvp⟩
    have hr := hsurf v hv ⟨p, hvp.symm⟩
    set z : ℂ := ⟨v 0, v 1⟩
    have hz : ‖z‖ = ρ := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hr, sqrt_sq hρ.1.le]
    have hs : v 2 / 2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      have := abs_le.1 hv.2
      constructor <;> linarith
    refine hp ⟨(z.arg / (2 * π), v 2 / 2), hs, hι ?_⟩
    rw [hband _ _ hs, ← hvp]
    have h : 2 * π * (z.arg / (2 * π)) = z.arg := by field_simp
    congr 1
    ext i
    fin_cases i <;> simp [h, ← hz, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, z]
    ring

/-- A graph off the wall has an image under the twist. -/
theorem exists_isCarriedBy_cylinderTwist [IsManifold (𝓡 3) ∞ X] {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (G : EmbeddedRibbonGraph κ Coupon (𝓡 3) X) (hG : Disjoint G.image (φ '' twistWall)) (k : ℤ) :
    ∃ G' : EmbeddedRibbonGraph κ Coupon (𝓡 3) X, G'.numEnds = G.numEnds ∧
      EmbeddedRibbonGraph.IsCarriedBy (cylinderTwist φ k) G G' := by
  have hV := isOpen_compl_image_twistWall hφ
  have hl : ∀ j, ∀ x ∈ (φ '' twistWall)ᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (cylinderTwist φ j) x :=
    fun j x hx => isLocalDiffeomorphAt_cylinderTwist hφ hinj j hx
  obtain ⟨T, hn, hTV, hT⟩ := EmbeddedRibbonGraph.exists_isCarriedBy_of_injOn hV
    (bijective_cylinderTwist hinj (-k)).injective.injOn (hl (-k)) G fun y hy =>
      ⟨cylinderTwist φ k y, cylinderTwist_notMem_twistWall hinj k (disjoint_left.1 hG hy),
        leftInverse_cylinderTwist hinj k y⟩
  refine ⟨T, hn, hT.symm_of_leftInverse hV (fun y hy => disjoint_left.1 hG hy)
    (fun y hy => (contMDiffAt_cylinderTwist hφ hinj k hy).contMDiffWithinAt)
    (fun y hy => (bijective_differential (hl k y (disjoint_left.1 hG hy)) (by simp)).injective)
    fun x hx => ⟨(hl (-k) x (hTV hx)).mdifferentiableAt (by simp), .of_forall fun y => ?_⟩⟩
  simpa using leftInverse_cylinderTwist hinj (-k) y

end Canon
