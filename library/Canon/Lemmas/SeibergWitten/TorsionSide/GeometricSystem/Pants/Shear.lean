/-
Shears of a pair of pants times a circle.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Homology
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Reparam

/-!
# Shears of a pair of pants times a circle

A map of the plane less `0` and `1` to the circle turns the fibre: `(a, z) ↦ (a F(z), z)`.  When
on each end `F` is a constant times a power of the turn around the puncture, the shear is a linear
map of the torus of the end followed by a translation.  It preserves the orientation when `F` is
`1` on some open set.

## Main definitions

* `SeibergWitten.TorsionSide.Pants.shear`: the shear of a smooth map to the circle.
* `SeibergWitten.TorsionSide.Pants.torusShear`, `SeibergWitten.TorsionSide.Pants.farShear`:
  shears of the torus.

## Main results

* `SeibergWitten.TorsionSide.Pants.preserves_shear`: orientation.
* `SeibergWitten.TorsionSide.Pants.shear_tubeEnd`, `SeibergWitten.TorsionSide.Pants.shear_zeroEnd`,
  `SeibergWitten.TorsionSide.Pants.shear_farEnd`: the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace SeibergWitten.TorsionSide.Pants

attribute [local instance] finrank_real_complex_fact'

/-- Powers are smooth on the circle. -/
theorem contMDiff_circleZPow (k : ℤ) : ContMDiff (𝓡 1) (𝓡 1) ∞ fun a : Circle => a ^ k := by
  cases k with
  | ofNat m => simpa using contMDiff_pow m
  | negSucc m => simpa [zpow_negSucc] using (contMDiff_pow (G := Circle) (m + 1)).inv

/-! ### The shears of the torus -/

/-- The second circle turns the first. -/
def torusShear (c : Circle) (k : ℤ) : TorusDiffeomorph where
  toFun q := (c * q.1 * q.2 ^ k, q.2)
  invFun q := (c⁻¹ * q.1 * q.2 ^ (-k), q.2)
  left_inv q := Prod.ext (show c⁻¹ * (c * q.1 * q.2 ^ k) * q.2 ^ (-k) = q.1 by
    rw [zpow_neg, ← mul_assoc c⁻¹, ← mul_assoc c⁻¹, inv_mul_cancel, one_mul,
      mul_inv_cancel_right]) rfl
  right_inv q := Prod.ext (show c * (c⁻¹ * q.1 * q.2 ^ (-k)) * q.2 ^ k = q.1 by
    rw [zpow_neg, ← mul_assoc c, ← mul_assoc c, mul_inv_cancel, one_mul,
      inv_mul_cancel_right]) rfl
  contMDiff_toFun := ((contMDiff_const.mul contMDiff_fst).mul
    ((contMDiff_circleZPow k).comp contMDiff_snd)).prodMk contMDiff_snd
  contMDiff_invFun := ((contMDiff_const.mul contMDiff_fst).mul
    ((contMDiff_circleZPow (-k)).comp contMDiff_snd)).prodMk contMDiff_snd

theorem torusShear_apply (c : Circle) (k : ℤ) (a b : Circle) :
    torusShear c k (a, b) = (c * a * b ^ k, b) :=
  rfl

/-- The shear of the torus with its circles exchanged. -/
def farShear (c : Circle) (k : ℤ) : TorusDiffeomorph :=
  ((Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).trans (torusShear c k)).trans
    (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞)

theorem farShear_apply (c : Circle) (k : ℤ) (a b : Circle) :
    farShear c k (a, b) = (a, c * b * a ^ k) :=
  rfl

/-! ### The shear of the piece -/

/-- The piece is path connected. -/
instance : PathConnectedSpace piece.carrier := by
  have h : PathConnectedSpace Manifold3.EightResolution.FreePiece := by
    rw [pathConnectedSpace_iff_univ,
      ← show range (Manifold3.EightResolution.halfIncl 0) ∪
          range (Manifold3.EightResolution.halfIncl 1) = univ from eq_univ_of_forall fun p => ?_]
    · refine (isPathConnected_range (Manifold3.EightResolution.halfIncl 0).continuous).union
        (isPathConnected_range (Manifold3.EightResolution.halfIncl 1).continuous) ?_
      refine ⟨⟨((1 : ℂ), ((1 / 2 : ℝ) : ℂ)), one_ne_zero,
        Complex.ofReal_ne_zero.2 (by norm_num),
        fun h => by simpa using congrArg Complex.re h⟩, ?_, ?_⟩
      · rw [Manifold3.EightResolution.mem_range_halfIncl_zero]
        norm_num
      · rw [Manifold3.EightResolution.mem_range_halfIncl_one]
        norm_num
    · rw [mem_union, Manifold3.EightResolution.mem_range_halfIncl_zero,
        Manifold3.EightResolution.mem_range_halfIncl_one]
      by_contra h
      push Not at h
      linarith [h.1, h.2]
  exact Function.Surjective.pathConnectedSpace
    (fun x => ⟨toFreePiece x, congrArg (fun f : C(piece.carrier, piece.carrier) => f x)
      ofFreePiece_comp_toFreePiece⟩) ofFreePiece.continuous

variable (F : ℂ → Circle)

private def shearPoint (x : piece.carrier) : Circle × ℂ :=
  ((plane x).1 * F (plane x).2, (plane x).2)

private theorem shearPoint_mem_range (x : piece.carrier) : shearPoint F x ∈ range plane :=
  range_plane.ge (range_plane.le (mem_range_self (f := ⇑plane) x) : _ ∧ _)

/-- The shear, as a function. -/
private def shearFun (x : piece.carrier) : piece.carrier :=
  isOpenEmbedding_plane.isEmbedding.toHomeomorph.symm ⟨_, shearPoint_mem_range F x⟩

private theorem plane_shearFun (x : piece.carrier) : plane (shearFun F x) = shearPoint F x :=
  congrArg Subtype.val (isOpenEmbedding_plane.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨_, shearPoint_mem_range F x⟩)

variable {F} (hF : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ F z)
include hF

private theorem contMDiff_shearFun : ContMDiff (𝓡 3) (𝓡 3) ∞ (shearFun F) := fun x => by
  have hp : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ plane x :=
    (isLocalDiffeomorph_plane x).contMDiffAt
  have hz := range_plane.le (mem_range_self x)
  have h : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (shearPoint F) x :=
    ((contMDiffAt_fst.comp x hp).mul
      ((hF _ hz.1 hz.2).comp x (contMDiffAt_snd.comp x hp))).prodMk (contMDiffAt_snd.comp x hp)
  have hc : ContinuousAt (shearFun F) x := by
    rw [isOpenEmbedding_plane.isInducing.continuousAt_iff]
    exact h.continuousAt.congr (Eventually.of_forall fun y => (plane_shearFun F y).symm)
  refine (isLocalDiffeomorph_plane (shearFun F x)).contMDiffAt_of_comp_o' hc ?_
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun y => plane_shearFun F y)

omit hF in
private theorem shearFun_shearFun {G : ℂ → Circle} (h : ∀ z, G z * F z = 1) (x : piece.carrier) :
    shearFun F (shearFun G x) = x := injective_plane <| by
  rw [plane_shearFun, shearPoint, plane_shearFun, shearPoint, mul_assoc, h, mul_one]

omit hF in
private theorem contMDiffAt_inv' (hF : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ F z)
    (z : ℂ) (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun z => (F z)⁻¹) z :=
  (hF z h0 h1).inv

/-- **The shear** `(a, z) ↦ (a F(z), z)`. -/
def shear : Diffeomorph (𝓡 3) (𝓡 3) piece.carrier piece.carrier ∞ where
  toFun := shearFun F
  invFun := shearFun fun z => (F z)⁻¹
  left_inv x := shearFun_shearFun (G := F) (F := fun z => (F z)⁻¹) (fun _ => mul_inv_cancel _) x
  right_inv x := shearFun_shearFun (G := fun z => (F z)⁻¹) (F := F) (fun _ => inv_mul_cancel _) x
  contMDiff_toFun := contMDiff_shearFun hF
  contMDiff_invFun := contMDiff_shearFun (contMDiffAt_inv' hF)

theorem plane_shear (x : piece.carrier) :
    plane (shear hF x) = ((plane x).1 * F (plane x).2, (plane x).2) :=
  plane_shearFun F x

/-- **A shear which is the identity somewhere preserves the orientation.** -/
theorem preserves_shear {V : Set ℂ} (hV : IsOpen V) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (h0 : z₀ ≠ 0)
    (h1 : z₀ ≠ 1) (hone : ∀ z ∈ V, F z = 1) :
    piece.orientation.Preserves piece.orientation (shear hF) := by
  obtain ⟨x₀, hx₀⟩ := range_plane.ge (show ((1 : Circle), z₀) ∈ {q : Circle × ℂ | q.2 ≠ 0 ∧ q.2 ≠ 1}
    from ⟨h0, h1⟩)
  have heq : ⇑(shear hF) =ᶠ[𝓝 x₀] id := by
    have hmem : (plane x₀).2 ∈ V := by rw [hx₀]; exact hz₀
    filter_upwards [(hV.preimage (continuous_snd.comp plane.continuous)).mem_nhds hmem]
      with x hx
    refine injective_plane ?_
    rw [plane_shear, hone (plane x).2 hx, mul_one]
    rfl
  rw [Manifold.Orientation.preserves_iff_forall_preservesAt]
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg piece.orientation piece.orientation
    (n := ∞) (by simp) isPreconnected_univ (f := shear hF)
    (fun x _ => (shear hF).isLocalDiffeomorph x) with h | h
  · exact fun x => h x (mem_univ x)
  · exact absurd ((h x₀ (mem_univ _)).congr_of_eventuallyEq heq)
      (Manifold.Orientation.preservesAt_id _ _).not_neg

/-- The shear on the end over `1`. -/
theorem shear_tubeEnd {c : Circle} {k : ℤ}
    (h : ∀ z : ℂ, ‖z - 1‖ < 1 / 4 → z ≠ 1 → F z = c * direction (z - 1) ^ k) (p : Torus × ℝ) :
    shear hF (piece.torusEnd (endIndex (Sum.inl 0)) p) =
      piece.torusEnd (endIndex (Sum.inl 0)) (torusShear c k p.1, p.2) := by
  refine injective_plane ?_
  rw [plane_shear, plane_tubeEnd, plane_tubeEnd,
    h _ (norm_tubeModel_sub_one _) fun e =>
      snd_coreCoordinates_ne_zero p ((tubeModel_snd_eq_one_iff _).1 e),
    direction_tubeModel_sub_one]
  obtain ⟨⟨a, b⟩, t⟩ := p
  refine Prod.ext ?_ rfl
  show a * (c * direction (Real.exp (-t) • (b : ℂ)) ^ k) = c * a * b ^ k
  rw [direction_smul (Real.exp_pos _), mul_left_comm, mul_assoc]

/-- The shear on the end over small `z`. -/
theorem shear_zeroEnd {c : Circle} {k : ℤ}
    (h : ∀ z : ℂ, ‖z‖ < 1 / 2 → z ≠ 0 → F z = c * direction z ^ k) (p : Torus × ℝ) :
    shear hF (piece.torusEnd (endIndex (Sum.inr 0)) p) =
      piece.torusEnd (endIndex (Sum.inr 0)) (torusShear c k p.1, p.2) := by
  refine injective_plane ?_
  obtain ⟨⟨a, b⟩, t⟩ := p
  rw [plane_shear, plane_zeroEnd, torusShear_apply, plane_zeroEnd,
    h _ (by rw [norm_snd_coreCoordinates]; exact exp_neg_zeroHeight_lt t)
      (snd_coreCoordinates_ne_zero _)]
  refine Prod.ext ?_ rfl
  show a * (c * direction (Real.exp (-zeroHeight t) • (b : ℂ)) ^ k) = c * a * b ^ k
  rw [direction_smul (Real.exp_pos _), mul_left_comm, mul_assoc]

/-- The shear on the end over large `z`. -/
theorem shear_farEnd {c : Circle} {k : ℤ}
    (h : ∀ z : ℂ, 2 < ‖z‖ → F z = c * direction z ^ k) (p : Torus × ℝ) :
    shear hF (piece.torusEnd (endIndex (Sum.inr 1)) p) =
      piece.torusEnd (endIndex (Sum.inr 1)) (farShear c k p.1, p.2) := by
  refine injective_plane ?_
  obtain ⟨⟨a, b⟩, t⟩ := p
  rw [farShear_apply]
  rw [plane_shear, plane_farEnd, plane_farEnd,
    h _ (by rw [norm_snd_coreCoordinates]; exact two_lt_exp_neg_farHeight t)]
  refine Prod.ext ?_ rfl
  show b * (c * direction (Real.exp (-farHeight t) • (a : ℂ)) ^ k) = c * b * a ^ k
  rw [direction_smul (Real.exp_pos _), mul_left_comm, mul_assoc]

end SeibergWitten.TorsionSide.Pants

end
