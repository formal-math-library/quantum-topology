/-
Holomorphic discs on the torus brane.
-/
import Canon.Geometry.SkeinCount.Models
import Canon.Lemmas.SkeinCount.Axial.Torus
import Canon.Lemmas.SkeinCount.DiscMaps

/-!
# Discs on the torus brane

A holomorphic map of the closed unit disc with boundary on the torus brane, whose derivative is not
along the third coordinate and whose interior misses the four-chain, is a curve transverse to the
brane.

## Main definitions and results

* `SkeinsOnBranes.Torus.IsDisc`, `SkeinsOnBranes.Torus.disc`: such maps as curves.
* `SkeinsOnBranes.Torus.isTransverse_disc`: they are transverse to the brane.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Torus

/-- The holomorphic map `F` takes the unit circle to the torus and the open unit disc off the
four-chain, and its derivative is not along the third coordinate. -/
structure IsDisc (F : ℂ → Fin 3 → ℂ) : Prop where
  analyticAt : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ F z
  deriv_ne : ∀ z, ‖z‖ ≤ 1 → deriv F z 0 ≠ 0 ∨ deriv F z 1 ≠ 0
  mem_chain : ∀ z, ‖z‖ = 1 → F z ∈ chain ∧ (F z 2).im = 0
  notMem_chain : ∀ z, ‖z‖ < 1 → F z ∉ chain

variable {F : ℂ → Fin 3 → ℂ}

/-- The point of the disc, turned by a quarter. -/
def quarter (p : Surface) : ℂ :=
  Complex.I * val p

theorem norm_quarter (p : Surface) : ‖quarter p‖ = ‖val p‖ := by
  rw [quarter, norm_mul, Complex.norm_I, one_mul]

theorem norm_quarter_le (p : Surface) : ‖quarter p‖ ≤ 1 :=
  (norm_quarter p).trans_le (norm_val_le p)

theorem quarter_injective : Function.Injective quarter := fun _ _ h =>
  val_injective (mul_left_cancel₀ Complex.I_ne_zero h)

theorem IsDisc.contDiffAt (h : IsDisc F) (p : Surface) : ContDiffAt ℝ ∞ F (quarter p) :=
  ((h.analyticAt _ (norm_quarter_le p)).contDiffAt (n := ∞)).restrict_scalars ℝ

theorem contMDiff_quarter : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ quarter :=
  (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun z : ℂ => Complex.I * z).contMDiff.comp
    Disc.contMDiff_val

/-- The curve. -/
abbrev disc (h : IsDisc F) : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ) where
  carrier := Surface
  orientation := Disc.orientation
  orientation_eq _ := rfl
  toFun p := F (quarter p)
  contMDiff_toFun p := (h.contDiffAt p).contMDiffAt.comp p (contMDiff_quarter p)
  nodes := ∅
  isNodeSet := isNodeSet_empty _

/-- The derivative of the curve. -/
theorem mfderiv_disc (h : IsDisc F) (p : Surface) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => F (quarter p)) p v =
      (Complex.I * (Disc.scale (Disc.index p) (val p) * Disc.planeEquiv v)) •
        deriv F (quarter p) := by
  have h1 :=
    (h.analyticAt _ (norm_quarter_le p)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 :
      HasFDerivAt (fun z : ℂ => Complex.I * z) (Complex.I • ContinuousLinearMap.id ℝ ℂ) (val p) :=
    (hasFDerivAt_id (𝕜 := ℝ) (val p)).const_mul Complex.I
  have h3 := ((h1.comp (val p) h2).hasMFDerivAt).comp p
    ((Disc.contMDiff_val.mdifferentiable (by simp)) p).hasMFDerivAt
  refine (DFunLike.congr_fun h3.mfderiv v).trans ?_
  rw [← Disc.mfderiv_val]
  rfl

theorem injective_mfderiv_disc (h : IsDisc F) (p : Surface) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => F (quarter p)) p) := by
  refine (injective_iff_map_eq_zero _).2 fun (v : EuclideanSpace ℝ (Fin 2)) hv => ?_
  have h1 := (mfderiv_disc h p v).symm.trans hv
  have h2 : deriv F (quarter p) ≠ 0 := fun h0 => by
    rcases h.deriv_ne _ (norm_quarter_le p) with h1 | h1 <;> exact h1 (by rw [h0]; rfl)
  have h3 := (smul_eq_zero.1 h1).resolve_right h2
  exact Disc.planeEquiv.map_eq_zero_iff.1 (((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left
    Complex.I_ne_zero)).resolve_left (Disc.scale_ne_zero p)))

/-- Along the boundary and into the disc. -/
theorem partialDeriv_disc (h : IsDisc F) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    (disc h).partialDeriv p 1 = (Disc.stretch p * (Complex.I * quarter p)) • deriv F (quarter p) ∧
      (disc h).partialDeriv p 0 = Complex.I • (disc h).partialDeriv p 1 := by
  have h1 : (disc h).partialDeriv p 1 = _ := mfderiv_disc h p (EuclideanSpace.single 1 1)
  have h0 : (disc h).partialDeriv p 0 = _ := mfderiv_disc h p (EuclideanSpace.single 0 1)
  rw [Disc.planeEquiv_single_one, mul_one] at h1
  rw [Disc.planeEquiv_single_zero] at h0
  refine ⟨?_, ?_⟩
  · rw [h1, Disc.scale_boundary _ ((mem_boundary_iff p).1 hp), Disc.stretch, quarter, mul_left_comm]
  · rw [h0, h1, smul_smul, mul_comm (Disc.scale _ _), mul_left_comm]

theorem norm_eq_one {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) : ‖quarter p‖ = 1 :=
  (norm_quarter p).trans ((mem_boundary_iff p).1 hp)

theorem norm_lt_one {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) : ‖quarter p‖ < 1 :=
  lt_of_le_of_ne (norm_quarter_le p) fun h =>
    Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hp
    ((mem_boundary_iff p).2 ((norm_quarter p).symm.trans h))

/-- The vector field of the brane in `ℂ³`. -/
theorem mfderiv_map_field (s : ℝ) (m : space) :
    mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (brane.map s) m (brane.vectorField s m) = Pi.single 2 1 :=
  (isAxial.mfderiv_apply m _).trans (isAxial.fderiv_field m.2)

/-- **The disc is transverse to the brane.** -/
theorem isTransverse_disc (h : IsDisc F) (s : ℝ) : (disc h).IsTransverse brane.toBraneFamily s := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · exact isAxial.range_eq.ge (h.mem_chain _ (norm_eq_one hp))
  · obtain ⟨h1, h0⟩ := partialDeriv_disc h hp.1
    have hc : (Disc.stretch p : ℂ) * (Complex.I * quarter p) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 (Disc.stretch_pos p).ne') (mul_ne_zero Complex.I_ne_zero
        (norm_ne_zero_iff.1 (by rw [norm_eq_one hp.1]; exact one_ne_zero)))
    have h2 : (disc h).partialDeriv p 1 0 ≠ 0 ∨ (disc h).partialDeriv p 1 1 ≠ 0 := by
      rw [h1]
      exact (h.deriv_ne _ (norm_quarter_le p)).imp (fun h => mul_ne_zero hc h) fun h =>
        mul_ne_zero hc h
    refine ⟨?_, fun m _ => ?_⟩
    · rw [h0]
      refine Flat.isTamed _ _ fun h3 => ?_
      rcases h2 with h2 | h2 <;> exact h2 (by rw [h3]; rfl)
    · rw [LinearIndependent.pair_iff]
      intro a b hab
      rw [show (show Fin 3 → ℂ from _) = _ from mfderiv_map_field s m] at hab
      have ha : a = 0 := by
        rcases h2 with h2 | h2
        · simpa [h2] using congrFun hab 0
        · simpa [h2] using congrFun hab 1
      refine ⟨ha, ?_⟩
      simpa [ha] using congrFun hab 2
  · have h1 := h.notMem_chain _ (norm_lt_one hp.1)
    exact ⟨fun h2 => h1 (isAxial.range_eq.le h2).1,
      fun w hw => absurd (isAxial.chainMap_mem w) fun h2 => h1 ((congrArg (· ∈ chain) hw).mpr h2)⟩

/-! ### Pieces -/

open Classical in
/-- The point `-i z` of the disc, which `quarter` takes to the number `z` of norm at most one; for
other numbers the centre of the disc. -/
def point (z : ℂ) : Surface :=
  if h : ‖z‖ ≤ 1 then ⟨-Complex.I * z, by simpa using h⟩ else Disc.middle

theorem val_point {z : ℂ} (hz : ‖z‖ ≤ 1) : val (point z) = -Complex.I * z := by
  unfold point
  exact congrArg val (dif_pos hz)

theorem quarter_point {z : ℂ} (hz : ‖z‖ ≤ 1) : quarter (point z) = z := by
  rw [quarter, val_point hz, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem point_quarter (p : Surface) : point (quarter p) = p :=
  quarter_injective (quarter_point (norm_quarter_le p))

/-- A part of the disc which a holomorphic map parametrises. -/
theorem isModelPiece_disc (h : IsDisc F) {U : Set (Fin 3 → ℂ)} {Φ : (Fin 3 → ℂ) → Fin 3 → ℂ}
    {D : Set ℂ} {f : ℂ → Fin 3 → ℂ} {G : ℂ → ℂ} (hG : ∀ z ∈ D, AnalyticAt ℂ G z ∧ deriv G z ≠ 0)
    (hinj : InjOn G D) (himg : G '' D = {z | ‖z‖ ≤ 1 ∧ F z ∈ U}) (hf : ∀ z ∈ D, Φ (F (G z)) = f z) :
    (disc h).IsModelPiece U Φ D fun _ : Unit => f := by
  have hn {z : ℂ} (hz : z ∈ D) : ‖G z‖ ≤ 1 := (himg.le ⟨z, hz, rfl⟩).1
  have hd {z : ℂ} (hz : z ∈ D) :
      HasDerivAt (fun y => -Complex.I * G y) (-Complex.I * deriv G z) z :=
    (hG z hz).1.differentiableAt.hasDerivAt.const_mul _
  refine ⟨fun _ z => point (G z), fun a ha b hb hab => ?_, ?_, fun _ => ⟨fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩⟩
  · have h1 := congrArg quarter hab
    rw [quarter_point (hn ha), quarter_point (hn hb)] at h1
    exact Prod.ext (Subsingleton.elim (α := Unit) _ _) (hinj ha hb h1)
  · rw [iUnion_const]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      show F (quarter (point (G z))) ∈ U
      rw [quarter_point (hn hz)]
      exact (himg.le ⟨z, hz, rfl⟩).2
    · intro hp
      obtain ⟨z, hz, hzp⟩ := himg.ge ⟨norm_quarter_le p, hp⟩
      exact ⟨z, hz, (congrArg point hzp).trans (point_quarter p)⟩
  · refine Disc.contMDiffWithinAt_of_val (G := fun y => -Complex.I * G y)
      ((contDiffAt_const.mul ((hG z hz).1.contDiffAt (n := ∞))).restrict_scalars ℝ) ?_
      (val_point (hn hz))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact val_point (hn hy)
  · show Φ (F (quarter (point (G z)))) = f z
    rw [quarter_point (hn hz), hf z hz]
  · have hz' := interior_subset hz
    refine Disc.det_chartAt_pos (f := fun y => point (G y)) (z := z)
      ((hd hz').hasFDerivAt.restrictScalars ℝ) ?_ ?_
    · rw [Disc.det_mul_complex]
      refine Complex.normSq_pos.2 ?_
      simpa using (hG z hz').2
    · filter_upwards [isOpen_interior.mem_nhds hz] with y hy
      exact val_point (hn (interior_subset hy))

end SkeinsOnBranes.Torus
