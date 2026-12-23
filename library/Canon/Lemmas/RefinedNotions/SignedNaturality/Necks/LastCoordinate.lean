/-
Framed tori whose frames differ in the last coordinate.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledSigns
import Canon.Lemmas.FloerApplications.Signs.Moving.EndFields
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.EdgeChanges
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SystemSigns

/-!
# Frames that differ in the last coordinate

Two framings of a pair of tori differ along each torus by a real factor of the last vector, and at
two common points by the same factors.  So the last angles there differ by the same multiple of `π`.
Then the orientations of a disc between these points differ by the signs of its ends that turn a
system of signs into the ones restricted to the two last angles.

## Main definitions

* `RefinedNotions.SignedNecks.lastScale`: the last coordinate multiplied by a real number.
* `RefinedNotions.SignedNecks.IsLastScaled`: the two framings.

## Main results

* `RefinedNotions.SignedNecks.IsLastScaled.orientationSign_eq`: the orientations of a disc.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open RefinedNotions.SignedNaturality (IsEdgeField exists_isChangePath)
open Supplements.ContactIndependence (withAngle angleSigns anglePotential diagI_withAngle
  endRotation_withAngle isGeneric_withAngle shiftEnd_withAngle isPotential_angle
  isModelFraming_liftBorder_angle)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNecks

section Scale

variable (d : ℕ)

/-- The last coordinate multiplied by a real number. -/
def lastScale (c : ℝ) : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  blockMap (lastSplitting d) 1 (c • 1)

variable {d} {c c' θ θ' : ℝ}

/-- The last coordinate. -/
theorem lastScale_apply_last (v : Fin (d + 1) → ℂ) :
    lastScale d c v (Fin.last d) = c * v (Fin.last d) := by
  simp [lastScale, blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr,
    FibreSplitting.fst, FibreSplitting.snd]

/-- The other coordinates. -/
theorem lastScale_apply_castSucc (v : Fin (d + 1) → ℂ) (k : Fin d) :
    lastScale d c v k.castSucc = v k.castSucc := by
  simp [lastScale, blockMap, lastSplitting, FibreSplitting.inl, FibreSplitting.inr,
    FibreSplitting.fst, FibreSplitting.snd, Fin.init]

/-- The factors multiply. -/
theorem lastScale_mul : lastScale d c * lastScale d c' = lastScale d (c * c') := by
  ext v k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [lastScale_apply_last, mul_assoc]
  · simp [lastScale_apply_castSucc]

/-- The factor one. -/
theorem lastScale_one : lastScale d 1 = 1 := by rw [lastScale, one_smul, blockMap_one]

/-- It keeps the real vectors. -/
theorem isRealMap_lastScale (hc : c ≠ 0) : IsRealMap (lastScale d c) := by
  refine IsMonomial.isRealMap ⟨1, Fin.snoc 1 c, fun j => ?_, fun w j => ?_⟩ <;>
    refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa using hc
  · simp
  · simp [lastScale_apply_last]
  · simp [lastScale_apply_castSucc]

/-- It is smooth in the factor. -/
theorem contDiff_lastScale : ContDiff ℝ ∞ (lastScale d) := by
  have e : lastScale d = fun c => blockMap (lastSplitting d) 1 0 +
      c • blockMap (lastSplitting d) 0 1 := by
    ext c v : 2
    simp [lastScale, blockMap]
  rw [e]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- **Factors along a line** that stand still at late times are joined to a constant one. -/
theorem exists_isEdgeField_lastScale {ν : ℝ → ℝ} {R : ℝ}
    (hν : ContDiff ℝ ∞ fun t => lastScale d (ν t)) (h0 : ∀ t, ν t ≠ 0)
    (hR : ∀ t, R ≤ |t| → ν t = c) :
    ∃ A, IsEdgeField A R ∧ ∀ t, lastScale d c * A (1, t) = lastScale d (ν t) := by
  have hs : ContDiff ℝ ∞ ν := by
    have h := Complex.reCLM.contDiff.comp ((contDiff_apply ℝ ℂ (Fin.last d)).comp
      (hν.clm_apply (contDiff_const (c := fun _ => (1 : ℂ)))))
    simpa [Function.comp_def, lastScale_apply_last] using h
  have hc : ν |R| = c := hR _ (by rw [abs_abs]; exact le_abs_self R)
  have hc0 : c ≠ 0 := hc ▸ h0 _
  have hpos : ∀ t, 0 < ν t / c := fun t => by
    by_contra h
    obtain ⟨t', ht'⟩ := mem_range_of_exists_le_of_exists_ge (hs.continuous.div_const c)
      ⟨t, not_lt.1 h⟩ ⟨|R|, by rw [hc, div_self hc0]; exact zero_le_one⟩
    exact div_ne_zero (h0 t') hc0 ht'
  refine ⟨fun p => lastScale d (Real.exp (p.1 * Real.log (ν p.2 / c))), ⟨?_, fun p =>
    isRealMap_lastScale (Real.exp_pos _).ne', fun t => ?_, fun u t ht => ?_⟩, fun t => ?_⟩
  · exact contDiff_lastScale.comp (contDiff_fst.mul (((hs.comp contDiff_snd).div_const c).log
      fun p => (hpos _).ne')).exp
  · rw [zero_mul, Real.exp_zero, lastScale_one]
  · rw [hR t ht, div_self hc0, Real.log_one, mul_zero, Real.exp_zero, lastScale_one]
  · rw [lastScale_mul, one_mul, Real.exp_log (hpos t), mul_div_cancel₀ _ hc0]

end Scale

section Turn

variable {d : ℕ} {c θ θ' : ℝ} {a b : Fin d → ℝ}

/-- A change of the last angle and coordinate does not depend on the other angles. -/
theorem turnedChange_withAngle (a : Fin d → ℝ) (s : ℝ) :
    turnedChange (withAngle θ a) (withAngle θ' a) (lastScale d c) s =
      blockMap (lastSplitting d) 1 (turnedChange (fun _ => θ) (fun _ => θ') (c • 1) s) := by
  have e : -withAngle θ a = withAngle (-θ) (-a) := by
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [withAngle]
  have h : TR.endRotation (-a) s * TR.endRotation a s = 1 := by
    rw [← endRotation_add]
    ext v j
    simp
  rw [turnedChange, turnedChange, e, endRotation_withAngle, endRotation_withAngle, lastScale,
    blockMap_mul, blockMap_mul, mul_one, h]
  rfl

/-- It carries one crossing to the other. -/
theorem intertwines_anglePotential (hc : c ≠ 0) (a : Fin d → ℝ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Intertwines (anglePotential θ' S) (anglePotential θ S) fun q =>
      turnedChange (withAngle θ a) (withAngle θ' a) (lastScale d c) q.1 := by
  have h := intertwines_turnedChange (a := withAngle θ a) (a' := withAngle θ' a)
    (isRealMap_lastScale (d := d) hc).commute
  refine ⟨h.contDiffOn, h.commute, fun q hq => ?_⟩
  have e (θ : ℝ) : anglePotential θ S q =
      diagI (withAngle θ a) + blockMap (lastSplitting d) (S q - diagI a) 0 := by
    rw [diagI_withAngle, blockMap_add, add_zero, add_sub_cancel, anglePotential]
  rw [e, e, add_mul, mul_add, ← add_assoc, h.eq q hq, turnedChange_withAngle, blockMap_mul,
    blockMap_mul, mul_one, one_mul, zero_mul, mul_zero]

variable {s₀ : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {s : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)} {μ μ' : (Fin d → ℝ) → ℤˣ}

/-- **The sign of a change of the last angle and coordinate.** -/
theorem eq_of_hasChangeSign_withAngle (hs₀ : IsModelSigns s₀) (hθ : IsGeneric fun _ : Fin 1 => θ)
    (hμ : IsSystemSign s₀ (angleSigns θ s) μ) (hμ' : IsSystemSign s₀ (angleSigns θ' s) μ')
    (ha : IsGeneric a) (hb : IsGeneric b) (hc : c ≠ 0) {η : ℤ}
    (h : HasChangeSign (withAngle θ a) (withAngle θ b) (withAngle θ' a) (withAngle θ' b)
      (fun q => turnedChange (withAngle θ a) (withAngle θ' a) (lastScale d c) q.1)
      (s (withAngle θ a) (withAngle θ b)) (s (withAngle θ' a) (withAngle θ' b)) η) :
    η = μ a * μ' a * (μ b * μ' b) := by
  obtain ⟨S, f, -, hS, -, hf, -⟩ := exists_static_framed_windowed ha hb
  set N : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) := fun q =>
    turnedChange (withAngle θ a) (withAngle θ' a) (lastScale d c) q.1
  have hN (q : ℝ × ℝ) (v : Fin d → ℂ) :
      N q ((lastSplitting d).inl v) = (lastSplitting d).inl v := by
    simp only [N, turnedChange_withAngle, blockMap_inl]
    rfl
  have hu (q : ℝ × ℝ) : IsUnit (N q) :=
    ((isUnit_endRotation _ _).mul (isRealMap_lastScale hc).isUnit).mul (isUnit_endRotation _ _)
  have hb' : changeBorder N (fun q => Ring.inverse (N q)) (liftBorder (lastSplitting d) f) =
      liftBorder (lastSplitting d) f := by
    refine (liftBorder_transport (lastSplitting d) (o := id) (b := id) (fun u => funext fun q => ?_)
      (fun u => funext fun q => ?_) f).symm.trans (congrArg _ (transport_id f))
    · show _ = Ring.inverse (N q) ((lastSplitting d).inl (u q))
      conv_rhs => rw [← hN q (u q)]
      exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu q)) _).symm
    · show (lastSplitting d).fst (N q (u q)) = _
      simp only [N, turnedChange_withAngle, fst_blockMap]
      rfl
  have e := h _ _ _ (isPotential_angle hS) (isPotential_angle hS)
    (intertwines_anglePotential hc a S) (isModelFraming_liftBorder_angle hθ hf)
  rw [hb', show s _ _ _ _ = _ from hμ.2 a b ha hb S f hS hf,
    show s _ _ _ _ = _ from hμ'.2 a b ha hb S f hS hf] at e
  have h1 : s₀ a b S f * s₀ a b S f = 1 := by
    rcases (hs₀ a b ha hb).eq_one_or _ _ hS hf with h1 | h1 <;> simp [h1]
  linear_combination -(μ a * μ b * s₀ a b S f) * e -
    η * (μ b * μ b) * Int.units_coe_mul_self (μ a) - η * Int.units_coe_mul_self (μ b) +
      (μ a * μ' a * (μ b * μ' b) - η * (μ a * μ a) * (μ b * μ b)) * h1

end Turn

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin (d + 1) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ X] {Tα Tβ Tα' Tβ' : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d + 1) Tα Tβ}
  {F' : FramedTori (d := d + 1) Tα' Tβ'} {r : StripRep (d + 1) X} {k : ℤ} {R θ θ' : ℝ}
  {a b : Fin d → ℝ} {να νβ : X → ℝ}
  {s₀ : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {s : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)} {μ μ' : (Fin d → ℝ) → ℤˣ}

/-- The frames of `F'` along the same tori are those of `F` with the last vector multiplied by real
factors, which are the same at the common points `x` and `y`.  There only the last angles differ. -/
structure IsLastScaled (F : FramedTori (d := d + 1) Tα Tβ) (F' : FramedTori (d := d + 1) Tα' Tβ')
    (να νβ : X → ℝ) (x y : X) (θ θ' : ℝ) (a b : Fin d → ℝ) : Prop where
  eq_α : Tα' = Tα
  eq_β : Tβ' = Tβ
  ne_zero_α : ∀ q ∈ Tα, να q ≠ 0
  ne_zero_β : ∀ q ∈ Tβ, νβ q ≠ 0
  frameα : ∀ q ∈ Tα, ∀ v, F'.frameα q v = F.frameα q (lastScale d (να q) v)
  frameβ : ∀ q ∈ Tβ, ∀ v, F'.frameβ q v = F.frameβ q (lastScale d (νβ q) v)
  factor_α : να y = να x
  factor_β : νβ y = νβ x
  angle_left : F.angle x = withAngle θ a
  angle_right : F.angle y = withAngle θ b
  angle_left' : F'.angle x = withAngle θ' a
  angle_right' : F'.angle y = withAngle θ' b

variable [NeZero d] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω X]

/-- **A gauge for the changed frames**: the change of the last angle and coordinate, followed by one
that stands still at late times. -/
theorem IsLastScaled.exists_gauge (h : IsLastScaled F F' να νβ x y θ θ' a b)
    (hF' : F'.ExtendsLocally) (hr : r.IsOver φ) (hrF : IsFramedRep F r x y k R) :
    ∃ Λ, IsChangePath Λ R ∧
      IsRealChange (fun q : ℝ × ℝ => turnedChange (withAngle θ a) (withAngle θ' a)
        (lastScale d (νβ x)) q.1) (turnedChange (withAngle θ a) (withAngle θ' a)
          (lastScale d (νβ x))) (turnedChange (withAngle θ a) (withAngle θ' a)
            (lastScale d (νβ x))) ∧
      IsGauge F' r x y k fun q =>
        turnedChange (withAngle θ a) (withAngle θ' a) (lastScale d (νβ x)) q.1 * Λ (1, q) := by
  obtain rfl := h.eq_α
  obtain rfl := h.eq_β
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  obtain ⟨k', G', hG', -⟩ := FloerAnalysis.Orientation.exists_gauge hF' hr
  have hGs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ fun t => G' (s, t) :=
    contDiffOn_univ.1 (hG'.contDiffOn.comp (f := fun t : ℝ => (s, t))
      (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => ⟨hs, mem_univ _⟩)
  have hinj {p : ℝ × ℝ} (hp : p ∈ strip) {v w} (e : r.frame p v = r.frame p w) : v = w := by
    have h (v) : r.coframe p (r.frame p v) = v := DFunLike.congr_fun (hr.2.1 p hp).2 v
    rw [← h v, e, h]
  -- the factors along the edges
  have hα (t : ℝ) : G' (1, t) = lastScale d (να (r.map (1, t))) := by
    ext1 v
    refine hinj (p := (1, t)) ⟨m1, mem_univ _⟩ ?_
    rw [hG'.edge_one, hrF.edge_one, h.frameα _ (map_edge_mem hr t).1]
  have hβ (t : ℝ) : G' (0, t) = lastScale d (νβ (r.map (0, t))) := by
    ext1 v
    refine hinj (p := (0, t)) ⟨m0, mem_univ _⟩ ?_
    rw [hG'.edge_zero, hrF.edge_zero, h.frameβ _ (map_edge_mem hr t).2]
  have hlate {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) (ht : R ≤ |t|) :
      r.map (s, t) = x ∨ r.map (s, t) = y := by
    rcases le_abs.1 ht with ht | ht
    · exact .inr (hrF.right s hs t ht).1
    · exact .inl (hrF.left s hs t (by linarith)).1
  obtain ⟨A, hA, hA1⟩ := exists_isEdgeField_lastScale (d := d) (c := να x)
    (ν := fun t => να (r.map (1, t))) (R := R) (by simpa only [hα] using hGs m1)
    (fun t => h.ne_zero_α _ (map_edge_mem hr t).1) fun t ht => by
      rcases hlate m1 t ht with e | e <;> simp only [e, h.factor_α]
  obtain ⟨B, hB, hB1⟩ := exists_isEdgeField_lastScale (d := d) (c := νβ x)
    (ν := fun t => νβ (r.map (0, t))) (R := R) (by simpa only [hβ] using hGs m0)
    (fun t => h.ne_zero_β _ (map_edge_mem hr t).2) fun t ht => by
      rcases hlate m0 t ht with e | e <;> simp only [e, h.factor_β]
  obtain ⟨Λ, hΛ, e1, e0⟩ := exists_isChangePath hA hB
  have hc := h.ne_zero_β x hx.2
  -- the change between the rotations
  set N : ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
    turnedChange (withAngle θ a) (withAngle θ' a) (lastScale d (νβ x)) with hN
  have hrot (e : Fin d → ℝ) (s : ℝ) : TR.endRotation (withAngle θ e) s * N s =
      lastScale d (νβ x) * TR.endRotation (withAngle θ' e) s := by
    have h1 : TR.endRotation (withAngle θ e) s * TR.endRotation (-withAngle θ e) s = 1 := by
      rw [← endRotation_add]
      ext v j
      simp
    rw [hN, turnedChange_withAngle, ← turnedChange_withAngle e, turnedChange, ← mul_assoc,
      ← mul_assoc, h1, one_mul]
  have hN0 : N 0 = lastScale d (νβ x) := by
    simpa only [TR.endRotation_zero, one_mul, mul_one] using hrot a 0
  have hN1 : N 1 = lastScale d (να x) := by
    have e : TR.endRotation (withAngle θ a) 1 * N 1 =
        TR.endRotation (withAngle θ a) 1 * lastScale d (να x) := by
      rw [hrot]
      ext1 v
      refine (F.bijective_β x hx.2).1 ?_
      have e1 := F'.rotation x hx v
      have e2 := F.rotation x hx (lastScale d (να x) v)
      rw [h.angle_left', h.frameα x hx.1, h.frameβ x hx.2] at e1
      rw [h.angle_left] at e2
      exact e1.symm.trans e2
    exact (isUnit_endRotation _ _).mul_left_cancel e
  have hNr : IsRealChange (fun p : ℝ × ℝ => N p.1) N N := by
    refine isRealChange_turnedChange (isRealMap_lastScale hc).isUnit
      (isRealMap_lastScale hc).commute fun s hs v hv => ?_
    change N s v ∈ _
    rcases hs with rfl | rfl
    · exact hN0 ▸ (isRealMap_lastScale hc).mem_realVectors v hv
    · exact hN1 ▸ (isRealMap_lastScale (h.ne_zero_α x hx.1)).mem_realVectors v hv
  have hNΛ := hΛ.isRealChange_mul hNr m1
  have hend {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : R < |t|) {z : X} (hz : r.map (s, t) = z)
      {e : Fin d → ℝ} (hf : r.frame (s, t) =
        (F.frameβ z).restrictScalars ℝ * TR.endRotation (withAngle θ e) s)
      (hν : (F'.frameβ z).restrictScalars ℝ =
        (F.frameβ z).restrictScalars ℝ * lastScale d (νβ x)) :
      (r.frameInChart z (s, t)).comp (N s * Λ (1, (s, t))) =
        (F'.frameβ z).restrictScalars ℝ * TR.endRotation (withAngle θ' e) s := by
    change (chartDeriv z (r.map (s, t)) * r.frame (s, t)) * (N s * Λ (1, (s, t))) = _
    rw [hz, chartDeriv_self, one_mul, hf, hΛ.late 1 m1 (s, t) ⟨hs, mem_univ _⟩ ht, mul_one,
      mul_assoc, hrot, hν, mul_assoc]
  refine ⟨Λ, hΛ, hNr, hNΛ.contDiffOn, fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1
    (hNΛ.isUnit p hp), fun p hp v => ?_, fun t v => ?_, fun t v => ?_, ?_, ?_⟩
  · rw [← hrF.map_smul_I p hp]
    exact congrArg _ (DFunLike.congr_fun (hNΛ.commute p hp).eq v)
  · change r.frame (0, t) ((N 0 * Λ (1, (0, t))) v) = _
    rw [hN0, e0 1 0 (by norm_num) t, hB1, hrF.edge_zero, h.frameβ _ (map_edge_mem hr t).2]
  · change r.frame (1, t) ((N 1 * Λ (1, (1, t))) v) = _
    rw [hN1, e1, hA1, hrF.edge_one, h.frameα _ (map_edge_mem hr t).1]
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) (-1)).congr
      (T₀ := R + 1) fun p hp ht => ?_).convergesAtEnd
    have ht' : p.2 ≤ -(R + 1) := by simp at ht; linarith
    obtain ⟨e1, e2⟩ := hrF.left p.1 hp.1 p.2 (by linarith)
    rw [h.angle_left']
    exact hend hp.1 (by linarith [neg_le_abs p.2]) e1 (h.angle_left ▸ e2)
      (ContinuousLinearMap.ext fun v => h.frameβ x hx.2 v)
  · refine ((EndLimit.of_fst (contDiffOn_const.mul (contDiffOn_rotation _)) 1).congr
      (T₀ := R + 1) fun p hp ht => ?_).convergesAtEnd
    have ht' : R + 1 ≤ p.2 := by simpa using ht
    obtain ⟨e1, e2⟩ := hrF.right p.1 hp.1 p.2 (by linarith)
    rw [h.angle_right', shiftEnd_withAngle (NeZero.pos d)]
    rw [h.angle_right, shiftEnd_withAngle (NeZero.pos d)] at e2
    exact hend hp.1 (by linarith [le_abs_self p.2]) e1 e2
      (ContinuousLinearMap.ext fun v => by rw [← h.factor_β]; exact h.frameβ y hy.2 v)

/-- **The orientations of a disc** at the complex structure. -/
theorem IsLastScaled.orientationSign_eq (h : IsLastScaled F F' να νβ x y θ θ' a b)
    (hI : IsTamedPath Tα Tβ (complexPath (d + 1) X)) (hF : F.ExtendsLocally)
    (hF' : F'.ExtendsLocally) (hs₀ : IsModelSigns s₀) (hs : IsModelSigns s)
    (hμ : IsSystemSign s₀ (angleSigns θ s) μ) (hμ' : IsSystemSign s₀ (angleSigns θ' s) μ')
    (hr : r.IsOver φ) (hrF : IsFramedRep F r x y k R) {f : StripBorder (d + 1)}
    (hf : f.IsFraming (r.operator (complexPath (d + 1) X)) (stripSections (d + 1))
      (stripTargets (d + 1)) (stripForms (d + 1))) :
    orientationSign s F' x y (complexPath (d + 1) X) r f =
      μ a * μ' a * (μ b * μ' b) * orientationSign s F x y (complexPath (d + 1) X) r f := by
  obtain rfl := h.eq_α
  obtain rfl := h.eq_β
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hx, hy⟩ := mem_inter_of_isOver hr
  obtain ⟨Λ, hΛ, hN, hG⟩ := h.exists_gauge hF' hr hrF
  have hc := h.ne_zero_β x hx.2
  have ga := F.isGeneric x hx
  have gb := isGeneric_shiftEnd k (F.isGeneric y hy)
  have ga' := F'.isGeneric x hx
  have gb' := isGeneric_shiftEnd k (F'.isGeneric y hy)
  have hP := hrF.isGauge.isPotential hr
  have hP' := hG.isPotential hr
  have hM := hΛ.isRealChange_mul hN m1
  have hi := intertwines_gaugePotential contDiffOn_const (fun _ _ => isUnit_one)
    (fun p hp => hrF.isGauge.frameStructure_mul hr hp) hM.contDiffOn hM.isUnit hM.commute
    fun _ _ => (one_mul _).symm
  obtain ⟨η, -, hη⟩ := hM.exists_hasChangeSign ga gb hP ga' gb' hP' hi (hs _ _ ga gb)
    (hs _ _ ga' gb')
  have e := hη _ _ _ hP hP' hi (hrF.isGauge.isModelFraming hI hF hr hf)
  have e1 : changeBorder (fun _ => 1) (fun _ => Ring.inverse 1) f = f := by
    rw [Ring.inverse_one]
    exact transport_id f
  rw [e1] at e
  rw [orientationSign_complexPath hI hF' hr hs hG hf,
    orientationSign_complexPath hI hF hr hs hrF.isGauge hf, gaugeSign, gaugeSign, e1, e]
  have hb (θ : ℝ) : shiftEnd k (withAngle θ b) = withAngle θ (shiftEnd k b) :=
    shiftEnd_withAngle (NeZero.pos d) k b
  rw [h.angle_left, h.angle_right, hb] at hη
  rw [h.angle_left', h.angle_right', hb] at hη
  rw [h.angle_left] at ga
  rw [h.angle_right, hb] at gb
  have ga₀ : IsGeneric a := fun i => by simpa [withAngle] using ga i.castSucc
  have gb₀ : IsGeneric (shiftEnd k b) := fun i => by simpa [withAngle] using gb i.castSucc
  have hbg : IsGeneric b := by simpa [shiftEnd_add, shiftEnd_zero] using isGeneric_shiftEnd (-k) gb₀
  have gθ : IsGeneric fun _ : Fin 1 => θ := fun _ => by simpa [withAngle] using ga (Fin.last d)
  rw [h.angle_left'] at ga'
  rw [h.angle_right', hb] at gb'
  obtain ⟨S, -, -, hS, -⟩ := exists_static_framed_windowed ga₀ gb₀
  have e2 := eq_of_hasChangeSign_withAngle hs₀ gθ hμ hμ' ga₀ gb₀ hc
    (hΛ.hasChangeSign hN ga gb ga' gb' (isPotential_angle hS) (isPotential_angle hS)
      (intertwines_anglePotential hc a S) (hs _ _ ga gb) (hs _ _ ga' gb') hη)
  rw [hμ.1 k b hbg, hμ'.1 k b hbg] at e2
  rw [e2]

end RefinedNotions.SignedNecks

end
