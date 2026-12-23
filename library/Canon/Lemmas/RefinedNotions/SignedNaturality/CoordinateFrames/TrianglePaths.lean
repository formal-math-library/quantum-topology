/-
Orientations on the triangle along paths of frames that do not move at the corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.ChangePath
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families

/-!
# Paths of frames over a triangle

Three frames along the edges of a triangle move, but not at its corners.  If one path of changes of
frame, which is one near the corners, follows them along the edges, it carries a gauge for the first
frames to gauges for the others, and the orientation of the operator stays the same.

## Main definitions

* `RefinedNotions.SignedNaturality.IsEqualAtCorners`: two framed triples agree at the corners.

## Main results

* `RefinedNotions.SignedNaturality.triangleOrientationSign_eq_of_path`: equal orientations.
-/

open Set HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (IsOverTriangle triangleOperator triangleSections triangleTargets
  triangleForms triangleStrip triangleWeight cornerPoint)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {r : StripRep d X} {F F' : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}
  {G M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {L : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {T ρ : ℝ}

/-- At the three corners the framed triples have the same frames and angles. -/
structure IsEqualAtCorners (F F' : FramedTriple (d := d) Tα Tβ Tγ) (x y v : X) : Prop where
  angle_ab : F'.ab.angle x = F.ab.angle x
  angle_bc : F'.bc.angle y = F.bc.angle y
  angle_ac : F'.ac.angle v = F.ac.angle v
  frame_ab : F'.ab.frameβ x = F.ab.frameβ x
  frame_bc : F'.bc.frameβ y = F.bc.frameβ y
  frame_ac : F'.ac.frameβ v = F.ac.frameβ v

/-- Along the three edges of `r` the field `M` changes the frames of `F` to those of `F'`. -/
structure IsEdgeChange (F F' : FramedTriple (d := d) Tα Tβ Tγ) (r : StripRep d X)
    (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  one : ∀ t w, F'.ab.frameα (r.map (1, t)) w = F.ab.frameα (r.map (1, t)) (M (1, t) w)
  lower : ∀ t < 0, ∀ w, F'.ab.frameβ (r.map (0, t)) w = F.ab.frameβ (r.map (0, t)) (M (0, t) w)
  upper : ∀ t, 0 < t → ∀ w,
    F'.ac.frameβ (r.map (0, t)) w = F.ac.frameβ (r.map (0, t)) (M (0, t) w)

/-- A gauge followed by a change that is one near the corners is a gauge for the changed frames. -/
theorem isTriangleGauge_mul (hG : IsTriangleGauge F r x y v k G) (hr : IsOverTriangle r K ψ)
    (hc : IsEqualAtCorners F F' x y v) (he : IsEdgeChange F F' r M)
    (hM : ContDiffOn ℝ ∞ M triangleStrip) (hu : ∀ p ∈ triangleStrip, IsUnit (M p))
    (hI : ∀ p ∈ triangleStrip, Commute (M p) (FloerAnalysis.Gauge.mulI d))
    (hT : ∀ p ∈ strip, T < |p.2| → M p = 1) (hρ : 0 < ρ) (h0 : ∀ p ∈ strip, ‖p‖ < ρ → M p = 1) :
    IsTriangleGauge F' r x y v k fun p => G p * M p where
  contDiffOn := hG.contDiffOn.clm_comp hM
  bijective p hp := ContinuousLinearMap.isUnit_iff_bijective.1 ((hG.isUnit hp).mul (hu p hp))
  map_smul_I p hp w := by
    show r.frame p (G p (M p (Complex.I • w))) = Complex.I • r.frame p (G p (M p w))
    rw [commute_mulI_iff.1 (hI p hp), hG.map_smul_I p hp]
  edge_one t w := (hG.edge_one t _).trans (he.one t w).symm
  edge_lower t ht w := (hG.edge_lower t ht _).trans (he.lower t ht w).symm
  edge_upper t ht w := (hG.edge_upper t ht _).trans (he.upper t ht w).symm
  left := by
    rw [hc.frame_ab, hc.angle_ab]
    refine EndLimit.convergesAtEnd
      ((hG.endLimits_chart hr).1.congr (T₀ := |T| + 1) fun p hp h => ?_)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    show r.frameInChart x p * (G p * M p) = _
    rw [hT p hp (by linarith [le_abs_self T, neg_le_abs p.2]), mul_one]
  corner := by
    rw [hc.frame_bc, hc.angle_bc]
    obtain ⟨R, hR⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hρ
    refine EndLimit.convergesAtEnd ((hG.endLimits_chart hr).2.2.congr (T₀ := max R 1)
      fun q hq h => ?_)
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at h
    show r.frameInChart y (cornerPoint q) * (G (cornerPoint q) * M (cornerPoint q)) = _
    rw [h0 _ (cornerPoint_mem hq (by linarith [le_max_right R 1])).1.1
      (hR q (by linarith [le_max_left R 1])), mul_one]
  right := by
    rw [hc.frame_ac, hc.angle_ac]
    refine EndLimit.convergesAtEnd ((hG.endLimits_chart hr).2.1.congr (T₀ := |T| + 1)
      fun p hp h => ?_)
    simp only [Units.val_one, Int.cast_one, one_mul] at h
    show r.frameInChart v p * (G p * M p) = _
    rw [hT p hp (by linarith [le_abs_self T, le_abs_self p.2]), mul_one]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- The potentials in a gauge followed by a path of changes are continuous in the path, uniformly
in the coordinates of the corners. -/
theorem isTriangleSupContinuous_gaugePotential (hG : IsTriangleGauge F r x y v k G)
    (hr : IsOverTriangle r K ψ) (hK : IsComplexFamily K) (hL : IsChangePath L T) :
    IsTriangleSupContinuous (fun u => gaugePotential r fun p => G p * L (u, p)) (Icc 0 1) := by
  obtain ⟨b, hb⟩ := (hG.isTrianglePotential hr hK).exists_bound
  set S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    triangleStrip.indicator fun p => triangleWeight p • gaugePotential r G p with hS
  have hSb : ∀ p ∈ strip, ‖S p‖ ≤ |b| := fun p _ => by
    by_cases h : p ∈ triangleStrip
    · rw [hS, indicator_of_mem h]
      exact (hb p h).trans (le_abs_self b)
    · simp [hS, indicator_of_notMem h]
  have hd := isSupContinuous_fderivWithin_of_static hL.contDiffOn hL.late
  have hdb : ∀ w : ℝ × ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip,
      ‖fderivWithin ℝ (fun q => L (u, q)) strip p w‖ ≤ C := fun w u hu => by
    obtain ⟨C, hC⟩ := (hL.isRealChange hu).hasBoundedDeriv.2 1
    refine ⟨C * ‖w‖, fun p hp => ((fderivWithin ℝ (fun q => L (u, q)) strip p).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))⟩
    have := hC p hp
    rwa [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip p hp)] at this
  have hone : ∀ u ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip,
      ‖triangleWeight p • (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖ ≤ C := fun _ _ =>
    ⟨‖(1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))‖, fun p _ => by
      rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
      exact mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1⟩
  have hbar : IsSupContinuous (fun u => dbarField fun q => L (u, q)) (Icc 0 1) :=
    (hd (1, 0)).add ((isSupContinuous_const fun _ => FloerAnalysis.Gauge.mulI d).mul (hd (0, 1))
      (fun _ _ => ⟨_, fun _ _ => le_rfl⟩) (hdb _))
  have hbarb : ∀ u ∈ Icc (0 : ℝ) 1, ∃ C, ∀ p ∈ strip, ‖dbarField (fun q => L (u, q)) p‖ ≤ C :=
    fun u hu => by
      obtain ⟨C, hC⟩ := hdb (1, 0) u hu
      obtain ⟨C', hC'⟩ := hdb (0, 1) u hu
      exact ⟨C + ‖FloerAnalysis.Gauge.mulI d‖ * C', fun p hp => (norm_add_le _ _).trans
        (add_le_add (hC p hp) ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hC' p hp) (norm_nonneg _))))⟩
  refine isTriangleSupContinuous_of_weighted ((hL.isSupContinuous_inverse.mul
    (((isSupContinuous_const fun p => triangleWeight p • 1).mul hbar hone hbarb).add
      ((isSupContinuous_const S).mul hL.isSupContinuous (fun _ _ => ⟨|b|, hSb⟩)
        fun _ hu => hL.exists_bound hu)) (fun _ hu => hL.exists_bound_inverse hu)
          fun u hu => ?_).congr fun u hu p hp => ?_)
  · obtain ⟨C, hC⟩ := hone u hu
    obtain ⟨C₁, hC₁⟩ := hbarb u hu
    obtain ⟨C₂, hC₂⟩ := hL.exists_bound hu
    exact ⟨|C| * |C₁| + |b| * |C₂|, fun p hp => (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ((hC p hp).trans (le_abs_self C))
        ((hC₁ p hp).trans (le_abs_self C₁)) (norm_nonneg _) (abs_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (hSb p hp) ((hC₂ p hp).trans (le_abs_self C₂))
        (norm_nonneg _) (abs_nonneg _))))⟩
  · by_cases h : p ∈ triangleStrip
    · have hLu : ContDiffOn ℝ ∞ (fun q => L (u, q)) strip := (hL.isRealChange hu).contDiffOn
      simp only [hS, indicator_of_mem h]
      rw [gaugePotential_mul_triangle hr hG (hLu.mono sdiff_subset)
        (fun q hq => hL.isUnit u hu q hq.1) (fun _ _ => rfl) h]
      simp only [smul_mul_field, one_mul, ← mul_smul_field, smul_add]
    · obtain rfl : p = 0 := by_contra fun e => h ⟨hp, e⟩
      have e : triangleWeight (0 : ℝ × ℝ) = 0 := by simp [triangleWeight]
      simp only [hS, indicator_of_notMem h, smul_mul_field, mul_smul_field, zero_mul, add_zero, e]
      module

/-- The operators of the scalings of a tamed family form a Fredholm family. -/
theorem isTriangleFredholmFamily_scalingOperator (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (hF : F.ExtendsLocally) :
    IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) :=
  (isTriangleFredholmFamily_scaled (r := fun _ => r) (K := fun _ => K) (fun _ _ => ⟨hK, hr⟩)
    (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2)
    (hK.isContinuousTriangleFamily_const hr) hF).comp (γ := fun t => ((0 : ℝ), t))
      (continuousOn_const.prodMk continuousOn_id) fun _ ht => ⟨left_mem_Icc.2 zero_le_one, ht⟩

variable {Φ : ℝ → FramedTriple (d := d) Tα Tβ Tγ} (hr : IsOverTriangle r K ψ)
  (hc : ∀ u ∈ Icc (0 : ℝ) 1, IsEqualAtCorners (Φ 0) (Φ u) x y v) (hL : IsChangePath L T)
  (he : ∀ u ∈ Icc (0 : ℝ) 1, IsEdgeChange (Φ 0) (Φ u) r fun p => L (u, p)) (hρ : 0 < ρ)
  (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, ‖p‖ < ρ → L (u, p) = 1)
include hr hc hL he hρ h0

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Along the path gauges stay gauges. -/
theorem isTriangleGauge_path (hG : IsTriangleGauge (Φ 0) r x y v k G) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsTriangleGauge (Φ u) r x y v k fun p => G p * L (u, p) :=
  isTriangleGauge_mul hG hr (hc u hu) (he u hu)
    ((hL.isRealChange hu).contDiffOn.mono sdiff_subset) (fun p hp => hL.isUnit u hu p hp.1)
    (fun p hp => hL.commute u hu p hp.1) (hL.late u hu) hρ (h0 u hu)

/-- **The orientation does not change along the path**, at a complex family. -/
theorem triangleGaugeSign_eq_of_path (hK : IsComplexFamily K)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsTriangleModelSigns sgn) (hG : IsTriangleGauge (Φ 0) r x y v k G) {f : StripBorder d}
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleGaugeSign sgn (Φ 1) r x y v k (fun p => G p * L (1, p)) f =
      triangleGaugeSign sgn (Φ 0) r x y v k G f := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨gx, gy, gv⟩ := isGeneric_corners (F := Φ 0) hr k
  have hs := hsgn _ _ _ gx gy gv
  have hΓ := fun u hu => isTriangleGauge_path hr hc hL he hρ h0 hG (u := u) hu
  have hp : ∀ u ∈ Icc (0 : ℝ) 1, IsTrianglePotential ((Φ 0).ab.angle x) ((Φ 0).bc.angle y)
      (shiftEnd k ((Φ 0).ac.angle v)) (gaugePotential r fun p => G p * L (u, p)) := fun u hu => by
    have h := (hΓ u hu).isTrianglePotential hr hK
    rwa [(hc u hu).angle_ab, (hc u hu).angle_bc, (hc u hu).angle_ac] at h
  obtain ⟨B, hB⟩ := hG.exists_bound hr hK
  have hx : ∀ (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), EqOn (extendOne A) A triangleStrip :=
    fun A p hp => extendOne_of_mem hp
  have h00 : ∀ u ∈ Icc (0 : ℝ) 1, L (u, 0) = 1 := fun u hu =>
    h0 u hu 0 ⟨by simp, mem_univ _⟩ (by simpa using hρ)
  have hext : ∀ p ∈ strip, p ∉ triangleStrip → p = 0 := fun p hp h =>
    by_contra fun e => h ⟨hp, e⟩
  have key := hs.fieldMul_eq gx gy gv hp (isTriangleSupContinuous_gaugePotential hG hr hK hL)
    (G := fun u => extendOne fun p => G p * L (u, p))
    (H := fun u => extendOne fun p => Ring.inverse (G p * L (u, p)))
    (((isSupContinuous_const (extendOne G)).mul hL.isSupContinuous
      (fun _ _ => ⟨B, fun p hp => (hB p hp).1⟩) fun _ hu => hL.exists_bound hu).congr
        fun u hu p hp => by
          by_cases h : p ∈ triangleStrip
          · simp only [extendOne_of_mem h]
          · obtain rfl := hext p hp h
            simp only [extendOne_of_notMem h, h00 u hu, mul_one])
    ((hL.isSupContinuous_inverse.mul (isSupContinuous_const (extendOne fun q => Ring.inverse (G q)))
      (fun _ hu => hL.exists_bound_inverse hu) fun _ _ => ⟨B, fun p hp => (hB p hp).2⟩).congr
        fun u hu p hp => by
          by_cases h : p ∈ triangleStrip
          · obtain ⟨g, hg⟩ := hG.isUnit h
            obtain ⟨m, hm⟩ := hL.isUnit u hu p hp
            simp only [extendOne_of_mem h, ← hg, ← hm, ← Units.val_mul, Ring.inverse_unit,
              mul_inv_rev]
          · obtain rfl := hext p hp h
            simp only [extendOne_of_notMem h, h00 u hu, Ring.inverse_one, mul_one])
    f hf.1 hf.2.1 fun u hu => by
      show IsTriangleFraming (changeBorder _ _ f) _
      rw [changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _)]
      exact (hΓ u hu).isTriangleFraming hr hK hf
  change sgn _ _ _ _ (changeBorder _ _ f) = sgn _ _ _ _ (changeBorder _ _ f) at key
  rw [changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _),
    changeBorder_congr_triangle hf.1 hf.2.1 (hx _) (hx _)] at key
  have e : EqOn (fun p => G p * L (0, p)) G triangleStrip := fun p hp => by
    beta_reduce
    rw [hL.start p hp.1, mul_one]
  rw [triangleGaugeSign, triangleGaugeSign, (hc 1 m1).angle_ab, (hc 1 m1).angle_bc,
    (hc 1 m1).angle_ac, key, changeBorder_congr_triangle hf.1 hf.2.1 e fun p hp =>
      congrArg Ring.inverse (e hp)]
  exact hs.congr gx gy gv (hG.isTrianglePotential hr hK) (eqOn_gaugePotential_triangle e)
    (hG.isTriangleFraming hr hK hf)

/-- **The orientation does not change along the path.** -/
theorem triangleOrientationSign_eq_of_path (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsTriangleModelSigns sgn) (hF : (Φ 0).ExtendsLocally) (b : StripBorder d) :
    triangleOrientationSign sgn (Φ 1) x y v K r b =
      triangleOrientationSign sgn (Φ 0) x y v K r b := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have hr0 := hK.isOverTriangle_scaled hr m0
  have hI := isComplexFamily_scaledFamily_zero K
  have hline := isTriangleFredholmFamily_scalingOperator hK hr hF
  have he' : ∀ u ∈ Icc (0 : ℝ) 1,
      IsEdgeChange (Φ 0) (Φ u) (scaledTriangleRep r K 0) fun p => L (u, p) := fun u hu =>
    ⟨(he u hu).one, (he u hu).lower, (he u hu).upper⟩
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hr0 hI
  obtain ⟨f, hf⟩ := hline.exists_framing m0
  obtain ⟨σ, hσ⟩ := hline.exists_transportSign f b
  rw [triangleOrientationSign_eq hr0 hline hsgn hG hf hσ, triangleOrientationSign_eq hr0 hline hsgn
    (isTriangleGauge_path hr0 hc hL he' hρ h0 hG (right_mem_Icc.2 zero_le_one)) hf hσ,
    triangleGaugeSign_eq_of_path hr0 hc hL he' hρ h0 hI hsgn hG hf]

end RefinedNotions.SignedNaturality

end
