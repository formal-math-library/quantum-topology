/-
Normal forms on the triangle under changes of frame that are one near the first two corners.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.ChangePath
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.GaugedFields
import Canon.Lemmas.FloerApplications.Signs.Triangle.GaugeGlue.Window
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.NearModels

/-!
# Changes of the last corner

A change of frame on the triangle that is one near the first two corners carries normal forms to
normal forms, whose last end may have other angles.  Along a path of changes that are one near all
corners the orientations do not change.

## Main definitions

* `RefinedNotions.SignedNaturality.IsTailChange`: changes that are one near the first two corners.

## Main results

* `RefinedNotions.SignedNaturality.IsTailChange.isTriangleFraming`: the changed border is a framing.
* `RefinedNotions.SignedNaturality.sign_gaugedPotential_of_path`: orientations along a path.
-/

open Set HeegaardFloer SingularInstanton FarFloer.Signs FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint)
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {a b c c' : Fin d → ℝ}
  {S M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {ρ T : ℝ}

/-- A change of frame on the triangle which is one near the first two corners. -/
structure IsTailChange (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (m : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ρ T : ℝ) : Prop extends
    IsRealChange M (fun _ => 1) m where
  pos : 0 < ρ
  near : ∀ p ∈ strip, ‖p‖ < ρ → M p = 1
  early : ∀ p ∈ strip, p.2 < -T → M p = 1

/-- The potential after a complex linear change. -/
theorem gaugedPotential_eq {p : ℝ × ℝ} (hu : IsUnit (M p))
    (hc : Commute (M p) (FloerAnalysis.Gauge.mulI d)) :
    gaugedPotential M S p = Ring.inverse (M p) * (dbarField M p + S p * M p) := by
  rw [gaugedPotential, gaugedLead, hc.eq, mul_assoc _ (M p), Ring.mul_inverse_cancel _ hu, mul_one]
  rfl

/-- Where the change is one the potential stays the same. -/
theorem gaugedPotential_eq_self {p : ℝ × ℝ} (h : M =ᶠ[𝓝[strip] p] fun _ => 1) (hp : p ∈ strip) :
    gaugedPotential M S p = S p := by
  have h0 : M p = 1 := h.self_of_nhdsWithin hp
  simp [gaugedPotential, h.fderivWithin_eq h0, h0]

namespace IsTailChange

variable (hM : IsTailChange M m ρ T)
include hM

/-- Near the first two corners the potential stays the same. -/
theorem gaugedPotential_eq {p : ℝ × ℝ} (hp : p ∈ strip) (h : ‖p‖ < ρ ∨ p.2 < -T) :
    gaugedPotential M S p = S p := by
  refine gaugedPotential_eq_self ?_ hp
  rcases h with h | h
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_norm continuous_const).mem_nhds h)] with q hq h using hM.near q hq h
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_snd continuous_const).mem_nhds h)] with q hq h using hM.early q hq h

/-- **The changed potential** has the same first two ends. -/
theorem isTrianglePotential (hS : IsTrianglePotential a b c S)
    (hr : EndLimit (gaugedPotential M S) (fun _ => diagI c') 1) :
    IsTrianglePotential a b c' (gaugedPotential M S) := by
  have hs : triangleStrip ⊆ strip := sdiff_subset
  obtain ⟨R, hR⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hM.pos
  refine ⟨?_, ?_, ?_, hr.convergesAtEnd⟩
  · exact ((hM.contDiffOn_inverse.mono hs).mul (((contDiffOn_dbarField hM.contDiffOn).mono hs).add
      (hS.contDiffOn.mul (hM.contDiffOn.mono hs)))).congr fun p hp =>
        SignedNaturality.gaugedPotential_eq (hM.isUnit p (hs hp)) (hM.commute p (hs hp))
  · refine convergesAtEnd_congr_tail hS.left (R₀ := T + 1) fun q hs hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
    exact hM.gaugedPotential_eq hs (Or.inr (by linarith))
  · refine convergesAtEnd_congr_tail hS.corner (R₀ := max R 1) fun q hs hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
    rw [cornerPotential, cornerPotential, hM.gaugedPotential_eq
      (cornerPoint_mem hs (by linarith [le_max_right R 1])).1.1
      (Or.inl (hR q (by linarith [le_max_left R 1])))]

/-- A potential and a change of it give an operator in a gauge. -/
theorem isGaugedFields (hS : IsTrianglePotential a b c S)
    (hr : EndLimit (gaugedPotential M S) (fun _ => diagI c') 1) :
    IsGaugedFields a b c' M S := by
  have hs : triangleStrip ⊆ strip := sdiff_subset
  obtain ⟨R, hR⟩ := FarFloer.ContactIndependence.exists_forall_norm_cornerPoint_lt hM.pos
  have hone : ∀ q ∈ strip, max R 1 ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → M (cornerPoint q) = 1 :=
    fun q hs hq => by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hq
      exact hM.near _ (cornerPoint_mem hs (by linarith [le_max_right R 1])).1.1
        (hR q (by linarith [le_max_left R 1]))
  refine ⟨hM.contDiffOn.mono hs, hS.contDiffOn, fun p hp => hM.isUnit p (hs hp), fun σ => ?_,
    ⟨fun _ => 1, fun _ => diagI b, fun _ _ => isUnit_one,
      (EndLimit.const 1 (-1)).congr hone, ?_⟩, fun p hp he v hv =>
      ⟨hM.mem_realVectors p (hs hp) he v hv, inverse_mem_realVectors (hM.isUnit p (hs hp))
        (hM.mem_realVectors p (hs hp) he) hv⟩, hM.isTrianglePotential hS hr⟩
  · have h : ∀ {l : Fin d → ℝ}, ConvergesAtEnd S (fun _ => diagI l) σ →
        EndLimit S (fun _ => diagI l) σ := fun h => endLimit_of_convergesAtEnd
      (hS.contDiffOn.mono (endRegion_subset_triangleStrip σ)) contDiffOn_const h
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨m, _, hM.isUnit_right, hM.right, h hS.right⟩
    · exact ⟨_, _, hM.isUnit_left, hM.left, h hS.left⟩
  · refine (endLimit_of_convergesAtEnd ((contDiffOn_cornerPotential hS.contDiffOn).mono
      endRegion_subset_corner) contDiffOn_const hS.corner).congr (T₀ := max R 1) fun q hs hq => ?_
    simp only [cornerField, gaugedLead, hone q hs hq, Ring.inverse_one, one_mul, mul_one]
    rfl

/-- The changed border frames the changed normal form. -/
theorem isTriangleFraming (hS : IsTrianglePotential a b c S)
    (hr : EndLimit (gaugedPotential M S) (fun _ => diagI c') 1) {f : StripBorder d}
    (hf : IsTriangleFraming f S) :
    IsTriangleFraming (changeBorder M (fun p => Ring.inverse (M p)) f) (gaugedPotential M S) := by
  refine (hM.isGaugedFields hS hr).isTriangleFraming ?_
  convert hf using 1
  funext ξ p
  simp only [triangleFieldOperator, triangleModelOperator]
  split_ifs with hp
  · rw [gaugedLead, (hM.commute p hp.1).eq, mul_assoc, Ring.mul_inverse_cancel _ (hM.isUnit p hp.1),
      mul_one]
  · rfl

end IsTailChange

section Path

variable {L : ℝ × (ℝ × ℝ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hL : IsChangePath L T)
  (hS : IsTrianglePotential a b c S)
include hL hS

/-- The potentials after a path of changes are continuous in the path, uniformly in the coordinates
of the corners. -/
theorem isTriangleSupContinuous_gaugedPotential :
    IsTriangleSupContinuous (fun u => gaugedPotential (fun p => L (u, p)) S) (Icc 0 1) := by
  obtain ⟨b, hb⟩ := hS.exists_bound
  set Q : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    triangleStrip.indicator fun p => triangleWeight p • S p with hQ
  have hQb : ∀ p ∈ strip, ‖Q p‖ ≤ |b| := fun p _ => by
    by_cases h : p ∈ triangleStrip
    · rw [hQ, indicator_of_mem h]
      exact (hb p h).trans (le_abs_self b)
    · simp [hQ, indicator_of_notMem h]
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
      ((isSupContinuous_const Q).mul hL.isSupContinuous (fun _ _ => ⟨|b|, hQb⟩)
        fun _ hu => hL.exists_bound hu)) (fun _ hu => hL.exists_bound_inverse hu)
          fun u hu => ?_).congr fun u hu p hp => ?_)
  · obtain ⟨C, hC⟩ := hone u hu
    obtain ⟨C₁, hC₁⟩ := hbarb u hu
    obtain ⟨C₂, hC₂⟩ := hL.exists_bound hu
    exact ⟨|C| * |C₁| + |b| * |C₂|, fun p hp => (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul ((hC p hp).trans (le_abs_self C))
        ((hC₁ p hp).trans (le_abs_self C₁)) (norm_nonneg _) (abs_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul (hQb p hp) ((hC₂ p hp).trans (le_abs_self C₂))
        (norm_nonneg _) (abs_nonneg _))))⟩
  · by_cases h : p ∈ triangleStrip
    · simp only [hQ, indicator_of_mem h]
      rw [gaugedPotential_eq (hL.isUnit u hu p hp) (hL.commute u hu p hp)]
      simp only [smul_mul_field, one_mul, ← mul_smul_field, smul_add]
    · obtain rfl : p = 0 := by_contra fun e => h ⟨hp, e⟩
      have e : triangleWeight (0 : ℝ × ℝ) = 0 := by simp [triangleWeight]
      simp only [hQ, indicator_of_notMem h, smul_mul_field, mul_smul_field, zero_mul, add_zero, e]
      module

omit hS in
/-- The members of a path of changes that are one near the middle corner. -/
theorem isTailChange_of_path (hρ : 0 < ρ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ p ∈ strip, ‖p‖ < ρ → L (u, p) = 1) :
    IsTailChange (fun p => L (u, p)) (fun _ => 1) ρ T :=
  ⟨hL.isRealChange hu, hρ, h0, fun p hp h => hL.late u hu p hp (by linarith [neg_le_abs p.2])⟩

/-- They do not change the potential at late times. -/
theorem endLimit_gaugedPotential_of_path {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    EndLimit (gaugedPotential (fun p => L (u, p)) S) (fun _ => diagI c) 1 := by
  refine (endLimit_of_convergesAtEnd (hS.contDiffOn.mono (endRegion_subset_triangleStrip 1))
    contDiffOn_const hS.right).congr (T₀ := T + 1) fun p hp h => gaugedPotential_eq_self ?_ hp
  simp only [Units.val_one, Int.cast_one, one_mul] at h
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((isOpen_lt continuous_const continuous_snd).mem_nhds (show T < p.2 by linarith))] with q hq h
    using hL.late u hu q hq (by linarith [le_abs_self q.2])

/-- **Along a path of changes** that are one near the middle corner orientations are constant. -/
theorem sign_gaugedPotential_of_path (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {sgn : SignFunction d} (hs : IsTriangleModelSign a b c sgn) (hρ : 0 < ρ)
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, ‖p‖ < ρ → L (u, p) = 1) {f : StripBorder d}
    (hf : IsTriangleFraming f S) :
    sgn (gaugedPotential (fun p => L (1, p)) S) (changeBorder (fun p => L (1, p))
      (fun p => Ring.inverse (L (1, p))) f) = sgn S f := by
  have hM := fun u hu => isTailChange_of_path hL hρ hu (h0 u hu)
  have key := hs.fieldMul_eq ha hb hc (S := fun u => gaugedPotential (fun p => L (u, p)) S)
    (fun u hu => (hM u hu).isTrianglePotential hS (endLimit_gaugedPotential_of_path hL hS hu))
    (isTriangleSupContinuous_gaugedPotential hL hS) hL.isSupContinuous hL.isSupContinuous_inverse f
    hf.1 hf.2.1 fun u hu => (hM u hu).isTriangleFraming hS
      (endLimit_gaugedPotential_of_path hL hS hu) hf
  refine key.trans ?_
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have e : changeBorder (fun p => L (0, p)) (fun p => Ring.inverse (L (0, p))) f = f := by
    rw [changeBorder_congr_triangle (G := fun _ => 1) (H := fun _ => 1) hf.1 hf.2.1
      (fun p hp => hL.start p hp.1) fun p hp => by
        beta_reduce
        rw [hL.start p hp.1, Ring.inverse_one]]
    rfl
  change sgn _ (changeBorder _ _ f) = _
  rw [e]
  refine hs.congr ha hb hc hS (fun p hp => gaugedPotential_eq_self ?_ hp.1) hf
  filter_upwards [self_mem_nhdsWithin] with q hq using hL.start q hq

end Path

end RefinedNotions.SignedNaturality

end
