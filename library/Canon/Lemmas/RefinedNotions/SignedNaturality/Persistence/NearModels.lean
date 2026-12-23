/-
Orientations of normal forms near a given one.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.NearbyTransport
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.GlueSign
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SignConstant

/-!
# Normal forms near a given one

A framing of one normal form, on the strip or on the triangle, frames all normal forms whose
potentials are near in the sup norm, after weighting on the triangle, with any generic ends.  An
orientation of the normal forms with given ends is constant on the near ones.

## Main definitions

* `RefinedNotions.IsStripNear`, `RefinedNotions.IsTriangleNear`: potentials near each other.

## Main results

* `RefinedNotions.exists_isModelFraming_of_near`, `RefinedNotions.exists_isTriangleFraming_of_near`:
  framings of the near normal forms.
* `RefinedNotions.sign_eq_of_isStripNear`, `RefinedNotions.sign_eq_of_isTriangleNear`: constancy.
-/

open Set Filter Topology MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis (Gauge.mulI puncturedMeasure)
open FarFloer.ContactIndependence (triangleStrip triangleWeight)
open FarFloer.Signs

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {a b c a₀ b₀ c₀ : Fin d → ℝ} {r r' : ℝ}
  {S S' S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f : StripBorder d}

/-- The potentials `S` and `S'` differ by at most `r` on the strip. -/
def IsStripNear (r : ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∀ p ∈ strip, ‖S p - S' p‖ ≤ r

/-- The potentials `S` and `S'` on the triangle, weighted, differ by at most `r`. -/
def IsTriangleNear (r : ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∀ p ∈ triangleStrip, ‖triangleWeight p • (S p - S' p)‖ ≤ r

/-- A larger distance on the strip. -/
theorem IsStripNear.mono (h : IsStripNear r S S') (hr : r ≤ r') : IsStripNear r' S S' :=
  fun p hp => (h p hp).trans hr

/-- A larger distance on the triangle. -/
theorem IsTriangleNear.mono (h : IsTriangleNear r S S') (hr : r ≤ r') : IsTriangleNear r' S S' :=
  fun p hp => (h p hp).trans hr

/-- Distances on the strip add. -/
theorem IsStripNear.trans {S'' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsStripNear r S S')
    (h' : IsStripNear r' S' S'') : IsStripNear (r + r') S S'' := fun p hp =>
  (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h p hp) (h' p hp))

/-- Distances on the triangle add. -/
theorem IsTriangleNear.trans {S'' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsTriangleNear r S S') (h' : IsTriangleNear r' S' S'') :
    IsTriangleNear (r + r') S S'' := fun p hp => by
  rw [← sub_add_sub_cancel (S p) (S' p) (S'' p), smul_add]
  exact (norm_add_le _ _).trans (add_le_add (h p hp) (h' p hp))

/-- The potentials on the segment between two near ones are near. -/
theorem IsStripNear.segment (h : IsStripNear r S S₀) (h' : IsStripNear r S' S₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsStripNear r (fun p => (1 - t) • S p + t • S' p) S₀ := fun p hp => by
  have := convex_closedBall 0 r (mem_closedBall_zero_iff.2 (h p hp))
    (mem_closedBall_zero_iff.2 (h' p hp)) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [mem_closedBall_zero_iff, show (1 - t) • (S p - S₀ p) + t • (S' p - S₀ p) =
    (1 - t) • S p + t • S' p - S₀ p by module] at this

/-- The potentials on the segment between two near ones on the triangle are near. -/
theorem IsTriangleNear.segment (h : IsTriangleNear r S S₀) (h' : IsTriangleNear r S' S₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTriangleNear r (fun p => (1 - t) • S p + t • S' p) S₀ := fun p hp => by
  have := convex_closedBall 0 r (mem_closedBall_zero_iff.2 (h p hp))
    (mem_closedBall_zero_iff.2 (h' p hp)) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [mem_closedBall_zero_iff, show (1 - t) • triangleWeight p • (S p - S₀ p) +
    t • triangleWeight p • (S' p - S₀ p) =
      triangleWeight p • ((1 - t) • S p + t • S' p - S₀ p) by module] at this

/-- **Framings near a normal form on the strip.** -/
theorem exists_isModelFraming_of_near (ha : IsGeneric a₀) (hb : IsGeneric b₀)
    (hS : IsPotential a₀ b₀ S₀) (hf : IsModelFraming f S₀) :
    ∃ r > 0, ∀ (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → IsPotential a b S → IsStripNear r S S₀ → IsModelFraming f S := by
  obtain ⟨δ, hδ, hball⟩ := (Metric.eventually_nhds_iff (α := StripW d →L[ℝ] StripE d)).1
    (eventually_isFraming_of_realises ((stripModel d).realises _ _ _ ha hb hS)
      ((stripModel d).isFredholm _ _ _ ha hb hS) hf)
  refine ⟨δ / 4, by positivity, fun a b S ha' hb' hS' hn => hball ?_
    ((stripModel d).isFredholm _ _ _ ha' hb' hS') _ ((stripModel d).realises _ _ _ ha' hb' hS')⟩
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨C', hC'⟩ := hS'.exists_bound
  have hI : ‖FloerAnalysis.Gauge.mulI d‖ ≤ max ‖FloerAnalysis.Gauge.mulI d‖ (max C C') :=
    le_max_left _ _
  refine (dist_eq_norm (modelMap d S) (modelMap d S₀)).trans_lt ?_
  refine (FloerAnalysis.TR.norm_linOperator_sub_le (ε := δ / 4)
    (C := max ‖FloerAnalysis.Gauge.mulI d‖ (max C C')) continuousOn_const continuousOn_const
    hS'.contDiffOn.continuousOn hS.contDiffOn.continuousOn (by positivity)
    (fun x hx => ⟨hI, (hC' x hx).trans ((le_max_right _ _).trans (le_max_right _ _)), hI,
      (hC x hx).trans ((le_max_left _ _).trans (le_max_right _ _))⟩)
    fun x hx => ⟨by simp; positivity, hn x hx⟩).trans_lt (by linarith)

/-- The maps of near potentials on the triangle are near in norm. -/
theorem exists_norm_triangleModelMap_sub_le : ∃ M, 0 < M ∧ ∀ (a b c a' b' c' : Fin d → ℝ)
    (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r : ℝ), 0 ≤ r → IsTrianglePotential a b c S →
      IsTrianglePotential a' b' c' S' → IsTriangleNear r S S' →
        ‖triangleModelMap d S - triangleModelMap d S'‖ ≤ M * r := by
  obtain ⟨M, hM0, hM⟩ := exists_scale_smul_le (d := d)
  refine ⟨M + 1, by positivity, fun a b c a' b' c' S S' r hr hS hS' hn =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_⟩
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (puncturedMeasure ({0} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (triangleModelMap d S η) (triangleModelMap d S' η),
    coeFn_triangleModelMap hS η, coeFn_triangleModelMap hS' η, ae_mem_openStrip]
    with x h₁ h₂ h₃ hx
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_left_eq_sub, ← smul_sub, ← sub_apply, ← smul_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    ((hM (fun p => S p - S' p) _ x (openStrip_subset_triangleStrip hx)
      (hn x (openStrip_subset_triangleStrip hx))).trans (by nlinarith)) (norm_fst_le _)
    (norm_nonneg _) (by positivity))

/-- **Framings near a normal form on the triangle.** -/
theorem exists_isTriangleFraming_of_near (ha : IsGeneric a₀) (hb : IsGeneric b₀)
    (hc : IsGeneric c₀) (hS : IsTrianglePotential a₀ b₀ c₀ S₀) (hf : IsTriangleFraming f S₀) :
    ∃ r > 0, ∀ (a b c : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), IsGeneric a →
      IsGeneric b → IsGeneric c → IsTrianglePotential a b c S → IsTriangleNear r S S₀ →
        IsTriangleFraming f S := by
  obtain ⟨δ, hδ, hball⟩ := (Metric.eventually_nhds_iff
    (α := TriangleW d →L[ℝ] TriangleE d)).1 (eventually_isFraming_of_realises
    (realises_triangleModelMap ha hb hc hS) (isFredholm_triangleModelMap hS ha hb hc) hf)
  obtain ⟨M, hM, hM'⟩ := exists_norm_triangleModelMap_sub_le (d := d)
  refine ⟨δ / (2 * M), by positivity, fun a b c S ha' hb' hc' hS' hn => hball ?_
    (isFredholm_triangleModelMap hS' ha' hb' hc') _ (realises_triangleModelMap ha' hb' hc' hS')⟩
  refine (dist_eq_norm (triangleModelMap d S) (triangleModelMap d S₀)).trans_lt ?_
  refine (hM' _ _ _ _ _ _ _ _ _ (by positivity) hS' hS hn).trans_lt ?_
  rw [mul_div_assoc', mul_comm, mul_div_mul_right _ _ hM.ne']
  exact half_lt_self hδ

/-- **Constancy near a normal form on the strip.** -/
theorem sign_eq_of_isStripNear {sgn : SignFunction d} (ha : IsGeneric a) (hb : IsGeneric b)
    (hsgn : IsModelSign a b sgn)
    (hf : ∀ S, IsPotential a b S → IsStripNear r S S₀ → IsModelFraming f S)
    (hS : IsPotential a b S) (hS' : IsPotential a b S') (hn : IsStripNear r S S₀)
    (hn' : IsStripNear r S' S₀) : sgn S' f = sgn S f := by
  let γ (t : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 - t) • S p + t • S' p
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, IsPotential a b (γ t) := fun t ht =>
    convex_isPotential _ _ hS hS' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have e0 : γ 0 = S := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = S' := funext fun p => by simp only [γ]; module
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have := hsgn.eq_of_framing ha hb (S := γ) (u := 0) (v := 1) (f := f) (by rwa [hI])
    (by
      rw [hI]
      exact IsSupContinuous.combination (u := fun t : ℝ => 1 - t) (v := fun t => t)
        (S := fun _ => S) (S' := fun _ => S') (by fun_prop) (by fun_prop)
        (isSupContinuous_const _) (isSupContinuous_const _) (fun _ _ => hS.exists_bound)
        fun _ _ => hS'.exists_bound)
    (by rw [hI]; exact fun t ht => hf _ (hγ t ht) (hn.segment hn' ht))
  rwa [e0, e1] at this

/-- **Constancy near a normal form on the triangle.** -/
theorem sign_eq_of_isTriangleNear {sgn : SignFunction d} (ha : IsGeneric a) (hb : IsGeneric b)
    (hc : IsGeneric c) (hsgn : IsTriangleModelSign a b c sgn)
    (hf : ∀ S, IsTrianglePotential a b c S → IsTriangleNear r S S₀ → IsTriangleFraming f S)
    (hS : IsTrianglePotential a b c S) (hS' : IsTrianglePotential a b c S')
    (hn : IsTriangleNear r S S₀) (hn' : IsTriangleNear r S' S₀) : sgn S' f = sgn S f := by
  let γ (t : ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 - t) • S p + t • S' p
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, IsTrianglePotential a b c (γ t) := fun t ht =>
    convex_isTrianglePotential _ _ _ hS hS' (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have e0 : γ 0 = S := funext fun p => by simp only [γ]; module
  have e1 : γ 1 = S' := funext fun p => by simp only [γ]; module
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have := hsgn.eq_of_framing ha hb hc (S := γ) (u := 0) (v := 1) (f := f) (by rwa [hI])
    (isTriangleSupContinuous_segment continuousOn_id hS hS')
    (by rw [hI]; exact fun t ht => hf _ (hγ t ht) (hn.segment hn' ht))
  rwa [e0, e1] at this

end RefinedNotions
