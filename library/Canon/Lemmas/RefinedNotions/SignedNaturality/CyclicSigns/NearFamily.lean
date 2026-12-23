/-
Settled families with near coefficients along a section have near operators there.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Family.EndBounds
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.NearFields
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.PiecePath

/-!
# Operators of near families

Let two settled families over the triangle have near coefficients along one section of a chart
family.  In a gauge along the section their structures and terms are near, and so are the fields
along the scalings.

## Main definitions

* `RefinedNotions.AreNearAlong`: families with near coefficients along a section.

## Main results

* `RefinedNotions.norm_sub_le_of_isLeadMap`: maps with near fields.
* `RefinedNotions.exists_fields_near`: the structures and the terms in a gauge.
* `RefinedNotions.exists_scalings_near`: the fields along the scalings.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter MeasureTheory SingularInstanton HeegaardFloer
open FloerAnalysis hiding triangleStrip openStrip_subset_triangleStrip
open FloerAnalysis.Orientation hiding frameStructure
open FloerAnalysis.Punctured (scale)
open FarFloer.Signs hiding scaledFamily
open FarFloer.ContactIndependence (triangleStrip frameStructure IsOverTriangle triangleSections)
open FloerTheory.RectangleSigns

noncomputable section

namespace RefinedNotions

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Inside the strip the coefficients of the two families, read in the chart family `Φ` along the
section `f`, and their derivatives in the fibre differ by at most `δ`, the terms of order zero
against the scale. -/
def AreNearAlong (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (f : ℝ × ℝ → Fin d → ℂ)
    (K₀ K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (δ : ℝ) : Prop :=
  ∀ p ∈ interior strip,
    ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, f p) -
      triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K₀) p (0, f p)‖ ≤ δ ∧
    ‖fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w)) (f p) -
      fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K₀) p (0, w))
        (f p)‖ ≤ δ ∧
    scale {0} p *
      ‖fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w)) (f p) -
        fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K₀) p (0, w))
          (f p)‖ ≤ δ

/-- The distance of two maps given by fields is at most twice that of the fields. -/
theorem norm_sub_le_of_isLeadMap {A A' B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {L L' : TriangleW d →L[ℝ] TriangleE d} (hL : IsLeadMap A B L) (hL' : IsLeadMap A' B' L') {ε : ℝ}
    (hε : 0 ≤ ε) (hd : ∀ p ∈ interior strip,
      ‖A' p - A p‖ ≤ ε ∧ scale {0} p * ‖B' p - B p‖ ≤ ε) : ‖L' - L‖ ≤ 2 * ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun η => ?_
  refine Lp.norm_le_mul_norm_of_ae_le_mul (g := (η :
    Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ)))) ?_
  rw [sub_apply]
  filter_upwards [Lp.coeFn_sub (L' η) (L η), hL' η, hL η,
    Punctured.ae_mem_interior ({0} : Finset ℝ)] with p h₁ h₂ h₃ hp
  rw [h₁, Pi.sub_apply, h₂, h₃, add_sub_add_comm, add_sub_add_left_eq_sub, ← smul_sub,
    ← sub_apply, ← sub_apply]
  set j := ((η : Lp (TR.Jet d) 4 (puncturedMeasure ({0} : Finset ℝ))) p)
  have hj₁ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hs := (Punctured.scale_spec ({0} : Finset ℝ) p).1
  refine (norm_add_le _ _).trans ((add_le_add (b := ε * ‖j‖) (d := ε * ‖j‖) ?_ ?_).trans_eq
    (by ring))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hd p hp).1 hj₂ (norm_nonneg _) hε)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (hd p hp).2 hj₁ (norm_nonneg _) hε

/-- A good section has a bounded derivative against the scale. -/
theorem exists_scale_fderiv_le {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ triangleSections d) :
    ∃ L, ∀ p ∈ interior strip, scale {0} p * ‖fderiv ℝ f p‖ ≤ L := by
  obtain ⟨-, hs, he, hc⟩ := mem_triangleTargets_iff.1 hf.1
  let m := ContinuousLinearMap.mul ℝ (Fin d → ℂ)
  obtain ⟨-, ⟨B, hB⟩, -⟩ := isScaledGauge_of_endLimits (H := fun p => m (f p))
    (m.contDiff.comp_contDiffOn hs) (fun σ => ⟨_, (he σ).comp_contDiff m.contDiff⟩)
    ⟨_, hc.comp_contDiff m.contDiff⟩ fun p hp hpe w hw i => by
      have hr : f p ∈ realVectors d := by
        obtain ⟨s, t⟩ := p
        rcases hpe with rfl | rfl
        exacts [(hf.2 t).1, (hf.2 t).2]
      simp [m, Complex.mul_im, hr i, hw i]
  refine ⟨B * ‖(1 : Fin d → ℂ)‖, fun p hp => ?_⟩
  rw [Punctured.interior_strip_eq_openStrip] at hp
  have hd : DifferentiableAt ℝ f p := (hs.contDiffAt (mem_of_superset (isOpen_openStrip.mem_nhds
    hp) openStrip_subset_triangleStrip)).differentiableAt (by simp)
  have e : fderiv ℝ f p = (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (1 : Fin d → ℂ)).comp
      (fderiv ℝ (fun p => m (f p)) p) := by
    rw [show (fun p => m (f p)) = m ∘ f from rfl, (m.hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun w => (mul_one _).symm
  rw [e, mul_comm B]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (Punctured.scale_spec ({0} : Finset ℝ) p).1.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A =>
    (A.le_opNorm _).trans_eq (mul_comm _ _)) (hB p hp).2 (mul_nonneg
      (Punctured.scale_spec ({0} : Finset ℝ) p).1.le (norm_nonneg _)) (norm_nonneg _)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {f : ℝ × ℝ → Fin d → ℂ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hK₀ : IsSettledTriangleFamily Tα Tβ Tγ K₀) (hr₀ : IsOverTriangle (triangleRep Φ K₀ f) K₀ ψ)
  (hG : IsTriangleGauge F (scaledTriangleRep (triangleRep Φ K₀ f) K₀ 0) x y v k G)
  {L : ℝ} (hL : ∀ p ∈ interior strip, scale {0} p * ‖fderiv ℝ f p‖ ≤ L)
include hK₀ hr₀ hG hL

/-- **The structures and the terms in a gauge** of near families are near. -/
theorem exists_fields_near {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ K, AreNearAlong Φ f K₀ K δ → ∀ p ∈ interior strip,
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖pieceFamily (triangleRep Φ K f) K G (τ, p) -
        pieceFamily (triangleRep Φ K₀ f) K₀ G (τ, p)‖ ≤ ε) ∧
      scale {0} p * ‖pieceTerm (triangleRep Φ K f) K G p -
        pieceTerm (triangleRep Φ K₀ f) K₀ G p‖ ≤ ε := by
  obtain ⟨hg, hg'⟩ := hG.isScaledGauge (hK₀.isOverTriangle_scaled hr₀ (left_mem_Icc.2 zero_le_one))
    (isComplexFamily_scaledFamily_zero K₀)
  obtain ⟨A, hA⟩ := hg.bounded
  obtain ⟨I, hI⟩ := hg'.bounded
  obtain ⟨η, hη, hmod⟩ := exists_scaleToI_modulus hK₀ hr₀ hG hε
  set CG := max A 0
  set CI := max I 0
  set CL := max L 0
  set δ := min (η / (2 * (CI * CG + 1))) (ε / (CI * (CL + 2) * CG + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun K hK p hp => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hK p hp
  have hpo : p ∈ openStrip := Punctured.interior_strip_eq_openStrip ▸ hp
  have hpt : p ∈ triangleStrip := openStrip_subset_triangleStrip hpo
  have hps : strip ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have g₁ : ‖G p‖ ≤ CG := (hA p hpo).1.trans (le_max_left _ _)
  have g₂ : scale {0} p * ‖fderiv ℝ G p‖ ≤ CG := (hA p hpo).2.trans (le_max_left _ _)
  have g₃ : ‖Ring.inverse (G p)‖ ≤ CI := (hI p hpo).1.trans (le_max_left _ _)
  have g₄ : scale {0} p * ‖fderiv ℝ f p‖ ≤ CL := (hL p hp).trans (le_max_left _ _)
  have hσ := (Punctured.scale_spec ({0} : Finset ℝ) p).1.le
  refine ⟨fun τ hτ => ?_, ?_⟩
  · rw [show pieceFamily (triangleRep Φ K f) K G (τ, p) = Scaling.scaleToI τ
      (triangleGaugedLead (frameStructure (triangleRep Φ K f) K) G p) from if_pos hpt]
    refine hmod p hp _ ?_ τ hτ
    simp only [triangleGaugedLead, frameStructure_triangleRep]
    rw [← sub_mul, ← mul_sub]
    calc ‖_‖ ≤ CI * δ * CG := (norm_mul_le _ _).trans (mul_le_mul
          ((norm_mul_le _ _).trans (mul_le_mul g₃ h₁ (norm_nonneg _) (le_max_right _ _))) g₁
          (norm_nonneg _) (by positivity))
      _ ≤ (CI * CG + 1) * (η / (2 * (CI * CG + 1))) := by
          rw [mul_right_comm]
          exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_left _ _) hδ.le
            (by positivity)
      _ = η / 2 := by
          have hne : CI * CG + 1 ≠ 0 := by positivity
          field_simp
      _ < η := half_lt_self hη
  · have hu : ‖((0 : ℝ), (1 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    have hpot : ∀ K, (triangleRep Φ K f).potential p =
        (ContinuousLinearMap.apply ℝ (Fin d → ℂ) (fderiv ℝ f p (0, 1))).comp
            (fderiv ℝ (fun w => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w))
              (f p)) +
          fderiv ℝ (fun w => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) p (0, w))
            (f p) := fun K => ContinuousLinearMap.ext fun η => by
      rw [potential_triangleRep_apply, fderivWithin_of_mem_nhds hps]
      rfl
    simp only [pieceTerm, triangleGaugedTerm, frameStructure_triangleRep, hpot,
      fderivWithin_of_mem_nhds hps]
    refine (mul_norm_frameExpr_sub_le hσ g₃ g₁
      ((mul_le_mul_of_nonneg_left (((fderiv ℝ G p).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hu)) hσ).trans g₂)
      ((mul_le_mul_of_nonneg_left (((fderiv ℝ f p).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hu)) hσ).trans g₄) h₁ h₂ h₃).trans ?_
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [show 0 ≤ CI * (CL + 2) * CG by positivity]

/-- **The fields along the scalings** of near families are near. -/
theorem exists_scalings_near {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ K, AreNearAlong Φ f K₀ K δ → ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ interior strip,
      ‖pieceFamily (triangleRep Φ K f) K G (τ, p) -
        pieceFamily (triangleRep Φ K₀ f) K₀ G (τ, p)‖ ≤ ε ∧
      scale {0} p * ‖pieceSquare (triangleRep Φ K f) K G (τ, 0) p -
        pieceSquare (triangleRep Φ K₀ f) K₀ G (τ, 0) p‖ ≤ ε := by
  have hP := isFramedStrip_piece hK₀ hr₀ hG
  obtain ⟨M₁, hM₁⟩ := exists_bound_family hP isSpaced_zero
  obtain ⟨M₂, -, hM₂⟩ := exists_scale_term_le hP isSpaced_zero
  set M := max |M₁| |M₂| + 1
  have hM : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ interior strip,
      ‖pieceFamily (triangleRep Φ K₀ f) K₀ G (τ, p)‖ ≤ M - 1 := fun τ hτ p hp => by
    simp only [M, add_sub_cancel_right]
    exact (hM₁ τ hτ p (Punctured.interior_strip_subset hp)).trans
      ((le_abs_self _).trans (le_max_left _ _))
  set C := 6 * (1 + M) ^ 2 with hC
  have hC1 : 1 ≤ C := by
    have : 1 ≤ M := le_add_of_nonneg_left (by positivity)
    nlinarith
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨δ, hδ, hnear⟩ := exists_fields_near hK₀ hr₀ hG hL
    (show 0 < min 1 (ε / C) by positivity)
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨δ, hδ, fun K hd τ hτ p hp => ?_⟩
  obtain ⟨ha, hb⟩ := hnear K hd p hp
  have hm : ∀ σ ∈ Icc (0 : ℝ) 1, ‖pieceFamily (triangleRep Φ K f) K G (σ, p)‖ ≤ M :=
    fun σ hσ => by
      have := norm_le_norm_add_norm_sub' (pieceFamily (triangleRep Φ K f) K G (σ, p))
        (pieceFamily (triangleRep Φ K₀ f) K₀ G (σ, p))
      linarith [hM σ hσ p hp, (ha σ hσ).trans (min_le_left _ _)]
  refine ⟨(ha τ hτ).trans ((min_le_right _ _).trans (div_le_self hε.le hC1)), ?_⟩
  rw [pieceSquare_zero, pieceSquare_zero]
  refine (scale_norm_scaledTerm_sub_le isSpaced_zero (M := M)
    (Punctured.interior_strip_subset hp) (Punctured.scale_spec ({0} : Finset ℝ) p).1.le
    ⟨(hM τ hτ p hp).trans (by linarith), (hM 1 h1 p hp).trans (by linarith)⟩
    ⟨hm τ hτ, hm 1 h1⟩ ((hM₂ p hp).trans ?_) ⟨ha τ hτ, ha 1 h1⟩ hb).trans ?_
  · exact ((le_abs_self _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  · calc _ = C * min 1 (ε / C) := by
          simp only [Finset.card_singleton, Nat.cast_one, hC]
          ring
      _ ≤ C * (ε / C) := by gcongr; exact min_le_right _ _
      _ = ε := by field_simp

end RefinedNotions

end
