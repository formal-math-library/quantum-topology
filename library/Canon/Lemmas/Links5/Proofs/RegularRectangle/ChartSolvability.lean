/-
Solvability of the linearised equation with free height in a chart family.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSliceRegular
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Solvability
import Canon.Lemmas.Links5.Proofs.RegularRectangle.ChartFrame
import Canon.Lemmas.Links5.Proofs.RegularRectangle.HeightColumn
import Canon.Lemmas.Links5.Proofs.RegularRectangle.HeightEnds
import Canon.Lemmas.Published5.RegularRectangle.Independence

/-!
# Free height in a chart family

At a holomorphic rectangle in a chart family the derivative of the equation between Banach spaces,
in the height and the section, is onto exactly when the linearised equation with free height is onto
between smooth decaying fields.

## Main results

* `Links5.isRegularRectangle_iff_surjective`: the comparison.
-/

open Set Metric Filter MeasureTheory HeegaardFloer
open FloerAnalysis hiding rectangleStrip triangleStrip
open FloerAnalysis.Punctured (puncturedMap IsPuncturedCoeff PuncturedSections rep scale)
open FarFloer.ContactIndependence FarFloer.Signs
open Published5 (rectangleStrip)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Links5

section Section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {ρ R' : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : PuncturedSections d hC p}

/-- The linearised equation in the section is the operator of the two fields. -/
theorem fderiv_puncturedMap_ae (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) univ ρ R'
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hξ : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r) (hf : ContDiffOn ℝ ∞ (rep ξ) (rectangleStrip h))
    (η : PuncturedSections d hC p) :
    ∀ᵐ x ∂puncturedMeasure ({0, h} : Finset ℝ),
      (fderiv ℝ (puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)) (0, ξ)).comp
            (ContinuousLinearMap.inr ℝ _ (PuncturedSections d hC p)) η x =
        ((η : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) x).2.1 +
          frameStructure (triangleRep Φ K (rep ξ)) K x
            ((η : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) x).2.2 +
          scale ({0, h} : Finset ℝ) x • (triangleRep Φ K (rep ξ)).potential x
            ((η : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) x).1 := by
  have hz : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ Punctured.puncturedDomain univ ρ :=
    ⟨mem_univ _, hξ⟩
  have hsm : ContDiffOn ℝ 1 (rep ξ) openStrip :=
    (hf.mono fun q hq => Published5.mem_rectangleStrip_of_mem_interior hq).of_le
      (by exact_mod_cast le_top)
  have hζ : (fun q => ((ξ : Lp (TR.Jet d) p (puncturedMeasure ({0, h} : Finset ℝ))) q).2.2)
      =ᵐ[puncturedMeasure ({0, h} : Finset ℝ)] fun q => scale ({0, h} : Finset ℝ) q •
        fderiv ℝ (rep ξ) q (0, 1) :=
    (Punctured.jet_ae_eq_fderiv ξ hsm).mono fun q hq => by simp [hq]
  filter_upwards [Punctured.fderiv_puncturedMap_slice_ae hp hp' hab hz hζ η,
    ae_mem_openStrip_punctured _]
    with q hq hqo
  rw [hq, frameStructure_triangleRep, potential_triangleRep]
  simp only [Punctured.linLead, Punctured.linZero, Transverse.chartPotential, triangleLead,
    triangleZero, trianglePoint, ← Orientation.stripPoint_eq_stripMap,
    fderivWithin_of_mem_nhds (strip_mem_nhds hqo), map_smul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_add]

end Section

section Height

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {J : RectangleFields S d} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ} {Ta Tb Tc Td : Set (SymmetricProductSpace S d)}
  {x y z v : SymmetricProductSpace S d} {h : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R R' : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {hC : IsSpaced ({0, h} : Finset ℝ)} {ξ : PuncturedSections d hC p}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {U : Set (EuclideanSpace ℝ (Fin 0) × ℝ)}

/-- The weight of the band is a cut-off of the height. -/
theorem isVertexCutoff_bandWeight (hh : 0 < h) :
    Published5.IsVertexCutoff h (rectangleBandWeight h) := by
  refine ⟨contDiff_bandWeight, hasCompactSupport_bandWeight hh, ?_, ?_⟩
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < h / 4 by positivity)] with t ht using
      bandWeight_eq_zero hh (Or.inl (mem_Iio.1 ht).le)
  · filter_upwards [Ioo_mem_nhds (show h / 2 < h by linarith) (show h < 2 * h by linarith)]
      with t ht using bandWeight_eq_one hh ⟨ht.1.le, ht.2.le⟩

/-- **Regularity in a chart family.**  A holomorphic rectangle is regular exactly when the
derivative of the equation in the height and the section is onto at its section. -/
theorem isRegularRectangle_iff_surjective (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : IsMovedRectangleFamily V g P σ J) (hP : ∀ k, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (P k))
    (hc : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V₀ W₀ ρ R) (hU : (0, 0) ∈ U)
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R'
      (rectangleLead h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      (rectangleZero h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J))
    (hu : IsHolomorphicRectangle Ta Tb Tc Td h (fun z => J (h, z)) (diskExtension u))
    (hξ : IsRectangleSection h Φ ρ (rep ξ) u) (hf : rep ξ ∈ Published5.rectangleSections d h)
    (hF : ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0, 0), ξ)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
        (PuncturedSections d hC p))).IsFredholm)
    {φ : Published5.RectangleClass Ta Tb Tc Td x y z v}
    (hφ : (h, u) ∈ Published5.rectangleModuli 𝓘(ℝ, Fin d → ℂ) (fun h z => J (h, z)) φ) :
    Published5.IsRegularRectangle (fun h z => J (h, z)) φ h u ↔
      Function.Surjective (fderiv ℝ (rectangleEquation h Φ
        fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ)) := by
  have hh := hc.height_pos
  have hab' : IsPuncturedCoeff ({0, h} : Finset ℝ) univ ρ R'
      (triangleLead Φ fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (h, z))
      (triangleZero Φ fun (_ : EuclideanSpace ℝ (Fin 0)) z => J (h, z)) := by
    have e : (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 0)) ℝ) ⁻¹' U = univ :=
      eq_univ_of_forall fun c => by rw [Subsingleton.elim c 0]; exact hU
    have hco := hab.comp_parameter (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 0)) ℝ)
    rw [e] at hco
    simpa only [ContinuousLinearMap.inl_apply, rectangleLead_zero, rectangleZero_zero] using hco
  have hr : ∃ r < ρ, ∀ q, ‖rep ξ q‖ ≤ r := exists_norm_rep_le hξ.1
  have hsmall : ∀ q ∈ rectangleStrip h, ‖rep ξ q‖ < ρ := fun q _ =>
    let ⟨r, hr, hle⟩ := hr; (hle q).trans_lt hr
  have hK : SettlesAtEnds (fun z => J (h, z)) h := settlesAt_of_moved hJ hP hh
  have hfield := isStripField_triangleRep hc hf hsmall hab' hu hξ.2 hK
  have hJh : ∀ z ∈ ball (0 : ℂ) 1, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => J (h, z) :=
    fun z hz => (hJ.nearlySymmetric (h, z) ⟨hh, ball_subset_closedBall hz,
      disjoint_left.1 (disjoint_ball_rectangleCorners h) hz⟩).1
  have hframe := isRectangleFrame_triangleRep hc hf hsmall hab' hu hξ.2 hK hJh
  have hχ := isVertexCutoff_bandWeight hh
  have hg := mem_rectangleTargets_iff.1 (heightDerivative_mem_rectangleTargets hJ hP hh hframe hχ)
  have hz : (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ) ∈ Punctured.puncturedDomain U ρ :=
    ⟨hU, hr⟩
  have hd := (contDiffAt_rectangleEquation hp hp' hab hz).differentiableAt (by simp)
  have hL := fderiv_rectangleEquation_section hd
  have key := forall_exists_fieldOperator_iff (by simp) hfield (isStripScale_rectangleScale hh) hp
    hp' hF (fun η => hL ▸ fderiv_puncturedMap_ae hp hp' hab' hr hf.1.2.1 η) hg
  have hcol : fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ)
      ((0, 1), 0) = stripClass ({0, h} : Finset ℝ) (rectangleScale h) p 0
        (Published5.heightDerivative (triangleRep Φ (fun z => J (h, z)) (rep ξ))
          (fun h z => J (h, z)) h (rectangleBandWeight h)) := by
    refine Lp.ext ?_
    filter_upwards [fderiv_rectangleEquation_height hh hp hp' hc.isOpen_source hc.contMDiffOn
      hc.subset_source (isSmoothOverRectangles_of_moved hJ) hab hU hr hf.1.2.1
      fun q hq => chartEquation_interior hc hf.1.2.1 hsmall hu hξ.2 hq,
      (eventually_stripClass (p := p) hC (by simp) (isStripScale_rectangleScale hh) hp'
        hg).1.self_of_nhdsWithin (mem_Ici.2 le_rfl)] with q h₁ h₂
    rw [h₁, h₂, rectangleScale, zero_mul, Real.exp_zero, one_mul,
      show q - (0, h) = Punctured.moveTime h q from Prod.ext (sub_zero _) rfl]
  have hD : ∀ (r : EuclideanSpace ℝ (Fin 0)) (c : ℝ) (η : PuncturedSections d hC p),
      fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ)
        ((r, c), η) = ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, 0), ξ)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
            (PuncturedSections d hC p))) η + c • stripClass ({0, h} : Finset ℝ) (rectangleScale h)
              p 0 (Published5.heightDerivative (triangleRep Φ (fun z => J (h, z)) (rep ξ))
                (fun h z => J (h, z)) h (rectangleBandWeight h)) := fun r c η => by
    rw [← hcol, ← map_smul, Subsingleton.elim r 0]
    refine Eq.trans ?_ (map_add (fderiv ℝ (rectangleEquation h Φ
      fun _ : EuclideanSpace ℝ (Fin 0) => J) ((0, 0), ξ)) ((0, 0), η) _)
    simp
  refine Iff.trans (b := Published5.IsOntoWithHeight (triangleRep Φ (fun z => J (h, z)) (rep ξ))
    (fun h z => J (h, z)) h (rectangleBandWeight h))
    ⟨fun H => ?_, fun H => ⟨hφ, _, _, hframe, hχ, H⟩⟩
    ((Iff.trans ?_ key).trans ⟨fun hs y => ?_, fun hs y => ?_⟩)
  · exact ((Published5.isRegularRectangle_iff_forall (isSmoothOverRectangles_of_moved hJ)
      (Ioi_mem_nhds hh) fun z hz => (hJh z hz).1 0 (left_mem_Icc.2 zero_le_one)).1 H).2.2 _ _
        hframe hχ
  · simp only [Published5.IsOntoWithHeight, mem_rectangleTargets_iff, mem_rectangleSections_iff]
    exact forall₂_congr fun f _ => exists₂_congr fun c η => and_congr_right fun _ =>
      Iff.of_eq (congrArg (· + c • _ = f) (rectangleOperator_eq _ _ h η))
  · obtain ⟨c, η, hy⟩ := hs y
    exact ⟨((0, c), η), (hD 0 c η).trans hy⟩
  · obtain ⟨⟨⟨r, c⟩, η⟩, rfl⟩ := hs y
    exact ⟨c, η, (hD r c η).symm⟩

end Height

end Links5

end
