import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspLattice
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameForms

/-!
# The energy of a one-form in a cusp

A box in the horoball of a cusp meets each orbit boundedly often, so an equivariant one-form that
is square integrable on a fundamental domain has finite energy there. In the frame of the cusp
this bounds the weighted square integral of the lower-left coordinate along the meridian.

## Main results

* `Canon.EquivariantForm.normSq_chartMap`
* `Canon.IsCuspData.lintegral_frameAdjoint_two_lt_top`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped MatrixGroups ENNReal

namespace Canon

open UpperHalfSpace3 EquivariantForm

namespace EquivariantForm

/-- A one-form on a multiple of a frame vector, read at the base point. -/
theorem frameForm_one_apply (α : Form 1) (v u : Space) :
    frameForm α v ![u] = v 2 • toFibre v (α v ![u]) := by
  rw [frameForm_apply, pow_one]

/-- The squared norm of a one-form is the sum over the frame of its squared values. -/
theorem normSq_one_eq_sum (α : Form 1) (v : Space) :
    normSq α v = ∑ a : Fin 3, ‖frameForm α v ![EuclideanSpace.single a 1]‖ ^ 2 := by
  rw [normSq_one, PiLp.norm_sq_eq_of_L2]
  rfl

/-- The value on a frame vector of length one is bounded by the norm. -/
theorem norm_frameForm_sq_le (α : Form 1) (v : Space) {u : Space} (hu : ‖u‖ = 1) :
    ‖frameForm α v ![u]‖ ^ 2 ≤ 3 * normSq α v := by
  have hexp : u = ∑ a : Fin 3, u a • EuclideanSpace.single a (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  have hlin : frameForm α v ![u] =
      ∑ a : Fin 3, u a • frameForm α v ![EuclideanSpace.single a 1] := by
    have h : ∀ w : Space, ![w] = Function.update (0 : Fin 1 → Space) 0 w := fun w => by
      funext j
      fin_cases j
      simp
    simp only [h]
    conv_lhs => rw [hexp]
    exact ((frameForm α v).toAlternatingMap.toMultilinearMap.map_update_sum Finset.univ 0
      (fun a => u a • EuclideanSpace.single a (1 : ℝ)) 0).trans
        (Finset.sum_congr rfl fun a _ => (frameForm α v).map_update_smul 0 0 (u a) _)
  have hle : ‖frameForm α v ![u]‖ ≤ ∑ a : Fin 3, ‖frameForm α v ![EuclideanSpace.single a 1]‖ := by
    rw [hlin]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    exact (PiLp.norm_apply_le u a).trans hu.le
  rw [normSq_one_eq_sum]
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 3)))
    (f := fun a => ‖frameForm α v ![EuclideanSpace.single a 1]‖)

/-- The norm of an equivariant one-form is invariant. -/
theorem normSq_chartMap {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {α : Form 1}
    (hα : IsEquivariant Γ α) (γ : Γ) {v : Space} (hv : v ∈ upperHalf) :
    normSq α (chartMap γ.1 v) = normSq α v := by
  rw [normSq_one, normSq_one, (isEquivariant_iff_isInvariantField_oneField α).1 hα γ v hv,
    isTransport_oneTransport.norm_map γ v hv]

/-- The squared norm of a measurable one-form is measurable. -/
theorem aemeasurable_normSq {α : Form 1}
    (hα : ∀ u : Fin 1 → Space, AEStronglyMeasurable (fun v => α v u) (volume.restrict upperHalf)) :
    AEMeasurable (fun v => ENNReal.ofReal (normSq α v)) halfMeasure := by
  refine AEMeasurable.mono_ac ?_ (withDensity_absolutelyContinuous _ _)
  refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
  rw [show normSq α = fun v => ∑ a : Fin 3, ‖frameForm α v ![EuclideanSpace.single a 1]‖ ^ 2
    from funext (normSq_one_eq_sum α)]
  refine Finset.aemeasurable_fun_sum _ fun a _ => ?_
  refine AEMeasurable.pow_const (AEStronglyMeasurable.aemeasurable
    (AEStronglyMeasurable.norm ?_)) 2
  simp only [frameForm_one_apply]
  have ht : AEStronglyMeasurable (fun v : Space => v 2) (volume.restrict upperHalf) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.aestronglyMeasurable
  refine ht.smul ?_
  have hexp : ∀ v (X : Sl2), toFibre v X = ∑ k : Fin 3, ((X k).re •
      toFibre v (EuclideanSpace.single k (1 : ℂ)) +
        (X k).im • toFibre v (EuclideanSpace.single k Complex.I)) := fun v X => by
    simp only [← map_smul, ← map_add, ← map_sum]
    congr 1
    refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [Fin.sum_univ_three, Complex.real_smul]
  rw [show (fun v => toFibre v (α v ![EuclideanSpace.single a 1])) = _ from
    funext fun v => hexp v _]
  have hm : ∀ (L : Sl2 →L[ℝ] ℝ) (X : Sl2),
      AEStronglyMeasurable (fun v => L (α v ![EuclideanSpace.single a 1]) • toFibre v X)
        (volume.restrict upperHalf) := fun L X =>
    (L.continuous.comp_aestronglyMeasurable (hα _)).smul
      ((contDiffOn_toFibre.continuousOn.clm_apply (continuousOn_const (c := X))).aestronglyMeasurable
        isOpen_upperHalf.measurableSet)
  refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
  exact (hm (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ)) _).add
    (hm (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ)) _)

end EquivariantForm

namespace IsCuspData

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)}
  {h : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ}

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- A box in a horoball meets each orbit boundedly often. -/
theorem exists_card_frame_mem_le (i : ι) (R : ℝ) :
    ∃ N : ℕ, ∀ p : UpperHalfSpace3, ∃ s : Finset Γ, s.card ≤ N ∧ ∀ γ : Γ,
      ‖((g i)⁻¹ • γ • p).base‖ ≤ R → h i ≤ ((g i)⁻¹ • γ • p).height → γ ∈ s := by
  classical
  have hfin : {x : ℤ × ℤ | ‖(x.2 : ℂ) * τ i + x.1 * 1‖ ≤ 2 * R}.Finite := by
    have him := abs_pos.2 (hD.tau_im_ne_zero i)
    set M₂ : ℤ := ⌈2 * R / |(τ i).im|⌉
    set M₁ : ℤ := ⌈2 * R + (M₂ : ℝ) * |(τ i).re|⌉
    refine ((finite_Icc (-M₁) M₁).prod (finite_Icc (-M₂) M₂)).subset fun x hx => ?_
    have h2 : |(x.2 : ℝ)| ≤ (M₂ : ℝ) := by
      refine le_trans ?_ (Int.le_ceil _)
      rw [le_div_iff₀ him]
      have := (Complex.abs_im_le_norm _).trans hx
      simpa [abs_mul] using this
    have h1 : |(x.1 : ℝ)| ≤ (M₁ : ℝ) := by
      refine le_trans ?_ (Int.le_ceil _)
      have := (Complex.abs_re_le_norm _).trans hx
      simp at this
      calc |(x.1 : ℝ)| = |((x.2 : ℝ) * (τ i).re + x.1) - (x.2 : ℝ) * (τ i).re| := by
            rw [add_sub_cancel_left]
        _ ≤ |(x.2 : ℝ) * (τ i).re + x.1| + |(x.2 : ℝ) * (τ i).re| := abs_sub _ _
        _ ≤ 2 * R + M₂ * |(τ i).re| := by
            refine add_le_add this ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    rw [abs_le] at h1 h2
    exact ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
      ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩
  refine ⟨hfin.toFinset.card, fun p => ?_⟩
  by_cases hp : ∃ δ : Γ, ‖((g i)⁻¹ • δ • p).base‖ ≤ R ∧ h i ≤ ((g i)⁻¹ • δ • p).height
  · obtain ⟨δ, hδ, hδh⟩ := hp
    refine ⟨hfin.toFinset.image fun x => m i ^ x.1 * l i ^ x.2 * δ, Finset.card_image_le,
      fun γ hγ hγh => ?_⟩
    obtain ⟨-, a, b, hab⟩ := hD.eq_of_height_le i i (γ * δ⁻¹) (δ • p) hδh
      (by rwa [mul_smul, inv_smul_smul])
    refine Finset.mem_image.2 ⟨(a, b), hfin.mem_toFinset.2 ?_, by
      rw [← hab, inv_mul_cancel_right]⟩
    have hb := hD.lattice_smul i a b (δ • p)
    rw [← hab, mul_smul, inv_smul_smul] at hb
    rw [hb, translationMatrix_smul_base] at hγ
    show ‖(b : ℂ) * τ i + a * 1‖ ≤ 2 * R
    set z := ((g i)⁻¹ • δ • p).base
    calc ‖(b : ℂ) * τ i + a * 1‖ = ‖(z + (b * τ i + a * 1)) - z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖z + (b * τ i + a * 1)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  · exact ⟨∅, Nat.zero_le _, fun γ h1 h2 => absurd ⟨γ, h1, h2⟩ hp⟩

/-- **The energy in a cusp is finite**: over a box in the horoball, in the frame of the cusp,
the height times the square of the lower-left coordinate along the meridian is integrable. -/
theorem lintegral_frameAdjoint_two_lt_top {α : Form 1} (hα : IsSquareIntegrable Γ α) (i : ι)
    (R : ℝ) :
    ∫⁻ w in {w : Space | ‖horizontal w‖ ≤ R ∧ h i ≤ w 2},
      ENNReal.ofReal (w 2 * ‖Sl2.frameAdjoint (g i) (α (chartMap (toIsometryEquiv (g i)) w)
        ![fderiv ℝ (chartMap (toIsometryEquiv (g i))) w (EuclideanSpace.single 0 1)]) 2‖ ^ 2) <
          ⊤ := by
  classical
  have := hD.properlyDiscontinuous
  obtain ⟨Ω, hΩ, hfin⟩ := hα.exists_lintegral_lt_top
  obtain ⟨N, hN⟩ := hD.exists_card_frame_mem_le i R
  set T := toIsometryEquiv (g i)
  set B : Set Space := {w | ‖horizontal w‖ ≤ R ∧ h i ≤ w 2}
  have hBm : MeasurableSet B :=
    (measurableSet_le horizontal.continuous.norm.measurable measurable_const).inter
      (measurableSet_le measurable_const
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)
  have hBu : B ⊆ upperHalf := fun w hw => lt_of_lt_of_le (hD.height_pos i) hw.2
  -- the box, carried to the cusp
  set B' : Set Space := {v | v ∈ upperHalf ∧ chartMap T⁻¹ v ∈ B}
  set f : Space → ℝ≥0∞ := B'.indicator fun v => ENNReal.ofReal (normSq α v)
  have hB'm : MeasurableSet B' := by
    have hc : ContinuousOn (chartMap T⁻¹) upperHalf := (contDiffOn_chartMap _).continuousOn
    have hB'eq : B' = Subtype.val '' ((upperHalf.domRestrict (chartMap T⁻¹)) ⁻¹' B) := by
      ext v
      exact ⟨fun hv => ⟨⟨v, hv.1⟩, hv.2, rfl⟩, fun ⟨w, hw, hwv⟩ => hwv ▸ ⟨w.2, hw⟩⟩
    rw [hB'eq]
    exact (MeasurableEmbedding.subtype_coe isOpen_upperHalf.measurableSet).measurableSet_image'
      (hc.domRestrict.measurable hBm)
  have hf : AEMeasurable f halfMeasure :=
    (aemeasurable_normSq hα.aestronglyMeasurable).indicator hB'm
  have hbound : ∫⁻ v, f v ∂halfMeasure ≤
      ∫⁻ p in Ω, (N : ℝ≥0∞) * ENNReal.ofReal (normSq α p.toEuclidean) ∂hyperbolicMeasure := by
    rw [lintegral_eq_setLIntegral_tsum hΩ hf]
    refine lintegral_mono fun p => ?_
    obtain ⟨s, hs, hmem⟩ := hN p
    rw [tsum_eq_sum (s := s) fun γ hγ => ?_]
    · refine (Finset.sum_le_card_nsmul s _ (ENNReal.ofReal (normSq α p.toEuclidean))
        fun γ _ => ?_).trans ?_
      · refine (indicator_le_self' (fun _ _ => zero_le) _).trans ?_
        exact (congrArg ENNReal.ofReal
          (normSq_chartMap hα.isEquivariant γ (toEuclidean_mem_upperHalf p))).le
      · rw [nsmul_eq_mul]
        gcongr
    · refine indicator_of_notMem (fun hmB => hγ ?_) _
      have hw := hmB.2
      rw [chartMap_toEuclidean, chartMap_toEuclidean] at hw
      have hp : T⁻¹ (γ.1 p) = (g i)⁻¹ • γ • p := by
        rw [← map_inv]
        rfl
      rw [hp] at hw
      refine hmem γ ?_ hw.2
      have hz : horizontal ((g i)⁻¹ • γ • p).toEuclidean = ((g i)⁻¹ • γ • p).base := by
        apply Complex.ext <;> simp [horizontal, UpperHalfSpace3.toEuclidean]
      rw [← hz]
      exact hw.1
  have hlt : ∫⁻ v, f v ∂halfMeasure < ⊤ := by
    refine hbound.trans_lt ?_
    rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N)]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) hfin
  rw [← lintegral_chartMap T f] at hlt
  have hpt : ∀ w ∈ B, ENNReal.ofReal (w 2 * ‖Sl2.frameAdjoint (g i) (α (chartMap T w)
      ![fderiv ℝ (chartMap T) w (EuclideanSpace.single 0 1)]) 2‖ ^ 2) ≤
        3 * (ENNReal.ofReal (w 2 ^ 3)⁻¹ * f (chartMap T w)) := by
    intro w hw
    have hwu : w ∈ upperHalf := hBu hw
    have hw2 : 0 < w 2 := hwu
    have hv : chartMap T w ∈ B' := ⟨mapsTo_chartMap T hwu, by
      rwa [← chartMap_mul, inv_mul_cancel, chartMap_one hwu]⟩
    rw [show f (chartMap T w) = ENNReal.ofReal (normSq α (chartMap T w)) from indicator_of_mem hv _]
    set X := α (chartMap T w) ![fderiv ℝ (chartMap T) w (EuclideanSpace.single 0 1)]
    set e := frameRotation T w (EuclideanSpace.single 0 1)
    have he : ‖e‖ = 1 := by
      rw [norm_frameRotation T hwu]
      simp
    have h1 : frameForm α (chartMap T w) ![e] =
        fibreTransport T w (w 2 • toFibre w (Sl2.frameAdjoint (g i) X)) := by
      rw [map_smul, fibreTransport_toFibre, Sl2.adjoint_frameAdjoint, frameForm_one_apply]
      simp only [e, frameRotation, smul_apply]
      have hne : chartMap T w 2 ≠ 0 := ne_of_gt (mapsTo_chartMap T hwu)
      have hs : ∀ (s : ℝ) (u : Space), α (chartMap T w) ![s • u] =
          s • α (chartMap T w) ![u] := fun s u => by
        have h := (α (chartMap T w)).map_smul_univ (fun _ : Fin 1 => s) ![u]
        rw [show (fun j : Fin 1 => s • ![u] j) = ![s • u] by funext j; fin_cases j; rfl] at h
        simpa using h
      rw [hs, map_smul, smul_smul, mul_div_cancel₀ _ hne]
    have h2 := norm_frameForm_sq_le α (chartMap T w) he
    rw [h1, norm_fibreTransport T hwu, norm_smul, Real.norm_of_nonneg hw2.le] at h2
    have h3 : w 2 * ‖Sl2.frameAdjoint (g i) X 2‖ ≤ ‖toFibre w (Sl2.frameAdjoint (g i) X)‖ := by
      refine le_of_eq_of_le ?_ (PiLp.norm_apply_le _ 2)
      rw [toFibre_apply hwu]
      simp [Real.norm_eq_abs, abs_of_pos hw2]
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : (w 2 * (w 2 * ‖Sl2.frameAdjoint (g i) X 2‖)) ^ 2 ≤
        (w 2 * ‖toFibre w (Sl2.frameAdjoint (g i) X)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h3 hw2.le) 2
    rw [show 3 * ((w 2 ^ 3)⁻¹ * normSq α (chartMap T w)) =
      3 * normSq α (chartMap T w) / w 2 ^ 3 by ring, le_div_iff₀ (by positivity)]
    calc w 2 * ‖Sl2.frameAdjoint (g i) X 2‖ ^ 2 * w 2 ^ 3
        = (w 2 * (w 2 * ‖Sl2.frameAdjoint (g i) X 2‖)) ^ 2 := by ring
      _ ≤ _ := h4
      _ ≤ _ := h2
  refine lt_of_le_of_lt (setLIntegral_mono' hBm hpt) ?_
  rw [lintegral_const_mul' _ _ (by simp)]
  refine ENNReal.mul_lt_top (by simp) (lt_of_le_of_lt ?_ hlt)
  rw [halfMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact lintegral_mono_set hBu

end IsCuspData

end Canon

end
