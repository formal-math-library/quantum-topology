/-
Solution operators of two pieces on the two sides of a time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.PlacedModel

/-!
# Pieces on the two sides of a middle

Two bordered equations with vectors small and functions blind beyond the two sides of a middle
glue to a solution operator, also when their vectors are changed a little.  It is bounded by the
pieces alone and near each of them for its data on its side.

## Main results

* `FarTopology.InstantonClosed.norm_shiftPath`: moving in time keeps the norm.
* `FarTopology.InstantonClosed.IsSolutionOperator.exists_swap`: the borders in the other order.
* `FarTopology.InstantonClosed.exists_gluedOperator_middle`: the glued solution operator.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H P P' Y Y' : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
  [NormedSpace ℝ Y']

/-- Moving in time keeps the norm. -/
theorem norm_shiftPath (h : ℝ) (v : ℝ →ᵇ H) : ‖shiftPath h v‖ = ‖v‖ :=
  le_antisymm (norm_shiftPath_le _ _) (by
    conv_lhs => rw [← shiftPath_shiftPath_of_add_eq_zero (neg_add_cancel h) v]
    exact norm_shiftPath_le _ _)

variable {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B : ℝ → H →L[ℝ] H}

/-- Two borders in the other order. -/
theorem IsSolutionOperator.exists_swap {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Ψ' : P' →L[ℝ] (ℝ →ᵇ H)}
    {Q : (ℝ →ᵇ H) →L[ℝ] Y} {Q' : (ℝ →ᵇ H) →L[ℝ] Y'} {M : P →L[ℝ] Y} {M' : P' →L[ℝ] Y'}
    {R : (ℝ →ᵇ H) × Y × Y' →L[ℝ] (ℝ →ᵇ H) × P × P'}
    (h : IsSolutionOperator i A B (Ψ.coprod Ψ') (Q.prod Q') (M.prodMap M') R) :
    ∃ R', IsSolutionOperator i A B (Ψ'.coprod Ψ) (Q'.prod Q) (M'.prodMap M) R' ∧ ‖R'‖ ≤ ‖R‖ ∧
      ∀ f y y', R' (f, (y', y)) = ((R (f, (y, y'))).1, (R (f, (y, y'))).2.2, (R (f, (y, y'))).2.1)
      := by
  refine ⟨((ContinuousLinearMap.id ℝ (ℝ →ᵇ H)).prodMap
      ((ContinuousLinearEquiv.prodComm ℝ P' P).symm : P × P' →L[ℝ] P' × P)).comp
    (R.comp ((ContinuousLinearMap.id ℝ (ℝ →ᵇ H)).prodMap
      ((ContinuousLinearEquiv.prodComm ℝ Y Y').symm : Y' × Y →L[ℝ] Y × Y'))), ?_, ?_,
    fun f y y' => rfl⟩
  · convert h.congr (ContinuousLinearEquiv.prodComm ℝ P' P) (ContinuousLinearEquiv.prodComm ℝ Y Y')
      using 1 <;> ext <;> simp [add_comm]
  · refine ContinuousLinearMap.opNorm_le_bound _ R.opNorm_nonneg fun z => ?_
    obtain ⟨f, y', y⟩ := z
    refine le_trans (le_of_eq ?_) ((R.le_opNorm (f, (y, y'))).trans_eq ?_)
    · show ‖((R (f, (y, y'))).1, (R (f, (y, y'))).2.2, (R (f, (y, y'))).2.1)‖ = _
      simp [Prod.norm_def, max_comm]
    · simp [Prod.norm_def, max_comm]

/-- Coordinates of two borders side by side. -/
theorem comp_prodCongr {K P₀ P₁ Y₀ Y₁ Z : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (V : P →L[ℝ] K) (V' : P' →L[ℝ] K) (Q : K →L[ℝ] Y) (Q' : K →L[ℝ] Y') (M : P →L[ℝ] Y)
    (M' : P' →L[ℝ] Y') (u : P₀ ≃L[ℝ] P) (u' : P₁ ≃L[ℝ] P') (a : Y ≃L[ℝ] Y₀) (a' : Y' ≃L[ℝ] Y₁)
    (eP : W ≃L[ℝ] P₀ × P₁) (eY : (Y₀ × Y₁) ≃L[ℝ] Z) :
    ((V.comp u.toContinuousLinearMap).coprod (V'.comp u'.toContinuousLinearMap)).comp
        eP.toContinuousLinearMap =
      (V.coprod V').comp (eP.trans (u.prodCongr u')).toContinuousLinearMap ∧
    eY.toContinuousLinearMap.comp
        ((a.toContinuousLinearMap.comp Q).prod (a'.toContinuousLinearMap.comp Q')) =
      ((a.prodCongr a').trans eY).toContinuousLinearMap.comp (Q.prod Q') ∧
    eY.toContinuousLinearMap.comp
        (((a.toContinuousLinearMap.comp (M.comp u.toContinuousLinearMap)).prodMap
          (a'.toContinuousLinearMap.comp (M'.comp u'.toContinuousLinearMap))).comp
          eP.toContinuousLinearMap) =
      ((a.prodCongr a').trans eY).toContinuousLinearMap.comp
        ((M.prodMap M').comp (eP.trans (u.prodCongr u')).toContinuousLinearMap) :=
  ⟨rfl, rfl, rfl⟩

variable [CompleteSpace H] [CompleteSpace P] [CompleteSpace P'] [CompleteSpace Y]
  [CompleteSpace Y']

/-- The glued solution operator of the vectors themselves. -/
theorem exists_gluedOperator_middle_exact {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ {A A₀ A₁ : ℝ → S →ₗ[ℝ] H} {B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)}
      {Ψ : P →L[ℝ] (ℝ →ᵇ H)} {Ψ' : P' →L[ℝ] (ℝ →ᵇ H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y}
      {Q' : (ℝ →ᵇ H) →L[ℝ] Y'} {M : P →L[ℝ] Y} {M' : P' →L[ℝ] Y'} {R₀ R₁} {m : ℝ},
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      (∀ φ, Continuous fun t => A t φ) → ‖R₀‖ ≤ c → ‖R₁‖ ≤ c →
      (∀ t, t ≤ m + L → A t = A₀ t) → (∀ t, m - L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ m + L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, m - L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      (∀ p t, m - L ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖) → (∀ p t, t ≤ m + L → ‖Ψ' p t‖ ≤ η * ‖p‖) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ m - L → v t = w t) → Q v = Q w) →
      (∀ v w : ℝ →ᵇ H, (∀ t, m + L ≤ t → v t = w t) → Q' v = Q' w) →
      ∃ R, IsSolutionOperator i A B (Ψ.coprod Ψ') (Q.prod Q') (M.prodMap M') R ∧
        ‖R‖ ≤ 24 * c ∧
        (∀ f y, (∀ t, m - L ≤ t → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
          ‖(R (f, (y, 0))).2.1 - (R₀ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
            ∀ t, t ≤ m - L → ‖(R (f, (y, 0))).1 t - (R₀ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖)) ∧
        ∀ f y, (∀ t, t ≤ m + L → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
          ‖(R (f, (0, y))).2.2 - (R₁ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
            ∀ t, m + L ≤ t → ‖(R (f, (0, y))).1 t - (R₁ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖) := by
  obtain ⟨L₀, ε₀, η₀, hL₀, hε₀, hη₀, hglue⟩ := exists_centredOperator (i := i) (S := S) (P := P)
    (P' := P') (Y := Y) (Y' := Y') hc
  obtain ⟨L₁, ε₁, η₁, hL₁, hε₁, hη₁, hnear⟩ := exists_centred_near (i := i) (S := S) (P := P)
    (P' := P') (Y := Y) (Y' := Y') hc hδ
  set η := min η₀ η₁
  refine ⟨max L₀ L₁, min ε₀ ε₁, η, lt_max_of_lt_left hL₀, lt_min hε₀ hε₁,
    lt_min hη₀ hη₁, ?_⟩
  intro A A₀ A₁ B B₀ B₁ Ψ Ψ' Q Q' M M' R₀ R₁ m h₀ h₁ hA hR₀ hR₁ hAl hAr hBl hBr hs hs'
    hQ hQ'
  obtain ⟨T₀, hT₀, hn₀, hf₀⟩ := h₀.translate m
  obtain ⟨T₁, hT₁, hn₁, hf₁⟩ := h₁.translate m
  have hgl : IsGluable (max L₀ L₁) (min ε₀ ε₁) (min η₀ η₁) 0 (fun t => A (t + m))
      (fun t => A₀ (t + m)) (fun t => A₁ (t + m)) (B.compContinuous (ContinuousMap.addRight m))
      (B₀.compContinuous (ContinuousMap.addRight m)) (B₁.compContinuous (ContinuousMap.addRight m))
      ((shiftPath m).comp Ψ) ((shiftPath m).comp Ψ') (Q.comp (shiftPath (-m)))
      (Q'.comp (shiftPath (-m))) :=
    ⟨fun t ht => by simpa using hAl (t + m) (by linarith),
      fun t ht => hAr (t + m) (by linarith),
      fun t ht => by simpa using hBl (t + m) (by linarith),
      fun t ht => by simpa using hBr (t + m) (by linarith),
      fun p t ht => (hs p (t + m) (by linarith)).trans
        le_rfl,
      fun p t ht => (hs' p (t + m) (by linarith)).trans
        le_rfl,
      fun v w hvw => hQ _ _ fun t ht => hvw (t + -m) (by linarith),
      fun v w hvw => hQ' _ _ fun t ht => hvw (t + -m) (by linarith)⟩
  obtain ⟨R, hR, hnR⟩ := hglue _ _ _ _ _ _ _ _ _ _ M M' T₀ T₁ hT₀ hT₁
    (fun φ => (hA φ).comp (continuous_id.add continuous_const)) (hn₀.trans hR₀) (hn₁.trans hR₁)
    (hgl.mono (le_max_left _ _) (min_le_left _ _) (min_le_left _ _))
  obtain ⟨hnl, hnr⟩ := hnear _ _ _ _ _ _ _ _ _ _ M M' T₀ T₁ hT₀ hT₁
    (hn₀.trans hR₀) (hn₁.trans hR₁)
    (hgl.mono (le_max_right _ _) (min_le_right _ _) (min_le_right _ _))
  obtain ⟨R', hR', hn', -⟩ := hR.translate (-m)
  have hglued : IsSolutionOperator i A B (Ψ.coprod Ψ') (Q.prod Q') (M.prodMap M') R' := by
    convert hR' using 1
    · funext t; simp
    · funext t; simp
    · exact ContinuousLinearMap.ext fun x => BoundedContinuousFunction.ext fun t => by simp
    · refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_ <;>
        simp [shiftPath_shiftPath_of_add_eq_zero]
  refine ⟨R', hglued, hn'.trans hnR, fun f y hf => ?_, fun f y hf => ?_⟩
  · obtain ⟨hw, hy⟩ := hglued.apply (f, (y, 0))
    obtain ⟨hy₀, hy₁⟩ := Prod.ext_iff.1 hy
    set x := R' (f, (y, 0))
    obtain ⟨e1, e2⟩ := hnl (shiftPath m f) (shiftPath m x.1) y x.2.1 x.2.2
      (fun t ht => by
        rw [shiftPath_apply, norm_shiftPath]
        exact (hf (t + m) (by linarith [le_max_right L₀ L₁])).trans (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (by positivity)))
      (by
        convert hw.comp_add_time m using 1 <;> funext t <;> simp [sub_add_eq_sub_sub])
      (by simpa [shiftPath_shiftPath_of_add_eq_zero] using hy₀)
      (by simpa [shiftPath_shiftPath_of_add_eq_zero] using hy₁)
    rw [hf₀, norm_shiftPath] at e1 e2
    refine ⟨e1, fun t ht => ?_⟩
    have h2 := e2 (t - m) (by linarith [le_max_right L₀ L₁])
    simpa only [shiftPath_apply, sub_add_cancel] using h2
  · obtain ⟨hw, hy⟩ := hglued.apply (f, (0, y))
    obtain ⟨hy₀, hy₁⟩ := Prod.ext_iff.1 hy
    set x := R' (f, (0, y))
    obtain ⟨e1, e2⟩ := hnr (shiftPath m f) (shiftPath m x.1) y x.2.1 x.2.2
      (fun t ht => by
        rw [shiftPath_apply, norm_shiftPath]
        exact (hf (t + m) (by linarith [le_max_right L₀ L₁])).trans (mul_le_mul_of_nonneg_right
          (min_le_right _ _) (by positivity)))
      (by
        convert hw.comp_add_time m using 1 <;> funext t <;> simp [sub_add_eq_sub_sub])
      (by simpa [shiftPath_shiftPath_of_add_eq_zero] using hy₀)
      (by simpa [shiftPath_shiftPath_of_add_eq_zero] using hy₁)
    rw [hf₁, norm_shiftPath] at e1 e2
    refine ⟨e1, fun t ht => ?_⟩
    have h2 := e2 (t - m) (by linarith [le_max_right L₀ L₁])
    simpa only [shiftPath_apply, sub_add_cancel] using h2


/-- **Two sides of a middle.**  The glued solution operator with vectors changed a little, and its
solutions for the data of each piece. -/
theorem exists_gluedOperator_middle {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ L ε η : ℝ, 0 < L ∧ 0 < ε ∧ 0 < η ∧
      ∀ {A A₀ A₁ : ℝ → S →ₗ[ℝ] H} {B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H)}
      {Ψ V : P →L[ℝ] (ℝ →ᵇ H)} {Ψ' V' : P' →L[ℝ] (ℝ →ᵇ H)} {Q : (ℝ →ᵇ H) →L[ℝ] Y}
      {Q' : (ℝ →ᵇ H) →L[ℝ] Y'} {M : P →L[ℝ] Y} {M' : P' →L[ℝ] Y'} {R₀ R₁} {m : ℝ},
      IsSolutionOperator i A₀ B₀ Ψ Q M R₀ → IsSolutionOperator i A₁ B₁ Ψ' Q' M' R₁ →
      (∀ φ, Continuous fun t => A t φ) → ‖R₀‖ ≤ c → ‖R₁‖ ≤ c →
      (∀ t, t ≤ m + L → A t = A₀ t) → (∀ t, m - L ≤ t → A t = A₁ t) →
      (∀ t, t ≤ m + L → ‖B t - B₀ t‖ ≤ ε) → (∀ t, m - L ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      (∀ p t, m - L ≤ t → ‖Ψ p t‖ ≤ η * ‖p‖) → (∀ p t, t ≤ m + L → ‖Ψ' p t‖ ≤ η * ‖p‖) →
      (∀ v w : ℝ →ᵇ H, (∀ t, t ≤ m - L → v t = w t) → Q v = Q w) →
      (∀ v w : ℝ →ᵇ H, (∀ t, m + L ≤ t → v t = w t) → Q' v = Q' w) →
      (∀ p, ‖V p - Ψ p‖ ≤ η * ‖p‖) → (∀ p, ‖V' p - Ψ' p‖ ≤ η * ‖p‖) →
      ∃ R, IsSolutionOperator i A B (V.coprod V') (Q.prod Q') (M.prodMap M') R ∧
        ‖R‖ ≤ 48 * c ∧
        (∀ f y, (∀ t, m - L ≤ t → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
          ‖(R (f, (y, 0))).2.1 - (R₀ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
            ∀ t, t ≤ m - L → ‖(R (f, (y, 0))).1 t - (R₀ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖)) ∧
        ∀ f y, (∀ t, t ≤ m + L → ‖f t‖ ≤ η * (‖f‖ + ‖y‖)) →
          ‖(R (f, (0, y))).2.2 - (R₁ (f, y)).2‖ ≤ δ * (‖f‖ + ‖y‖) ∧
            ∀ t, m + L ≤ t → ‖(R (f, (0, y))).1 t - (R₁ (f, y)).1 t‖ ≤ δ * (‖f‖ + ‖y‖) := by
  obtain ⟨L, ε, η₀, hL, hε, hη₀, h⟩ := exists_gluedOperator_middle_exact (i := i) (S := S) (P := P)
    (P' := P') (Y := Y) (Y' := Y') hc (half_pos hδ)
  set K := 4 * (24 * c + 1) ^ 2 with hK
  have hKpos : 0 < K := by positivity
  set η := min η₀ (min (1 / (2 * K)) (δ / (2 * K)))
  have hη0 : 0 ≤ η := (lt_min hη₀ (lt_min (by positivity) (by positivity))).le
  refine ⟨L, ε, η, hL, hε, lt_min hη₀ (lt_min (by positivity) (by positivity)), ?_⟩
  intro A A₀ A₁ B B₀ B₁ Ψ V Ψ' V' Q Q' M M' R₀ R₁ m h₀ h₁ hA hR₀ hR₁ hAl hAr hBl hBr hs hs'
    hQ hQ' hV hV'
  obtain ⟨R', hglued, hR'c, hnl, hnr⟩ := h h₀ h₁ hA hR₀ hR₁ hAl hAr hBl hBr
    (fun p t ht => (hs p t ht).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg p)))
    (fun p t ht => (hs' p t ht).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg p)))
    hQ hQ'
  have hΨ : ‖V.coprod V' - Ψ.coprod Ψ'‖ ≤ 2 * η := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [sub_apply, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply,
      add_sub_add_comm]
    refine (norm_add_le_of_le ((hV x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) ?_))
      ((hV' x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) ?_))).trans_eq (by ring) <;>
      positivity
  have hKη : K * η ≤ 1 / 2 ∧ K * η ≤ δ / 2 := by
    have h1 : η ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η ≤ δ / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 h2
    constructor <;> linarith
  have hB0 : ‖(B - B : ℝ →ᵇ (H →L[ℝ] H))‖ = 0 :=
    le_antisymm ((BoundedContinuousFunction.norm_le le_rfl).2 fun t => by simp) (norm_nonneg (B - B))
  obtain ⟨U, hU, hnU, hUd⟩ := hglued.exists_near (B' := B) (Ψ' := V.coprod V') (by
    rw [hB0, zero_add]
    refine (mul_le_mul hR'c hΨ (ContinuousLinearMap.opNorm_nonneg _) (by linarith)).trans (le_trans ?_ hKη.1)
    rw [hK]
    nlinarith [mul_nonneg hc hη0, mul_nonneg (mul_nonneg hc hc) hη0])
  rw [hB0, zero_add] at hUd
  have hd : ∀ f y, ‖U (f, y) - R' (f, y)‖ ≤ δ / 2 * (‖f‖ + ‖y‖) := fun f y => by
    rw [← sub_apply]
    refine ((U - R').le_of_opNorm_le (hUd.trans ?_) _).trans (mul_le_mul_of_nonneg_left
      (max_le_add_of_nonneg (norm_nonneg f) (norm_nonneg y)) (by linarith))
    refine le_trans ?_ hKη.2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R'.opNorm_nonneg hR'c 2)
      zero_le_two) hΨ (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans ?_
    rw [hK]
    nlinarith [mul_nonneg hc hη0, mul_nonneg (mul_nonneg hc hc) hη0]
  refine ⟨U, hU, hnU.trans (by linarith), fun f y hf => ?_, fun f y hf => ?_⟩
  · obtain ⟨e1, e2⟩ := hnl f y fun t ht => (hf t ht).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hd' := hd f ((y, 0) : Y × Y')
    rw [show ‖((y, 0) : Y × Y')‖ = ‖y‖ by simp] at hd'
    have hd₁ : ‖(U (f, (y, 0))).2.1 - (R' (f, (y, 0))).2.1‖ ≤ δ / 2 * (‖f‖ + ‖y‖) :=
      ((norm_fst_le ((U (f, (y, 0))).2 - (R' (f, (y, 0))).2)).trans
        (norm_snd_le (U (f, (y, 0)) - R' (f, (y, 0))))).trans hd'
    have hd₂ : ∀ t, ‖(U (f, (y, 0))).1 t - (R' (f, (y, 0))).1 t‖ ≤ δ / 2 * (‖f‖ + ‖y‖) := fun t =>
      ((((U (f, (y, 0))).1 - (R' (f, (y, 0))).1).norm_coe_le_norm t).trans
        (norm_fst_le (U (f, (y, 0)) - R' (f, (y, 0))))).trans hd'
    refine ⟨?_, fun t ht => ?_⟩
    · linarith [norm_sub_le_norm_sub_add_norm_sub (U (f, (y, 0))).2.1 (R' (f, (y, 0))).2.1
        (R₀ (f, y)).2]
    · linarith [e2 t ht, norm_sub_le_norm_sub_add_norm_sub ((U (f, (y, 0))).1 t)
        ((R' (f, (y, 0))).1 t) ((R₀ (f, y)).1 t), hd₂ t]
  · obtain ⟨e1, e2⟩ := hnr f y fun t ht => (hf t ht).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hd' := hd f ((0, y) : Y × Y')
    rw [show ‖((0, y) : Y × Y')‖ = ‖y‖ by simp] at hd'
    have hd₁ : ‖(U (f, (0, y))).2.2 - (R' (f, (0, y))).2.2‖ ≤ δ / 2 * (‖f‖ + ‖y‖) :=
      ((norm_snd_le ((U (f, (0, y))).2 - (R' (f, (0, y))).2)).trans
        (norm_snd_le (U (f, (0, y)) - R' (f, (0, y))))).trans hd'
    have hd₂ : ∀ t, ‖(U (f, (0, y))).1 t - (R' (f, (0, y))).1 t‖ ≤ δ / 2 * (‖f‖ + ‖y‖) := fun t =>
      ((((U (f, (0, y))).1 - (R' (f, (0, y))).1).norm_coe_le_norm t).trans
        (norm_fst_le (U (f, (0, y)) - R' (f, (0, y))))).trans hd'
    refine ⟨?_, fun t ht => ?_⟩
    · linarith [norm_sub_le_norm_sub_add_norm_sub (U (f, (0, y))).2.2 (R' (f, (0, y))).2.2
        (R₁ (f, y)).2]
    · linarith [e2 t ht, norm_sub_le_norm_sub_add_norm_sub ((U (f, (0, y))).1 t)
        ((R' (f, (0, y))).1 t) ((R₁ (f, y)).1 t), hd₂ t]

end FarTopology.InstantonClosed

end
