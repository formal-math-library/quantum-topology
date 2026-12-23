/-
Currents on the product of the line with a three-manifold, near a surface of lines of a field.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Quotient
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurrentFlow
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.SlowForm

/-!
# Currents on a surface of lines

A closed positive current may live on the product of the time and a surface to which an exact field
is tangent and where it does not move.  Then the current only sees the values of two-forms on the
planes of the time and the field, so it is carried along the lines of the field.

## Main result

* `SeibergWitten.HeegaardPlug.vanishesOn_of_isTrajectory`: the current vanishes near all points of a
  trajectory if it vanishes near one of them.
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexSurface hiding pathDeriv
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {N : ExactField o}
  {w : ℝ → M → Fin 3 → ℝ} {T : PathForm M →ₗ[ℝ] ℝ} {O E : Set M} {ρ κ : M → ℝ}
  {c : ℝ} {θ : PathForm M}

/-- In the open set `O` the field `w` is not zero, and the current `T` lives on the closed set `E`,
where `w` does not move. This set is a piece of the surface `κ = 0`, to which the field is tangent.
The function `ρ` cuts off. -/
private structure IsStill (N : ExactField o) (w : ℝ → M → Fin 3 → ℝ) (T : PathForm M →ₗ[ℝ] ℝ)
    (O E : Set M) (ρ κ : M → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  smooth : IsSmoothFunctionFamily w
  isOpen : IsOpen O
  isClosed : IsClosed E
  contMDiff_cut : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ
  nonneg (y : M) : 0 ≤ ρ y
  eq_one (y : M) (hy : y ∈ O) : ρ y = 1
  le_dotProduct (t : ℝ) (y : M) (h : ρ y ≠ 0) : c ≤ w t y ⬝ᵥ w t y
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ κ
  eq_zero (y : M) (hy : y ∈ E ∩ O) : κ y = 0
  gradient (y : M) (hy : y ∈ E ∩ O) : N.gradient κ y ≠ 0 ∧ N.gradient κ y ⬝ᵥ N.field y = 0
  eq_field (t : ℝ) (y : M) (hy : y ∈ E ∩ O) : w t y = N.field y
  vanishesOn : VanishesOn w T (univ ×ˢ (O \ E))

omit [IsManifold (𝓡 3) ∞ M] in
/-- Quotients of functions are smooth if the denominator is not zero on the support. -/
private theorem isSmoothFunctionFamily_div {g q : ℝ → M → ℝ} (hg : IsSmoothFunctionFamily g)
    (hq : IsSmoothFunctionFamily q) (h : ∀ p ∈ tsupport fun p : ℝ × M => g p.1 p.2, q p.1 p.2 ≠ 0) :
    IsSmoothFunctionFamily fun t y => g t y / q t y := by
  refine contMDiff_of_tsupport fun p hp => (hg p).div₀ (hq p) (h p ?_)
  exact closure_mono (Function.support_subset_iff'.2 fun x hx => by
    simp [Function.notMem_support.1 hx]) hp

private theorem zero_le_dotProduct (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a :=
  Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)

/-- Forms that vanish on the planes of the field become positive if we add a small multiple of the
area form of these planes and a large one of that of the orthogonal planes. -/
private theorem isPositiveAt_add {v η ζ : Fin 3 → ℝ} {ε : ℝ} (hε : 0 < ε) (hv : v ⬝ᵥ v ≠ 0)
    (h : η ⬝ᵥ v = 0) : IsPositiveAt v (η + ε • v)
      (ζ + (((η - ζ) ⬝ᵥ (η - ζ) / (4 * ε) - ζ ⬝ᵥ v) / (v ⬝ᵥ v)) • v) := by
  set Q := (η - ζ) ⬝ᵥ (η - ζ) with hQ
  set b := (Q / (4 * ε) - ζ ⬝ᵥ v) / (v ⬝ᵥ v) with hb
  have h1 : b * (v ⬝ᵥ v) = Q / (4 * ε) - ζ ⬝ᵥ v := div_mul_cancel₀ _ hv
  have h2 : (η + ε • v + (ζ + b • v)) ⬝ᵥ v = Q / (4 * ε) + ε * (v ⬝ᵥ v) := by
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, h, h1]
    ring
  have h3 : η + ε • v - (ζ + b • v) = η - ζ + (ε - b) • v := by
    rw [sub_smul]
    abel
  have h4 : (η - ζ) ⬝ᵥ v = -(ζ ⬝ᵥ v) := by rw [sub_dotProduct, h, zero_sub]
  have h5 : (η - ζ + (ε - b) • v) ⬝ᵥ (η - ζ + (ε - b) • v) =
      Q - 2 * (ε - b) * (ζ ⬝ᵥ v) + (ε - b) ^ 2 * (v ⬝ᵥ v) := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v (η - ζ), h4, ← hQ]
    ring
  rw [IsPositiveAt, ← Real.sqrt_mul (zero_le_dotProduct _), Real.sqrt_le_iff, h2, h3, h5]
  refine ⟨add_nonneg (div_nonneg (zero_le_dotProduct _) (by positivity))
    (mul_nonneg hε.le (zero_le_dotProduct v)), ?_⟩
  have h6 : 4 * ε * (b * (v ⬝ᵥ v)) = Q - 4 * ε * (ζ ⬝ᵥ v) := by
    rw [h1]
    field_simp
  have h7 : Q / (4 * ε) = b * (v ⬝ᵥ v) + ζ ⬝ᵥ v := by rw [h1, sub_add_cancel]
  have h8 : (Q - 2 * (ε - b) * (ζ ⬝ᵥ v) + (ε - b) ^ 2 * (v ⬝ᵥ v)) * (v ⬝ᵥ v) + (ζ ⬝ᵥ v) ^ 2 =
      (b * (v ⬝ᵥ v) + ζ ⬝ᵥ v + ε * (v ⬝ᵥ v)) ^ 2 := by
    linear_combination -(v ⬝ᵥ v) * h6
  rw [h7]
  linarith [sq_nonneg (ζ ⬝ᵥ v)]

/-- The closed support of the derivative of a one-form. -/
private theorem closedSupport_ofOneForm {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {f : ℝ → M → ℝ}
    {α : ℝ → (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothFunctionFamily fun t => formField e (α t)) {S : Set (ℝ × M)}
    (hfS : (tsupport fun p : ℝ × M => f p.1 p.2) ⊆ S)
    (hαS : (tsupport fun p : ℝ × M => formField e (α p.1) p.2) ⊆ S) :
    (PathForm.ofOneForm e f α).closedSupport ⊆ S := fun p hp => by
  by_contra hpS
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
  filter_upwards [eventually_eventually_nhds.2 (notMem_tsupport_iff_eventuallyEq.1 fun h =>
    hpS (hfS h)), eventually_eventually_nhds.2 (notMem_tsupport_iff_eventuallyEq.1 fun h =>
      hpS (hαS h))] with q h1 h2
  have h3 (i : Option (Fin 3)) : pathDeriv e i f q.1 q.2 = 0 :=
    (pathDeriv_congr (g := fun _ _ => 0) h1 i).trans (congrFun₂ (pathDeriv_const e 0 i) _ _)
  have h4 (i : Option (Fin 3)) (k : Fin 3) :
      pathDeriv e i (fun t y => formField e (α t) y k) q.1 q.2 = 0 :=
    (pathDeriv_congr (g := fun _ _ => 0) (h2.mono fun p hp => congrFun hp k) i).trans
      (congrFun₂ (pathDeriv_const e 0 i) _ _)
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact (congrArg₂ (· - ·) (h4 none k) (h3 (some k))).trans (sub_zero 0)
  · change curlField e (α q.1) q.2 k = 0
    rw [← frameCurl_formField he (isSmoothForm_of_formField he (hα.contMDiff q.1))]
    refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) (h4 (some (k + 1)) (k + 2))
      (h4 (some (k + 2)) (k + 1))) (Finset.sum_eq_zero fun l _ => ?_)).trans (by simp)
    exact mul_eq_zero_of_right _ (congrFun h2.self_of_nhds l)

omit [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
private theorem closedSupport_cutOff (χ : ℝ → M → ℝ) (θ : PathForm M) :
    (PathForm.cutOff χ θ).closedSupport ⊆ θ.closedSupport :=
  closure_mono (Function.support_subset_iff'.2 fun p hp => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (Function.notMem_support.1 hp)
    simp [PathForm.cutOff, h1, h2])

namespace IsStill

variable (hs : IsStill N w T O E ρ κ c)
include hs

private theorem dotProduct_ne_zero {t : ℝ} {y : M} (hy : y ∈ O) : w t y ⬝ᵥ w t y ≠ 0 :=
  (hs.pos.trans_le (hs.le_dotProduct t y (hs.eq_one y hy ▸ one_ne_zero))).ne'

/-- Functions that are cut off are small near the zeros of the field. -/
private theorem exists_norm_le [CompactSpace M] {V : Type*} [NormedAddCommGroup V] {f : ℝ → M → V}
    (hf : Continuous fun p : ℝ × M => f p.1 p.2) (hfR : ∃ R, ∀ t, R ≤ |t| → f t = 0)
    (h0 : ∀ t y, ρ y = 0 → f t y = 0) : ∃ C, ∀ t y, ‖f t y‖ ≤ C * (w t y ⬝ᵥ w t y) := by
  obtain ⟨R, hR⟩ := hfR
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨|B| / c, fun t y => ?_⟩
  by_cases hρ : ρ y = 0
  · have h1 := zero_le_dotProduct (w t y)
    have := hs.pos
    rw [h0 t y hρ, norm_zero]
    positivity
  have h3 : ‖f t y‖ ≤ |B| := by
    rcases le_or_gt |t| R with ht | ht
    · exact (hB (t, y) ⟨abs_le.1 ht, mem_univ y⟩).trans (le_abs_self B)
    · simp [hR t ht.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ hs.pos]
  exact mul_le_mul h3 (hs.le_dotProduct t y hρ) hs.pos.le (abs_nonneg B)

private theorem eq_zero_of_lt (h : ∀ t y, ρ y = 0 → θ.1 t y = 0 ∧ θ.2 t y = 0) (t : ℝ) (y : M)
    (hw : w t y ⬝ᵥ w t y < c) : θ.1 t y = 0 ∧ θ.2 t y = 0 :=
  h t y (by_contra fun h0 => hw.not_ge (hs.le_dotProduct t y h0))

private theorem eq_zero_of_cut (hO : θ.closedSupport ⊆ univ ×ˢ O) (t : ℝ) (y : M) (h : ρ y = 0) :
    θ.1 t y = 0 ∧ θ.2 t y = 0 := by
  refine Prod.mk_eq_zero.1 (by_contra fun h0 => ?_)
  have h1 : (t, y) ∈ θ.closedSupport := subset_tsupport _ h0
  rw [hs.eq_one y (hO h1).2] at h
  exact one_ne_zero h

/-- The current does not see forms that vanish on the closed set. -/
private theorem apply_eq_zero [CompactSpace M] (h : IsPositiveCurrent N.frame w T) (hθ : θ.IsTest)
    (hO : θ.closedSupport ⊆ univ ×ˢ O)
    (h0 : ∀ t, ∀ y ∈ E ∩ O, θ.1 t y = 0 ∧ θ.2 t y = 0) : T θ = 0 := by
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  obtain ⟨C, hC⟩ := exists_abs_le_of_forall (T := T) (w := w) (by
    obtain ⟨C, hC⟩ := h.exists_abs_le
    exact ⟨C, fun s M θ h1 h2 _ => hC s M θ h1 h2⟩) R
  let F (t : ℝ) (y : M) : ℝ := θ.1 t y ⬝ᵥ θ.1 t y + θ.2 t y ⬝ᵥ θ.2 t y
  have hF : IsSmoothFunctionFamily F :=
    (isSmoothFunctionFamily_dotProduct_self hθ.smooth_fst).add
      (isSmoothFunctionFamily_dotProduct_self hθ.smooth_snd)
  have hle (a : Fin 3 → ℝ) {δ : ℝ} (hδ : 0 < δ) (ha : a ⬝ᵥ a ≤ 2 * δ ^ 2) : ‖a‖ ≤ 2 * δ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : a k * a k ≤ a ⬝ᵥ a := Finset.single_le_sum (f := fun k => a k * a k)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
    nlinarith
  have key (δ : ℝ) (hδ : 0 < δ) : |T θ| ≤ C * (4 / √c) * δ := by
    let ψ (t : ℝ) (y : M) : ℝ := Real.smoothTransition (F t y / δ ^ 2 - 1)
    have hψ : IsSmoothFunctionFamily ψ :=
      (Real.smoothTransition.contDiff.comp (g := Real.smoothTransition)
        (f := fun x => x / δ ^ 2 - 1) (by fun_prop)).contMDiff.comp hF
    have hψ' : IsSmoothFunctionFamily fun t y => 1 - ψ t y := contMDiff_const.sub hψ
    have h1 : θ = PathForm.cutOff ψ θ + PathForm.cutOff (fun t y => 1 - ψ t y) θ := by
      refine Prod.ext ?_ ?_ <;> ext t y k <;> simp [PathForm.cutOff, sub_mul]
    have h2 : T (PathForm.cutOff ψ θ) = 0 := by
      refine hs.vanishesOn _ (hθ.cutOff hψ) ((closure_minimal (t := θ.closedSupport ∩
        {p | δ ^ 2 ≤ F p.1 p.2}) (fun p hp => ?_) ((isClosed_tsupport _).inter
          (isClosed_le continuous_const hF.continuous))).trans fun p hp => ⟨trivial, (hO hp.1).2,
            fun h1 => ?_⟩) ⟨c, hs.pos, hs.eq_zero_of_lt fun t y h1 => ?_⟩
      · refine ⟨subset_tsupport _ fun h1 => hp ?_,
          show δ ^ 2 ≤ F p.1 p.2 from le_of_not_gt fun h1 => hp ?_⟩
        · obtain ⟨h2, h3⟩ := Prod.mk_eq_zero.1 h1
          simp [PathForm.cutOff, h2, h3]
        · have h2 : ψ p.1 p.2 = 0 := Real.smoothTransition.zero_of_nonpos
            (sub_nonpos.2 ((div_le_one (by positivity)).2 h1.le))
          simp [PathForm.cutOff, h2]
      · have h2 : F p.1 p.2 = 0 := by simp [F, h0 p.1 p.2 ⟨h1, (hO hp.1).2⟩]
        exact (pow_pos hδ 2).not_ge (h2 ▸ hp.2)
      · simp [PathForm.cutOff, hs.eq_zero_of_cut hO t y h1]
    rw [h1, map_add, h2, zero_add, mul_assoc]
    refine hC _ _ (hθ.cutOff hψ') (fun t y => ?_) ⟨c, hs.pos, hs.eq_zero_of_lt fun t y h1 => ?_⟩
      fun t ht => ?_
    · change ‖(1 - ψ t y) • θ.1 t y‖ + ‖(1 - ψ t y) • θ.2 t y‖ ≤ _
      have h3 : 0 ≤ 1 - ψ t y := sub_nonneg.2 (Real.smoothTransition.le_one _)
      have h4 : 1 - ψ t y ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h3, ← mul_add]
      by_cases hρ : ρ y = 0
      · simp only [hs.eq_zero_of_cut hO t y hρ, norm_zero, add_zero, mul_zero]
        positivity
      have h5 : √c ≤ √(w t y ⬝ᵥ w t y) := Real.sqrt_le_sqrt (hs.le_dotProduct t y hρ)
      have h6 : 4 * δ ≤ 4 / √c * δ * √(w t y ⬝ᵥ w t y) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hs.pos)]
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
      refine le_trans ?_ h6
      rcases le_or_gt (2 * δ ^ 2) (F t y) with h7 | h7
      · have h8 : ψ t y = 1 := Real.smoothTransition.one_of_one_le (by
          rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
          linarith)
        rw [h8, sub_self, zero_mul]
        positivity
      · refine (mul_le_of_le_one_left (by positivity) h4).trans ?_
        have h8 : θ.1 t y ⬝ᵥ θ.1 t y + θ.2 t y ⬝ᵥ θ.2 t y < 2 * δ ^ 2 := h7
        linarith [hle (θ.1 t y) hδ (by linarith [zero_le_dotProduct (θ.2 t y)]),
          hle (θ.2 t y) hδ (by linarith [zero_le_dotProduct (θ.1 t y)])]
    · simp [PathForm.cutOff, hs.eq_zero_of_cut hO t y h1]
    · constructor <;> ext y k <;> simp [PathForm.cutOff, hR t ht]
  refine abs_nonpos_iff.1 (ge_of_tendsto (f := fun δ => C * (4 / √c) * δ) (x := 𝓝[>] 0) ?_ ?_)
  · exact ((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ hδ using key δ hδ

/-- The current does not see multiples of the area form of the planes orthogonal to the field. -/
private theorem apply_smul_eq_zero [T2Space M] [CompactSpace M] (h : IsPositiveCurrent N.frame w T)
    {g : ℝ → M → ℝ} (hg : IsSmoothFunctionFamily g) (hgR : ∃ R, ∀ t, R ≤ |t| → g t = 0)
    (hgO : (tsupport fun p : ℝ × M => g p.1 p.2) ⊆ univ ×ˢ O) :
    T (0, fun t y => g t y • w t y) = 0 := by
  obtain ⟨f, hfE, hf, hf0⟩ := hs.isClosed.isOpen_compl.exists_contMDiff_support_eq (𝓡 3)
  let n := N.gradient κ
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n := N.contMDiff_gradient hs.contMDiff
  have hN : IsSmoothFunctionFamily fun _ : ℝ => N.field := N.contMDiff.comp contMDiff_snd
  have hn' : IsSmoothFunctionFamily fun _ : ℝ => n := hn.comp contMDiff_snd
  let q (y : M) : ℝ := n y ⬝ᵥ n y + f y
  have hq : IsSmoothFunctionFamily fun _ : ℝ => q :=
    (isSmoothFunctionFamily_dotProduct_self hn').add (hf.comp contMDiff_snd)
  have hqE {y : M} (hy : y ∈ E) : q y = n y ⬝ᵥ n y := add_eq_left.2 <|
    Function.notMem_support.1 fun h1 => (hfE ▸ h1 : y ∈ Eᶜ) hy
  have hq0 {y : M} (hy : y ∈ O) : q y ≠ 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (zero_le_dotProduct _) (hf0 y)).1 h0
    have h3 : y ∈ E := by_contra fun h3 => (hfE ▸ h3 : y ∈ Function.support f) h2
    exact (hs.gradient y ⟨h3, hy⟩).1 (dotProduct_self_eq_zero.1 h1)
  let b (t : ℝ) (y : M) : Fin 3 → ℝ := (g t y / q y) • (N.field y ⨯₃ n y)
  have hb : IsSmoothFunctionFamily b :=
    (isSmoothFunctionFamily_div hg hq fun p hp => hq0 (hgO hp).2).smul
      (isSmoothFunctionFamily_bilin (crossProduct (R := ℝ)).toContinuousBilinearMap hN hn')
  let β₀ := ofFrame N.isFrame fun k y => (N.field y ⨯₃ n y) k
  let β (t : ℝ) (y : M) := (g t y / q y) • β₀ y
  have hβ (t : ℝ) : formField N.frame (β t) = b t := by
    ext y k
    exact congrArg (_ * ·) ((congrArg (β₀ y) (Matrix.vec_single_eq_const _).symm).trans
      (ofFrame_apply_frame N.isFrame _ k y))
  obtain ⟨R, hR⟩ := hgR
  have hβR (t : ℝ) (ht : R ≤ |t|) : β t = 0 := by
    ext y v
    simp [β, hR t ht]
  have hbO : (tsupport fun p : ℝ × M => b p.1 p.2) ⊆ univ ×ˢ O := by
    refine (closure_mono (Function.support_subset_iff'.2 fun x hx => ?_)).trans hgO
    simp [b, Function.notMem_support.1 hx]
  have hκ : IsSmoothFunctionFamily fun _ : ℝ => κ := hs.contMDiff.comp contMDiff_snd
  have hβ' : IsSmoothFunctionFamily fun t => formField N.frame (β t) := by simpa only [hβ] using hb
  have h1 := ofOneForm_smul N.isFrame (f := fun _ _ => 0) (α := β) hκ contMDiff_const hβ'
  have hβO : (tsupport fun p : ℝ × M => formField N.frame (β p.1) p.2) ⊆ univ ×ˢ O := by
    simpa only [hβ] using hbO
  have h2 : T (PathForm.ofOneForm N.frame (fun _ y => κ y * 0) fun t y => κ y • β t y) = 0 := by
    have hf : IsSmoothFunctionFamily fun (_ : ℝ) y => κ y * 0 := hκ.mul contMDiff_const
    have hα : IsSmoothFunctionFamily fun t => formField N.frame fun y => κ y • β t y := hκ.smul hβ'
    have h0 : ∃ R, ∀ t, R ≤ |t| → (fun y => κ y * 0) = 0 ∧ (fun y => κ y • β t y) = 0 :=
      ⟨R, fun t ht => ⟨by ext y; simp, by ext y; simp [hβR t ht]⟩⟩
    refine h.map_ofOneForm _ _ hf hα h0 ?_ ?_
    · obtain ⟨C, hC⟩ := hs.exists_norm_le (f := fun t y => κ y • b t y) (hκ.smul hb).continuous
        ⟨R, fun t ht => by ext y; simp [b, hR t ht]⟩ fun t y hy => by
          rw [image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × M => b p.1 p.2) (x := (t, y))
            fun h => one_ne_zero ((hs.eq_one y (hbO h).2).symm.trans hy), smul_zero]
      refine ⟨C, fun t y => (le_of_eq ?_).trans (hC t y)⟩
      rw [mul_zero, abs_zero, zero_add]
      exact congrArg (‖κ y • ·‖) (congrFun (hβ t) y)
    · refine (isTest_ofOneForm N.isFrame hf hα h0).exists_isBoundedBy hs.pos (hs.eq_zero_of_lt
        (hs.eq_zero_of_cut (closedSupport_ofOneForm N.isFrame hα (by simp) ?_)))
      refine (closure_mono (Function.support_subset_iff'.2 fun x hx => ?_)).trans hβO
      exact smul_eq_zero_of_right (κ x.2) (Function.notMem_support.1 hx)
  have h3 : T (PathForm.cutOff (fun _ => κ) (PathForm.ofOneForm N.frame (fun _ _ => 0) β)) = 0 := by
    refine hs.apply_eq_zero h (.cutOff hκ (isTest_ofOneForm N.isFrame contMDiff_const hβ' ⟨R,
      fun t ht => ⟨rfl, hβR t ht⟩⟩)) ((closedSupport_cutOff _ _).trans
        (closedSupport_ofOneForm N.isFrame hβ' (by simp) hβO)) fun t y hy => ?_
    simp [PathForm.cutOff, hs.eq_zero y hy]
  rw [h1, map_add, h3, zero_add] at h2
  have h4 : PathForm.derivWedge N.frame (fun _ => κ) (fun _ _ => 0) β =
      (0, fun t y => n y ⨯₃ b t y) := by
    refine Prod.ext ?_ ?_
    · ext t y k
      simp [PathForm.derivWedge, pathDeriv]
    · ext1 t
      ext1 y
      exact congrArg (n y ⨯₃ ·) (congrFun (hβ t) y)
  rw [h4] at h2
  have h5 : T (0, fun t y => g t y • w t y - n y ⨯₃ b t y) = 0 := by
    refine hs.apply_eq_zero h ⟨contMDiff_const, (hg.smul hs.smooth).sub
      (isSmoothFunctionFamily_bilin (crossProduct (R := ℝ)).toContinuousBilinearMap hn' hb), R,
        fun t ht => ⟨rfl, ?_⟩⟩ ((closure_mono (Function.support_subset_iff'.2
          fun p hp => ?_)).trans hgO) fun t y hy => ⟨rfl, ?_⟩
    · ext1 y
      simp [b, hR t ht]
    · simp [b, Function.notMem_support.1 hp]
    · obtain ⟨h6, h7⟩ := hs.gradient y hy
      change g t y • w t y - n y ⨯₃ ((g t y / q y) • (N.field y ⨯₃ n y)) = 0
      rw [map_smul, cross_cross_eq_smul_sub_smul', dotProduct_comm (N.field y), h7, zero_smul,
        sub_zero, smul_smul, hqE hy.1, div_mul_cancel₀ _ (dotProduct_self_eq_zero.not.2 h6),
        hs.eq_field t y hy, sub_self]
  have h6 : ((0, fun t y => g t y • w t y) : PathForm M) =
      (0, fun t y => g t y • w t y - n y ⨯₃ b t y) + (0, fun t y => n y ⨯₃ b t y) := by
    ext <;> simp
  rw [h6, map_add, h5, h2, add_zero]

/-- The current is not negative on forms that vanish on the planes of the field. -/
private theorem nonneg_of_dotProduct [T2Space M] [CompactSpace M]
    (h : IsPositiveCurrent N.frame w T) (hθ : θ.IsTest) (hO : θ.closedSupport ⊆ univ ×ˢ O)
    (h0 : ∀ t y, θ.1 t y ⬝ᵥ w t y = 0) : 0 ≤ T θ := by
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  let χ (t : ℝ) : ℝ := Real.smoothTransition (R ^ 2 + 2 - t ^ 2)
  let P : PathForm M := (fun t y => (χ t * ρ y) • w t y, 0)
  have hP : P.IsTest := by
    refine ⟨(?_ : IsSmoothFunctionFamily fun t y => χ t * ρ y).smul hs.smooth, contMDiff_const,
      |R| + 2, fun t ht => ⟨?_, rfl⟩⟩
    · exact ((Real.smoothTransition.contDiff.comp (g := Real.smoothTransition)
        (f := fun t : ℝ => R ^ 2 + 2 - t ^ 2) (by fun_prop)).contMDiff.comp contMDiff_fst).mul
          (hs.contMDiff_cut.comp contMDiff_snd)
    · have h1 : χ t = 0 := Real.smoothTransition.zero_of_nonpos (by
        nlinarith [sq_abs t, sq_abs R, abs_nonneg R])
      ext y k
      simp [P, h1]
  have key (ε : ℝ) (hε : 0 < ε) : 0 ≤ T θ + ε * T P := by
    let g (t : ℝ) (y : M) : ℝ := (θ.1 t y - θ.2 t y) ⬝ᵥ (θ.1 t y - θ.2 t y) / (4 * ε) -
      θ.2 t y ⬝ᵥ w t y
    let b (t : ℝ) (y : M) : ℝ := g t y / (w t y ⬝ᵥ w t y)
    have hgO : (tsupport fun p : ℝ × M => g p.1 p.2) ⊆ univ ×ˢ O := by
      refine (closure_mono (Function.support_subset_iff'.2 fun p hp => ?_)).trans hO
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (Function.notMem_support.1 hp)
      simp [g, h1, h2]
    have hbO : (tsupport fun p : ℝ × M => b p.1 p.2) ⊆ univ ×ˢ O :=
      (closure_mono (Function.support_subset_iff'.2 fun p hp => by
        simp [b, Function.notMem_support.1 hp])).trans hgO
    have hg : IsSmoothFunctionFamily g :=
      ((isSmoothFunctionFamily_dotProduct_self (hθ.smooth_fst.sub hθ.smooth_snd)).div_const _).sub
        (isSmoothFunctionFamily_bilin (dotProductBilin ℝ ℝ (m := Fin 3)
          (A := ℝ)).toContinuousBilinearMap hθ.smooth_snd hs.smooth)
    have hb : IsSmoothFunctionFamily b :=
      isSmoothFunctionFamily_div hg (isSmoothFunctionFamily_dotProduct_self hs.smooth) fun p hp =>
        hs.dotProduct_ne_zero (hgO hp).2
    have hbR (t : ℝ) (ht : R ≤ |t|) : b t = 0 := by
      ext y
      simp [b, g, hR t ht]
    have h1 : T (0, fun t y => b t y • w t y) = 0 :=
      hs.apply_smul_eq_zero h hb ⟨R, hbR⟩ hbO
    have h2 : T θ + ε * T P = T (θ + ε • P + (0, fun t y => b t y • w t y)) := by
      rw [map_add, h1, add_zero, map_add, map_smul, smul_eq_mul]
    rw [h2]
    have h3 : (θ + ε • P + (0, fun t y => b t y • w t y)).IsTest :=
      (hθ.add (hP.cutOff (χ := fun _ _ => ε) contMDiff_const)).add ⟨contMDiff_const,
        hb.smul hs.smooth, R, fun t ht => ⟨rfl, by ext y k; simp [hbR t ht]⟩⟩
    have h4 (t : ℝ) (y : M) (hy : ρ y = 0) :
        (θ + ε • P + (0, fun t y => b t y • w t y)).1 t y = 0 ∧
          (θ + ε • P + (0, fun t y => b t y • w t y)).2 t y = 0 := by
      simp [P, b, g, hy, hs.eq_zero_of_cut hO t y hy]
    refine h.nonneg _ h3 (h3.exists_isBoundedBy hs.pos (hs.eq_zero_of_lt h4)) fun t y => ?_
    by_cases hy : ρ y = 0
    · rw [(h4 t y hy).1, (h4 t y hy).2]
      simp [IsPositiveAt]
    by_cases h5 : (θ.1 t y, θ.2 t y) = 0
    · obtain ⟨h6, h7⟩ := Prod.mk_eq_zero.1 h5
      have h8 : (θ + ε • P + (0, fun t y => b t y • w t y)).1 t y =
          (ε * (χ t * ρ y)) • w t y := by simp [P, h6, smul_smul]
      have h9 : (θ + ε • P + (0, fun t y => b t y • w t y)).2 t y =
          (ε * (χ t * ρ y)) • (0 : Fin 3 → ℝ) := by simp [P, b, g, h6, h7]
      rw [h8, h9]
      refine IsPositiveAt.smul ?_ (mul_nonneg hε.le (mul_nonneg (Real.smoothTransition.nonneg _)
        (hs.nonneg y)))
      rw [IsPositiveAt, sub_zero, add_zero, Real.mul_self_sqrt]
      exact zero_le_dotProduct _
    · have hyO : y ∈ O := (hO (subset_tsupport (fun p : ℝ × M => (θ.1 p.1 p.2, θ.2 p.1 p.2))
        (show (t, y) ∈ _ from h5))).2
      have h6 : χ t = 1 := Real.smoothTransition.one_of_one_le (by
        have h6 : |t| < R := lt_of_not_ge fun h6 => h5 (by simp [hR t h6])
        nlinarith [sq_abs t, abs_nonneg t])
      have h7 := hs.eq_one y hyO
      have h8 : (θ + ε • P + (0, fun t y => b t y • w t y)).1 t y =
          θ.1 t y + ε • w t y := by simp [P, h6, h7]
      have h9 : (θ + ε • P + (0, fun t y => b t y • w t y)).2 t y =
          θ.2 t y + b t y • w t y := by simp [P]
      rw [h8, h9]
      exact isPositiveAt_add hε (hs.dotProduct_ne_zero hyO) (h0 t y)
  refine ge_of_tendsto (f := fun ε => T θ + ε * T P) (x := 𝓝[>] 0) ?_ ?_
  · exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- Forms with given values on the planes of the field. -/
private theorem isTest_div {l : ℝ → M → ℝ} (hl : IsSmoothFunctionFamily l)
    (hlR : ∃ R, ∀ t, R ≤ |t| → l t = 0)
    (hlO : (tsupport fun p : ℝ × M => l p.1 p.2) ⊆ univ ×ˢ O) :
    let θ : PathForm M := (fun t y => (l t y / (w t y ⬝ᵥ w t y)) • w t y, 0)
    θ.IsTest ∧ θ.closedSupport ⊆ (tsupport fun p : ℝ × M => l p.1 p.2) ∧
      ∀ t y, θ.1 t y ⬝ᵥ w t y = l t y := by
  obtain ⟨R, hR⟩ := hlR
  refine ⟨⟨(isSmoothFunctionFamily_div hl (isSmoothFunctionFamily_dotProduct_self hs.smooth)
    fun p hp => hs.dotProduct_ne_zero (hlO hp).2).smul hs.smooth, contMDiff_const, R, fun t ht =>
      ⟨?_, rfl⟩⟩, closure_mono (Function.support_subset_iff'.2 fun p hp => ?_), fun t y => ?_⟩
  · ext y k
    simp [hR t ht]
  · simp [Function.notMem_support.1 hp]
  · by_cases hy : y ∈ O
    · simp [smul_dotProduct, div_mul_cancel₀ _ (hs.dotProduct_ne_zero hy)]
    · have h1 : l t y = 0 := image_eq_zero_of_notMem_tsupport
        (f := fun p : ℝ × M => l p.1 p.2) (x := (t, y)) fun h1 => hy (hlO h1).2
      simp [h1]

/-- The current sees only the values of the forms on the planes of the field. -/
private theorem apply_eq_zero_of_dotProduct [T2Space M] [CompactSpace M]
    (h : IsPositiveCurrent N.frame w T) (hθ : θ.IsTest) (hO : θ.closedSupport ⊆ univ ×ˢ O)
    (h0 : ∀ t, ∀ y ∈ E ∩ O, θ.1 t y ⬝ᵥ N.field y = 0) : T θ = 0 := by
  let l (t : ℝ) (y : M) : ℝ := -(θ.1 t y ⬝ᵥ w t y)
  have hl : IsSmoothFunctionFamily l := (isSmoothFunctionFamily_bilin
    (dotProductBilin ℝ ℝ (m := Fin 3) (A := ℝ)).toContinuousBilinearMap hθ.smooth_fst hs.smooth).neg
  have hlO : (tsupport fun p : ℝ × M => l p.1 p.2) ⊆ univ ×ˢ O :=
    (closure_mono (Function.support_subset_iff'.2 fun p hp => by
      obtain ⟨h1, -⟩ := Prod.mk_eq_zero.1 (Function.notMem_support.1 hp)
      simp [l, h1])).trans hO
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  obtain ⟨h1, h2, h3⟩ := hs.isTest_div hl ⟨R, fun t ht => by ext y; simp [l, hR t ht]⟩ hlO
  set ξ : PathForm M := (fun t y => (l t y / (w t y ⬝ᵥ w t y)) • w t y, 0)
  have h4 : T ξ = 0 := hs.apply_eq_zero h h1 (h2.trans hlO) fun t y hy => by
    simp [ξ, l, hs.eq_field t y hy, h0 t y hy]
  have h5 : (θ + ξ).closedSupport ⊆ univ ×ˢ O :=
    (tsupport_add _ _).trans (union_subset hO (h2.trans hlO))
  have h6 (t : ℝ) (y : M) : (θ + ξ).1 t y ⬝ᵥ w t y = 0 := by
    change (θ.1 t y + ξ.1 t y) ⬝ᵥ w t y = 0
    rw [add_dotProduct, h3, add_neg_cancel]
  have h7 := hs.nonneg_of_dotProduct h (hθ.add h1) h5 h6
  have h8 : 0 ≤ T ((-1 : ℝ) • (θ + ξ)) := hs.nonneg_of_dotProduct h
    ((hθ.add h1).cutOff (χ := fun _ _ => -1) contMDiff_const)
    ((closedSupport_cutOff (fun _ _ => -1) _).trans h5) fun t y => by
      change (-1 : ℝ) • (θ + ξ).1 t y ⬝ᵥ w t y = 0
      rw [smul_dotProduct, h6, smul_zero]
  rw [map_smul, smul_eq_mul] at h8
  rw [map_add, h4] at h7 h8
  linarith

/-- **Transport**: the current vanishes near all points of a trajectory if it vanishes near one. -/
private theorem vanishesOn_of_isTrajectory [T2Space M] [CompactSpace M]
    (h : IsPositiveCurrent N.frame w T) {γ : ℝ → M} (hγ : N.IsTrajectory γ) {t : ℝ}
    (hγO : ∀ r ∈ uIcc 0 t, γ r ∈ O)
    (h1 : ∃ V ∈ 𝓝 (γ t), VanishesOn w T (univ ×ˢ V)) :
    ∃ V ∈ 𝓝 (γ 0), VanishesOn w T (univ ×ˢ V) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘX, hΘg, -, -, hΘu⟩ := exists_contMDiff_flow N.contMDiff_vector
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => (hx (mem_univ x)).elim
  have hΘt (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ s) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hu (s : ℝ) : γ s = Θ s (γ 0) := hΘu γ (-(|s| + 1)) (|s| + 1)
    ⟨by linarith [abs_nonneg s], by positivity⟩ (hγ.isMIntegralCurveOn _) s
      ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hi (s : ℝ) (x : M) : Θ s (Θ (-s) x) = x := by rw [← hΘg, add_neg_cancel, hΘ0]
  obtain ⟨V, hV, hVT⟩ := h1
  refine ⟨{y | ∀ r ∈ uIcc 0 t, Θ r y ∈ O} ∩ Θ t ⁻¹' V, inter_mem ?_
    ((hΘt t).continuous.continuousAt.preimage_mem_nhds (hu t ▸ hV)), fun θ hθ hθV hθ0 => ?_⟩
  · refine isCompact_uIcc.eventually_forall_of_forall_eventually fun r hr => ?_
    exact ((hΘ.continuous.comp continuous_swap).tendsto (γ 0, r)).eventually
      (hs.isOpen.mem_nhds (show Θ r (γ 0) ∈ O from hu r ▸ hγO r hr))
  -- a form that is not zero at a point: the line through it stays in `O`
  have hK {r s : ℝ} {y : M} (hr : r ∈ Icc (0 : ℝ) 1) (h2 : (s, Θ (-(t * r)) y) ∈ θ.closedSupport) :
      y ∈ O := by
    rw [← hi (t * r) y]
    refine (hθV h2).2.1 _ (mem_uIcc.2 ?_)
    rcases le_total 0 t with ht | ht
    · exact .inl ⟨mul_nonneg ht hr.1, mul_le_of_le_one_right ht hr.2⟩
    · exact .inr ⟨le_mul_of_le_one_right ht hr.2, mul_nonpos_of_nonpos_of_nonneg ht hr.1⟩
  let l (s : ℝ) (y : M) : ℝ := θ.1 s y ⬝ᵥ N.field y
  let f (s : ℝ) (y : M) : ℝ := ∫ r in (0 : ℝ)..1, t * l s (Θ (-(t * r)) y)
  let l' (s : ℝ) (y : M) : ℝ := -l s (Θ (-t) y)
  have hN : IsSmoothFunctionFamily fun _ : ℝ => N.field := N.contMDiff.comp contMDiff_snd
  have hl : IsSmoothFunctionFamily l := isSmoothFunctionFamily_bilin
    (dotProductBilin ℝ ℝ (m := Fin 3) (A := ℝ)).toContinuousBilinearMap hθ.smooth_fst hN
  have hf : IsSmoothFunctionFamily f := by
    refine contMDiff_integral (f := fun q : (ℝ × M) × ℝ => t * l q.1.1 (Θ (-(t * q.2)) q.1.2)) ?_
    refine contMDiff_const.mul (hl.comp (f := fun q : (ℝ × M) × ℝ =>
      (q.1.1, Θ (-(t * q.2)) q.1.2)) ((contMDiff_fst.comp contMDiff_fst).prodMk (hΘ.comp
        (f := fun q : (ℝ × M) × ℝ => (-(t * q.2), q.1.2)) (.prodMk ?_
          (contMDiff_snd.comp contMDiff_fst)))))
    exact (contMDiff_const.mul contMDiff_snd).neg
  have hfl (s : ℝ) (y : M) : N.gradient (f s) y ⬝ᵥ N.field y = l s y + l' s y := by
    have h2 := ExactField.IsTrajectory.hasDerivAt_gradient (hΘX y) (hf.contMDiff s) 0
    have h3 := HQFTExterior.hasDerivAt_flowIntegral hΘ.continuous hΘg (hl.contMDiff s).continuous
      (-t) 0 y 0
    have h4 (y : M) : f s y = ∫ r in (-t)..0, l s (Θ r y) := by
      refine (intervalIntegral.integral_const_mul _ _).trans ?_
      rw [intervalIntegral.mul_integral_comp_mul_left (f := fun r => l s (Θ (-r) y)),
        intervalIntegral.integral_comp_neg fun r => l s (Θ r y)]
      simp
    simp only [h4] at h2
    simpa only [add_zero, hΘ0, ← sub_eq_add_neg, l'] using h2.unique h3
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  have hlR (s : ℝ) (hs : R ≤ |s|) : l s = 0 := by
    ext y
    simp [l, hR s hs]
  have hfR (s : ℝ) (hs : R ≤ |s|) : f s = 0 := by
    ext y
    simp [f, hlR s hs]
  have hlK : (tsupport fun p : ℝ × M => l p.1 p.2) ⊆ θ.closedSupport :=
    closure_mono (Function.support_subset_iff'.2 fun p hp => by
      obtain ⟨h1, -⟩ := Prod.mk_eq_zero.1 (Function.notMem_support.1 hp)
      simp [l, h1])
  have hfO : (tsupport fun p : ℝ × M => f p.1 p.2) ⊆ univ ×ˢ O := fun p hp => by
    refine ⟨trivial, by_contra fun hpO => notMem_tsupport_iff_eventuallyEq.2 ?_ hp⟩
    have h2 : ∀ᶠ q in 𝓝 p, ∀ r ∈ Icc (0 : ℝ) 1, (q.1, Θ (-(t * r)) q.2) ∉ θ.closedSupport := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun r hr => ?_
      have h2 : Continuous fun q : (ℝ × M) × ℝ => (q.1.1, Θ (-(t * q.2)) q.1.2) :=
        (continuous_fst.comp continuous_fst).prodMk (hΘ.continuous.comp (g := fun p => Θ p.1 p.2)
          (f := fun q : (ℝ × M) × ℝ => (-(t * q.2), q.1.2)) (by fun_prop))
      exact (h2.tendsto (p, r)).eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds
        fun h3 => hpO (hK hr h3))
    filter_upwards [h2] with q hq
    refine (intervalIntegral.integral_congr fun r hr => ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le zero_le_one] at hr
    exact mul_eq_zero_of_right t (image_eq_zero_of_notMem_tsupport
      (f := fun p : ℝ × M => l p.1 p.2) fun h3 => hq r hr (hlK h3))
  have hl' : IsSmoothFunctionFamily l' :=
    (hl.comp (f := fun p : ℝ × M => (p.1, Θ (-t) p.2))
      (contMDiff_fst.prodMk ((hΘt (-t)).comp contMDiff_snd))).neg
  have hl'K : (tsupport fun p : ℝ × M => l' p.1 p.2) ⊆
      (fun p : ℝ × M => (p.1, Θ (-t) p.2)) ⁻¹' θ.closedSupport :=
    closure_minimal (fun p hp => hlK (subset_tsupport _ (neg_ne_zero.1 hp)))
      ((isClosed_tsupport _).preimage
      (continuous_fst.prodMk ((hΘt (-t)).continuous.comp continuous_snd)))
  have hl'O {p : ℝ × M} (hp : p ∈ tsupport fun p : ℝ × M => l' p.1 p.2) : p.2 ∈ O :=
    hK (r := 1) ⟨zero_le_one, le_rfl⟩ (by simpa using hl'K hp)
  -- the form carried along the trajectories
  obtain ⟨hθ', hθ'K, hθ'w⟩ := hs.isTest_div hl' ⟨R, fun s hs => by ext y; simp [l', hlR s hs]⟩
    fun p hp => ⟨trivial, hl'O hp⟩
  set θ' : PathForm M := (fun s y => (l' s y / (w s y ⬝ᵥ w s y)) • w s y, 0)
  have hθ'O : θ'.closedSupport ⊆ univ ×ˢ O := fun p hp => ⟨trivial, hl'O (hθ'K hp)⟩
  have h2 : T θ' = 0 := by
    refine hVT θ' hθ' (fun p hp => ⟨trivial, ?_⟩) ⟨c, hs.pos, hs.eq_zero_of_lt
      (hs.eq_zero_of_cut hθ'O)⟩
    simpa only [mem_preimage, hi] using (hθV (hl'K (hθ'K hp))).2.2
  let α : ℝ → (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ := 0
  have hα : IsSmoothFunctionFamily fun t => formField N.frame (α t) :=
    contMDiff_const (c := (0 : Fin 3 → ℝ))
  have hαO : (tsupport fun p : ℝ × M => formField N.frame (α p.1) p.2) ⊆ univ ×ˢ O :=
    fun p hp => (notMem_tsupport_iff_eventuallyEq.2 (.of_forall fun _ => rfl) hp).elim
  have hα0 : ∃ R, ∀ t, R ≤ |t| → f t = 0 ∧ α t = 0 := ⟨R, fun t ht => ⟨hfR t ht, rfl⟩⟩
  have hfα := isTest_ofOneForm N.isFrame hf hα hα0
  have hfαO := closedSupport_ofOneForm N.isFrame hα hfO hαO
  have h3 : T (PathForm.ofOneForm N.frame f α) = 0 := by
    refine h.map_ofOneForm f α hf hα hα0 ?_ (hfα.exists_isBoundedBy hs.pos (hs.eq_zero_of_lt
      (hs.eq_zero_of_cut hfαO)))
    obtain ⟨C, hC⟩ := hs.exists_norm_le hf.continuous ⟨R, hfR⟩ fun s y hy =>
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × M => f p.1 p.2) (x := (s, y))
        fun h3 => one_ne_zero ((hs.eq_one y (hfO h3).2).symm.trans hy)
    refine ⟨C, fun s y => (le_of_eq ?_).trans (hC s y)⟩
    exact (congrArg (|f s y| + ·) norm_zero).trans (add_zero _)
  have h4 : T (θ + PathForm.ofOneForm N.frame f α + θ') = 0 := by
    have hθO : θ.closedSupport ⊆ univ ×ˢ O := fun p hp =>
      ⟨trivial, by simpa only [hΘ0] using (hθV hp).2.1 0 left_mem_uIcc⟩
    refine hs.apply_eq_zero_of_dotProduct h ((hθ.add hfα).add hθ') ((tsupport_add _ _).trans
      (union_subset ((tsupport_add _ _).trans (union_subset hθO hfαO)) hθ'O)) fun s y hy => ?_
    have h5 : (PathForm.ofOneForm N.frame f α).1 s y = -N.gradient (f s) y := funext fun k =>
      (congrArg (· - _) (deriv_const s (0 : ℝ))).trans (zero_sub _)
    change (θ.1 s y + (PathForm.ofOneForm N.frame f α).1 s y + θ'.1 s y) ⬝ᵥ N.field y = 0
    rw [add_dotProduct, add_dotProduct, h5, neg_dotProduct, hfl, ← hs.eq_field s y hy, hθ'w,
      hs.eq_field s y hy]
    ring
  rwa [map_add, map_add, h2, h3, add_zero, add_zero] at h4

end IsStill

/-- **Currents are carried along** by a field that does not move where they live. -/
theorem vanishesOn_of_isTrajectory [T2Space M] [CompactSpace M] (h : IsPositiveCurrent N.frame w T)
    (hw : IsSmoothFunctionFamily w) {U : Set M} (hU : IsOpen U)
    (hw0 : ∃ c > 0, ∀ s, ∀ x ∈ U, c ≤ w s x ⬝ᵥ w s x) (hE : IsClosed E) {k : M → ℝ}
    (hk : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ k U)
    (hkE : ∀ x ∈ E ∩ U, k x = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x (N.vector (N.field x) x) = 0 ∧ ∀ s, w s x = N.field x)
    (hT : VanishesOn w T (univ ×ˢ (U \ E))) {γ : ℝ → M} (hγ : N.IsTrajectory γ) {t : ℝ}
    (hγU : ∀ r ∈ uIcc 0 t, γ r ∈ U) (h1 : ∃ V ∈ 𝓝 (γ t), VanishesOn w T (univ ×ˢ V)) :
    ∃ V ∈ 𝓝 (γ 0), VanishesOn w T (univ ×ˢ V) := by
  have hC : IsCompact (γ '' uIcc 0 t) := isCompact_uIcc.image hγ.continuous
  obtain ⟨K, hK, hCK, hKU⟩ := exists_compact_between hC hU (image_subset_iff.2 hγU)
  obtain ⟨ρ, hρ1, hρ0, hρ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    hC.isClosed hCK
  obtain ⟨c, hc, hcU⟩ := hw0
  have hO {y : M} (hy : y ∈ interior {x | ρ x = 1}) : ρ y = 1 :=
    show y ∈ {x | ρ x = 1} from interior_subset hy
  have hρU {y : M} (hy : ρ y ≠ 0) : y ∈ U := hKU (by_contra fun h2 => hy (hρ0 y h2))
  have hOU {y : M} (hy : y ∈ interior {x | ρ x = 1}) : y ∈ U := hρU (hO hy ▸ one_ne_zero)
  have hs : IsStill N w T (interior {x | ρ x = 1}) E ρ (fun x => ρ x * k x) c := by
    refine ⟨hc, hw, isOpen_interior, hE, ρ.contMDiff, fun y => (hρ y).1, fun y => hO,
      fun s y hy => hcU s y (hρU hy), ?_, fun y hy => ?_, fun y hy => ?_, fun s y hy =>
        (hkE y ⟨hy.1, hOU hy.2⟩).2.2.2 s, fun θ hθ hθO => hT θ hθ (hθO.trans ?_)⟩
    · refine contMDiff_of_tsupport fun x hx => ?_
      have h2 : x ∈ K := closure_minimal (Function.support_subset_iff'.2 fun x hx => by
        rw [hρ0 x hx, zero_mul]) hK.isClosed hx
      exact (ρ.contMDiff x).mul (hk.contMDiffAt (hU.mem_nhds (hKU h2)))
    · exact mul_eq_zero_of_right _ (hkE y ⟨hy.1, hOU hy.2⟩).1
    · obtain ⟨-, h2, h3, -⟩ := hkE y ⟨hy.1, hOU hy.2⟩
      have h4 : (fun x => ρ x * k x) =ᶠ[𝓝 y] k := by
        filter_upwards [isOpen_interior.mem_nhds hy.2] with x hx
        rw [hO hx, one_mul]
      have h5 (j : Fin 3) : N.gradient (fun x => ρ x * k x) y j =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k y (N.frame j y) := by
        simp only [ExactField.gradient, frameDeriv, h4.mfderiv_eq]
        rfl
      refine ⟨fun h6 => h2 (ContinuousLinearMap.coe_injective
        ((N.isFrame.toBasisAt (mem_univ y)).ext fun j => ?_)), ?_⟩
      · rw [N.isFrame.toBasisAt_coe]
        exact (h5 j).symm.trans (congrFun h6 j)
      · refine Eq.trans ?_ h3
        simp only [ExactField.vector, map_sum, map_smul, dotProduct, h5]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · exact prod_mono_right (sdiff_subset_sdiff_left fun y => hOU)
  exact hs.vanishesOn_of_isTrajectory h hγ (fun r hr => mem_interior_iff_mem_nhds.2
    (eventually_nhdsSet_iff_forall.1 hρ1 _ (mem_image_of_mem γ hr))) h1

end SeibergWitten.HeegaardPlug
