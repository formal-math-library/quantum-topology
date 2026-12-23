/-
Values along solutions on moving cylinders which rest for some time.
-/
import Canon.Lemmas.MonopoleFloer.Levels.LineGrowth
import Canon.Lemmas.MonopoleFloer.Levels.NearTimeValues
import Canon.Lemmas.MonopoleFloer.Levels.SlowGrowth
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Limits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.NeckTerm

/-!
# Values along rests of moving cylinders

A cylinder moves along a path of data, near one time, and rests for some time or at its ends.  While
it rests the functional of the perturbation there decreases along solutions.  So the functional of
the near time, which hardly differs from it where the gradient is small, grows by little, however
long the rest is.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSolution.hasDerivAt_functional`: the perturbed
  functional during a rest.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_rest`: both functionals during a rest.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_functional_le`: rests.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_value_le`: the ends.
-/

open scoped ContDiff Manifold Topology
open Set Filter Manifold MonopoleFloer MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {σ : ℝ → V} {hσ : ContDiff ℝ ∞ σ}
  {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {v : ℝ × Y → PairSpace} {s : V}

/-- The part of a moving cylinder on which it rests, as a neck. -/
private def restNeck (hq : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      IsTame (P.datum s).isLocalFrameOn (P.datum s).field q) {I : Set ℝ}
    (hI : IsOpen I) (h : ∀ τ ∈ I, σ τ = s) : (P.comp hσ).lineSpinors.Neck where
  datum := (P.datum s).perturb hq
  times := I
  map := .ofSet (I ×ˢ univ) (hI.prod isOpen_univ)
  source_map := rfl
  isIdentification_plus := ((P.comp hσ).isIdentification_lineSpinors (Q := P) rfl _
    fun p hp => congrArg P.frame (h p.1 hp.1)).1
  isIdentification_minus := ((P.comp hσ).isIdentification_lineSpinors (Q := P) rfl _
    fun p hp => congrArg P.frame (h p.1 hp.1)).2

/-- **While a line rests** the perturbed functional decreases by the square of the gradient. -/
theorem IsLineSolution.hasDerivAt_functional (hv : (P.comp hσ).IsLineSolution p v)
    (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q) {I : Set ℝ}
    (hI : IsOpen I) (h : ∀ τ ∈ I, σ τ = s ∧ p τ = q) {τ : ℝ} (hτ : τ ∈ I) :
    let g := P.slope s ((P.comp hσ).slice v τ) (q ((P.comp hσ).slice v τ))
    HasDerivAt (fun τ => ((P.datum s).perturb hq).functional ((P.comp hσ).slice v τ))
      (-fieldInner (P.datum s).frame g g) τ := by
  let N : (P.comp hσ).lineSpinors.Neck := restNeck hq hI fun τ hτ => (h τ hτ).1
  have h1 : N.slice v = (P.comp hσ).slice v :=
    congrArg (fun e => (e.symm v).2) (pathEquiv_datum (P := P.comp hσ) (Q := P) rfl s 0)
  have h2 := N.hasDerivAt_functional hv.isField.1 (t := τ) hτ fun y => ?_
  · rw [h1] at h2
    exact h2
  · rw [N.term_one_map v hτ, h1]
    refine Eq.trans ?_ (hv.equation_eq_zero (τ, y))
    refine congrArg₂ (· + ·) ((P.comp hσ).lineSpinors.theory_equation_eq hv.isField.1
      (.of_forall fun _ => rfl)).symm ?_
    let z : ℝ → MonopoleFloer.Field Y := fun τ => p τ ((P.comp hσ).slice v τ)
    refine Eq.trans (b := N.datum.pathEquiv (0, z) (τ, y)) ?_ ?_
    · refine N.datum.pathEquiv_congr rfl ?_
      exact congrFun (h τ hτ).2.symm ((P.comp hσ).slice v τ)
    · exact congrArg (fun e => e (0, z) (τ, y)) (pathEquiv_datum (P := P.comp hσ) (Q := P) rfl s 0)

variable (P)

/-- The functional of the time `t` and the perturbed one while a line rests near this time. -/
theorem exists_forall_rest (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p v}, (P.comp hσ).IsLineSolution p v → ∀ {s q}
      (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q),
      ‖s - t‖ ≤ ρ → (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) →
      let F := fun τ => (P.datum t).value (P.transfer s t ((P.comp hσ).slice v τ)) 0
      let G := fun τ => ((P.datum s).perturb hq).value ((P.comp hσ).slice v τ) 0
      ∀ a b, a ≤ b → (∀ τ ∈ Icc a b, σ τ = s ∧ p τ = q) → F b ≤ F a + ε * (b - a) ∧
        ((∀ τ ∈ Icc (a - 1) (b + 1), σ τ = s ∧ p τ = q) → G b ≤ G a ∧
          (b = a + 1 → F b ≤ G a + ε ∧ G b ≤ F a + ε)) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  set δ := min (1 / 2048) (ε / 4)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2048 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  obtain ⟨ρ₁, hρ₁, h₁⟩ := P.exists_forall_hasDerivAt_le t hδ
  obtain ⟨ρ₂, hρ₂, h₂⟩ := P.exists_forall_abs_value_sub_le t hδ
  obtain ⟨ρ₃, hρ₃, h₃⟩ := P.exists_forall_fieldNorm_sub_le t hδ
  obtain ⟨ρ₄, hρ₄, h₄⟩ := P.exists_fieldNorm_transfer_le t
  refine ⟨min (min ρ₁ ρ₂) (min ρ₃ ρ₄), by positivity, ?_⟩
  intro σ hσ p v hv s q hq hs hn F G a b hab hI
  set x := (P.comp hσ).slice v
  have hρ {r : ℝ} (hr : min (min ρ₁ ρ₂) (min ρ₃ ρ₄) ≤ r) :
      ‖s - t‖ ≤ r ∧ ∀ x, IsSmoothField x → P.IsNearForm s r x (q x) :=
    ⟨hs.trans hr, fun x hx => (hn x hx).trans (mul_le_mul_of_nonneg_right hr (by positivity))⟩
  have hx (τ : ℝ) : IsSmoothField (x τ) := hv.isSmoothField_slice τ
  set F' := fun τ => (P.datum t).value (P.transfer (σ τ) t (x τ)) 0
  have hF {τ : ℝ} (hτ : σ τ = s) : F' τ = F τ :=
    congrArg (fun s => (P.datum t).value (P.transfer s t (x τ)) 0) hτ
  have hF' {τ : ℝ} (hτ : σ τ = s ∧ p τ = q) (hσ' : deriv σ τ = 0) :
      ∃ c ≤ δ - P.slopeNorm t (P.transfer s t (x τ)) (P.form t, 0) ^ 2 / 8, HasDerivAt F' c τ := by
    obtain ⟨h5, h6⟩ := hρ ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨c, hc, h7⟩ := h₁ hσ hv τ (hτ.1 ▸ h5) (by rw [hσ', norm_zero]; exact hρ₁.le)
      (hτ.1 ▸ hτ.2 ▸ h6 _ (hx τ))
    exact ⟨c, hτ.1 ▸ hc, (h7.sub_const _).add_const _⟩
  have hσ0 {c d : ℝ} (hcd : c < d) (h : ∀ τ ∈ Icc c d, σ τ = s ∧ p τ = q) :
      ∀ τ ∈ Icc c d, deriv σ τ = 0 := fun τ hτ => by
    rw [← (hσ.differentiable (by simp) τ).derivWithin (uniqueDiffOn_Icc hcd τ hτ),
      derivWithin_congr (fun τ hτ => (h τ hτ).1) (h τ hτ).1, derivWithin_fun_const, Pi.zero_apply]
  constructor
  · rcases hab.eq_or_lt with rfl | hab'
    · simp
    have h5 := le_add_mul_of_hasDerivAt (f := F') hab fun τ hτ =>
      (hF' (hI τ hτ) (hσ0 hab' hI τ hτ)).imp fun c h => h.imp_left fun h => h.trans
        (sub_le_self _ (by positivity))
    rw [hF (hI b ⟨hab, le_rfl⟩).1, hF (hI a ⟨le_rfl, hab⟩).1] at h5
    nlinarith
  intro hJ
  set g := fun τ => P.slope s (x τ) (q (x τ))
  have hG (τ : ℝ) (hτ : τ ∈ Icc a b) : HasDerivAt G (-fieldInner (P.frame s) (g τ) (g τ)) τ :=
    ((hv.hasDerivAt_functional hq isOpen_Ioo (fun τ hτ => hJ τ (Ioo_subset_Icc_self hτ))
      (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).sub_const _).add_const _
  have hk (τ : ℝ) : 0 ≤ fieldInner (P.frame s) (g τ) (g τ) := fieldInner_self_nonneg _ _
  constructor
  · have h5 := le_add_mul_of_hasDerivAt hab fun τ hτ => ⟨_, neg_nonpos.2 (hk τ), hG τ hτ⟩
    linarith
  rintro rfl
  have hg (τ : ℝ) : IsSmoothField (g τ) :=
    P.isSmoothField_slope s (hx τ) (isSmoothField_apply hq.smooth (hx τ))
  have h5 := le_add_of_hasDerivAt (F := F') (G := G) (ε := 2 * δ) (by positivity) (by linarith)
    (fun τ hτ => ?_) hG hk fun τ hτ => ?_
  · rw [hF (hI _ ⟨hab, le_rfl⟩).1, hF (hI a ⟨le_rfl, hab⟩).1] at h5
    constructor <;> linarith [h5.1, h5.2]
  · obtain ⟨c, hc, h6⟩ := hF' (hI τ hτ) (hσ0 (lt_add_one a) hI τ hτ)
    refine ⟨c, hc.trans ?_, h6⟩
    obtain ⟨h7, h8⟩ := hρ ((min_le_right _ _).trans (min_le_left _ _))
    have h9 := h₃ s h7 (x τ) (q (x τ)) (hx τ) (isSmoothField_apply hq.smooth (hx τ)) (h8 _ (hx τ))
    have h10 := (h₄ s (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) _ (hg τ)).2
    set y := P.slope t (P.transfer s t (x τ)) (P.form t, 0)
    have hy : IsSmoothField y :=
      P.isSmoothField_slope t (isSmoothField_transfer (hx τ)) (P.isSmoothField_form t)
    have hz := isSmoothField_transfer (P := P) (s := s) (t := t) (hg τ)
    have h11 := fieldNorm_add_le (P.isLocalFrameOn t) 0 (isSmoothField_sub hz hy) hy
    rw [sub_add_cancel] at h11
    have h12 := fieldInner_le_half_add (P.isLocalFrameOn s) (hg τ) (hg τ)
    have h13 : 0 ≤ P.slopeNorm t (P.transfer s t (x τ)) (P.form t, 0) := Real.sqrt_nonneg _
    set N := P.slopeNorm t (P.transfer s t (x τ)) (P.form t, 0)
    have h14 : fieldNorm (P.frame s) 0 (g τ) ≤ 3 * N + 2 * δ := by
      have h15 := mul_le_mul_of_nonneg_right hδ1 h13
      change _ ≤ _ + N at h11
      change fieldNorm (P.frame t) 0 _ ≤ _ at h9
      linarith
    have h15 : fieldNorm (P.frame s) 0 (g τ) ^ 2 ≤ _ :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h14 2
    have h16 : (3 * N + 2 * δ) ^ 2 ≤ 18 * N ^ 2 + δ := by
      nlinarith [sq_nonneg (3 * N - 2 * δ)]
    change _ ≤ 2 * δ - fieldInner (P.frame s) (g τ) (g τ) / 256
    linarith [sq_nonneg N]
  · have h6 := h₂ s (hρ ((min_le_left _ _).trans (min_le_right _ _))).1 q hq
      (hρ ((min_le_left _ _).trans (min_le_right _ _))).2 (x τ) (hx τ)
    rw [hF (hI τ hτ).1]
    refine h6.trans ?_
    have h7 : P.slopeNorm s (x τ) (q (x τ)) ^ 2 ≤ 4 * fieldInner (P.frame s) (g τ) (g τ) :=
      fieldNorm_zero_sq_le_fieldInner (P.isLocalFrameOn s) (hg τ)
    nlinarith [hk τ]

/-- **Rests.**  While a line rests, however long, the functional of a near time grows by at most `ε`
along solutions. -/
theorem exists_forall_functional_le (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p v}, (P.comp hσ).IsLineSolution p v → ∀ {s q} {a b : ℝ}, a ≤ b →
      ‖s - t‖ ≤ ρ → (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) →
      P.IsRest σ p s q (Icc a b) →
        (P.datum t).functional (P.transfer s t ((P.comp hσ).slice v b)) ≤
          (P.datum t).functional (P.transfer s t ((P.comp hσ).slice v a)) + ε := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_forall_rest t (show 0 < ε / 5 by positivity)
  refine ⟨ρ, hρ, fun {σ} hσ {p v} hv {s q a b} hab hs hn hq => ?_⟩
  have h1 := h hσ hv hq.1 hs hn
  have hI {c d : ℝ} (hc : a ≤ c) (hd : d ≤ b) : ∀ τ ∈ Icc c d, σ τ = s ∧ p τ = q :=
    fun τ hτ => hq.2 τ ⟨hc.trans hτ.1, hτ.2.trans hd⟩
  suffices h2 : (P.datum t).value (P.transfer s t ((P.comp hσ).slice v b)) 0 ≤
      (P.datum t).value (P.transfer s t ((P.comp hσ).slice v a)) 0 + ε by
    simp only [SliceDatum.value] at h2
    linarith
  rcases le_or_gt b (a + 5) with hb | hb
  · have h2 := (h1 a b hab (hI le_rfl le_rfl)).1
    nlinarith
  · have h2 := (h1 a (a + 1) (by linarith) (hI le_rfl (by linarith))).1
    have h3 := (((h1 (a + 1) (a + 2) (by linarith) (hI (by linarith) (by linarith))).2
      (hI (by linarith) (by linarith))).2 (by ring)).2
    have h4 := ((h1 (a + 2) (b - 2) (by linarith) (hI (by linarith) (by linarith))).2
      (hI (by linarith) (by linarith))).1
    have h5 := (((h1 (b - 2) (b - 1) (by linarith) (hI (by linarith) (by linarith))).2
      (hI (by linarith) (by linarith))).2 (by ring)).1
    have h6 := (h1 (b - 1) b (by linarith) (hI (by linarith) le_rfl)).1
    simp only at h2 h3 h4 h5 h6
    linarith

/-- **The ends.**  The same from and to the limits of a solution. -/
theorem exists_forall_value_le (t : V) {ε : ℝ} (hε : 0 < ε) : ∃ ρ > 0, ∀ {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p v}, (P.comp hσ).IsLineSolution p v → ∀ {s s' q q'}
      (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q)
      (hq' : IsTame (P.datum s').isLocalFrameOn (P.datum s').field q') {a b : ℝ},
      ‖s - t‖ ≤ ρ → (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) → P.IsRest σ p s q (Iic a) →
      ‖s' - t‖ ≤ ρ → (∀ x, IsSmoothField x → P.IsNearForm s' ρ x (q' x)) →
      P.IsRest σ p s' q' (Ici b) → ∀ {R} (hR : 1 ≤ R)
      (hs : ∀ τ < -R, (P.comp hσ).frame τ = P.frame s)
      (hs' : ∀ τ > R, (P.comp hσ).frame τ = P.frame s') {x y}, IsSmoothField x → IsSmoothField y →
        SpincBundle.IsAsymptotic ((P.comp hσ).lineEnds (Q := P) rfl hR hs hs' hq hq').toEnd v (fun
          | .inl _ => x
          | .inr _ => y) →
          (P.datum t).value (P.transfer s t ((P.comp hσ).slice v a)) 0 ≤
            ((P.datum s).perturb hq).value x 0 + ε ∧
          ((P.datum s').perturb hq').value y 0 ≤
            (P.datum t).value (P.transfer s' t ((P.comp hσ).slice v b)) 0 + ε := by
  obtain ⟨ρ, hρ, h⟩ := P.exists_forall_rest t (show 0 < ε / 2 by positivity)
  refine ⟨ρ, hρ, ?_⟩
  intro σ hσ p v hv s s' q q' hq hq' a b ht hn hI ht' hn' hI' R hR hs hs' x y hx hy hxy
  have h1 := h hσ hv hq ht hn
  have h2 := h hσ hv hq' ht' hn'
  let W := (P.comp hσ).lineEnds (Q := P) rfl hR hs hs' hq hq'
  let c := (((P.comp hσ).datum 0).pathEquiv.symm v).1
  have h0 (t : V) (r : ℝ) (p : ℝ × Y) : v (p.1 + r, p.2) = (P.datum t).pathEquiv
      (fun τ => c (τ + r), fun τ => (P.comp hσ).slice v (τ + r)) p := by
    rw [pathEquiv_datum (P := P.comp hσ) (Q := P) rfl t 0]
    exact (congrFun (((P.comp hσ).datum 0).pathEquiv.apply_symm_apply v) (p.1 + r, p.2)).symm
  have hl (τ : ℝ) : (SpincBundle.Ends.toEnd W (.inl ())).slice v τ =
      (P.comp hσ).slice v (τ + -1 * R) :=
    ((SpincBundle.Ends.toEnd W (.inl ())).time_slice_eq (c := fun τ => c (τ + -1 * R))
      (z := fun τ => (P.comp hσ).slice v (τ + -1 * R)) fun y => h0 s (-1 * R) (τ, y)).2
  have hr (τ : ℝ) : (SpincBundle.Ends.toEnd W (.inr ())).slice v τ =
      (P.comp hσ).slice v (τ + 1 * R) :=
    ((SpincBundle.Ends.toEnd W (.inr ())).time_slice_eq (c := fun τ => c (τ + 1 * R))
      (z := fun τ => (P.comp hσ).slice v (τ + 1 * R)) fun y => h0 s' (1 * R) (τ, y)).2
  constructor
  · have hJ {c d : ℝ} (hd : d ≤ a) : ∀ τ ∈ Icc c d, σ τ = s ∧ p τ = q :=
      fun τ hτ => hI.2 τ (hτ.2.trans hd)
    have h3 := (h1 (a - 1) a (by linarith) (hJ le_rfl)).1
    have h4 := (((h1 (a - 2) (a - 1) (by linarith) (hJ (by linarith))).2
      (hJ (by linarith))).2 (by ring)).1
    have h5 : ((P.datum s).perturb hq).functional ((P.comp hσ).slice v (a - 2)) ≤
        ((P.datum s).perturb hq).functional x := by
      obtain ⟨r, δ, hδ, h5⟩ := hxy.2 (.inl ())
      refine ge_of_tendsto (h5.tendsto_functional hδ hv.isField.1 hx) ?_
      filter_upwards [eventually_ge_atTop (2 - a - R)] with u hu
      have h6 := ((h1 (-1 * u + -1 * R) (a - 2) (by linarith) (hJ (by linarith))).2
        (hJ (by linarith))).1
      simp only [SliceDatum.value] at h6
      exact (by linarith : _ ≤ _).trans_eq
        (congrArg ((P.datum s).perturb hq).functional (hl (-1 * u)).symm)
    simp only [SliceDatum.value] at h3 h4 ⊢
    linarith
  · have hJ {c d : ℝ} (hc : b ≤ c) : ∀ τ ∈ Icc c d, σ τ = s' ∧ p τ = q' :=
      fun τ hτ => hI'.2 τ (hc.trans hτ.1)
    have h3 := (h2 b (b + 1) (by linarith) (hJ le_rfl)).1
    have h4 := (((h2 (b + 1) (b + 2) (by linarith) (hJ (by linarith))).2
      (hJ (by linarith))).2 (by ring)).2
    have h5 : ((P.datum s').perturb hq').functional y ≤
        ((P.datum s').perturb hq').functional ((P.comp hσ).slice v (b + 2)) := by
      obtain ⟨r, δ, hδ, h5⟩ := hxy.2 (.inr ())
      refine le_of_tendsto (h5.tendsto_functional hδ hv.isField.1 hy) ?_
      filter_upwards [eventually_ge_atTop (b + 2 - R)] with u hu
      have h6 := ((h2 (b + 2) (1 * u + 1 * R) (by linarith) (hJ (by linarith))).2
        (hJ (by linarith))).1
      simp only [SliceDatum.value] at h6
      exact (congrArg ((P.datum s').perturb hq').functional (hr (1 * u))).trans_le (by linarith)
    simp only [SliceDatum.value] at h3 h4 ⊢
    linarith

end FurtherProofs.MonopoleKnot.DataPath
