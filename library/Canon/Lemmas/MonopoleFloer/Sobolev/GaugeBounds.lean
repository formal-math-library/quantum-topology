/-
Gauge transforms of pairs depend continuously on the function and the pair in the Sobolev norms.
-/
import Canon.Lemmas.MonopoleFloer.Push.GlobalGauge
import Canon.Lemmas.MonopoleFloer.Push.Nearby

/-!
# Gauge transforms in the Sobolev norms

The gauge transformation `exp (i f)` of a pair is a Lipschitz function of `f` in `L²_{k+1}` and of
the pair in `L²_k`, on bounded sets.

## Main results

* `MonopoleFloer.exists_fieldNorm_gaugeField_exp_sub_le`: the bound.
* `MonopoleFloer.eventually_isNear_gauge`: gauge transforms of points that are near each other.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed
open SeibergWitten (contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Gauge transforms are Lipschitz** in the function and the pair, on bounded sets. -/
theorem exists_fieldNorm_gaugeField_exp_sub_le {k : ℕ} (hk : 2 ≤ k) (R : ℝ) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (p p' : Field Y) (f f' : Y → ℝ), IsSmoothField p →
      IsSmoothField p' → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f' →
      fieldNorm e k p ≤ R → jetNorm e (k + 1) f' ≤ R → jetNorm e (k + 1) (f - f') ≤ δ →
        fieldNorm e k (gaugeField he u (fun y => Complex.exp (f y * Complex.I)) p -
          gaugeField he u (fun y => Complex.exp (f' y * Complex.I)) p') ≤
            C * (fieldNorm e k (p - p') + jetNorm e (k + 1) (f - f')) := by
  have hn := contMDiff_direction he u hu hu0
  have h0 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hexp {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      (fun y => Complex.exp (f y * Complex.I)) ∈ gaugeGroup Y := by
    simpa using exp_mem_gaugeGroup hf 1
  obtain ⟨C₁, hC₁⟩ := exists_fieldNorm_orbitDirection_le (he := he) hn h0 hk
  obtain ⟨δ, hδ, C₂, hC₂, h2⟩ := exists_fieldNorm_gaugeField_sub_le (he := he) hn h0 hk
  obtain ⟨C₃, hC₃, h3⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 k (|C₁| * |R|)
  refine ⟨δ, hδ, C₃ * (1 + C₂ * (δ + |R|) + |C₁|), by positivity, fun p p' f f' hp hp' hf hf'
    hpR hfR hfδ => ?_⟩
  set h := f - f'
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (-h) := (hf.sub hf').neg
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := hf.sub hf'
  have hjh : jetNorm e (k + 1) (-h) ≤ jetNorm e (k + 1) h := by
    have h4 := jetNorm_clm_le he (-ContinuousLinearMap.id ℝ ℝ) (k + 1) hh'
    rw [norm_neg, ContinuousLinearMap.norm_id, one_mul] at h4
    exact h4
  set J := jetNorm e (k + 1) h
  have hJ : 0 ≤ J := jetNorm_nonneg _ _
  -- the small gauge transformation
  set o := orbitDirection he u 0 (-h)
  have ho : IsSmoothField o := isSmoothField_orbitDirection hh hn h0
  set P := gaugeField he u (fun y => Complex.exp (h y * Complex.I)) p
  have hP : IsSmoothField P := isSmoothField_gaugeField hn (hexp hh') hp
  have h4 : fieldNorm e k (P - p) ≤ (C₂ * (δ + |R|) + |C₁|) * J := by
    have h5 := h2 (p - o) (-h) (isSmoothField_sub hp ho) hh (hjh.trans hfδ)
    rw [add_sub_cancel, zero_add, sub_zero] at h5
    simp only [Pi.neg_apply, neg_one_mul, neg_neg] at h5
    have h6 := fieldNorm_add_le he k (isSmoothField_sub hP (isSmoothField_sub hp ho))
      (isSmoothField_smul ho (-1))
    rw [fieldNorm_smul he k ho, abs_neg, abs_one, one_mul, neg_one_smul] at h6
    have h7 : P - (p - o) + -o = P - p := by abel
    rw [h7] at h6
    have h8 : fieldNorm e k o ≤ |C₁| * J :=
      (hC₁ _ hh).trans (mul_le_mul (le_abs_self _) hjh (jetNorm_nonneg _ _) (abs_nonneg _))
    have h9 : C₂ * jetNorm e (k + 1) (-h) * (jetNorm e (k + 1) (-h) + fieldNorm e k p) ≤
        C₂ * J * (δ + |R|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hjh hC₂) (add_le_add (hjh.trans hfδ)
        (hpR.trans (le_abs_self R))) (add_nonneg (jetNorm_nonneg _ _) (Real.sqrt_nonneg _))
          (by positivity)
    linarith
  -- the other one
  have h5 : gaugeField he u (fun y => Complex.exp (f y * Complex.I)) p =
      gaugeField he u (fun y => Complex.exp (f' y * Complex.I)) P := by
    rw [gaugeField_gaugeField hu0 (hexp hf') (hexp hh')]
    congr 1
    funext y
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    simp [h]
  have h6 := gaugeField_add_smul (he := he) (u := u) (g := fun y => Complex.exp (f' y * Complex.I))
    p' (P - p') 1
  rw [one_smul, one_smul, add_sub_cancel] at h6
  rw [h5, h6, add_sub_cancel_left]
  have h7 : fieldNorm e k (gaugeField he u (fun y => Complex.exp (f' y * Complex.I)) 0) ≤
      |C₁| * |R| := by
    have h8 := gaugeField_exp (he := he) (u := u) hf' 0 1
    have h9 : orbitPath he u 0 f' 1 = orbitDirection he u 0 f' := by
      refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
      · simp [orbitPath, orbitDirection]
      · simp [orbitPath, orbitDirection, SeibergWitten.spinorSMul]
    simp only [one_mul] at h8
    rw [h8, h9]
    exact (hC₁ _ hf').trans (mul_le_mul (le_abs_self _) (hfR.trans (le_abs_self R))
      (jetNorm_nonneg _ _) (abs_nonneg _))
  have h8 : fieldNorm e k (0 : Field Y) ≤ |C₁| * |R| := by
    have h9 := fieldNorm_smul he k h0 0
    rw [zero_smul, abs_zero, zero_mul] at h9
    rw [h9]
    positivity
  refine (h3 _ (hexp hf') 0 h0 h8 h7 _ (isSmoothField_sub hP hp')).trans ?_
  have h9 := fieldNorm_add_le he k (isSmoothField_sub hP hp) (isSmoothField_sub hp hp')
  rw [sub_add_sub_cancel] at h9
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h9.trans ?_) hC₃
  have h10 : 0 ≤ (C₂ * (δ + |R|) + |C₁|) * fieldNorm e k (p - p') :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  linarith

/-- Gauge transforms of pairs that are close are close, if the functions are, on bounded sets. -/
theorem eventually_fieldNorm_gaugeField_exp_sub_lt {α : Type*} {l : Filter α} {k : ℕ} (hk : 2 ≤ k)
    {p p' : α → Field Y} {f f' : α → Y → ℝ} {R : ℝ} (hp : ∀ a, IsSmoothField (p a))
    (hp' : ∀ a, IsSmoothField (p' a)) (hf : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f a))
    (hf' : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f' a))
    (hR : ∀ᶠ a in l, fieldNorm e k (p a) ≤ R ∧ jetNorm e (k + 1) (f a) ≤ R)
    (h : ∀ r > 0, ∀ᶠ a in l, fieldNorm e k (p' a - p a) < r ∧ jetNorm e (k + 1) (f' a - f a) < r)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ a in l,
      fieldNorm e k (gaugeField he u (fun y => Complex.exp (f' a y * Complex.I)) (p' a) -
        gaugeField he u (fun y => Complex.exp (f a y * Complex.I)) (p a)) < r := by
  obtain ⟨δ, hδ, C, hC, h1⟩ :=
    exists_fieldNorm_gaugeField_exp_sub_le (he := he) hu hu0 hk (R + 1)
  filter_upwards [hR, h 1 one_pos, h (min δ (r / (2 * (C + 1)))) (by positivity)] with a h2 h3 h4
  have h5 := fieldNorm_add_le he k (hp a) (isSmoothField_sub (hp' a) (hp a))
  rw [add_sub_cancel] at h5
  refine (h1 _ _ _ _ (hp' a) (hp a) (hf' a) (hf a) (by linarith) (by linarith)
    (h4.2.le.trans (min_le_left _ _))).trans_lt ?_
  have h6 := add_lt_add (h4.1.trans_le (min_le_right _ _)) (h4.2.trans_le (min_le_right _ _))
  have h7 : r / (2 * (C + 1)) + r / (2 * (C + 1)) = r / (C + 1) := by
    field_simp
    ring
  rw [h7, lt_div_iff₀ (by positivity)] at h6
  nlinarith [Real.sqrt_nonneg (1 : ℝ)]

/-- **Gauge transforms of points that are near each other** are near each other, if the functions
are, on bounded sets. -/
theorem eventually_isNear_gauge {α : Type*} {l : Filter α} {k : ℕ} (hk : 2 ≤ k)
    {c c' : α → BlownUp Y} {f f' : α → Y → ℝ} {R : ℝ} (hc : ∀ a, IsConfiguration e (c a))
    (hc' : ∀ a, IsConfiguration e (c' a)) (hf : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f a))
    (hf' : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f' a))
    (hR : ∀ᶠ a in l, fieldNorm e k ((c a).form, (c a).spinor) ≤ R ∧ jetNorm e (k + 1) (f a) ≤ R)
    (h : ∀ r > 0, ∀ᶠ a in l, IsNear e k r (c a) (c' a) ∧ jetNorm e (k + 1) (f' a - f a) < r)
    {r : ℝ} (hr : 0 < r) : ∀ᶠ a in l, IsNear e k r
      ((c a).gauge he u fun y => Complex.exp (f a y * Complex.I))
      ((c' a).gauge he u fun y => Complex.exp (f' a y * Complex.I)) :=
  (eventually_fieldNorm_gaugeField_exp_sub_lt hu hu0 hk (fun a => (hc a).1) (fun a => (hc' a).1) hf
    hf' hR (fun r hr => (h r hr).mono fun _ h => ⟨h.1.1, h.2⟩) hr).and (h r hr) |>.mono
      fun _ h => ⟨h.1, h.2.1.2⟩

end MonopoleFloer
