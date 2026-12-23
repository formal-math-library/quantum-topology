/-
Separation of directions by a chord and by fixed directions.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.VertexSet
import Mathlib.Topology.Order.IntermediateValue

/-!
# Separation of deep directions

Tools for the circle of deep directions: Ptolemy's identity for areas, first points of finite
arcs, finiteness of translates under every bound and vertices on both sides of fixed directions.

## Main definitions and results

* `LowDimensionalTopology.Lerf.PlaneVec.Separates`: two directions separate two others.
* `LowDimensionalTopology.Lerf.PlaneVec.abs_det₂_mul_of_cyc`: Ptolemy's identity.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.finite_abs_det₂_le`: translates leave every bound.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_vertex_det₂_act_neg`: vertices on both sides.
-/

open Set Filter Topology MulAction
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec

/-- The directions of `u` and `v` separate those of `a` and `b`. -/
def Separates (u v a b : ℝ × ℝ) : Prop :=
  det₂ u a * det₂ a v * (det₂ u b * det₂ b v) < 0

variable {a b c d p u v w y : ℝ × ℝ}

theorem separates_of_cyc (h₁ : Cyc u a v) (h₂ : Cyc v b u) : Separates u v a b := by
  simp only [Cyc, det₂_comm v b, det₂_comm v u, det₂_comm b u] at h₁ h₂
  simp only [Separates]
  nlinarith [mul_pos h₁ h₂, sq_nonneg (det₂ u v)]

theorem Separates.swap (h : Separates u v a b) : Separates u v b a := by
  simp only [Separates] at h ⊢; linarith

theorem separates_smul {r s m n : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hm : m ≠ 0) (hn : n ≠ 0) :
    Separates (r • u) (s • v) (m • a) (n • b) ↔ Separates u v a b := by
  simp only [Separates, det₂_smul_left, det₂_smul_right]
  rw [show m * (r * det₂ u a) * (s * (m * det₂ a v)) * (n * (r * det₂ u b) * (s * (n * det₂ b v))) =
    (r * s * m * n) ^ 2 * (det₂ u a * det₂ a v * (det₂ u b * det₂ b v)) by ring]
  exact mul_neg_iff.trans ⟨fun h => (h.resolve_right fun h' =>
    (sq_nonneg _).not_gt h'.1).2, fun h => Or.inl ⟨pow_two_pos_of_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hs) hm) hn), h⟩⟩

theorem abs_det₂_mul_of_cyc (h₁ : Cyc a c b) (h₂ : Cyc b d a) :
    |det₂ a b| * |det₂ c d| = |det₂ a c| * |det₂ b d| + |det₂ a d| * |det₂ b c| := by
  have h : det₂ a c * det₂ b d * (det₂ a d * det₂ b c) < 0 := by
    simp only [Cyc, det₂_comm c b, det₂_comm d a, det₂_comm b a] at h₁ h₂
    nlinarith [mul_pos h₁ h₂, sq_nonneg (det₂ a b)]
  rw [← abs_mul, ← abs_mul, ← abs_mul, ← abs_neg (det₂ a d * det₂ b c),
    show det₂ a b * det₂ c d = det₂ a c * det₂ b d + -(det₂ a d * det₂ b c) by
      rw [det₂_mul_det₂ a b c d]; ring]
  rw [abs_add_eq_add_abs_iff]
  rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.le, by linarith⟩
  · exact Or.inr ⟨h1.le, by linarith⟩

theorem abs_det₂_mul_of_cyc' (h₁ : Cyc a d b) (h₂ : Cyc b c a) :
    |det₂ a b| * |det₂ c d| = |det₂ a c| * |det₂ b d| + |det₂ a d| * |det₂ b c| := by
  have h := abs_det₂_mul_of_cyc h₁ h₂
  rw [det₂_comm c d, abs_neg, h]; ring

theorem act_act (A : SL(2, ℝ)) (v : ℝ × ℝ) :
    act A (act A v) = (A 0 0 + A 1 1) • act A v - v := by
  refine Prod.ext ?_ ?_ <;>
    simp only [act, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -v.1 * Teichmuller.sl2_det A
  · linear_combination -v.2 * Teichmuller.sl2_det A

/-- The area spanned by a vector and its image has one sign along an orbit's arcs. -/
theorem det₂_act_mul_pos {A : SL(2, ℝ)} (h₁ : Cyc p (act A p) (act A (act A p)))
    (h₂ : Cyc p y (act A p)) : 0 < det₂ y (act A y) * det₂ p (act A p) := by
  set q := act A p with hq
  set τ := A 0 0 + A 1 1
  set D := det₂ p q with hD
  have e : act A q = τ • q - p := act_act A p
  have hq1 : det₂ q (act A q) = D := det₂_act A p q
  have hq2 : det₂ p (act A q) = τ * D := by
    rw [e, hD]; simp only [det₂, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]; ring
  simp only [Cyc, hq1, hq2, ← hD] at h₁ h₂
  have hD0 : D ≠ 0 := fun h => by simp [h] at h₁
  have hy : D • y = det₂ y q • p + det₂ p y • q := by
    simp only [hD, det₂]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  set α := det₂ y q
  set β := det₂ p y
  have hy' : D ^ 2 * det₂ y (act A y) = D * (α ^ 2 + α * β * τ + β ^ 2) := by
    calc D ^ 2 * det₂ y (act A y) = det₂ (D • y) (act A (D • y)) := by
          rw [act_smul, det₂_smul_left, det₂_smul_right]; ring
      _ = _ := by
          rw [hy, act_add, act_smul, act_smul, ← hq, e, hD]
          simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
            Prod.smul_snd, smul_eq_mul]
          ring
  have hτ : 0 < α * β * τ := by
    have := mul_pos h₁ h₂
    rw [show D * D * (τ * D) * (β * α * D) = D ^ 4 * (α * β * τ) by ring] at this
    exact pos_of_mul_pos_right this (by positivity)
  have hpos : 0 < α ^ 2 + α * β * τ + β ^ 2 := by positivity
  refine pos_of_mul_pos_right ?_ (sq_nonneg D)
  rw [← mul_assoc, hy', show D * (α ^ 2 + α * β * τ + β ^ 2) * D =
    D ^ 2 * (α ^ 2 + α * β * τ + β ^ 2) by ring]
  positivity

theorem det₂_act_smul (A : SL(2, ℝ)) (r : ℝ) (v : ℝ × ℝ) :
    det₂ (r • v) (act A (r • v)) = r ^ 2 * det₂ v (act A v) := by
  rw [act_smul, det₂_smul_left, det₂_smul_right]; ring

/-- Going back along a finite arc one finds a first point. -/
theorem exists_first {V : Type*} {f : V → ℝ × ℝ} {x y₀ : V}
    (hfin : {z | Cyc (f x) (f z) (f y₀)}.Finite) :
    ∃ y, (y = y₀ ∨ Cyc (f x) (f y) (f y₀)) ∧ ∀ z, ¬ Cyc (f x) (f z) (f y) := by
  induction hn : {z | Cyc (f x) (f z) (f y₀)}.ncard using Nat.strong_induction_on
      generalizing y₀ with
  | _ n ih =>
  subst hn
  by_cases h : ∃ z, Cyc (f x) (f z) (f y₀)
  · obtain ⟨z, hz⟩ := h
    have hsub : {w | Cyc (f x) (f w) (f z)} ⊂ {w | Cyc (f x) (f w) (f y₀)} :=
      ⟨fun w hw => cyc_trans hw hz, fun h => by
        have := h (a := z) hz
        simp [Cyc, det₂_self] at this⟩
    obtain ⟨y, hy, hy'⟩ := ih _ (ncard_lt_ncard hsub hfin) (hfin.subset hsub.1) rfl
    exact ⟨y, Or.inr (hy.elim (fun e => e ▸ hz) fun h => cyc_trans h hz), hy'⟩
  · exact ⟨y₀, Or.inl rfl, fun z hz => h ⟨z, hz⟩⟩

namespace Lift

/-- Translates of a deep vector leave every bound against a deep vector. -/
theorem finite_abs_det₂_le {G : Type*} [Group G] (L : Lift G) (ha : L.IsDeep a) (hv : L.IsDeep v)
    (C : ℝ) : {g | |det₂ a (act (L.mat g) v)| ≤ C}.Finite := by
  obtain ⟨εa, hεa, hda⟩ := ha
  obtain ⟨εv, hεv, hdv⟩ := hv
  obtain ⟨η, hη, ε', hε', hnear⟩ := L.exists_deep_nhds hεa
  have hσa := hda.sqNorm_pos
  set B := (1 + 1 / η) * C ^ 2 / sqNorm a
  refine ((L.finite_sqNorm_act_le hεv (B / sqNorm v)).union
    (L.finite_deep_deep (lt_min hεv hε'))).subset fun g (hg : _ ≤ C) => ?_
  set x := act (L.mat g) v
  rcases le_or_gt (sqNorm x) B with h | h
  · exact Or.inl ⟨v, hdv, by rwa [div_mul_cancel₀ _ hdv.sqNorm_pos.ne']⟩
  refine Or.inr ⟨v, hdv.mono (min_le_left _ _), ?_⟩
  set α := (a.1 * x.1 + a.2 * x.2) / sqNorm a
  have e1 : sqNorm (x - α • a) = det₂ a x ^ 2 / sqNorm a := by
    rw [eq_div_iff hσa.ne']
    simp only [α, sqNorm, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      det₂]
    have : a.1 ^ 2 + a.2 ^ 2 ≠ 0 := hσa.ne'
    field_simp
    ring
  have e2 : sqNorm (α • a) = sqNorm x - det₂ a x ^ 2 / sqNorm a := by
    rw [eq_sub_iff_add_eq, sqNorm_smul, ← eq_sub_iff_add_eq']
    simp only [α]
    field_simp
    simp only [sqNorm, det₂]
    ring
  have hd : det₂ a x ^ 2 / sqNorm a ≤ C ^ 2 / sqNorm a := by
    refine div_le_div_of_nonneg_right ?_ hσa.le
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hB : B = C ^ 2 / sqNorm a + C ^ 2 / sqNorm a / η := by simp only [B]; ring
  have hC0 : 0 ≤ C ^ 2 / sqNorm a := by positivity
  have hα : α ≠ 0 := fun h0 => by
    rw [h0, zero_smul, show sqNorm (0 : ℝ × ℝ) = 0 from sqNorm_eq_zero.2 rfl] at e2
    have : 0 ≤ C ^ 2 / sqNorm a / η := by positivity
    linarith
  refine (hnear (α • a) x (hda.smul hα) ?_).mono (min_le_right _ _)
  rw [e1, e2]
  refine hd.trans ?_
  calc C ^ 2 / sqNorm a = η * (C ^ 2 / sqNorm a / η) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hη.le

variable {G : Type} [Group G] (L : Lift G)

/-- An element other than one has deep directions on both sides of its fixed directions. -/
theorem exists_vertex_det₂_act_neg (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    {V : Type} [MulAction G V] {vec : V → ℝ × ℝ} (hdeep : ∀ x, L.IsDeep (vec x))
    (hvec : ∀ (g : G) x, ∃ s : ℝ, s ^ 2 = 1 ∧ vec (g • x) = s • act (L.mat g) (vec x))
    {t ε : ℝ} (hε : 0 < ε) (ht : 0 < t) {U : Finset (ℝ × ℝ)}
    (hU : ∀ u ∈ U, ∀ β, |β| ≤ t → L.Deep ε (chart u β))
    (hcov : ∀ z, L.Deep 1 z → ∃ u ∈ U, ∃ α : ℝ, α ≠ 0 ∧ ∃ β, |β| < t ∧ z = α • chart u β)
    (hend : ∀ u ∈ U, ∃ e : V, ∃ r : ℝ, r ≠ 0 ∧ vec e = r • chart u t)
    {g : G} (hg : g ≠ 1) (htr : 2 < |(L.mat g).1.trace|) {x : V}
    (hD : det₂ (vec x) (act (L.mat g) (vec x)) ≠ 0) :
    ∃ v : V, det₂ (vec v) (act (L.mat g) (vec v)) * det₂ (vec x) (act (L.mat g) (vec x)) < 0 := by
  set M := L.mat g
  set p := vec x
  set D := det₂ p (act M p)
  set Qf : ℝ × ℝ → ℝ := fun z => det₂ z (act M z) with hQf
  have hQc : Continuous Qf := by simp only [hQf]; unfold det₂ act; fun_prop
  set τ := M 0 0 + M 1 1 with hτdef
  have hτ : 4 < τ ^ 2 := by
    rw [Matrix.trace_fin_two] at htr
    nlinarith [sq_abs τ, abs_nonneg τ]
  set z := p + (-τ / 2) • act M p
  have hz : Qf z * D < 0 := by
    have e : Qf z = D * (1 - τ ^ 2 / 4) := by
      simp only [hQf, z, act_add, act_smul, act_act, ← hτdef, D]
      simp only [det₂, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [e, show D * (1 - τ ^ 2 / 4) * D = D ^ 2 * (1 - τ ^ 2 / 4) by ring]
    exact mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hD) (by linarith)
  have hz0 : z ≠ 0 := fun h => by simp [hQf, h, det₂] at hz
  have hfix : ∀ w, L.IsDeep w → Qf w ≠ 0 := fun w hw h0 => by
    obtain ⟨r, hr⟩ := exists_smul_of_det₂_eq_zero hw.ne_zero h0
    exact hg (L.eq_one_of_act_eq_smul htor hw hr.symm)
  by_cases hzd : L.IsDeep z
  · obtain ⟨k, hk⟩ := hzd.exists_deep_one
    obtain ⟨u, hu, α, hα, β, hβ, hkz⟩ := hcov _ hk
    obtain ⟨e, r, hr, he⟩ := hend u hu
    set Y : ℝ → ℝ × ℝ := fun s => act (L.mat k⁻¹) (chart u ((1 - s) * β + s * t))
    have hY : ∀ s ∈ Icc (0 : ℝ) 1, L.IsDeep (Y s) := fun s hs => by
      refine IsDeep.act ⟨ε, hε, hU u hu _ ?_⟩ _
      rw [abs_le] at *
      have hb := abs_lt.1 hβ
      constructor <;> nlinarith [hs.1, hs.2]
    have h0 : Qf (Y 0) * D < 0 := by
      obtain ⟨s, hs, hinv⟩ := L.exists_sign_inv_act k
      have e0 : α • Y 0 = s • z := by
        simp only [Y, sub_zero, one_mul, zero_mul, add_zero]
        rw [← act_smul, ← hkz, hinv]
      have e1 : α ^ 2 * Qf (Y 0) = Qf z := by
        simp only [hQf]
        rw [← det₂_act_smul, e0, det₂_act_smul, hs, one_mul]
      rw [← e1, mul_assoc] at hz
      exact neg_of_mul_neg_right hz (sq_nonneg α)
    obtain ⟨s', hs', hv⟩ := hvec k⁻¹ e
    refine ⟨k⁻¹ • e, ?_⟩
    have e1 : vec (k⁻¹ • e) = (s' * r) • Y 1 := by
      simp only [Y, sub_self, zero_mul, one_mul, zero_add]
      rw [hv, he, act_smul, smul_smul]
    rw [e1, det₂_act_smul, mul_assoc]
    refine mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero
      (mul_ne_zero (fun h => by simp [h] at hs') hr)) ?_
    by_contra h1
    have hc : ContinuousOn (fun s => Qf (Y s) * D) (Icc 0 1) := by
      refine ((hQc.comp ?_).mul continuous_const).continuousOn
      simp only [Y, chart, turn]; unfold act; fun_prop
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hc ⟨h0.le, not_lt.1 h1⟩
    exact hfix _ (hY s hs) ((mul_eq_zero.1 hs0).resolve_right hD)
  · -- a direction that is not deep is approached by translates
    obtain ⟨εp, hεp, hdp⟩ := hdeep x
    obtain ⟨κ, hκ, hgrow⟩ := L.exists_matNorm_le hεp
    obtain ⟨ζ, hζ, hball⟩ : ∃ ζ > 0, ∀ γ : ℝ, |γ| < ζ → Qf (chart z γ) * D < 0 := by
      have : ∀ᶠ γ in 𝓝 (0 : ℝ), Qf (chart z γ) * D < 0 := by
        refine (((hQc.comp (show Continuous (chart z) by unfold chart; fun_prop)).mul
          continuous_const).continuousAt).eventually_lt continuousAt_const ?_
        simpa [chart] using hz
      obtain ⟨ζ, hζ, h⟩ := Metric.eventually_nhds_iff.1 this
      exact ⟨ζ, hζ, fun γ hγ => h (by simpa [Real.dist_eq] using hγ)⟩
    set δ := min κ (κ * ζ ^ 2 / 2)
    have hδ : 0 < δ := lt_min hκ (by positivity)
    obtain ⟨h, hh⟩ : ∃ h, sqNorm (act (L.mat h) z) < δ * sqNorm z := by
      by_contra hno
      exact hzd ⟨δ, hδ, hz0, fun h => not_lt.1 fun hlt => hno ⟨h, hlt⟩⟩
    obtain ⟨s, hs, hv⟩ := hvec h⁻¹ x
    refine ⟨h⁻¹ • x, ?_⟩
    rw [hv, det₂_act_smul, hs, one_mul]
    set y := act (L.mat h⁻¹) p
    have hσ := hdp.sqNorm_pos
    have hσz : 0 < sqNorm z := (sqNorm_nonneg z).lt_of_ne fun e => hz0 (sqNorm_eq_zero.1 e.symm)
    have hy : 2 * κ * sqNorm p ≤ sqNorm y := by
      refine le_trans ?_ (hgrow p hdp h⁻¹)
      nlinarith [two_le_matNorm (L.mat h⁻¹), mul_pos hκ hσ]
    have hdet : det₂ z y ^ 2 ≤ δ * sqNorm z * sqNorm p := by
      obtain ⟨s₁, hs₁, e⟩ := L.exists_sign_inv_act h⁻¹
      have e2 := e p
      rw [inv_inv] at e2
      rw [← det₂_act (L.mat h) z y, e2, det₂_smul_right, mul_pow, hs₁, one_mul]
      exact (det₂_sq_le _ _).trans (mul_le_mul_of_nonneg_right hh.le (sqNorm_nonneg p))
    set α := (z.1 * y.1 + z.2 * y.2) / sqNorm z
    have hα2 : α ^ 2 * sqNorm z ^ 2 = sqNorm y * sqNorm z - det₂ z y ^ 2 := by
      simp only [α]; field_simp; simp only [sqNorm, det₂]; ring
    have hδκ : δ ≤ κ := min_le_left _ _
    have hα3 : κ * sqNorm p * sqNorm z ≤ α ^ 2 * sqNorm z ^ 2 := by
      rw [hα2]
      nlinarith [mul_le_mul_of_nonneg_right hy hσz.le,
        mul_le_mul_of_nonneg_right hδκ (mul_pos hσz hσ).le]
    have hα : α ≠ 0 := fun h0 => by
      rw [h0, zero_pow two_ne_zero, zero_mul] at hα3
      nlinarith [mul_pos (mul_pos hκ hσ) hσz]
    set β := det₂ z y / sqNorm z
    have hy2 : y = α • chart z (β / α) := by
      rw [chart, smul_add, smul_smul, mul_div_cancel₀ _ hα]
      have : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := hσz.ne'
      refine Prod.ext ?_ ?_ <;> simp only [α, β, sqNorm, det₂, turn, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
    have hlt : |β / α| < ζ := by
      refine abs_lt_of_sq_lt_sq ?_ hζ.le
      rw [div_pow, div_lt_iff₀ (pow_two_pos_of_ne_zero hα), ← mul_lt_mul_iff_of_pos_right
        (pow_two_pos_of_ne_zero hσz.ne'), mul_assoc,
        show β ^ 2 * sqNorm z ^ 2 = det₂ z y ^ 2 by simp only [β]; field_simp]
      have h2 : δ ≤ κ * ζ ^ 2 / 2 := min_le_right _ _
      nlinarith [mul_le_mul_of_nonneg_right h2 (mul_pos hσz hσ).le,
        mul_le_mul_of_nonneg_left hα3 (sq_nonneg ζ), mul_pos (mul_pos hκ (pow_pos hζ 2))
          (mul_pos hσz hσ)]
    rw [hy2, det₂_act_smul, mul_assoc]
    exact mul_neg_of_pos_of_neg (pow_two_pos_of_ne_zero hα) (hball _ hlt)

end Lift

end LowDimensionalTopology.Lerf.PlaneVec
