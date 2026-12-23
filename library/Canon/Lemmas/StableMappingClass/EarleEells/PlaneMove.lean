/-
Compactly supported pushes of the plane.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.Move
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Pushes of the plane

A compact set of the closed upper half plane which meets the real axis inside an interval is
carried below the axis by a diffeomorphism of the plane supported in the union of the upper half
plane and the strip over the interval, below the axis only near a given segment. Such maps are
implanted into surfaces along parametrisations of open sets.

## Main results

* `StableMappingClass.EarleEells.exists_squeeze`: squeezing flows of the line.
* `StableMappingClass.EarleEells.exists_push_down`: the push.
* `StableMappingClass.EarleEells.Move.exists_implantOn`: implanting moves of the plane.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells

/-- A flow of the line, fixed outside `[l, r]`, increasing at each time, which for positive times
squeezes `[A, B]` exponentially to `c`. -/
theorem exists_squeeze {l A c B r : ℝ} (hl : l < A) (hAc : A ≤ c) (hcB : c ≤ B) (hr : B < r) :
    ∃ Θ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t x, x ∉ Icc l r → Θ t x = x) ∧
      (∀ t, StrictMono (Θ t)) ∧
      ∀ t x, 0 ≤ t → x ∈ Icc A B → Θ t x = c + (x - c) * Real.exp (-t) := by
  set ρ : ℝ → ℝ := fun x => Real.smoothTransition ((x - l) / (A - l)) *
    Real.smoothTransition ((r - x) / (r - B))
  set v : ℝ → ℝ := fun x => ρ x * (c - x)
  have hv : ContDiff ℝ ∞ v :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
      (contDiff_const.sub contDiff_id)
  have hv0 : ∀ x ∉ Icc l r, v x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · simp [v, ρ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : x - l ≤ 0) (by linarith : 0 ≤ A - l))]
    · simp [v, ρ, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : r - x ≤ 0) (by linarith : 0 ≤ r - B))]
  have hsupp : HasCompactSupport v := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := l) (b := r)) fun x hx => by_contra fun h => hx (hv0 x h)
  obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  have hinj : ∀ t, Injective (Θ t) := fun t => LeftInverse.injective (g := Θ (-t)) fun x => by
    rw [← hadd, neg_add_cancel, h0]
  refine ⟨Θ, hΘ, h0, hadd, fun t x hx => hfix t x (hv0 x hx), fun t => ?_, fun t x ht hx => ?_⟩
  · have hc : Continuous (Θ t) := (hΘ.continuous.comp (by fun_prop : Continuous fun x => (t, x)))
    rcases hc.strictMono_of_inj (hinj t) with h | h
    · exact h
    · have h1 := hfix t (r + 1) (hv0 _ fun h => by linarith [h.2])
      have h2 := hfix t (r + 2) (hv0 _ fun h => by linarith [h.2])
      have := h (show r + 1 < r + 2 by linarith)
      linarith
  · obtain ⟨K, C, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hsupp
    set γ : ℝ → ℝ := fun s => c + (x - c) * Real.exp (-s)
    have hγ : ∀ s, HasDerivAt γ ((c - γ s)) s := fun s => by
      have h := ((((hasDerivAt_id s).neg).exp).const_mul (x - c)).const_add c
      exact h.congr_deriv (by simp [γ])
    have hmem : ∀ s ∈ Icc (0 : ℝ) t, γ s ∈ Icc A B := by
      intro s hs
      have e1 := Real.exp_le_one_iff.2 (show -s ≤ 0 by linarith [hs.1])
      have e0 := (Real.exp_pos (-s)).le
      constructor <;> simp only [γ] <;> rcases le_total x c with h | h <;>
        nlinarith [hx.1, hx.2]
    have hρ : ∀ y ∈ Icc A B, v y = c - y := by
      intro y hy
      simp [v, ρ, Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith : 0 < A - l)).2 (by linarith [hy.1] : A - l ≤ y - l)),
        Real.smoothTransition.one_of_one_le
        ((one_le_div (by linarith : 0 < r - B)).2 (by linarith [hy.2] : r - B ≤ r - y))]
    have heq := ODE_solution_unique (v := fun _ => v) (fun _ => hK)
      (f := fun s => Θ s x) (g := γ) (a := 0) (b := t)
      (continuous_iff_continuousAt.2 fun s => (hd s x).continuousAt).continuousOn
      (fun s _ => (hd s x).hasDerivWithinAt)
      (continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt).continuousOn
      (fun s hs => by
        rw [hρ _ (hmem s (Ico_subset_Icc_self hs))]
        exact (hγ s).hasDerivWithinAt)
      (by simp [γ, h0])
    exact heq ⟨ht, le_rfl⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A diffeomorphism of the plane with compact support is a constant move. -/
theorem exists_constMove {F G : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hGF : ∀ z, G (F z) = z) (hFG : ∀ z, F (G z) = z) {K : Set ℂ} (hK : IsCompact K)
    (hfix : ∀ z ∉ K, F z = z) :
    ∃ f : Move 𝓘(ℝ, ℂ) P ℂ, (∀ p z, f.toFun (p, z) = F z) ∧ ∀ p, ∀ z ∉ K, f.toFun (p, z) = z :=
  ⟨⟨fun q => F q.2, fun q => G q.2, hF.contMDiff.comp contMDiff_snd,
    hG.contMDiff.comp contMDiff_snd, fun _ => hGF, fun _ => hFG, K, hK, fun _ => hfix⟩,
    fun _ _ => rfl, fun _ => hfix⟩

/-- A compact set of the closed upper half plane, meeting the axis inside `(l, r)`, is pushed
below the axis by a move whose support is in the half plane and the strip over `(l, r)` and avoids
a given set below the axis. -/
theorem exists_push_down {l r : ℝ} (hlr : l < r) {C K : Set ℂ} (hC : IsCompact C)
    (hC0 : ∀ z ∈ C, 0 ≤ z.im) (hCI : ∀ z ∈ C, z.im = 0 → z.re ∈ Ioo l r)
    (hK : ∀ x ∈ Ioo l r, ∀ᶠ z in 𝓝 (x : ℂ), z ∉ K) :
    ∃ (f : Move 𝓘(ℝ, ℂ) P ℂ) (B : Set ℂ), IsCompact B ∧
      B ⊆ {z : ℂ | 0 < z.im} ∪ {z | z.re ∈ Ioo l r} ∧ (∀ z ∈ B, z ∈ K → 0 < z.im) ∧
      (∀ p, ∀ z ∉ B, f.toFun (p, z) = z) ∧
      (∀ p, ∀ z ∈ C, (f.toFun (p, z)).im < 0 ∧ (f.toFun (p, z)).re ∈ Ioo l r) ∧
      ∀ p z, z.im < 0 → (f.toFun (p, z)).im < 0 := by
  -- a segment containing the contact with the axis
  set m := (l + r) / 2
  let U : ℕ → Set ℂ := fun n => {z | 0 < z.im} ∪
    {z | z.re ∈ Ioo (m - (r - m) * (1 - 1 / (n + 2))) (m + (r - m) * (1 - 1 / (n + 2)))}
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    (isOpen_lt continuous_const Complex.continuous_im).union
      (isOpen_Ioo.preimage Complex.continuous_re)
  have hUm : Monotone U := by
    intro n k hnk z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    refine Or.inr ?_
    have h1 : (1 : ℝ) / (k + 2) ≤ 1 / (n + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnk 2)
    have h2 : 0 ≤ r - m := by simp only [m]; linarith
    exact Ioo_subset_Ioo (by nlinarith) (by nlinarith) hz
  have hCU : C ⊆ ⋃ n, U n := by
    intro z hz
    rcases (hC0 z hz).eq_or_lt with h | h
    · have hzI := hCI z hz h.symm
      have hrm : 0 < r - m := by simp only [m]; linarith
      set ε := min (z.re - l) (r - z.re) / (r - m) with hε
      have hε0 : 0 < ε := div_pos (lt_min (by linarith [hzI.1]) (by linarith [hzI.2])) hrm
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε0
      refine mem_iUnion.2 ⟨n, Or.inr ?_⟩
      have h1 : (1 : ℝ) / (n + 2) < ε := lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity) (by linarith)) hn
      have h2 : (r - m) * (1 / (n + 2)) < min (z.re - l) (r - z.re) := by
        have := mul_lt_mul_of_pos_left h1 hrm
        rwa [hε, mul_div_cancel₀ _ hrm.ne'] at this
      have h3 := min_le_left (z.re - l) (r - z.re)
      have h4 := min_le_right (z.re - l) (r - z.re)
      have h5 : m - (r - m) = l := by simp only [m]; ring
      constructor <;> nlinarith
    · exact mem_iUnion.2 ⟨0, Or.inl h⟩
  obtain ⟨n, hn⟩ := hC.elim_directed_cover U hUo hCU (directed_of_isDirected_le hUm)
  set k := (r - m) * (1 - 1 / ((n : ℝ) + 2))
  have hk0 : 0 < k := by
    have h1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      have := (n.cast_nonneg : (0 : ℝ) ≤ n)
      linarith
    exact mul_pos (by simp only [m]; linarith) (by linarith)
  have hkr : k < r - m := by
    have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have h2 : 0 < r - m := by simp only [m]; linarith
    simp only [k]
    nlinarith
  set c₁ := m - (k + (r - m)) / 2
  set d₁ := m + (k + (r - m)) / 2
  have hseg : Icc c₁ d₁ ⊆ Ioo l r := fun x hx => by
    simp only [c₁, d₁, m] at hx hkr ⊢
    constructor <;> linarith [hx.1, hx.2]
  -- heights
  obtain ⟨η, hη, hCη⟩ : ∃ η > 0, ∀ z ∈ C, z.im < η → z.re ∈ Icc (m - k) (m + k) := by
    set C' := C ∩ {z : ℂ | z.re ∈ Ioo (m - k) (m + k)}ᶜ
    have hC' : IsCompact C' :=
      hC.inter_right (isOpen_Ioo.preimage Complex.continuous_re).isClosed_compl
    rcases C'.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz _ => Ioo_subset_Icc_self <| by_contra fun h =>
        Set.notMem_empty z (he ▸ ⟨hz, h⟩)⟩
    obtain ⟨z₀, hz₀, hmin⟩ :=
      hC'.exists_isMinOn hne Complex.continuous_im.continuousOn
    refine ⟨z₀.im, (hn hz₀.1).resolve_right hz₀.2, fun z hz hlt => Ioo_subset_Icc_self <|
      by_contra fun h => absurd (hmin ⟨hz, h⟩) (not_le.2 hlt)⟩
  obtain ⟨δ, hδ, hδK⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_thickening_subset_open
    (isOpen_interior (s := Kᶜ)) (s := (fun x : ℝ => (x : ℂ)) '' Icc c₁ d₁) fun z ⟨x, hx, e⟩ =>
      mem_interior_iff_mem_nhds.2 (e ▸ hK x (hseg hx))
  obtain ⟨N, hN⟩ := hC.isBounded.subset_closedBall 0
  set M := |N| + |m| + k + 1
  have hre : ∀ z ∈ C, |z.re| ≤ |N| ∧ |z.im| ≤ |N| := fun z hz => by
    have h : ‖z‖ ≤ |N| := (mem_closedBall_zero_iff.1 (hN hz)).trans (le_abs_self N)
    exact ⟨(Complex.abs_re_le_norm z).trans h, (Complex.abs_im_le_norm z).trans h⟩
  have hM : 0 < M := by positivity
  -- the horizontal squeeze
  have hNm := abs_nonneg N
  obtain ⟨Θ, hΘ, hΘ0, hΘadd, hΘfix, -, hΘlin⟩ :=
    exists_squeeze (l := -(M + 1)) (A := -M) (c := m) (B := M) (r := M + 1) (by linarith)
      (by linarith [neg_abs_le m, hk0]) (by linarith [le_abs_self m, hk0]) (by linarith)
  set T := max 0 (Real.log (2 * M / k))
  have hTk : 2 * M * Real.exp (-T) ≤ k := by
    have h1 : Real.exp (Real.log (2 * M / k)) ≤ Real.exp T :=
      Real.exp_le_exp.2 (le_max_right _ _)
    rw [Real.exp_log (by positivity), div_le_iff₀ hk0] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos T)]
    linarith
  set β : ℝ → ℝ := fun y => T * (Real.smoothTransition ((y - η / 4) / (η / 4)) *
    Real.smoothTransition (|N| + 2 - y))
  have hβ : ContDiff ℝ ∞ β := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)))
  have hβ0 : ∀ y, y ∉ Icc (η / 4) (|N| + 2) → β y = 0 := by
    intro y hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    rcases hy with h | h
    · simp [β, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : y - η / 4 ≤ 0) (by linarith : 0 ≤ η / 4))]
    · simp [β, Real.smoothTransition.zero_of_nonpos (x := |N| + 2 - y) (by linarith)]
  let F₁ : ℂ → ℂ := fun z => ⟨Θ (β z.im) z.re, z.im⟩
  let G₁ : ℂ → ℂ := fun z => ⟨Θ (-β z.im) z.re, z.im⟩
  have hsm : ∀ (a b : ℂ → ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ (fun z => (⟨a z, b z⟩ : ℂ)) := fun a b ha hb =>
    Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
  have hF₁ : ContDiff ℝ ∞ F₁ := hsm _ _
    (hΘ.comp ((hβ.comp Complex.imCLM.contDiff).prodMk Complex.reCLM.contDiff))
    Complex.imCLM.contDiff
  have hG₁ : ContDiff ℝ ∞ G₁ := hsm _ _
    (hΘ.comp (((hβ.comp Complex.imCLM.contDiff).neg).prodMk Complex.reCLM.contDiff))
    Complex.imCLM.contDiff
  set B₁ : Set ℂ := (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) ''
    (Icc (-(M + 1)) (M + 1) ×ˢ Icc (η / 4) (|N| + 2))
  have hcx : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous
  have hfix₁ : ∀ z ∉ B₁, F₁ z = z := by
    intro z hz
    refine Complex.ext ?_ rfl
    change Θ (β z.im) z.re = z.re
    by_cases h : z.re ∈ Icc (-(M + 1)) (M + 1)
    · rw [hβ0 _ fun h' => hz ⟨(z.re, z.im), ⟨h, h'⟩, rfl⟩, hΘ0]
    · exact hΘfix _ _ h
  -- the vertical push
  set η₁ := δ
  obtain ⟨Ψ, hΨ, hΨ0, hΨadd, hΨfix, hΨmono, hΨlin⟩ :=
    exists_squeeze (l := -η₁ / 2) (A := -η₁ / 4) (c := -η₁ / 4) (B := |N| + 1)
      (r := |N| + 2) (by linarith) le_rfl (by linarith) (by linarith)
  set S := max 0 (Real.log ((|N| + 1 + η₁) / (η₁ / 8)))
  have hS : (|N| + 1 + η₁) * Real.exp (-S) ≤ η₁ / 8 := by
    have h1 : Real.exp (Real.log ((|N| + 1 + η₁) / (η₁ / 8))) ≤ Real.exp S :=
      Real.exp_le_exp.2 (le_max_right _ _)
    rw [Real.exp_log (by positivity), div_le_iff₀ (by positivity)] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos S)]
    linarith
  set w := (r - m - k) / 2
  have hw : 0 < w := by simp only [w]; linarith
  set α : ℝ → ℝ := fun x => S * (Real.smoothTransition ((x - c₁) / w) *
    Real.smoothTransition ((d₁ - x) / w))
  have hα : ContDiff ℝ ∞ α := contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
  have hα0 : ∀ x, x ∉ Icc c₁ d₁ → α x = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · simp [α, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : x - c₁ ≤ 0) hw.le)]
    · simp [α, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : d₁ - x ≤ 0) hw.le)]
  have hαnn : ∀ x, 0 ≤ α x := fun x => mul_nonneg (le_max_left _ _)
    (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  let F₂ : ℂ → ℂ := fun z => ⟨z.re, Ψ (α z.re) z.im⟩
  let G₂ : ℂ → ℂ := fun z => ⟨z.re, Ψ (-α z.re) z.im⟩
  have hF₂ : ContDiff ℝ ∞ F₂ := hsm _ _ Complex.reCLM.contDiff
    (hΨ.comp ((hα.comp Complex.reCLM.contDiff).prodMk Complex.imCLM.contDiff))
  have hG₂ : ContDiff ℝ ∞ G₂ := hsm _ _ Complex.reCLM.contDiff
    (hΨ.comp (((hα.comp Complex.reCLM.contDiff).neg).prodMk Complex.imCLM.contDiff))
  set B₂ : Set ℂ := (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) ''
    (Icc c₁ d₁ ×ˢ Icc (-η₁ / 2) (|N| + 2))
  have hfix₂ : ∀ z ∉ B₂, F₂ z = z := by
    intro z hz
    refine Complex.ext rfl ?_
    change Ψ (α z.re) z.im = z.im
    by_cases h : z.im ∈ Icc (-η₁ / 2) (|N| + 2)
    · rw [hα0 _ fun h' => hz ⟨(z.re, z.im), ⟨h', h⟩, rfl⟩, hΨ0]
    · exact hΨfix _ _ h
  have hgf : ∀ z, (G₁ ∘ G₂) ((F₂ ∘ F₁) z) = z := fun z => by
    refine Complex.ext ?_ ?_ <;> simp [F₁, G₁, F₂, G₂, ← hΨadd, ← hΘadd, hΨ0, hΘ0]
  have hfg : ∀ z, (F₂ ∘ F₁) ((G₁ ∘ G₂) z) = z := fun z => by
    refine Complex.ext ?_ ?_ <;> simp [F₁, G₁, F₂, G₂, ← hΨadd, ← hΘadd, hΨ0, hΘ0]
  have hBc : IsCompact (B₁ ∪ B₂) := ((isCompact_Icc.prod isCompact_Icc).image hcx).union
    ((isCompact_Icc.prod isCompact_Icc).image hcx)
  have hfix : ∀ z ∉ B₁ ∪ B₂, (F₂ ∘ F₁) z = z := fun z hz => by
    rw [mem_union, not_or] at hz
    rw [comp_apply, hfix₁ z hz.1, hfix₂ z hz.2]
  obtain ⟨f, hf, hfB⟩ := exists_constMove (P := P) (hF₂.comp hF₁) (hG₁.comp hG₂) hgf hfg hBc hfix
  refine ⟨f, B₁ ∪ B₂, ((isCompact_Icc.prod isCompact_Icc).image hcx).union
    ((isCompact_Icc.prod isCompact_Icc).image hcx), ?_, ?_, hfB, fun p z hz => ?_,
    fun p z hz => ?_⟩
  · rintro z (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl (lt_of_lt_of_le (by linarith : 0 < η / 4) hq.2.1)
    · exact Or.inr (hseg hq.1)
  · rintro z (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) hzK
    · exact lt_of_lt_of_le (by linarith : 0 < η / 4) hq.2.1
    · by_contra hle
      push Not at hle
      refine interior_subset (hδK ?_) hzK
      rw [Metric.mem_thickening_iff]
      refine ⟨(q.1 : ℂ), ⟨q.1, hq.1, rfl⟩, ?_⟩
      rw [Complex.dist_eq_re_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, sub_self, sub_zero]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_of_nonpos hle]
      linarith [hq.2.1]
  · rw [hf]
    obtain ⟨hx, hy⟩ := hre z hz
    have hzM : z.re ∈ Icc (-M) M :=
      ⟨by linarith [neg_abs_le z.re, abs_nonneg m], by linarith [le_abs_self z.re, abs_nonneg m]⟩
    -- after the squeeze the point lies over the segment
    have hz1 : Θ (β z.im) z.re ∈ Icc (m - k) (m + k) := by
      have hβnn : 0 ≤ β z.im := mul_nonneg (le_max_left _ _)
        (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
      rw [hΘlin _ _ hβnn hzM]
      have he0 := (Real.exp_pos (-β z.im)).le
      by_cases hlow : z.im < η
      · have he1 := Real.exp_le_one_iff.2 (show -β z.im ≤ 0 by linarith)
        have := hCη z hz hlow
        constructor <;> rcases le_total z.re m with h | h <;> nlinarith [this.1, this.2]
      · push Not at hlow
        have hβT : β z.im = T := by
          simp only [β]
          rw [Real.smoothTransition.one_of_one_le
            ((one_le_div (by linarith)).2 (by linarith)), Real.smoothTransition.one_of_one_le
            (by linarith [le_abs_self z.im]), mul_one, mul_one]
        rw [hβT] at he0 ⊢
        have hb : |z.re - m| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [abs_nonneg m, hk0.le])
        have := abs_le.1 hb
        constructor <;> nlinarith
    have hαS : α (Θ (β z.im) z.re) = S := by
      simp only [α]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hw).2
          (by simp only [c₁, w]; linarith [hz1.1])),
        Real.smoothTransition.one_of_one_le ((one_le_div hw).2
          (by simp only [d₁, w]; linarith [hz1.2])), mul_one, mul_one]
    refine ⟨?_, hseg ⟨by simp only [F₁, F₂, comp_apply, c₁]; linarith [hz1.1],
      by simp only [F₁, F₂, comp_apply, d₁]; linarith [hz1.2]⟩⟩
    change Ψ (α (Θ (β z.im) z.re)) z.im < 0
    have hzI : z.im ∈ Icc (-η₁ / 4) (|N| + 1) :=
      ⟨by linarith [hC0 z hz], by linarith [le_abs_self z.im]⟩
    rw [hαS, hΨlin S _ (le_max_left _ _) hzI]
    have he0 := (Real.exp_pos (-S)).le
    have := mul_le_mul_of_nonneg_right
      (show z.im - -η₁ / 4 ≤ |N| + 1 + η₁ by linarith [hzI.2]) he0
    linarith
  · rw [hf]
    change Ψ (α (Θ (β z.im) z.re)) z.im < 0
    have h0I : (0 : ℝ) ∈ Icc (-η₁ / 4) (|N| + 1) := ⟨by linarith, by linarith⟩
    refine lt_of_lt_of_le (hΨmono _ hz) ?_
    rw [hΨlin _ _ (hαnn _) h0I]
    have he1 := Real.exp_le_one_iff.2 (show -α (Θ (β z.im) z.re) ≤ 0 by
      linarith [hαnn (Θ (β z.im) z.re)])
    nlinarith

namespace Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A move of the plane supported in the domain of a parametrisation gives a move of the
surface. -/
theorem exists_implantOn [T2Space M] {q : ℂ → M} {W C : Set ℂ} (hW : IsOpen W)
    (hinj : InjOn q W) (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) I ∞ q z)
    (f : Move 𝓘(ℝ, ℂ) P ℂ) (hC : IsCompact C) (hCW : C ⊆ W)
    (hfC : ∀ p z, z ∉ C → f.toFun (p, z) = z) :
    ∃ g : Move I P M, (∀ p, ∀ z ∈ W, g.toFun (p, q z) = q (f.toFun (p, z))) ∧
      ∀ p, ∀ x ∉ q '' C, g.toFun (p, x) = x := by
  have hfW : ∀ (k : Move 𝓘(ℝ, ℂ) P ℂ), (∀ p z, z ∉ C → k.toFun (p, z) = z) →
      ∀ p, ∀ z ∈ W, k.toFun (p, z) ∈ W := by
    intro k hk p z hz
    by_cases h : z ∈ C
    · exact hCW (k.toFun_mem hk h)
    · rwa [hk p z h]
  have hs : ∀ p z, z ∉ C → f.symm.toFun (p, z) = z := fun p z hz => f.invFun_eq_self hfC hz
  have hcd : ∀ (k : Move 𝓘(ℝ, ℂ) P ℂ), ContDiff ℝ ∞ k.toFun := fun k => by
    have h := k.contMDiff_toFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hsm : ∀ (k : Move 𝓘(ℝ, ℂ) P ℂ), (∀ p z, z ∉ C → k.toFun (p, z) = z) →
      ContMDiff (𝓘(ℝ, P).prod I) I ∞
        (fun p : P × M => Manifold.implantOn q W (fun z => k.toFun (p.1, z)) p.2) := fun k hk =>
    Manifold.contMDiff_implantOn hW hq hinj hC hCW
      (hcd k) hk (hfW k hk)
  have hinv : ∀ (k k' : Move 𝓘(ℝ, ℂ) P ℂ), (∀ p z, z ∉ C → k.toFun (p, z) = z) →
      (∀ p z, k'.toFun (p, k.toFun (p, z)) = z) → ∀ p x,
      Manifold.implantOn q W (fun z => k'.toFun (p, z))
        (Manifold.implantOn q W (fun z => k.toFun (p, z)) x) = x := by
    intro k k' hk hkk p x
    by_cases hx : x ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj _ hz, Manifold.implantOn_apply hinj _ (hfW k hk p z hz),
        hkk]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  refine ⟨⟨fun p => Manifold.implantOn q W (fun z => f.toFun (p.1, z)) p.2,
      fun p => Manifold.implantOn q W (fun z => f.symm.toFun (p.1, z)) p.2, hsm f hfC,
      hsm f.symm hs, hinv f f.symm hfC f.left_inv, hinv f.symm f hs f.right_inv, q '' C,
      hC.image_of_continuousOn fun z hz =>
        (hq z (hCW hz)).contMDiffAt.continuousAt.continuousWithinAt,
      fun p x hx => Manifold.implantOn_of_notMem_image hinj (hfC p) hx⟩,
    fun p z hz => Manifold.implantOn_apply hinj (fun z => f.toFun (p, z)) hz,
    fun p x hx => Manifold.implantOn_of_notMem_image hinj (hfC p) hx⟩

end Move

end StableMappingClass.EarleEells
