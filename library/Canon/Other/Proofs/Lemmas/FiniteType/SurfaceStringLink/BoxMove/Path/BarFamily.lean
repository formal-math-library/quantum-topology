import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.BarChart
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Base
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Germs
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Path.Parameters

/-!
# A motion of the bar between two charts with the same data

Charts at bars with the same data on tangles joined by a smooth family are the ends of a motion of
the bar along the family: a path of charts is pushed so that the middles of the slots follow their
components, at parameters interpolated linearly, and then straightened near the middles.

## Main results

* `Canon.SlabTangle.exists_barFamily`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

private theorem slot_eq (a z : ℝ) :
    (!₂[a, 0, z] : V) = barPoint a + (z - 1 / 2) • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp [barPoint]

private theorem component_congr {γ γ' : SlabTangle n h} {t : ℝ}
    (he : ∀ i, γ.toFun i t = γ'.toFun i t) (k : Fin n ⊕ Fin h) :
    γ.component k t = γ'.component k t := by
  cases k with
  | inl i => exact he i
  | inr j => rfl

private theorem interp_mem {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) : (1 - u) * a + u * b ∈ Ioo (0 : ℝ) 1 :=
  (convex_Ioo (0 : ℝ) 1) ha hb (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)

private theorem interp_ne_zero {u a b : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : 0 < a ↔ 0 < b) : (1 - u) * a + u * b ≠ 0 := by
  intro he
  rcases hu.1.eq_or_lt with rfl | hu0
  · simp [ha] at he
  rcases ha.lt_or_gt with h | h
  · have hb' : b < 0 := hb.lt_or_gt.resolve_right fun h' => h.not_gt (hab.2 h')
    nlinarith [mul_neg_of_pos_of_neg hu0 hb', hu.2]
  · nlinarith [mul_pos hu0 (hab.1 h), hu.2]

/-- A slot of a chart at a bar has a smooth parameter on its component, running in the sense of
the data. -/
private theorem IsBarChart.exists_parameter {d : MoveData n h N} {γ : SlabTangle n h} {e : V → V}
    {r : Fin (N + 2) → ℝ} (hc : IsBarChart d γ e r) (p : Fin (N + 2)) :
    ∃ (t : ℝ → ℝ) (l : ℝ), ContDiff ℝ ∞ t ∧ t (1 / 2) = r p ∧ HasDerivAt t l (1 / 2) ∧ l ≠ 0 ∧
      (0 < l ↔ d.le (p, false) (p, true) = true) ∧
      ∀ᶠ z in 𝓝 (1 / 2 : ℝ), t z ∈ Ioo (0 : ℝ) 1 ∧
        γ.component (d.colour p) (t z) = e !₂[((p : ℕ) : ℝ) + 1, 0, z] := by
  obtain ⟨l, hl, hsign⟩ := hc.direction p
  obtain ⟨ε, hε, hstr⟩ := hc.straight
  have hes : ContDiff ℝ ∞ e := contMDiff_iff_contDiff.1 hc.isPositiveEmbedding.2.1
  have hslot : ContDiff ℝ ∞ fun z : ℝ => (!₂[((p : ℕ) : ℝ) + 1, 0, z] : V) := by
    simp only [slot_eq]
    fun_prop
  obtain ⟨t, ht, htr, htl, δ, hδ, hgood⟩ := exists_contDiff_parameter
    (γ.contDiff_component (d.colour p)) (hes.comp hslot)
    (fun a ha b hb hab => (γ.component_injective ha hb hab).2) (hc.root_mem p)
    (γ.deriv_component_ne_zero _ (Ioo_subset_Icc_self (hc.root_mem p)))
    (hc.root_eq p) hl ⟨ε, hε, hstr p⟩
  refine ⟨t, l, ht, htr, htl, fun h0 => ?_, hsign,
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun z hz => hgood z (by rwa [Real.dist_eq] at hz)⟩⟩
  have hcurve : HasDerivAt (fun z : ℝ => barPoint ((p : ℕ) + 1) + (z - 1 / 2) •
      (EuclideanSpace.single 2 1 : V)) (EuclideanSpace.single 2 1) (1 / 2) := by
    simpa only [one_smul, id] using (((hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2)).smul_const
      (EuclideanSpace.single 2 1 : V)).const_add (barPoint ((p : ℕ) + 1))
  have h1 :=
    (hes.differentiable (by simp) (barPoint ((p : ℕ) + 1))).hasFDerivAt.comp_hasDerivAt_of_eq
    (1 / 2) hcurve (by simp)
  simp only [h0, zero_smul, slot_eq] at hl
  have hb : Bijective (fderiv ℝ e (barPoint ((p : ℕ) + 1))) := by
    rw [← mfderiv_eq_fderiv]
    exact hc.isPositiveEmbedding.bijective_mfderiv _
  have := hb.1 ((h1.unique hl).trans (map_zero _).symm)
  simpa using congrArg (fun v : V => v 2) this

/-- An open set about the bar holds a block about it. -/
private theorem exists_barBlock_subset {W : Set V} (hW : IsOpen W)
    (hbar : ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), barPoint x ∈ W) : ∃ ε > (0 : ℝ), barBlock N ε ⊆ W := by
  have hc : Continuous (barPoint : ℝ → V) := by
    refine (contDiff_euclidean (n := 0).2 fun i => ?_).continuous
    fin_cases i <;> simp [barPoint] <;> fun_prop
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image hc).exists_cthickening_subset_open hW
    (image_subset_iff.2 hbar)
  refine ⟨δ / 2, half_pos hδ, fun x ⟨h0, h1, h2⟩ => ?_⟩
  set a := max 0 (min (x 0) (N + 2 + 1)) with ha
  have hL : (0 : ℝ) ≤ N + 2 + 1 := by positivity
  refine hsub (mem_cthickening_of_dist_le x _ δ _
    ⟨a, ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩, rfl⟩ ?_)
  have h0' : |x 0 - a| ≤ δ / 2 := by
    rw [abs_le]
    rcases le_total (x 0) 0 with h | h
    · rw [ha, max_eq_left (by simp [h]), sub_zero]
      constructor <;> linarith [h0.1]
    rcases le_total (x 0) (N + 2 + 1 : ℝ) with h' | h'
    · rw [ha, min_eq_left h', max_eq_right h, sub_self]
      constructor <;> linarith
    · rw [ha, min_eq_right h', max_eq_right hL]
      constructor <;> linarith [h0.2]
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
  refine ⟨hδ.le, ?_⟩
  simp [barPoint, Real.dist_eq]
  have e : ∀ {u : ℝ}, |u| ≤ δ / 2 → u ^ 2 ≤ δ ^ 2 / 4 := fun {u} hu => by
    nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu 2, sq_abs u]
  rw [one_div] at h2
  nlinarith [e h0', e h1, e h2]

/-- Charts at bars with the same data on joined tangles are, near the bar, the ends of a motion of
the bar between the tangles. -/
theorem exists_barFamily {d : MoveData n h N} {γ γ' : SlabTangle n h} (hj : Joined γ γ')
    {e₀ e₁ : V → V} {r₀ r₁ : Fin (N + 2) → ℝ} (h₀ : IsBarChart d γ e₀ r₀)
    (h₁ : IsBarChart d γ' e₁ r₁) :
    ∃ F : BarFamily d,
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
        (F.tangle 0).toFun i t = γ.toFun i t ∧ (F.tangle 1).toFun i t = γ'.toFun i t) ∧
      (∀ p, F.root p 0 = r₀ p ∧ F.root p 1 = r₁ p) ∧
      ∃ ε > (0 : ℝ), ∀ x ∈ barBlock N ε, F.chart 0 x = e₀ x ∧ F.chart 1 x = e₁ x := by
  obtain ⟨Ψ, hΨ, ⟨δ, hδ, hvert⟩, hends⟩ := hj
  obtain ⟨e, he, hep, hes, W, hW, hbarW, hWe⟩ := exists_chartPath
    (L := N + 2 + 1) (by positivity) h₀.isPositiveEmbedding h₁.isPositiveEmbedding
    h₀.mem_slab h₁.mem_slab
  set τ := Real.smoothTransition
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hout : ∀ s ∉ Ioo (0 : ℝ) 1, (s ≤ 0 ∧ τ s = 0) ∨ (1 ≤ s ∧ τ s = 1) := fun s hs => by
    rcases not_and_or.1 hs with h | h <;> rw [not_lt] at h
    · exact .inl ⟨h, Real.smoothTransition.zero_of_nonpos h⟩
    · exact .inr ⟨h, Real.smoothTransition.one_of_one_le h⟩
  have hcong₀ : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, (Ψ 0).component k t = γ.component k t := fun k t ht =>
    component_congr (fun i => (hends i t (Ioo_subset_Icc_self ht)).1) k
  have hcong₁ : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, (Ψ 1).component k t = γ'.component k t := fun k t ht =>
    component_congr (fun i => (hends i t (Ioo_subset_Icc_self ht)).2) k
  have hΨc : ∀ k, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).component k q.2 := fun k => by
    cases k with
    | inl i => exact hΨ i
    | inr j => exact ((Ψ 0).contDiff_component (.inr j)).comp contDiff_snd
  set root : Fin (N + 2) → ℝ → ℝ := fun p s => (1 - τ s) * r₀ p + τ s * r₁ p
  have hroot : ∀ p, ContDiff ℝ ∞ (root p) := fun p =>
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have hrootmem : ∀ p s, root p s ∈ Ioo (0 : ℝ) 1 := fun p s =>
    interp_mem (hτ s) (h₀.root_mem p) (h₁.root_mem p)
  set m : Fin (N + 2) → V := fun p => barPoint ((p : ℕ) + 1) with hm
  have hmI : ∀ p : Fin (N + 2), ((p : ℕ) : ℝ) + 1 ∈ Icc (0 : ℝ) (N + 2 + 1) := fun p => by
    have h : ((p : ℕ) : ℝ) + 1 ≤ N + 2 := by exact_mod_cast p.isLt
    exact ⟨by positivity, by linarith⟩
  have hmne : ∀ p q, p ≠ q → 1 ≤ ‖m p - m q‖ := fun p q hpq => by
    refine le_trans ?_ (PiLp.norm_apply_le (m p - m q) 0)
    have h : (1 : ℤ) ≤ |((p : ℕ) : ℤ) - (q : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun h => hpq (Fin.ext (by exact_mod_cast h)))
    simpa [m, barPoint] using (show (1 : ℝ) ≤ |((p : ℕ) : ℝ) - (q : ℕ)| by exact_mod_cast h)
  -- the middles are pushed onto their components
  have hpts : ∀ p q, p ≠ q → ∀ s, (Ψ (τ s)).component (d.colour p) (root p s) ≠
      (Ψ (τ s)).component (d.colour q) (root q s) := fun p q hpq s heq => by
    obtain ⟨hcol, hr⟩ := (Ψ (τ s)).component_injective (Ioo_subset_Icc_self (hrootmem p s))
      (Ioo_subset_Icc_self (hrootmem q s)) heq
    have hne : ∀ {γ : SlabTangle n h} {e : V → V} {r : Fin (N + 2) → ℝ},
        IsBarChart d γ e r → r p ≠ r q := fun {γ e r} hc hr => by
      have := hc.isPositiveEmbedding.1.injective
        ((hc.root_eq p).symm.trans ((by rw [hcol, hr] : _ = _).trans (hc.root_eq q)))
      have h0 := congrArg (fun v : V => v 0) this
      simp only [barPoint, Matrix.cons_val_zero, add_left_inj, Nat.cast_inj] at h0
      exact hpq (Fin.ext h0)
    refine interp_ne_zero (hτ s) (sub_ne_zero.2 (hne h₀).symm) (sub_ne_zero.2 (hne h₁).symm)
      ?_ (?_ : (1 - τ s) * (r₀ q - r₀ p) + τ s * (r₁ q - r₁ p) = 0)
    · rw [sub_pos, sub_pos, h₀.root_lt p q hcol hpq, h₁.root_lt p q hcol hpq]
    · simp only [root] at hr
      linarith
  obtain ⟨T, ⟨K, hKΩ, -, hTK⟩, hTm, hTid⟩ := exists_motion_push_loop
    (f := fun p s => e s (m p))
    (g := fun p s => (Ψ (τ s)).component (d.colour p) (root p s))
    (fun p => he.comp (contDiff_id.prodMk contDiff_const))
    (fun p => (hΨc _).comp (Real.smoothTransition.contDiff.prodMk (hroot p)))
    (fun p s hs => ((hWe _ (hbarW _ (hmI p))).1 s hs).trans
      ((hWe _ (hbarW _ (hmI p))).1 0 le_rfl).symm)
    (fun p s hs => ((hWe _ (hbarW _ (hmI p))).2 s hs).trans
      ((hWe _ (hbarW _ (hmI p))).2 1 le_rfl).symm)
    (fun p s hs => by
      rcases hout s hs with ⟨h, hu⟩ | ⟨h, hu⟩
      · simp only [root, hu, sub_zero, one_mul, zero_mul, add_zero]
        rw [(hWe _ (hbarW _ (hmI p))).1 s h, hcong₀ _ _ (h₀.root_mem p), h₀.root_eq]
      · simp only [root, hu, sub_self, one_mul, zero_mul, zero_add]
        rw [(hWe _ (hbarW _ (hmI p))).2 s h, hcong₁ _ _ (h₁.root_mem p), h₁.root_eq])
    (U := {x : V | x 2 ∈ Ioo (0 : ℝ) 1}) (isOpen_Ioo.preimage (by fun_prop))
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj 2).toLinearMap)
    (fun p s => hes s _ (hmI p)) (fun p s => component_mem_slab _ _ (hrootmem p s))
    (fun p q hpq s hs => by
      have := hmne p q hpq
      rw [(hep s).1.injective hs, sub_self, norm_zero] at this
      linarith)
    hpts
  set e' : ℝ → V → V := fun s x => T.toFun s (e s x)
  have he' : ContDiff ℝ ∞ fun q : ℝ × V => e' q.1 q.2 :=
    T.contDiff_space.comp (contDiff_fst.prodMk he)
  have hep' : ∀ s, Skein.IsPositiveEmbedding (standardOrientation 3) (e' s) := fun s =>
    (hep s).comp_motion T s
  have hes' : ∀ s, ∀ x ∈ Icc (0 : ℝ) (N + 2 + 1), e' s (barPoint x) 2 ∈ Ioo (0 : ℝ) 1 :=
    fun s x hx => by
    by_contra hn
    have hy := hTK s _ fun hK => hn (hKΩ hK)
    exact hn ((LeftInverse.injective (T.left_inv s) hy).symm ▸ hes s x hx)
  -- smooth parameters of the germs of the slots
  choose t₀ l₀ ht₀ ht₀r ht₀d hl₀ hs₀ hgood₀ using h₀.exists_parameter
  choose t₁ l₁ ht₁ ht₁r ht₁d hl₁ hs₁ hgood₁ using h₁.exists_parameter
  set par : Fin (N + 2) → ℝ × ℝ → ℝ := fun p q =>
    (1 - τ q.1) * t₀ p q.2 + τ q.1 * t₁ p q.2 with hpar
  set y : Fin (N + 2) → ℝ × ℝ → V := fun p q => (Ψ (τ q.1)).component (d.colour p) (par p q)
  have hy : ∀ p, ContDiff ℝ ∞ (y p) := fun p =>
    (hΨc (d.colour p)).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        ((ht₀ p).comp contDiff_snd)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((ht₁ p).comp contDiff_snd))))
  have hslotW : ∀ p : Fin (N + 2), ∀ᶠ z in 𝓝 (1 / 2 : ℝ),
      (!₂[((p : ℕ) : ℝ) + 1, 0, z] : V) ∈ W := fun p => by
    simp only [slot_eq]
    exact Continuous.continuousAt (by fun_prop) |>.eventually
      (hW.eventually_mem (by simpa using hbarW _ (hmI p)))
  obtain ⟨ε₁, hε₁, hgood⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun p => (hgood₀ p).and ((hgood₁ p).and (hslotW p)))
  have hyout : ∀ p, ∀ s ∉ Ioo (0 : ℝ) 1, ∀ z, |z - 1 / 2| < ε₁ →
      y p (s, z) = e' s (m p + (z - 1 / 2) • EuclideanSpace.single 2 1) := fun p s hs z hz => by
    obtain ⟨⟨ht, hc⟩, ⟨ht', hc'⟩, hzW⟩ := hgood (show dist z (1 / 2) < ε₁ by
      rwa [Real.dist_eq]) p
    simp only [e', m, ← slot_eq, hTid s hs]
    rcases hout s hs with ⟨h, hu⟩ | ⟨h, hu⟩
    · simp only [y, par, hu, sub_zero, one_mul, zero_mul, add_zero]
      rw [hcong₀ _ _ ht, hc, (hWe _ hzW).1 s h]
    · simp only [y, par, hu, sub_self, one_mul, zero_mul, zero_add]
      rw [hcong₁ _ _ ht', hc', (hWe _ hzW).2 s h]
  have hy0 : ∀ p s, y p (s, 1 / 2) = e' s (m p) := fun p s => by
    simp only [y, par, ht₀r, ht₁r]
    exact (hTm p s).symm
  have hy1 : ∀ p s, partialParam (y p) (s, 1 / 2) ≠ 0 := fun p s => by
    have hd : HasDerivAt (fun z => par p (s, z)) ((1 - τ s) * l₀ p + τ s * l₁ p) (1 / 2) :=
      ((ht₀d p).const_mul (1 - τ s)).fun_add ((ht₁d p).const_mul (τ s))
    have hmem := interp_mem (hτ s) ((h₀.root_mem p)) ((h₁.root_mem p))
    have hv := (((Ψ (τ s)).contDiff_component (d.colour p)).differentiable (by simp)
      (par p (s, 1 / 2))).hasDerivAt.scomp (1 / 2) hd
    rw [(hasDerivAt_param ((hy p).differentiable (by simp) (s, 1 / 2))).unique hv]
    refine smul_ne_zero (interp_ne_zero (hτ s) (hl₀ p) (hl₁ p) ((hs₀ p).trans (hs₁ p).symm))
      ((Ψ (τ s)).deriv_component_ne_zero _ ?_)
    simpa only [par, ht₀r, ht₁r] using Ioo_subset_Icc_self hmem
  have hd' : ∀ s x, Injective (fderiv ℝ (e' s) x) := fun s x => by
    have := ((hep' s).bijective_mfderiv x).1
    rwa [mfderiv_eq_fderiv] at this
  choose c hc hc0 hc1 hcgerm using fun p => exists_chart_preimage_germ he'
    (fun s => (hep' s).1.injective) hd' (hy p) (hy0 p) (hy1 p) ⟨ε₁, hε₁, hyout p⟩
  obtain ⟨ε₂, hε₂, hcgood⟩ : ∃ ε > (0 : ℝ), ∀ p s z, |z - 1 / 2| < ε →
      e' s (c p (s, z)) = y p (s, z) ∧
        (s ∉ Ioo (0 : ℝ) 1 → c p (s, z) = m p + (z - 1 / 2) • EuclideanSpace.single 2 1) := by
    have hev : ∀ᶠ z in 𝓝 (1 / 2 : ℝ), ∀ p s, e' s (c p (s, z)) = y p (s, z) ∧
        (s ∉ Ioo (0 : ℝ) 1 → c p (s, z) = m p + (z - 1 / 2) • EuclideanSpace.single 2 1) :=
      eventually_all.2 fun p => by
        obtain ⟨ε, hε, hg⟩ := hcgerm p
        exact Metric.eventually_nhds_iff.2
          ⟨ε, hε, fun z hz s => hg s z (by rwa [Real.dist_eq] at hz)⟩
    obtain ⟨ε, hε, hg⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨ε, hε, fun p s z hz => hg (by rwa [Real.dist_eq]) p s⟩
  -- balls about the middles that the charts keep in the slab
  obtain ⟨ρ, hρ, hρ1, hρslab⟩ : ∃ ρ > (0 : ℝ), ρ < 1 / 2 ∧
      ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, dist x (m p) ≤ ρ → e' s x 2 ∈ Ioo (0 : ℝ) 1 := by
    have hp : ∀ p, ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, dist x (m p) ≤ ρ →
        e' s x 2 ∈ Ioo (0 : ℝ) 1 := fun p => by
      have hsl : Continuous fun q : V × ℝ => e' q.2 q.1 2 :=
        (EuclideanSpace.proj 2).continuous.comp
          (he'.continuous.comp (continuous_snd.prodMk continuous_fst))
      obtain ⟨η, hη, hg⟩ := Metric.eventually_nhds_iff.1
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
          (x₀ := m p) (P := fun x s => e' s x 2 ∈ Ioo (0 : ℝ) 1)
          fun s _ => (hsl.continuousAt (x := (m p, s))).eventually
            (isOpen_Ioo.eventually_mem (hes' s _ (hmI p))))
      filter_upwards [eventually_lt_nhds hη] with ρ hρ s hs x hx using hg (hx.trans_lt hρ) s hs
    obtain ⟨ρ, ⟨h1, h2⟩, hρ⟩ := ((((eventually_lt_nhds one_half_pos).and
      (eventually_all.2 hp)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
        eventually_mem_nhdsWithin).exists
    exact ⟨ρ, hρ, h1, h2⟩
  obtain ⟨R, hRfix, ⟨ε₃, hε₃, hRgerm⟩, hRid⟩ := exists_motion_straighten hρ (m := m)
    (fun p q hpq => by linarith [hmne p q hpq]) (v := EuclideanSpace.single 2 1)
    (by simp) hc hc0 hc1 ⟨ε₂, hε₂, fun p s hs z hz => (hcgood p s z hz).2 hs⟩
  have hR0 : ∀ p s, R.toFun s (m p) = m p := fun p s => by
    have h := hRgerm p s (1 / 2) (by simpa using hε₃)
    rwa [sub_self, zero_smul, add_zero, hc0] at h
  have hend : ∀ s ∉ Ioo (0 : ℝ) 1, ∀ x, e' s (R.toFun s x) = e s x := fun s hs x => by
    simp [e', hRid s hs, hTid s hs]
  obtain ⟨εW, hεW, hblock⟩ := exists_barBlock_subset hW hbarW
  refine ⟨{
    tangle := fun s => Ψ (τ s)
    chart := fun s => e' s ∘ R.toFun s
    root := root
    smooth_tangle := fun i => (hΨ i).comp
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    vertical := ⟨δ, hδ, fun s => hvert (τ s)⟩
    smooth_chart := he'.comp (contDiff_fst.prodMk R.contDiff_space)
    smooth_root := hroot
    isPositiveEmbedding := fun s => ?_
    mem_slab := fun s x hx => ?_
    root_mem := hrootmem
    root_eq := fun p s => by
      show _ = e' s (R.toFun s (m p))
      rw [hR0]
      exact (hTm p s).symm
    straight := ⟨min ε₁ (min ε₂ ε₃), by positivity, fun p s z hz => ?_⟩ },
    fun i t ht => ?_, fun p => ?_, εW, hεW, fun x hx => ?_⟩
  · have hid : Skein.IsPositiveEmbedding (standardOrientation 3) (id : V → V) :=
      ⟨Topology.IsOpenEmbedding.id, contDiff_id.contMDiff, finrank_euclideanSpace_fin,
        Skein.Closure.isPositiveFrame_id _⟩
    exact (hid.comp_motion R s).comp (hep' s).2.1 (hep' s).1.injective
      (hep' s).isOrientationPreserving
  · by_cases hfix : R.toFun s (barPoint x) = barPoint x
    · rw [comp_apply, hfix]
      exact hes' s x hx
    · obtain ⟨p, hp⟩ : ∃ p, dist (R.toFun s (barPoint x)) (m p) ≤ ρ := by
        by_contra hn
        simp only [not_exists, not_le] at hn
        exact hfix (LeftInverse.injective (R.left_inv s) (hRfix s _ hn))
      have hs : s ∈ Icc (0 : ℝ) 1 :=
        by_contra fun hs => hfix (hRid s (fun h => hs (Ioo_subset_Icc_self h)) _)
      exact hρslab p s hs _ hp
  · simp only [lt_min_iff] at hz
    obtain ⟨⟨ht, -⟩, ⟨ht', -⟩, -⟩ := hgood (show dist z (1 / 2) < ε₁ by
      rw [Real.dist_eq]; exact hz.1) p
    refine ⟨par p (s, z), interp_mem (hτ s) ht ht', ?_⟩
    rw [comp_apply, slot_eq, hRgerm p s z hz.2.2]
    exact ((hcgood p s z hz.2.1).1).symm
  · simpa [τ] using hends i t ht
  · simp [root, τ]
  · obtain ⟨h0, h1⟩ := hWe x (hblock hx)
    exact ⟨(hend 0 (by simp) x).trans (h0 0 le_rfl), (hend 1 (by simp) x).trans (h1 1 le_rfl)⟩

end Canon.SlabTangle
