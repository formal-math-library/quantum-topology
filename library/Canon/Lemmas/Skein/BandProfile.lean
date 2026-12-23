/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.BandGerm

/-!
# Bands with a width profile

A family of bands may be thick along part of its cores and thin along the rest.  Let `Φ u` be a
jointly smooth family of maps of the strip and let `μ i s ≥ 0` be a continuous thickness: the
family is an embedding on the part `|a| ≤ μ i s` of the strip, for every `u` in `[0, 1]`; where
`μ` vanishes this is a condition on the core only, as for band germs.  Then the family is an
embedding on a uniform neighbourhood `|a| ≤ μ i s + ε` of that part, so the bands
`(s, t) ↦ Φ u i (s, π i s * t)` along any smooth positive profile `π ≤ μ + ε` are pairwise
disjoint embedded annuli.

## Main results

* `Skein.injective_mfderiv_comp_widthProfile`: the change of the width variable
  `(s, t) ↦ (s, π s * t)` by a nowhere vanishing profile keeps differentials injective.
* `Skein.exists_pos_forall_injective_mfderiv_of_abs_le`,
  `Skein.exists_pos_forall_eq_of_abs_le`: immersion and injectivity on a uniform neighbourhood
  `|a| ≤ μ i s + ε` of the thick part.
* `Skein.exists_pos_forall_isBandFamily_profile`: tubular neighbourhoods with a thickness.

The proofs follow those for band germs (`Skein.exists_pos_forall_isBandFamily_thinBand`, the
case `μ = 0` with constant profiles), with the compact set `|a| ≤ μ i s` over the unit square of
the parameters in place of the cores.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-! ### The strip reparametrised by a width profile -/

/-- The derivative of the map `(s, t) ↦ (s, π s * t)` of the strip. -/
theorem hasFDerivAt_widthProfile {π : ℝ → ℝ} (hπ : ContDiff ℝ ∞ π) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, π q.1 * q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (π p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ +
          p.2 • (fderiv ℝ π p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => π q.1)
      ((fderiv ℝ π p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    ((hπ.differentiable (by simp)) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  exact hasFDerivAt_fst.prodMk (h1.mul hasFDerivAt_snd)

/-- The map `(s, t) ↦ (s, π s * t)` of the strip is smooth when the profile `π` is. -/
theorem contDiff_widthProfile {π : ℝ → ℝ} (hπ : ContDiff ℝ ∞ π) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, π q.1 * q.2) :=
  contDiff_fst.prodMk ((hπ.comp contDiff_fst).mul contDiff_snd)

/-- The derivative of the map `(s, t) ↦ (s, π s * t)` is injective where the profile does not
vanish. -/
theorem injective_fderiv_widthProfile {π : ℝ → ℝ} (hπ : ContDiff ℝ ∞ π) {p : ℝ × ℝ}
    (hp : π p.1 ≠ 0) :
    Function.Injective (fderiv ℝ (fun q : ℝ × ℝ => (q.1, π q.1 * q.2)) p) := by
  rw [(hasFDerivAt_widthProfile hπ p).fderiv, injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    add_apply, smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, smul_eq_mul,
    Prod.mk_eq_zero] at hxy
  obtain ⟨hx, hy⟩ := hxy
  subst hx
  rw [map_zero, mul_zero, add_zero] at hy
  exact Prod.ext rfl ((mul_eq_zero.1 hy).resolve_left hp)

omit [IsManifold I ∞ M] in
/-- Precomposition with the map `(s, t) ↦ (s, π s * t)` keeps the differential injective where
the profile `π` does not vanish. -/
theorem injective_mfderiv_comp_widthProfile {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    {π : ℝ → ℝ} (hπ : ContDiff ℝ ∞ π) (p : ℝ × ℝ) (hp : π p.1 ≠ 0)
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (p.1, π p.1 * p.2))) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => f (q.1, π q.1 * q.2)) p) := by
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1, π q.1 * q.2)) p :=
    (hasFDerivAt_widthProfile hπ p).differentiableAt.mdifferentiableAt
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (p.1, π p.1 * p.2) :=
    hf.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => f (q.1, π q.1 * q.2)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (p.1, π p.1 * p.2)).comp
        (fderiv ℝ (fun q : ℝ × ℝ => (q.1, π q.1 * q.2)) p) := by
    have := mfderiv_comp p hf' hA
    rw [mfderiv_eq_fderiv] at this
    exact this
  rw [hcomp]
  exact h.comp (injective_fderiv_widthProfile hπ hp)

/-! ### Immersion and injectivity near the thick part -/

/-- A real number at most `δ` away from the interval `[-m, m]` is at distance at most `δ` from
its nearest point in the interval. -/
theorem abs_sub_clamp_le {a m δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (h : |a| ≤ m + δ) :
    |max (-m) (min a m)| ≤ m ∧ |a - max (-m) (min a m)| ≤ δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt a m with ham | ham
  · rw [min_eq_left ham]
    rcases le_or_gt (-m) a with hma | hma
    · rw [max_eq_right hma, sub_self, abs_zero]
      exact ⟨abs_le.2 ⟨hma, ham⟩, hδ⟩
    · rw [max_eq_left hma.le, abs_neg, abs_of_nonneg hm]
      refine ⟨le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rw [min_eq_right ham.le, max_eq_right (by linarith), abs_of_nonneg hm]
    refine ⟨le_rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- The part `|a| ≤ μ s` of the strip over the unit square of the parameters `(u, s)` is
compact, for a continuous thickness `μ`. -/
theorem isCompact_setOf_abs_le_thickness {μ : ℝ → ℝ} (hμ : Continuous μ) :
    IsCompact {x : ℝ × ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (0 : ℝ) 1 ∧
      |x.2.2| ≤ μ x.2.1} := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hμ.continuousOn
  have hsub : {x : ℝ × ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (0 : ℝ) 1 ∧
      |x.2.2| ≤ μ x.2.1} ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (-C) C := by
    rintro ⟨u, s, a⟩ ⟨hu, hs, ha⟩
    have h1 : μ s ≤ C := (le_abs_self _).trans (hC s hs)
    exact ⟨hu, hs, abs_le.1 (ha.trans h1)⟩
  refine IsCompact.of_isClosed_subset (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    ?_ hsub
  have h1 : IsClosed {x : ℝ × ℝ × ℝ | x.1 ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {x : ℝ × ℝ × ℝ | x.2.1 ∈ Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsClosed {x : ℝ × ℝ × ℝ | |x.2.2| ≤ μ x.2.1} :=
    isClosed_le (continuous_snd.comp continuous_snd).abs
      (hμ.comp (continuous_fst.comp continuous_snd))
  exact h1.inter (h2.inter h3)

/-- Immersion near the thick part, with a uniform width.  Let `Φ u` be a jointly smooth family
of maps of the strip, of period `1` along the strip, which for every `u` in `[0, 1]` are
immersions with interior values at the points `(s, a)` with `|a| ≤ μ i s`, for continuous
nonnegative thicknesses `μ i` of period `1`.  Then there is `ε > 0` such that the same holds at
the points with `|a| ≤ μ i s + ε`. -/
theorem exists_pos_forall_injective_mfderiv_of_abs_le {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    {μ : Fin n → ℝ → ℝ}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hμc : ∀ i, Continuous (μ i)) (hμ0 : ∀ i s, 0 ≤ μ i s) (hμper : ∀ i s, μ i (s + 1) = μ i s)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ μ i s →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)))
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ μ i s →
      I.IsInteriorPoint (Φ u i (s, a))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ μ i s + ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)) ∧
        I.IsInteriorPoint (Φ u i (s, a)) := by
  have key : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ s a : ℝ, |a| ≤ μ i s + ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)) ∧
        I.IsInteriorPoint (Φ u i (s, a)) := by
    intro i
    set P : Set (ℝ × ℝ × ℝ) := {x | Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => Φ x.1 i q) x.2) ∧
        I.IsInteriorPoint (Φ x.1 i x.2)} with hP
    set K₀ : Set (ℝ × ℝ × ℝ) := {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ x.2.1 ∈ Icc (0 : ℝ) 1 ∧
      |x.2.2| ≤ μ i x.2.1} with hK₀
    have hK₀c : IsCompact K₀ := isCompact_setOf_abs_le_thickness (hμc i)
    have hsub : K₀ ⊆ interior P := by
      rintro ⟨u, s, a⟩ ⟨hu, -, ha⟩
      rw [mem_interior_iff_mem_nhds]
      have h1 := eventually_injective_mfderiv_slice (hΦ i) (x₀ := (u, (s, a)))
        (himm u hu i s a ha)
      have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2) ⁻¹' I.interior M) :=
        (I.isOpen_interior (M := M) (n := ∞) (by simp)).preimage (hΦ i).continuous
      have h2 : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (u, (s, a)), I.IsInteriorPoint (Φ x.1 i x.2) :=
        hopen.mem_nhds (hint u hu i s a ha)
      filter_upwards [h1, h2] with x hx1 hx2
      exact ⟨hx1, hx2⟩
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open isOpen_interior hsub
    refine ⟨δ / 2, by positivity, fun u hu s a ha => ?_⟩
    set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
    have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
      have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
      have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
      rw [zsmul_eq_mul, mul_one] at this
      exact this.symm
    have hμs : μ i s₀ = μ i s := NormalBand.periodic_toIcoMod (hμper i) one_pos s
    rw [← hμs] at ha
    obtain ⟨hc1, hc2⟩ := abs_sub_clamp_le (hμ0 i s₀) (by positivity) ha
    have hx : ((u, (s₀, a)) : ℝ × ℝ × ℝ) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(u, (s₀, max (-μ i s₀) (min a (μ i s₀)))), ⟨hu, hs₀mem, hc1⟩, ?_⟩
      have hd : dist ((u, (s₀, a)) : ℝ × ℝ × ℝ) (u, (s₀, max (-μ i s₀) (min a (μ i s₀)))) =
          |a - max (-μ i s₀) (min a (μ i s₀))| := by
        simp [Prod.dist_eq, Real.dist_eq]
      rw [hd]
      linarith
    obtain ⟨hx1, hx2⟩ := interior_subset (hδsub hx)
    have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Φ u i) := contMDiff_slice (hΦ i) u
    rw [hs]
    refine ⟨injective_mfderiv_add_int_of_periodic hsm (hper u i) _ hx1, ?_⟩
    rw [apply_add_int_of_periodic (hper u i)]
    exact hx2
  choose ε hε hεi using key
  obtain ⟨δ, hδ, hδi⟩ := NormalBand.exists_pos_forall_le ε hε
  exact ⟨δ, hδ, fun u hu i s a ha => hεi i u hu s a (ha.trans (by linarith [hδi i]))⟩

/-- Injectivity near the thick part, with a uniform width.  Let `Φ u` be a jointly smooth family
of maps of the strip, of period `1` along the strip, which for every `u` in `[0, 1]` are
immersions at the points `(s, a)` with `|a| ≤ μ i s`, two such points having the same image only
if they lie on the same map, have the same `a` and first coordinates differing by an integer;
the thicknesses `μ i` are continuous of period `1`.  Then there is `ε > 0` such that two points
`(s, a)`, `(s', a')` with `|a| ≤ μ i s + ε` and `|a'| ≤ μ j s' + ε` have the same image under
`Φ u i` and `Φ u j` only if `i = j`, `a = a'` and `s' - s` is an integer. -/
theorem exists_pos_forall_eq_of_abs_le [T2Space M] {n : ℕ} {Φ : ℝ → Fin n → ℝ × ℝ → M}
    {μ : Fin n → ℝ → ℝ}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hμc : ∀ i, Continuous (μ i)) (hμper : ∀ i s, μ i (s + 1) = μ i s)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ μ i s →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i j : Fin n) (s a s' a' : ℝ), |a| ≤ μ i s → |a'| ≤ μ j s' →
      Φ u i (s, a) = Φ u j (s', a') → i = j ∧ a = a' ∧ ∃ k : ℤ, s' = s + k) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i j : Fin n) (s a s' a' : ℝ), |a| ≤ μ i s + ε →
      |a'| ≤ μ j s' + ε → Φ u i (s, a) = Φ u j (s', a') →
        i = j ∧ a = a' ∧ ∃ k : ℤ, s' = s + k := by
  -- all the maps at once, on the disjoint union of the parameter spaces
  set Ψ : Unit → Fin n × ℝ × ℝ × ℝ → ℝ × M := fun _ x => (x.2.1, Φ x.2.1 x.1 x.2.2) with hΨ
  have hΨc : ∀ o, Continuous (Ψ o) := fun _ =>
    continuous_prod_of_discrete_left.2 fun i => continuous_fst.prodMk (hΦ i).continuous
  set τ : ℤ → Fin n × ℝ × ℝ × ℝ → Fin n × ℝ × ℝ × ℝ :=
    fun k x => (x.1, x.2.1, x.2.2.1 + k, x.2.2.2) with hτ
  have hτc : ∀ k, Continuous (τ k) := fun k =>
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((((continuous_fst.comp continuous_snd).comp continuous_snd).add continuous_const).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_snd)))
  -- a bound of the thicknesses
  have hμc' : Continuous fun y : Fin n × ℝ => μ y.1 y.2 :=
    continuous_prod_of_discrete_left.2 hμc
  obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := (univ : Set (Fin n)) ×ˢ Icc (0 : ℝ) 1) hμc'.continuousOn
  have hμC : ∀ (i : Fin n) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → μ i s ≤ C := fun i s hs =>
    (le_abs_self _).trans (hC (i, s) ⟨mem_univ _, hs⟩)
  set K : Set (Fin n × ℝ × ℝ × ℝ) :=
    univ ×ˢ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc (-(C + 1)) (C + 1)) with hKdef
  have hK : IsCompact K :=
    isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  set h : Fin n × ℝ × ℝ × ℝ → ℝ := fun x => |x.2.2.2| - μ x.1 x.2.2.1 with hh
  have hhc : Continuous h := continuous_prod_of_discrete_left.2 fun i =>
    (continuous_snd.comp continuous_snd).abs.sub
      ((hμc i).comp (continuous_fst.comp continuous_snd))
  have h0 : ∀ o o' : Unit, ∀ x ∈ K, ∀ y ∈ K, h x ≤ 0 → h y ≤ 0 → Ψ o x = Ψ o' y →
      o = o' ∧ ∃ (k : ℤ) (U : Set (Fin n × ℝ × ℝ × ℝ)), IsOpen U ∧ InjOn (Ψ o) U ∧ x ∈ U ∧
        τ k y ∈ U := by
    rintro ⟨⟩ ⟨⟩ ⟨i, u, s, a⟩ ⟨-, hu, -⟩ ⟨j, u', s', a'⟩ - ha ha' heq
    have ha1 : |a| ≤ μ i s := sub_nonpos.1 ha
    have ha1' : |a'| ≤ μ j s' := sub_nonpos.1 ha'
    simp only [hΨ, Prod.mk.injEq] at heq
    obtain ⟨huu, hcc⟩ := heq
    subst huu
    obtain ⟨hij, haa, k, hk⟩ := hinj u hu i j s a s' a' ha1 ha1' hcc
    subst hij haa
    obtain ⟨U₀, hU₀, hU₀inj⟩ := exists_nhds_injOn_prodMk_of_injective_mfderiv_slice (hΦ i)
      (x₀ := (u, (s, a))) (himm u hu i s a ha1)
    obtain ⟨U, hUU₀, hUo, hU⟩ := mem_nhds_iff.1 hU₀
    refine ⟨rfl, -k, {i} ×ˢ U, (isOpen_discrete {i}).prod hUo, ?_, ⟨rfl, hU⟩, ⟨rfl, ?_⟩⟩
    · rintro ⟨i₁, x₁⟩ ⟨hi₁, hx₁⟩ ⟨i₂, x₂⟩ ⟨hi₂, hx₂⟩ h12
      have e1 : i₁ = i := hi₁
      have e2 : i₂ = i := hi₂
      subst e1 e2
      exact Prod.ext rfl (hU₀inj (hUU₀ hx₁) (hUU₀ hx₂) h12)
    · have : s' + ((-k : ℤ) : ℝ) = s := by
        rw [hk]
        push_cast
        ring
      show ((u, s' + ((-k : ℤ) : ℝ), a) : ℝ × ℝ × ℝ) ∈ U
      rw [this]
      exact hU
  obtain ⟨ε₀, hε₀, hmain⟩ := NormalBand.exists_pos_forall_injOn_shift hΨc hτc hK hhc h0
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, fun u hu i j s a s' a' ha ha' heq => ?_⟩
  have hperk : ∀ (i : Fin n) (k : ℤ) (s a : ℝ), Φ u i (s + k, a) = Φ u i (s, a) :=
    fun i k s a => apply_add_int_of_periodic (hper u i) k s a
  set s₀ := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s with hs₀
  set s₀' := toIcoMod (one_pos : (0 : ℝ) < 1) 0 s' with hs₀'
  have hs₀mem : s₀ ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs₀mem' : s₀' ∈ Icc (0 : ℝ) 1 := by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) 0 s'
    rw [zero_add] at this
    exact ⟨this.1, this.2.le⟩
  have hs : s = s₀ + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  have hs' : s' = s₀' + (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' : ℤ) := by
    have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) 0 s'
    rw [zsmul_eq_mul, mul_one] at this
    exact this.symm
  have hμs : μ i s₀ = μ i s := NormalBand.periodic_toIcoMod (hμper i) one_pos s
  have hμs' : μ j s₀' = μ j s' := NormalBand.periodic_toIcoMod (hμper j) one_pos s'
  rw [← hμs] at ha
  rw [← hμs'] at ha'
  have hε1 : min ε₀ 1 ≤ 1 := min_le_right _ _
  have hε0 : min ε₀ 1 ≤ ε₀ := min_le_left _ _
  have hxK : ((i, u, s₀, a) : Fin n × ℝ × ℝ × ℝ) ∈ K :=
    ⟨mem_univ _, hu, hs₀mem, abs_le.1 (by linarith [hμC i s₀ hs₀mem])⟩
  have hyK : ((j, u, s₀', a') : Fin n × ℝ × ℝ × ℝ) ∈ K :=
    ⟨mem_univ _, hu, hs₀mem', abs_le.1 (by linarith [hμC j s₀' hs₀mem'])⟩
  have hxy : Ψ () (i, u, s₀, a) = Ψ () (j, u, s₀', a') := by
    simp only [hΨ, Prod.mk.injEq, true_and]
    rw [← hperk i (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s) s₀ a,
      ← hperk j (toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s') s₀' a', ← hs, ← hs']
    exact heq
  obtain ⟨-, k, U, hUo, hUinj, hxU, hyU⟩ := hmain () () _ hxK _ hyK
    (show |a| - μ i s₀ ≤ ε₀ by linarith) (show |a'| - μ j s₀' ≤ ε₀ by linarith) hxy
  have hval : Ψ () (i, u, s₀, a) = Ψ () (τ k (j, u, s₀', a')) := by
    rw [hxy]
    simp only [hΨ, hτ, Prod.mk.injEq, true_and]
    exact (hperk j k s₀' a').symm
  have hpair := hUinj hxU hyU hval
  simp only [hτ, Prod.mk.injEq, true_and] at hpair
  obtain ⟨hij, e1, e2⟩ := hpair
  refine ⟨hij, e2, toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s' - toIcoDiv (one_pos : (0 : ℝ) < 1) 0 s
    - k, ?_⟩
  push_cast
  rw [hs', hs] at *
  linarith

/-! ### Tubular neighbourhoods with a thickness -/

/-- **Tubular neighbourhoods with a thickness, with a uniform width.**  Let `Φ u` be a
jointly smooth family of maps of the strip, of period `1` along the strip, and `μ i` continuous
nonnegative functions of period `1`.  Suppose that for every `u` in `[0, 1]` the maps `Φ u i`
are immersions at the points `(s, a)` with `|a| ≤ μ i s`, that two such points have the same
image only if they lie on the same map, have the same `a` and first coordinates differing by an
integer, and that their images are interior points.  Then there is `ε > 0` such that for every
`u` in `[0, 1]` and all smooth positive profiles `π i` of period `1` with `π i s ≤ μ i s + ε`
the bands `(s, t) ↦ Φ u i (s, π i s * t)` form a family of pairwise disjoint embedded annuli. -/
theorem exists_pos_forall_isBandFamily_profile [T2Space M] {n : ℕ}
    {Φ : ℝ → Fin n → ℝ × ℝ → M} {μ : Fin n → ℝ → ℝ}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hper : ∀ u i s a, Φ u i (s + 1, a) = Φ u i (s, a))
    (hμc : ∀ i, Continuous (μ i)) (hμ0 : ∀ i s, 0 ≤ μ i s) (hμper : ∀ i s, μ i (s + 1) = μ i s)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ μ i s →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ u i) (s, a)))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i j : Fin n) (s a s' a' : ℝ), |a| ≤ μ i s → |a'| ≤ μ j s' →
      Φ u i (s, a) = Φ u j (s', a') → i = j ∧ a = a' ∧ ∃ k : ℤ, s' = s + k)
    (hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (i : Fin n) (s a : ℝ), |a| ≤ μ i s →
      I.IsInteriorPoint (Φ u i (s, a))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ π : Fin n → ℝ → ℝ, (∀ i, ContDiff ℝ ∞ (π i)) →
      (∀ i s, π i (s + 1) = π i s) → (∀ i s, 0 < π i s) → (∀ i s, π i s ≤ μ i s + ε) →
      IsBandFamily I fun i (p : ℝ × ℝ) => Φ u i (p.1, π i p.1 * p.2) := by
  obtain ⟨ε₁, hε₁, hA⟩ := exists_pos_forall_eq_of_abs_le hΦ hper hμc hμper himm hinj
  obtain ⟨ε₂, hε₂, hB⟩ :=
    exists_pos_forall_injective_mfderiv_of_abs_le hΦ hper hμc hμ0 hμper himm hint
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u hu π hπ hπper hπ0 hπle => ?_⟩
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Φ u i) := fun i => contMDiff_slice (hΦ i) u
  have habs : ∀ (i : Fin n) (s t : ℝ), |t| ≤ 1 → |π i s * t| ≤ μ i s + min ε₁ ε₂ :=
    fun i s t ht => by
      rw [abs_mul, abs_of_pos (hπ0 i s)]
      exact (mul_le_of_le_one_right (hπ0 i s).le ht).trans (hπle i s)
  have habs₁ : ∀ (i : Fin n) (s t : ℝ), |t| ≤ 1 → |π i s * t| ≤ μ i s + ε₁ := fun i s t ht =>
    (habs i s t ht).trans (by linarith [min_le_left ε₁ ε₂])
  have habs₂ : ∀ (i : Fin n) (s t : ℝ), |t| ≤ 1 → |π i s * t| ≤ μ i s + ε₂ := fun i s t ht =>
    (habs i s t ht).trans (by linarith [min_le_right ε₁ ε₂])
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' heq => ?_,
    fun i s t ht => ?_⟩
  · exact (hsm i).comp (contDiff_widthProfile (hπ i)).contMDiff
  · show Φ u i (s + 1, π i (s + 1) * t) = Φ u i (s, π i s * t)
    rw [hπper i s, hper]
  · exact injective_mfderiv_comp_widthProfile (hsm i) (hπ i) (s, t) (hπ0 i s).ne'
      (hB u hu i s (π i s * t) (habs₂ i s t ht)).1
  · obtain ⟨hij, htt, k, hk⟩ := hA u hu i j s (π i s * t) s' (π j s' * t')
      (habs₁ i s t ht) (habs₁ j s' t' ht') heq
    subst hij
    refine ⟨rfl, ?_, k, hk⟩
    have hππ : π i s' = π i s := by
      have hP : Function.Periodic (π i) 1 := hπper i
      rw [hk]
      simpa using (hP.int_mul k) s
    rw [hππ] at htt
    exact mul_left_cancel₀ (hπ0 i s).ne' htt
  · exact (hB u hu i s (π i s * t) (habs₂ i s t ht)).2

end Skein
