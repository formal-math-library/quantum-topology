/-
Short periodic isotopies as composites of small periodic moves.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fragment.Truncatable
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Periodic isotopies for a short time

A periodic isotopy over the whole part of a Euclidean factor is, for a short time and over
compact parameters, equal to a truncatable periodic family: the translates of finitely many small
balls cover the coordinates, and near each of them plain isotopy extension gives a small move
whose periodic sum takes care of what is left.

## Main definitions

* `Topology.EuclideanFactor.IsPeriodicIsotopy`.

## Main results

* `Topology.EuclideanFactor.IsPeriodicIsotopy.exists_short_truncatable`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology

/-- A smooth function of the time which is the identity up to half of `T` and bounded by `T`. -/
theorem exists_bent_time {T : ℝ} (hT : 0 < T) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ σ, |σ| ≤ T / 2 → φ σ = σ) ∧ ∀ σ, |φ σ| ≤ T := by
  refine ⟨fun σ => σ * Real.smoothTransition (2 - 4 * (σ / T) ^ 2),
    contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop)),
    fun σ hσ => ?_, fun σ => ?_⟩
  · show σ * _ = σ
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    have h1 : |σ / T| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
      linarith
    nlinarith [abs_le.1 h1]
  · show |σ * _| ≤ T
    by_cases hσ : |σ| ≤ T
    · rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)).trans hσ
    · push Not at hσ
      have h1 : 1 < |σ / T| := by rwa [abs_div, abs_of_pos hT, lt_div_iff₀ hT, one_mul]
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs (σ / T)]), mul_zero,
        abs_zero]
      exact hT.le

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable (P : EuclideanFactor V Y)

/-- A periodic isotopy over the whole part, the identity from the height `h` on. -/
structure IsPeriodicIsotopy (G : PartialFamily (ℝ × E) Y) (Γ : AddSubgroup V) (h : ℝ) : Prop where
  /-- It is defined over the whole part. -/
  source_eq : G.source = univ ×ˢ P.domain
  /-- It is onto the whole part. -/
  target_eq : G.target = univ ×ˢ P.domain
  /-- It starts at the identity. -/
  startsAtId : G.StartsAtId
  /-- It stands still from the height `h` on. -/
  eq_of_le_height : ∀ z, z.2 ∈ P.domain → h ≤ P.height z.2 → G.fn z = z.2
  /-- It is periodic. -/
  fn_shift : ∀ γ ∈ Γ, ∀ z, z.2 ∈ P.domain → G.fn (z.1, P.shift γ z.2) = P.shift γ (G.fn z)

variable {P} {G : PartialFamily (ℝ × E) Y} {Γ : AddSubgroup V} {h : ℝ}

namespace IsPeriodicIsotopy

variable (hG : P.IsPeriodicIsotopy G Γ h)

include hG

theorem mem_source {z : (ℝ × E) × Y.carrier} (hz : z.2 ∈ P.domain) : z ∈ G.source :=
  hG.source_eq ▸ ⟨trivial, hz⟩

theorem mem_target {z : (ℝ × E) × Y.carrier} (hz : z.2 ∈ P.domain) : z ∈ G.target :=
  hG.target_eq ▸ ⟨trivial, hz⟩

theorem mem_domain {z : (ℝ × E) × Y.carrier} (hz : z.2 ∈ P.domain) : G.fn z ∈ P.domain :=
  (hG.target_eq ▸ G.mk_fn_mem_target (hG.mem_source hz)).2

theorem symm_mem_domain {z : (ℝ × E) × Y.carrier} (hz : z.2 ∈ P.domain) :
    G.symm.fn z ∈ P.domain :=
  (hG.source_eq ▸ G.mk_symm_fn_mem_source (hG.mem_target hz)).2

theorem symm_eq_of_le_height {z : (ℝ × E) × Y.carrier} (hz : z.2 ∈ P.domain)
    (hh : h ≤ P.height z.2) : G.symm.fn z = z.2 := by
  have h1 := G.symm_fn_fn (hG.mem_source hz)
  rwa [hG.eq_of_le_height z hz hh] at h1

theorem symm_fn_shift {γ : V} (hγ : γ ∈ Γ) {z : (ℝ × E) × Y.carrier} (hz : z.2 ∈ P.domain) :
    G.symm.fn (z.1, P.shift γ z.2) = P.shift γ (G.symm.fn z) := by
  refine G.eq_of_fn_eq (e := z.1) (hG.mem_source (hG.symm_mem_domain
    (z := (z.1, P.shift γ z.2)) (P.shift_mem _ hz)))
    (hG.mem_source (P.shift_mem _ (hG.symm_mem_domain hz))) ?_
  rw [G.fn_symm_fn (hG.mem_target (z := (z.1, P.shift γ z.2)) (P.shift_mem _ hz)),
    hG.fn_shift γ hγ (z.1, G.symm.fn z) (hG.symm_mem_domain hz),
    G.fn_symm_fn (hG.mem_target hz)]

theorem mono {h' : ℝ} (hh : h ≤ h') : P.IsPeriodicIsotopy G Γ h' :=
  { hG with eq_of_le_height := fun z hz hz' => hG.eq_of_le_height z hz (hh.trans hz') }

end IsPeriodicIsotopy

/-- **For a short time a periodic isotopy is truncatable**: over compact parameters there are a
time and a periodic truncatable family, equal to the isotopy up to that time. -/
theorem IsPeriodicIsotopy.exists_short_truncatable [ProperSpace V] [FiniteDimensional ℝ E]
    (hG : P.IsPeriodicIsotopy G Γ h) {O : Set Y.carrier} (hIE : IsotopyExtensionIn Y O)
    (hO : P.domain ⊆ O) {p p₁ : ℝ} (hp : 0 < p) (hΓ : ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖)
    (hcov : ∀ v : V, ∃ γ ∈ Γ, ‖v - γ‖ ≤ p₁) {h' : ℝ} (hh : h < h') {K : Set E}
    (hK : IsCompact K) :
    ∃ T > 0, ∃ Q : PartialFamily (ℝ × E) Y,
      P.IsTruncatable h' {p | G.TrivialAt p.2} Q.fn ∧
      ∀ σ ∈ Icc 0 T, ∀ e ∈ K, ∀ y ∈ P.domain, Q.fn ((σ, e), y) = G.fn ((σ, e), y) := by
  classical
  obtain ⟨t, -, htf, htcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : V) p₁)
    (show (0 : ℝ) < p / 8 by positivity)
  set s := p / 8 with s_def
  suffices hind : ∀ u : Finset V, ∃ T > 0, ∃ h₁ : ℝ, h < h₁ ∧ h₁ < h' ∧
      ∃ Q : PartialFamily (ℝ × E) Y, P.IsPeriodicIsotopy Q Γ h₁ ∧
        (∀ e, G.TrivialAt e → Q.TrivialAt e) ∧
        P.IsTruncatable h' {p | G.TrivialAt p.2} Q.fn ∧
        ∀ e ∈ K, ∀ y ∈ P.domain, (∃ b ∈ u, ∃ γ ∈ Γ, dist (P.coord y) (b + γ) ≤ s) →
          ∀ᶠ w in 𝓝 (e, y), ∀ σ ∈ Icc (-T) T, Q.fn ((σ, w.1), w.2) = G.fn ((σ, w.1), w.2) by
    obtain ⟨T, hT, h₁, -, -, Q, -, -, hQ, hQG⟩ := hind htf.toFinset
    refine ⟨T, hT, Q, hQ, fun σ hσ e he y hy => ?_⟩
    obtain ⟨γ, hγ, hd⟩ := hcov (P.coord y)
    obtain ⟨b, hb, hbd⟩ := mem_iUnion₂.1 (htcov (mem_closedBall_zero_iff.2 hd))
    refine (hQG e he y hy ⟨b, htf.mem_toFinset.2 hb, γ, hγ, ?_⟩).self_of_nhds σ
      ⟨by linarith [hσ.1], hσ.2⟩
    rw [← dist_sub_right _ _ γ, add_sub_cancel_right]
    exact (mem_ball.1 hbd).le
  intro u
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, (h + h') / 2, by linarith, by linarith, P.shiftFamily 0,
      ⟨rfl, rfl, fun e y hy => P.shift_zero hy.2, fun z hz _ => P.shift_zero hz,
        fun γ _ z hz => ?_⟩, fun e _ τ y hy => P.shift_zero hy.2,
      isTruncatable_snd.congr fun z hz => P.shift_zero hz, fun e _ y _ hex => by simp at hex⟩
    show P.shift 0 (P.shift γ z.2) = P.shift γ (P.shift 0 z.2)
    rw [P.shift_zero hz, P.shift_zero (P.shift_mem _ hz)]
  | insert a u ha ih =>
    obtain ⟨T, hT, h₁, hh₁, hh₁', Q, hQ, hQtriv, hQtrunc, hQG⟩ := ih
    have hG₁ := hG.mono hh₁.le
    set hA := (h₁ + h') / 2 with hA_def
    -- what is left
    let R := G.trans Q.symm
    have hRfn : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain →
        R.fn z = Q.symm.fn (z.1, G.fn z) := fun z hz => PartialFamily.fn_trans (hG.mem_source hz)
    have hRs : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain → z ∈ R.source := fun z hz =>
      PartialFamily.mem_trans_source.2 ⟨hG.mem_source hz, hQ.mem_target (hG.mem_domain hz)⟩
    have hRd : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain → R.fn z ∈ P.domain := fun z hz => by
      rw [hRfn z hz]
      exact hQ.symm_mem_domain (hG.mem_domain hz)
    have hRh : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain → h₁ ≤ P.height z.2 → R.fn z = z.2 :=
      fun z hz hzh => by
        rw [hRfn z hz, hG₁.eq_of_le_height z hz hzh]
        exact hQ.symm_eq_of_le_height hz hzh
    have hRγ : ∀ γ ∈ Γ, ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain →
        R.fn (z.1, P.shift γ z.2) = P.shift γ (R.fn z) := fun γ hγ z hz => by
      rw [hRfn (z.1, P.shift γ z.2) (P.shift_mem _ hz), hRfn z hz, hG.fn_shift γ hγ z hz,
        hQ.symm_fn_shift hγ (z := (z.1, G.fn z)) (hG.mem_domain hz)]
    have hR0 : ∀ e, ∀ y ∈ P.domain, R.fn ((0, e), y) = y := fun e y hy => by
      rw [hRfn _ hy, hG.startsAtId e y (hG.mem_source hy)]
      have h1 := Q.symm_fn_fn (hQ.mem_source (z := ((0, e), y)) hy)
      rwa [hQ.startsAtId e y (hQ.mem_source hy)] at h1
    have hRtriv : ∀ e, G.TrivialAt e → R.TrivialAt e := fun e he τ y hy => by
      have hy' : y ∈ P.domain :=
        (hG.source_eq ▸ (PartialFamily.mem_trans_source.1 hy).1 : ((τ, e), y) ∈ univ ×ˢ P.domain).2
      rw [hRfn _ hy', he τ y (hG.mem_source hy')]
      have h1 := Q.symm_fn_fn (hQ.mem_source (z := ((τ, e), y)) hy')
      rwa [hQtriv e he τ y (hQ.mem_source hy')] at h1
    -- where nothing is left
    let S : Set V := ⋃ b ∈ u, (fun v => v - b) ⁻¹' (punctured Γ s)ᶜ
    have hS : IsClosed S := u.finite_toSet.isClosed_biUnion fun b _ =>
      (isOpen_punctured hΓ (by linarith)).isClosed_compl.preimage (continuous_sub_right b)
    have hmemS : ∀ v, v ∈ S ↔ ∃ b ∈ u, ∃ γ ∈ Γ, dist v (b + γ) ≤ s := fun v => by
      simp only [S, punctured, mem_iUnion, mem_preimage, mem_compl_iff, mem_ofPred_eq, not_forall,
        not_lt, exists_prop]
      refine exists_congr fun b => and_congr_right fun _ => exists_congr fun γ =>
        and_congr_right fun _ => ?_
      rw [← dist_add_right (v - b) γ b, sub_add_cancel, add_comm γ b]
    -- a time for which the points near the new ball stay near it
    have htrack : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z ∈ K ×ˢ P.block (closedBall a s) hA,
        R.fn ((t, z.1), z.2) ∈ P.over (ball a (2 * s)) ∩ P.height ⁻¹' Iio h' := by
      refine (hK.prod (P.isCompact_block _ (isCompact_closedBall a s) hA))
        |>.eventually_forall_of_forall_eventually fun z hz => ?_
      have hcR : ContinuousAt (fun q : ℝ × (E × Y.carrier) => R.fn ((q.1, q.2.1), q.2.2)) (0, z) :=
        ContinuousAt.comp (g := R.fn) (f := fun q : ℝ × (E × Y.carrier) => ((q.1, q.2.1), q.2.2))
          (R.continuousOn_fn.continuousAt (R.open_source.mem_nhds (hRs _ hz.2.1))) (by fun_prop)
      refine hcR.eventually_mem ((isOpen_below isOpen_ball h').mem_nhds ?_)
      show R.fn ((0, z.1), z.2) ∈ _
      rw [hR0 _ _ hz.2.1]
      exact ⟨⟨hz.2.1, closedBall_subset_ball (by linarith) hz.2.2.1⟩,
        hz.2.2.2.trans_lt (by rw [hA_def]; linarith)⟩
    obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 htrack
    set T' := min T (ε / 2) with hT'_def
    have hT' : 0 < T' := lt_min hT (by linarith)
    have hT'T : T' ≤ T := min_le_left _ _
    obtain ⟨φ, hφ, hφid, hφle⟩ := exists_bent_time hT'
    have htime : ∀ τ σ : ℝ, |Real.smoothTransition τ * φ σ| ≤ T' := fun τ σ => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hφle σ)
    let H := R.pullback (fun q : ℝ × ℝ × E => (Real.smoothTransition q.1 * φ q.2.1, q.2.2))
      (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        (hφ.comp contDiff_snd.fst)).prodMk contDiff_snd.snd)
    have hHs : ∀ q : (ℝ × ℝ × E) × Y.carrier, q.2 ∈ P.domain → q ∈ H.source :=
      fun q hq => hRs (_, q.2) hq
    let B := P.block (closedBall a (2 * s)) h'
    have hB : IsClosed B := isClosed_block (isCompact_closedBall a (2 * s)) h'
    let A : Set ((ℝ × E) × Y.carrier) := univ ×ˢ (B ∩ P.height ⁻¹' Ici hA) ∪
      (univ ×ˢ K) ×ˢ (B ∩ P.coord ⁻¹' S)
    have hAc : IsClosed A := (isClosed_univ.prod
      ((P.continuousOn_height.mono (block_subset_domain _ _)).preimage_isClosed_of_isClosed hB
        isClosed_Ici)).union ((isClosed_univ.prod hK.isClosed).prod
      ((P.continuousOn_coord.mono (block_subset_domain _ _)).preimage_isClosed_of_isClosed hB hS))
    have hfix : H.FixedNear A := by
      rintro ⟨⟨σ, e⟩, y⟩ hz
      rcases hz with ⟨-, hyB, hyh⟩ | ⟨⟨-, he⟩, hyB, hyS⟩
      · filter_upwards [(continuous_snd.tendsto ((σ, e), y)).eventually
          ((P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Ioi).mem_nhds
            (show y ∈ P.domain ∩ P.height ⁻¹' Ioi h₁ from
              ⟨hyB.1, show h₁ < P.height y by
                have := (show hA ≤ P.height y from hyh); linarith⟩))] with w hw τ
        exact ⟨hHs (((τ, w.1.1, w.1.2)), w.2) hw.1, hRh (_, w.2) hw.1 (le_of_lt hw.2)⟩
      · have hc : Tendsto (fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)) (𝓝 ((σ, e), y))
            (𝓝 (e, y)) := (by fun_prop : Continuous _).tendsto' _ _ rfl
        filter_upwards [hc.eventually (hQG e he y hyB.1 ((hmemS _).1 hyS)),
          (continuous_snd.tendsto ((σ, e), y)).eventually (P.isOpen_domain.mem_nhds hyB.1)]
          with w hw hwd τ
        refine ⟨hHs _ hwd, ?_⟩
        show R.fn ((Real.smoothTransition τ * φ w.1.1, w.1.2), w.2) = w.2
        rw [hRfn ((Real.smoothTransition τ * φ w.1.1, w.1.2), w.2) hwd,
          ← hw _ (abs_le.1 ((htime τ w.1.1).trans hT'T))]
        exact Q.symm_fn_fn (hQ.mem_source hwd)
    obtain ⟨Ψ, hΨ⟩ := hIE (ℝ × E) H
      ((Icc (-T') T' ×ˢ K) ×ˢ P.block (closedBall a s) hA)
      (univ ×ˢ (P.over (ball a (2 * s)) ∩ P.height ⁻¹' Iio h')) A
      (fun q y hy => by
        have hy' : y ∈ P.domain := by
          have h1 : ((Real.smoothTransition 0 * φ q.1, q.2), y) ∈ R.source := hy
          exact (hG.source_eq ▸ (PartialFamily.mem_trans_source.1 h1).1 :
            ((Real.smoothTransition 0 * φ q.1, q.2), y) ∈ univ ×ˢ P.domain).2
        show R.fn ((Real.smoothTransition 0 * φ q.1, q.2), y) = y
        rw [Real.smoothTransition.zero, zero_mul, hR0 _ _ hy'])
      ((isCompact_Icc.prod hK).prod (P.isCompact_block _ (isCompact_closedBall a s) hA))
      (isOpen_univ.prod (isOpen_below isOpen_ball h')) (fun z hz => ⟨trivial, hO hz.2.1.1⟩)
      hAc hfix (by
        rintro ⟨⟨σ, e⟩, y⟩ ⟨⟨-, he⟩, hy⟩ τ -
        refine ⟨hHs _ hy.1, trivial, hεt ?_ (e, y) ⟨he, hy⟩⟩
        rw [dist_zero_right, Real.norm_eq_abs]
        linarith [htime τ σ, min_le_right T (ε / 2)])
    have hΨout : ∀ z : (ℝ × E) × Y.carrier, z.2 ∉ P.block (closedBall a (2 * s)) hA →
        Ψ.fn z = z.2 := fun z hz => by
      by_cases hzW : z.2 ∈ P.over (ball a (2 * s)) ∩ P.height ⁻¹' Iio h'
      · have hzb : z.2 ∈ B :=
          ⟨hzW.1.1, ball_subset_closedBall hzW.1.2, le_of_lt (show P.height z.2 < h' from hzW.2)⟩
        have hge : hA ≤ P.height z.2 := le_of_not_ge fun hle => hz ⟨hzb.1, hzb.2.1, hle⟩
        exact (hΨ.fixed z (Or.inl ⟨trivial, hzb, hge⟩)).self_of_nhds
      · exact hΨ.eq_self z fun hm => hzW hm.2
    have hΨtriv : ∀ e, G.TrivialAt e → ∀ (σ : ℝ) y, Ψ.fn ((σ, e), y) = y := fun e he σ y =>
      hΨ.trivial (σ, e) (fun τ y' hy' => hRtriv e he _ y' hy') y
    have hΨ0 : ∀ e y, Ψ.fn (((0 : ℝ), e), y) = y := fun e y => hΨ.trivial (0, e) (fun τ y' hy' => by
      show R.fn ((Real.smoothTransition τ * φ 0, e), y') = y'
      rw [hφid 0 (by rw [abs_zero]; linarith), mul_zero]
      have h1 : ((Real.smoothTransition τ * φ 0, e), y') ∈ R.source := hy'
      exact hR0 e y' (hG.source_eq ▸ (PartialFamily.mem_trans_source.1 h1).1 :
        ((Real.smoothTransition τ * φ 0, e), y') ∈ univ ×ˢ P.domain).2) y
    obtain ⟨Ψp, hΨps, hΨpt, hΨpin, hΨpfar, hΨph, hΨpγ, hΨptrunc⟩ :=
      exists_periodic_sum (P := P) hΓ (s := 2 * s) (by linarith) (by linarith)
        (Z := {q : ℝ × E | q.1 = 0 ∨ G.TrivialAt q.2}) hΨ.isMove hΨout (by
          rintro ⟨σ, e⟩ (hσ | he) y
          · simp only at hσ
            subst hσ
            exact hΨ0 e y
          · exact hΨtriv e he σ y)
    have hΨpm : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain → z ∈ Ψp.source :=
      fun z hz => hΨps ▸ ⟨trivial, hz⟩
    have hΨpd : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain → Ψp.fn z ∈ P.domain :=
      fun z hz => (hΨpt ▸ Ψp.mk_fn_mem_target (hΨpm z hz)).2
    have hΨpid : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain → z.1.1 = 0 ∨ G.TrivialAt z.1.2 →
        Ψp.fn z = z.2 := by
      intro z hz hze
      by_cases hnear : ∃ γ ∈ Γ, dist (P.coord z.2) (a + γ) ≤ 2 * s
      · obtain ⟨γ, hγ, hd⟩ := hnear
        rw [hΨpin γ hγ z hz hd]
        obtain ⟨⟨σ, e⟩, y⟩ := z
        rcases hze with hσ | he
        · simp only at hσ
          subst hσ
          rw [hΨ0, P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz]
        · rw [hΨtriv e he, P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz]
      · push Not at hnear
        exact hΨpfar z hz hnear
    have hQfn : ∀ z : (ℝ × E) × Y.carrier, z.2 ∈ P.domain →
        (Ψp.trans Q).fn z = Q.fn (z.1, Ψp.fn z) :=
      fun z hz => PartialFamily.fn_trans (hΨpm z hz)
    refine ⟨T' / 4, by linarith, hA, by rw [hA_def]; linarith, by rw [hA_def]; linarith,
      Ψp.trans Q, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · ext z
      rw [PartialFamily.mem_trans_source]
      exact ⟨fun hz => hΨps ▸ hz.1, fun hz => ⟨hΨpm z hz.2, hQ.mem_source (hΨpd z hz.2)⟩⟩
    · ext z
      change z ∈ (Q.symm.trans Ψp.symm).source ↔ _
      rw [PartialFamily.mem_trans_source]
      exact ⟨fun hz => hQ.target_eq ▸ hz.1, fun hz => ⟨hQ.mem_target hz.2,
        show (z.1, Q.symm.fn z) ∈ Ψp.target by
          rw [hΨpt]; exact ⟨trivial, hQ.symm_mem_domain hz.2⟩⟩⟩
    · intro e y hy
      have hy' : y ∈ P.domain := by
        have h1 := (PartialFamily.mem_trans_source.1 hy).1
        rw [hΨps] at h1
        exact h1.2
      rw [hQfn _ hy', hΨpid _ hy' (Or.inl rfl)]
      exact hQ.startsAtId e y (hQ.mem_source hy')
    · intro z hz hzh
      rw [hQfn z hz]
      have h1 : Ψp.fn z = z.2 := by
        by_cases hnear : ∃ γ ∈ Γ, dist (P.coord z.2) (a + γ) ≤ 2 * s
        · obtain ⟨γ, hγ, hd⟩ := hnear
          rw [hΨpin γ hγ z hz hd]
          by_cases hb : P.shift (-γ) z.2 ∈ P.block (closedBall a (2 * s)) hA
          · have hb' : P.shift (-γ) z.2 ∈ B :=
              block_mono subset_rfl (by rw [hA_def]; linarith) hb
            rw [(hΨ.fixed (z.1, P.shift (-γ) z.2) (Or.inl ⟨trivial, hb', by
                rw [mem_preimage, mem_Ici, P.height_shift _ hz]; exact hzh⟩)).self_of_nhds,
              P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz]
          · rw [hΨout _ hb, P.shift_shift _ _ hz, add_neg_cancel, P.shift_zero hz]
        · push Not at hnear
          exact hΨpfar z hz hnear
      rw [h1]
      exact hQ.eq_of_le_height z hz (le_trans (by rw [hA_def]; linarith) hzh)
    · intro γ hγ z hz
      rw [hQfn (z.1, P.shift γ z.2) (P.shift_mem _ hz), hQfn z hz, hΨpγ γ hγ z hz]
      exact hQ.fn_shift γ hγ (z.1, Ψp.fn z) (hΨpd z hz)
    · intro e he τ y hy
      have hy' : y ∈ P.domain := by
        have h1 := (PartialFamily.mem_trans_source.1 hy).1
        rw [hΨps] at h1
        exact h1.2
      rw [hQfn _ hy', hΨpid _ hy' (Or.inr he)]
      exact hQtriv e he τ y (hQ.mem_source hy')
    · refine (hQtrunc.comp ?_).congr hQfn
      obtain ⟨L, hL, hF⟩ := hΨptrunc
      refine ⟨L, hL, fun M => ?_⟩
      obtain ⟨F, hm, hout, hd, heq, hZ⟩ := hF M
      exact ⟨F, hm, fun z hz => hout z fun hb => hz (block_mono subset_rfl
        (by rw [hA_def]; linarith) hb), hd, heq, fun q hq => hZ q (Or.inr hq)⟩
    intro e he y hy hex
    obtain ⟨b, hb, γ, hγ, hd⟩ := hex
    have hc : Tendsto (fun w : E × Y.carrier => (w.1, P.coord w.2)) (𝓝 (e, y))
        (𝓝 (e, P.coord y)) := continuousAt_fst.prodMk
      (ContinuousAt.comp (g := P.coord) (f := Prod.snd)
        (P.continuousOn_coord.continuousAt (P.isOpen_domain.mem_nhds hy)) continuousAt_snd)
    have hev₀ : ∀ᶠ w in 𝓝 (e, y), w.2 ∈ P.domain :=
      (continuous_snd.tendsto (e, y)).eventually (P.isOpen_domain.mem_nhds hy)
    have hIcc : Icc (-(T' / 4)) (T' / 4) ⊆ Icc (-T') T' :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hIccT : Icc (-(T' / 4)) (T' / 4) ⊆ Icc (-T) T :=
      Icc_subset_Icc (by linarith) (by linarith)
    have hshift : ∀ v : V, Tendsto (fun q : (E × Y.carrier) × ℝ =>
        ((q.2, q.1.1), P.shift v q.1.2)) (𝓝 ((e, y), 0)) (𝓝 ((0, e), P.shift v y)) ∧
        ∀ σ : ℝ, Tendsto (fun q : (E × Y.carrier) × ℝ => ((q.2, q.1.1), P.shift v q.1.2))
          (𝓝 ((e, y), σ)) (𝓝 ((σ, e), P.shift v y)) := by
      intro v
      have hcont : ∀ σ : ℝ, ContinuousAt (fun q : (E × Y.carrier) × ℝ =>
          ((q.2, q.1.1), P.shift v q.1.2)) ((e, y), σ) := fun σ =>
        ((continuousAt_snd.prodMk continuousAt_fst.fst).prodMk
          (ContinuousAt.comp (g := fun u => P.shift v u)
            (f := fun q : (E × Y.carrier) × ℝ => q.1.2)
            ((P.continuousOn_shift.comp (continuousOn_const.prodMk continuousOn_id) fun u hu =>
              ⟨trivial, hu⟩).continuousAt (P.isOpen_domain.mem_nhds hy)) continuousAt_fst.snd))
      exact ⟨hcont 0, fun σ => hcont σ⟩
    have hhigh : hA < P.height y → ∀ᶠ w in 𝓝 (e, y), hA < P.height w.2 := fun hyh =>
      (continuous_snd.tendsto (e, y)).eventually
        (((P.continuousOn_height.continuousAt (P.isOpen_domain.mem_nhds hy)).eventually
          (eventually_gt_nhds hyh)))
    rcases Finset.mem_insert.1 hb with rfl | hb
    · -- near the translates of the new ball the new part is what was left
      have hball : ∀ᶠ w in 𝓝 (e, y), dist (P.coord w.2) (b + γ) ≤ 2 * s :=
        (hc.eventually ((continuous_snd.tendsto _).eventually
          (ball_mem_nhds (P.coord y) (show (0 : ℝ) < s by linarith)))).mono
          fun w hw => (dist_triangle _ (P.coord y) _).trans (by linarith [mem_ball.1 hw])
      have hy₀ : P.shift (-γ) y ∈ P.domain := P.shift_mem _ hy
      suffices hev : ∀ᶠ w in 𝓝 (e, y), ∀ σ ∈ Icc (-(T' / 4)) (T' / 4),
          Ψ.fn ((σ, w.1), P.shift (-γ) w.2) = R.fn ((σ, w.1), P.shift (-γ) w.2) by
        filter_upwards [hev, hball, hev₀] with w hw hwb hwd σ hσ
        rw [hQfn _ hwd, hΨpin γ hγ ((σ, w.1), w.2) hwd hwb, hw σ hσ,
          ← hRγ γ hγ ((σ, w.1), P.shift (-γ) w.2) (P.shift_mem _ hwd), P.shift_shift _ _ hwd,
          add_neg_cancel, P.shift_zero hwd, hRfn _ hwd]
        exact Q.fn_symm_fn (z := ((σ, w.1), G.fn ((σ, w.1), w.2))) (hQ.mem_target (hG.mem_domain (z := ((σ, w.1), w.2)) hwd))
      by_cases hyh : P.height y ≤ hA
      · refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ hσ => ?_
        have hz₀ : ((σ, e), P.shift (-γ) y) ∈
            (Icc (-T') T' ×ˢ K) ×ˢ P.block (closedBall b s) hA :=
          ⟨⟨hIcc hσ, he⟩, (mem_block_shift_neg hy).2 ⟨hy, mem_closedBall.2 hd, hyh⟩⟩
        have hσ' : ∀ᶠ q : (E × Y.carrier) × ℝ in 𝓝 ((e, y), σ), |q.2| < T' / 2 :=
          (continuous_snd.abs.tendsto ((e, y), σ)).eventually
            (eventually_lt_nhds (show |σ| < T' / 2 by linarith [abs_le.2 hσ]))
        filter_upwards [(hshift (-γ)).2 σ |>.eventually (hΨ.exact_near _ hz₀), hσ'] with q hq hqσ
        refine hq.2.trans ?_
        show R.fn ((Real.smoothTransition 1 * φ q.2, q.1.1), _) = _
        rw [Real.smoothTransition.one, one_mul, hφid q.2 hqσ.le]
      · push Not at hyh
        filter_upwards [hhigh hyh, hev₀] with w hw hwd σ _
        rw [hΨout ((σ, w.1), P.shift (-γ) w.2) fun hbk => by
          have h2 := hbk.2.2; rw [P.height_shift _ hwd] at h2; linarith,
          hRh ((σ, w.1), P.shift (-γ) w.2) (P.shift_mem _ hwd)
            (by rw [P.height_shift _ hwd]; linarith)]
    · -- near the earlier balls the new part is the identity
      suffices hev : ∀ᶠ w in 𝓝 (e, y), ∀ σ ∈ Icc (-(T' / 4)) (T' / 4),
          Ψp.fn ((σ, w.1), w.2) = w.2 by
        filter_upwards [hev, hev₀, hQG e he y hy ⟨b, hb, γ, hγ, hd⟩] with w hw hwd hwQ σ hσ
        rw [hQfn _ hwd, hw σ hσ]
        exact hwQ σ (hIccT hσ)
      by_cases hyh : P.height y ≤ hA
      swap
      · push Not at hyh
        filter_upwards [hhigh hyh, hev₀] with w hw hwd σ _
        exact hΨph ((σ, w.1), w.2) hwd hw
      by_cases hnear : ∃ γ' ∈ Γ, dist (P.coord y) (a + γ') ≤ 2 * s
      · obtain ⟨γ', hγ', hd'⟩ := hnear
        have hz₀ : P.shift (-γ') y ∈ B ∩ P.coord ⁻¹' S := by
          refine ⟨block_mono subset_rfl (by rw [hA_def]; linarith)
            ((mem_block_shift_neg hy).2 ⟨hy, mem_closedBall.2 hd', hyh⟩), (hmemS _).2
              ⟨b, hb, γ - γ', Γ.sub_mem hγ hγ', ?_⟩⟩
          rw [P.coord_shift _ hy, ← sub_eq_add_neg, add_sub, dist_sub_right]
          exact hd
        have hsep : ∀ᶠ w in 𝓝 (e, y), dist (P.coord w.2) (P.coord y) < s :=
          hc.eventually ((continuous_snd.tendsto _).eventually (ball_mem_nhds (P.coord y) (by linarith)))
        have hfixev : ∀ᶠ w in 𝓝 (e, y), ∀ σ ∈ Icc (-(T' / 4)) (T' / 4),
            Ψ.fn ((σ, w.1), P.shift (-γ') w.2) = P.shift (-γ') w.2 := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun σ _ => ?_
          exact ((hshift (-γ')).2 σ).eventually (hΨ.fixed _ (Or.inr ⟨⟨trivial, he⟩, hz₀⟩))
        filter_upwards [hfixev, hsep, hev₀] with w hw hws hwd σ hσ
        by_cases hwnear : ∃ δ ∈ Γ, dist (P.coord w.2) (a + δ) ≤ 2 * s
        · obtain ⟨δ, hδ, hδd⟩ := hwnear
          obtain rfl : δ = γ' := by
            by_contra hne
            have h1 := hΓ _ (Γ.sub_mem hδ hγ') (sub_ne_zero.2 hne)
            rw [← dist_eq_norm, ← dist_add_left a] at h1
            linarith [dist_triangle_left (a + δ) (a + γ') (P.coord w.2),
              dist_triangle (P.coord w.2) (P.coord y) (a + γ')]
          rw [hΨpin δ hδ ((σ, w.1), w.2) hwd hδd, hw σ hσ, P.shift_shift _ _ hwd,
            add_neg_cancel, P.shift_zero hwd]
        · push Not at hwnear
          exact hΨpfar ((σ, w.1), w.2) hwd hwnear
      · push Not at hnear
        have hopen : ∀ᶠ w in 𝓝 (e, y), P.coord w.2 - a ∈ punctured Γ (2 * s) := by
          refine hc.eventually ((continuous_snd.tendsto _).eventually
            (((isOpen_punctured hΓ (by linarith)).preimage (continuous_sub_right a)).mem_nhds ?_))
          intro δ hδ
          rw [← dist_add_right (P.coord y - a) δ a, sub_add_cancel, add_comm δ a]
          exact hnear δ hδ
        filter_upwards [hopen, hev₀] with w hw hwd σ _
        refine hΨpfar ((σ, w.1), w.2) hwd fun δ hδ => ?_
        have h1 := hw δ hδ
        rwa [← dist_add_right (P.coord w.2 - a) δ a, sub_add_cancel, add_comm δ a] at h1

end EuclideanFactor

end Topology
