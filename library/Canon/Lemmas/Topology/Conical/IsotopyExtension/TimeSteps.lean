/-
Isotopy extension from its short-time form.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.ShortTime
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Long isotopies as composites of short ones

With the starting time as a further parameter, one short time serves for all starting times in
the unit interval; so finitely many steps extend an isotopy.

## Main definitions

* `Topology.PartialFamily.shift H`: the isotopy `s ↦ H (t + s) ∘ H t ⁻¹` over `(t, e)`.

## Main results

* `Topology.LocallyExtendable.isotopyExtensionIn`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}
  {O : Set Y.carrier}

/-- The isotopy `H` started at the time `t`, with `t` as a parameter. -/
def PartialFamily.shift (H : PartialFamily (ℝ × E) Y) : PartialFamily (ℝ × ℝ × E) Y :=
  (H.symm.pullback (fun p : ℝ × ℝ × E => (p.2.1, p.2.2))
      (contDiff_snd.fst.prodMk contDiff_snd.snd)).trans
    (H.pullback (fun p : ℝ × ℝ × E => (p.2.1 + p.1, p.2.2))
      ((contDiff_snd.fst.add contDiff_fst).prodMk contDiff_snd.snd))

theorem PartialFamily.mem_shift_source {H : PartialFamily (ℝ × E) Y} {s t : ℝ} {e : E}
    {y : Y.carrier} :
    ((s, t, e), y) ∈ H.shift.source ↔ ((t, e), y) ∈ H.target ∧
      ((t + s, e), H.symm.fn ((t, e), y)) ∈ H.source :=
  mem_trans_source

theorem PartialFamily.shift_fn {H : PartialFamily (ℝ × E) Y} {s t : ℝ} {e : E} {y : Y.carrier}
    (h : ((t, e), y) ∈ H.target) :
    H.shift.fn ((s, t, e), y) = H.fn ((t + s, e), H.symm.fn ((t, e), y)) :=
  fn_trans h

theorem PartialFamily.StartsAtId.shift (H : PartialFamily (ℝ × E) Y) : H.shift.StartsAtId := by
  rintro ⟨t, e⟩ y hy
  have h := (mem_shift_source.1 hy).1
  rw [shift_fn h, add_zero]
  exact H.fn_symm_fn h

/-- The isotopy started at `t`, read at the position reached at the time `t`. -/
theorem PartialFamily.shift_apply {H : PartialFamily (ℝ × E) Y} {s t : ℝ} {e : E} {y : Y.carrier}
    (ht : ((t, e), y) ∈ H.source) (hts : ((t + s, e), y) ∈ H.source) :
    ((s, t, e), H.fn ((t, e), y)) ∈ H.shift.source ∧
      H.shift.fn ((s, t, e), H.fn ((t, e), y)) = H.fn ((t + s, e), y) := by
  have h := H.mk_fn_mem_target ht
  have he : H.symm.fn ((t, e), H.fn ((t, e), y)) = y := H.symm_fn_fn ht
  exact ⟨mem_shift_source.2 ⟨h, by rwa [he]⟩, by rw [shift_fn h, he]⟩


theorem PartialFamily.FixedNear.shift {H : PartialFamily (ℝ × E) Y} {A : Set (E × Y.carrier)}
    (h : H.FixedNear A) : H.shift.FixedNear ((fun w => (w.1.2, w.2)) ⁻¹' A) := fun z hz =>
  (((by fun_prop : Continuous fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)).tendsto z).eventually
    (h _ hz)).mono fun w hw s => by
      obtain ⟨⟨t, e⟩, y⟩ := w
      obtain ⟨h1, h2⟩ := hw t
      obtain ⟨h3, h4⟩ := hw (t + s)
      obtain ⟨h5, h6⟩ := shift_apply h1 h3
      rw [h2] at h5 h6
      exact ⟨h5, h6.trans h4⟩

/-- **Isotopies extend if short isotopies extend locally.** -/
theorem LocallyExtendable.isotopyExtensionIn (hO : LocallyExtendable Y O) :
    IsotopyExtensionIn Y O := by
  intro E _ _ _ H C W A hH hC hW hWO hA hHA htr
  have hpath : ContinuousOn (fun q : ℝ × (E × Y.carrier) =>
      ((q.1, q.2.1), H.fn ((q.1, q.2.1), q.2.2))) (Icc (0 : ℝ) 1 ×ˢ C) :=
    (continuous_fst.prodMk continuous_snd.fst).continuousOn.prodMk
      (H.continuousOn_fn.comp (by fun_prop : Continuous fun q : ℝ × (E × Y.carrier) =>
        ((q.1, q.2.1), q.2.2)).continuousOn fun q hq => (htr q.2 hq.2 q.1 hq.1).1)
  obtain ⟨T, hT, Φ, hΦ⟩ := hO.exists_short_flows (E := ℝ × E)
    (W := (fun w => (w.1.2, w.2)) ⁻¹' W) (hW.preimage (by fun_prop))
    (fun w hw => ⟨trivial, (hWO hw).2⟩) (StartsAtId.shift H)
    ((isCompact_Icc.prod hC).image_of_continuousOn hpath) (by
      rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      obtain ⟨hs, hw⟩ := htr z hz t ht
      exact ⟨hw, (shift_apply (s := 0) hs (by rwa [add_zero])).1⟩)
    (hA.preimage (f := fun w : (ℝ × E) × Y.carrier => (w.1.2, w.2)) (by fun_prop)) hHA.shift
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hT.1
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  set δ : ℝ := 1 / (N + 1) / T with hδ
  have hδI : δ ∈ Icc (0 : ℝ) 1 :=
    ⟨by have := hT.1; positivity, by rw [hδ, div_le_one hT.1]; exact hN.le⟩
  have hTδ : T * δ = 1 / (N + 1) := mul_div_cancel₀ _ hT.1.ne'
  suffices hind : ∀ n : ℕ, n ≤ N + 1 → ∃ Ψ, (H.scale (n / (N + 1))).Solves Ψ C W A by
    obtain ⟨Ψ, hΨ⟩ := hind (N + 1) le_rfl
    push_cast at hΨ
    rw [div_self hN0.ne'] at hΨ
    exact ⟨Ψ, hΨ.congr (fun w => by simp) fun w _ => by simp⟩
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨PartialFamily.refl E Y, isMove_refl, fun z hz => ?_, fun _ _ => rfl,
      fun _ _ => Eventually.of_forall fun _ => rfl, fun _ _ _ => rfl⟩
    filter_upwards [H.isOpen_sourceAtZero.mem_nhds
      (htr z hz 0 (left_mem_Icc.2 zero_le_one)).1] with w hw
    have hw' : ((0, w.1), w.2) ∈ H.source := hw
    simp only [Nat.cast_zero, zero_div, mem_scale_source, scale_fn, zero_mul, refl_fn]
    exact ⟨hw', (hH _ _ hw').symm⟩
  | succ n ih =>
    intro hn
    obtain ⟨Ψ, hΨ⟩ := ih (Nat.le_of_succ_le hn)
    set t : ℝ := n / (N + 1) with ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [ht, div_le_one hN0]
      exact_mod_cast Nat.le_of_succ_le hn⟩
    have ht' : ((n + 1 : ℕ) : ℝ) / (N + 1) = t + 1 / (N + 1) := by
      rw [ht, Nat.cast_succ, add_div]
    have ht'0 : (0 : ℝ) < t + 1 / (N + 1) := by positivity
    rw [ht']
    let G : PartialFamily E Y :=
      Φ.pullback (fun e => (δ, t, e)) (contDiff_const.prodMk (contDiff_atTime t))
    refine ⟨Ψ.trans G, hΨ.isMove.trans (hΦ.isMove.pullback _), fun z hz => ?_, fun z hz => ?_,
      fun z hz => ?_, fun e he y => ?_⟩
    · obtain ⟨hzt, -⟩ := htr z hz t htI
      have hc : Tendsto (fun w : E × Y.carrier => ((t, w.1), H.fn ((t, w.1), w.2))) (𝓝 z)
          (𝓝 ((t, z.1), H.fn ((t, z.1), z.2))) :=
        ContinuousAt.prodMk (continuousAt_const.prodMk continuousAt_fst)
          (ContinuousAt.comp (g := H.fn) (f := fun w : E × Y.carrier => ((t, w.1), w.2))
            (H.continuousOn_fn.continuousAt (H.open_source.mem_nhds hzt)) (by fun_prop))
      filter_upwards [hΨ.exact_near z hz,
        hc.eventually (hΦ.exact_near _ ⟨(t, z), ⟨htI, hz⟩, rfl⟩)] with w ⟨hs, he⟩ hw
      simp only [mem_scale_source, scale_fn, mul_one] at hs he ⊢
      obtain ⟨hs', he'⟩ := hw δ hδI
      simp only [mem_scale_source, scale_fn, hTδ] at hs' he'
      have hts := (mem_shift_source.1 hs').2
      rw [H.symm_fn_fn (z := ((t, w.1), w.2)) hs] at hts
      refine ⟨hts, ?_⟩
      rw [fn_trans (hΨ.isMove.mem_source w), he]
      exact he'.trans (shift_apply hs hts).2
    · rw [fn_trans (hΨ.isMove.mem_source z), hΨ.eq_self z hz]
      exact hΦ.eq_self δ ((t, z.1), z.2) hz
    · filter_upwards [hΨ.fixed z hz, ((by fun_prop : Continuous fun w : E × Y.carrier =>
          ((δ, t, w.1), w.2)).tendsto' z ((δ, t, z.1), z.2) rfl).eventually
            (hΦ.fixed δ ((t, z.1), z.2) hz)] with w hw hw'
      rw [fn_trans (hΨ.isMove.mem_source w), hw]
      exact hw'
    · have he' : H.TrivialAt e := TrivialAt.of_scale ht'0.ne' he
      have hΨe : Ψ.fn (e, y) = y := hΨ.trivial e (fun τ y' hy' => he' _ _ hy') y
      rw [fn_trans (hΨ.isMove.mem_source _), hΨe]
      refine hΦ.trivial (t, e) (fun τ y' hy' => ?_) δ y (hΦ.isMove.mem_source _)
      obtain ⟨h1, h2⟩ := mem_shift_source.1 hy'
      simp only [scale_fn]
      rw [shift_fn h1, he' _ _ h2]
      have h4 := H.fn_symm_fn h1
      rw [he' _ _ (H.mk_symm_fn_mem_source h1)] at h4
      exact h4

end Topology
