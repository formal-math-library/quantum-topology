import Canon.Lemmas.Planar.CoherentUnique
import Canon.Lemmas.Topology.FiniteIntervals
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Curves are cut

The part of finitely many disjoint curves outside an open set consists again of finitely many
disjoint curves, when the curves cross the boundary of this set.

## Main definitions

* `PlanarAlgebra.CurveSystem.RunsAlong`: the curves of a system run along curves of another one.

## Main results

* `PlanarAlgebra.CurveSystem.exists_cut`: the curves outside an open set.
* `PlanarAlgebra.CurveSystem.IsCoherent.sdiff`: the regions of these curves.
-/

open Set Filter Topology FiniteIntervals
open scoped ContDiff

namespace PlanarAlgebra

/-- The curves of `D` run along curves of `C` in the same direction. -/
def CurveSystem.RunsAlong (D C : CurveSystem) : Prop :=
  ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s', ∃ t' ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
    D.curve s t = C.curve s' t' ∧ deriv (D.curve s) t = r • deriv (C.curve s') t'

/-- Finitely many arcs and closed curves with any names form a curve system. -/
theorem exists_curveSystem {ι κ : Type*} [Finite ι] [Finite κ] (γ : ι ⊕ κ → ℝ → ℂ)
    (smooth : ∀ s, ContDiff ℝ ∞ (γ s)) (regular : ∀ s t, deriv (γ s) t ≠ 0)
    (injOn_arc : ∀ a, InjOn (γ (.inl a)) (Icc 0 1))
    (periodic : ∀ c, Function.Periodic (γ (.inr c)) 1)
    (injOn_loop : ∀ c, InjOn (γ (.inr c)) (Ico 0 1))
    (disjoint : Pairwise fun s s' => Disjoint (γ s '' Icc 0 1) (γ s' '' Icc 0 1)) :
    ∃ (C : CurveSystem) (e : Fin C.m ≃ ι) (f : Fin C.l ≃ κ), ∀ s, C.curve s = γ (s.map e f) := by
  let e := (Finite.equivFin ι).symm
  let f := (Finite.equivFin κ).symm
  have h : Function.Injective (Sum.map e f) := Sum.map_injective.2 ⟨e.injective, f.injective⟩
  exact ⟨{
    m := Nat.card ι
    l := Nat.card κ
    curve := fun s => γ (s.map e f)
    smooth := fun s => smooth _
    regular := fun s => regular _
    injOn_arc := fun a => injOn_arc _
    periodic := fun c => periodic _
    injOn_loop := fun c => injOn_loop _
    disjoint := fun s s' hs => disjoint (h.ne hs) }, e, f, fun _ => rfl⟩

/-- Different end points of arcs are different points. -/
theorem CurveSystem.eq_of_curve_eq_endpoint (C : CurveSystem) {s : Fin C.m ⊕ Fin C.l} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {x : Fin C.m × Bool} (h : C.curve s t = C.endpoint x) :
    s = .inl x.1 ∧ t = bif x.2 then 1 else 0 := by
  have hx : (bif x.2 then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by rcases x.2 <;> simp
  obtain rfl : s = .inl x.1 := by_contra fun hs =>
    disjoint_left.1 (C.disjoint hs) (mem_image_of_mem _ ht) ⟨_, hx, h.symm⟩
  exact ⟨rfl, C.injOn_arc x.1 ht hx h⟩

theorem CurveSystem.injective_endpoint (C : CurveSystem) : Function.Injective C.endpoint := by
  rintro ⟨a, β⟩ ⟨a', β'⟩ h
  have h1 := C.eq_of_curve_eq_endpoint (s := .inl a) (t := bif β then 1 else 0)
    (by rcases β <;> simp) h
  obtain rfl := Sum.inl_injective h1.1
  rcases β <;> rcases β' <;> simp_all

/-- A closed curve can be followed from a point of the interval `[0, 1)`. -/
theorem CurveSystem.exists_curve_add_eq (C : CurveSystem) (c : Fin C.l) (x : ℝ) :
    ∃ y ∈ Ico (0 : ℝ) 1, ∀ u, C.curve (.inr c) (x + u) = C.curve (.inr c) (y + u) := by
  refine ⟨Int.fract x, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, fun u => ?_⟩
  have h := ((C.periodic c).int_mul ⌊x⌋).sub_eq (x + u)
  rw [← h, mul_one, ← Int.self_sub_floor, sub_add_eq_add_sub]

/-- **Curves are cut along the boundary of an open set.** -/
theorem CurveSystem.exists_cut (C : CurveSystem) {U : Set ℂ} (hU : IsOpen U)
    (hend : Disjoint (range C.endpoint) (frontier U))
    (hcross : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, C.curve s t ∈ frontier U →
      IsStart (C.curve s ⁻¹' Uᶜ) t ∨ IsStop (C.curve s ⁻¹' Uᶜ) t) :
    ∃ D : CurveSystem, D.support = C.support \ U ∧
      range D.endpoint = C.support ∩ frontier U ∪ range C.endpoint \ U ∧
      (∀ x, D.endpoint x ∉ frontier U → ∃ a, D.endpoint x = C.endpoint (a, x.2)) ∧
      D.RunsAlong C := by
  classical
  let κ := {c : Fin C.l // ∃ t, C.curve (.inr c) t ∈ U}
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin C.m ⊕ κ → Fin C.m ⊕ Fin C.l, σ = Sum.map id Subtype.val := ⟨_, rfl⟩
  have hσi : Function.Injective σ :=
    hσ ▸ Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  obtain ⟨τ, hτ, hτU⟩ : ∃ τ : Fin C.m ⊕ κ → ℝ, (∀ a, τ (.inl a) = 0) ∧
      ∀ c, C.curve (σ (.inr c)) (τ (.inr c)) ∈ U := by
    subst hσ
    exact ⟨Sum.elim (fun _ => 0) fun c => c.2.choose, fun _ => rfl, fun c => c.2.choose_spec⟩
  -- the curves, from a point in `U` on
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin C.m ⊕ κ → ℝ → ℂ, ∀ s t, δ s t = C.curve (σ s) (τ s + t) :=
    ⟨_, fun _ _ => rfl⟩
  have hshift : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∀ u,
      C.curve (σ s) (τ s + t + u) = C.curve (σ s) (t' + u) := by
    rintro (a | c) t ht
    · exact ⟨t, ht, fun u => by rw [hτ, zero_add]⟩
    · subst hσ
      obtain ⟨y, hy, h⟩ := C.exists_curve_add_eq c.1 (τ (.inr c) + t)
      exact ⟨y, Ico_subset_Icc_self hy, h⟩
  have hδc : ∀ s, Continuous (δ s) := fun s => by
    rw [funext (hδ s)]
    exact (C.smooth _).continuous.comp (continuous_const.add continuous_id)
  have hδ0 : ∀ c, δ (.inr c) 0 ∈ U ∧ δ (.inr c) 1 ∈ U := fun c => by
    have h := hτU c
    subst hσ
    rw [hδ, hδ, add_zero]
    exact ⟨h, (C.periodic c.1 _).symm ▸ h⟩
  obtain ⟨O, hO⟩ : ∃ O : Fin C.m ⊕ κ → Set ℝ, ∀ s, O s = Icc 0 1 ∩ δ s ⁻¹' Uᶜ := ⟨_, fun _ => rfl⟩
  have hOc : ∀ s, IsCompact (O s) := fun s => by
    rw [hO]
    exact isCompact_Icc.inter_right (hU.isClosed_compl.preimage (hδc s))
  have key : ∀ s, ∀ t ∈ O s, (δ s t ∈ frontier U → IsStart (O s) t ∨ IsStop (O s) t) ∧
      (δ s t ∉ frontier U → O s ∈ 𝓝 t ∨ ∃ a, s = .inl a ∧
        (t = 0 ∧ IsStart (O s) t ∨ t = 1 ∧ IsStop (O s) t)) := fun s t ht => by
    rw [hO] at ht
    -- only arcs have ends
    have h1 : t ∈ Ioo (0 : ℝ) 1 ∨ ∃ a, s = .inl a ∧ (t = 0 ∨ t = 1) := by
      by_cases h1 : t = 0 ∨ t = 1
      · rcases s with a | c
        · exact .inr ⟨a, rfl, h1⟩
        · rcases h1 with rfl | rfl
          exacts [absurd (hδ0 c).1 ht.2, absurd (hδ0 c).2 ht.2]
      · exact .inl ⟨ht.1.1.lt_of_ne' fun h => h1 (.inl h), ht.1.2.lt_of_ne fun h => h1 (.inr h)⟩
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · have h2 : t ∈ Ioo (0 : ℝ) 1 := h1.resolve_right fun ⟨a, hs, h2⟩ => by
        subst hs hσ
        rw [hδ, hτ, zero_add] at hf
        rcases h2 with rfl | rfl
        exacts [disjoint_left.1 hend ⟨(a, false), rfl⟩ hf, disjoint_left.1 hend ⟨(a, true), rfl⟩ hf]
      obtain ⟨t', ht', h⟩ := hshift s t ht.1
      have h3 : ∀ v, δ s v = C.curve (σ s) (t' + (v - t)) := fun v => by
        rw [hδ, ← h, add_assoc, add_sub_cancel]
      have h4 : Tendsto (fun v => t' + (v - t)) (𝓝 t) (𝓝 t') := by
        have : Continuous fun v => t' + (v - t) := by fun_prop
        exact this.tendsto' t t' (by simp)
      have h5 : ∀ᶠ v in 𝓝 t, v ∈ O s ↔ t' + (v - t) ∈ C.curve (σ s) ⁻¹' Uᶜ := by
        filter_upwards [Icc_mem_nhds h2.1 h2.2] with v hv
        rw [hO, mem_inter_iff, and_iff_right hv, mem_preimage, h3]
        rfl
      rw [h3, sub_self, add_zero] at hf
      refine (hcross (σ s) t' ht' hf).imp (fun h6 => ?_) fun h6 => ?_
      · filter_upwards [h5, h4.eventually h6] with v h7 h8
        rw [h7, h8, le_add_iff_nonneg_right, sub_nonneg]
      · filter_upwards [h5, h4.eventually h6] with v h7 h8
        rw [h7, h8, add_le_iff_nonpos_right, sub_nonpos]
    · have h2 : ∀ᶠ v in 𝓝 t, δ s v ∉ U := by
        filter_upwards [(hδc s).continuousAt.eventually_mem (isClosed_closure.isOpen_compl.mem_nhds
          fun h => (closure_eq_self_union_frontier U ▸ h : δ s t ∈ U ∪ frontier U).elim ht.2 hf)]
          with v hv h
        exact hv (subset_closure h)
      obtain h1 | ⟨a, hs, rfl | rfl⟩ := h1
      · left
        filter_upwards [h2, Icc_mem_nhds h1.1 h1.2] with v h3 h4
        rw [hO]
        exact ⟨h4, h3⟩
      · refine .inr ⟨a, hs, .inl ⟨rfl, ?_⟩⟩
        filter_upwards [h2, gt_mem_nhds one_pos] with v h3 h4
        rw [hO]
        exact ⟨fun h => h.1.1, fun h => ⟨⟨h, h4.le⟩, h3⟩⟩
      · refine .inr ⟨a, hs, .inr ⟨rfl, ?_⟩⟩
        filter_upwards [h2, lt_mem_nhds one_pos] with v h3 h4
        rw [hO]
        exact ⟨fun h => h.1.2, fun h => ⟨⟨h4.le, h⟩, h3⟩⟩
  have hloc : ∀ s, IsLocallyInterval (O s) := fun s t ht => by
    by_cases h : δ s t ∈ frontier U
    · exact Or.inr ((key s t ht).1 h)
    · obtain h1 | ⟨a, -, ⟨-, h1⟩ | ⟨-, h1⟩⟩ := (key s t ht).2 h
      exacts [.inl h1, .inr (.inl h1), .inr (.inr h1)]
  have hδs : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, δ s t ∈ C.curve (σ s) '' Icc 0 1 := fun s t ht => by
    obtain ⟨t', ht', h⟩ := hshift s t ht
    refine ⟨t', ht', ?_⟩
    have h1 := h 0
    rw [add_zero, add_zero] at h1
    rw [hδ, h1]
  have hinj : ∀ s, InjOn (δ s) (O s) := by
    rintro (a | c) t ht t' ht' h <;> rw [hO] at ht ht'
    · subst hσ
      rw [hδ, hδ, hτ, zero_add, zero_add] at h
      exact C.injOn_arc a ht.1 ht'.1 h
    · have h1 : ∀ t ∈ Icc 0 1 ∩ δ (.inr c) ⁻¹' Uᶜ, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
        ⟨ht.1.1.lt_of_ne' fun h => ht.2 (h ▸ (hδ0 c).1), ht.1.2.lt_of_ne fun h =>
          ht.2 (h ▸ (hδ0 c).2)⟩
      have h2 := h1 t ht
      have h3 := h1 t' ht'
      subst hσ
      rw [hδ, hδ] at h
      obtain ⟨n, hn⟩ := exists_int_sub_eq_of_periodic (C.periodic c.1) (C.injOn_loop c.1) h
      have h4 : (-1 : ℝ) < n := by linarith [h2.1, h3.2]
      have h5 : (n : ℝ) < 1 := by linarith [h2.2, h3.1]
      have h6 : -1 < n := by exact_mod_cast h4
      have h7 : n < 1 := by exact_mod_cast h5
      obtain rfl : n = 0 := by omega
      rw [Int.cast_zero] at hn
      linarith
  have hcov : ∀ p ∈ C.support, p ∉ U → (∃ s, ∃ t ∈ O s, δ s t = p) ∨
      ∃ c : {c : Fin C.l // ¬∃ t, C.curve (.inr c) t ∈ U}, p ∈ C.curve (.inr c.1) '' Icc 0 1 := by
    intro p hp hpU
    obtain ⟨a | c, t, ht, rfl⟩ := mem_iUnion.1 hp
    · have h : δ (.inl a) t = C.curve (.inl a) t := by
        rw [hδ, hτ, zero_add, hσ]
        rfl
      refine .inl ⟨.inl a, t, ?_, h⟩
      rw [hO]
      exact ⟨ht, show δ _ t ∉ U from h ▸ hpU⟩
    · by_cases hc : ∃ t, C.curve (.inr c) t ∈ U
      · obtain ⟨y, hy, h⟩ := C.exists_curve_add_eq c (t - τ (.inr ⟨c, hc⟩))
        have h : δ (.inr ⟨c, hc⟩) y = C.curve (.inr c) t := by
          have h1 := h (τ (.inr ⟨c, hc⟩))
          rw [sub_add_cancel] at h1
          rw [hδ, add_comm, h1, hσ]
          rfl
        refine .inl ⟨.inr ⟨c, hc⟩, y, ?_, h⟩
        rw [hO]
        exact ⟨Ico_subset_Icc_self hy, show δ _ y ∉ U from h ▸ hpU⟩
      · exact .inr ⟨⟨c, hc⟩, t, ht, rfl⟩
  -- the intervals
  choose b hb hab hbt using fun s => (hloc s).exists_bijOn (hOc s)
  have hfin : ∀ s, Finite {a // IsStart (O s) a} := fun s => ((hloc s).finite (hOc s)).to_subtype
  have hd : ∀ s (c a t : ℝ), HasDerivAt (fun t => δ s (c * t + a))
      (c • deriv (C.curve (σ s)) (τ s + (c * t + a))) t := fun s c a t => by
    have h1 := ((C.smooth (σ s)).differentiable (by simp) (τ s + (c * t + a))).hasDerivAt
    have h2 : HasDerivAt (fun t => τ s + (c * t + a)) c t := by
      simpa using (((hasDerivAt_id t).const_mul c).add_const a).const_add (τ s)
    simp only [hδ]
    exact h1.scomp t h2
  obtain ⟨γ, hγ⟩ : ∃ γ : (Σ s, {a // IsStart (O s) a}) ⊕
      {c : Fin C.l // ¬∃ t, C.curve (.inr c) t ∈ U} → ℝ → ℂ, γ = Sum.elim (fun i t => δ i.1 ((b i.1 i.2 - i.2) * t + i.2)) fun c =>
        C.curve (.inr c.1) := ⟨_, rfl⟩
  have himg : ∀ i : Σ s, {a // IsStart (O s) a}, γ (.inl i) '' Icc 0 1 =
      δ i.1 '' Icc i.2 (b i.1 i.2) := fun i => by
    have h := image_affine_Icc' (sub_pos.2 (hab i.1 i.2 i.2.2).1) (i.2 : ℝ) 0 1
    rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h
    rw [← h, image_image, hγ]
    rfl
  obtain ⟨D, e, f, hD⟩ := exists_curveSystem γ (by
      subst hγ
      rintro (i | c)
      · simp only [Sum.elim_inl, hδ]
        exact (C.smooth _).comp (contDiff_const.add ((contDiff_const.mul contDiff_id).add
          contDiff_const))
      · exact C.smooth _) (by
      subst hγ
      rintro (i | c) t
      · rw [Sum.elim_inl, (hd _ _ _ _).deriv]
        exact smul_ne_zero (sub_pos.2 (hab i.1 i.2 i.2.2).1).ne' (C.regular _ _)
      · exact C.regular _ _) (fun i t ht t' ht' h => by
      have h1 := hab i.1 i.2 i.2.2
      have h2 : ∀ t ∈ Icc (0 : ℝ) 1, (b i.1 i.2 - i.2) * t + i.2 ∈ O i.1 := fun t ht =>
        h1.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      subst hγ
      have h3 := hinj i.1 (h2 t ht) (h2 t' ht') h
      exact mul_left_cancel₀ (sub_pos.2 h1.1).ne' (add_right_cancel h3))
    (fun c => hγ ▸ C.periodic c.1) (fun c => hγ ▸ C.injOn_loop c.1) (by
      have h1 : ∀ (i : Σ s, {a // IsStart (O s) a}), γ (.inl i) '' Icc 0 1 ⊆
          C.curve (σ i.1) '' Icc 0 1 := fun i => by
        rw [himg]
        rintro _ ⟨t, ht, rfl⟩
        have h2 := (hab i.1 i.2 i.2.2).2 ht
        rw [hO] at h2
        exact hδs _ t h2.1
      have h2 : ∀ (i : Σ s, {a // IsStart (O s) a}) c, Disjoint (γ (.inl i) '' Icc 0 1)
          (γ (.inr c) '' Icc 0 1) := fun i c => by
        have h3 : σ i.1 ≠ .inr c.1 := by
          generalize i.1 = s
          subst hσ
          rcases s with a | c'
          · exact Sum.inl_ne_inr
          · exact fun h3 => c.2 (Sum.inr_injective h3 ▸ c'.2)
        have h4 := (C.disjoint h3).mono_left (h1 i)
        rwa [hγ] at h4 ⊢
      rintro (⟨s, a⟩ | c) (⟨s', a'⟩ | c') h
      · by_cases hs : s = s'
        · subst hs
          rw [himg, himg, disjoint_left]
          rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h3⟩
          have h4 := hab s a a.2
          have h5 := hab s a' a'.2
          obtain rfl := hinj s (h5.2 ht') (h4.2 ht) h3
          refine h (congrArg _ (congrArg _ (Subtype.ext (le_antisymm ?_ ?_))))
          · exact a.2.le h5.2 (ht.1.trans ht'.2)
          · exact a'.2.le h4.2 (ht'.1.trans ht.2)
        · exact (C.disjoint (hσi.ne hs)).mono (h1 ⟨s, a⟩) (h1 ⟨s', a'⟩)
      · exact h2 _ _
      · exact (h2 _ _).symm
      · subst hγ
        exact C.disjoint fun h3 => h (congrArg _ (Subtype.ext (Sum.inr_injective h3))))
  have hsupp : D.support = ⋃ s, γ s '' Icc 0 1 := by
    rw [← (Equiv.sumCongr e f).surjective.iUnion_comp]
    exact iUnion_congr fun s => by rw [hD]; rfl
  have hDU : D.support = C.support \ U := by
    rw [hsupp]
    refine Subset.antisymm (iUnion_subset ?_) fun p hp => ?_
    · rintro (i | c)
      · rw [himg]
        rintro _ ⟨t, ht, rfl⟩
        have h1 := (hab i.1 i.2 i.2.2).2 ht
        rw [hO] at h1
        exact ⟨mem_iUnion_of_mem _ (hδs _ t h1.1), h1.2⟩
      · rw [hγ]
        rintro _ ⟨t, ht, rfl⟩
        exact ⟨mem_iUnion_of_mem _ (mem_image_of_mem _ ht), fun h => c.2 ⟨t, h⟩⟩
    · obtain ⟨s, t, ht, rfl⟩ | ⟨c, hc⟩ := hcov p hp.1 hp.2
      · obtain ⟨a, ha, hat⟩ := hbt s t ht
        refine mem_iUnion_of_mem (.inl ⟨s, a, ha⟩) ?_
        rw [himg]
        exact mem_image_of_mem _ hat
      · exact mem_iUnion_of_mem (.inr c) (by rwa [hγ])
  have hDe : ∀ i β, D.endpoint (i, β) =
      δ (e i).1 (bif β then b (e i).1 (e i).2 else (e i).2) := fun i β => by
    have h1 : D.curve (.inl i) = γ (.inl (e i)) := hD _
    rw [CurveSystem.endpoint, h1, hγ, Sum.elim_inl]
    cases β <;> simp
  have hmem : ∀ s t, IsStart (O s) t ∨ IsStop (O s) t → δ s t ∈ range D.endpoint := by
    rintro s t (ht | ht)
    · exact ⟨(e.symm ⟨s, t, ht⟩, false), by rw [hDe, e.apply_symm_apply]; rfl⟩
    · obtain ⟨a, ha, rfl⟩ := (hb s).surjOn ht
      exact ⟨(e.symm ⟨s, a, ha⟩, true), by rw [hDe, e.apply_symm_apply]; rfl⟩
  have hout : ∀ x, D.endpoint x ∉ frontier U → ∃ a, D.endpoint x = C.endpoint (a, x.2) := by
    rintro ⟨i, β⟩ hx
    rw [hDe] at hx ⊢
    have h0 : ∀ a (t : ℝ), δ (.inl a) t = C.curve (.inl a) t := fun a t => by
      rw [hδ, hτ, zero_add, hσ]
      rfl
    generalize e i = x at hx ⊢
    obtain ⟨s, a, ha⟩ := x
    cases β
    · obtain h1 | ⟨c, rfl, ⟨h1, -⟩ | ⟨-, h1⟩⟩ := (key s a ha.mem).2 hx
      · exact absurd h1 ha.notMem_nhds
      · exact ⟨c, (h0 c _).trans (congrArg _ h1)⟩
      · exact absurd h1 ha.not_isStop
    · have hb' : IsStop (O s) (b s a) := (hb s).mapsTo ha
      obtain h1 | ⟨c, rfl, ⟨-, h1⟩ | ⟨h1, -⟩⟩ := (key s _ hb'.mem).2 hx
      · exact absurd h1 hb'.notMem_nhds
      · exact absurd hb' h1.not_isStop
      · exact ⟨c, (h0 c _).trans (congrArg _ h1)⟩
  refine ⟨D, hDU, Subset.antisymm ?_ (union_subset (fun p hp => ?_) ?_), hout, fun s t ht => ?_⟩
  · rintro _ ⟨x, rfl⟩
    have h1 : D.endpoint x ∈ C.support \ U := hDU ▸ mem_iUnion_of_mem (.inl x.1)
      (mem_image_of_mem _ (by rcases x.2 <;> simp))
    by_cases h2 : D.endpoint x ∈ frontier U
    · exact .inl ⟨h1.1, h2⟩
    · obtain ⟨a, h3⟩ := hout x h2
      exact .inr ⟨⟨_, h3.symm⟩, h1.2⟩
  · have hpU : p ∉ U := fun h => (hU.inter_frontier_eq.subset ⟨h, hp.2⟩).elim
    obtain ⟨s, t, ht, rfl⟩ | ⟨c, t, ht, rfl⟩ := hcov p hp.1 hpU
    · exact hmem s t ((key s t ht).1 hp.2)
    · have h1 : C.curve (.inr c.1) ⁻¹' Uᶜ ∈ 𝓝 t := univ_mem' fun u h => c.2 ⟨u, h⟩
      exact ((hcross _ t ht hp.2).elim (fun h => h.notMem_nhds h1) fun h => h.notMem_nhds h1).elim
  · rintro _ ⟨⟨⟨a, β⟩, rfl⟩, hpU⟩
    have hβ : (bif β then 1 else 0 : ℝ) ∈ Icc (0 : ℝ) 1 := by rcases β <;> simp
    have h1 : δ (.inl a) (bif β then 1 else 0) = C.endpoint (a, β) := by
      rw [hδ, hτ, zero_add, hσ]
      rfl
    have h2 : (bif β then 1 else 0) ∈ O (.inl a) := by
      rw [hO]
      exact ⟨hβ, show δ _ _ ∉ U from h1 ▸ hpU⟩
    have h3 := (key _ _ h2).2 (h1 ▸ disjoint_left.1 hend ⟨_, rfl⟩)
    rw [← h1]
    refine hmem _ _ ?_
    obtain h3 | ⟨-, -, ⟨-, h3⟩ | ⟨-, h3⟩⟩ := h3
    · have h4 := Icc_mem_nhds_iff.1 (mem_of_superset h3 (hO _ ▸ inter_subset_left))
      rcases β
      exacts [absurd h4.1 (lt_irrefl _), absurd h4.2 (lt_irrefl _)]
    exacts [.inl h3, .inr h3]
  · rcases s with i | c
    · have h1 := hab (e i).1 (e i).2 (e i).2.2
      set a : ℝ := (e i).2.1
      have h2 : (b (e i).1 a - a) * t + a ∈ O (e i).1 :=
        h1.2 ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      rw [hO] at h2
      obtain ⟨t', ht', h3⟩ := hshift _ _ h2.1
      have h4 : D.curve (.inl i) = fun t => δ (e i).1 ((b (e i).1 a - a) * t + a) := by
        rw [hD, hγ]
        rfl
      refine ⟨σ (e i).1, t', ht', _, sub_pos.2 h1.1, ?_, ?_⟩
      · simpa [h4, hδ] using h3 0
      · have h5 := congrArg (fun g => deriv g 0) (funext h3)
        simp only [deriv_comp_const_add, add_zero] at h5
        rw [h4, (hd _ _ _ _).deriv, h5]
    · refine ⟨.inr (f c).1, t, ht, 1, one_pos, ?_⟩
      rw [hD, hγ, one_smul]
      exact ⟨rfl, rfl⟩

/-- The regions of a part of a curve system, with a closed set more. -/
theorem CurveSystem.IsCoherent.sdiff {C D : CurveSystem} {B B' P Q : Set ℂ}
    (hP : C.IsCoherent B P) (hD : D.RunsAlong C) (hQ : IsClosed Q)
    (hDB : D.support ∪ B' = C.support ∪ B ∪ Q)
    (hne : ∀ z ∈ D.support, z ∉ range D.endpoint → z ∉ range C.endpoint ∧ z ∉ Q) :
    D.IsCoherent B' (P \ Q) := by
  have h0 : (D.support ∪ B')ᶜ = (C.support ∪ B)ᶜ \ Q := by rw [hDB, compl_union, sdiff_eq]
  rw [CurveSystem.IsCoherent, h0]
  refine ⟨sdiff_subset_sdiff_left hP.1, fun x hx y hy => ⟨hP.2.1 x hx.1
    (connectedComponentIn_mono x sdiff_subset hy), (connectedComponentIn_subset _ _ hy).2⟩,
    fun s t ht hst => ?_⟩
  obtain ⟨s', t', ht', r, hr, h1, h2⟩ := hD s t ht
  obtain ⟨h3, h4⟩ := hne _ (mem_iUnion_of_mem s (mem_image_of_mem _ ht)) hst
  rw [h1] at h3 h4
  have h5 : Tendsto (fun u : ℝ => u * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 0 (zero_mul r)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hu hr
  have h6 : ∀ a : ℂ, ∀ᶠ u : ℝ in 𝓝[>] 0, C.curve s' t' + u * a ∉ Q := fun a => by
    have h7 : Continuous fun u : ℝ => C.curve s' t' + u * a := by fun_prop
    exact nhdsWithin_le_nhds (h7.continuousAt.eventually_mem
      (hQ.isOpen_compl.mem_nhds (by simpa using h4)))
  filter_upwards [h5.eventually (hP.2.2 s' t' ht' h3), h6 (Complex.I * deriv (D.curve s) t),
    h6 (-(Complex.I * deriv (D.curve s) t))] with u h7 h8 h9
  rw [← mul_assoc] at h8
  rw [mul_neg, ← sub_eq_add_neg, ← mul_assoc] at h9
  have h10 : ((u * r : ℝ) : ℂ) * Complex.I * deriv (C.curve s') t' =
      u * Complex.I * deriv (D.curve s) t := by
    rw [h2, Complex.real_smul]
    push_cast
    ring
  rw [h10] at h7
  rw [h1]
  exact ⟨⟨h7.1, h8⟩, ⟨h7.2.1, h9⟩, fun h => h7.2.2 h.1⟩

/-- The union of the positively oriented regions is open. -/
theorem CurveSystem.IsCoherent.mem_nhds {C : CurveSystem} {B P : Set ℂ} (h : C.IsCoherent B P)
    (hB : IsClosed B) {x : ℂ} (hx : x ∈ P) : P ∈ 𝓝 x :=
  have h1 : IsClosed C.support := isClosed_iUnion_of_finite fun s =>
    (isCompact_Icc.image (C.smooth s).continuous).isClosed
  mem_of_superset (connectedComponentIn_mem_nhds
    ((h1.union hB).isOpen_compl.mem_nhds (h.1 hx))) (h.2.1 x hx)

end PlanarAlgebra
