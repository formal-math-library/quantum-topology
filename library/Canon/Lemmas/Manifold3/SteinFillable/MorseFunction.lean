/-
Morse functions on Stein domains.
-/
import Canon.Lemmas.Manifold.MorseStable
import Canon.Lemmas.Manifold3.SteinFillable.PseudoconvexLevels

/-!
# Morse functions on Stein domains

The strictly plurisubharmonic function of a Stein domain can be chosen as a Morse function, by a
small change away from the boundary.

## Main result

* `Manifold3.SteinFillable.exists_morse_of_isSteinDomain`
-/

open scoped Manifold Topology ContDiff
open Set Filter

namespace Manifold3.SteinFillable

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
  {ρ : V → ℝ}

/-- Strict plurisubharmonicity on a compact set is stable under small changes by linear forms in a
smooth map. -/
theorem eventually_isStrictlyPlurisubharmonicAt_add {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Λ : V → W} (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hΛ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, W) ∞ Λ) {S : Set V} (hS : IsCompact S)
    (h : ∀ x ∈ S, IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ x) :
    ∀ᶠ a in 𝓝 (0 : W →L[ℝ] ℝ), ∀ x ∈ S,
      IsSteinFillable.IsStrictlyPlurisubharmonicAt (fun y => ρ y + a (Λ y)) x := by
  refine hS.eventually_forall_of_forall_eventually fun x hx => ?_
  set e := chartAt (ℂ × ℂ) x with he
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hsnd : MapsTo (Prod.snd : (W →L[ℝ] ℝ) × (ℂ × ℂ) → ℂ × ℂ) (univ ×ˢ e.target) e.target :=
    fun q hq => hq.2
  have h1 : ContDiffOn ℝ ∞ (fun q : (W →L[ℝ] ℝ) × (ℂ × ℂ) =>
      (ρ ∘ e.symm) q.2 + q.1 ((Λ ∘ e.symm) q.2)) (univ ×ˢ e.target) :=
    ((contDiffOn_comp_chartAt_symm hρ x).comp contDiffOn_snd hsnd).add (contDiffOn_fst.clm_apply
      ((contDiffOn_comp_chartAt_symm hΛ x).comp contDiffOn_snd hsnd))
  have h2 := (Manifold.continuousOn_fderiv_snd e.open_target (h1.of_le (by norm_cast))).2
    |>.continuousAt (x := (0, e x)) ((isOpen_univ.prod e.open_target).mem_nhds
      ⟨mem_univ _, e.map_source hxe⟩)
  have h3 : IsLeviPositive 0 (fderiv ℝ (fderiv ℝ fun y => (ρ ∘ e.symm) y +
      (0 : W →L[ℝ] ℝ) ((Λ ∘ e.symm) y)) (e x)) := by
    simp only [zero_apply, add_zero]
    exact fun v hv _ _ => h x hx v hv
  have h4 : ∀ᶠ q in 𝓝 ((0 : W →L[ℝ] ℝ), e x), IsLeviPositive 0 (fderiv ℝ (fderiv ℝ fun y =>
      (ρ ∘ e.symm) y + q.1 ((Λ ∘ e.symm) y)) q.2) :=
    ((continuousAt_const (y := (0 : ℂ × ℂ →L[ℝ] ℝ))).prodMk h2).eventually h3.eventually
  rw [nhds_prod_eq] at h4 ⊢
  filter_upwards [(tendsto_id.prodMap (e.continuousAt hxe)).eventually h4,
    tendsto_snd.eventually (e.open_source.mem_nhds hxe)] with q hq hy
  have h5 : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ fun y => ρ y + q.1 (Λ y) :=
    hρ.add (q.1.contMDiff.comp hΛ)
  rw [isStrictlyPlurisubharmonicAt_iff, isLeviPositiveAt_iff contMDiff_const h5 hy]
  exact fun v hv _ _ => hq v hv rfl rfl

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- The differential of an affine function of a function. -/
theorem mfderiv_const_add_const_mul (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) (a b : ℝ) (x : V) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun x => b + a * ρ x) x =
      a • mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x := by
  have h1 : HasFDerivAt (fun t => b + a * t) (a • .id ℝ ℝ) (ρ x) :=
    ((hasFDerivAt_id (ρ x)).const_mul a).const_add b
  exact (h1.hasMFDerivAt.comp x (hρ.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

/-- An increasing affine function of the defining function defines the same Stein domain. -/
theorem isSteinDomain_affine {c : ℝ} (h : IsSteinFillable.IsSteinDomain ρ c) {a : ℝ} (ha : 0 < a)
    (b : ℝ) : IsSteinFillable.IsSteinDomain (fun x => b + a * ρ x) (b + a * c) := by
  obtain ⟨hρ, hcpt, hpsh, hreg⟩ := h
  have hle : ∀ x, b + a * ρ x ≤ b + a * c ↔ ρ x ≤ c := fun x => by
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ ha]
  refine ⟨(contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp hρ, ?_,
    fun x hx v hv => ?_, fun x hx => ?_⟩
  · exact (ext hle : {x | b + a * ρ x ≤ b + a * c} = {x | ρ x ≤ c}) ▸ hcpt
  · have h1 := (fderiv_add_const_mul (g := fun _ => b) contDiffAt_const
      ((contDiffAt_comp_chartAt_symm hρ (mem_chart_source _ x)).of_le (by norm_cast)) a).2
    have h2 : (fun x => b + a * ρ x) ∘ (chartAt (ℂ × ℂ) x).symm =
      fun y => b + a * (ρ ∘ (chartAt (ℂ × ℂ) x).symm) y := rfl
    have h3 := mul_pos ha (hpsh x ((hle x).1 hx) v hv)
    rw [h2, h1]
    simpa [mul_add] using h3
  · rw [mfderiv_const_add_const_mul hρ]
    have h1 : ρ x = c := mul_left_cancel₀ ha.ne' (add_left_cancel hx)
    exact fun h2 => hreg x h1 ((smul_eq_zero_iff_right ha.ne').1 h2)

/-- **Morse functions on Stein domains.**  A Stein domain `{ρ ≤ 1}` with `ρ` positive on it is the
sublevel set `{f ≤ 1}` of a positive strictly plurisubharmonic Morse function that agrees with `ρ`
near the boundary. -/
theorem exists_morse_of_isSteinDomain [T2Space V] (h : IsSteinFillable.IsSteinDomain ρ 1)
    (hpos : ∀ x, ρ x ≤ 1 → 0 < ρ x) :
    ∃ f : V → ℝ, IsSteinFillable.IsSteinDomain f 1 ∧ (∀ x, 0 < f x) ∧
      (∀ x, f x = 1 ↔ ρ x = 1) ∧ (∀ x, f x = 1 → f =ᶠ[𝓝 x] ρ) ∧
      ∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
        Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x := by
  obtain ⟨hρ, hcpt, hpsh, hreg⟩ := h
  -- the critical points lie below a level `t < 1`
  have hK : IsCompact ({x | ρ x ≤ 1} ∩ {x | Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) ρ x}) :=
    hcpt.inter_right (Manifold.isClosed_setOf_isCriticalPoint (hρ.of_le (by simp)))
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ x ∈ {x | ρ x ≤ 1} ∩
      {x | Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) ρ x}, ρ x < t := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (hK.eventually_forall_of_forall_eventually fun x hx => ?_)
    have hc : Continuous fun q : ℝ × V => q.1 - ρ q.2 := by
      have := hρ.continuous
      fun_prop
    have hx1 : ρ x < 1 := lt_of_le_of_ne hx.1 fun h => hreg x h hx.2.2
    exact (hc.continuousAt.eventually (lt_mem_nhds (sub_pos.2 hx1))).mono fun q hq => sub_pos.1 hq
  obtain ⟨t, ht, ht1⟩ := (h1.and self_mem_nhdsWithin).exists
  obtain ⟨s, hts, hs1⟩ := exists_between (show t < 1 from ht1)
  have hcl : ∀ b : ℝ, IsClosed {x | b ≤ ρ x} := fun b =>
    isClosed_le continuous_const hρ.continuous
  have hcpt' : ∀ b ≤ 1, IsCompact {x | ρ x ≤ b} := fun b hb =>
    hcpt.of_isClosed_subset (isClosed_le hρ.continuous continuous_const) fun x hx => hx.trans hb
  let P : (V → ℝ) → Prop := fun g =>
    (∀ x ∈ {x | ρ x ≤ 1}, IsSteinFillable.IsStrictlyPlurisubharmonicAt g x) ∧
      (∀ x, s ≤ ρ x → g x = ρ x) ∧ ∀ x ∈ {x | ρ x ≤ s}, 0 < g x ∧ g x < 1
  have hP : ∀ g, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ g → P g → ∀ Λ : V → ℂ × ℂ,
      ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Λ → HasCompactSupport Λ →
        (∀ x ∈ {x | s ≤ ρ x}, Λ x = 0) →
          ∀ᶠ a in 𝓝 (0 : ℂ × ℂ →L[ℝ] ℝ), P fun x => g x + a (Λ x) := by
    rintro g hg ⟨hg1, hg2, hg3⟩ Λ hΛ - hΛs
    have h2 : ∀ᶠ a in 𝓝 (0 : ℂ × ℂ →L[ℝ] ℝ), ∀ x ∈ {x | ρ x ≤ s},
        0 < g x + a (Λ x) ∧ g x + a (Λ x) < 1 := by
      refine (hcpt' s hs1.le).eventually_forall_of_forall_eventually fun x hx => ?_
      have hc : Continuous fun q : (ℂ × ℂ →L[ℝ] ℝ) × V => g q.2 + q.1 (Λ q.2) := by
        have := hg.continuous
        have := hΛ.continuous
        fun_prop
      exact hc.continuousAt.eventually (Ioo_mem_nhds (by simpa using (hg3 x hx).1)
        (by simpa using (hg3 x hx).2))
    filter_upwards [eventually_isStrictlyPlurisubharmonicAt_add hg hΛ hcpt hg1, h2] with a ha1 ha2
    exact ⟨ha1, fun x hx => by simp only [hΛs x hx, map_zero, add_zero, hg2 x hx], ha2⟩
  obtain ⟨f, hf, ⟨hfpsh, hfs, hf01⟩, hfnd⟩ := Manifold.exists_forall_nondegenerate_of_stable
    (hcl s) hP hρ ⟨hpsh, fun _ _ => rfl, fun x hx =>
      ⟨hpos x (hx.trans hs1.le), lt_of_le_of_lt hx hs1⟩⟩
    (hcpt.inter_right (hcl t)) (fun x hx hc => absurd (ht x ⟨hx.1, hc⟩) hx.2.not_gt)
    (hcpt' t ht1.le) (disjoint_left.2 fun x hx hx' => (hts.trans_le hx').not_ge hx)
  have hcases : ∀ x, ρ x ≤ s ∨ s < ρ x ∧ f x = ρ x := fun x =>
    (le_or_gt (ρ x) s).imp id fun h => ⟨h, hfs x h.le⟩
  have hle : ∀ x, f x ≤ 1 ↔ ρ x ≤ 1 := fun x => by
    rcases hcases x with h | h
    · exact iff_of_true (hf01 x h).2.le (h.trans hs1.le)
    · rw [h.2]
  have heq : ∀ x, f x = 1 ↔ ρ x = 1 := fun x => by
    rcases hcases x with h | h
    · exact iff_of_false (hf01 x h).2.ne (h.trans_lt hs1).ne
    · rw [h.2]
  have hgerm : ∀ x, f x = 1 → f =ᶠ[𝓝 x] ρ := fun x hx => by
    filter_upwards [(isOpen_lt continuous_const hρ.continuous).mem_nhds
      (show s < ρ x from hs1.trans_eq ((heq x).1 hx).symm)] with y hy using hfs y (le_of_lt hy)
  refine ⟨f, ⟨hf, ?_, fun x hx => hfpsh x ((hle x).1 hx), fun x hx => ?_⟩, fun x => ?_, heq, hgerm,
    fun x hx => hfnd x ?_⟩
  · exact (ext hle : {x | f x ≤ 1} = {x | ρ x ≤ 1}) ▸ hcpt
  · rw [(hgerm x hx).mfderiv_eq]
    exact hreg x ((heq x).1 hx)
  · rcases hcases x with h | h
    · exact (hf01 x h).1
    · rw [h.2]
      rcases le_or_gt (ρ x) 1 with h1 | h1
      exacts [hpos x h1, one_pos.trans h1]
  · exact (le_total (ρ x) t).elim Or.inr fun h => Or.inl ⟨(hle x).1 hx, h⟩

end Manifold3.SteinFillable
