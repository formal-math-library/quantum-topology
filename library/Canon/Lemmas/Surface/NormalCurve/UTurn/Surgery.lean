/-
The U-turn move: splicing an arc into a curve system.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.SurgeryHomotopy
import Canon.Lemmas.Surface.LoopHomotopic

/-!
# Splicing an arc into a curve system

A closed curve `κ` of period `1` and a path `ν` on an interval `[a, b]` shorter than the period
give the spliced closed curve `Surface.spliceCurve a b κ ν`: `ν` on `[a, b]` and `κ` on the rest
of the period.  If `ν` agrees with `κ` just before `a` and just after `b`, then near every time
the spliced curve is a translate of `ν` or the curve `κ` itself, so it is as smooth and as
regular as the two.

For a curve system of a triangulated surface, an arc which is simple, meets no curve of the
system and no edge, and replaces an arc of a curve which meets an edge, this gives a curve
system with strictly fewer points on the edges, curve by curve freely homotopic to the old one.

## Main statements

* `Surface.spliceCurve_eventuallyEq_of_le`, `Surface.spliceCurve_eventuallyEq_of_lt`: the germs
  of the spliced curve.
* `Surface.IsCurveSystem.update_spliceCurve`,
  `Surface.IdealTriangulation.IsEdgeTransverse.spliceCurve`: the spliced system is a curve
  system, and is transverse to the edges.
* `Surface.IdealTriangulation.exists_surgery`: splicing an arc into a curve system.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

section Splice

variable {X : Type*}

/-- The spliced curve at the time `s`, read at the representative `s - ⌊s - a⌋` of `s` in the
period `[a, a + 1)`. -/
theorem spliceCurve_apply (a b : ℝ) (κ ν : ℝ → X) (s : ℝ) :
    spliceCurve a b κ ν s =
      if s - ⌊s - a⌋ ≤ b then ν (s - ⌊s - a⌋) else κ (s - ⌊s - a⌋) :=
  rfl

/-- The representative of a time in the period `[a, a + 1)`. -/
theorem sub_floor_sub_mem_Ico (a s : ℝ) : s - ⌊s - a⌋ ∈ Ico a (a + 1) :=
  ⟨by linarith [Int.floor_le (s - a)], by linarith [Int.lt_floor_add_one (s - a)]⟩

/-- The value of the spliced curve: the value of `ν` at a time strictly between `a` and `b`,
or a value of `κ`, at the start of the period or from `b` on. -/
theorem spliceCurve_eq_or_of_ends {κ ν : ℝ → X} {a b : ℝ} (hνa : ν a = κ a) (hνb : ν b = κ b)
    (s : ℝ) :
    (s - ⌊s - a⌋ ∈ Ioo a b ∧ spliceCurve a b κ ν s = ν (s - ⌊s - a⌋)) ∨
      ((s - ⌊s - a⌋ = a ∨ b ≤ s - ⌊s - a⌋) ∧ spliceCurve a b κ ν s = κ (s - ⌊s - a⌋)) := by
  rw [spliceCurve_apply]
  rcases lt_trichotomy (s - ⌊s - a⌋) b with h | h | h
  · rcases (sub_floor_sub_mem_Ico a s).1.eq_or_lt with h' | h'
    · refine Or.inr ⟨Or.inl h'.symm, ?_⟩
      rw [if_pos h.le, ← h', hνa]
    · exact Or.inl ⟨⟨h', h⟩, if_pos h.le⟩
  · refine Or.inr ⟨Or.inr h.ge, ?_⟩
    rw [if_pos h.le, h, hνb]
  · exact Or.inr ⟨Or.inr h.le, if_neg (not_le.2 h)⟩

/-- Near a time whose representative in the period lies after `b`, the spliced curve is the
curve `κ`. -/
theorem spliceCurve_eventuallyEq_of_lt {κ ν : ℝ → X} (hp : Function.Periodic κ 1) {a b s₀ : ℝ}
    (hab : a < b) (h : b < s₀ - ⌊s₀ - a⌋) : spliceCurve a b κ ν =ᶠ[𝓝 s₀] κ := by
  have h1 := (sub_floor_sub_mem_Ico a s₀).2
  filter_upwards [Ioo_mem_nhds (show b + ⌊s₀ - a⌋ < s₀ by linarith)
    (show s₀ < a + ⌊s₀ - a⌋ + 1 by linarith)] with s hs
  have hfl : ⌊s - a⌋ = ⌊s₀ - a⌋ :=
    Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [spliceCurve_apply, hfl, if_neg (by linarith [hs.1])]
  simpa using hp.sub_int_mul_eq ⌊s₀ - a⌋ (x := s)

/-- Near a time whose representative in the period lies in `[a, b]`, the spliced curve is a
translate of the path `ν`, if `ν` agrees with `κ` just before `a` and just after `b`. -/
theorem spliceCurve_eventuallyEq_of_le {κ ν : ℝ → X} (hp : Function.Periodic κ 1) {a b s₀ : ℝ}
    (hab : a < b) (hb : b < a + 1) (hνa : ∀ᶠ s in 𝓝[≤] a, ν s = κ s)
    (hνb : ∀ᶠ s in 𝓝[≥] b, ν s = κ s) (h : s₀ - ⌊s₀ - a⌋ ≤ b) :
    spliceCurve a b κ ν =ᶠ[𝓝 s₀] fun s => ν (s - ⌊s₀ - a⌋) := by
  have h1 := (sub_floor_sub_mem_Ico a s₀).1
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 hνa
  obtain ⟨u, hu, husub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hνb
  have hl' : l < a := hl
  have hu' : b < u := hu
  filter_upwards [Ioo_mem_nhds (show max l (b - 1) + ⌊s₀ - a⌋ < s₀ by
      have := max_lt hl' (show b - 1 < a by linarith)
      linarith)
    (show s₀ < min u (a + 1) + ⌊s₀ - a⌋ by
      have := lt_min hu' hb
      linarith)] with s hs
  have hs1 : l < s - ⌊s₀ - a⌋ := by linarith [hs.1, le_max_left l (b - 1)]
  have hs2 : b - 1 < s - ⌊s₀ - a⌋ := by linarith [hs.1, le_max_right l (b - 1)]
  have hs3 : s - ⌊s₀ - a⌋ < u := by linarith [hs.2, min_le_left u (a + 1)]
  have hs4 : s - ⌊s₀ - a⌋ < a + 1 := by linarith [hs.2, min_le_right u (a + 1)]
  rw [spliceCurve_apply]
  rcases lt_or_ge (s - ⌊s₀ - a⌋) a with hx | hx
  · -- just before the start of the period: the curve `κ`, which is `ν` there
    have hfl : ⌊s - a⌋ = ⌊s₀ - a⌋ - 1 :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    have e : s - ((⌊s₀ - a⌋ - 1 : ℤ) : ℝ) = s - ⌊s₀ - a⌋ + 1 := by
      push_cast
      ring
    rw [hfl, e, if_neg (by linarith), hp (s - ⌊s₀ - a⌋)]
    exact (hlsub ⟨hs1, hx.le⟩ : ν _ = κ _).symm
  · have hfl : ⌊s - a⌋ = ⌊s₀ - a⌋ :=
      Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
    rw [hfl]
    split_ifs with hx'
    · rfl
    · exact (husub ⟨(not_le.1 hx').le, hs3⟩ : ν _ = κ _).symm

end Splice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A curve read at a translate of the parameter is regular where the curve is. -/
theorem mfderiv_comp_sub_ne_zero {f : ℝ → S} {u c : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (u - c))
    (h : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f (u - c) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => f (x - c)) u ≠ 0 := by
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x - c) u :=
    (differentiableAt_id.sub_const c).mdifferentiableAt
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun x => f (x - c)) u =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f (u - c)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x - c) u) :=
    mfderiv_comp u hf hs
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ => x - c) u = ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv, fderiv_sub_const]
    exact fderiv_fun_id
  rw [h1, h2]
  exact h

namespace IdealTriangulation

variable {F E : Type*} {lam : IdealTriangulation S F E}

/-- **Splicing an arc into a curve system: the system.**  Let `ν` be a path which is smooth,
regular and injective on `[a, b]`, `b < a + 1`, agrees with the curve `γ i` of a curve system just
before `a` and just after `b`, and meets no curve of the system between `a` and `b`.  Then the
system with `γ i` replaced by the closed curve which is `ν` on `[a, b]` and `γ i` on `[b, a + 1]`
is a curve system. -/
theorem _root_.Surface.IsCurveSystem.update_spliceCurve {n : ℕ} {γ : Fin n → ℝ → S}
    (hγ : IsCurveSystem γ) (i : Fin n) {a b : ℝ} (hab : a < b) (hb : b < a + 1) {ν : ℝ → S}
    (hν : ∀ s ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ν s)
    (hνa : ∀ᶠ s in 𝓝[≤] a, ν s = γ i s) (hνb : ∀ᶠ s in 𝓝[≥] b, ν s = γ i s)
    (hd : ∀ s ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν s ≠ 0)
    (hint : ∀ s ∈ Icc a b, (𝓡∂ 2).IsInteriorPoint (ν s))
    (hinj : InjOn ν (Icc a b))
    (hdisj : ∀ s ∈ Ioo a b, ν s ∉ ⋃ j, range (γ j)) :
    IsCurveSystem (Function.update γ i (spliceCurve a b (γ i) ν)) := by
  have hp := hγ.periodic i
  have hνa' : ν a = γ i a := hνa.self_of_nhdsWithin self_mem_Iic
  have hνb' : ν b = γ i b := hνb.self_of_nhdsWithin self_mem_Ici
  have hr := sub_floor_sub_mem_Ico a
  have hQ := spliceCurve_eq_or_of_ends (κ := γ i) hνa' hνb'
  have hA : ∀ s₀, s₀ - ⌊s₀ - a⌋ ≤ b →
      spliceCurve a b (γ i) ν =ᶠ[𝓝 s₀] fun s => ν (s - ⌊s₀ - a⌋) := fun s₀ h =>
    spliceCurve_eventuallyEq_of_le hp hab hb hνa hνb h
  have hB : ∀ s₀, b < s₀ - ⌊s₀ - a⌋ → spliceCurve a b (γ i) ν =ᶠ[𝓝 s₀] γ i :=
    fun s₀ h => spliceCurve_eventuallyEq_of_lt hp hab h
  -- the spliced curve is smooth and regular
  have hsm : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (spliceCurve a b (γ i) ν) := by
    intro s₀
    rcases le_or_gt (s₀ - ⌊s₀ - a⌋) b with h | h
    · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => ν (s - ⌊s₀ - a⌋)) s₀ :=
        ContMDiffAt.comp s₀ (hν _ ⟨(hr s₀).1, h⟩)
          (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
      exact h1.congr_of_eventuallyEq (hA s₀ h)
    · exact (hγ.contMDiff i s₀).congr_of_eventuallyEq (hB s₀ h)
  have hreg : ∀ s₀, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (spliceCurve a b (γ i) ν) s₀ ≠ 0 := by
    intro s₀
    rcases le_or_gt (s₀ - ⌊s₀ - a⌋) b with h | h
    · rw [(hA s₀ h).mfderiv_eq]
      exact mfderiv_comp_sub_ne_zero ((hν _ ⟨(hr s₀).1, h⟩).mdifferentiableAt (by simp))
        (hd _ ⟨(hr s₀).1, h⟩)
    · rw [(hB s₀ h).mfderiv_eq]
      exact hγ.mfderiv_ne_zero i s₀
  -- the spliced curve against the other curves, and against itself
  have hother : ∀ (s : ℝ) (j : Fin n) (t : ℝ), j ≠ i → spliceCurve a b (γ i) ν s ≠ γ j t := by
    intro s j t hj h
    rcases hQ s with ⟨hm, e⟩ | ⟨-, e⟩
    · exact hdisj _ hm (mem_iUnion.2 ⟨j, t, h.symm.trans e⟩)
    · exact hj (hγ.eq_imp _ _ _ _ (e.symm.trans h)).1.symm
  have hself : ∀ s s' : ℝ, spliceCurve a b (γ i) ν s = spliceCurve a b (γ i) ν s' →
      ∃ k : ℤ, s' = s + k := by
    intro s s' h
    have key : s - ⌊s - a⌋ = s' - ⌊s' - a⌋ → ∃ k : ℤ, s' = s + k := by
      intro hk
      refine ⟨⌊s' - a⌋ - ⌊s - a⌋, ?_⟩
      push_cast
      linarith
    rcases hQ s with ⟨hm, e⟩ | ⟨-, e⟩ <;> rcases hQ s' with ⟨hm', e'⟩ | ⟨-, e'⟩
    · exact key (hinj ⟨hm.1.le, hm.2.le⟩ ⟨hm'.1.le, hm'.2.le⟩ (e.symm.trans (h.trans e')))
    · exact (hdisj _ hm (mem_iUnion.2 ⟨i, _, e'.symm.trans (h.symm.trans e)⟩)).elim
    · exact (hdisj _ hm' (mem_iUnion.2 ⟨i, _, e.symm.trans (h.trans e')⟩)).elim
    · obtain ⟨-, k, hk⟩ := hγ.eq_imp i i _ _ (e.symm.trans (h.trans e'))
      have h1 := hr s
      have h2 := hr s'
      have hk0 : k = 0 := by
        have h3 : (k : ℝ) < 1 := by linarith [h1.1, h2.2]
        have h4 : (-1 : ℝ) < k := by linarith [h1.2, h2.1]
        have h3' : k < 1 := by exact_mod_cast h3
        have h4' : -1 < k := by exact_mod_cast h4
        omega
      rw [hk0, Int.cast_zero, add_zero] at hk
      exact key hk.symm
  have hi : Function.update γ i (spliceCurve a b (γ i) ν) i = spliceCurve a b (γ i) ν :=
    Function.update_self _ _ _
  have hne : ∀ j, j ≠ i → Function.update γ i (spliceCurve a b (γ i) ν) j = γ j := fun j hj =>
    Function.update_of_ne hj _ _
  refine ⟨fun j => ?_, fun j => ?_, fun j s => ?_, fun j j' s s' h => ?_, fun j s => ?_⟩
  · by_cases hj : j = i
    · rw [hj, hi]
      exact hsm
    · rw [hne j hj]
      exact hγ.contMDiff j
  · by_cases hj : j = i
    · rw [hj, hi]
      exact spliceCurve_periodic a b (γ i) ν
    · rw [hne j hj]
      exact hγ.periodic j
  · by_cases hj : j = i
    · rw [hj, hi]
      exact hreg s
    · rw [hne j hj]
      exact hγ.mfderiv_ne_zero j s
  · by_cases hj : j = i <;> by_cases hj' : j' = i
    · rw [hj, hj', hi] at h
      exact ⟨hj.trans hj'.symm, hself s s' h⟩
    · rw [hj, hi, hne j' hj'] at h
      exact absurd h (hother s j' s' hj')
    · rw [hj', hi, hne j hj] at h
      exact absurd h.symm (hother s' j s hj)
    · rw [hne j hj, hne j' hj'] at h
      exact hγ.eq_imp _ _ _ _ h
  · by_cases hj : j = i
    · rw [hj, hi]
      rcases hQ s with ⟨hm, e⟩ | ⟨-, e⟩
      · rw [e]
        exact hint _ ⟨hm.1.le, hm.2.le⟩
      · rw [e]
        exact hγ.isInteriorPoint i _
    · rw [hne j hj]
      exact hγ.isInteriorPoint j s

/-- **Splicing keeps transversality.**  If the path `ν` meets no edge on `[a, b]`, the closed
curve spliced from `ν` on `[a, b]` and an edge-transverse curve crosses the edges transversally. -/
theorem IsEdgeTransverse.spliceCurve {κ : ℝ → S} (ht : lam.IsEdgeTransverse κ)
    (hp : Function.Periodic κ 1) {a b : ℝ} (hab : a < b) {ν : ℝ → S}
    (hedge : ∀ s ∈ Icc a b, ∀ e, ν s ∉ lam.edgeSet e) :
    lam.IsEdgeTransverse (spliceCurve a b κ ν) := by
  intro s e hs
  rcases le_or_gt (s - ⌊s - a⌋) b with h | h
  · refine absurd ?_ (hedge _ ⟨(sub_floor_sub_mem_Ico a s).1, h⟩ e)
    rwa [spliceCurve_apply, if_pos h] at hs
  · have hev := spliceCurve_eventuallyEq_of_lt (ν := ν) hp hab h
    have e' : Surface.spliceCurve a b κ ν s = κ s := hev.self_of_nhds
    obtain ⟨U, hU, φ, hφ, hWU, d, hd0, hderiv⟩ := ht s e (by rwa [e'] at hs)
    refine ⟨U, by rwa [e'], φ, hφ, hWU, d, hd0, hderiv.congr_of_eventuallyEq ?_⟩
    filter_upwards [hev] with x hx
    exact congrArg φ hx

/-- **Splicing an arc into a curve system.**  Let `ν` be a path which is smooth, regular and
injective on `[a, b]`, `b < a + 1`, agrees with the curve `γ i` of a curve system just before
`a` and just after `b`, meets no curve of the system between `a` and `b` and no edge on
`[a, b]`, while `γ i` is on an edge at some time between `a` and `b`, and let the arcs of `γ i`
and of `ν` on `[a, b]` be homotopic with fixed ends.  Then the system with `γ i` replaced by the
closed curve which is `ν` on `[a, b]` and `γ i` on `[b, a + 1]` is a curve system, crosses the
edges transversally if the old one did, is curve by curve freely homotopic to the old one, and
meets the edges in a strictly smaller set of points. -/
theorem exists_surgery {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ)
    (ht : ∀ j, lam.IsEdgeTransverse (γ j)) (i : Fin n) {a b : ℝ} (hab : a < b)
    (hb : b < a + 1) {ν : ℝ → S}
    (hν : ∀ s ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ ν s)
    (hνa : ∀ᶠ s in 𝓝[≤] a, ν s = γ i s) (hνb : ∀ᶠ s in 𝓝[≥] b, ν s = γ i s)
    (hd : ∀ s ∈ Icc a b, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) ν s ≠ 0)
    (hint : ∀ s ∈ Icc a b, (𝓡∂ 2).IsInteriorPoint (ν s))
    (hinj : InjOn ν (Icc a b))
    (hdisj : ∀ s ∈ Ioo a b, ν s ∉ ⋃ j, range (γ j))
    (hedge : ∀ s ∈ Icc a b, ∀ e, ν s ∉ lam.edgeSet e)
    (hcut : ∃ s ∈ Ioo a b, ∃ e, γ i s ∈ lam.edgeSet e)
    (hG : ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc a b) ∧
      (∀ s ∈ Icc a b, G (0, s) = γ i s) ∧ (∀ s ∈ Icc a b, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, a) = γ i a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (u, b) = γ i b) :
    ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ j, lam.IsEdgeTransverse (γ' j)) ∧
      (∀ j, LoopHomotopic (γ j) (γ' j)) ∧
      (⋃ j, range (γ' j)) ∩ ⋃ e, lam.edgeSet e ⊂ (⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e := by
  refine ⟨Function.update γ i (spliceCurve a b (γ i) ν),
    hγ.update_spliceCurve i hab hb hν hνa hνb hd hint hinj hdisj, fun j => ?_, fun j => ?_,
    iUnion_range_update_spliceCurve_inter_ssubset hγ.eq_imp i
      (fun s hs h => by
        obtain ⟨e, he⟩ := mem_iUnion.1 h
        exact hedge s hs e he)
      (by
        obtain ⟨s, hs, e, he⟩ := hcut
        exact ⟨s, hs, mem_iUnion.2 ⟨e, he⟩⟩)⟩
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact (ht j).spliceCurve (hγ.periodic j) hab hedge
    · rw [Function.update_of_ne hj]
      exact ht j
  · rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact loopHomotopic_spliceCurve (hγ.contMDiff j).continuous (hγ.periodic j) hab.le hb hG
    · rw [Function.update_of_ne hj]
      exact LoopHomotopic.refl (hγ.contMDiff j).continuous (hγ.periodic j)

end IdealTriangulation

end Surface
