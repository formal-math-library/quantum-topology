/-
An isotopy of diagrams keeps the direction in which a strand passes through a closed component.
-/
import Canon.Lemmas.Tangle.CrossingOrder
import Canon.Lemmas.Tangle.EndInvariants

/-!
# Strands that pass through a closed component

A strand may pass behind a closed component and later in front of it.  In a smooth family of tangles
in generic position this is kept, since crossings move continuously and never meet.

## Main results

* `StatementNotions.passesThrough_iff`.
-/

open Set Filter TangleB Topology

namespace StatementNotions

variable {a c : ℕ} {i : Fin a} {j : Fin c} {d : ℝ} {F : ℝ → TangleB a c}

/-- Along the arc `i`, run forwards for `0 < d` and backwards for `d < 0`, the tangle `T` passes
behind its closed component `j` and later in front of it. -/
def PassesThrough (T : TangleB a c) (i : Fin a) (j : Fin c) (d : ℝ) : Prop :=
  ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∃ θ θ' : ℝ, InFront (T.circle j θ) (T.arc i t) ∧
    InFront (T.arc i t') (T.circle j θ') ∧ 0 < d * (t' - t)

/-- In a smooth family of tangles the ends keep their heights. -/
theorem height_endPoint (hF : IsSmoothFamily F) (e : Fin a × Bool) (s : ℝ) :
    ((F s).endPoint e).2.2 = ((F 0).endPoint e).2.2 := by
  have h (s : ℝ) := ((F s).endPoint_mem_endLines e).2.2.2
  have h' := hF.isTopEnd_iff e s
  have h₁ := h s
  have h₂ := h 0
  simp only [IsTopEnd, hF.height_eq s 0] at h₁ h'
  rcases h₁ with h₁ | h₁
  · refine h₁.trans (h₂.resolve_right fun h₂ => ?_).symm
    exact (F 0).height_pos.ne (h₁.symm.trans (h'.2 h₂))
  · exact h₁.trans (h'.1 h₁).symm

theorem eventually_passesThrough (hF : IsSmoothFamily F) {s₀ : ℝ}
    (hg : (F s₀).HasGenericProjection) (h : PassesThrough (F s₀) i j d) :
    ∀ᶠ s in 𝓝 s₀, PassesThrough (F s) i j d := by
  obtain ⟨t, ht, t', ht', θ, θ', h₁, h₂, hd⟩ := h
  have hc (k : Fin a ⊕ Fin c) {α : ℝ → ℝ} {x : ℝ} (hα : Tendsto α (𝓝 s₀) (𝓝 x)) :
      Tendsto (fun s => (familyCurve F k s (α s)).2.1) (𝓝 s₀) (𝓝 (familyCurve F k s₀ x).2.1) :=
    (((continuous_fst.comp continuous_snd).comp (hF.contDiff_familyCurve k).continuous).tendsto
      (s₀, x)).comp (tendsto_id.prodMk_nhds hα)
  obtain ⟨β, α, hβ, hα, h₃⟩ := hF.exists_tendsto_crossing hg (k := .inr j) (k' := .inl i)
    (mem_univ θ) ht (fun e => h₁.2.ne (congrArg (·.2.1) e)) h₁.1
  obtain ⟨α', β', hα', hβ', h₄⟩ := hF.exists_tendsto_crossing hg (k := .inl i) (k' := .inr j)
    ht' (mem_univ θ') (fun e => h₂.2.ne (congrArg (·.2.1) e)) h₂.1
  filter_upwards [h₃, h₄, (hc (.inr j) hβ).eventually_lt (hc (.inl i) hα) h₁.2,
    (hc (.inl i) hα').eventually_lt (hc (.inr j) hβ') h₂.2,
    ((hα'.sub hα).const_mul d).eventually_const_lt hd] with s e₁ e₂ e₃ e₄ e₅
  exact ⟨α s, e₁.2.1, α' s, e₂.1, β s, β' s, ⟨e₁.2.2, e₃⟩, ⟨e₂.2.2, e₄⟩, e₅⟩

/-- The domains of the parameters are compact, and the crossings do not meet in a triple point. -/
theorem isClosed_passesThrough (hF : IsSmoothFamily F) (hg : ∀ s, (F s).HasGenericProjection)
    (hd : d ≠ 0) : IsClosed {s | PassesThrough (F s) i j d} := by
  have ha : Continuous fun q : ℝ × ℝ => (F q.1).arc i q.2 := (hF.contDiff_arc i).continuous
  have hc : Continuous fun q : ℝ × ℝ => (F q.1).circle j q.2 := (hF.contDiff_circle j).continuous
  let I := Icc (0 : ℝ) 1
  have hC : IsClosed {p : ℝ × I × I × I × I |
      proj ((F p.1).circle j p.2.2.2.1) = proj ((F p.1).arc i p.2.1) ∧
      ((F p.1).circle j p.2.2.2.1).2.1 ≤ ((F p.1).arc i p.2.1).2.1 ∧
      proj ((F p.1).arc i p.2.2.1) = proj ((F p.1).circle j p.2.2.2.2) ∧
      ((F p.1).arc i p.2.2.1).2.1 ≤ ((F p.1).circle j p.2.2.2.2).2.1 ∧
      0 ≤ d * ((p.2.2.1 : ℝ) - p.2.1)} := by
    have h1 : Continuous fun p : ℝ × I × I × I × I => (F p.1).circle j p.2.2.2.1 :=
      hc.comp (continuous_fst.prodMk (by fun_prop))
    have h2 : Continuous fun p : ℝ × I × I × I × I => (F p.1).circle j p.2.2.2.2 :=
      hc.comp (continuous_fst.prodMk (by fun_prop))
    have h3 : Continuous fun p : ℝ × I × I × I × I => (F p.1).arc i p.2.1 :=
      ha.comp (continuous_fst.prodMk (by fun_prop))
    have h4 : Continuous fun p : ℝ × I × I × I × I => (F p.1).arc i p.2.2.1 :=
      ha.comp (continuous_fst.prodMk (by fun_prop))
    have h5 : Continuous fun p : ℝ × I × I × I × I => d * ((p.2.2.1 : ℝ) - p.2.1) := by fun_prop
    have hp : Continuous proj := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
    exact (isClosed_eq (hp.comp h1) (hp.comp h3)).inter <|
      (isClosed_le h1.snd.fst h3.snd.fst).inter <| (isClosed_eq (hp.comp h4) (hp.comp h2)).inter <|
      (isClosed_le h4.snd.fst h2.snd.fst).inter <| isClosed_le continuous_const h5
  convert isClosedMap_fst_of_compactSpace _ hC
  ext s
  constructor
  · rintro ⟨t, ht, t', ht', θ, θ', h₁, h₂, h⟩
    have hf (θ : ℝ) : Int.fract θ ∈ I ∧ (F s).circle j (Int.fract θ) = (F s).circle j θ := by
      refine ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      have h := ((F s).circle_periodic j).sub_zsmul_eq (x := θ) ⌊θ⌋
      rwa [zsmul_one] at h
    refine ⟨(s, ⟨t, ht⟩, ⟨t', ht'⟩, ⟨_, (hf θ).1⟩, ⟨_, (hf θ').1⟩), ?_, rfl⟩
    simp only [mem_ofPred_eq, (hf _).2]
    exact ⟨h₁.1, h₁.2.le, h₂.1, h₂.2.le, h.le⟩
  · rintro ⟨⟨s, t, t', θ, θ'⟩, ⟨h₁, h₂, h₃, h₄, h⟩, rfl⟩
    have hlt {p q : ℝ × ℝ × ℝ} (e : proj p = proj q) (h : p.2.1 ≤ q.2.1) (hne : p ≠ q) :
        InFront p q :=
      ⟨e, h.lt_of_ne fun e' =>
        hne (Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext e' (Prod.ext_iff.1 e).2))⟩
    have h₅ := hlt h₁ h₂ ((F s).arc_ne_circle i j t t.2 θ).symm
    have h₆ := hlt h₃ h₄ ((F s).arc_ne_circle i j t' t'.2 θ')
    refine ⟨t, t.2, t', t'.2, θ, θ', h₅, h₆,
      h.lt_of_ne' (mul_ne_zero hd (sub_ne_zero.2 fun e => ?_))⟩
    have hc (θ : ℝ) : (F s).circle j θ ∈ (F s).carrier := Or.inr (mem_iUnion.2 ⟨j, θ, rfl⟩)
    have ha (t : I) : (F s).arc i t ∈ (F s).carrier := Or.inl (mem_iUnion.2 ⟨i, t, t.2, rfl⟩)
    rw [e] at h₆
    rcases (hg s).2.2 _ (hc θ) _ (ha t) _ (hc θ') h₅.1 h₆.1 with h | h | h
    · exact h₅.2.ne (congrArg (·.2.1) h)
    · exact h₆.2.ne (congrArg (·.2.1) h)
    · exact (h₅.2.trans h₆.2).ne (congrArg (·.2.1) h)

/-- **In a smooth family of tangles in generic position a strand keeps the direction in which it
passes through a closed component.** -/
theorem passesThrough_iff (hF : IsSmoothFamily F) (hg : ∀ s, (F s).HasGenericProjection)
    (hd : d ≠ 0) (s u : ℝ) : PassesThrough (F s) i j d ↔ PassesThrough (F u) i j d := by
  have h : IsClopen {s | PassesThrough (F s) i j d} :=
    ⟨isClosed_passesThrough hF hg hd, isOpen_iff_mem_nhds.2 fun s hs =>
      eventually_passesThrough hF (hg s) hs⟩
  rcases isClopen_iff.1 h with h | h
  · exact iff_of_false ((Set.ext_iff.1 h s).1) ((Set.ext_iff.1 h u).1)
  · exact iff_of_true ((Set.ext_iff.1 h s).2 trivial) ((Set.ext_iff.1 h u).2 trivial)

end StatementNotions
