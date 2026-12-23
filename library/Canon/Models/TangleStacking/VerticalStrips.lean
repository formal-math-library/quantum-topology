import Canon.Models.TangleStacking.StackingPoints

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The height of every labelled point lies in `[0, 1]`. -/
theorem height_mem_Icc_of_mem {T : RibbonTangle Lab} {p : (ℝ × ℝ × ℝ) × Lab}
    (hp : p ∈ labelledPointsU T) : p.1.2.2 ∈ Icc 0 1 := by
  obtain ⟨x, hx, -⟩ := hp
  rw [← hx]
  exact T.mem_Icc x

/-- Every labelled point of a vertical tangle lies on the strip over a slot of its source. -/
theorem mem_strip_of_vertical {V : RibbonTangle Lab} (hw : V.target = V.source)
    (ha : V.annuli = 0)
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    {p : (ℝ × ℝ × ℝ) × Lab} (hp : p ∈ labelledPointsU V) :
    ∃ (k : ℕ) (hk : k < V.source.length) (s : I), p = stripPoint V.source k hk p.1.2.2 s := by
  obtain ⟨p₁, a⟩ := p
  obtain ⟨x, hx, hl⟩ := hp
  simp only at hx hl ⊢
  subst hx hl
  rcases x with ⟨b, t, s⟩ | ⟨j, q⟩
  swap
  · exact Fin.elim0 (ha ▸ j)
  have hsp := V.slot_spec b false
  obtain ⟨hy, hxc⟩ := hv b t s
  rcases hs : V.slot (b, false) with k | k
  · simp only [hs] at hsp
    have hsp1 : V.source[(k : ℕ)] = (V.label (.inl b), true) := hsp.1
    have hend := hsp.2 s
    refine ⟨k, k.2, s, ?_⟩
    simp only [stripPoint, hsp1]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl
    · rw [hxc]
      have := congrArg Prod.fst hend
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      show (V.toFun (.inl (b, 0, s))).1 = (ribbonEnd k true 0 s).1
      exact this
    · exact hy
  · simp only [hs] at hsp
    have hsp1 : V.target[(k : ℕ)] = (V.label (.inl b), false) := hsp.1
    have hk : (k : ℕ) < V.source.length := hw ▸ k.2
    have hsrc : V.source[(k : ℕ)] = (V.label (.inl b), false) := by
      rw [← getElem_congr_list hw k k.2]
      exact hsp1
    have hend := hsp.2 s
    refine ⟨k, hk, s, ?_⟩
    simp only [stripPoint, hsrc]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl
    · rw [hxc]
      have := congrArg Prod.fst hend
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      show (V.toFun (.inl (b, 0, s))).1 = (ribbonEnd k false 1 s).1
      exact this
    · exact hy

/-- Every point of the strip over a slot of the source of a vertical tangle, at any height in
`[0, 1]`, is a labelled point of the tangle. -/
theorem strip_mem_of_vertical {V : RibbonTangle Lab}
    (hv : ∀ (b : Fin V.bands) (t s : I), (V.toFun (.inl (b, t, s))).2.1 = 0 ∧
      (V.toFun (.inl (b, t, s))).1 = (V.toFun (.inl (b, 0, s))).1)
    (k : ℕ) (hk : k < V.source.length) {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (s : I) :
    stripPoint V.source k hk h s ∈ labelledPointsU V := by
  obtain ⟨⟨b, e⟩, hbe⟩ : ∃ be, V.slot be = .inl ⟨k, hk⟩ := ⟨_, V.slot.apply_symm_apply _⟩
  have hsp := V.slot_spec b e
  simp only [hbe] at hsp
  have hsp1 : V.source[k] = (V.label (.inl b), !e) := hsp.1
  have hxb : ∀ (s' t : I), (V.toFun (.inl (b, t, s'))).1 = (ribbonEnd k (!e) 0 s').1 :=
    fun s' t => by
      rw [(hv b t s').2, ← (hv b (if e then 1 else 0) s').2, hsp.2 s']
  have hsp' := V.slot_spec b (!e)
  have hother : (V.toFun (.inl (b, if (!e) then 1 else 0, s))).2.2 = 1 := by
    rcases hs : V.slot (b, !e) with k' | k'
    · exfalso
      simp only [hs] at hsp'
      have e0 := hxb 0 (if (!e) then 1 else 0)
      have e1 := hxb 1 (if (!e) then 1 else 0)
      rw [hsp'.2 0] at e0
      rw [hsp'.2 1] at e1
      cases e <;> simp [ribbonEnd] at e0 e1 <;> linarith
    · simp only [hs] at hsp'
      rw [hsp'.2 s]
      rfl
  have hzero : (V.toFun (.inl (b, if e then 1 else 0, s))).2.2 = 0 := by
    rw [hsp.2 s]
    rfl
  have hc : Continuous fun t : I => (V.toFun (.inl (b, t, s))).2.2 :=
    continuous_snd.comp (continuous_snd.comp (V.toFun.continuous.comp
      (continuous_inl.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))))
  obtain ⟨t, ht⟩ := intermediate_value_univ (a := (if e then 1 else 0 : I))
    (b := (if (!e) then 1 else 0 : I)) hc
    (show h ∈ Icc _ _ from ⟨by rw [hzero]; exact h0, by rw [hother]; exact h1⟩)
  refine ⟨.inl (b, t, s), ?_, ?_⟩
  · show V.toFun (.inl (b, t, s)) = ribbonEnd k (V.source[k]).2 h s
    rw [hsp1]
    exact Prod.ext (hxb s t) (Prod.ext (hv b t s).1 ht)
  · show V.label (.inl b) = (V.source[k]).1
    rw [hsp1]

end TangleStacking
