/-
Compact regions of Euclidean space with a collar have finite triangulations.
-/
import Canon.Lemmas.Triangulation.KuhnWeight
import Canon.Lemmas.Triangulation.Superlevel
import Canon.Lemmas.Topology.CollarReparam

/-!
# Triangulating a compact region with a collar

A compact region `X` of `ℝⁿ` whose frontier has a collar, with a collar coordinate of class
`C¹`, has a finite triangulation.  Interpolate the collar coordinate linearly on a fine Kuhn
triangulation of a box around `X`: the superlevel set of the interpolant is triangulable, and
it is homeomorphic to `X` by a reparametrisation of the collar lines, along which the
interpolant is strictly increasing.

## Main results

* `TriangulationB.nonempty_of_collar`: the triangulation of a compact region with a collar.
-/

open AbstractSimplicialComplex

/-- A compact region of `ℝⁿ` with a collar has a finite triangulation.  Here `c` embeds
`B × [-1, 1]`, for a compact space `B`, with open image of `B × (-1, 1)`; the region `X` meets
the collar in the part `s ≥ 0` and its union with the open collar is open; the collar coordinate
is a function `h` of class `C¹` on the open collar, and `c` is Lipschitz in the collar
coordinate. -/
theorem TriangulationB.nonempty_of_collar {n : ℕ} {B : Type*} [TopologicalSpace B]
    [CompactSpace B] {X : Set (Fin n → ℝ)} (hX : IsCompact X) {c : B × ℝ → Fin n → ℝ}
    {h : (Fin n → ℝ) → ℝ} {L : ℝ} (hc : ContinuousOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hinj : Set.InjOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hU : IsOpen (c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hXU : IsOpen (X ∪ c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hcX : ∀ b, ∀ s ∈ Set.Icc (-1 : ℝ) 1, c (b, s) ∈ X ↔ 0 ≤ s)
    (hh : ContDiffOn ℝ 1 h (c '' (Set.univ ×ˢ Set.Ioo (-1) 1)))
    (hhc : ∀ b, ∀ s ∈ Set.Ioo (-1 : ℝ) 1, h (c (b, s)) = s)
    (hL : ∀ b, ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ s' ∈ Set.Icc (-1 : ℝ) 1,
      ‖c (b, s) - c (b, s')‖ ≤ L * |s - s'|) :
    Nonempty (TriangulationB ↥X) := by
  obtain ⟨N, a, δ, wt, G, hδ, hwt, hbox, hoff, hG, hmono, hneg, hpos, hGy⟩ :=
    Kuhn.exists_weight hX hc hinj hU hXU hcX hh hhc hL
  obtain ⟨e₁⟩ := nonempty_homeomorph_collar_reparam hX hc hinj hU hcX hG hmono hneg hpos
  set Y : Set ((Fin n → Fin (N + 1)) → ℝ) :=
    {y | y ∈ (Kuhn.complex n N).stdRealization ∧ 0 ≤ ∑ v, y v * wt v} with hY
  -- the replaced region is the image of the non-negative part of the Kuhn complex
  have hWY : (X \ c '' (Set.univ ×ˢ Set.Ico 0 (1 / 2))) ∪
      c '' {p : B × ℝ | p.2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧ 0 ≤ G p} =
      Kuhn.toBox n N a δ '' Y := by
    have himg := Kuhn.image_toBox (n := n) (N := N) a hδ
    apply Set.Subset.antisymm
    · rintro x (⟨hxX, hxc⟩ | ⟨⟨b, s⟩, ⟨hs, hGs⟩, rfl⟩)
      · have hxbox : x ∈ Kuhn.toBox n N a δ '' (Kuhn.complex n N).stdRealization := by
          rw [himg]
          exact hbox (Or.inl hxX)
        obtain ⟨y, hy, rfl⟩ := hxbox
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        by_cases hmid : Kuhn.toBox n N a δ y ∈ c '' (Set.univ ×ˢ Set.Icc (-1 / 2) (1 / 2))
        · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, hbs⟩ := hmid
          have hs' : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hs0 : 0 ≤ s := (hcX b s hs').1 (by rw [hbs]; exact hxX)
          have hs2 : s = 1 / 2 := by
            by_contra hne
            exact hxc ⟨(b, s), ⟨Set.mem_univ _, hs0, lt_of_le_of_ne hs.2 hne⟩, hbs⟩
          subst hs2
          rw [← hGy y hy b (1 / 2) hs hbs.symm]
          exact (hpos b).le
        · exact (hoff y hy hmid).2 hxX
      · have hs' : c (b, s) ∈ c '' (Set.univ ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
          ⟨(b, s), ⟨Set.mem_univ _, hs⟩, rfl⟩
        have hxbox : c (b, s) ∈ Kuhn.toBox n N a δ '' (Kuhn.complex n N).stdRealization := by
          rw [himg]
          exact hbox (Or.inr hs')
        obtain ⟨y, hy, hyc⟩ := hxbox
        refine ⟨y, ⟨hy, ?_⟩, hyc⟩
        rw [← hGy y hy b s hs hyc]
        exact hGs
    · rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
      by_cases hmid : Kuhn.toBox n N a δ y ∈ c '' (Set.univ ×ˢ Set.Icc (-1 / 2) (1 / 2))
      · obtain ⟨⟨b, s⟩, ⟨-, hs⟩, hbs⟩ := hmid
        refine Or.inr ⟨(b, s), ⟨hs, ?_⟩, hbs⟩
        rw [hGy y hy b s hs hbs.symm]
        exact hy0
      · refine Or.inl ⟨(hoff y hy hmid).1 hy0, ?_⟩
        rintro ⟨⟨b, s⟩, ⟨-, hs⟩, hbs⟩
        exact hmid ⟨(b, s), ⟨Set.mem_univ _, by linarith [hs.1], hs.2.le⟩, hbs⟩
  -- the non-negative part is compact and maps homeomorphically onto its image
  have hYc : IsCompact Y := by
    have hcl : IsClosed {y : (Fin n → Fin (N + 1)) → ℝ | 0 ≤ ∑ v, y v * wt v} :=
      isClosed_le continuous_const (by fun_prop)
    have hK : IsCompact (Kuhn.complex n N).stdRealization :=
      (Set.toFinite _).isCompact_biUnion fun s _ => isCompact_closedFace s
    exact hK.inter_right hcl
  have : CompactSpace ↥Y := isCompact_iff_compactSpace.1 hYc
  have hf : Continuous fun y : ↥Y => Kuhn.toBox n N a δ y :=
    (Kuhn.continuous_toBox a δ).comp continuous_subtype_val
  have hfi : Function.Injective fun y : ↥Y => Kuhn.toBox n N a δ y := fun y y' hyy' =>
    Subtype.ext (Kuhn.injOn_toBox a hδ y.2.1 y'.2.1 hyy')
  have e₂ : ↥Y ≃ₜ ↥(Kuhn.toBox n N a δ '' Y) :=
    (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact ⟨y, y.2, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy⟩, rfl⟩))
  -- the non-negative part is a superlevel set, hence triangulable
  obtain ⟨τ⟩ := TriangulationB.nonempty_superlevel (Kuhn.complex n N) wt 0 hwt
  exact ⟨{ τ with
    toHomeomorph := τ.toHomeomorph.trans
      (e₂.trans ((Homeomorph.setCongr hWY.symm).trans e₁.symm)) }⟩
