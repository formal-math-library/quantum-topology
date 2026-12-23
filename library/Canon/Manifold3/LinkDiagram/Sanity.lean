/-
Tests for Heegaard diagrams compatible with an oriented link.
-/
import Canon.Manifold3.LinkDiagram
import Canon.Manifold3.KnotDiagram
import Canon.Lemmas.Manifold3.UnknotDiagram
import Canon.Lemmas.Manifold3.UnknotTwoBridge
import Canon.Lemmas.Manifold3.UnlinkDiagram
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Knot.Isotopy

/-!
# Tests for `Manifold3.IsLinkDiagram`

* Examples: a trivial link of two components of the 3-sphere, the circles
  `(± 2/3, ± 2/3, cos t / 3, sin t / 3)`, with the diagram of genus zero made of the two great
  circles `x₁ = 0` and `x₀ = 0` of the equatorial sphere `x₃ = 0` and two basepoints of each kind;
  the same with the basepoints of the second kind numbered the other way; the great circle, and
  the unknot with two bridges, as links of one component.
* The other form: for a link of one component the notion is `Manifold3.IsKnotDiagram`.
* Values and properties: there is at least one basepoint of each kind; the basepoints lie on the
  link; the link meets the Heegaard surface in exactly `2 k` points; every component of the link
  carries a basepoint of each kind, so the link has at most `k` components, and when it has `k`
  components every component carries exactly one basepoint of each kind; reversing all
  components exchanges the two kinds of basepoints; renumbering the components changes nothing.
* Non-examples: with the two kinds of basepoints exchanged the diagram of the trivial link is not
  compatible with it; one component of that link alone is not presented by the diagram; a link
  with a component inside the Heegaard surface has no diagram, as the Hopf link of the two great
  circles `(cos t, sin t, 0, 0)` and `(0, 0, cos t, sin t)` on the hemispheres `0 ≤ x₁` and
  `x₁ ≤ 0`; the unknot with two bridges has no diagram with its two great circles exchanged.
-/

namespace Manifold3

open Set Topology Metric

open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g k l : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w z : Fin k → M}
  {L : Knot.Link I M l}

/-- The other form. For a link of one component, a Heegaard diagram compatible with the link is
a Heegaard diagram compatible with the knot. -/
theorem isLinkDiagram_iff_isKnotDiagram {K : Knot.Link I M 1} :
    IsLinkDiagram g k H₁ H₂ α β w z K ↔ IsKnotDiagram g k H₁ H₂ α β w z K := by
  constructor
  · intro h
    refine ⟨h.isPointed, fun i => ?_, h.disjoint_basepoints, h.carrier_inter, h.lower_arcs,
      h.upper_arcs⟩
    obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    rw [Subsingleton.elim c 0] at hs hu
    rw [Subsingleton.elim d 0] at ht hu
    exact ⟨s, t, ε, hε, hs, ht, hu⟩
  · intro h
    refine ⟨h.isPointed, fun i => ?_, h.disjoint_basepoints, h.carrier_inter, h.lower_arcs,
      h.upper_arcs⟩
    obtain ⟨s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    exact ⟨0, 0, s, t, ε, hε, hs, ht, hu⟩

/-- Property. A diagram of a link has at least one basepoint of each kind. -/
theorem IsLinkDiagram.pos (h : IsLinkDiagram g k H₁ H₂ α β w z L) : 0 < k :=
  h.isPointed.1.basepoint_pos

/-- Property. The basepoints of both kinds lie on the link. -/
theorem IsLinkDiagram.mem_carrier (h : IsLinkDiagram g k H₁ H₂ α β w z L) (i : Fin k) :
    w i ∈ L.carrier ∧ z i ∈ L.carrier := by
  have h1 : w i ∈ L.carrier ∩ (H₁ ∩ H₂) := by
    rw [h.carrier_inter]
    exact Or.inl (mem_range_self i)
  have h2 : z i ∈ L.carrier ∩ (H₁ ∩ H₂) := by
    rw [h.carrier_inter]
    exact Or.inr (mem_range_self i)
  exact ⟨h1.1, h2.1⟩

/-- Value. A link with a diagram with `k` basepoints of each kind meets the Heegaard surface in
exactly `2 k` points. -/
theorem IsLinkDiagram.encard_carrier_inter (h : IsLinkDiagram g k H₁ H₂ α β w z L) :
    (L.carrier ∩ (H₁ ∩ H₂)).encard = 2 * k := by
  rw [h.carrier_inter, encard_union_eq h.disjoint_basepoints, ← image_univ, ← image_univ,
    h.isPointed.1.basepoint_injective.encard_image,
    h.isPointed.2.basepoint_injective.encard_image, encard_univ]
  simp [two_mul]

/-- Property. Reversing every component of the link exchanges the two kinds of basepoints: the
points where the reversed link passes from the lower to the upper handlebody are the points
where the link passes from the upper to the lower handlebody. -/
theorem IsLinkDiagram.reverse (h : IsLinkDiagram g k H₁ H₂ α β w z L) :
    IsLinkDiagram g k H₁ H₂ α β z w L.reverse := by
  refine ⟨⟨h.isPointed.2, h.isPointed.1⟩, fun i => ?_, h.disjoint_basepoints.symm, ?_, ?_, ?_⟩
  · obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨d, c, -t, -s, ε, hε, (congrArg (L d) (neg_neg t)).trans ht,
      (congrArg (L c) (neg_neg s)).trans hs, fun u hu' => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu u hu'
    have e1 : L.reverse d (-t - u) = L d (t + u) :=
      congrArg (L d) (show -(-t - u) = t + u by ring)
    have e2 : L.reverse d (-t + u) = L d (t - u) :=
      congrArg (L d) (show -(-t + u) = t - u by ring)
    have e3 : L.reverse c (-s - u) = L c (s + u) :=
      congrArg (L c) (show -(-s - u) = s + u by ring)
    have e4 : L.reverse c (-s + u) = L c (s - u) :=
      congrArg (L c) (show -(-s + u) = s - u by ring)
    rw [e1, e2, e3, e4]
    exact ⟨h4, h3, h2, h1⟩
  · rw [Knot.Link.carrier_reverse, h.carrier_inter, union_comm]
  · rw [Knot.Link.carrier_reverse]
    exact h.lower_arcs
  · rw [Knot.Link.carrier_reverse]
    exact h.upper_arcs

/-- Property. The numbering of the components of the link plays no role. -/
theorem IsLinkDiagram.reindex (h : IsLinkDiagram g k H₁ H₂ α β w z L)
    (σ : Equiv.Perm (Fin l)) : IsLinkDiagram g k H₁ H₂ α β w z (L.reindex σ) := by
  refine ⟨h.isPointed, fun i => ?_, h.disjoint_basepoints, ?_, ?_, ?_⟩
  · obtain ⟨c, d, s, t, ε, hε, hs, ht, hu⟩ := h.crosses i
    refine ⟨σ.symm c, σ.symm d, s, t, ε, hε, ?_, ?_, fun u hu' => ?_⟩
    · rw [Knot.Link.reindex_apply, Equiv.apply_symm_apply]
      exact hs
    · rw [Knot.Link.reindex_apply, Equiv.apply_symm_apply]
      exact ht
    · simp only [Knot.Link.reindex_apply, Equiv.apply_symm_apply]
      exact hu u hu'
  · rw [Knot.Link.carrier_reindex]
    exact h.carrier_inter
  · rw [Knot.Link.carrier_reindex]
    exact h.lower_arcs
  · rw [Knot.Link.carrier_reindex]
    exact h.upper_arcs

/-- Property. The numbering of the basepoints plays no role, and the two kinds are numbered
independently. -/
theorem IsLinkDiagram.renumber (h : IsLinkDiagram g k H₁ H₂ α β w z L)
    (σ τ : Equiv.Perm (Fin k))
    (hw : IsPointedHeegaardDiagram g k H₁ H₂ α β (w ∘ σ))
    (hz : IsPointedHeegaardDiagram g k H₁ H₂ α β (z ∘ τ)) :
    IsLinkDiagram g k H₁ H₂ α β (w ∘ σ) (z ∘ τ) L := by
  refine ⟨⟨hw, hz⟩, fun i => ?_, ?_, ?_, h.lower_arcs, h.upper_arcs⟩
  · obtain ⟨c, d₀, s, t₀, ε, hε, hs, -, hu⟩ := h.crosses (σ i)
    obtain ⟨c₀, d, s₀, t, ε', hε', -, ht, hu'⟩ := h.crosses (τ i)
    refine ⟨c, d, s, t, min ε ε', lt_min hε hε', hs, ht, fun u hu'' => ?_⟩
    have h1 := hu u ⟨hu''.1, lt_of_lt_of_le hu''.2 (min_le_left _ _)⟩
    have h2 := hu' u ⟨hu''.1, lt_of_lt_of_le hu''.2 (min_le_right _ _)⟩
    exact ⟨h1.1, h1.2.1, h2.2.2.1, h2.2.2.2⟩
  · rw [σ.surjective.range_comp, τ.surjective.range_comp]
    exact h.disjoint_basepoints
  · rw [σ.surjective.range_comp, τ.surjective.range_comp]
    exact h.carrier_inter

/-- Property. Every component of a link with a diagram meets the Heegaard surface: a component
inside one handlebody would lie on the arcs that the discs of that handlebody push into the
surface, and these arcs end on the surface. -/
theorem IsLinkDiagram.exists_mem_inter (h : IsLinkDiagram g k H₁ H₂ α β w z L) (c : Fin l) :
    ∃ t, L c t ∈ H₁ ∩ H₂ := by
  by_contra hno
  push Not at hno
  have hS := h.isPointed.1.isHeegaardSplitting
  have hcont : Continuous (L c) := (L.contMDiff c).continuous
  have hcover : ∀ t, L c t ∈ H₁ ∨ L c t ∈ H₂ := fun t => by
    have h1 : L c t ∈ H₁ ∪ H₂ := hS.union_eq_univ ▸ mem_univ _
    exact h1
  -- The arcs of the discs of a handlebody that contains the component.
  have key : ∀ (A B : Set M) (D : Fin k → closedBall (0 : ℂ) 1 → M),
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ A) →
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ B ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) →
      (∀ i (x : closedBall (0 : ℂ) 1), D i x ∈ L.carrier ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) →
      L.carrier ∩ A ⊆ ⋃ i, range (D i) → (∀ t, L c t ∈ A) → ∃ t, L c t ∈ A ∧ L c t ∈ B := by
    intro A B D hD1 hD3 hD4 hD5 hall
    obtain ⟨i, x, hx⟩ := mem_iUnion.1 (hD5 ⟨Knot.Link.apply_mem_carrier L c 0, hall 0⟩)
    have hx' : ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0 :=
      (hD4 i x).1 (hx ▸ Knot.Link.apply_mem_carrier L c 0)
    have hτ : ((-1 : ℝ)) ^ 2 = 1 := by norm_num
    have hcΓ : Continuous fun s : ℝ => D i (UnknotTwoBridge.arcBall (-1) hτ s) :=
      (hD1 i).1.continuous.comp (UnknotTwoBridge.continuous_arcBall (-1) hτ)
    have hΓ : IsPreconnected (range fun s : ℝ => D i (UnknotTwoBridge.arcBall (-1) hτ s)) :=
      (isPreconnected_range hcΓ)
    have hsub : (range fun s : ℝ => D i (UnknotTwoBridge.arcBall (-1) hτ s)) ⊆ L.carrier := by
      rintro _ ⟨s, rfl⟩
      refine (hD4 i _).2 ⟨UnknotTwoBridge.norm_arcPt hτ s, ?_⟩
      change (UnknotTwoBridge.arcPt (-1) s).im ≤ 0
      rw [UnknotTwoBridge.arcPt_im]
      have := Real.sqrt_nonneg (1 - (Set.projIcc (-1 : ℝ) 1 (by norm_num) s : ℝ) ^ 2)
      linarith
    obtain ⟨j, hj⟩ := Knot.Link.exists_subset_range_of_subset_carrier L hΓ ⟨_, ⟨0, rfl⟩⟩ hsub
    have hxΓ : D i x ∈ range fun s : ℝ => D i (UnknotTwoBridge.arcBall (-1) hτ s) := by
      refine ⟨(x : ℂ).re, congrArg (D i) (Subtype.ext ?_)⟩
      exact (UnknotTwoBridge.eq_arcPt_of_im_nonpos hx'.1 hx'.2).symm
    obtain ⟨t, ht⟩ := hj hxΓ
    have hjc : j = c := (L.injective (ht.trans hx)).1
    have h1Γ : D i ⟨1, by simp⟩ ∈
        range fun s : ℝ => D i (UnknotTwoBridge.arcBall (-1) hτ s) :=
      ⟨1, congrArg (D i) (Subtype.ext (UnknotTwoBridge.arcPt_one (-1)))⟩
    obtain ⟨t₁, ht₁⟩ := hj h1Γ
    rw [hjc] at ht₁
    refine ⟨t₁, hall t₁, ?_⟩
    rw [ht₁]
    exact (hD3 i _).2 ⟨by simp, by simp⟩
  have hsplit : (∀ t, L c t ∈ H₁) ∨ ∀ t, L c t ∈ H₂ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hcon
    have hpre := isPreconnected_closed_iff.1 (isPreconnected_univ (α := ℝ)) _ _
      (hS.isClosed_fst.preimage hcont) (hS.isClosed_snd.preimage hcont)
      (fun t _ => hcover t) ⟨t₂, mem_univ _, (hcover t₂).resolve_right ht₂⟩
      ⟨t₁, mem_univ _, (hcover t₁).resolve_left ht₁⟩
    obtain ⟨t, -, ht⟩ := hpre
    exact hno t ht
  rcases hsplit with hall | hall
  · obtain ⟨D, hD1, -, hD3, hD4, hD5⟩ := h.lower_arcs
    obtain ⟨t, ht1, ht2⟩ := key H₁ H₂ D (fun i => ⟨(hD1 i).1, fun y hy => ((hD1 i).2 hy).1⟩)
      hD3 hD4 hD5 hall
    exact hno t ⟨ht1, ht2⟩
  · obtain ⟨D, hD1, -, hD3, hD4, hD5⟩ := h.upper_arcs
    obtain ⟨t, ht1, ht2⟩ := key H₂ H₁ D (fun i => ⟨(hD1 i).1, fun y hy => ((hD1 i).2 hy).1⟩)
      hD3 hD4 hD5 hall
    exact hno t ⟨ht2, ht1⟩

/-- Property. Every component of a link with a diagram carries a basepoint of the first kind:
a component on which the link only ever passes from the upper to the lower handlebody could not
close up. -/
theorem IsLinkDiagram.exists_w_mem_range (h : IsLinkDiagram g k H₁ H₂ α β w z L) (c : Fin l) :
    ∃ i, w i ∈ range (L c) := by
  by_contra hno
  push Not at hno
  have hS := h.isPointed.1.isHeegaardSplitting
  have hcont : Continuous (L c) := (L.contMDiff c).continuous
  have hcover : ∀ t, L c t ∈ H₁ ∨ L c t ∈ H₂ := fun t => by
    have h1 : L c t ∈ H₁ ∪ H₂ := hS.union_eq_univ ▸ mem_univ _
    exact h1
  -- At every point of the component on the surface the link comes from the upper handlebody.
  have hloc : ∀ t, L c t ∈ H₁ ∩ H₂ →
      ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ Ioo 0 ε, L c (t - u) ∉ H₁ ∧ L c (t + u) ∉ H₂ := by
    intro t ht
    have hb : L c t ∈ range w ∪ range z := by
      rw [← h.carrier_inter]
      exact ⟨Knot.Link.apply_mem_carrier L c t, ht⟩
    rcases hb with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact absurd ⟨t, hi.symm⟩ (hno i)
    · obtain ⟨c₀, d, s₀, t', ε, hε, -, ht', hu⟩ := h.crosses j
      obtain ⟨hdc, m, hm⟩ := L.injective (ht'.trans hj)
      subst hdc
      refine ⟨ε, hε, fun u hu' => ?_⟩
      have e1 : L d (t' - u) = L d (t - u) := by
        rw [show t' - u = t - u + m * (2 * Real.pi) by linarith]
        exact (L.periodic d).int_mul m (t - u)
      have e2 : L d (t' + u) = L d (t + u) := by
        rw [show t' + u = t + u + m * (2 * Real.pi) by linarith]
        exact (L.periodic d).int_mul m (t + u)
      rw [← e1, ← e2]
      exact ⟨(hu u hu').2.2.1, (hu u hu').2.2.2⟩
  obtain ⟨t₀, ht₀⟩ := h.exists_mem_inter c
  obtain ⟨ε₀, hε₀, hu₀⟩ := hloc t₀ ht₀
  -- The first return to the upper handlebody after `t₀`.
  have hclosed : IsClosed (Ici (t₀ + ε₀) ∩ L c ⁻¹' H₂) :=
    isClosed_Ici.inter (hS.isClosed_snd.preimage hcont)
  have hne : (Ici (t₀ + ε₀) ∩ L c ⁻¹' H₂).Nonempty := by
    have hδ : 0 < min ε₀ Real.pi / 2 := by
      have := lt_min hε₀ Real.pi_pos
      linarith
    have hδ1 : min ε₀ Real.pi / 2 < ε₀ := by
      have := min_le_left ε₀ Real.pi
      linarith
    have hδ2 : min ε₀ Real.pi / 2 < Real.pi := by
      have := min_le_right ε₀ Real.pi
      linarith [Real.pi_pos]
    refine ⟨t₀ + 2 * Real.pi - min ε₀ Real.pi / 2, ?_, ?_⟩
    · rw [mem_Ici]
      by_contra hlt
      rw [not_le] at hlt
      have h1 := (hu₀ (2 * Real.pi - min ε₀ Real.pi / 2) ⟨by linarith, by linarith⟩).2
      have h2 : L c (t₀ + (2 * Real.pi - min ε₀ Real.pi / 2)) =
          L c (t₀ - min ε₀ Real.pi / 2) := by
        rw [show t₀ + (2 * Real.pi - min ε₀ Real.pi / 2) =
          t₀ - min ε₀ Real.pi / 2 + 2 * Real.pi by ring]
        exact L.periodic c _
      rw [h2] at h1
      exact ((hcover _).resolve_right h1 |> (hu₀ _ ⟨hδ, hδ1⟩).1).elim
    · have h2 : L c (t₀ + 2 * Real.pi - min ε₀ Real.pi / 2) =
          L c (t₀ - min ε₀ Real.pi / 2) := by
        rw [show t₀ + 2 * Real.pi - min ε₀ Real.pi / 2 =
          t₀ - min ε₀ Real.pi / 2 + 2 * Real.pi by ring]
        exact L.periodic c _
      change L c (t₀ + 2 * Real.pi - min ε₀ Real.pi / 2) ∈ H₂
      rw [h2]
      exact (hcover _).resolve_left (hu₀ _ ⟨hδ, hδ1⟩).1
  have hbdd : BddBelow (Ici (t₀ + ε₀) ∩ L c ⁻¹' H₂) := ⟨t₀ + ε₀, fun t ht => ht.1⟩
  have hmem := hclosed.csInf_mem hne hbdd
  set t₁ := sInf (Ici (t₀ + ε₀) ∩ L c ⁻¹' H₂) with ht₁
  have ht₁0 : t₀ + ε₀ ≤ t₁ := hmem.1
  have ht₁2 : L c t₁ ∈ H₂ := hmem.2
  have hmid : ∀ t, t₀ < t → t < t₁ → L c t ∉ H₂ := by
    intro t h1 h2 h3
    by_cases h4 : t < t₀ + ε₀
    · have := (hu₀ (t - t₀) ⟨by linarith, by linarith⟩).2
      rw [show t₀ + (t - t₀) = t by ring] at this
      exact this h3
    · have : t₁ ≤ t := csInf_le hbdd ⟨not_lt.1 h4, h3⟩
      linarith
  by_cases h1 : L c t₁ ∈ H₁
  · obtain ⟨ε₁, hε₁, hu₁⟩ := hloc t₁ ⟨h1, ht₁2⟩
    have hδ : 0 < min ε₁ ε₀ / 2 := by
      have := lt_min hε₁ hε₀
      linarith
    have hδ1 : min ε₁ ε₀ / 2 < ε₁ := by
      have := min_le_left ε₁ ε₀
      linarith
    have hδ2 : min ε₁ ε₀ / 2 < ε₀ := by
      have := min_le_right ε₁ ε₀
      linarith
    have h2 := (hu₁ _ ⟨hδ, hδ1⟩).1
    exact hmid (t₁ - min ε₁ ε₀ / 2) (by linarith) (by linarith) ((hcover _).resolve_left h2)
  · have hopen : IsOpen (L c ⁻¹' H₁ᶜ) := hS.isClosed_fst.isOpen_compl.preimage hcont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t₁ h1
    have hδ' : 0 < min δ ε₀ / 2 := by
      have := lt_min hδ hε₀
      linarith
    have hδ1 : min δ ε₀ / 2 < δ := by
      have := min_le_left δ ε₀
      linarith
    have hδ2 : min δ ε₀ / 2 < ε₀ := by
      have := min_le_right δ ε₀
      linarith
    have h2 : L c (t₁ - min δ ε₀ / 2) ∉ H₁ := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show t₁ - min δ ε₀ / 2 - t₁ = -(min δ ε₀ / 2) by ring,
        abs_neg, abs_of_pos hδ']
      exact hδ1)
    exact hmid (t₁ - min δ ε₀ / 2) (by linarith) (by linarith) ((hcover _).resolve_left h2)

/-- Property. Every component of a link with a diagram carries a basepoint of the second
kind. -/
theorem IsLinkDiagram.exists_z_mem_range (h : IsLinkDiagram g k H₁ H₂ α β w z L) (c : Fin l) :
    ∃ i, z i ∈ range (L c) := by
  obtain ⟨i, t, ht⟩ := h.reverse.exists_w_mem_range c
  exact ⟨i, -t, ht⟩

/-- Value. A link with a diagram with `k` basepoints of each kind has at most `k` components. -/
theorem IsLinkDiagram.le (h : IsLinkDiagram g k H₁ H₂ α β w z L) : l ≤ k := by
  choose f hf using h.exists_w_mem_range
  have hinj : Function.Injective f := fun c c' hcc => by
    obtain ⟨s, hs⟩ := hf c
    obtain ⟨t, ht⟩ := hf c'
    rw [hcc] at hs
    exact (L.injective (hs.trans ht.symm)).1
  simpa using Fintype.card_le_of_injective f hinj

/-- Non-example. A link with a component inside the Heegaard surface has no diagram: just
before a basepoint of the first kind on that component the link is outside the upper
handlebody. -/
theorem not_isLinkDiagram_of_range_subset (c : Fin l) (hc : range (L c) ⊆ H₁ ∩ H₂) :
    ¬ IsLinkDiagram g k H₁ H₂ α β w z L := by
  intro h
  obtain ⟨i, s, hs⟩ := h.exists_w_mem_range c
  obtain ⟨c', d, s', t, ε, hε, hs', -, hu⟩ := h.crosses i
  have hcc : c' = c := (L.injective (hs'.trans hs.symm)).1
  subst hcc
  exact (hu (ε / 2) ⟨by linarith, by linarith⟩).1 (hc (mem_range_self _)).2

end General

section Equal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g l : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + l - 1) → Circle → M} {w z : Fin l → M}
  {L : Knot.Link I M l}

/-- Value. When a link has as many components as its diagram has basepoints of each kind, every
component carries exactly one basepoint of the first kind. -/
theorem IsLinkDiagram.existsUnique_w_mem_range (h : IsLinkDiagram g l H₁ H₂ α β w z L)
    (c : Fin l) : ∃! i, w i ∈ range (L c) := by
  choose f hf using h.exists_w_mem_range
  have hinj : Function.Injective f := fun c c' hcc => by
    obtain ⟨s, hs⟩ := hf c
    obtain ⟨t, ht⟩ := hf c'
    rw [hcc] at hs
    exact (L.injective (hs.trans ht.symm)).1
  refine ⟨f c, hf c, fun i hi => ?_⟩
  obtain ⟨c', rfl⟩ := (Finite.injective_iff_surjective.1 hinj) i
  obtain ⟨s, hs⟩ := hi
  obtain ⟨t, ht⟩ := hf c'
  rw [(L.injective (hs.trans ht.symm)).1]

/-- Value. When a link has as many components as its diagram has basepoints of each kind, every
component carries exactly one basepoint of the second kind. -/
theorem IsLinkDiagram.existsUnique_z_mem_range (h : IsLinkDiagram g l H₁ H₂ α β w z L)
    (c : Fin l) : ∃! i, z i ∈ range (L c) := by
  obtain ⟨i, hi, hu⟩ := h.reverse.existsUnique_w_mem_range c
  have hr : range (L.reverse c) = range (L c) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨-t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨-t, congrArg (L c) (neg_neg t)⟩
  rw [hr] at hi hu
  exact ⟨i, hi, hu⟩

end Equal

section Unlink

open UnlinkDiagram

open UnknotTwoBridge (lower upper lowerCircle upperCircle)

/-- Example. The trivial link of the two circles `(± 2/3, ± 2/3, cos t / 3, sin t / 3)` of the
3-sphere is presented by the diagram of genus zero on the two hemispheres `0 ≤ x₃` and `x₃ ≤ 0`
with the great circle `x₁ = 0` as lower circle, the great circle `x₀ = 0` as upper circle, and
two basepoints of each kind: the circle on the side `+` crosses the equatorial sphere at
`(2/3, 2/3, -1/3, 0)`, going up, and at `(2/3, 2/3, 1/3, 0)`, coming back, and the other circle
at the opposite points of the first two coordinates. -/
theorem isLinkDiagram_unlink :
    IsLinkDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) wPt zPt unlink :=
  ⟨⟨isPointedHeegaardDiagram_wPt, isPointedHeegaardDiagram_zPt⟩, fun i => ⟨i, i, crosses i⟩,
    disjoint_range_wPt_zPt, carrier_inter, lower_arcs _ fun _ _ => rfl,
    upper_arcs _ fun _ _ => rfl⟩

/-- Example. The two kinds of basepoints are numbered independently: with the basepoints of the
second kind numbered the other way, so that the basepoints number `0` of the two kinds lie on
different components, the diagram is still compatible with the trivial link. -/
theorem isLinkDiagram_unlink_renumbered :
    IsLinkDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) wPt
      (zPt ∘ Equiv.swap 0 1) unlink := by
  have hz : IsPointedHeegaardDiagram 0 2 lower upper (fun _ => lowerCircle)
      (fun _ => upperCircle) (zPt ∘ Equiv.swap 0 1) := by
    refine isPointedHeegaardDiagram_greatCircles_of_mul_neg (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i => zPt_three _) ?_ ?_
    · change UnknotTwoBridge.sign 1 * (2 / 3) * (UnknotTwoBridge.sign 0 * (2 / 3)) < 0
      rw [UnknotTwoBridge.sign_zero, UnknotTwoBridge.sign_one]
      norm_num
    · change UnknotTwoBridge.sign 1 * (2 / 3) * (UnknotTwoBridge.sign 0 * (2 / 3)) < 0
      rw [UnknotTwoBridge.sign_zero, UnknotTwoBridge.sign_one]
      norm_num
  exact isLinkDiagram_unlink.renumber 1 (Equiv.swap 0 1) isPointedHeegaardDiagram_wPt hz

/-- Value. The trivial link meets the equatorial sphere in exactly four points. -/
theorem encard_carrier_unlink_inter : (unlink.carrier ∩ (lower ∩ upper)).encard = 4 := by
  rw [isLinkDiagram_unlink.encard_carrier_inter]
  norm_num

/-- Value. The basepoint number `i` of the first kind is the only one on the component `i` of
the trivial link. -/
theorem wPt_mem_range_unlink_iff (i j : Fin 2) : wPt j ∈ range (unlink i) ↔ j = i := by
  constructor
  · intro h
    obtain ⟨j', hj', hu⟩ := isLinkDiagram_unlink.existsUnique_w_mem_range i
    rw [hu j h, hu i ⟨Real.pi, rfl⟩]
  · rintro rfl
    exact ⟨Real.pi, rfl⟩

/-- Non-example. With the two kinds of basepoints exchanged the diagram is not compatible with
the trivial link: at the point `(2/3, 2/3, 1/3, 0)` the link comes from the upper hemisphere. -/
theorem not_isLinkDiagram_unlink_swap :
    ¬ IsLinkDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) zPt wPt
      unlink := by
  intro h
  obtain ⟨c, d, s, t, ε, hε, hs, -, hu⟩ := h.crosses 0
  obtain ⟨hc, m, hm⟩ := unlink.injective hs
  subst hc
  have hδ : 0 < min ε Real.pi / 2 := by
    have := lt_min hε Real.pi_pos
    linarith
  have hδ1 : min ε Real.pi / 2 < ε := by
    have := min_le_left ε Real.pi
    linarith
  have hδ2 : min ε Real.pi / 2 < Real.pi := by
    have := min_le_right ε Real.pi
    linarith [Real.pi_pos]
  refine (hu _ ⟨hδ, hδ1⟩).2.1 ((unlink_mem_lower_iff _ _).2 ?_)
  rw [show s + min ε Real.pi / 2 = min ε Real.pi / 2 + m * (2 * Real.pi) by linarith,
    Real.sin_add_int_mul_two_pi]
  exact (Real.sin_pos_of_pos_of_lt_pi hδ hδ2).le

/-- Non-example. One component of the trivial link alone is not presented by the diagram: the
basepoints on the other component do not lie on it. -/
theorem not_isLinkDiagram_unlink_component (i : Fin 2) :
    ¬ IsLinkDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) wPt zPt
      (unlink.component i) := by
  intro h
  have h0 := (h.mem_carrier 0).1
  have h1 := (h.mem_carrier 1).1
  rw [Knot.Link.carrier_component] at h0 h1
  have e0 := (wPt_mem_range_unlink_iff i 0).1 h0
  have e1 := (wPt_mem_range_unlink_iff i 1).1 h1
  exact absurd (e0.trans e1.symm) (by decide)

/-- Non-example. The diagram of the trivial link is not compatible with the unknot with two
bridges, which lies in the great 2-sphere `x₂ = 0`: the basepoints are not on that knot. -/
theorem not_isLinkDiagram_unlink_twoBridge :
    ¬ IsLinkDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) wPt zPt
      UnknotTwoBridge.knot := by
  intro h
  obtain ⟨i, t, ht⟩ := Knot.Link.mem_carrier.1 (h.mem_carrier 0).1
  have h2 : (UnknotTwoBridge.knot i t).1 2 = (wPt 0).1 2 := by rw [ht]
  rw [coe_wPt] at h2
  change (0 : ℝ) = -1 / 3 at h2
  norm_num at h2

end Unlink

section Knots

open UnknotTwoBridge

/-- Example. The great circle `(cos t, sin t, 0, 0)` of the 3-sphere, as a link of one
component, with the diagram of genus zero on the hemispheres `0 ≤ x₁` and `x₁ ≤ 0`, without
circles and with one basepoint of each kind. -/
theorem isLinkDiagram_unknot (α β : Fin (0 + 1 - 1) → Circle → _) :
    IsLinkDiagram 0 1 UnknotDiagram.lower UnknotDiagram.upper α β ![UnknotDiagram.wPt]
      ![UnknotDiagram.zPt] UnknotDiagram.unknot := by
  refine ⟨⟨UnknotDiagram.isPointedHeegaardDiagram α β UnknotDiagram.wPt_mem,
    UnknotDiagram.isPointedHeegaardDiagram α β UnknotDiagram.zPt_mem⟩,
    fun i => ⟨0, 0, ?_⟩, ?_, ?_, UnknotDiagram.lower_arcs α fun i => Fin.elim0 i,
    UnknotDiagram.upper_arcs β fun i => Fin.elim0 i⟩
  · rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]
    exact UnknotDiagram.crosses
  · simpa using UnknotDiagram.wPt_ne_zPt
  · rw [UnknotDiagram.carrier_inter]
    ext x
    simp [or_comm]

/-- Example. A component may carry several basepoints of each kind: the unknot with two
bridges, as a link of one component, with the diagram of genus zero on the hemispheres
`0 ≤ x₃` and `x₃ ≤ 0` with one lower circle, one upper circle and two basepoints of each
kind. -/
theorem isLinkDiagram_twoBridge :
    IsLinkDiagram 0 2 lower upper (fun _ => lowerCircle) (fun _ => upperCircle) wPt zPt knot :=
  ⟨⟨isPointedHeegaardDiagram_wPt, isPointedHeegaardDiagram_zPt⟩, fun i => ⟨0, 0, crosses i⟩,
    disjoint_range_wPt_zPt, carrier_inter, lower_arcs _ fun _ _ => rfl,
    upper_arcs _ fun _ _ => rfl⟩

/-- Non-example. With the lower and the upper circle exchanged the unknot with two bridges has
no diagram, whatever the basepoints: an arc of the knot in the lower hemisphere joins two
crossing points on different sides of the great circle `x₀ = 0`, so no arc of the surface off
that circle bounds a disc with it. -/
theorem not_isLinkDiagram_twoBridge_swap
    (w z : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsLinkDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle) w z knot :=
  fun h => not_exists_lower_discs (fun _ : Fin (0 + 2 - 1) => upperCircle)
    (fun x h0 h3 => (mem_circleSet_upperCircle x).2 ⟨h0, h3⟩) h.lower_arcs

/-- Non-example, sharpened. With the two great circles exchanged and the crossing points of the
knot as basepoints, the circles still form a pointed Heegaard diagram for either family of
basepoints, yet the diagram is not compatible with the knot: compatibility fails only because
the arcs of the knot cannot be pushed into the surface off the circles of their handlebody. -/
theorem isPointedHeegaardDiagram_twoBridge_swap_and_not_isLinkDiagram :
    IsPointedHeegaardDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle) wPt ∧
      IsPointedHeegaardDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle)
        zPt ∧
      ¬ IsLinkDiagram 0 2 lower upper (fun _ => upperCircle) (fun _ => lowerCircle) wPt zPt
        knot :=
  ⟨isPointedHeegaardDiagram_swap_wPt, isPointedHeegaardDiagram_swap_zPt,
    not_isLinkDiagram_twoBridge_swap wPt zPt⟩

/-- Non-example. The Hopf link of the great circles `(cos t, sin t, 0, 0)` and
`(0, 0, cos t, sin t)` has no diagram on the two hemispheres `0 ≤ x₁` and `x₁ ≤ 0`, whatever
the circles and the basepoints: its second circle lies in the equatorial sphere `x₁ = 0`. -/
theorem not_isLinkDiagram_complexHopf (g k : ℕ) (α β : Fin (g + k - 1) → Circle → _)
    (w z : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ IsLinkDiagram g k UnknotDiagram.lower UnknotDiagram.upper α β w z Kirby.complexHopf := by
  refine not_isLinkDiagram_of_range_subset 1 ?_
  rintro _ ⟨t, rfl⟩
  have h : ((Kirby.complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) 1 = 0 := by
    rw [Kirby.coe_complexHopf_one]
    simp
  exact ⟨(UnknotDiagram.mem_lower_iff _).2 h.ge, (UnknotDiagram.mem_upper_iff _).2 h.le⟩

end Knots

end Manifold3
