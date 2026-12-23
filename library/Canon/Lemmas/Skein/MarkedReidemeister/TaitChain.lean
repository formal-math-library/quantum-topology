/-
The signed count of the common vertices of two curves along a chain of moves.
-/
import Canon.Lemmas.Diagram.MarkedCyclic
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Skein.MarkedReidemeister.Basic

/-!
# Mixed Tait numbers along a chain of moves

For two different curves of a marked diagram, the signed count of their common vertices
(`Diagram.MarkedDiagram.mixedTait`) does not change along a chain of moves
(`Diagram.MarkedDiagram.MoveChain`), and for any two curves it does not change when marked
corners are replaced by the opposite corners (`Diagram.MarkedDiagram.FlipEquivalent`):

* an isotopy of the surface carries the common vertices of two curves onto those of their
  images, with their signs (`Diagram.MarkedDiagram.OrientedIsotopic.mixedTait_eq`);
* a first move creates or removes a vertex of one curve with itself
  (`Diagram.MarkedDiagram.IsMove1.mixedTait_eq`);
* a second move creates or removes two vertices of the same two arcs, of opposite signs
  (`Diagram.MarkedDiagram.IsSignedMove2.mixedTait_eq`);
* a third move replaces the three vertices of a triangle by the three vertices of a triangle
  of the same arcs, with the same signs (`Diagram.MarkedDiagram.IsSignedMove3.mixedTait_eq`).

## Main results

* `Diagram.MarkedDiagram.MoveChain.mixedTait_eq`
* `Diagram.MarkedDiagram.FlipEquivalent.mixedTait_eq`
-/

open scoped Manifold ContDiff Topology

namespace Diagram

namespace MarkedDiagram

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}

/-! ### Sums which differ on a finite set -/

/-- Two functions which agree outside a finite set, over which they have the same sum, have the
same sum over the whole type; both sums are zero by default if the supports are infinite. -/
theorem finsum_eq_of_eq_off_finset {α M : Type*} [AddCommMonoid M] {f g : α → M} (S : Finset α)
    (h : ∀ x, x ∉ S → f x = g x) (hS : ∑ x ∈ S, f x = ∑ x ∈ S, g x) :
    ∑ᶠ x, f x = ∑ᶠ x, g x := by
  classical
  have hsub : ∀ {f g : α → M}, (∀ x, x ∉ S → f x = g x) →
      Function.support f ⊆ Function.support g ∪ ↑S := by
    intro f g h x hx
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · exact Or.inl (by rwa [Function.mem_support, ← h x hxS])
  by_cases hf : (Function.support f).Finite
  · have hg : (Function.support g).Finite :=
      (hf.union S.finite_toSet).subset (hsub fun x hx => (h x hx).symm)
    have hfT : Function.support f ⊆ ↑(hf.toFinset ∪ hg.toFinset ∪ S) := fun x hx => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl (Or.inl hx)
    have hgT : Function.support g ⊆ ↑(hf.toFinset ∪ hg.toFinset ∪ S) := fun x hx => by
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl (Or.inr hx)
    have hST : S ⊆ hf.toFinset ∪ hg.toFinset ∪ S := Finset.subset_union_right
    rw [finsum_eq_sum_of_support_subset f hfT, finsum_eq_sum_of_support_subset g hgT,
      ← Finset.sum_sdiff hST, ← Finset.sum_sdiff hST, hS]
    congr 1
    exact Finset.sum_congr rfl fun x hx => h x (Finset.mem_sdiff.1 hx).2
  · have hg : ¬ (Function.support g).Finite := fun hg =>
      hf ((hg.union S.finite_toSet).subset (hsub h))
    rw [finsum_of_infinite_support hf, finsum_of_infinite_support hg]

/-! ### The sign of a point as a vertex of two curves -/

/-- The sign of a point as a vertex of two curves depends only on the pairs of parameters at
which the two curves pass through it, up to parameters of the same points of the circles, and on
whether the two marks there are equal: if every such pair at the point `P` of `D` has a
counterpart at the point `P'` of `D'` and conversely, the signs are the same. -/
theorem mixedSign_eq_of_forall_exists {D D' : MarkedDiagram J F n} {i j : Fin n} {P P' : F}
    (h : ∀ s t, D i s = P → D j t = P → ∃ s' t', D' i s' = P' ∧ D' j t' = P' ∧
      (SameParam i j s' t' → SameParam i j s t) ∧
      ((D.IsAhead i s ↔ D.IsAhead j t) → (D'.IsAhead i s' ↔ D'.IsAhead j t')))
    (h' : ∀ s t, D' i s = P' → D' j t = P' → ∃ s' t', D i s' = P ∧ D j t' = P ∧
      (SameParam i j s' t' → SameParam i j s t) ∧
      ((D'.IsAhead i s ↔ D'.IsAhead j t) → (D.IsAhead i s' ↔ D.IsAhead j t'))) :
    D.mixedSign i j P = D'.mixedSign i j P' := by
  classical
  have key : ∀ {D D' : MarkedDiagram J F n} {P P' : F},
      (∀ s t, D i s = P → D j t = P → ∃ s' t', D' i s' = P' ∧ D' j t' = P' ∧
        (SameParam i j s' t' → SameParam i j s t) ∧
        ((D.IsAhead i s ↔ D.IsAhead j t) → (D'.IsAhead i s' ↔ D'.IsAhead j t'))) →
      ((∃ s t, D i s = P ∧ D j t = P ∧ ¬ SameParam i j s t ∧
          (D.IsAhead i s ↔ D.IsAhead j t)) →
        ∃ s t, D' i s = P' ∧ D' j t = P' ∧ ¬ SameParam i j s t ∧
          (D'.IsAhead i s ↔ D'.IsAhead j t)) ∧
      ((∃ s t, D i s = P ∧ D j t = P ∧ ¬ SameParam i j s t) →
        ∃ s t, D' i s = P' ∧ D' j t = P' ∧ ¬ SameParam i j s t) := by
    intro D D' P P' h
    constructor
    · rintro ⟨s, t, hs, ht, hne, hiff⟩
      obtain ⟨s', t', hs', ht', hsp, hm⟩ := h s t hs ht
      exact ⟨s', t', hs', ht', fun hc => hne (hsp hc), hm hiff⟩
    · rintro ⟨s, t, hs, ht, hne⟩
      obtain ⟨s', t', hs', ht', hsp, -⟩ := h s t hs ht
      exact ⟨s', t', hs', ht', fun hc => hne (hsp hc)⟩
  unfold mixedSign
  rw [if_congr ⟨(key h).1, (key h').1⟩ rfl (if_congr ⟨(key h).2, (key h').2⟩ rfl rfl)]

/-- A point through which two curves do not pass at different points of the circles has sign
zero. -/
theorem mixedSign_eq_zero (D : MarkedDiagram J F n) {i j : Fin n} {P : F}
    (h : ∀ s t, D i s = P → D j t = P → SameParam i j s t) : D.mixedSign i j P = 0 := by
  unfold mixedSign
  rw [if_neg, if_neg]
  · rintro ⟨s, t, hs, ht, hne⟩
    exact hne (h s t hs ht)
  · rintro ⟨s, t, hs, ht, hne, -⟩
    exact hne (h s t hs ht)

open Classical in
/-- The sign of a vertex of two curves, read at any parameters at which they pass through it:
`1` if the two marks are equal and `-1` otherwise. -/
theorem mixedSign_of_vertex (D : MarkedDiagram J F n) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) :
    D.mixedSign i j (D i s) = if (D.IsAhead i s ↔ D.IsAhead j t) then 1 else -1 := by
  unfold mixedSign
  by_cases hiff : D.IsAhead i s ↔ D.IsAhead j t
  · rw [if_pos ⟨s, t, rfl, h.symm, hne, hiff⟩, if_pos hiff]
  · rw [if_neg, if_pos ⟨s, t, rfl, h.symm, hne⟩, if_neg hiff]
    rintro ⟨s', t', hs', ht', hne', hiff'⟩
    have h1 : SameParam i i s' s ∨ SameParam i j s' t := by
      rcases D.no_triple hs' h with h1 | h1 | h1
      · exact Or.inl h1
      · exact (hne h1).elim
      · exact Or.inr h1
    have h2 : SameParam j j t' t ∨ SameParam j i t' s := by
      rcases D.no_triple (ht'.trans h) h.symm with h2 | h2 | h2
      · exact Or.inl h2
      · exact (hne h2.symm).elim
      · exact Or.inr h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hiff (by
        rw [← D.isAhead_iff_of_sameParam h1, ← D.isAhead_iff_of_sameParam h2]
        exact hiff')
    · exact hne' (h1.trans h2.symm)
    · exact hne' (h1.trans h2.symm)
    · exact hiff (by
        rw [← D.isAhead_iff_of_sameParam h1, ← D.isAhead_iff_of_sameParam h2]
        exact hiff'.symm)

/-- The sign with which the vertex passed at the parameter `u` of the `k`-th curve and at the
parameter `w` of the `l`-th curve counts among the common vertices of the `i`-th and the `j`-th
curve: `1` or `-1` according to its two marks if `k`, `l` are `i`, `j` in one of the two orders,
and `0` otherwise. -/
noncomputable def pairSign (D : MarkedDiagram J F n) (i j k l : Fin n) (u w : ℝ) : ℤ :=
  open Classical in
  if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then
    if (D.IsAhead k u ↔ D.IsAhead l w) then 1 else -1
  else 0

/-- Vertices whose pairs of marks are related in the same way count with the same sign. -/
theorem pairSign_congr {D D' : MarkedDiagram J F n} {i j k l : Fin n} {u w u' w' : ℝ}
    (h : (D.IsAhead k u ↔ D.IsAhead l w) ↔ (D'.IsAhead k u' ↔ D'.IsAhead l w')) :
    D.pairSign i j k l u w = D'.pairSign i j k l u' w' := by
  classical
  unfold pairSign
  rw [if_congr h rfl rfl]

/-- The sign of a vertex of the diagram as a vertex of two different curves `i` and `j`. -/
theorem mixedSign_eq_pairSign (D : MarkedDiagram J F n) {i j : Fin n} (hij : i ≠ j)
    {k l : Fin n} {u w : ℝ} (h : D k u = D l w) (hne : ¬ SameParam k l u w) :
    D.mixedSign i j (D k u) = D.pairSign i j k l u w := by
  classical
  unfold pairSign
  by_cases h1 : k = i ∧ l = j
  · obtain ⟨rfl, rfl⟩ := h1
    rw [if_pos (Or.inl ⟨rfl, rfl⟩)]
    exact D.mixedSign_of_vertex h hne
  · by_cases h2 : k = j ∧ l = i
    · obtain ⟨rfl, rfl⟩ := h2
      rw [if_pos (Or.inr ⟨rfl, rfl⟩), h, D.mixedSign_of_vertex h.symm fun hs => hne hs.symm]
      exact if_congr Iff.comm rfl rfl
    · rw [if_neg (by tauto)]
      refine D.mixedSign_eq_zero fun s t hs ht => ?_
      exfalso
      have hi : i = k ∨ i = l := by
        rcases D.no_triple hs h with h3 | h3 | h3
        · exact Or.inl h3.1
        · exact (hne h3).elim
        · exact Or.inr h3.1
      have hj : j = k ∨ j = l := by
        rcases D.no_triple ht h with h3 | h3 | h3
        · exact Or.inl h3.1
        · exact (hne h3).elim
        · exact Or.inr h3.1
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact hij (hi.trans hj.symm)
      · exact h1 ⟨hi.symm, hj.symm⟩
      · exact h2 ⟨hj.symm, hi.symm⟩
      · exact hij (hi.trans hj.symm)

/-- Two diagrams which have the same curves and marks at all parameters which one of them maps
outside a set `K` have the same signs at the points outside `K`. -/
theorem mixedSign_eq_of_not_mem {D D' : MarkedDiagram J F n} {K : Set F}
    (hout : ∀ l u, D l u ∉ K → D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u))
    (hout' : ∀ l u, D' l u ∉ K → D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u))
    (i j : Fin n) {P : F} (hP : P ∉ K) : D.mixedSign i j P = D'.mixedSign i j P := by
  refine mixedSign_eq_of_forall_exists (fun s t hs ht => ?_) (fun s t hs ht => ?_)
  · have h1 := hout i s (by rw [hs]; exact hP)
    have h2 := hout j t (by rw [ht]; exact hP)
    exact ⟨s, t, h1.1.trans hs, h2.1.trans ht, id, fun hiff => by rw [h1.2, h2.2]; exact hiff⟩
  · have h1 := hout' i s (by rw [hs]; exact hP)
    have h2 := hout' j t (by rw [ht]; exact hP)
    exact ⟨s, t, h1.1.symm.trans hs, h2.1.symm.trans ht, id, fun hiff => by
      rw [← h1.2, ← h2.2]; exact hiff⟩

/-! ### Opposite corners -/

/-- Replacing marked corners by the opposite corners does not change the sign of a point as a
vertex of two curves. -/
theorem FlipEquivalent.mixedSign_eq {D D' : MarkedDiagram J F n} (h : D.FlipEquivalent D')
    (i j : Fin n) (P : F) : D.mixedSign i j P = D'.mixedSign i j P := by
  refine mixedSign_eq_of_forall_exists
    (fun s t hs ht => ⟨s, t, (h.1 i s).trans hs, (h.1 j t).trans ht, id, fun hiff => ?_⟩)
    (fun s t hs ht => ⟨s, t, (h.1 i s).symm.trans hs, (h.1 j t).symm.trans ht, id,
      fun hiff => ?_⟩)
  · by_cases hsp : SameParam i j s t
    · exact D'.isAhead_iff_of_sameParam hsp
    · rcases h.2 i j s t (hs.trans ht.symm) hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        exact hiff
      · rw [h1, h2]
        exact not_congr hiff
  · by_cases hsp : SameParam i j s t
    · exact D.isAhead_iff_of_sameParam hsp
    · have hst : D i s = D j t := by rw [← h.1 i s, ← h.1 j t, hs, ht]
      rcases h.2 i j s t hst hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]
        exact hiff
      · rw [h1, h2] at hiff
        exact not_iff_not.1 hiff

/-- **Opposite corners.**  Replacing marked corners by the opposite corners does not change the
signed count of the common vertices of two curves. -/
theorem FlipEquivalent.mixedTait_eq {D D' : MarkedDiagram J F n} (h : D.FlipEquivalent D')
    (i j : Fin n) : D.mixedTait i j = D'.mixedTait i j :=
  finsum_congr (h.mixedSign_eq i j)

/-! ### Isotopies -/

/-- An isotopy of the surface which keeps the numbering and the directions of the curves does
not change the signed count of the common vertices of two curves. -/
theorem OrientedIsotopic.mixedTait_eq {D D' : MarkedDiagram J F n} (h : D.OrientedIsotopic D')
    (i j : Fin n) : D.mixedTait i j = D'.mixedTait i j := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, -, -, hψ⟩, hmark⟩ := h
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ (i, t)).symm
  have key : ∀ P, D.mixedSign i j P = D'.mixedSign i j (ψ 1 P) := by
    intro P
    refine mixedSign_eq_of_forall_exists (fun s t hs ht => ?_) (fun s t hs ht => ?_)
    · obtain ⟨s', rfl⟩ := (hφ i).surjective s
      obtain ⟨t', rfl⟩ := (hφ j).surjective t
      exact ⟨s', t', by rw [hD', hs], by rw [hD', ht], (sameParam_reparam_iff hφ).2,
        fun hiff => by rw [hmark, hmark]; exact hiff⟩
    · exact ⟨φ i s, φ j t, (ψ 1).injective ((hD' i s).symm.trans hs),
        (ψ 1).injective ((hD' j t).symm.trans ht), (sameParam_reparam_iff hφ).1,
        fun hiff => by rw [← hmark, ← hmark]; exact hiff⟩
  exact (finsum_congr key).trans (finsum_comp_equiv (ψ 1).toEquiv)

/-! ### The first move -/

/-- A first move does not change the sign of a point as a vertex of two different curves. -/
theorem AddsKink.mixedSign_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i₀ : Fin n} {a b s t : ℝ}
    (h : D.AddsKink D' e i₀ a b s t) {i j : Fin n} (hij : i ≠ j) (P : F) :
    D.mixedSign i j P = D'.mixedSign i j P := by
  obtain ⟨-, hout, hdisc, hdisc', -, -⟩ := h
  by_cases hP : P ∈ disc e
  · rw [mixedSign_eq_zero, mixedSign_eq_zero]
    · intro u w hu hw
      exact absurd (((hdisc' i u).1 (by rw [hu]; exact hP)).1.trans
        ((hdisc' j w).1 (by rw [hw]; exact hP)).1.symm) hij
    · intro u w hu hw
      exact absurd (((hdisc i u).1 (by rw [hu]; exact hP)).1.trans
        ((hdisc j w).1 (by rw [hw]; exact hP)).1.symm) hij
  · exact mixedSign_eq_of_not_mem (K := disc e)
      (fun l u hl => hout l u fun hin => hl ((hdisc l u).2 hin.onArc))
      (fun l u hl => hout l u fun hin => hl ((hdisc' l u).2 hin.onArc)) i j hP

/-- **The first move.**  A first move does not change the signed count of the common vertices
of two different curves. -/
theorem IsMove1.mixedTait_eq {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') {i j : Fin n}
    (hij : i ≠ j) : D.mixedTait i j = D'.mixedTait i j := by
  rcases h with ⟨e, i₀, a, b, s, t, h⟩ | ⟨e, i₀, a, b, s, t, h⟩
  · exact finsum_congr (h.mixedSign_eq hij)
  · exact (finsum_congr (h.mixedSign_eq hij)).symm

/-! ### The second move -/

/-- Pushing one strand over another so that the two new vertices have opposite signs does not
change the signed count of the common vertices of two different curves. -/
theorem AddsBigon.mixedTait_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i₀ j₀ : Fin n} {a b a' b' : ℝ}
    {p q : ℝ × ℝ} (h : D.AddsBigon D' e i₀ j₀ a b a' b' p q) (hs : D'.OppositeSigns i₀ j₀ p q)
    {i j : Fin n} (hij : i ≠ j) : D.mixedTait i j = D'.mixedTait i j := by
  classical
  obtain ⟨-, hout, hdisc, hdisc', -, -, h0, hs1, hs2, hpq, hne, hOp, hOq⟩ := h
  obtain ⟨p1, p2, ep⟩ : p ∈ D'.arcMeet i₀ a b j₀ a' b' := by
    rw [hpq]
    exact Set.mem_insert p {q}
  obtain ⟨q1, q2, eq'⟩ : q ∈ D'.arcMeet i₀ a b j₀ a' b' := by
    rw [hpq]
    exact Set.mem_insert_of_mem p rfl
  have per : ∀ (X : MarkedDiagram J F n) (l : Fin n) (u : ℝ) (m : ℤ),
      X l (u + m * (2 * Real.pi)) = X l u := fun X l u m => (X.periodic l).int_mul m u
  -- the diagram without the bigon has no vertex of two different curves in the disc
  have hD0 : ∀ P ∈ disc e, D.mixedSign i j P = 0 := by
    intro P hP
    refine D.mixedSign_eq_zero fun u w hu hw => ?_
    exfalso
    rcases (hdisc i u).1 (by rw [hu]; exact hP) with ⟨r1, m, hm⟩ | ⟨r1, m, hm⟩ <;>
      rcases (hdisc j w).1 (by rw [hw]; exact hP) with ⟨r2, m', hm'⟩ | ⟨r2, m', hm'⟩
    · exact hij (r1.trans r2.symm)
    · subst r1 r2
      have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D.arcMeet i a b j a' b' :=
        ⟨hm, hm', by rw [per, per, hu, hw]⟩
      rw [h0] at this
      exact this
    · subst r1 r2
      have : (w + m' * (2 * Real.pi), u + m * (2 * Real.pi)) ∈ D.arcMeet j a b i a' b' :=
        ⟨hm', hm, by rw [per, per, hu, hw]⟩
      rw [h0] at this
      exact this
    · exact hij (r1.trans r2.symm)
  -- in the other diagram such a vertex is one of the two new vertices
  have hD1 : ∀ P ∈ disc e, P ≠ D' i₀ p.1 → P ≠ D' i₀ q.1 → D'.mixedSign i j P = 0 := by
    intro P hP hPp hPq
    refine D'.mixedSign_eq_zero fun u w hu hw => ?_
    exfalso
    rcases (hdisc' i u).1 (by rw [hu]; exact hP) with ⟨r1, m, hm⟩ | ⟨r1, m, hm⟩ <;>
      rcases (hdisc' j w).1 (by rw [hw]; exact hP) with ⟨r2, m', hm'⟩ | ⟨r2, m', hm'⟩
    · exact hij (r1.trans r2.symm)
    · subst r1 r2
      have : (u + m * (2 * Real.pi), w + m' * (2 * Real.pi)) ∈ D'.arcMeet i a b j a' b' :=
        ⟨hm, hm', by rw [per, per, hu, hw]⟩
      rw [hpq] at this
      rcases this with h3 | h3
      · exact hPp (by rw [← h3, per, hu])
      · exact hPq (by rw [← h3, per, hu])
    · subst r1 r2
      have : (w + m' * (2 * Real.pi), u + m * (2 * Real.pi)) ∈ D'.arcMeet j a b i a' b' :=
        ⟨hm', hm, by rw [per, per, hu, hw]⟩
      rw [hpq] at this
      rcases this with h3 | h3
      · exact hPp (by rw [← h3, per, hw])
      · exact hPq (by rw [← h3, per, hw])
    · exact hij (r1.trans r2.symm)
  have hpd : D' i₀ p.1 ∈ disc e := (hdisc' i₀ p.1).2 (Or.inl ⟨rfl, 0, by simpa using p1⟩)
  have hqd : D' i₀ q.1 ∈ disc e := (hdisc' i₀ q.1).2 (Or.inl ⟨rfl, 0, by simpa using q1⟩)
  have hPQ : D' i₀ p.1 ≠ D' i₀ q.1 := by
    intro hc
    have e1 : p.1 = q.1 := by
      by_contra hne1
      have : (p.1, q.1) ∈ D'.arcSelfMeet i₀ a b := ⟨p1, q1, hne1, hc⟩
      rw [hs1] at this
      exact this
    have e2 : p.2 = q.2 := by
      by_contra hne2
      have : (p.2, q.2) ∈ D'.arcSelfMeet j₀ a' b' := ⟨p2, q2, hne2, by rw [← ep, ← eq', hc]⟩
      rw [hs2] at this
      exact this
    exact hne (Prod.ext e1 e2)
  unfold mixedTait
  refine finsum_eq_of_eq_off_finset {D' i₀ p.1, D' i₀ q.1} (fun P hP => ?_) ?_
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hP
    by_cases hPd : P ∈ disc e
    · rw [hD0 P hPd, hD1 P hPd hP.1 hP.2]
    · exact mixedSign_eq_of_not_mem (K := disc e)
        (fun l u hl => hout l u (fun hin => hl ((hdisc l u).2 (Or.inl hin.onArc)))
          fun hin => hl ((hdisc l u).2 (Or.inr hin.onArc)))
        (fun l u hl => hout l u (fun hin => hl ((hdisc' l u).2 (Or.inl hin.onArc)))
          fun hin => hl ((hdisc' l u).2 (Or.inr hin.onArc))) i j hPd
  · rw [Finset.sum_pair hPQ, Finset.sum_pair hPQ, hD0 _ hpd, hD0 _ hqd,
      D'.mixedSign_eq_pairSign hij ep hOp.not_sameParam,
      D'.mixedSign_eq_pairSign hij eq' hOq.not_sameParam]
    unfold pairSign
    by_cases hc : (i₀ = i ∧ j₀ = j) ∨ (i₀ = j ∧ j₀ = i)
    · rw [if_pos hc, if_pos hc]
      by_cases hA : D'.IsAhead i₀ p.1 ↔ D'.IsAhead j₀ p.2
      · rw [if_pos hA, if_neg (hs.1 hA)]
        norm_num
      · rw [if_neg hA, if_pos (not_not.1 fun hB => hA (hs.2 hB))]
        norm_num
    · rw [if_neg hc, if_neg hc]

/-- **The second move.**  A second move whose two vertices have opposite signs does not change
the signed count of the common vertices of two different curves. -/
theorem IsSignedMove2.mixedTait_eq {D D' : MarkedDiagram J F n} (h : D.IsSignedMove2 D')
    {i j : Fin n} (hij : i ≠ j) : D.mixedTait i j = D'.mixedTait i j := by
  rcases h with ⟨e, i₀, j₀, a, b, a', b', p, q, h, hs⟩ | ⟨e, i₀, j₀, a, b, a', b', p, q, h, hs⟩
  · exact h.mixedTait_eq hs hij
  · exact (h.mixedTait_eq hs hij).symm

/-! ### The third move -/

/-- A point of the disc of a triangle other than its three vertices is not a common vertex of
two different curves. -/
theorem IsTriangle.mixedSign_eq_zero {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i₀ j₀ k₀ : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (hT : D.IsTriangle e i₀ j₀ k₀ a b a' b' a'' b'' x y z) {i j : Fin n} (hij : i ≠ j) {P : F}
    (hP : P ∈ disc e) (h1 : P ≠ D i₀ x.1) (h2 : P ≠ D i₀ y.1) (h3 : P ≠ D j₀ z.1) :
    D.mixedSign i j P = 0 := by
  refine D.mixedSign_eq_zero fun u w hu hw => ?_
  exfalso
  rcases hT.eq_of_vertex (hu.trans hw.symm) (fun hs => hij hs.1) (by rw [hu]; exact hP) with
    h | h | h
  · exact h1 (hu.symm.trans h)
  · exact h2 (hu.symm.trans h)
  · exact h3 (hu.symm.trans h)

/-- The three vertices of a triangle are three different points, and the sum of their signs as
vertices of two different curves `i` and `j` is the sum of the signs with which they count for
`i` and `j`. -/
theorem IsTriangle.sum_mixedSign [DecidableEq F] {D : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i₀ j₀ k₀ : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (hT : D.IsTriangle e i₀ j₀ k₀ a b a' b' a'' b'' x y z) {i j : Fin n} (hij : i ≠ j) :
    ∑ P ∈ ({D i₀ x.1, D i₀ y.1, D j₀ z.1} : Finset F), D.mixedSign i j P =
      D.pairSign i j i₀ j₀ x.1 x.2 + D.pairSign i j i₀ k₀ y.1 y.2 +
        D.pairSign i j j₀ k₀ z.1 z.2 := by
  obtain ⟨-, s1, s2, s3, mx, my, mz, ox, oy, oz⟩ := hT
  obtain ⟨x1, x2, ex⟩ : x ∈ D.arcMeet i₀ a b j₀ a' b' := mx ▸ Set.mem_singleton x
  obtain ⟨y1, y2, ey⟩ : y ∈ D.arcMeet i₀ a b k₀ a'' b'' := my ▸ Set.mem_singleton y
  obtain ⟨z1, z2, ez⟩ : z ∈ D.arcMeet j₀ a' b' k₀ a'' b'' := mz ▸ Set.mem_singleton z
  have nx := ox.not_sameParam
  have ny := oy.not_sameParam
  have nz := oz.not_sameParam
  -- parameters of one arc with the same image are equal
  have inj : ∀ (c : Fin n) (α β : ℝ), D.arcSelfMeet c α β = ∅ → ∀ u w, u ∈ Set.Icc α β →
      w ∈ Set.Icc α β → D c u = D c w → u = w := by
    intro c α β h0 u w hu hw huw
    by_contra hne
    have : (u, w) ∈ D.arcSelfMeet c α β := ⟨hu, hw, hne, huw⟩
    rw [h0] at this
    exact this
  have hxy : D i₀ x.1 ≠ D i₀ y.1 := by
    intro hc
    have e1 : x.1 = y.1 := inj i₀ a b s1 _ _ x1 y1 hc
    have e2 : D j₀ x.2 = D k₀ y.2 := by rw [← ex, ← ey, hc]
    have e3 : ((x.2, y.2) : ℝ × ℝ) = z := by
      have : (x.2, y.2) ∈ D.arcMeet j₀ a' b' k₀ a'' b'' := ⟨x2, y2, e2⟩
      rw [mz] at this
      exact this
    rcases D.no_triple ex e2 with h | h | h
    · exact nx h
    · exact nz (by rw [← e3]; exact h)
    · exact ny (by rw [← e1]; exact h)
  have hxz : D i₀ x.1 ≠ D j₀ z.1 := by
    intro hc
    have e1 : x.2 = z.1 := inj j₀ a' b' s2 _ _ x2 z1 (by rw [← ex, hc])
    have e2 : D i₀ x.1 = D k₀ z.2 := by rw [hc, ez]
    have e3 : ((x.1, z.2) : ℝ × ℝ) = y := by
      have : (x.1, z.2) ∈ D.arcMeet i₀ a b k₀ a'' b'' := ⟨x1, z2, e2⟩
      rw [my] at this
      exact this
    rcases D.no_triple ex (ex.symm.trans e2) with h | h | h
    · exact nx h
    · exact nz (by rw [← e1]; exact h)
    · exact ny (by rw [← e3]; exact h)
  have hyz : D i₀ y.1 ≠ D j₀ z.1 := by
    intro hc
    have e1 : y.2 = z.2 := inj k₀ a'' b'' s3 _ _ y2 z2 (by rw [← ey, hc, ez])
    have e3 : ((y.1, z.1) : ℝ × ℝ) = x := by
      have : (y.1, z.1) ∈ D.arcMeet i₀ a b j₀ a' b' := ⟨y1, z1, hc⟩
      rw [mx] at this
      exact this
    rcases D.no_triple hc (hc.symm.trans ey) with h | h | h
    · exact nx (by rw [← e3]; exact h)
    · exact nz (by rw [← e1]; exact h)
    · exact ny h
  rw [Finset.sum_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => h.elim hxy hxz), Finset.sum_pair hyz,
    D.mixedSign_eq_pairSign hij ex nx, D.mixedSign_eq_pairSign hij ey ny,
    D.mixedSign_eq_pairSign hij ez nz, add_assoc]

/-- **The third move.**  A third move which keeps the signs of the three vertices does not
change the signed count of the common vertices of two different curves. -/
theorem IsSignedMove3.mixedTait_eq {D D' : MarkedDiagram J F n} (h : D.IsSignedMove3 D')
    {i j : Fin n} (hij : i ≠ j) : D.mixedTait i j = D'.mixedTait i j := by
  classical
  obtain ⟨e, i₀, j₀, k₀, a, b, a', b', a'', b'', x, y, z, x', y', z', -, hout, hT, hT', -, -, -,
    sx, sy, sz⟩ := h
  -- the vertices of the two triangles lie in the disc
  have hmem : ∀ {X : MarkedDiagram J F n} {x y z : ℝ × ℝ},
      X.IsTriangle e i₀ j₀ k₀ a b a' b' a'' b'' x y z →
      ∀ P ∈ ({X i₀ x.1, X i₀ y.1, X j₀ z.1} : Finset F), P ∈ disc e := by
    intro X x y z hX P hP
    obtain ⟨hd, -, -, -, mx, my, mz, -⟩ := hX
    obtain ⟨x1, -, -⟩ : x ∈ X.arcMeet i₀ a b j₀ a' b' := mx ▸ Set.mem_singleton x
    obtain ⟨y1, -, -⟩ : y ∈ X.arcMeet i₀ a b k₀ a'' b'' := my ▸ Set.mem_singleton y
    obtain ⟨z1, -, -⟩ : z ∈ X.arcMeet j₀ a' b' k₀ a'' b'' := mz ▸ Set.mem_singleton z
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact (hd i₀ x.1).2 (Or.inl ⟨rfl, 0, by simpa using x1⟩)
    · exact (hd i₀ y.1).2 (Or.inl ⟨rfl, 0, by simpa using y1⟩)
    · exact (hd j₀ z.1).2 (Or.inr (Or.inl ⟨rfl, 0, by simpa using z1⟩))
  have hzero : ∀ {X : MarkedDiagram J F n} {x y z : ℝ × ℝ},
      X.IsTriangle e i₀ j₀ k₀ a b a' b' a'' b'' x y z → ∀ P ∈ disc e,
      P ∉ ({X i₀ x.1, X i₀ y.1, X j₀ z.1} : Finset F) → X.mixedSign i j P = 0 := by
    intro X x y z hX P hP hPS
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hPS
    exact hX.mixedSign_eq_zero hij hP hPS.1 hPS.2.1 hPS.2.2
  have hunion : ∀ P ∈ ({D i₀ x.1, D i₀ y.1, D j₀ z.1} : Finset F) ∪
      {D' i₀ x'.1, D' i₀ y'.1, D' j₀ z'.1}, P ∈ disc e := fun P hP =>
    (Finset.mem_union.1 hP).elim (hmem hT P) (hmem hT' P)
  unfold mixedTait
  refine finsum_eq_of_eq_off_finset
    ({D i₀ x.1, D i₀ y.1, D j₀ z.1} ∪ {D' i₀ x'.1, D' i₀ y'.1, D' j₀ z'.1})
    (fun P hP => ?_) ?_
  · rw [Finset.mem_union, not_or] at hP
    by_cases hPd : P ∈ disc e
    · rw [hzero hT P hPd hP.1, hzero hT' P hPd hP.2]
    · exact mixedSign_eq_of_not_mem (K := disc e)
        (fun l u hl => hout l u
          (fun hin => hl ((hT.1 l u).2 (Or.inl hin.onArc)))
          (fun hin => hl ((hT.1 l u).2 (Or.inr (Or.inl hin.onArc))))
          fun hin => hl ((hT.1 l u).2 (Or.inr (Or.inr hin.onArc))))
        (fun l u hl => hout l u
          (fun hin => hl ((hT'.1 l u).2 (Or.inl hin.onArc)))
          (fun hin => hl ((hT'.1 l u).2 (Or.inr (Or.inl hin.onArc))))
          fun hin => hl ((hT'.1 l u).2 (Or.inr (Or.inr hin.onArc)))) i j hPd
  · rw [← Finset.sum_subset Finset.subset_union_left fun P hP hPS =>
        hzero hT P (hunion P hP) hPS,
      ← Finset.sum_subset Finset.subset_union_right fun P hP hPS =>
        hzero hT' P (hunion P hP) hPS,
      hT.sum_mixedSign hij, hT'.sum_mixedSign hij, pairSign_congr sx, pairSign_congr sy,
      pairSign_congr sz]

/-! ### Chains of moves -/

/-- **Mixed Tait numbers along a chain of moves.**  A chain of isotopies which keep the
numbering and the directions of the curves, first moves, second moves whose two vertices have
opposite signs and third moves which keep the signs of the three vertices does not change the
signed count of the common vertices of two different curves. -/
theorem MoveChain.mixedTait_eq {D D' : MarkedDiagram J F n} (h : D.MoveChain D') {i j : Fin n}
    (hij : i ≠ j) : D.mixedTait i j = D'.mixedTait i j := by
  induction h with
  | refl => rfl
  | isotopy _ hiso ih => exact ih.trans (hiso.mixedTait_eq i j)
  | move1 _ hm ih => exact ih.trans (hm.mixedTait_eq hij)
  | move2 _ hm ih => exact ih.trans (hm.mixedTait_eq hij)
  | move3 _ hm ih => exact ih.trans (hm.mixedTait_eq hij)

end MarkedDiagram

end Diagram
