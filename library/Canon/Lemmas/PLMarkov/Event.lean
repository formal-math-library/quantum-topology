/-
Markov's theorem for polygonal links: the events of a slide.
-/
import Canon.Lemmas.PLMarkov.Slide

/-!
# The events of a slide

One vertex of a polygonal link slides along a segment between its two neighbours.  The class of
the link with respect to a Markov relation can change only at the parameters at which one of the
two edges at the sliding vertex lies in a plane through the axis.  This file shows that it does
not change there either, from a short list of facts about classes (`PolyLink.ClassCalculus`).

* `PolyLink.ClassCalculus E`: two resolutions of a link are related, resolutions exist,
  subdivisions of positive edges and triangle moves of a positive edge into a positive and a
  negative edge keep the class, and the class is continuous in families.
* `ClassCalculus.sameClass_of_family`: the class is constant along a family of embedded links in
  general position over a connected set of parameters.
* `ClassCalculus.sameClass_insert`: the three kinds of triangle moves that keep the class.
* `sameClass_of_radial_fst`, `sameClass_of_radial_snd`, `sameClass_of_through_fst`,
  `sameClass_of_through_snd`: the class on the two sides of an event.
* `exists_forall_sameClass_of_slide`: the class is locally constant along a slide.
-/

open Set Filter Topology

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-! ### Auxiliary lemmas -/

/-- A convex combination of positive numbers is positive. -/
theorem convex_pos {a c u : ℝ} (ha : 0 < a) (hc : 0 < c) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < (1 - u) * a + u * c := by
  rcases le_or_gt u (1 / 2) with h | h
  · nlinarith [mul_nonneg hu.1 hc.le, hu.1]
  · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) ha.le, hu.2]

/-- The entries of a constant list are continuous. -/
theorem continuous_getD_const (l : List R3) (k : ℕ) :
    Continuous fun _ : ℝ => l.getD k 0 :=
  continuous_const

/-- The entries of a list remain continuous when a continuous entry is put in front. -/
theorem continuous_getD_cons {c : ℝ → R3} (hc : Continuous c) {L : ℝ → List R3}
    (hL : ∀ k, Continuous fun s => (L s).getD k 0) (k : ℕ) :
    Continuous fun s => (c s :: L s).getD k 0 := by
  cases k with
  | zero => simpa using hc
  | succ k => simpa using hL k

/-! ### The calculus of classes -/

/-- The facts about the classes of links with respect to a relation `E` that the analysis of a
slide uses: two resolutions of a link are related; resolutions exist; subdividing a positive edge
and a triangle move that replaces a positive edge by a positive and a negative edge do not change
the class; and the class is continuous in families of links with fixed numbers of vertices. -/
structure ClassCalculus (E : PolyLink n → PolyLink n → Prop) : Prop where
  /-- Two resolutions of a link are related. -/
  rel : ∀ {Q R R' : PolyLink n}, Q.Embedded → Q.AxisGeneric → Q.Resolves R → Q.Resolves R' →
    E R R'
  /-- Resolutions exist. -/
  exists_resolves : ∀ {Q : PolyLink n}, Q.Embedded → Q.AxisGeneric → ∃ R, Q.Resolves R
  /-- Subdividing a positive edge does not change the class. -/
  subdiv : ∀ {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}, Q.Embedded →
    Q.AxisGeneric → (Q i).IsRotated (A :: B :: l) → 0 < cross2 A B → C ∈ openSegment ℝ A B →
    SameClass E Q (Function.update Q i (A :: C :: B :: l))
  /-- A triangle move that replaces a positive edge by a positive and a negative edge does not
  change the class. -/
  triMove : ∀ {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}, Q.Embedded →
    Q.AxisGeneric → (Q i).IsRotated (A :: B :: l) → 0 < cross2 A B →
    (∀ t : ℝ, C ≠ A + t • (B - A)) →
    (∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B) → cross2 A C * cross2 C B < 0 →
    SameClass E Q (Function.update Q i (A :: C :: B :: l))
  /-- The class is continuous along a family of links in which one component has a vertex list of
  fixed length with continuous entries. -/
  eventually : ∀ (Q : PolyLink n) (i : Fin n) (L : ℝ → List R3),
    (∀ s s', (L s).length = (L s').length) → (∀ k, Continuous fun s => (L s).getD k 0) →
    ∀ (s₀ : ℝ) (R₀ : PolyLink n), Embedded (Function.update Q i (L s₀)) →
    Class E (Function.update Q i (L s₀)) R₀ → ∀ᶠ s in 𝓝 s₀, Class E (Function.update Q i (L s)) R₀

namespace ClassCalculus

variable (H : ClassCalculus E) (hE : MarkovRel E)

include H hE

/-- A sawtooth step does not change the class. -/
theorem sameClass_sawStep {Q Q' : PolyLink n} (hQ : Q.Embedded) (hg : Q.AxisGeneric)
    (h : Q.SawStep Q') : SameClass E Q Q' := by
  intro R₀
  constructor
  · rintro ⟨R, hR, hER⟩
    obtain ⟨R', hR'⟩ := H.exists_resolves (h.embedded hQ) (h.axisGeneric hQ hg)
    have hR'' : Q.Resolves R' := ⟨Relation.ReflTransGen.head h hR'.1, hR'.2⟩
    exact ⟨R', hR', hE.trans (H.rel hQ hg hR'' hR) hER⟩
  · rintro ⟨R, hR, hER⟩
    exact ⟨R, ⟨Relation.ReflTransGen.head h hR.1, hR.2⟩, hER⟩

/-- **Constancy of the class in families.**  Along a family of embedded links in general position
with respect to the axis, over a connected set of parameters, the class is constant. -/
theorem sameClass_of_family {Q : PolyLink n} {i : Fin n} {L : ℝ → List R3}
    (hlen : ∀ s s', (L s).length = (L s').length)
    (hcont : ∀ k, Continuous fun s => (L s).getD k 0) {I : Set ℝ} (hI : IsPreconnected I)
    (hemb : ∀ s ∈ I, Embedded (Function.update Q i (L s)))
    (hgen : ∀ s ∈ I, AxisGeneric (Function.update Q i (L s))) {s s' : ℝ} (hs : s ∈ I)
    (hs' : s' ∈ I) : SameClass E (Function.update Q i (L s)) (Function.update Q i (L s')) := by
  set F : ℝ → PolyLink n := fun s => Function.update Q i (L s) with hF
  have key : ∀ R₀ : PolyLink n, ∀ s ∈ I, ∀ s' ∈ I, Class E (F s) R₀ → Class E (F s') R₀ := by
    intro R₀ s hs s' hs' hc
    by_contra hc'
    let u : Set ℝ := {t | ∀ᶠ τ in 𝓝 t, τ ∈ I → Class E (F τ) R₀}
    let v : Set ℝ := {t | ∀ᶠ τ in 𝓝 t, τ ∈ I → ¬ Class E (F τ) R₀}
    have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
    have hv : IsOpen v := isOpen_setOfPred_eventually_nhds
    have h1 : ∀ t ∈ I, Class E (F t) R₀ → t ∈ u := fun t ht h =>
      (H.eventually Q i L hlen hcont t R₀ (hemb t ht) h).mono fun τ hτ _ => hτ
    have h2 : ∀ t ∈ I, ¬ Class E (F t) R₀ → t ∈ v := by
      intro t ht h
      obtain ⟨R, hR⟩ := H.exists_resolves (hemb t ht) (hgen t ht)
      have hcR : Class E (F t) R := ⟨R, hR, hE.refl (hR.embedded (hemb t ht)) hR.2⟩
      refine (H.eventually Q i L hlen hcont t R (hemb t ht) hcR).mono fun τ hτ hτI hτ' => h ?_
      obtain ⟨R₁, hR₁, hE₁⟩ := hτ
      obtain ⟨R₂, hR₂, hE₂⟩ := hτ'
      exact ⟨R, hR, hE.trans (hE.symm hE₁)
        (hE.trans (H.rel (hemb τ hτI) (hgen τ hτI) hR₁ hR₂) hE₂)⟩
    have huv : I ⊆ u ∪ v := fun t ht => by
      by_cases h : Class E (F t) R₀
      · exact Or.inl (h1 t ht h)
      · exact Or.inr (h2 t ht h)
    obtain ⟨t, ht, htu, htv⟩ := hI u v hu hv huv ⟨s, hs, h1 s hs hc⟩ ⟨s', hs', h2 s' hs' hc'⟩
    exact htv.self_of_nhds ht (htu.self_of_nhds ht)
  exact fun R₀ => ⟨key R₀ s hs s' hs', key R₀ s' hs' s hs⟩

/-- **A triangle move with three positive edges does not change the class.** -/
theorem sameClass_triMove_pos {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}
    (hQ : Q.Embedded) (hg : Q.AxisGeneric) (hrot : (Q i).IsRotated (A :: B :: l))
    (hpos : 0 < cross2 A B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B)
    (hAC : 0 < cross2 A C) (hCB : 0 < cross2 C B) :
    SameClass E Q (Function.update Q i (A :: C :: B :: l)) := by
  set M : R3 := A + (1 / 2 : ℝ) • (B - A) with hMdef
  have hM : M ∈ openSegment ℝ A B :=
    mem_openSegment_iff.2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩
  have hAM : 0 < cross2 A M := by
    rw [hMdef, cross2_line_right]
    linarith
  have hMB : 0 < cross2 M B := by
    rw [hMdef, cross2_line_left]
    linarith
  have h1 := H.subdiv hQ hg hrot hpos hM
  have h2 := H.sameClass_of_family hE (Q := Q) (i := i)
    (L := fun u => A :: AffineMap.lineMap M C u :: B :: l) (fun _ _ => rfl)
    (continuous_getD_cons continuous_const
      (continuous_getD_cons AffineMap.lineMap_continuous (continuous_getD_const (B :: l))))
    isPreconnected_Icc (fun u hu => hQ.insert_lineMap hrot hC hfree hM hu)
    (fun u hu e he => by
      rcases (mem_edges_insert hQ hrot _).1 he with rfl | rfl | ⟨he', -⟩
      · rw [cross2_lineMap_snd]
        exact (convex_pos hAM hAC hu).ne'
      · rw [cross2_lineMap_fst]
        exact (convex_pos hMB hCB hu).ne'
      · exact hg e he')
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h2
  exact h1.trans h2

/-- A tooth does not change the class. -/
theorem sameClass_tooth {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}
    (hQ : Q.Embedded) (hg : Q.AxisGeneric) (hrot : (Q i).IsRotated (A :: B :: l))
    (hAB : cross2 A B < 0) (hAC : 0 < cross2 A C) (hCB : 0 < cross2 C B)
    (hfree : ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B) :
    SameClass E Q (Function.update Q i (A :: C :: B :: l)) := by
  refine H.sameClass_sawStep hE hQ hg ⟨i, A, B, l, [], C, hrot, hAB, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · simpa [sawTeeth] using ⟨hAC, hCB⟩
  · simpa [sawTeeth] using hfree
  · simp [sawTeeth]
  · simp [sawInner]

/-- **Good triangle moves.**  A triangle move does not change the class when it replaces a
positive edge by two positive edges, or a positive edge by a positive and a negative edge, or a
negative edge by two positive edges. -/
theorem sameClass_insert {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}
    (hQ : Q.Embedded) (hg : Q.AxisGeneric) (hrot : (Q i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B)
    (hmove : (0 < cross2 A B ∧ 0 < cross2 A C ∧ 0 < cross2 C B) ∨
      (0 < cross2 A B ∧ cross2 A C * cross2 C B < 0) ∨
      (cross2 A B < 0 ∧ 0 < cross2 A C ∧ 0 < cross2 C B)) :
    SameClass E Q (Function.update Q i (A :: C :: B :: l)) := by
  rcases hmove with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · exact H.sameClass_triMove_pos hE hQ hg hrot h1 hC hfree h2 h3
  · exact H.triMove hQ hg hrot h1 hC hfree h2
  · exact H.sameClass_tooth hE hQ hg hrot h1 h2 h3 hfree

end ClassCalculus

/-! ### The events of a slide -/

/-- The edges of a link one of whose components has the vertex list `A :: X :: Y :: B :: l`. -/
theorem mem_edges_update_cons₄ (Q : PolyLink n) (i : Fin n) (A X Y B : R3) (l : List R3)
    {e : R3 × R3} :
    e ∈ edges (Function.update Q i (A :: X :: Y :: B :: l)) ↔
      e = (A, X) ∨ e = (X, Y) ∨ e = (Y, B) ∨ e ∈ (B :: l).zip (l ++ [A]) ∨
        ∃ j, j ≠ i ∧ e ∈ edgeList (Q j) := by
  have hlist : edgeList (A :: X :: Y :: B :: l) =
      (A, X) :: (X, Y) :: (Y, B) :: (B :: l).zip (l ++ [A]) := by
    rw [edgeList_cons_cons_cons]
    rfl
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, hlist] at hj
      rcases List.mem_cons.1 hj with h | hj
      · exact Or.inl h
      rcases List.mem_cons.1 hj with h | hj
      · exact Or.inr (Or.inl h)
      rcases List.mem_cons.1 hj with h | hj
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hj)))
    · rw [Function.update_of_ne hji] at hj
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hji, hj⟩)))
  · rintro (rfl | rfl | rfl | h | ⟨j, hji, hj⟩)
    · exact ⟨i, by rw [Function.update_self, hlist]; simp⟩
    · exact ⟨i, by rw [Function.update_self, hlist]; simp⟩
    · exact ⟨i, by rw [Function.update_self, hlist]; simp⟩
    · refine ⟨i, ?_⟩
      rw [Function.update_self, hlist]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    · exact ⟨j, by rwa [Function.update_of_ne hji]⟩

section Events

open AffineMap (lineMap)

variable {Q : PolyLink n} {i : Fin n} {A V V' B : R3} {l : List R3}

variable (H : ClassCalculus E) (hE : MarkovRel E)
  (hemb : ∀ τ ∈ Icc (0 : ℝ) 1,
    Embedded (Function.update Q i (A :: lineMap V V' τ :: B :: l)))
  (hvol : Config.vol A V V' B ≠ 0)
  (hrest : ∀ e ∈ (B :: l).zip (l ++ [A]), cross2 e.1 e.2 ≠ 0)
  (hrest' : ∀ j, j ≠ i → ∀ e ∈ edgeList (Q j), cross2 e.1 e.2 ≠ 0)

include H hE hemb hvol

/-- Putting a second position of the sliding vertex in front of the first is a good triangle
move of the link at the first position, if the signs of the edges allow it. -/
theorem sameClass_insert_fst {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p ≠ q) (hgen : AxisGeneric (Function.update Q i (A :: lineMap V V' q :: B :: l)))
    (hmove : (0 < cross2 A (lineMap V V' q) ∧ 0 < cross2 A (lineMap V V' p) ∧
        0 < cross2 (lineMap V V' p) (lineMap V V' q)) ∨
      (0 < cross2 A (lineMap V V' q) ∧
        cross2 A (lineMap V V' p) * cross2 (lineMap V V' p) (lineMap V V' q) < 0) ∨
      (cross2 A (lineMap V V' q) < 0 ∧ 0 < cross2 A (lineMap V V' p) ∧
        0 < cross2 (lineMap V V' p) (lineMap V V' q))) :
    SameClass E (Function.update Q i (A :: lineMap V V' q :: B :: l))
      (Function.update Q i (A :: lineMap V V' p :: lineMap V V' q :: B :: l)) := by
  have h := H.sameClass_insert hE (hemb q hq) hgen (i := i) (A := A) (B := lineMap V V' q)
    (C := lineMap V V' p)
    (l := B :: l) (by rw [Function.update_self]) (slide_ne_line_fst hvol (Ne.symm hpq))
    (fun x hx hxc => slide_free_fst hemb hvol hq hp (Ne.symm hpq) hx hxc) hmove
  rwa [Function.update_idem] at h

/-- Putting a second position of the sliding vertex behind the first is a good triangle move of
the link at the first position, if the signs of the edges allow it. -/
theorem sameClass_insert_snd {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hpq : p ≠ q) (hgen : AxisGeneric (Function.update Q i (A :: lineMap V V' p :: B :: l)))
    (hmove : (0 < cross2 (lineMap V V' p) B ∧ 0 < cross2 (lineMap V V' p) (lineMap V V' q) ∧
        0 < cross2 (lineMap V V' q) B) ∨
      (0 < cross2 (lineMap V V' p) B ∧
        cross2 (lineMap V V' p) (lineMap V V' q) * cross2 (lineMap V V' q) B < 0) ∨
      (cross2 (lineMap V V' p) B < 0 ∧ 0 < cross2 (lineMap V V' p) (lineMap V V' q) ∧
        0 < cross2 (lineMap V V' q) B)) :
    SameClass E (Function.update Q i (A :: lineMap V V' p :: B :: l))
      (Function.update Q i (A :: lineMap V V' p :: lineMap V V' q :: B :: l)) := by
  have hrot : ((Function.update Q i (A :: lineMap V V' p :: B :: l)) i).IsRotated
      (lineMap V V' p :: B :: (l ++ [A])) := by
    rw [Function.update_self]
    exact List.isRotated_append (l := [A]) (l' := lineMap V V' p :: B :: l)
  have h := H.sameClass_insert hE (hemb p hp) hgen hrot (C := lineMap V V' q)
    (slide_ne_line_snd hvol hpq)
    (fun x hx hxc => slide_free_snd hemb hvol hp hq hpq hx hxc) hmove
  rw [Function.update_idem] at h
  have hrot' : Rot (Function.update Q i (lineMap V V' p :: lineMap V V' q :: B :: (l ++ [A])))
      (Function.update Q i (A :: lineMap V V' p :: lineMap V V' q :: B :: l)) :=
    rot_update Q i
      (List.isRotated_append (l := lineMap V V' p :: lineMap V V' q :: B :: l) (l' := [A]))
  exact h.trans (hrot'.sameClass hE
    (hrot'.symm.embedded (embedded_update_lineMap_lineMap hemb hvol hp hq hpq)))

omit H hE hemb hvol in
/-- A parameter between two parameters of the unit interval lies in the unit interval. -/
theorem lineMap_mem_Icc {p q u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : lineMap p q u ∈ Icc (0 : ℝ) 1 := by
  rw [AffineMap.lineMap_apply_ring']
  constructor
  · nlinarith [hu.1, hu.2, hp.1, hq.1]
  · nlinarith [hu.1, hu.2, hp.2, hq.2]

include hrest hrest'

/-- **Radial event of the first edge.**  Between two parameters `p`, `q` of a slide the first
edge at the sliding vertex turns from negative to positive, the segment between the two positions
is positive, and the second edge is positive at both parameters.  Then the links at `p` and `q`
have the same class. -/
theorem sameClass_of_radial_fst {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hς : 0 < cross2 (lineMap V V' p) (lineMap V V' q)) (hAp : cross2 A (lineMap V V' p) < 0)
    (hAq : 0 < cross2 A (lineMap V V' q))
    (hBp : 0 < cross2 (lineMap V V' p) B) (hBq : 0 < cross2 (lineMap V V' q) B) :
    SameClass E (Function.update Q i (A :: lineMap V V' p :: B :: l))
      (Function.update Q i (A :: lineMap V V' q :: B :: l)) := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [cross2_self] at hς
    exact lt_irrefl _ hς
  have hgp : AxisGeneric (Function.update Q i (A :: lineMap V V' p :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hAp.ne, hBp.ne', hrest, hrest'⟩
  have hgq : AxisGeneric (Function.update Q i (A :: lineMap V V' q :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hAq.ne', hBq.ne', hrest, hrest'⟩
  have h1 := sameClass_insert_fst H hE hemb hvol hp hq hpq hgq
    (Or.inr (Or.inl ⟨hAq, mul_neg_of_neg_of_pos hAp hς⟩))
  have h2 := sameClass_insert_snd H hE hemb hvol hp hq hpq hgp (Or.inl ⟨hBp, hς, hBq⟩)
  exact h2.trans h1.symm

/-- **Radial event of the second edge.**  Between two parameters `p`, `q` of a slide the second
edge at the sliding vertex turns from positive to negative, the segment between the two positions
is positive, and the first edge is positive at both parameters.  Then the links at `p` and `q`
have the same class. -/
theorem sameClass_of_radial_snd {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hς : 0 < cross2 (lineMap V V' p) (lineMap V V' q)) (hBp : 0 < cross2 (lineMap V V' p) B)
    (hBq : cross2 (lineMap V V' q) B < 0)
    (hAp : 0 < cross2 A (lineMap V V' p)) (hAq : 0 < cross2 A (lineMap V V' q)) :
    SameClass E (Function.update Q i (A :: lineMap V V' p :: B :: l))
      (Function.update Q i (A :: lineMap V V' q :: B :: l)) := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [cross2_self] at hς
    exact lt_irrefl _ hς
  have hgp : AxisGeneric (Function.update Q i (A :: lineMap V V' p :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hAp.ne', hBp.ne', hrest, hrest'⟩
  have hgq : AxisGeneric (Function.update Q i (A :: lineMap V V' q :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hAq.ne', hBq.ne, hrest, hrest'⟩
  have h1 := sameClass_insert_snd H hE hemb hvol hp hq hpq hgp
    (Or.inr (Or.inl ⟨hBp, mul_neg_of_pos_of_neg hς hBq⟩))
  have h2 := sameClass_insert_fst H hE hemb hvol hp hq hpq hgq (Or.inl ⟨hAq, hAp, hς⟩)
  exact h1.trans h2.symm

/-- **The first edge passes through the axis.**  Between two parameters `p`, `q` of a slide the
first edge at the sliding vertex turns from positive to negative, the segment between the two
positions is positive, and the second edge is never in a plane through the axis.  Then the links
at `p` and `q` have the same class. -/
theorem sameClass_of_through_fst {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hς : 0 < cross2 (lineMap V V' p) (lineMap V V' q)) (hAp : 0 < cross2 A (lineMap V V' p))
    (hAq : cross2 A (lineMap V V' q) < 0)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, cross2 (lineMap V V' (lineMap p q u)) B ≠ 0) :
    SameClass E (Function.update Q i (A :: lineMap V V' p :: B :: l))
      (Function.update Q i (A :: lineMap V V' q :: B :: l)) := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [cross2_self] at hς
    exact lt_irrefl _ hς
  have hne : ∀ u : ℝ, u ≠ 0 → p ≠ lineMap p q u := by
    intro u hu h
    rw [AffineMap.lineMap_apply_ring'] at h
    have h' : u * (q - p) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · exact hu h'
    · exact hpq (by linarith)
  have hfA : ∀ u : ℝ, cross2 A (lineMap V V' (lineMap p q u)) =
      (1 - u) * cross2 A (lineMap V V' p) + u * cross2 A (lineMap V V' q) := by
    intro u
    rw [← lineMap_lineMap_eq, cross2_lineMap_snd]
  have hςu : ∀ u : ℝ, cross2 (lineMap V V' p) (lineMap V V' (lineMap p q u)) =
      u * cross2 (lineMap V V' p) (lineMap V V' q) := by
    intro u
    rw [cross2_lineMap_lineMap, cross2_lineMap_lineMap, AffineMap.lineMap_apply_ring']
    ring
  -- a parameter `u₁` up to which the first edge is positive
  set u₁ : ℝ := cross2 A (lineMap V V' p) /
    (2 * (cross2 A (lineMap V V' p) - cross2 A (lineMap V V' q))) with hu₁
  have hden : 0 < cross2 A (lineMap V V' p) - cross2 A (lineMap V V' q) := by linarith
  have hu₁pos : 0 < u₁ := div_pos hAp (by linarith)
  have hu₁le : u₁ ≤ 1 / 2 := by
    rw [hu₁, div_le_iff₀ (by linarith)]
    linarith
  have hu₁I : u₁ ∈ Icc (0 : ℝ) 1 := ⟨hu₁pos.le, by linarith⟩
  have hfpos : ∀ u ∈ Icc (0 : ℝ) u₁, 0 < cross2 A (lineMap V V' (lineMap p q u)) := by
    intro u hu
    rw [hfA]
    have h1 : u₁ * (cross2 A (lineMap V V' p) - cross2 A (lineMap V V' q)) =
        cross2 A (lineMap V V' p) / 2 := by
      rw [hu₁]
      field_simp
    nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_right hu.2 hden.le]
  have hcW : Continuous fun u : ℝ => lineMap V V' (lineMap p q u) :=
    AffineMap.lineMap_continuous.comp AffineMap.lineMap_continuous
  -- the slide up to the parameter `u₁`
  have hslide := H.sameClass_of_family hE (Q := Q) (i := i)
    (L := fun u => A :: lineMap V V' (lineMap p q u) :: B :: l) (fun _ _ => rfl)
    (continuous_getD_cons continuous_const
      (continuous_getD_cons hcW (continuous_getD_const (B :: l))))
    (isPreconnected_Icc (a := 0) (b := u₁))
    (fun u hu => hemb _ (lineMap_mem_Icc hp hq ⟨hu.1, hu.2.trans hu₁I.2⟩))
    (fun u hu => (axisGeneric_update_cons₃ Q i A _ B l).2
      ⟨(hfpos u hu).ne', hB u ⟨hu.1, hu.2.trans hu₁I.2⟩, hrest, hrest'⟩)
    (left_mem_Icc.2 hu₁pos.le) (right_mem_Icc.2 hu₁pos.le)
  simp only [AffineMap.lineMap_apply_zero] at hslide
  -- the family of links in which the first position is kept
  have hfam := H.sameClass_of_family hE (Q := Q) (i := i)
    (L := fun u => A :: lineMap V V' p :: lineMap V V' (lineMap p q u) :: B :: l) (fun _ _ => rfl)
    (continuous_getD_cons continuous_const (continuous_getD_cons continuous_const
      (continuous_getD_cons hcW (continuous_getD_const (B :: l)))))
    (isPreconnected_Ioc (a := 0) (b := 1))
    (fun u hu => embedded_update_lineMap_lineMap hemb hvol hp
      (lineMap_mem_Icc hp hq ⟨hu.1.le, hu.2⟩) (hne u hu.1.ne'))
    (fun u hu e he => by
      rcases (mem_edges_update_cons₄ Q i A _ _ B l).1 he with rfl | rfl | rfl | he | ⟨j, hj, he⟩
      · exact hAp.ne'
      · rw [hςu]
        exact (mul_pos hu.1 hς).ne'
      · exact hB u ⟨hu.1.le, hu.2⟩
      · exact hrest e he
      · exact hrest' j hj e he)
    ⟨hu₁pos, hu₁I.2⟩ ⟨zero_lt_one, le_rfl⟩
  simp only [AffineMap.lineMap_apply_one] at hfam
  -- the two triangle moves
  have hBq : cross2 (lineMap V V' q) B ≠ 0 := by
    simpa using hB 1 (right_mem_Icc.2 zero_le_one)
  have hgq : AxisGeneric (Function.update Q i (A :: lineMap V V' q :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hAq.ne, hBq, hrest, hrest'⟩
  have h1 := sameClass_insert_fst H hE hemb hvol hp hq hpq hgq (Or.inr (Or.inr ⟨hAq, hAp, hς⟩))
  have hg₁ : AxisGeneric (Function.update Q i (A :: lineMap V V' (lineMap p q u₁) :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2
      ⟨(hfpos u₁ ⟨hu₁pos.le, le_rfl⟩).ne', hB u₁ hu₁I, hrest, hrest'⟩
  have h2 := sameClass_insert_fst H hE hemb hvol hp (lineMap_mem_Icc hp hq hu₁I)
    (hne u₁ hu₁pos.ne') hg₁
    (Or.inl ⟨hfpos u₁ ⟨hu₁pos.le, le_rfl⟩, hAp, by rw [hςu]; exact mul_pos hu₁pos hς⟩)
  exact hslide.trans (h2.trans (hfam.trans h1.symm))

/-- **The second edge passes through the axis.**  Between two parameters `p`, `q` of a slide the
second edge at the sliding vertex turns from negative to positive, the segment between the two
positions is positive, and the first edge is never in a plane through the axis.  Then the links
at `p` and `q` have the same class. -/
theorem sameClass_of_through_snd {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hς : 0 < cross2 (lineMap V V' p) (lineMap V V' q)) (hBp : cross2 (lineMap V V' p) B < 0)
    (hBq : 0 < cross2 (lineMap V V' q) B)
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, cross2 A (lineMap V V' (lineMap p q u)) ≠ 0) :
    SameClass E (Function.update Q i (A :: lineMap V V' p :: B :: l))
      (Function.update Q i (A :: lineMap V V' q :: B :: l)) := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [cross2_self] at hς
    exact lt_irrefl _ hς
  have hne : ∀ u : ℝ, u ≠ 1 → lineMap p q u ≠ q := by
    intro u hu h
    rw [AffineMap.lineMap_apply_ring'] at h
    have h' : (u - 1) * (q - p) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h' | h'
    · exact hu (by linarith)
    · exact hpq (by linarith)
  have hgB : ∀ u : ℝ, cross2 (lineMap V V' (lineMap p q u)) B =
      (1 - u) * cross2 (lineMap V V' p) B + u * cross2 (lineMap V V' q) B := by
    intro u
    rw [← lineMap_lineMap_eq, cross2_lineMap_fst]
  have hςu : ∀ u : ℝ, cross2 (lineMap V V' (lineMap p q u)) (lineMap V V' q) =
      (1 - u) * cross2 (lineMap V V' p) (lineMap V V' q) := by
    intro u
    rw [cross2_lineMap_lineMap, cross2_lineMap_lineMap, AffineMap.lineMap_apply_ring']
    ring
  -- a parameter `u₁` from which on the second edge is positive
  set u₁ : ℝ := 1 - cross2 (lineMap V V' q) B /
    (2 * (cross2 (lineMap V V' q) B - cross2 (lineMap V V' p) B)) with hu₁
  have hden : 0 < cross2 (lineMap V V' q) B - cross2 (lineMap V V' p) B := by linarith
  have hquot : 0 < cross2 (lineMap V V' q) B /
      (2 * (cross2 (lineMap V V' q) B - cross2 (lineMap V V' p) B)) :=
    div_pos hBq (by linarith)
  have hquot' : cross2 (lineMap V V' q) B /
      (2 * (cross2 (lineMap V V' q) B - cross2 (lineMap V V' p) B)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu₁lt : u₁ < 1 := by linarith
  have hu₁I : u₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hu₁lt.le⟩
  have hgpos : ∀ u ∈ Icc u₁ 1, 0 < cross2 (lineMap V V' (lineMap p q u)) B := by
    intro u hu
    rw [hgB]
    have h1 : (1 - u₁) * (cross2 (lineMap V V' q) B - cross2 (lineMap V V' p) B) =
        cross2 (lineMap V V' q) B / 2 := by
      rw [hu₁]
      field_simp
      ring
    nlinarith [hu.1, hu.2, mul_le_mul_of_nonneg_right (sub_le_sub_left hu.1 1) hden.le]
  have hcW : Continuous fun u : ℝ => lineMap V V' (lineMap p q u) :=
    AffineMap.lineMap_continuous.comp AffineMap.lineMap_continuous
  -- the slide from the parameter `u₁` on
  have hslide := H.sameClass_of_family hE (Q := Q) (i := i)
    (L := fun u => A :: lineMap V V' (lineMap p q u) :: B :: l) (fun _ _ => rfl)
    (continuous_getD_cons continuous_const
      (continuous_getD_cons hcW (continuous_getD_const (B :: l))))
    (isPreconnected_Icc (a := u₁) (b := 1))
    (fun u hu => hemb _ (lineMap_mem_Icc hp hq ⟨hu₁I.1.trans hu.1, hu.2⟩))
    (fun u hu => (axisGeneric_update_cons₃ Q i A _ B l).2
      ⟨hA u ⟨hu₁I.1.trans hu.1, hu.2⟩, (hgpos u hu).ne', hrest, hrest'⟩)
    (left_mem_Icc.2 hu₁lt.le) (right_mem_Icc.2 hu₁lt.le)
  simp only [AffineMap.lineMap_apply_one] at hslide
  -- the family of links in which the second position is kept
  have hfam := H.sameClass_of_family hE (Q := Q) (i := i)
    (L := fun u => A :: lineMap V V' (lineMap p q u) :: lineMap V V' q :: B :: l) (fun _ _ => rfl)
    (continuous_getD_cons continuous_const (continuous_getD_cons hcW
      (continuous_getD_cons continuous_const (continuous_getD_const (B :: l)))))
    (isPreconnected_Ico (a := 0) (b := 1))
    (fun u hu => embedded_update_lineMap_lineMap hemb hvol
      (lineMap_mem_Icc hp hq ⟨hu.1, hu.2.le⟩) hq (hne u hu.2.ne))
    (fun u hu e he => by
      rcases (mem_edges_update_cons₄ Q i A _ _ B l).1 he with rfl | rfl | rfl | he | ⟨j, hj, he⟩
      · exact hA u ⟨hu.1, hu.2.le⟩
      · rw [hςu]
        exact (mul_pos (sub_pos.2 hu.2) hς).ne'
      · exact hBq.ne'
      · exact hrest e he
      · exact hrest' j hj e he)
    ⟨le_rfl, zero_lt_one⟩ ⟨hu₁I.1, hu₁lt⟩
  simp only [AffineMap.lineMap_apply_zero] at hfam
  -- the two triangle moves
  have hAp : cross2 A (lineMap V V' p) ≠ 0 := by
    simpa using hA 0 (left_mem_Icc.2 zero_le_one)
  have hgp : AxisGeneric (Function.update Q i (A :: lineMap V V' p :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2 ⟨hAp, hBp.ne, hrest, hrest'⟩
  have h1 := sameClass_insert_snd H hE hemb hvol hp hq hpq hgp (Or.inr (Or.inr ⟨hBp, hς, hBq⟩))
  have hg₁ : AxisGeneric (Function.update Q i (A :: lineMap V V' (lineMap p q u₁) :: B :: l)) :=
    (axisGeneric_update_cons₃ Q i A _ B l).2
      ⟨hA u₁ hu₁I, (hgpos u₁ ⟨le_rfl, hu₁lt.le⟩).ne', hrest, hrest'⟩
  have h2 := sameClass_insert_snd H hE hemb hvol (lineMap_mem_Icc hp hq hu₁I) hq
    (hne u₁ hu₁lt.ne) hg₁
    (Or.inl ⟨hgpos u₁ ⟨le_rfl, hu₁lt.le⟩, by rw [hςu]; exact mul_pos (sub_pos.2 hu₁lt) hς, hBq⟩)
  exact h1.trans (hfam.trans (h2.symm.trans hslide))

omit H hE hemb hvol hrest hrest' in
/-- A continuous function that is not zero at a point keeps its sign near the point. -/
theorem exists_pos_forall_mul_pos {g : ℝ → ℝ} (hg : Continuous g) {τ₀ : ℝ} (h : g τ₀ ≠ 0) :
    ∃ ε > 0, ∀ τ, |τ - τ₀| < ε → 0 < g τ * g τ₀ := by
  have hopen : IsOpen {τ | 0 < g τ * g τ₀} := isOpen_lt continuous_const (hg.mul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen τ₀ (mul_self_pos.2 h)
  exact ⟨ε, hε, fun τ hτ => hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩

omit H hE hemb hvol hrest hrest' in
/-- The resultant of a slide, from the turnings about the axis of the edges at its two ends. -/
theorem eventResultant_eq (A V V' B : R3) :
    Config.eventResultant A V V' B = cross2 A V * cross2 V' B - cross2 V B * cross2 A V' := by
  simp only [Config.eventResultant, cross2, PiLp.sub_apply]
  ring

omit H hE hemb hvol hrest hrest' in
/-- If the two edges at the sliding vertex are in planes through the axis at the same parameter,
the resultant of the slide vanishes. -/
theorem eventResultant_eq_zero {τ₀ : ℝ} (hf : cross2 A (lineMap V V' τ₀) = 0)
    (hg : cross2 (lineMap V V' τ₀) B = 0) :
    Config.eventResultant A V V' B = 0 := by
  rw [cross2_lineMap_snd] at hf
  rw [cross2_lineMap_fst] at hg
  rw [eventResultant_eq]
  linear_combination (cross2 V' B - cross2 V B) * hf - (cross2 A V' - cross2 A V) * hg

/-- **Local constancy of the class along a slide.**  Every parameter of a slide has a
neighbourhood in which all links in general position with respect to the axis have the same
class.  The two cases in which an edge at the sliding vertex becomes radial without meeting the
axis while the other edge is negative are hypotheses. -/
theorem exists_forall_sameClass_of_slide (hς : cross2 V V' ≠ 0)
    (hres : Config.eventResultant A V V' B ≠ 0)
    (hGA : ∀ τ₀ ∈ Icc (0 : ℝ) 1, cross2 A (lineMap V V' τ₀) = 0 → cross2 (lineMap V V' τ₀) B < 0 →
      ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, τ < τ₀ → τ₀ < τ' → τ₀ - τ < ε →
        τ' - τ₀ < ε → SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
          (Function.update Q i (A :: lineMap V V' τ' :: B :: l)))
    (hGB : ∀ τ₀ ∈ Icc (0 : ℝ) 1, cross2 (lineMap V V' τ₀) B = 0 → cross2 A (lineMap V V' τ₀) < 0 →
      ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, τ < τ₀ → τ₀ < τ' → τ₀ - τ < ε →
        τ' - τ₀ < ε → SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
          (Function.update Q i (A :: lineMap V V' τ' :: B :: l)))
    {τ₀ : ℝ} (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ - τ₀| < ε → |τ' - τ₀| < ε →
      AxisGeneric (Function.update Q i (A :: lineMap V V' τ :: B :: l)) →
      AxisGeneric (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) →
      SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
        (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
  have hcf : Continuous fun τ : ℝ => cross2 A (lineMap V V' τ) := by
    simp only [cross2_lineMap_snd]
    fun_prop
  have hcg : Continuous fun τ : ℝ => cross2 (lineMap V V' τ) B := by
    simp only [cross2_lineMap_fst]
    fun_prop
  -- the slide on an interval without events
  have hfam : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      (∀ s ∈ uIcc τ τ', cross2 A (lineMap V V' s) ≠ 0 ∧ cross2 (lineMap V V' s) B ≠ 0) →
      SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
        (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
    intro τ hτ τ' hτ' hJ
    exact H.sameClass_of_family hE (Q := Q) (i := i) (L := fun s => A :: lineMap V V' s :: B :: l)
      (fun _ _ => rfl)
      (continuous_getD_cons continuous_const
        (continuous_getD_cons AffineMap.lineMap_continuous (continuous_getD_const (B :: l))))
      (isPreconnected_uIcc (a := τ) (b := τ'))
      (fun s hs => hemb s (uIcc_subset_Icc hτ hτ' hs))
      (fun s hs => (axisGeneric_update_cons₃ Q i A _ B l).2
        ⟨(hJ s hs).1, (hJ s hs).2, hrest, hrest'⟩)
      left_mem_uIcc right_mem_uIcc
  -- points between two points near `τ₀` are near `τ₀`
  have hbetween : ∀ {ε τ τ' s : ℝ}, |τ - τ₀| < ε → |τ' - τ₀| < ε → s ∈ uIcc τ τ' →
      |s - τ₀| < ε := by
    intro ε τ τ' s h1 h2 hs
    rw [abs_lt] at h1 h2 ⊢
    rcases mem_uIcc.1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> constructor <;> linarith
  have hline : ∀ {τ τ' u : ℝ}, u ∈ Icc (0 : ℝ) 1 → lineMap τ τ' u ∈ uIcc τ τ' := by
    intro τ τ' u hu
    rw [AffineMap.lineMap_apply_ring', mem_uIcc]
    rcases le_total τ τ' with h | h
    · left
      constructor <;> nlinarith [hu.1, hu.2]
    · right
      constructor <;> nlinarith [hu.1, hu.2]
  have hcross : ∀ τ τ' : ℝ, cross2 (lineMap V V' τ) (lineMap V V' τ') = (τ' - τ) * cross2 V V' :=
    fun τ τ' => cross2_lineMap_lineMap V V' τ τ'
  by_cases hf0 : cross2 A (lineMap V V' τ₀) = 0
  · -- the first edge is in a plane through the axis
    have hg0 : cross2 (lineMap V V' τ₀) B ≠ 0 := fun hg0 => hres (eventResultant_eq_zero hf0 hg0)
    obtain ⟨ε₁, hε₁, hnear⟩ := exists_pos_forall_mul_pos hcg hg0
    obtain ⟨ε₂, hε₂, hG⟩ : ∃ ε > 0, cross2 (lineMap V V' τ₀) B < 0 → ∀ τ ∈ Icc (0 : ℝ) 1,
        ∀ τ' ∈ Icc (0 : ℝ) 1, τ < τ₀ → τ₀ < τ' → τ₀ - τ < ε → τ' - τ₀ < ε →
        SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
          (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
      by_cases hneg : cross2 (lineMap V V' τ₀) B < 0
      · obtain ⟨ε, hε, h⟩ := hGA τ₀ hτ₀ hf0 hneg
        exact ⟨ε, hε, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hneg⟩
    -- the first edge along the slide
    have hfτ : ∀ τ : ℝ, cross2 A (lineMap V V' τ) = (τ - τ₀) * (cross2 A V' - cross2 A V) := by
      intro τ
      rw [cross2_lineMap_snd] at hf0 ⊢
      linear_combination hf0
    -- across the event
    have key : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ - τ₀| < min ε₁ ε₂ →
        |τ' - τ₀| < min ε₁ ε₂ → τ < τ₀ → τ₀ < τ' → cross2 A (lineMap V V' τ) ≠ 0 →
        SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
          (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
      intro τ hτ τ' hτ' hτε hτ'ε hlt hlt' hfne
      have hc : cross2 A V' - cross2 A V ≠ 0 := by
        intro hc
        rw [hfτ, hc, mul_zero] at hfne
        exact hfne rfl
      have hgne : ∀ s ∈ uIcc τ τ', cross2 (lineMap V V' s) B ≠ 0 := by
        intro s hs hs0
        have := hnear s (lt_of_lt_of_le (hbetween hτε hτ'ε hs) (min_le_left _ _))
        rw [hs0, zero_mul] at this
        exact lt_irrefl _ this
      rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hς with hς | hς
      · -- the first edge turns from positive to negative, the short edge is negative
        have hApos : 0 < cross2 A (lineMap V V' τ) := by
          rw [hfτ]
          exact mul_pos_of_neg_of_neg (by linarith) hc
        have hAneg : cross2 A (lineMap V V' τ') < 0 := by
          rw [hfτ]
          exact mul_neg_of_pos_of_neg (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ') (lineMap V V' τ) := by
          rw [hcross]
          exact mul_pos_of_neg_of_neg (by linarith) hς
        rcases lt_or_gt_of_ne hg0 with hg0 | hg0
        · exact hG hg0 τ hτ τ' hτ' hlt hlt'
            (by linarith [(abs_lt.1 hτε).1, min_le_right ε₁ ε₂])
            (by linarith [(abs_lt.1 hτ'ε).2, min_le_right ε₁ ε₂])
        · have hB1 : 0 < cross2 (lineMap V V' τ) B :=
            pos_of_mul_pos_left (hnear τ (lt_of_lt_of_le hτε (min_le_left _ _))) hg0.le
          have hB2 : 0 < cross2 (lineMap V V' τ') B :=
            pos_of_mul_pos_left (hnear τ' (lt_of_lt_of_le hτ'ε (min_le_left _ _))) hg0.le
          exact (sameClass_of_radial_fst H hE hemb hvol hrest hrest' hτ' hτ hshort hAneg hApos
            hB2 hB1).symm
      · -- the first edge turns from positive to negative, the short edge is positive
        have hApos : 0 < cross2 A (lineMap V V' τ) := by
          rw [hfτ]
          exact mul_pos_of_neg_of_neg (by linarith) hc
        have hAneg : cross2 A (lineMap V V' τ') < 0 := by
          rw [hfτ]
          exact mul_neg_of_pos_of_neg (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ) (lineMap V V' τ') := by
          rw [hcross]
          exact mul_pos (by linarith) hς
        exact sameClass_of_through_fst H hE hemb hvol hrest hrest' hτ hτ' hshort hApos hAneg
          (fun u hu => hgne _ (hline hu))
      · -- the first edge turns from negative to positive, the short edge is negative
        have hAneg : cross2 A (lineMap V V' τ) < 0 := by
          rw [hfτ]
          exact mul_neg_of_neg_of_pos (by linarith) hc
        have hApos : 0 < cross2 A (lineMap V V' τ') := by
          rw [hfτ]
          exact mul_pos (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ') (lineMap V V' τ) := by
          rw [hcross]
          exact mul_pos_of_neg_of_neg (by linarith) hς
        exact (sameClass_of_through_fst H hE hemb hvol hrest hrest' hτ' hτ hshort hApos hAneg
          (fun u hu => hgne _ (by rw [uIcc_comm]; exact hline hu))).symm
      · -- the first edge turns from negative to positive, the short edge is positive
        have hAneg : cross2 A (lineMap V V' τ) < 0 := by
          rw [hfτ]
          exact mul_neg_of_neg_of_pos (by linarith) hc
        have hApos : 0 < cross2 A (lineMap V V' τ') := by
          rw [hfτ]
          exact mul_pos (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ) (lineMap V V' τ') := by
          rw [hcross]
          exact mul_pos (by linarith) hς
        rcases lt_or_gt_of_ne hg0 with hg0 | hg0
        · exact hG hg0 τ hτ τ' hτ' hlt hlt'
            (by linarith [(abs_lt.1 hτε).1, min_le_right ε₁ ε₂])
            (by linarith [(abs_lt.1 hτ'ε).2, min_le_right ε₁ ε₂])
        · have hB1 : 0 < cross2 (lineMap V V' τ) B :=
            pos_of_mul_pos_left (hnear τ (lt_of_lt_of_le hτε (min_le_left _ _))) hg0.le
          have hB2 : 0 < cross2 (lineMap V V' τ') B :=
            pos_of_mul_pos_left (hnear τ' (lt_of_lt_of_le hτ'ε (min_le_left _ _))) hg0.le
          exact sameClass_of_radial_fst H hE hemb hvol hrest hrest' hτ hτ' hshort hAneg hApos
            hB1 hB2
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun τ hτ τ' hτ' hτε hτ'ε hgen hgen' => ?_⟩
    have hfne : cross2 A (lineMap V V' τ) ≠ 0 := ((axisGeneric_update_cons₃ Q i A _ B l).1 hgen).1
    have hfne' : cross2 A (lineMap V V' τ') ≠ 0 :=
      ((axisGeneric_update_cons₃ Q i A _ B l).1 hgen').1
    have hτne : τ ≠ τ₀ := fun h => hfne (h ▸ hf0)
    have hτne' : τ' ≠ τ₀ := fun h => hfne' (h ▸ hf0)
    -- on one side of the event
    have hside : ∀ s ∈ uIcc τ τ', s ≠ τ₀ →
        cross2 A (lineMap V V' s) ≠ 0 ∧ cross2 (lineMap V V' s) B ≠ 0 := by
      intro s hs hsne
      refine ⟨?_, fun hs0 => ?_⟩
      · rw [hfτ]
        refine mul_ne_zero (sub_ne_zero.2 hsne) fun hc => ?_
        rw [hfτ, hc, mul_zero] at hfne
        exact hfne rfl
      · have := hnear s (lt_of_lt_of_le (hbetween hτε hτ'ε hs) (min_le_left _ _))
        rw [hs0, zero_mul] at this
        exact lt_irrefl _ this
    rcases lt_or_gt_of_ne hτne with h1 | h1 <;> rcases lt_or_gt_of_ne hτne' with h2 | h2
    · refine hfam τ hτ τ' hτ' fun s hs => hside s hs fun h => ?_
      rcases mem_uIcc.1 hs with ⟨-, h4⟩ | ⟨-, h4⟩ <;> linarith
    · exact key τ hτ τ' hτ' hτε hτ'ε h1 h2 hfne
    · exact (key τ' hτ' τ hτ hτ'ε hτε h2 h1 hfne').symm
    · refine hfam τ hτ τ' hτ' fun s hs => hside s hs fun h => ?_
      rcases mem_uIcc.1 hs with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
  by_cases hg0 : cross2 (lineMap V V' τ₀) B = 0
  · -- the second edge is in a plane through the axis
    obtain ⟨ε₁, hε₁, hnear⟩ := exists_pos_forall_mul_pos hcf hf0
    obtain ⟨ε₂, hε₂, hG⟩ : ∃ ε > 0, cross2 A (lineMap V V' τ₀) < 0 → ∀ τ ∈ Icc (0 : ℝ) 1,
        ∀ τ' ∈ Icc (0 : ℝ) 1, τ < τ₀ → τ₀ < τ' → τ₀ - τ < ε → τ' - τ₀ < ε →
        SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
          (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
      by_cases hneg : cross2 A (lineMap V V' τ₀) < 0
      · obtain ⟨ε, hε, h⟩ := hGB τ₀ hτ₀ hg0 hneg
        exact ⟨ε, hε, fun _ => h⟩
      · exact ⟨1, one_pos, fun h => absurd h hneg⟩
    -- the second edge along the slide
    have hgτ : ∀ τ : ℝ, cross2 (lineMap V V' τ) B = (τ - τ₀) * (cross2 V' B - cross2 V B) := by
      intro τ
      rw [cross2_lineMap_fst] at hg0 ⊢
      linear_combination hg0
    have key : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1, |τ - τ₀| < min ε₁ ε₂ →
        |τ' - τ₀| < min ε₁ ε₂ → τ < τ₀ → τ₀ < τ' → cross2 (lineMap V V' τ) B ≠ 0 →
        SameClass E (Function.update Q i (A :: lineMap V V' τ :: B :: l))
          (Function.update Q i (A :: lineMap V V' τ' :: B :: l)) := by
      intro τ hτ τ' hτ' hτε hτ'ε hlt hlt' hgne
      have hc : cross2 V' B - cross2 V B ≠ 0 := by
        intro hc
        rw [hgτ, hc, mul_zero] at hgne
        exact hgne rfl
      have hfne : ∀ s ∈ uIcc τ τ', cross2 A (lineMap V V' s) ≠ 0 := by
        intro s hs hs0
        have := hnear s (lt_of_lt_of_le (hbetween hτε hτ'ε hs) (min_le_left _ _))
        rw [hs0, zero_mul] at this
        exact lt_irrefl _ this
      rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hς with hς | hς
      · -- the second edge turns from positive to negative, the short edge is negative
        have hBpos : 0 < cross2 (lineMap V V' τ) B := by
          rw [hgτ]
          exact mul_pos_of_neg_of_neg (by linarith) hc
        have hBneg : cross2 (lineMap V V' τ') B < 0 := by
          rw [hgτ]
          exact mul_neg_of_pos_of_neg (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ') (lineMap V V' τ) := by
          rw [hcross]
          exact mul_pos_of_neg_of_neg (by linarith) hς
        exact (sameClass_of_through_snd H hE hemb hvol hrest hrest' hτ' hτ hshort hBneg hBpos
          (fun u hu => hfne _ (by rw [uIcc_comm]; exact hline hu))).symm
      · -- the second edge turns from positive to negative, the short edge is positive
        have hBpos : 0 < cross2 (lineMap V V' τ) B := by
          rw [hgτ]
          exact mul_pos_of_neg_of_neg (by linarith) hc
        have hBneg : cross2 (lineMap V V' τ') B < 0 := by
          rw [hgτ]
          exact mul_neg_of_pos_of_neg (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ) (lineMap V V' τ') := by
          rw [hcross]
          exact mul_pos (by linarith) hς
        rcases lt_or_gt_of_ne hf0 with hf0 | hf0
        · exact hG hf0 τ hτ τ' hτ' hlt hlt'
            (by linarith [(abs_lt.1 hτε).1, min_le_right ε₁ ε₂])
            (by linarith [(abs_lt.1 hτ'ε).2, min_le_right ε₁ ε₂])
        · have hA1 : 0 < cross2 A (lineMap V V' τ) :=
            pos_of_mul_pos_left (hnear τ (lt_of_lt_of_le hτε (min_le_left _ _))) hf0.le
          have hA2 : 0 < cross2 A (lineMap V V' τ') :=
            pos_of_mul_pos_left (hnear τ' (lt_of_lt_of_le hτ'ε (min_le_left _ _))) hf0.le
          exact sameClass_of_radial_snd H hE hemb hvol hrest hrest' hτ hτ' hshort hBpos hBneg
            hA1 hA2
      · -- the second edge turns from negative to positive, the short edge is negative
        have hBneg : cross2 (lineMap V V' τ) B < 0 := by
          rw [hgτ]
          exact mul_neg_of_neg_of_pos (by linarith) hc
        have hBpos : 0 < cross2 (lineMap V V' τ') B := by
          rw [hgτ]
          exact mul_pos (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ') (lineMap V V' τ) := by
          rw [hcross]
          exact mul_pos_of_neg_of_neg (by linarith) hς
        rcases lt_or_gt_of_ne hf0 with hf0 | hf0
        · exact hG hf0 τ hτ τ' hτ' hlt hlt'
            (by linarith [(abs_lt.1 hτε).1, min_le_right ε₁ ε₂])
            (by linarith [(abs_lt.1 hτ'ε).2, min_le_right ε₁ ε₂])
        · have hA1 : 0 < cross2 A (lineMap V V' τ) :=
            pos_of_mul_pos_left (hnear τ (lt_of_lt_of_le hτε (min_le_left _ _))) hf0.le
          have hA2 : 0 < cross2 A (lineMap V V' τ') :=
            pos_of_mul_pos_left (hnear τ' (lt_of_lt_of_le hτ'ε (min_le_left _ _))) hf0.le
          exact (sameClass_of_radial_snd H hE hemb hvol hrest hrest' hτ' hτ hshort hBpos hBneg
            hA2 hA1).symm
      · -- the second edge turns from negative to positive, the short edge is positive
        have hBneg : cross2 (lineMap V V' τ) B < 0 := by
          rw [hgτ]
          exact mul_neg_of_neg_of_pos (by linarith) hc
        have hBpos : 0 < cross2 (lineMap V V' τ') B := by
          rw [hgτ]
          exact mul_pos (by linarith) hc
        have hshort : 0 < cross2 (lineMap V V' τ) (lineMap V V' τ') := by
          rw [hcross]
          exact mul_pos (by linarith) hς
        exact sameClass_of_through_snd H hE hemb hvol hrest hrest' hτ hτ' hshort hBneg hBpos
          (fun u hu => hfne _ (hline hu))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun τ hτ τ' hτ' hτε hτ'ε hgen hgen' => ?_⟩
    have hgne : cross2 (lineMap V V' τ) B ≠ 0 := ((axisGeneric_update_cons₃ Q i A _ B l).1 hgen).2.1
    have hgne' : cross2 (lineMap V V' τ') B ≠ 0 :=
      ((axisGeneric_update_cons₃ Q i A _ B l).1 hgen').2.1
    have hτne : τ ≠ τ₀ := fun h => hgne (h ▸ hg0)
    have hτne' : τ' ≠ τ₀ := fun h => hgne' (h ▸ hg0)
    have hside : ∀ s ∈ uIcc τ τ', s ≠ τ₀ →
        cross2 A (lineMap V V' s) ≠ 0 ∧ cross2 (lineMap V V' s) B ≠ 0 := by
      intro s hs hsne
      refine ⟨fun hs0 => ?_, ?_⟩
      · have := hnear s (lt_of_lt_of_le (hbetween hτε hτ'ε hs) (min_le_left _ _))
        rw [hs0, zero_mul] at this
        exact lt_irrefl _ this
      · rw [hgτ]
        refine mul_ne_zero (sub_ne_zero.2 hsne) fun hc => ?_
        rw [hgτ, hc, mul_zero] at hgne
        exact hgne rfl
    rcases lt_or_gt_of_ne hτne with h1 | h1 <;> rcases lt_or_gt_of_ne hτne' with h2 | h2
    · refine hfam τ hτ τ' hτ' fun s hs => hside s hs fun h => ?_
      rcases mem_uIcc.1 hs with ⟨-, h4⟩ | ⟨-, h4⟩ <;> linarith
    · exact key τ hτ τ' hτ' hτε hτ'ε h1 h2 hgne
    · exact (key τ' hτ' τ hτ hτ'ε hτε h2 h1 hgne').symm
    · refine hfam τ hτ τ' hτ' fun s hs => hside s hs fun h => ?_
      rcases mem_uIcc.1 hs with ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith
  · -- no event
    obtain ⟨ε₁, hε₁, hnear₁⟩ := exists_pos_forall_mul_pos hcf hf0
    obtain ⟨ε₂, hε₂, hnear₂⟩ := exists_pos_forall_mul_pos hcg hg0
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun τ hτ τ' hτ' hτε hτ'ε _ _ => ?_⟩
    refine hfam τ hτ τ' hτ' fun s hs => ⟨fun hs0 => ?_, fun hs0 => ?_⟩
    · have := hnear₁ s (lt_of_lt_of_le (hbetween hτε hτ'ε hs) (min_le_left _ _))
      rw [hs0, zero_mul] at this
      exact lt_irrefl _ this
    · have := hnear₂ s (lt_of_lt_of_le (hbetween hτε hτ'ε hs) (min_le_right _ _))
      rw [hs0, zero_mul] at this
      exact lt_irrefl _ this

end Events

end PolyLink
