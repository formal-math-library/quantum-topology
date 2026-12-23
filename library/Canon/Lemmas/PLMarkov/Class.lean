/-
Markov's theorem for polygonal links: the class of a link.
-/
import Canon.Lemmas.PLMarkov.Book
import Canon.Lemmas.PLMarkov.Fan
import Canon.Lemmas.PLMarkov.Generic
import Canon.Lemmas.PLMarkov.OneEdge

/-!
# The class of a polygonal link

A resolution of an embedded polygonal link in general position with respect to the axis replaces
its negative edges, one after the other, by sawteeth, and ends in a closed braid.  For a Markov
relation `E`, the class of a link is the set of links that are `E`-related to its resolutions.

* `PolyLink.exists_resolves`: every such link has a resolution.
* `PolyLink.SameClass`: two links have the same class; `PolyLink.Rot.sameClass`.
* `PolyLink.Resolves.rel`: any two resolutions of a link are related.  The proof is by induction
  on the number of negative edges.  Two resolutions that start on the same edge are compared
  through a sawtooth on another negative edge that is compatible with both first steps: sawtooth
  steps on different edges commute.  Two resolutions that start on different edges are compared
  through a sawtooth on the second edge that is compatible with the first step.  With one
  negative edge left, the statement is the independence of the sawtooth on one edge.
* `PolyLink.SawStep.sameClass`: a sawtooth step does not change the class.
* `PolyLink.sameClass_insert_of_positive`: a move on a positive edge does not change the class
  if it does not change the class of positive links: the move commutes with a sawtooth step on
  another edge whose triangles miss the triangle of the move.
* `PolyLink.sameClass_of_subdiv`, `PolyLink.sameClass_of_triMove`: a subdivision of a positive
  edge, and a triangle move that replaces a positive edge by two edges at most one of which is
  negative, do not change the class.  For positive links the first is a subdivision, the second
  a subdivision and a slide if both new edges are positive, and a fan of stabilisations along a
  sawtooth on the new negative edge otherwise.
-/

open Set

namespace PolyLink

variable {n : ℕ} {E : PolyLink n → PolyLink n → Prop}

/-! ### Resolutions -/

/-- **Resolutions exist.**  Every embedded link in general position with respect to the axis has
a resolution: its negative edges can be replaced by sawteeth, one after the other. -/
theorem exists_resolves {Q : PolyLink n} (hQ : Q.Embedded) (hg : Q.AxisGeneric) :
    ∃ R, Q.Resolves R := by
  obtain ⟨k, hk⟩ : ∃ k, Q.negEdges.ncard = k := ⟨_, rfl⟩
  induction k generalizing Q with
  | zero =>
    have h0 : Q.negEdges = ∅ := (ncard_eq_zero Q.finite_negEdges).1 hk
    exact ⟨Q, Relation.ReflTransGen.refl, (negEdges_eq_empty_iff hg).1 h0⟩
  | succ k ih =>
    have hne : Q.negEdges.Nonempty := by
      rw [← ncard_pos Q.finite_negEdges]; omega
    obtain ⟨⟨A, B⟩, he, hAB⟩ := hne
    obtain ⟨i, l, hrot⟩ := hQ.exists_isRotated he
    obtain ⟨ts, D, hs, -⟩ := exists_isSawtooth (Q := Q) hAB (fun e he _ _ => hg e he)
      ∅ ∅ ∅ (by simp) ∅ isClosed_empty (by simp)
    have hstep : Q.SawStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) :=
      ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩
    obtain ⟨R, hR⟩ := ih (hstep.embedded hQ) (hstep.axisGeneric hQ hg)
      (by have := hstep.ncard_negEdges hQ; omega)
    exact ⟨R, Relation.ReflTransGen.head hstep hR.1, hR.2⟩

/-- A sawtooth step followed by a resolution is a resolution. -/
theorem Resolves.head {Q Q₁ R : PolyLink n} (h : Q.SawStep Q₁) (hR : Q₁.Resolves R) :
    Q.Resolves R :=
  ⟨Relation.ReflTransGen.head h hR.1, hR.2⟩

/-- A resolution of a link that is not positive starts with a sawtooth step. -/
theorem Resolves.exists_head {Q R : PolyLink n} (h : Q.Resolves R) (hQ : ¬ Q.Positive) :
    ∃ Q₁, Q.SawStep Q₁ ∧ Q₁.Resolves R := by
  rcases Relation.ReflTransGen.cases_head h.1 with rfl | ⟨Q₁, h1, h2⟩
  · exact absurd h.2 hQ
  · exact ⟨Q₁, h1, h2, h.2⟩

/-- The apex of a tooth of a sawtooth on a negative edge is not on the link. -/
theorem IsSawtooth.apex_notMem {Q : PolyLink n} {A B : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsSawtooth Q A B ts D) (hAB : cross2 A B < 0) {T : R3 × R3 × R3}
    (hT : T ∈ sawTeeth A B A ts D) : T.2.1 ∉ Q.carrier := by
  intro hmem
  have h1 : T.2.1 ∈ segment ℝ T.1 T.2.2 :=
    hs.free T hT _ ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩ hmem
  rw [segment_eq_image_lineMap] at h1
  obtain ⟨t, -, ht⟩ := h1
  rw [lineMap_eq] at ht
  exact ne_line_of_cross2 (hs.base_mem hAB hT).2.2.le (hs.pos T hT).1 (hs.pos T hT).2 t ht.symm

/-- The upper edges of the teeth of a sawtooth on a negative edge are not edges of the link. -/
theorem IsSawtooth.notMem_edges {Q : PolyLink n} {A B : R3} {ts : List (R3 × ℝ)} {D : R3}
    (hs : IsSawtooth Q A B ts D) (hAB : cross2 A B < 0) {e : R3 × R3}
    (he : e ∈ toothEdges (sawTeeth A B A ts D)) : e ∉ Q.edges := by
  obtain ⟨T, hT, rfl | rfl⟩ := he
  · exact fun h => hs.apex_notMem hAB hT (right_mem_carrier h)
  · exact fun h => hs.apex_notMem hAB hT (left_mem_carrier h)

/-- The turning about the axis of a piece of a line. -/
theorem cross2_lineMap_lineMap (A B : R3) (s t : ℝ) :
    cross2 (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) = (t - s) * cross2 A B := by
  rw [lineMap_eq, lineMap_eq]
  simp only [cross2, lineMap_apply']
  ring

/-- A triangle whose third vertex lies on the segment between the other two is that segment. -/
theorem triangle_subset_segment {A B C : R3} (hC : C ∈ segment ℝ A B) :
    triangle A B C ⊆ segment ℝ A B := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hC
  rintro x ⟨a, b, c, ha, hb, hc, habc, rfl⟩
  refine ⟨a + c * u, b + c * v, by positivity, by positivity, ?_, by module⟩
  have : a + c * u + (b + c * v) = a + b + c * (u + v) := by ring
  rw [this, huv, mul_one, habc]

/-! ### The class of a link -/

/-- Two links have the same class with respect to the relation `E`: the same links are
`E`-related to a resolution of the one and of the other. -/
def SameClass (E : PolyLink n → PolyLink n → Prop) (Q Q' : PolyLink n) : Prop :=
  ∀ R₀, Class E Q R₀ ↔ Class E Q' R₀

theorem SameClass.refl (E : PolyLink n → PolyLink n → Prop) (Q : PolyLink n) : SameClass E Q Q :=
  fun _ => Iff.rfl

theorem SameClass.symm {Q Q' : PolyLink n} (h : SameClass E Q Q') : SameClass E Q' Q :=
  fun R₀ => (h R₀).symm

theorem SameClass.trans {Q Q' Q'' : PolyLink n} (h : SameClass E Q Q') (h' : SameClass E Q' Q'') :
    SameClass E Q Q'' :=
  fun R₀ => (h R₀).trans (h' R₀)

/-- Two links have the same class exactly when they have the same set of related links. -/
theorem sameClass_iff {Q Q' : PolyLink n} :
    SameClass E Q Q' ↔ {R₀ | Class E Q R₀} = {R₀ | Class E Q' R₀} :=
  ⟨fun h => Set.ext h, fun h R₀ => by
    have := congrArg (fun s : Set (PolyLink n) => R₀ ∈ s) h
    exact iff_of_eq this⟩

/-- The class of an embedded link contains the class of every rotated link. -/
theorem Rot.class_of_class (hE : MarkovRel E) {Q Q' : PolyLink n} (hQ : Q.Embedded)
    (h : Q.Rot Q') {R₀ : PolyLink n} (hc : Class E Q R₀) : Class E Q' R₀ := by
  obtain ⟨R, hR, hER⟩ := hc
  obtain ⟨R', hR', hrot⟩ := h.resolves hR
  exact ⟨R', hR', hE.trans (hE.symm (hE.rot (hR.embedded hQ) hR.2 hrot)) hER⟩

/-- Rotating the vertex lists of an embedded link does not change its class. -/
theorem Rot.sameClass (hE : MarkovRel E) {Q Q' : PolyLink n} (hQ : Q.Embedded) (h : Q.Rot Q') :
    SameClass E Q Q' :=
  fun _ => ⟨h.class_of_class hE hQ, h.symm.class_of_class hE (h.embedded hQ)⟩

/-- Two related positive links have the same class. -/
theorem Positive.sameClass (hE : MarkovRel E) {P P' : PolyLink n} (hP : P.Positive)
    (hP' : P'.Positive) (h : E P P') : SameClass E P P' := fun R₀ => by
  rw [hP.class_iff, hP'.class_iff]
  exact ⟨fun h0 => hE.trans (hE.symm h) h0, fun h0 => hE.trans h h0⟩

/-! ### Any two resolutions are related -/

/-- A negative edge of a link has a sawtooth that is compatible with given teeth on another
negative edge: the triangles of the new teeth meet the upper edges of the given teeth only in
points of their own bases, and the other way round. -/
theorem exists_isSawtooth_of_pages {Q : PolyLink n} (hQ : Q.Embedded) (hg : Q.AxisGeneric)
    {i : Fin n} {A B : R3} {l : List R3} (hrot : (Q i).IsRotated (A :: B :: l))
    (hAB : cross2 A B < 0) {A₀ B₀ : R3} (h₀ : (A₀, B₀) ∈ Q.edges) (hne : (A₀, B₀) ≠ (A, B))
    (pages : List (R3 × R3 × R3))
    (hpages : ∀ U ∈ pages, U.1 ∈ segment ℝ A₀ B₀ ∧ U.2.2 ∈ segment ℝ A₀ B₀ ∧
      cross2 U.1 U.2.2 < 0 ∧ 0 < cross2 U.1 U.2.1 ∧ 0 < cross2 U.2.1 U.2.2 ∧
      ∀ x ∈ triangle U.1 U.2.2 U.2.1, x ∈ Q.carrier → x ∈ segment ℝ U.1 U.2.2) :
    ∃ (ts : List (R3 × ℝ)) (D : R3), IsSawtooth Q A B ts D ∧
      ∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ pages,
        (∀ x ∈ triangle T.1 T.2.2 T.2.1,
          x ∈ segment ℝ U.1 U.2.1 ∨ x ∈ segment ℝ U.2.1 U.2.2 → x ∈ segment ℝ T.1 T.2.2) ∧
        (∀ x ∈ triangle U.1 U.2.2 U.2.1,
          x ∈ segment ℝ T.1 T.2.1 ∨ x ∈ segment ℝ T.2.1 T.2.2 → x ∈ segment ℝ U.1 U.2.2) := by
  classical
  have hAB_sub : segment ℝ A B ⊆ Q.carrier :=
    segment_subset_carrier (e := (A, B)) (mem_edges_of_isRotated hrot)
  obtain ⟨ts, D, hs, hc⟩ := exists_isSawtooth_of_book hg hAB (hg (A₀, B₀) h₀)
    (pages.map fun U => (U.1, U.2.2, U.2.1)).toFinset
    (by
      intro t ht
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpages U hU
      have h1' := h1
      have h2' := h2
      rw [segment_eq_image_lineMap] at h1' h2'
      obtain ⟨a, -, ha⟩ := h1'
      obtain ⟨b, -, hb⟩ := h2'
      refine ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩, ?_, ?_⟩
      · intro c hc
        simp only at hc
        rw [← ha, hc, cross2_lineMap_lineMap] at h4
        rw [← hb, hc, cross2_lineMap_lineMap] at h5
        rw [← ha, ← hb, cross2_lineMap_lineMap] at h3
        linarith
      · intro x hx hxAB
        have hxb := h6 x hx (hAB_sub hxAB)
        have hx0 : x ∈ segment ℝ A₀ B₀ := (convex_segment A₀ B₀).segment_subset h1 h2 hxb
        refine ⟨(hQ.inter (A, B) (mem_edges_of_isRotated hrot) (A₀, B₀) h₀
          (fun h => hne h.symm) x hxAB hx0).1, Or.inr ?_⟩
        rw [segment_eq_image_lineMap] at hx0
        obtain ⟨c, -, hc⟩ := hx0
        exact ⟨c, hc.symm⟩)
    ⟨(A, A, A), fun t ht _ => by
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
      exact ⟨(hpages U hU).2.2.1, (hpages U hU).2.2.2.1, (hpages U hU).2.2.2.2.1⟩⟩
  refine ⟨ts, D, hs, fun T hT U hU => ?_⟩
  have hmem : (U.1, U.2.2, U.2.1) ∈ (pages.map fun U => (U.1, U.2.2, U.2.1)).toFinset :=
    List.mem_toFinset.2 (List.mem_map.2 ⟨U, hU, rfl⟩)
  have key : ∀ x ∈ triangle U.1 U.2.2 U.2.1, x ∈ triangle T.1 T.2.2 T.2.1 → x ∈ Q.carrier := by
    intro x hxU hxT
    rcases hc T hT _ hmem x hxU hxT with rfl | rfl
    exacts [hAB_sub (left_mem_segment ℝ _ _), hAB_sub (right_mem_segment ℝ _ _)]
  constructor
  · intro x hxT hxU
    have hxU' : x ∈ triangle U.1 U.2.2 U.2.1 := by
      rcases hxU with h | h
      · exact segment_left_subset_triangle _ _ _ h
      · exact segment_right_subset_triangle _ _ _ h
    exact hs.free T hT x hxT (key x hxU' hxT)
  · intro x hxU hxT
    have hxT' : x ∈ triangle T.1 T.2.2 T.2.1 := by
      rcases hxT with h | h
      · exact segment_left_subset_triangle _ _ _ h
      · exact segment_right_subset_triangle _ _ _ h
    exact (hpages U hU).2.2.2.2.2 x hxU (key x hxU hxT')

/-- **Any two resolutions are related.**  For a Markov relation `E`, any two resolutions of an
embedded link in general position with respect to the axis are `E`-related. -/
theorem Resolves.rel (hE : MarkovRel E) {Q R R' : PolyLink n} (hQ : Q.Embedded)
    (hg : Q.AxisGeneric) (h : Q.Resolves R) (h' : Q.Resolves R') : E R R' := by
  obtain ⟨k, hk⟩ : ∃ k, Q.negEdges.ncard = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing Q R R' with
  | _ k ih =>
  by_cases hpos : Q.Positive
  · rw [hpos.eq_of_resolves h, hpos.eq_of_resolves h']
    exact hE.refl hQ hpos
  -- the teeth of a sawtooth of `Q` are admissible obstacles
  have hpage : ∀ {A B : R3} {ts : List (R3 × ℝ)} {D : R3}, cross2 A B < 0 →
      IsSawtooth Q A B ts D → ∀ U ∈ sawTeeth A B A ts D,
        U.1 ∈ segment ℝ A B ∧ U.2.2 ∈ segment ℝ A B ∧ cross2 U.1 U.2.2 < 0 ∧
        0 < cross2 U.1 U.2.1 ∧ 0 < cross2 U.2.1 U.2.2 ∧
        ∀ x ∈ triangle U.1 U.2.2 U.2.1, x ∈ Q.carrier → x ∈ segment ℝ U.1 U.2.2 := by
    intro A B ts D hAB hs U hU
    obtain ⟨h1, h2, h3⟩ := hs.base_mem hAB hU
    exact ⟨h1, h2, h3, (hs.pos U hU).1, (hs.pos U hU).2, hs.free U hU⟩
  -- the induction hypothesis, after one step
  have ih' : ∀ {Q₁ R₁ R₂ : PolyLink n}, Q.SawStep Q₁ → Q₁.Resolves R₁ → Q₁.Resolves R₂ →
      E R₁ R₂ := by
    intro Q₁ R₁ R₂ hstep h1 h2
    exact ih Q₁.negEdges.ncard (by have := hstep.ncard_negEdges hQ; omega) (hstep.embedded hQ)
      (hstep.axisGeneric hQ hg) h1 h2 rfl
  -- two compatible sawteeth on different edges: related resolutions of the two results
  have bridge : ∀ {i j : Fin n} {A B A' B' : R3} {l l' : List R3} {ts ts' : List (R3 × ℝ)}
      {D D' : R3}, (Q i).IsRotated (A :: B :: l) → cross2 A B < 0 → IsSawtooth Q A B ts D →
      (Q j).IsRotated (A' :: B' :: l') → cross2 A' B' < 0 → IsSawtooth Q A' B' ts' D' →
      (A, B) ≠ (A', B') →
      (∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ sawTeeth A' B' A' ts' D',
        ∀ x ∈ triangle T.1 T.2.2 T.2.1,
          x ∈ segment ℝ U.1 U.2.1 ∨ x ∈ segment ℝ U.2.1 U.2.2 → x ∈ segment ℝ T.1 T.2.2) →
      (∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ sawTeeth A' B' A' ts' D',
        ∀ x ∈ triangle U.1 U.2.2 U.2.1,
          x ∈ segment ℝ T.1 T.2.1 ∨ x ∈ segment ℝ T.2.1 T.2.2 → x ∈ segment ℝ U.1 U.2.2) →
      ∃ R₁ R₂, Resolves (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) R₁ ∧
        Resolves (Function.update Q j (A' :: (sawInner A' B' ts' D' ++ B' :: l'))) R₂ ∧
        E R₁ R₂ := by
    intro i j A B A' B' l l' ts ts' D D' hrot hAB hs hrot' hAB' hs' hne h1 h2
    obtain ⟨P, P', hP, hP', hPP'⟩ := hs.sawStep_comm hQ hrot hAB hs' hrot' hAB' hne h1 h2
    have hstep : Q.SawStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) :=
      ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩
    have hPemb := hP.embedded (hstep.embedded hQ)
    obtain ⟨R₁, hR₁⟩ := exists_resolves hPemb
      (hP.axisGeneric (hstep.embedded hQ) (hstep.axisGeneric hQ hg))
    obtain ⟨R₂, hR₂, hR₁₂⟩ := hPP'.resolves hR₁
    exact ⟨R₁, R₂, hR₁.head hP, hR₂.head hP', hE.rot (hR₁.embedded hPemb) hR₁.2 hR₁₂⟩
  -- two first steps on the same edge
  have same : ∀ {i : Fin n} {A B : R3} {l : List R3} {ts ts' : List (R3 × ℝ)} {D D' : R3},
      (Q i).IsRotated (A :: B :: l) → cross2 A B < 0 → IsSawtooth Q A B ts D →
      IsSawtooth Q A B ts' D' → ∀ {R R' : PolyLink n},
      Resolves (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) R →
      Resolves (Function.update Q i (A :: (sawInner A B ts' D' ++ B :: l))) R' → E R R' := by
    intro i A B l ts ts' D D' hrot hAB hs hs' R R' hR hR'
    have hstep : Q.SawStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) :=
      ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩
    have hstep' : Q.SawStep (Function.update Q i (A :: (sawInner A B ts' D' ++ B :: l))) :=
      ⟨i, A, B, l, ts', D', hrot, hAB, hs', rfl⟩
    by_cases hone : Q.negEdges.ncard = 1
    · -- the only negative edge: both steps give positive links
      have hp : ∀ {Q₁ : PolyLink n}, Q.SawStep Q₁ → Q₁.Positive := by
        intro Q₁ hst
        have h0 : Q₁.negEdges.ncard = 0 := by have := hst.ncard_negEdges hQ; omega
        exact (negEdges_eq_empty_iff (hst.axisGeneric hQ hg)).1
          ((ncard_eq_zero Q₁.finite_negEdges).1 h0)
      rw [(hp hstep).eq_of_resolves hR, (hp hstep').eq_of_resolves hR']
      exact hE.of_sawStep hQ hg hstep hstep' (hp hstep) (hp hstep')
    · -- a sawtooth on another negative edge, compatible with both steps
      have h2 : 1 < Q.negEdges.ncard := by have := hstep.ncard_negEdges hQ; omega
      obtain ⟨⟨A₂, B₂⟩, he₂, hne₂⟩ := exists_ne_of_one_lt_ncard h2 (A, B)
      obtain ⟨j, l₂, hrot₂⟩ := hQ.exists_isRotated he₂.1
      have hAB₂ : cross2 A₂ B₂ < 0 := he₂.2
      obtain ⟨ts₂, D₂, hs₂, hc⟩ := exists_isSawtooth_of_pages hQ hg hrot₂ hAB₂
        (mem_edges_of_isRotated hrot) (fun h => hne₂ h.symm)
        (sawTeeth A B A ts D ++ sawTeeth A B A ts' D') (by
          intro U hU
          rcases List.mem_append.1 hU with hU | hU
          · exact hpage hAB hs U hU
          · exact hpage hAB hs' U hU)
      obtain ⟨R₁, R₂, hR₁, hR₂, hE₁₂⟩ := bridge hrot hAB hs hrot₂ hAB₂ hs₂
        (fun h => hne₂ h.symm)
        (fun T hT U hU => (hc U hU T (List.mem_append_left _ hT)).2)
        (fun T hT U hU => (hc U hU T (List.mem_append_left _ hT)).1)
      obtain ⟨R₁', R₂', hR₁', hR₂', hE₁₂'⟩ := bridge hrot hAB hs' hrot₂ hAB₂ hs₂
        (fun h => hne₂ h.symm)
        (fun T hT U hU => (hc U hU T (List.mem_append_right _ hT)).2)
        (fun T hT U hU => (hc U hU T (List.mem_append_right _ hT)).1)
      have hstep₂ : Q.SawStep
          (Function.update Q j (A₂ :: (sawInner A₂ B₂ ts₂ D₂ ++ B₂ :: l₂))) :=
        ⟨j, A₂, B₂, l₂, ts₂, D₂, hrot₂, hAB₂, hs₂, rfl⟩
      exact hE.trans (ih' hstep hR hR₁) (hE.trans hE₁₂ (hE.trans (ih' hstep₂ hR₂ hR₂')
        (hE.trans (hE.symm hE₁₂') (ih' hstep' hR₁' hR'))))
  -- the first steps of the two resolutions
  obtain ⟨Q₁, hstep, hres⟩ := h.exists_head hpos
  obtain ⟨Q₁', hstep', hres'⟩ := h'.exists_head hpos
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ := hstep
  obtain ⟨i', A', B', l', ts', D', hrot', hAB', hs', rfl⟩ := hstep'
  by_cases hee : (A, B) = (A', B')
  · obtain ⟨rfl, rfl⟩ : A = A' ∧ B = B' := by simpa using hee
    obtain ⟨rfl, hl⟩ := hQ.eq_of_isRotated_cons hrot hrot'
    obtain rfl : l = l' := by simpa using hl
    exact same hrot hAB hs hs' hres hres'
  · -- different edges: a sawtooth on the second edge, compatible with the first step
    obtain ⟨ts₂, D₂, hs₂, hc⟩ := exists_isSawtooth_of_pages hQ hg hrot' hAB'
      (mem_edges_of_isRotated hrot) hee (sawTeeth A B A ts D) (hpage hAB hs)
    obtain ⟨R₁, R₂, hR₁, hR₂, hE₁₂⟩ := bridge hrot hAB hs hrot' hAB' hs₂ hee
      (fun T hT U hU => (hc U hU T hT).2) (fun T hT U hU => (hc U hU T hT).1)
    exact hE.trans (ih' ⟨i, A, B, l, ts, D, hrot, hAB, hs, rfl⟩ hres hR₁)
      (hE.trans hE₁₂ (same hrot' hAB' hs₂ hs' hR₂ hres'))

/-- A sawtooth step does not change the class of a link. -/
theorem SawStep.sameClass (hE : MarkovRel E) {Q Q' : PolyLink n} (hQ : Q.Embedded)
    (hg : Q.AxisGeneric) (h : Q.SawStep Q') : SameClass E Q Q' := by
  intro R₀
  constructor
  · rintro ⟨R, hR, hER⟩
    obtain ⟨R', hR'⟩ := exists_resolves (h.embedded hQ) (h.axisGeneric hQ hg)
    exact ⟨R', hR', hE.trans (Resolves.rel hE hQ hg (hR'.head h) hR) hER⟩
  · rintro ⟨R', hR', hER'⟩
    exact ⟨R', hR'.head h, hER'⟩

/-- **Reduction of a move to positive links.**  Let a condition `S` on three points imply that
the edge between the first two is positive and that the two edges through the third are not in a
plane through the axis.  If putting a new vertex `C` with `S A B C` in between the end points of
an edge `A B`, by a subdivision or a triangle move, does not change the class of a positive
link, then it does not change the class of any link: the move commutes with a sawtooth step on
another negative edge whose triangles miss the triangle of the move. -/
theorem sameClass_insert_of_positive (hE : MarkovRel E) (S : R3 → R3 → R3 → Prop)
    (hS : ∀ A B C, S A B C → 0 < cross2 A B ∧ cross2 A C ≠ 0 ∧ cross2 C B ≠ 0)
    (base : ∀ {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3}, Q.Embedded →
      Q.Positive → (Q i).IsRotated (A :: B :: l) → S A B C →
      (C ∈ openSegment ℝ A B ∨ ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
        ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B)) →
      SameClass E Q (Function.update Q i (A :: C :: B :: l)))
    {Q : PolyLink n} {i : Fin n} {A B C : R3} {l : List R3} (hQ : Q.Embedded)
    (hg : Q.AxisGeneric) (hrot : (Q i).IsRotated (A :: B :: l)) (hABC : S A B C)
    (hm : C ∈ openSegment ℝ A B ∨ ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
      ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B)) :
    SameClass E Q (Function.update Q i (A :: C :: B :: l)) := by
  obtain ⟨k, hk⟩ : ∃ k, Q.negEdges.ncard = k := ⟨_, rfl⟩
  induction k generalizing Q i l with
  | zero =>
    have h0 : Q.negEdges = ∅ := (ncard_eq_zero Q.finite_negEdges).1 hk
    exact base hQ ((negEdges_eq_empty_iff hg).1 h0) hrot hABC hm
  | succ k ih =>
    obtain ⟨hpos, hAC, hCB⟩ := hS A B C hABC
    have hne : Q.negEdges.Nonempty := by
      rw [← ncard_pos Q.finite_negEdges]; omega
    obtain ⟨⟨A', B'⟩, he', hAB'⟩ := hne
    have hAB' : cross2 A' B' < 0 := hAB'
    have hne' : (A', B') ≠ (A, B) := by
      intro h
      obtain ⟨rfl, rfl⟩ : A' = A ∧ B' = B := by simpa using h
      linarith
    obtain ⟨j, l', hrot'⟩ := hQ.exists_isRotated he'
    have heAB : (A, B) ∈ Q.edges := mem_edges_of_isRotated hrot
    have hAB_sub : segment ℝ A B ⊆ Q.carrier := segment_subset_carrier (e := (A, B)) heAB
    have hAB'_sub : segment ℝ A' B' ⊆ Q.carrier := segment_subset_carrier (e := (A', B')) he'
    have hABne : A ≠ B := hQ.fst_ne_snd (e := (A, B)) heAB
    -- the new link
    have hQ' : Embedded (Function.update Q i (A :: C :: B :: l)) := by
      rcases hm with h | ⟨h1, h2⟩
      · exact hQ.insert_of_mem_openSegment hrot h
      · exact hQ.insert_of_triangle hrot h1 h2
    have hQ'e : ∀ e, e ∈ edges (Function.update Q i (A :: C :: B :: l)) ↔
        e = (A, C) ∨ e = (C, B) ∨ (e ∈ Q.edges ∧ e ≠ (A, B)) := fun e => mem_edges_insert hQ hrot C
    have hg' : AxisGeneric (Function.update Q i (A :: C :: B :: l)) := by
      intro e he
      rcases (hQ'e e).1 he with rfl | rfl | ⟨h, -⟩
      exacts [hAC, hCB, hg e h]
    -- the new vertex is not a vertex of the link
    have hnf : NoFold A C B := by
      rcases hm with h | ⟨h1, -⟩
      · exact noFold_of_mem_openSegment hABne h
      · exact noFold_of_not_collinear hABne h1
    have hCseg : C ∈ Q.carrier → C ∈ segment ℝ A B := by
      intro hC
      rcases hm with h | ⟨-, h2⟩
      · exact openSegment_subset_segment ℝ A B h
      · exact h2 C ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩ hC
    have hCv : ∀ k, C ∉ Q k := by
      intro k hCk
      obtain ⟨w, hw⟩ := exists_mem_edges_of_mem hCk
      rcases hQ.eq_of_mem_segment hCk heAB (hCseg (left_mem_carrier hw)) with h | h
      · exact hnf.ne_left h
      · exact hnf.ne_right h
    have hAC_not : (A, C) ∉ Q.edges := by
      rintro ⟨k, hk⟩
      exact hCv k (snd_mem_of_mem_edgeList hk)
    have hCB_not : (C, B) ∉ Q.edges := by
      rintro ⟨k, hk⟩
      exact hCv k (fst_mem_of_mem_edgeList hk)
    -- a sawtooth on the negative edge whose triangles meet the triangle of the move only in
    -- points of the link
    obtain ⟨ts, D, hs, hc⟩ : ∃ (ts : List (R3 × ℝ)) (D : R3), IsSawtooth Q A' B' ts D ∧
        ∀ τ ∈ sawTeeth A' B' A' ts D, ∀ x ∈ triangle τ.1 τ.2.2 τ.2.1, x ∈ triangle A B C →
          x ∈ Q.carrier := by
      rcases hm with h | ⟨h1, h2⟩
      · obtain ⟨ts, D, hs, -⟩ := exists_isSawtooth (Q := Q) hAB' (fun e he _ _ => hg e he)
          ∅ ∅ ∅ (by simp) ∅ isClosed_empty (by simp)
        exact ⟨ts, D, hs, fun τ _ x _ hx =>
          hAB_sub (triangle_subset_segment (openSegment_subset_segment ℝ A B h) hx)⟩
      · obtain ⟨ts, D, hs, hc⟩ := exists_isSawtooth_of_book hg hAB' hpos.ne' {(A, B, C)}
          (by
            intro t ht
            rw [Finset.mem_singleton] at ht
            subst ht
            refine ⟨⟨0, by simp⟩, ⟨1, by simp⟩, fun c hc => h1 c (by rw [← lineMap_eq]; exact hc),
              fun x hx hx' => ?_⟩
            have hxAB := h2 x hx (hAB'_sub hx')
            refine ⟨(hQ.inter (A', B') he' (A, B) heAB hne' x hx' hxAB).1, Or.inr ?_⟩
            rw [segment_eq_image_lineMap] at hxAB
            obtain ⟨c, -, hc⟩ := hxAB
            exact ⟨c, hc.symm⟩)
          ⟨(A, B, C), fun t ht hne => absurd (Finset.mem_singleton.1 ht) hne⟩
        refine ⟨ts, D, hs, fun τ hτ x hx hx' => ?_⟩
        rcases hc τ hτ (A, B, C) (Finset.mem_singleton_self _) x hx' hx with rfl | rfl
        exacts [hAB'_sub (left_mem_segment ℝ _ _), hAB'_sub (right_mem_segment ℝ _ _)]
    -- the sawtooth step on the link
    have hstep : Q.SawStep (Function.update Q j (A' :: (sawInner A' B' ts D ++ B' :: l'))) :=
      ⟨j, A', B', l', ts, D, hrot', hAB', hs, rfl⟩
    have hQ₁ := hstep.embedded hQ
    have hg₁ := hstep.axisGeneric hQ hg
    have hQ₁e := hs.edges_update hQ hrot' hAB'
    have heAB₁ :
        (A, B) ∈ edges (Function.update Q j (A' :: (sawInner A' B' ts D ++ B' :: l'))) := by
      rw [hQ₁e]
      exact Or.inr ⟨heAB, fun h => hne' h.symm⟩
    obtain ⟨i₁, l₁, hrot₁⟩ := hQ₁.exists_isRotated heAB₁
    -- the move on the link after the step
    have hm₁ : C ∈ openSegment ℝ A B ∨ ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
        ∀ x ∈ triangle A B C,
          x ∈ carrier (Function.update Q j (A' :: (sawInner A' B' ts D ++ B' :: l'))) →
          x ∈ segment ℝ A B) := by
      rcases hm with h | ⟨h1, h2⟩
      · exact Or.inl h
      · refine Or.inr ⟨h1, fun x hx hxc => ?_⟩
        rcases hs.carrier_update_subset hQ hrot' hAB' hxc with h0 | ⟨τ, hτ, hτ'⟩
        · exact h2 x hx h0
        · refine h2 x hx (hc τ hτ x ?_ hx)
          rcases hτ' with h | h
          · exact segment_left_subset_triangle _ _ _ h
          · exact segment_right_subset_triangle _ _ _ h
    have hsame₁ := ih hQ₁ hg₁ hrot₁ hm₁ (by have := hstep.ncard_negEdges hQ; omega)
    have hemb₁ : Embedded (Function.update
        (Function.update Q j (A' :: (sawInner A' B' ts D ++ B' :: l'))) i₁
        (A :: C :: B :: l₁)) := by
      rcases hm₁ with h | ⟨h1, h2⟩
      · exact hQ₁.insert_of_mem_openSegment hrot₁ h
      · exact hQ₁.insert_of_triangle hrot₁ h1 h2
    -- the sawtooth step on the new link
    have hs' : IsSawtooth (Function.update Q i (A :: C :: B :: l)) A' B' ts D :=
      ⟨hs.sorted, hs.mem_Ioo, hs.pos, fun τ hτ x hx hxc => by
        rcases carrier_insert_subset hQ hrot C hxc with h0 | h0 | h0
        · exact hs.free τ hτ x hx h0
        · exact hs.free τ hτ x hx (hc τ hτ x hx (segment_left_subset_triangle _ _ _ h0))
        · exact hs.free τ hτ x hx (hc τ hτ x hx (segment_right_subset_triangle _ _ _ h0)),
        hs.disjoint⟩
    obtain ⟨P', hP', hP'e, hP'v⟩ := hs'.exists_sawStep hQ'
      ((hQ'e _).2 (Or.inr (Or.inr ⟨he', hne'⟩))) hAB'
    -- the two results differ by a rotation
    have hrotP : Rot (Function.update
        (Function.update Q j (A' :: (sawInner A' B' ts D ++ B' :: l'))) i₁
        (A :: C :: B :: l₁)) P' := by
      refine rot_of_edges hemb₁ (hP'.embedded hQ') ?_ fun k => ?_
      · ext e
        rw [mem_edges_insert hQ₁ hrot₁ C, hP'e, hQ₁e]
        simp only [mem_union, mem_sdiff, mem_singleton_iff, hQ'e]
        have f1 : e ∈ toothEdges (sawTeeth A' B' A' ts D) → e ≠ (A, B) := by
          rintro he rfl
          exact hs.notMem_edges hAB' he heAB
        have f2 : e = (A, C) → e ≠ (A', B') := by
          rintro rfl h
          exact hAC_not (h ▸ he')
        have f3 : e = (C, B) → e ≠ (A', B') := by
          rintro rfl h
          exact hCB_not (h ▸ he')
        constructor
        · rintro (h | h | ⟨h | ⟨h, h'⟩, h''⟩)
          · exact Or.inr ⟨Or.inl h, f2 h⟩
          · exact Or.inr ⟨Or.inr (Or.inl h), f3 h⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr (Or.inr ⟨h, h''⟩), h'⟩
        · rintro (h | ⟨h | h | ⟨h, h'⟩, h''⟩)
          · exact Or.inr (Or.inr ⟨Or.inl h, f1 h⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨Or.inr ⟨h, h''⟩, h'⟩)
      · have h3 := hQ.three_le k
        match hm : Q k, h3 with
        | v :: _, _ =>
          have hv : v ∈ Q k := by rw [hm]; simp
          exact ⟨v, by simpa using mem_update_mid hrot₁ [C] (mem_update_mid hrot' _ hv),
            hP'v k v (by simpa using mem_update_mid hrot [C] hv)⟩
    exact (SawStep.sameClass hE hQ hg hstep).trans (hsame₁.trans
      ((hrotP.sameClass hE hemb₁).trans (SawStep.sameClass hE hQ' hg' hP').symm))

/-- Subdividing a positive edge does not change the class of a link. -/
theorem sameClass_of_subdiv (hE : MarkovRel E) {Q : PolyLink n} {i : Fin n} {A B C : R3}
    {l : List R3} (hQ : Q.Embedded) (hg : Q.AxisGeneric) (hrot : (Q i).IsRotated (A :: B :: l))
    (hpos : 0 < cross2 A B) (hC : C ∈ openSegment ℝ A B) :
    SameClass E Q (Function.update Q i (A :: C :: B :: l)) := by
  have hsign : ∀ A B C : R3, 0 < cross2 A B ∧ C ∈ openSegment ℝ A B →
      0 < cross2 A C ∧ 0 < cross2 C B := by
    rintro A B C ⟨h1, h2⟩
    obtain ⟨m, hm0, hm1, rfl⟩ := mem_openSegment_iff.1 h2
    rw [cross2_line_right, cross2_line_left]
    exact ⟨mul_pos hm0 h1, mul_pos (by linarith) h1⟩
  refine sameClass_insert_of_positive hE
    (fun A B C => 0 < cross2 A B ∧ C ∈ openSegment ℝ A B)
    (fun A B C h => ⟨h.1, (hsign A B C h).1.ne', (hsign A B C h).2.ne'⟩) ?_ hQ hg hrot
    ⟨hpos, hC⟩ (Or.inl hC)
  intro Q i A B C l hQ hQpos hrot hABC _
  have hpos' : Positive (Function.update Q i (A :: C :: B :: l)) := by
    intro e he
    rcases (mem_edges_insert hQ hrot C).1 he with rfl | rfl | ⟨h, -⟩
    exacts [(hsign A B C hABC).1, (hsign A B C hABC).2, hQpos e h]
  exact hQpos.sameClass hE hpos' (hE.subdiv hQ hQpos ⟨i, A, B, C, l, hrot, hABC.2, rfl⟩)

/-- A triangle move that replaces an edge of a positive link by two positive edges gives a
related link: subdivide the edge and slide the new vertex to its place. -/
theorem MarkovRel.of_triMove_pos (hE : MarkovRel E) {Q : PolyLink n} {i : Fin n} {A B C : R3}
    {l : List R3} (hQ : Q.Embedded) (hQpos : Q.Positive) (hrot : (Q i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B) (hAC : 0 < cross2 A C)
    (hCB : 0 < cross2 C B) : E Q (Function.update Q i (A :: C :: B :: l)) := by
  have hAB : 0 < cross2 A B := hQpos (A, B) (mem_edges_of_isRotated hrot)
  have hpos' : Positive (Function.update Q i (A :: C :: B :: l)) := by
    intro e he
    rcases (mem_edges_insert hQ hrot C).1 he with rfl | rfl | ⟨h, -⟩
    exacts [hAC, hCB, hQpos e h]
  have hM : AffineMap.lineMap A B (1 / 2 : ℝ) ∈ openSegment ℝ A B := by
    rw [lineMap_eq]
    exact mem_openSegment_iff.2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩
  have hQM := hQ.insert_of_mem_openSegment hrot hM
  have hposM :
      Positive (Function.update Q i (A :: AffineMap.lineMap A B (1 / 2 : ℝ) :: B :: l)) := by
    intro e he
    rcases (mem_edges_insert hQ hrot _).1 he with rfl | rfl | ⟨h, -⟩
    · have := cross2_lineMap_lineMap A B 0 (1 / 2)
      simp only [AffineMap.lineMap_apply_zero] at this
      rw [this]
      linarith
    · rw [cross2_lineMap_left]
      linarith
    · exact hQpos e h
  refine hE.trans (hE.subdiv hQ hQpos ⟨i, A, B, _, l, hrot, hM, rfl⟩)
    (hE.slide hQM hposM hpos' ⟨i, A, AffineMap.lineMap A B (1 / 2 : ℝ), C, B, l, ?_, ?_, ?_⟩)
  · rw [Function.update_self]
  · intro τ hτ
    rw [Function.update_idem]
    exact hQ.insert_lineMap hrot hC hfree hM hτ
  · rw [Function.update_idem]

/-- A positive link that is related to the result of a sawtooth step on another link, up to a
rotation of the vertex lists, has the same class as that link. -/
theorem Positive.sameClass_of_sawStep (hE : MarkovRel E) {Q Q' P P' : PolyLink n}
    (hQpos : Q.Positive) (hQ' : Q'.Embedded) (hg' : Q'.AxisGeneric) (hEP : E Q P)
    (hPpos : P.Positive) (hstep : Q'.SawStep P') (hrot : P'.Rot P) : SameClass E Q Q' := by
  have hP'pos : P'.Positive := hrot.symm.positive hPpos
  have hE' : E P' P := hE.rot (hstep.embedded hQ') hP'pos hrot
  have hres : Q'.Resolves P' := ⟨Relation.ReflTransGen.single hstep, hP'pos⟩
  intro R₀
  rw [hQpos.class_iff]
  constructor
  · intro h
    exact ⟨P', hres, hE.trans hE' (hE.trans (hE.symm hEP) h)⟩
  · rintro ⟨R, hR, hER⟩
    exact hE.trans hEP (hE.trans (hE.symm hE')
      (hE.trans (Resolves.rel hE hQ' hg' hres hR) hER))

/-- **A triangle move on a positive edge does not change the class of a link**, when at most one
of the two new edges is negative and none of them lies in a plane through the axis. -/
theorem sameClass_of_triMove (hE : MarkovRel E) {Q : PolyLink n} {i : Fin n} {A B C : R3}
    {l : List R3} (hQ : Q.Embedded) (hg : Q.AxisGeneric) (hrot : (Q i).IsRotated (A :: B :: l))
    (hpos : 0 < cross2 A B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hfree : ∀ x ∈ triangle A B C, x ∈ Q.carrier → x ∈ segment ℝ A B) (hAC : cross2 A C ≠ 0)
    (hCB : cross2 C B ≠ 0) (hsign : 0 < cross2 A C ∨ 0 < cross2 C B) :
    SameClass E Q (Function.update Q i (A :: C :: B :: l)) := by
  refine sameClass_insert_of_positive hE
    (fun A B C => 0 < cross2 A B ∧ cross2 A C ≠ 0 ∧ cross2 C B ≠ 0 ∧
      (0 < cross2 A C ∨ 0 < cross2 C B))
    (fun A B C h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ hQ hg hrot ⟨hpos, hAC, hCB, hsign⟩
    (Or.inr ⟨hC, hfree⟩)
  clear hsign hCB hAC hfree hC hpos hrot hg hQ
  intro Q i A B C l hQ hQpos hrot hABC hm
  obtain ⟨hAB, hAC, hCB, hsign⟩ := hABC
  have hg : Q.AxisGeneric := fun e he => (hQpos e he).ne'
  have hQ' : Embedded (Function.update Q i (A :: C :: B :: l)) := by
    rcases hm with h | ⟨h1, h2⟩
    · exact hQ.insert_of_mem_openSegment hrot h
    · exact hQ.insert_of_triangle hrot h1 h2
  have hg' : AxisGeneric (Function.update Q i (A :: C :: B :: l)) := by
    intro e he
    rcases (mem_edges_insert hQ hrot C).1 he with rfl | rfl | ⟨h, -⟩
    exacts [hAC, hCB, hg e h]
  have hposof : 0 < cross2 A C → 0 < cross2 C B →
      Positive (Function.update Q i (A :: C :: B :: l)) := by
    intro h1 h2 e he
    rcases (mem_edges_insert hQ hrot C).1 he with rfl | rfl | ⟨h, -⟩
    exacts [h1, h2, hQpos e h]
  rcases hm with h | ⟨hC, hfree⟩
  · -- a subdivision
    obtain ⟨m, hm0, hm1, rfl⟩ := mem_openSegment_iff.1 h
    have h1 : 0 < cross2 A (A + m • (B - A)) := by
      rw [cross2_line_right]; exact mul_pos hm0 hAB
    have h2 : 0 < cross2 (A + m • (B - A)) B := by
      rw [cross2_line_left]; exact mul_pos (by linarith) hAB
    exact hQpos.sameClass hE (hposof h1 h2) (hE.subdiv hQ hQpos ⟨i, A, B, _, l, hrot, h, rfl⟩)
  rcases lt_or_gt_of_ne hAC with hAC' | hAC'
  · -- the new edge `A C` is negative: the fan from `B`
    have hCB' : 0 < cross2 C B := hsign.resolve_left (not_lt.2 hAC'.le)
    obtain ⟨ts, D, hs, -, -, hap⟩ := exists_isSawtooth
      (Q := Function.update Q i (A :: C :: B :: l)) hAC' (fun e he _ _ => hg' e he)
      ∅ ∅ ∅ (by simp) {B} isClosed_empty (by simp)
    have hfan := hs.fan_of_apex_left hAC'
      (fun D' hD' => (hap D' hD').1 B (Finset.mem_singleton_self B))
    obtain ⟨hE₂, hpos₂⟩ := hE.of_stabChain
      (fan_left hQ hg hrot hAB hAC' hCB' hC hfree hs hfan) hQ hQpos
    refine hQpos.sameClass_of_sawStep hE hQ' hg' hE₂ hpos₂
      ⟨i, A, C, B :: l, ts, D, by rw [Function.update_self], hAC', hs, rfl⟩ ?_
    rw [Function.update_idem]
    exact Rot.refl _
  · rcases lt_or_gt_of_ne hCB with hCB' | hCB'
    · -- the new edge `C B` is negative: the fan from `A`
      obtain ⟨ts, D, hs, -, -, hap⟩ := exists_isSawtooth
        (Q := Function.update Q i (A :: C :: B :: l)) hCB' (fun e he _ _ => hg' e he)
        ∅ ∅ ∅ (by simp) {A} isClosed_empty (by simp)
      have hfan := hs.fan_of_apex_right hCB'
        (fun D' hD' => (hap D' hD').1 A (Finset.mem_singleton_self A))
      obtain ⟨hE₂, hpos₂⟩ := hE.of_stabChain
        (fan_right hQ hg hrot hAB hAC' hCB' hC hfree hs hfan) hQ hQpos
      have hrotCB : (Function.update Q i (A :: C :: B :: l) i).IsRotated
          (C :: B :: (l ++ [A])) :=
        isRotated_mid (pre := [A]) (by rw [Function.update_self]; exact List.IsRotated.refl _)
      refine hQpos.sameClass_of_sawStep hE hQ' hg' hE₂ hpos₂
        ⟨i, C, B, l ++ [A], ts, D, hrotCB, hCB', hs, rfl⟩ ?_
      rw [Function.update_idem]
      refine rot_update Q i ?_
      have h1 : C :: (sawInner C B ts D ++ B :: (l ++ [A])) =
          (C :: (sawInner C B ts D ++ B :: l)) ++ [A] := by simp
      rw [h1]
      exact (List.isRotated_append (l := [A]) (l' := C :: (sawInner C B ts D ++ B :: l))).symm
    · -- both new edges are positive
      exact hQpos.sameClass hE (hposof hAC' hCB')
        (hE.of_triMove_pos hQ hQpos hrot hC hfree hAC' hCB')

end PolyLink
