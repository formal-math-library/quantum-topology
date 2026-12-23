/-
Markov's theorem for polygonal links: continuous families of polygonal links.
-/
import Canon.Lemmas.PLMarkov.Generic

/-!
# Continuous families of polygonal links

A family of polygonal links over a topological space is continuous when the numbers of vertices
do not depend on the parameter and every vertex depends continuously on it.
-/

open Set Filter Topology

namespace PolyLink

variable {n : ℕ} {X : Type*} [TopologicalSpace X]

/-- A continuous family of vertex lists: all lists have the same length, and every entry depends
continuously on the parameter. -/
def ContList (L : X → List R3) : Prop :=
  (∀ p q, (L p).length = (L q).length) ∧ ∀ k, Continuous fun p => (L p).getD k 0

/-- A constant family of vertex lists is continuous. -/
theorem ContList.const (l : List R3) : ContList fun _ : X => l :=
  ⟨fun _ _ => rfl, fun _ => continuous_const⟩

/-- Putting a continuously moving vertex in front of a continuous family of vertex lists. -/
theorem ContList.cons {f : X → R3} {L : X → List R3} (hf : Continuous f) (hL : ContList L) :
    ContList fun p => f p :: L p := by
  refine ⟨fun p q => by simp [hL.1 p q], fun k => ?_⟩
  cases k with
  | zero => simpa using hf
  | succ k => simpa using hL.2 k

/-- Concatenation of two continuous families of vertex lists. -/
theorem ContList.append {L M : X → List R3} (hL : ContList L) (hM : ContList M) :
    ContList fun p => L p ++ M p := by
  refine ⟨fun p q => by simp [hL.1 p q, hM.1 p q], fun k => ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p₀⟩⟩
  · exact continuous_of_discreteTopology
  · by_cases hk : k < (L p₀).length
    · have h : (fun p => (L p ++ M p).getD k 0) = fun p => (L p).getD k 0 := by
        funext p
        have hk' : k < (L p).length := by rw [hL.1 p p₀]; exact hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk']
      rw [h]
      exact hL.2 k
    · have h : (fun p => (L p ++ M p).getD k 0) = fun p => (M p).getD (k - (L p₀).length) 0 := by
        funext p
        have hk' : (L p).length ≤ k := by rw [hL.1 p p₀]; exact not_lt.1 hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hk', hL.1 p p₀]
      rw [h]
      exact hM.2 _

/-- Reparametrisation of a continuous family of vertex lists. -/
theorem ContList.comp {Y : Type*} [TopologicalSpace Y] {L : X → List R3} (hL : ContList L)
    {f : Y → X} (hf : Continuous f) : ContList fun y => L (f y) :=
  ⟨fun _ _ => hL.1 _ _, fun k => (hL.2 k).comp hf⟩

/-- Dropping the first entries of a continuous family of vertex lists. -/
theorem ContList.drop {L : X → List R3} (hL : ContList L) (j : ℕ) :
    ContList fun p => (L p).drop j := by
  refine ⟨fun p q => by simp [hL.1 p q], fun k => ?_⟩
  have h : (fun p => ((L p).drop j).getD k 0) = fun p => (L p).getD (j + k) 0 := by
    funext p
    simp [List.getD_eq_getElem?_getD]
  rw [h]
  exact hL.2 _

/-- Rotating a continuous family of vertex lists. -/
theorem ContList.rotate {L : X → List R3} (hL : ContList L) (r : ℕ) :
    ContList fun p => (L p).rotate r := by
  refine ⟨fun p q => by simp [hL.1 p q], fun k => ?_⟩
  rcases isEmpty_or_nonempty X with hX | ⟨⟨p₀⟩⟩
  · exact continuous_of_discreteTopology
  · by_cases hk : k < (L p₀).length
    · have h : (fun p => ((L p).rotate r).getD k 0) =
          fun p => (L p).getD ((k + r) % (L p₀).length) 0 := by
        funext p
        have hk' : k < (L p).length := by rw [hL.1 p p₀]; exact hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_rotate hk', hL.1 p p₀]
      rw [h]
      exact hL.2 _
    · have h : (fun p => ((L p).rotate r).getD k 0) = fun _ => (0 : R3) := by
        funext p
        have hk' : ((L p).rotate r).length ≤ k := by
          rw [List.length_rotate, hL.1 p p₀]
          exact not_lt.1 hk
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk']
      rw [h]
      exact continuous_const

/-- A continuous family of vertex lists that is, at one parameter, a rotation of a list
`A₀ :: B₀ :: l₀`, is for all parameters a rotation of lists `A p :: B p :: l p` that depend
continuously on the parameter and give the list `A₀ :: B₀ :: l₀` at the given parameter. -/
theorem ContList.exists_isRotated {L : X → List R3} (hL : ContList L) {p₀ : X} {A₀ B₀ : R3}
    {l₀ : List R3} (h : (L p₀).IsRotated (A₀ :: B₀ :: l₀)) :
    ∃ (A B : X → R3) (l : X → List R3), Continuous A ∧ Continuous B ∧ ContList l ∧
      A p₀ = A₀ ∧ B p₀ = B₀ ∧ l p₀ = l₀ ∧ ∀ p, (L p).IsRotated (A p :: B p :: l p) := by
  obtain ⟨r, hr⟩ := h
  have hM := hL.rotate r
  refine ⟨fun p => ((L p).rotate r).getD 0 0, fun p => ((L p).rotate r).getD 1 0,
    fun p => ((L p).rotate r).drop 2, hM.2 0, hM.2 1, hM.drop 2, by simp [hr], by simp [hr],
    by simp [hr], fun p => ⟨r, ?_⟩⟩
  have hlen : ((L p).rotate r).length = l₀.length + 2 := by
    have h1 := hM.1 p p₀
    simp only [hr] at h1
    simpa using h1
  match hm : (L p).rotate r, hlen with
  | a :: b :: t, _ => simp [hm]
  | [a], h1 => simp at h1
  | [], h1 => simp at h1

/-- A continuous family of polygonal links: every component is a continuous family of vertex
lists. -/
def ContFamily (Q : X → PolyLink n) : Prop := ∀ i, ContList fun p => Q p i

/-- A constant family of polygonal links is continuous. -/
theorem ContFamily.const (P : PolyLink n) : ContFamily fun _ : X => P :=
  fun i => ContList.const (P i)

/-- Replacing one component of a continuous family of polygonal links by a continuous family of
vertex lists. -/
theorem ContFamily.update {Q : X → PolyLink n} (hQ : ContFamily Q) (i : Fin n)
    {L : X → List R3} (hL : ContList L) : ContFamily fun p => Function.update (Q p) i (L p) := by
  intro j
  by_cases hj : j = i
  · subst hj
    simpa using hL
  · simpa [Function.update_of_ne hj] using hQ j

/-- Reparametrisation of a continuous family of polygonal links. -/
theorem ContFamily.comp {Y : Type*} [TopologicalSpace Y] {Q : X → PolyLink n}
    (hQ : ContFamily Q) {f : Y → X} (hf : Continuous f) : ContFamily fun y => Q (f y) :=
  fun i => (hQ i).comp hf

/-- In a continuous family of polygonal links, the links near a given one have their vertices
within any given margin of its vertices. -/
theorem ContFamily.eventually_dist_lt {Q : X → PolyLink n} (hQ : ContFamily Q) (p₀ : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ (i : Fin n) (j : ℕ) (h : j < (Q p₀ i).length) (h' : j < (Q p i).length),
      dist ((Q p i)[j]) ((Q p₀ i)[j]) < ε := by
  have key : ∀ᶠ p in 𝓝 p₀, ∀ i : Fin n, ∀ j ∈ Finset.range (Q p₀ i).length,
      dist ((Q p i).getD j 0) ((Q p₀ i).getD j 0) < ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all_finset]
    intro j _
    exact ((hQ i).2 j).continuousAt (Metric.ball_mem_nhds _ hε)
  filter_upwards [key] with p hp i j h h'
  have := hp i j (Finset.mem_range.2 h)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem?_eq_getElem h']
    using this

/-- **Embeddedness is open in continuous families.**  In a continuous family of polygonal links,
the links near an embedded one are embedded. -/
theorem ContFamily.eventually_embedded {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (h : (Q p₀).Embedded) : ∀ᶠ p in 𝓝 p₀, (Q p).Embedded := by
  obtain ⟨ε, hε, hball⟩ := h.exists_pos_forall_embedded
  filter_upwards [hQ.eventually_dist_lt p₀ hε] with p hp
  exact hball (Q p) (fun i => (hQ i).1 p p₀) fun i j h h' => hp i j h h'

/-- A chain of slides between positive configurations of shape `k`, starting at an embedded one,
relates the polygonal links of its two ends by every Markov relation. -/
theorem MarkovRel.of_positiveChain {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {k : Fin n → ℕ} (hk : ∀ i, 3 ≤ k i) {v w : (Σ i, Fin (k i)) → R3}
    (h : Relation.ReflTransGen (Config.PositiveSlide (shapeNext k)) v w)
    (hv : (ofVertices k v).Embedded) (hpos : (ofVertices k v).Positive) :
    E (ofVertices k v) (ofVertices k w) := by
  induction h with
  | refl => exact hE.refl hv hpos
  | tail _ hstep ih => exact hE.trans ih (hE.of_positiveSlide hk hstep)

/-- **Links near a positive embedded link are related to it.**  Around an embedded positive
polygonal link there is a margin such that every polygonal link with the same numbers of vertices
whose vertices lie within the margin of the corresponding vertices is embedded, positive, and
related to the given link by every Markov relation: the vertices can be moved one after the
other. -/
theorem MarkovRel.exists_pos_forall_rel {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {R : PolyLink n} (hR : R.Embedded) (hpos : R.Positive) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R' : PolyLink n, (∀ i, (R' i).length = (R i).length) →
      (∀ (i : Fin n) (j : ℕ) (h : j < (R i).length) (h' : j < (R' i).length),
        dist ((R' i)[j]) ((R i)[j]) < ε) → R'.Embedded ∧ R'.Positive ∧ E R R' := by
  have hk3 : ∀ i, 3 ≤ (R i).length := hR.three_le
  have hRv : ofVertices (fun i => (R i).length) R.vertex = R := ofVertices_vertex R
  have hemb : Reidemeister.IsEmbedded (shapeNext fun i => (R i).length) R.vertex := by
    have h := hR
    rw [← hRv] at h
    exact (embedded_ofVertices_iff.1 h).2
  have hposv : Config.IsPositive (shapeNext fun i => (R i).length) R.vertex := by
    rw [Config.isPositive_shapeNext_iff, hRv]
    exact hpos
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1
    (Reidemeister.isOpen_setOf_isEmbedded (E := R3) (shapeNext_injective fun i => (R i).length))
    R.vertex hemb
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hposv.exists_ball
  have hball : ∀ u : (Σ i, Fin (R i).length) → R3,
      (∀ b, dist (u b) (R.vertex b) < min δ₁ δ₂) →
      Reidemeister.IsEmbedded (shapeNext fun i => (R i).length) u ∧
        Config.IsPositive (shapeNext fun i => (R i).length) u := fun u hu =>
    ⟨hb₁ (Metric.mem_ball.2 ((dist_pi_lt_iff hδ₁).2 fun b =>
      lt_of_lt_of_le (hu b) (min_le_left _ _))),
      hb₂ u fun b => lt_of_lt_of_le (hu b) (min_le_right _ _)⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun R' hlen hdist => ?_⟩
  set v' : (Σ i, Fin (R i).length) → R3 := fun p =>
    (R' p.1)[p.2.val]'(by rw [hlen]; exact p.2.isLt) with hv'
  have h1 : ofVertices (fun i => (R i).length) v' = R' := by
    funext i
    apply List.ext_getElem
    · simp [ofVertices, hlen]
    · intro j h1 h2
      simp [ofVertices, hv']
  have hdv : ∀ b, dist (v' b) (R.vertex b) < min δ₁ δ₂ := by
    rintro ⟨i, j⟩
    exact hdist i j.val j.isLt (by rw [hlen]; exact j.isLt)
  have hchain : Relation.ReflTransGen (Config.PositiveSlide (shapeNext fun i => (R i).length))
      R.vertex v' :=
    Config.exists_positiveChain_of_ball hball
      (fun b => by rw [dist_self]; exact lt_min hδ₁ hδ₂) hdv
  have hrel : E (ofVertices (fun i => (R i).length) R.vertex)
      (ofVertices (fun i => (R i).length) v') :=
    hE.of_positiveChain hk3 hchain (by rw [hRv]; exact hR) (by rw [hRv]; exact hpos)
  rw [hRv, h1] at hrel
  refine ⟨?_, ?_, hrel⟩
  · rw [← h1]
    exact embedded_ofVertices_iff.2 ⟨hk3, (hball v' hdv).1⟩
  · rw [← h1]
    exact Config.isPositive_shapeNext_iff.1 (hball v' hdv).2

/-- In a continuous family of polygonal links, the links near a positive embedded one are
embedded, positive, and related to it by every Markov relation. -/
theorem ContFamily.eventually_rel {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {R : X → PolyLink n} (hR : ContFamily R) {p₀ : X} (hemb : (R p₀).Embedded)
    (hpos : (R p₀).Positive) :
    ∀ᶠ p in 𝓝 p₀, (R p).Embedded ∧ (R p).Positive ∧ E (R p₀) (R p) := by
  obtain ⟨ε, hε, hball⟩ := hE.exists_pos_forall_rel hemb hpos
  filter_upwards [hR.eventually_dist_lt p₀ hε] with p hp
  exact hball (R p) (fun i => (hR i).1 p p₀) fun i j h h' => hp i j h h'

end PolyLink
