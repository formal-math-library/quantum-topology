/-
The transverse Markov theorem for polygonal links: transverse sawtooth steps.
-/
import Canon.Lemmas.PLMarkov.Transverse.Apex

/-!
# Transverse sawtooth steps

A transverse sawtooth step keeps a link embedded, transverse, in general position with respect
to the axis and acyclic, and removes one negative edge; two steps on different edges commute.

* `PolyLink.not_shades_of_above`, `PolyLink.not_shades_of_below`: a negative edge shades no
  edge that lies above or below it.
* `PolyLink.IsTransSawtooth.transverse_update`, `PolyLink.TStep.embedded`,
  `PolyLink.TStep.transverse`, `PolyLink.TStep.acyclic`: what steps keep.
* `PolyLink.Rot.tStep`, `PolyLink.Rot.tResolves`: steps of rotated links.
* `PolyLink.IsTransSawtooth.tStep_comm`: steps on different edges commute.
-/

open Set Knot

namespace PolyLink

variable {n : ℕ}

/-! ### Transverse links -/

/-- A link rotated from a transverse link is transverse. -/
theorem Rot.transverse {P P' : PolyLink n} (h : P.Rot P') (hP : P.Transverse) : P'.Transverse :=
  fun e he => hP e (h.edges_eq ▸ he)

/-- A link rotated from a braided link is braided. -/
theorem Rot.braided {P P' : PolyLink n} (h : P.Rot P') (hP : P.Braided) : P'.Braided :=
  ⟨h.embedded hP.embedded, h.positive hP.positive, h.transverse hP.transverse⟩

/-- A positive link is in general position with respect to the axis. -/
theorem Positive.axisGeneric {P : PolyLink n} (h : P.Positive) : P.AxisGeneric :=
  fun e he => (h e he).ne'

/-- A positive link has no negative edge. -/
theorem Positive.negEdges_eq_empty {P : PolyLink n} (h : P.Positive) : P.negEdges = ∅ :=
  eq_empty_of_forall_notMem fun _ he => not_lt.2 (h _ he.1).le he.2

/-- A positive link is acyclic. -/
theorem Positive.acyclic {P : PolyLink n} (h : P.Positive) : P.Acyclic :=
  ⟨fun _ => 0, fun _ hU => by simp [h.negEdges_eq_empty] at hU⟩

/-! ### Shading -/

/-- A point of a segment has a height between those of the ends. -/
theorem height_mem_of_mem_segment {A B x : R3} (h : A 2 ≤ B 2) (hx : x ∈ segment ℝ A B) :
    A 2 ≤ x 2 ∧ x 2 ≤ B 2 := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [lineMap_height]
  constructor
  · nlinarith [ht.1]
  · nlinarith [ht.2]

/-- A point of a rising segment at the height of its lower end is this end. -/
theorem eq_left_of_mem_segment_of_height {A B x : R3} (h : A 2 < B 2) (hx : x ∈ segment ℝ A B)
    (hx2 : x 2 ≤ A 2) : x = A := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [lineMap_height] at hx2
  obtain rfl : t = 0 := by nlinarith [ht.1]
  simp

/-- A point of a rising segment at the height of its upper end is this end. -/
theorem eq_right_of_mem_segment_of_height {A B x : R3} (h : A 2 < B 2) (hx : x ∈ segment ℝ A B)
    (hx2 : B 2 ≤ x 2) : x = B := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rw [lineMap_height] at hx2
  obtain rfl : t = 1 := by nlinarith [ht.2]
  simp

/-- A point off the axis coincides with no proper multiple of itself. -/
theorem not_coincides_self {p : R3} {σ : ℝ} (hp : p 0 ≠ 0 ∨ p 1 ≠ 0) (hσ : σ < 1) :
    ¬ Coincides p p σ := by
  rintro ⟨-, h0, h1⟩
  rcases hp with hp | hp
  · apply hp
    nlinarith
  · apply hp
    nlinarith

/-- A rising segment skew to the axis does not shade itself. -/
theorem not_shades_self {U : R3 × R3} (hU : cross2 U.1 U.2 ≠ 0) (hz : U.1 2 < U.2 2) :
    ¬ Shades U U := by
  rintro ⟨t, -, σ, hσ, x, hx, hco⟩
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨s, -, rfl⟩ := hx
  have hts : s = t := by
    by_contra hne
    exact lineMap_height_ne hz hne hco.1
  subst hts
  exact not_coincides_self (lineMap_off_axis hU s) hσ.2 hco

/-- A rising segment does not shade a rising segment that starts where it ends or lies strictly
above it. -/
theorem not_shades_of_above {V U : R3 × R3} (hU : cross2 U.1 U.2 ≠ 0) (hzU : U.1 2 < U.2 2)
    (hzV : V.1 2 < V.2 2) (h : V.2 = U.1 ∨ V.2 2 < U.1 2) : ¬ Shades V U := by
  rintro ⟨t, ht, σ, hσ, x, hx, hco⟩
  have hp : (AffineMap.lineMap U.1 U.2 t : R3) ∈ segment ℝ U.1 U.2 :=
    lineMap_mem_segment ℝ _ _ ht
  have h1 := (height_mem_of_mem_segment hzV.le hx).2
  have h2 := (height_mem_of_mem_segment hzU.le hp).1
  have hxp := hco.1
  rcases h with h | h
  · rw [h] at h1
    have hpU := eq_left_of_mem_segment_of_height hzU hp (by linarith)
    have hxV := eq_right_of_mem_segment_of_height hzV hx (by rw [h]; linarith)
    rw [hpU, hxV, h] at hco
    exact not_coincides_self (by simpa using lineMap_off_axis hU 0) hσ.2 hco
  · linarith

/-- A rising segment does not shade a rising segment that ends where it starts or lies strictly
below it. -/
theorem not_shades_of_below {V U : R3 × R3} (hU : cross2 U.1 U.2 ≠ 0) (hzU : U.1 2 < U.2 2)
    (hzV : V.1 2 < V.2 2) (h : U.2 = V.1 ∨ U.2 2 < V.1 2) : ¬ Shades V U := by
  rintro ⟨t, ht, σ, hσ, x, hx, hco⟩
  have hp : (AffineMap.lineMap U.1 U.2 t : R3) ∈ segment ℝ U.1 U.2 :=
    lineMap_mem_segment ℝ _ _ ht
  have h1 := (height_mem_of_mem_segment hzV.le hx).1
  have h2 := (height_mem_of_mem_segment hzU.le hp).2
  have hxp := hco.1
  rcases h with h | h
  · rw [← h] at h1
    have hpU := eq_right_of_mem_segment_of_height hzU hp (by linarith)
    have hxV := eq_left_of_mem_segment_of_height hzV hx (by rw [← h]; linarith)
    rw [hpU, hxV, ← h] at hco
    exact not_coincides_self (by simpa using lineMap_off_axis hU 1) hσ.2 hco
  · linarith

/-! ### Steps -/

section Step

variable {Q : PolyLink n} {i : Fin n} {A B : R3} {l : List R3} {ts : List (R3 × ℝ)} {D : R3}

/-- After a transverse sawtooth step the link is transverse. -/
theorem IsTransSawtooth.transverse_update (hs : IsTransSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hT : Q.Transverse) (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) :
    Transverse (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) := by
  intro e he
  rw [hs.isSawtooth.edges_update hQ hrot hAB] at he
  rcases he with ⟨T, hT', rfl | rfl⟩ | he
  · exact (hs.transverse T hT').1
  · exact (hs.transverse T hT').2
  · exact hT e he.1

/-- A transverse sawtooth on an edge of a link is one for every link with the same point set. -/
theorem IsTransSawtooth.congr_carrier {Q' : PolyLink n} (hs : IsTransSawtooth Q A B ts D)
    (h : Q'.carrier = Q.carrier) : IsTransSawtooth Q' A B ts D :=
  ⟨hs.isSawtooth.congr_carrier h, hs.transverse⟩

end Step

/-- A transverse sawtooth step is a sawtooth step. -/
theorem TStep.sawStep {Q Q' : PolyLink n} (h : Q.TStep Q') : Q.SawStep Q' := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, -, rfl⟩ := h
  exact ⟨i, A, B, l, ts, D, hrot, hAB, hs.isSawtooth, rfl⟩

/-- A transverse sawtooth step keeps a link embedded. -/
theorem TStep.embedded {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Embedded) : Q'.Embedded :=
  h.sawStep.embedded hQ

/-- A transverse sawtooth step keeps a link in general position with respect to the axis. -/
theorem TStep.axisGeneric {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Embedded)
    (hg : Q.AxisGeneric) : Q'.AxisGeneric :=
  h.sawStep.axisGeneric hQ hg

/-- A transverse sawtooth step keeps a link transverse. -/
theorem TStep.transverse {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Embedded)
    (hT : Q.Transverse) : Q'.Transverse := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, -, rfl⟩ := h
  exact hs.transverse_update hQ hT hrot hAB

/-- A transverse sawtooth step makes no new negative edge. -/
theorem TStep.negEdges_subset {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Embedded) :
    Q'.negEdges ⊆ Q.negEdges := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, -, rfl⟩ := h
  rw [hs.isSawtooth.negEdges_update hQ hrot hAB]
  exact sdiff_subset

/-- A transverse sawtooth step keeps a link acyclic. -/
theorem TStep.acyclic {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Embedded) (ha : Q.Acyclic) :
    Q'.Acyclic := by
  obtain ⟨rank, hrank⟩ := ha
  have hsub := h.negEdges_subset hQ
  exact ⟨rank, fun U hU V hV => hrank U (hsub hU) V (hsub hV)⟩

/-- The hypotheses on links of the transverse calculus. -/
structure Admissible (Q : PolyLink n) : Prop where
  /-- The link is embedded. -/
  embedded : Q.Embedded
  /-- Every edge is transverse. -/
  transverse : Q.Transverse
  /-- No edge lies in a plane through the axis. -/
  axisGeneric : Q.AxisGeneric
  /-- The negative edges can be ranked. -/
  acyclic : Q.Acyclic

/-- A braided link is admissible. -/
theorem Braided.admissible {P : PolyLink n} (h : P.Braided) : P.Admissible :=
  ⟨h.embedded, h.transverse, h.positive.axisGeneric, h.positive.acyclic⟩

/-- A transverse sawtooth step keeps a link admissible. -/
theorem TStep.admissible {Q Q' : PolyLink n} (h : Q.TStep Q') (hQ : Q.Admissible) :
    Q'.Admissible :=
  ⟨h.embedded hQ.embedded, h.transverse hQ.embedded hQ.transverse,
    h.axisGeneric hQ.embedded hQ.axisGeneric, h.acyclic hQ.embedded hQ.acyclic⟩

/-- A negative edge of a transverse link rises. -/
theorem Transverse.height_lt {Q : PolyLink n} (hT : Q.Transverse) {U : R3 × R3}
    (hU : U ∈ Q.negEdges) : U.1 2 < U.2 2 :=
  height_lt_of_clockwise (hT U hU.1) hU.2.le

/-- Transverse sawtooth steps keep a link admissible. -/
theorem Admissible.of_reflTransGen {Q R : PolyLink n} (hQ : Q.Admissible)
    (h : Relation.ReflTransGen TStep Q R) : R.Admissible := by
  induction h with
  | refl => exact hQ
  | tail _ hstep ih => exact hstep.admissible ih

/-- A resolution of an admissible link is braided. -/
theorem TResolves.braided {Q R : PolyLink n} (h : Q.TResolves R) (hQ : Q.Admissible) :
    R.Braided :=
  have hR := hQ.of_reflTransGen h.1
  ⟨hR.embedded, h.2, hR.transverse⟩

/-- A resolution of a link with a first step. -/
theorem TResolves.head {Q Q₁ R : PolyLink n} (h : Q.TStep Q₁) (hR : Q₁.TResolves R) :
    Q.TResolves R :=
  ⟨hR.1.head h, hR.2⟩

/-- A positive link resolves itself. -/
theorem Positive.tResolves {P : PolyLink n} (h : P.Positive) : P.TResolves P :=
  ⟨Relation.ReflTransGen.refl, h⟩

/-- A link rotated from one whose edge is unshaded has this edge unshaded. -/
theorem Rot.unshaded {Q Q' : PolyLink n} (h : Q.Rot Q') {U : R3 × R3} (hU : Q.Unshaded U) :
    Q'.Unshaded U :=
  fun V hV => hU V ⟨h.edges_eq ▸ hV.1, hV.2⟩

/-- A link rotated from an admissible link is admissible. -/
theorem Rot.admissible {Q Q' : PolyLink n} (h : Q.Rot Q') (hQ : Q.Admissible) :
    Q'.Admissible := by
  refine ⟨h.embedded hQ.embedded, h.transverse hQ.transverse, h.axisGeneric hQ.axisGeneric, ?_⟩
  obtain ⟨rank, hrank⟩ := hQ.acyclic
  have he : Q'.negEdges = Q.negEdges := by
    ext e
    simp only [negEdges, mem_ofPred_eq, h.edges_eq]
  rw [Acyclic, he]
  exact ⟨rank, hrank⟩

/-- A step on a link can be done on every rotated link, with a rotated result. -/
theorem Rot.tStep {Q Q₀ Q' : PolyLink n} (h : Q.Rot Q₀) (hs : Q.TStep Q') :
    ∃ Q₀', Q₀.TStep Q₀' ∧ Q'.Rot Q₀' := by
  obtain ⟨i, A, B, l, ts, D, hrot, hAB, hs, hun, rfl⟩ := hs
  exact ⟨_, ⟨i, A, B, l, ts, D, h.isRotated hrot, hAB, hs.congr_carrier h.carrier_eq.symm,
    h.unshaded hun, rfl⟩, h.update i _⟩

/-- A resolution of a link gives a rotated resolution of every rotated link. -/
theorem Rot.tResolves {Q Q₀ R : PolyLink n} (h : Q.Rot Q₀) (hr : Q.TResolves R) :
    ∃ R₀, Q₀.TResolves R₀ ∧ R.Rot R₀ := by
  suffices H : ∀ R', Relation.ReflTransGen TStep Q R' →
      ∃ R₀, Relation.ReflTransGen TStep Q₀ R₀ ∧ R'.Rot R₀ by
    obtain ⟨R₀, h1, h2⟩ := H R hr.1
    exact ⟨R₀, ⟨h1, h2.positive hr.2⟩, h2⟩
  intro R' hR'
  induction hR' with
  | refl => exact ⟨Q₀, Relation.ReflTransGen.refl, h⟩
  | tail _ hstep ih =>
    obtain ⟨R₁, h1, h2⟩ := ih
    obtain ⟨R₂, h3, h4⟩ := h2.tStep hstep
    exact ⟨R₂, h1.tail h3, h4⟩

section Commute

variable {Q : PolyLink n} {i j : Fin n} {A B A' B' : R3} {l l' : List R3}
  {ts ts' : List (R3 × ℝ)} {D D' : R3}

/-- **Transverse sawtooth steps on different edges commute.** -/
theorem IsTransSawtooth.tStep_comm (hs : IsTransSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hAB : cross2 A B < 0) (hun : Q.Unshaded (A, B))
    (hs' : IsTransSawtooth Q A' B' ts' D') (hrot' : (Q j).IsRotated (A' :: B' :: l'))
    (hAB' : cross2 A' B' < 0) (hun' : Q.Unshaded (A', B')) (hne : (A, B) ≠ (A', B'))
    (h1 : ∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ sawTeeth A' B' A' ts' D',
      ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ segment ℝ U.1 U.2.1 ∨ x ∈ segment ℝ U.2.1 U.2.2 →
        x ∈ segment ℝ T.1 T.2.2)
    (h2 : ∀ T ∈ sawTeeth A B A ts D, ∀ U ∈ sawTeeth A' B' A' ts' D',
      ∀ x ∈ triangle U.1 U.2.2 U.2.1, x ∈ segment ℝ T.1 T.2.1 ∨ x ∈ segment ℝ T.2.1 T.2.2 →
        x ∈ segment ℝ U.1 U.2.2) :
    ∃ P P', TStep (Function.update Q i (A :: (sawInner A B ts D ++ B :: l))) P ∧
      TStep (Function.update Q j (A' :: (sawInner A' B' ts' D' ++ B' :: l'))) P' ∧ P.Rot P' := by
  have he₁ := hs.isSawtooth.edges_update hQ hrot hAB
  have he₂ := hs'.isSawtooth.edges_update hQ hrot' hAB'
  have hQ₁ := hs.isSawtooth.embedded_update hQ hrot hAB
  have hQ₂ := hs'.isSawtooth.embedded_update hQ hrot' hAB'
  have hs₁ := hs.isSawtooth.update hQ hrot hAB hs'.isSawtooth fun U hU T hT => h2 T hT U hU
  have hs₂ := hs'.isSawtooth.update hQ hrot' hAB' hs.isSawtooth fun T hT U hU => h1 T hT U hU
  have hn₁ := hs.isSawtooth.negEdges_update hQ hrot hAB
  have hn₂ := hs'.isSawtooth.negEdges_update hQ hrot' hAB'
  obtain ⟨j₁, l₁, hrot₁⟩ := hQ₁.exists_isRotated (A := A') (B := B')
    (by rw [he₁]; exact Or.inr ⟨mem_edges_of_isRotated hrot', fun h => hne h.symm⟩)
  obtain ⟨i₂, l₂, hrot₂⟩ := hQ₂.exists_isRotated (A := A) (B := B)
    (by rw [he₂]; exact Or.inr ⟨mem_edges_of_isRotated hrot, hne⟩)
  refine ⟨_, _, ⟨j₁, A', B', l₁, ts', D', hrot₁, hAB', ⟨hs₁, hs'.transverse⟩,
      fun V hV => hun' V (hn₁ ▸ hV).1, rfl⟩,
    ⟨i₂, A, B, l₂, ts, D, hrot₂, hAB, ⟨hs₂, hs.transverse⟩,
      fun V hV => hun V (hn₂ ▸ hV).1, rfl⟩, ?_⟩
  refine rot_of_edges (hs₁.embedded_update hQ₁ hrot₁ hAB') (hs₂.embedded_update hQ₂ hrot₂ hAB)
    ?_ fun k => ?_
  · rw [hs₁.edges_update hQ₁ hrot₁ hAB', hs₂.edges_update hQ₂ hrot₂ hAB, he₁, he₂]
    have hn : ∀ e ∈ toothEdges (sawTeeth A B A ts D), e ≠ (A', B') := by
      rintro e he rfl
      exact absurd (hs.isSawtooth.teethFree.pos_of_mem_toothEdges he) (not_lt.2 hAB'.le)
    have hn' : ∀ e ∈ toothEdges (sawTeeth A' B' A' ts' D'), e ≠ (A, B) := by
      rintro e he rfl
      exact absurd (hs'.isSawtooth.teethFree.pos_of_mem_toothEdges he) (not_lt.2 hAB.le)
    ext e
    have := hn e
    have := hn' e
    simp only [mem_union, mem_sdiff, mem_singleton_iff]
    tauto
  · obtain ⟨v, hv⟩ : ∃ v, v ∈ Q k := by
      have h3 := hQ.three_le k
      match hm : Q k, h3 with
      | v :: _, _ => exact ⟨v, by simp⟩
    exact ⟨v, mem_update_mid hrot₁ _ (mem_update_mid hrot _ hv),
      mem_update_mid hrot₂ _ (mem_update_mid hrot' _ hv)⟩

end Commute

end PolyLink
