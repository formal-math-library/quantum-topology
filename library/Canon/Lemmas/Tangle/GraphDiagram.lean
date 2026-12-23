/-
Plane diagrams of tangles whose arcs rise at unit speed: the points with their velocities, a
criterion for the projection to be generic, the crossings and their signs in terms of the
coordinate functions of the arcs.  Two further sections hold for arbitrary tangles: how the points lie
in the box (interior points in the open box, the points on the top and bottom faces being exactly
the end points of the arcs), and how generic position is read off the points and velocities.
-/
import Canon.Tangle.Diagram
import Canon.Lemmas.Tangle.GraphTangle
import Canon.Lemmas.Tangle.EndWord
import Canon.Lemmas.Tangle.Product

open Set

namespace TangleB

/-! ### Diagrams of tangles of graphs -/

section Graphs

variable {n : ℕ} {T : TangleB n 0} {x y : Fin n → ℝ → ℝ}

/-- The points with their velocities of a tangle whose `i`-th arc is `t ↦ (x i t, y i t, t)`. -/
theorem IsGraphOf.mem_jets (h : T.IsGraphOf x y) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T.jets ↔
      ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, j = ((x i t, y i t, t), (deriv (x i) t, deriv (y i) t, 1)) := by
  unfold jets
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨k, -⟩)
    · exact ⟨i, t, ht, by rw [h i t, h.deriv_arc]⟩
    · exact k.elim0
  · rintro ⟨i, t, ht, rfl⟩
    exact Or.inl ⟨i, t, ht, by rw [h i t, h.deriv_arc]⟩

/-- A tangle whose strands rise monotonically is in generic position as soon as any two strands
that pass over a common point of the plane cross there transversally, and no three strands pass
over a common point. -/
theorem IsGraphOf.hasGenericProjection (h : T.IsGraphOf x y)
    (htr : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, x i t = x j t → deriv (x i) t ≠ deriv (x j) t)
    (htri : ∀ i j k, ∀ t ∈ Icc (0 : ℝ) 1, x i t = x j t → x j t = x k t →
      i = j ∨ j = k ∨ i = k) :
    T.HasGenericProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, t, ht, rfl⟩ := h.mem_jets.1 hj
    intro h0
    have h1 : (1 : ℝ) = 0 := congrArg Prod.snd h0
    exact one_ne_zero h1
  · intro j hj j' hj' hne hproj
    obtain ⟨i, t, ht, rfl⟩ := h.mem_jets.1 hj
    obtain ⟨i', t', ht', rfl⟩ := h.mem_jets.1 hj'
    have e : t = t' := congrArg Prod.snd hproj
    subst e
    have hx : x i t = x i' t := congrArg Prod.fst hproj
    have hii : i ≠ i' := by
      rintro rfl
      exact hne rfl
    have h2 := htr i i' hii t ht hx
    intro h0
    apply h2
    simp only [proj, det2] at h0
    linarith
  · intro p hp q hq r hr hpq hqr
    obtain ⟨i, t, ht, rfl⟩ := h.mem_carrier.1 hp
    obtain ⟨j, t', ht', rfl⟩ := h.mem_carrier.1 hq
    obtain ⟨k, t'', ht'', rfl⟩ := h.mem_carrier.1 hr
    have e1 : t = t' := congrArg Prod.snd hpq
    have e2 : t' = t'' := congrArg Prod.snd hqr
    subst e1
    subst e2
    have hx1 : x i t = x j t := congrArg Prod.fst hpq
    have hx2 : x j t = x k t := congrArg Prod.fst hqr
    rcases htri i j k t ht hx1 hx2 with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- The crossings of a tangle whose strands rise monotonically: the points over which two
different strands pass. -/
theorem IsGraphOf.mem_crossings (h : T.IsGraphOf x y) {c : ℝ × ℝ} :
    c ∈ T.crossings ↔
      ∃ i j, i ≠ j ∧ c.2 ∈ Icc (0 : ℝ) 1 ∧ x i c.2 = c.1 ∧ x j c.2 = c.1 := by
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hqc⟩
    obtain ⟨i, t, ht, rfl⟩ := h.mem_carrier.1 hp
    obtain ⟨j, t', ht', rfl⟩ := h.mem_carrier.1 hq
    have e : t' = t := congrArg Prod.snd hqc
    subst e
    refine ⟨i, j, ?_, ht, rfl, congrArg Prod.fst hqc⟩
    rintro rfl
    exact hne rfl
  · rintro ⟨i, j, hij, ht, hi, hj⟩
    refine ⟨_, h.point_mem_carrier i ht, _, h.point_mem_carrier j ht, ?_, ?_, ?_⟩
    · intro e
      have e' : T.arc i c.2 = T.arc j c.2 := by rw [h i, h j, e]
      exact hij (T.arc_injective i j c.2 ht c.2 ht e').1
    · exact Prod.ext hi rfl
    · exact Prod.ext hj rfl

/-- A crossing of a tangle whose strands rise monotonically is positive exactly when the strand in
front moves to the right faster than the strand behind. -/
theorem IsGraphOf.isPositiveCrossing_iff (h : T.IsGraphOf x y) {c : ℝ × ℝ} :
    T.IsPositiveCrossing c ↔
      ∃ i j, c.2 ∈ Icc (0 : ℝ) 1 ∧ x i c.2 = c.1 ∧ x j c.2 = c.1 ∧ y i c.2 < y j c.2 ∧
        deriv (x j) c.2 < deriv (x i) c.2 := by
  constructor
  · rintro ⟨j, hj, j', hj', rfl, ⟨hproj, hlt⟩, hdet⟩
    obtain ⟨i, t, ht, rfl⟩ := h.mem_jets.1 hj
    obtain ⟨i', t', ht', rfl⟩ := h.mem_jets.1 hj'
    have e : t = t' := congrArg Prod.snd hproj
    subst e
    have hx : x i t = x i' t := congrArg Prod.fst hproj
    refine ⟨i, i', ht, rfl, hx.symm, hlt, ?_⟩
    show deriv (x i') t < deriv (x i) t
    simp only [proj, det2] at hdet
    linarith
  · rintro ⟨i, j, ht, hi, hj, hlt, hd⟩
    refine ⟨_, h.mem_jets.2 ⟨i, c.2, ht, rfl⟩, _, h.mem_jets.2 ⟨j, c.2, ht, rfl⟩,
      Prod.ext hi rfl, ⟨Prod.ext (hi.trans hj.symm) rfl, hlt⟩, ?_⟩
    simp only [proj, det2]
    linarith

end Graphs

/-! ### The points of a tangle in its box -/

section Carrier

variable {a c : ℕ}

/-- A point of a tangle lies in the open box or is an end point of an arc. -/
theorem mem_openBox_or_eq_endPoint (T : TangleB a c) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    p ∈ openBox T.width T.height ∨ ∃ e, p = T.endPoint e := by
  rcases hp with hp | hp
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := hi
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact Or.inr ⟨(i, false), by rw [endPoint_false, h0]⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact Or.inr ⟨(i, true), by rw [endPoint_true, h1]⟩
    · exact Or.inl (T.arc_mem_openBox i t ⟨h0, h1⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := hj
    exact Or.inl (T.circle_mem_openBox j t)

/-- The end points of the arcs are points of the tangle. -/
theorem endPoint_mem_carrier (T : TangleB a c) (e : Fin a × Bool) : T.endPoint e ∈ T.carrier := by
  refine Or.inl (mem_iUnion.2 ⟨e.1, ?_⟩)
  obtain ⟨i, b⟩ := e
  cases b
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩

/-- The end points of the arcs are exactly the points of the tangle on the top and bottom faces
of the box. -/
theorem range_endPoint (T : TangleB a c) :
    range T.endPoint = T.carrier ∩ {p | p.2.2 = 0 ∨ p.2.2 = T.height} := by
  ext p
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨T.endPoint_mem_carrier e, (T.endPoint_mem_endLines e).2.2.2⟩
  · rintro ⟨hp, hz⟩
    rcases T.mem_openBox_or_eq_endPoint hp with hb | ⟨e, rfl⟩
    · obtain ⟨-, -, -, -, h0, h1⟩ := hb
      rcases hz with hz | hz
      · exact absurd hz h0.ne'
      · exact absurd hz h1.ne
    · exact ⟨e, rfl⟩

/-- A point of an arc over which lies another point of the tangle is not an end point of the arc:
its parameter lies strictly between `0` and `1`. -/
theorem mem_Ioo_of_proj_arc_eq (T : TangleB a c) {i : Fin a} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ T.carrier) (hne : T.arc i t ≠ q)
    (hproj : proj (T.arc i t) = proj q) : t ∈ Ioo (0 : ℝ) 1 := by
  by_contra hnot
  obtain ⟨e, he⟩ : ∃ e, T.arc i t = T.endPoint e := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨(i, false), by rw [endPoint_false, h0]⟩
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact ⟨(i, true), by rw [endPoint_true, h1]⟩
    · exact absurd ⟨h0, h1⟩ hnot
  have h1 := T.endPoint_mem_endLines e
  have hx : (T.endPoint e).1 = q.1 := by
    rw [← he]
    show (proj (T.arc i t)).1 = (proj q).1
    rw [hproj]
  have hz : (T.endPoint e).2.2 = q.2.2 := by
    rw [← he]
    show (proj (T.arc i t)).2 = (proj q).2
    rw [hproj]
  rcases T.mem_openBox_or_eq_endPoint hq with hb | ⟨e', rfl⟩
  · obtain ⟨-, -, -, -, hb1, hb2⟩ := hb
    rcases h1.2.2.2 with h | h
    · rw [h] at hz
      linarith
    · rw [h] at hz
      linarith
  · have h2 := T.endPoint_mem_endLines e'
    apply hne
    rw [he]
    exact Prod.ext hx (Prod.ext (h1.2.2.1.trans h2.2.2.1.symm) hz)

/-- Two tangles in boxes of the same height with the same image have the same end points. -/
theorem range_endPoint_congr {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    range T.endPoint = range T'.endPoint := by
  rw [range_endPoint, range_endPoint, hc, hh]

end Carrier

/-! ### Points and velocities of a tangle -/

section Jets

variable {a c : ℕ}

/-- The velocity of a tangle at a point is determined by the point. -/
theorem snd_eq_of_mem_jets {T : TangleB a c} {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) (hj' : j' ∈ T.jets) (h : j.1 = j'.1) : j.2 = j'.2 := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩ <;>
    rcases hj' with ⟨i', t', ht', rfl⟩ | ⟨k', t', rfl⟩
  · obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' h
    rfl
  · exact absurd h (T.arc_ne_circle i k' t ht t')
  · exact absurd h.symm (T.arc_ne_circle i' k t' ht' t)
  · obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp h
    have ht : t = t' + n := by linarith
    show deriv (T.circle k) t = deriv (T.circle k) t'
    rw [ht]
    exact deriv_add_intCast_of_periodic (T.circle_periodic k) t' n

/-- The points of a tangle are the points of its jets. -/
theorem carrier_eq_image_jets (T : TangleB a c) : T.carrier = Prod.fst '' T.jets := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
      exact ⟨_, Or.inr ⟨k, t, rfl⟩, rfl⟩
  · rintro ⟨j, ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩, rfl⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
    · exact Or.inr (mem_iUnion.2 ⟨k, t, rfl⟩)

/-- A tangle in the plane `y = 0` whose velocities have no `y`-component is in generic
position: its projection is an embedding. -/
theorem hasGenericProjection_of_planar {T : TangleB a c} (hp : ∀ p ∈ T.carrier, p.2.1 = 0)
    (hv : ∀ j ∈ T.jets, j.2.2.1 = 0 ∧ j.2 ≠ 0) : T.HasGenericProjection := by
  have hinj : ∀ p ∈ T.carrier, ∀ q ∈ T.carrier, proj p = proj q → p = q := by
    intro p hp' q hq' h
    have h1 : (proj p).1 = (proj q).1 := congrArg Prod.fst h
    have h2 : (proj p).2 = (proj q).2 := congrArg Prod.snd h
    exact Prod.ext h1 (Prod.ext ((hp p hp').trans (hp q hq').symm) h2)
  have hmem : ∀ j ∈ T.jets, j.1 ∈ T.carrier := by
    intro j hj
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro j hj h0
    obtain ⟨h1, h2⟩ := hv j hj
    have h3 : j.2.1 = 0 := congrArg Prod.fst h0
    have h4 : j.2.2.2 = 0 := congrArg Prod.snd h0
    exact h2 (Prod.ext h3 (Prod.ext h1 h4))
  · intro j hj j' hj' hne h
    exact absurd (hinj _ (hmem j hj) _ (hmem j' hj') h) hne
  · intro p hp' q hq' r _ h _
    exact Or.inl (hinj p hp' q hq' h)

/-- A tangle in the plane `y = 0` has no crossings. -/
theorem crossings_eq_empty_of_planar {T : TangleB a c} (hp : ∀ p ∈ T.carrier, p.2.1 = 0) :
    T.crossings = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨p, hp', q, hq', hne, rfl, hq⟩
  have h1 : (proj q).1 = (proj p).1 := congrArg Prod.fst hq
  have h2 : (proj q).2 = (proj p).2 := congrArg Prod.snd hq
  exact hne (Prod.ext h1.symm (Prod.ext ((hp p hp').trans (hp q hq').symm) h2.symm))

/-- Generic position passes to every tangle whose points are points of the given one, with
tangent lines the same: it is a property of the projected image and not of the parametrisation. -/
theorem HasGenericProjection.of_jets {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    (hT : T.HasGenericProjection)
    (h : ∀ j' ∈ T'.jets, ∃ j ∈ T.jets, ∃ k : ℝ, k ≠ 0 ∧ j' = (j.1, k • j.2)) :
    T'.HasGenericProjection := by
  have hsub : T'.carrier ⊆ T.carrier := by
    rw [carrier_eq_image_jets, carrier_eq_image_jets]
    rintro p ⟨j', hj', rfl⟩
    obtain ⟨j, hj, k, -, rfl⟩ := h j' hj'
    exact ⟨j, hj, rfl⟩
  have hproj : ∀ (k : ℝ) (v : ℝ × ℝ × ℝ), proj (k • v) = k • proj v := fun k v => rfl
  refine ⟨?_, ?_, ?_⟩
  · intro j' hj'
    obtain ⟨j, hj, k, hk, rfl⟩ := h j' hj'
    rw [hproj]
    exact smul_ne_zero hk (hT.1 j hj)
  · intro j₁' hj₁' j₂' hj₂' hne hp
    obtain ⟨j₁, hj₁, k₁, hk₁, rfl⟩ := h j₁' hj₁'
    obtain ⟨j₂, hj₂, k₂, hk₂, rfl⟩ := h j₂' hj₂'
    have h0 := hT.2.1 j₁ hj₁ j₂ hj₂ hne hp
    rw [hproj, hproj]
    have e : det2 (k₁ • proj j₁.2) (k₂ • proj j₂.2) = k₁ * k₂ * det2 (proj j₁.2) (proj j₂.2) := by
      simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero (mul_ne_zero hk₁ hk₂) h0
  · intro p hp q hq r hr
    exact hT.2.2 p (hsub hp) q (hsub hq) r (hsub hr)

end Jets

end TangleB
