/-
The part of degree two of the algebra of chord diagrams on one strand.
-/
import Canon.Lemmas.StrandChord.BraidWeight
import Canon.Lemmas.StrandChord.DegreeOne

/-!
# Two chords on one strand

On one strand there are three diagrams with two chords: two chords one above the other, two
chords that cross, and a chord inside the other.  One four-term relation identifies the last
with the first.  The weight `Diagram.crossWeight`, which is `1` on the crossing diagram and `0` on
all other diagrams, satisfies the four-term relations, so that the crossing diagram and the
stacked one are linearly independent in the algebra of chord diagrams: the part of degree two on
one strand is free of rank two.

The reduction of the four-term relations for a function that vanishes off the diagrams with two
chords to a finite check on raw chord sets is stated for any family of strands
(`Diagram.fourTerm_of_degree_two`).
-/

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- A function on diagrams that vanishes off the diagrams with two chords satisfies all four-term
relations as soon as it satisfies those that start from one chord, read on raw chord sets: the
fixed chord has its end points at the heights `4 a + 2` and `4 b + 2` on the strands `i` and `j`,
and the moving chord starts at the height `4 h` on the strand `k`. -/
theorem fourTerm_of_degree_two {M : Type*} [AddCommMonoid M] (w : Diagram ι → M)
    (hw : ∀ D : Diagram ι, D.degree ≠ 2 → w D = 0)
    (hcheck : ∀ a b : Fin 2, ∀ i j k : ι, ∀ h : Fin 3,
      w (ofRaw (insert s((k, 4 * h.val), (i, 4 * a.val + 1))
          {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) +
        w (ofRaw (insert s((k, 4 * h.val), (j, 4 * b.val + 1))
          {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) =
      w (ofRaw (insert s((k, 4 * h.val), (i, 4 * a.val + 3))
          {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) +
        w (ofRaw (insert s((k, 4 * h.val), (j, 4 * b.val + 3))
          {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})))
    {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords) (r : ι × ℕ) :
    w (D.fourTerm p q r 0) + w (D.fourTerm p q r 2) =
      w (D.fourTerm p q r 1) + w (D.fourTerm p q r 3) := by
  by_cases hD : D.degree = 1
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hD
    have hc' : D.chords = {s(p, q)} := by
      rw [hc] at hpq ⊢
      rw [Finset.mem_singleton.mp hpq]
    have hpts : Raw.points D.chords = {p, q} := by rw [hc', Raw.points_singleton]
    have hcount : ∀ i, D.count i ≤ 2 := by
      intro i
      unfold count
      refine (Finset.card_filter_le _ _).trans ?_
      rw [hpts]
      exact Finset.card_le_two
    have hp' : p.2 < D.count p.1 := (D.mem_points_iff p.1 p.2).mp (by rw [hpts]; simp)
    have hq' : q.2 < D.count q.1 := (D.mem_points_iff q.1 q.2).mp (by rw [hpts]; simp)
    have hp : p.2 < 2 := hp'.trans_le (hcount p.1)
    have hq : q.2 < 2 := hq'.trans_le (hcount q.1)
    obtain ⟨h', hh', hsat⟩ : ∃ h' ≤ 2, ∀ v : ι × ℕ, v.2 % 4 ≠ 2 → v.2 % 4 ≠ 0 →
        (v.1 = r.1 → v.2 < 4 * D.count r.1) →
        D.addChord (r.1, 4 * r.2) v = D.addChord (r.1, 4 * h') v := by
      by_cases hr : r.2 ≤ D.count r.1
      · exact ⟨r.2, hr.trans (hcount r.1), fun _ _ _ _ => rfl⟩
      · exact ⟨D.count r.1, hcount r.1, fun v hv hv0 hvk =>
          addChord_saturate D (le_of_not_ge hr) hv hv0 hvk⟩
    have e0 : D.fourTerm p q r 0 = D.addChord (r.1, 4 * h') (p.1, 4 * p.2 + 1) :=
      hsat (p.1, 4 * p.2 + 1) (by show (4 * p.2 + 1) % 4 ≠ 2; omega)
        (by show (4 * p.2 + 1) % 4 ≠ 0; omega)
        (fun e => by show 4 * p.2 + 1 < 4 * D.count r.1; rw [← show p.1 = r.1 from e]; omega)
    have e1 : D.fourTerm p q r 1 = D.addChord (r.1, 4 * h') (p.1, 4 * p.2 + 3) :=
      hsat (p.1, 4 * p.2 + 3) (by show (4 * p.2 + 3) % 4 ≠ 2; omega)
        (by show (4 * p.2 + 3) % 4 ≠ 0; omega)
        (fun e => by show 4 * p.2 + 3 < 4 * D.count r.1; rw [← show p.1 = r.1 from e]; omega)
    have e2 : D.fourTerm p q r 2 = D.addChord (r.1, 4 * h') (q.1, 4 * q.2 + 1) :=
      hsat (q.1, 4 * q.2 + 1) (by show (4 * q.2 + 1) % 4 ≠ 2; omega)
        (by show (4 * q.2 + 1) % 4 ≠ 0; omega)
        (fun e => by show 4 * q.2 + 1 < 4 * D.count r.1; rw [← show q.1 = r.1 from e]; omega)
    have e3 : D.fourTerm p q r 3 = D.addChord (r.1, 4 * h') (q.1, 4 * q.2 + 3) :=
      hsat (q.1, 4 * q.2 + 3) (by show (4 * q.2 + 3) % 4 ≠ 2; omega)
        (by show (4 * q.2 + 3) % 4 ≠ 0; omega)
        (fun e => by show 4 * q.2 + 3 < 4 * D.count r.1; rw [← show q.1 = r.1 from e]; omega)
    rw [e0, e1, e2, e3]
    unfold addChord
    rw [hc', Finset.image_singleton, Sym2.map_mk]
    exact hcheck ⟨p.2, hp⟩ ⟨q.2, hq⟩ p.1 q.1 r.1 ⟨h', Nat.lt_succ_of_le hh'⟩
  · have hpos : 1 ≤ D.degree := Finset.card_pos.mpr ⟨_, hpq⟩
    have key : ∀ k, w (D.fourTerm p q r k) = 0 := fun k =>
      hw _ (by rw [degree_fourTerm]; omega)
    rw [key, key, key, key]

/-- The weight of a diagram on one strand that detects two chords that cross: `1` on the diagram
whose chords join the first end point to the third and the second to the fourth, and `0` on all
other diagrams. -/
def crossWeight (D : Diagram (Fin 1)) : ℤ :=
  if D = ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} then 1 else 0

/-- The weight vanishes on the diagrams that do not have two chords. -/
theorem crossWeight_eq_zero_of_degree_ne {D : Diagram (Fin 1)} (hD : D.degree ≠ 2) :
    crossWeight D = 0 := by
  unfold crossWeight
  split_ifs with h
  · exact absurd (h ▸ (by decide :
      (ofRaw ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} :
        Finset (Sym2 (Fin 1 × ℕ)))).degree = 2)) hD
  · rfl

/-- The four-term relation for the weight, checked on all raw diagrams of one fixed chord with
end points at the heights `4 a + 2` and `4 b + 2` and a moving chord that starts at the height
`4 h`. -/
theorem crossWeight_check : ∀ a b : Fin 2, ∀ i j k : Fin 1, ∀ h : Fin 3,
    crossWeight (ofRaw (insert s((k, 4 * h.val), (i, 4 * a.val + 1))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) +
      crossWeight (ofRaw (insert s((k, 4 * h.val), (j, 4 * b.val + 1))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) =
    crossWeight (ofRaw (insert s((k, 4 * h.val), (i, 4 * a.val + 3))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) +
      crossWeight (ofRaw (insert s((k, 4 * h.val), (j, 4 * b.val + 3))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) := by
  decide +kernel

/-- The values of the weight on the four diagrams of a four-term relation satisfy the
relation. -/
theorem crossWeight_fourTerm {D : Diagram (Fin 1)} {p q : Fin 1 × ℕ} (hpq : s(p, q) ∈ D.chords)
    (r : Fin 1 × ℕ) :
    crossWeight (D.fourTerm p q r 0) + crossWeight (D.fourTerm p q r 2) =
      crossWeight (D.fourTerm p q r 1) + crossWeight (D.fourTerm p q r 3) :=
  fourTerm_of_degree_two crossWeight (fun _ hD => crossWeight_eq_zero_of_degree_ne hD)
    crossWeight_check hpq r

/-- Two chords with end points among the first four points of one strand that form a valid chord
set whose end points are a lower set are placed in one of three ways: one above the other,
crossing, or one inside the other. -/
theorem pair_check : ∀ c ∈ (Finset.univ ×ˢ Finset.range 4 : Finset (Fin 1 × ℕ)).sym2,
    ∀ c' ∈ (Finset.univ ×ˢ Finset.range 4 : Finset (Fin 1 × ℕ)).sym2, c ≠ c' →
    Raw.IsValid {c, c'} →
    (∀ x ∈ Raw.points {c, c'}, ∀ h < x.2, (x.1, h) ∈ Raw.points {c, c'}) →
    ({c, c'} : Finset (Sym2 (Fin 1 × ℕ))) = {s((0, 0), (0, 1)), s((0, 2), (0, 3))} ∨
      ({c, c'} : Finset (Sym2 (Fin 1 × ℕ))) = {s((0, 0), (0, 2)), s((0, 1), (0, 3))} ∨
      ({c, c'} : Finset (Sym2 (Fin 1 × ℕ))) = {s((0, 0), (0, 3)), s((0, 1), (0, 2))} := by
  decide +kernel

/-- On one strand a diagram with two chords is one of three diagrams: the chord stacked on
itself, the diagram of two chords that cross, or the diagram with one chord inside the other. -/
theorem eq_of_degree_eq_two_fin_one {D : Diagram (Fin 1)} (hD : D.degree = 2) :
    D = chord 0 0 * chord 0 0 ∨ D = ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} ∨
      D = ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))} := by
  obtain ⟨c, c', hne, hcc⟩ := Finset.card_eq_two.mp hD
  have hmem : ∀ d ∈ D.chords, d ∈ (Finset.univ ×ˢ Finset.range 4 : Finset (Fin 1 × ℕ)).sym2 := by
    intro d hd
    rw [Finset.mem_sym2_iff]
    intro x hx
    rw [Finset.mem_product]
    refine ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    have := D.snd_lt_two_mul_degree (Raw.mem_points.mpr ⟨d, hd, hx⟩)
    rwa [hD] at this
  have hvalid : Raw.IsValid ({c, c'} : Finset (Sym2 (Fin 1 × ℕ))) := hcc ▸ D.isValid_chords
  have hlower : ∀ x ∈ Raw.points ({c, c'} : Finset (Sym2 (Fin 1 × ℕ))), ∀ h < x.2,
      (x.1, h) ∈ Raw.points ({c, c'} : Finset (Sym2 (Fin 1 × ℕ))) := hcc ▸ D.isLower_points
  have h := pair_check c (hmem c (by rw [hcc]; simp)) c' (hmem c' (by rw [hcc]; simp)) hne
    hvalid hlower
  rw [← hcc] at h
  rw [← ofRaw_chords D]
  rcases h with h | h | h
  · refine Or.inl ?_
    rw [h]
    decide
  · exact Or.inr (Or.inl (by rw [h]))
  · exact Or.inr (Or.inr (by rw [h]))

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The linear functional on the algebra of chord diagrams on one strand given by the weight
that detects two crossing chords. -/
noncomputable def crossFunctional : ChordAlgebra R (Fin 1) →ₗ[R] R :=
  liftLinear R (fun D : Diagram (Fin 1) => ((crossWeight D : ℤ) : R)) (by
    intro T hT
    obtain ⟨D, p, q, r, hpq, rfl⟩ := hT.exists_eq_fourTerm
    exact_mod_cast congrArg (Int.cast : ℤ → R) (crossWeight_fourTerm hpq r))

/-- The value of the functional on the class of a diagram is the weight of the diagram. -/
theorem crossFunctional_of (D : Diagram (Fin 1)) :
    crossFunctional R (of R (Fin 1) D) = ((crossWeight D : ℤ) : R) :=
  liftLinear_of R _ _ D

/-- On one strand the class of the diagram of two chords that cross and the class of the
diagram of two chords one above the other are linearly independent: the functional of the
crossing weight takes the values `1` and `0` on them, and the augmentation the values `1`
and `1`. -/
theorem linearIndependent_of_cross_of_chord_mul_chord :
    LinearIndependent R ![of R (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}),
      of R (Fin 1) (chord 0 0 * chord 0 0)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg (crossFunctional R) h
  rw [map_add, map_smul, map_smul, crossFunctional_of, crossFunctional_of, map_zero,
    show crossWeight (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) = 1 by decide,
    show crossWeight (chord (0 : Fin 1) 0 * chord 0 0) = 0 by decide] at h1
  have hs : s = 0 := by simpa using h1
  have h2 := congrArg (augmentation R (Fin 1)) h
  rw [map_add, map_smul, map_smul, augmentation_of, augmentation_of, map_zero, hs] at h2
  exact ⟨hs, by simpa using h2⟩

/-- On one strand the diagram of two chords that cross and the diagram of two chords one above
the other have different classes in the algebra of chord diagrams: the four-term relations do
not identify them. -/
theorem of_cross_ne [Nontrivial R] :
    of R (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) ≠
      of R (Fin 1) (chord 0 0 * chord 0 0) := by
  intro h
  have h1 := congrArg (crossFunctional R) h
  rw [crossFunctional_of, crossFunctional_of,
    show crossWeight (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) = 1 by decide,
    show crossWeight (chord (0 : Fin 1) 0 * chord 0 0) = 0 by decide] at h1
  simp at h1

/-- On one strand the diagram with one chord inside the other has the class of the diagram of
two chords one above the other: this is a four-term relation. -/
theorem of_nested_eq :
    of R (Fin 1) (ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))}) =
      of R (Fin 1) (chord 0 0 * chord 0 0) := by
  have h := of_fourTerm R (D := chord (0 : Fin 1) 0) (p := (0, 0)) (q := (0, 1)) (by decide)
    (0, 0)
  rw [show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 0 = chord 0 0 * chord 0 0 by
      decide,
    show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 2 =
      fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 1 by decide,
    show fourTerm (chord (0 : Fin 1) 0) (0, 0) (0, 1) (0, 0) 3 =
      ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))} by decide, add_comm] at h
  exact (add_left_cancel h).symm

/-- On one strand the part of degree two is spanned by the classes of the diagram of two chords
that cross and of the diagram of two chords one above the other. -/
theorem degreePart_two_fin_one :
    degreePart R (Fin 1) 2 =
      Submodule.span R (Set.range ![of R (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}),
        of R (Fin 1) (chord 0 0 * chord 0 0)]) := by
  apply le_antisymm
  · unfold degreePart
    rw [Submodule.span_le]
    rintro _ ⟨D, hD, rfl⟩
    rcases eq_of_degree_eq_two_fin_one hD with rfl | rfl | rfl
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨0, rfl⟩
    · rw [of_nested_eq]
      exact Submodule.subset_span ⟨1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Submodule.subset_span ⟨_, by decide, rfl⟩
    · exact Submodule.subset_span ⟨_, by decide, rfl⟩

/-- Over a field the part of degree two of the algebra of chord diagrams on one strand has
dimension two: of the three diagrams with two chords, the four-term relations identify two and
no more. -/
theorem finrank_degreePart_two_fin_one (K : Type*) [Field K] :
    Module.finrank K (degreePart K (Fin 1) 2) = 2 := by
  rw [degreePart_two_fin_one,
    finrank_span_eq_card (linearIndependent_of_cross_of_chord_mul_chord K)]
  rfl

end ChordAlgebra

end StrandChord
