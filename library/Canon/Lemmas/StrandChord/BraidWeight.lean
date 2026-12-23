/-
A weight on chord diagrams on three strands that detects the order of two chords.
-/
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Tactic.IntervalCases
import Canon.Lemmas.RingTheory.RingQuotAddLift
import Canon.Lemmas.StrandChord.FourTerm

/-!
# Two chords on three strands do not commute

The weight `Diagram.braidWeight` of a diagram on three strands is `1`, `-1` or `1` on three
diagrams of two chords that join different pairs of strands and `0` on every other diagram.  Its
values on the four diagrams of a four-term relation satisfy the relation, so that it gives an
additive map `ChordAlgebra.braidFunctional` on the algebra of chord diagrams on three strands.
This map takes different values on the two products of the chord joining the first two strands
and the chord joining the first and the last strand: these two chords do not commute.
-/

namespace StrandChord

namespace Diagram

/-- The weight of a diagram on three strands that detects the order of two chords: `1` on the
chord `{0, 1}` stacked on the chord `{1, 2}`, `-1` on the chord `{0, 2}` stacked on the chord
`{1, 2}`, `1` on the chord `{0, 2}` stacked on the chord `{0, 1}`, and `0` on all other
diagrams. -/
def braidWeight (D : Diagram (Fin 3)) : ℤ :=
  if D = chord 0 1 * chord 1 2 then 1
  else if D = chord 0 2 * chord 1 2 then -1
  else if D = chord 0 2 * chord 0 1 then 1 else 0

/-- The weight vanishes on the diagrams that do not have two chords. -/
theorem braidWeight_eq_zero_of_degree_ne {D : Diagram (Fin 3)} (hD : D.degree ≠ 2) :
    braidWeight D = 0 := by
  unfold braidWeight
  split_ifs with h1 h2 h3
  · exact absurd (h1 ▸ (by decide : (chord (0 : Fin 3) 1 * chord 1 2).degree = 2)) hD
  · exact absurd (h2 ▸ (by decide : (chord (0 : Fin 3) 2 * chord 1 2).degree = 2)) hD
  · exact absurd (h3 ▸ (by decide : (chord (0 : Fin 3) 2 * chord 0 1).degree = 2)) hD
  · rfl

/-- A diagram on which the weight does not vanish has chords on two different pairs of strands,
each pair made of two different strands. -/
theorem strands_of_braidWeight_ne_zero {D : Diagram (Fin 3)} (hD : braidWeight D ≠ 0) :
    (D.chords.image (Sym2.map Prod.fst)).card = 2 ∧
      ∀ c ∈ D.chords.image (Sym2.map Prod.fst), ¬ c.IsDiag := by
  unfold braidWeight at hD
  split_ifs at hD with h1 h2 h3
  · subst h1; decide
  · subst h2; decide
  · subst h3; decide
  · exact absurd rfl hD

/-- The four-term relation for the weight on raw diagrams whose chords meet three different
strands, the fixed chord having both end points at the height `2` and the moving chord starting
at the height `0`. -/
private theorem braidWeight_check_distinct : ∀ i j k : Fin 3, i ≠ j → k ≠ i → k ≠ j →
    (∀ l ∈ [i, j], ∀ m ∈ [1, 3], Raw.IsValid (insert s((k, 0), (l, m)) {s((i, 2), (j, 2))})) ∧
    braidWeight (ofRaw (insert s((k, 0), (i, 1)) {s((i, 2), (j, 2))})) +
      braidWeight (ofRaw (insert s((k, 0), (j, 1)) {s((i, 2), (j, 2))})) =
    braidWeight (ofRaw (insert s((k, 0), (i, 3)) {s((i, 2), (j, 2))})) +
      braidWeight (ofRaw (insert s((k, 0), (j, 3)) {s((i, 2), (j, 2))})) := by
  decide +kernel

/-- The four-term relation for the weight, checked on all raw diagrams of one fixed chord with
end points at the heights `4 a + 2` and `4 b + 2` and a moving chord that starts at the height
`4 h`. -/
theorem braidWeight_check : ∀ a b : Fin 2, ∀ i j k : Fin 3, ∀ h : Fin 3,
    braidWeight (ofRaw (insert s((k, 4 * h.val), (i, 4 * a.val + 1))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) +
      braidWeight (ofRaw (insert s((k, 4 * h.val), (j, 4 * b.val + 1))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) =
    braidWeight (ofRaw (insert s((k, 4 * h.val), (i, 4 * a.val + 3))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) +
      braidWeight (ofRaw (insert s((k, 4 * h.val), (j, 4 * b.val + 3))
        {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) := by
  intro a b i j k h
  by_cases hd : i ≠ j ∧ k ≠ i ∧ k ≠ j
  · obtain ⟨hij, hki, hkj⟩ := hd
    obtain ⟨hv, hsum⟩ := braidWeight_check_distinct i j k hij hki hkj
    let c : Fin 3 → ℕ := fun l => if l = i then 4 * a.val else if l = j then 4 * b.val else 4 * h.val
    have shift : ∀ l ∈ [i, j], ∀ m ∈ [1, 3],
        ofRaw (insert s((k, 4 * h.val), (l, c l + m))
            {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))}) =
          ofRaw (insert s((k, 0), (l, m)) {s((i, 2), (j, 2))}) := by
      intro l hl m hm
      rw [← ofRaw_image (φ := fun z => (z.1, z.2 + c z.1)) (hv l hl m hm) (fun _ _ => rfl)
        fun x _ y _ h1 h2 => by
          show x.2 + c x.1 < y.2 + c y.1
          rw [h1]
          omega]
      simp [c, hki, hkj, hij.symm, add_comm]
    have hci : c i = 4 * a.val := if_pos rfl
    have hcj : c j = 4 * b.val := by simp [c, hij.symm]
    have ei1 := shift i (by simp) 1 (by simp)
    have ej1 := shift j (by simp) 1 (by simp)
    have ei3 := shift i (by simp) 3 (by simp)
    have ej3 := shift j (by simp) 3 (by simp)
    rw [hci] at ei1 ei3
    rw [hcj] at ej1 ej3
    rw [ei1, ej1, ei3, ej3]
    exact hsum
  · have hfin : ∀ i j k l : Fin 3, l = i ∨ l = j →
        (({s(k, l), s(i, j)} : Finset (Sym2 (Fin 3))).card = 2 ∧
          ∀ c ∈ ({s(k, l), s(i, j)} : Finset (Sym2 (Fin 3))), ¬ c.IsDiag) →
        i ≠ j ∧ k ≠ i ∧ k ≠ j := by decide
    have key : ∀ l, l = i ∨ l = j → ∀ m,
        braidWeight (ofRaw (insert s((k, 4 * h.val), (l, m))
          {s((i, 4 * a.val + 2), (j, 4 * b.val + 2))})) = 0 := by
      intro l hl m
      by_contra hne
      have hS := strands_of_braidWeight_ne_zero hne
      unfold ofRaw at hS
      split_ifs at hS with hv
      · simp only [Raw.normalize, Finset.image_image, ← Sym2.map_comp] at hS
        exact hd (hfin i j k l hl (by simpa [Function.comp_def] using hS))
      · simp at hS
    rw [key i (.inl rfl), key j (.inr rfl), key i (.inl rfl), key j (.inr rfl)]

variable {ι : Type*} [DecidableEq ι]

/-- The end points of a diagram, in the coordinates of `addChord`, lie below the height
`4 * count`. -/
theorem scaled_points_lt (D : Diagram ι) :
    ∀ z ∈ Raw.points (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))),
      z.2 < 4 * D.count z.1 := by
  intro z hz
  rw [Raw.points_image] at hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  have := (D.mem_points_iff y.1 y.2).mp hy
  show 4 * y.2 + 2 < 4 * D.count y.1
  omega

/-- A new chord whose first end lies above all end points of the diagram on its strand: the
height of this end does not matter. -/
theorem addChord_saturate (D : Diagram ι) {k : ι} {h : ℕ} (hh : D.count k ≤ h) {v : ι × ℕ}
    (hv : v.2 % 4 ≠ 2) (hv0 : v.2 % 4 ≠ 0) (hvk : v.1 = k → v.2 < 4 * D.count k) :
    D.addChord (k, 4 * h) v = D.addChord (k, 4 * D.count k) v := by
  set S := D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) with hS
  have huv : ((k, 4 * D.count k) : ι × ℕ) ≠ v := by
    intro e
    rw [← e] at hv0
    exact hv0 (Nat.mul_mod_right 4 _)
  have hvalid : Raw.IsValid (insert s((k, 4 * D.count k), v) S) :=
    addChord_raw_isValid D huv (by rw [Nat.mul_mod_right]; decide) hv
  set φ : ι × ℕ → ι × ℕ := fun z => if z = (k, 4 * D.count k) then (k, 4 * h) else z with hφ
  have hφS : ∀ z ∈ Raw.points S, φ z = z := by
    intro z hz
    have hmod := scaled_points_mod D z hz
    have hne : z ≠ (k, 4 * D.count k) := by
      intro e
      rw [e, Nat.mul_mod_right] at hmod
      exact absurd hmod (by decide)
    simp only [hφ, if_neg hne]
  have himage : (insert s((k, 4 * D.count k), v) S).image (Sym2.map φ) =
      insert s((k, 4 * h), v) S := by
    rw [Finset.image_insert, Sym2.map_mk, Raw.image_map_eq_self hφS]
    simp only [hφ, if_pos, if_neg huv.symm]
  unfold addChord
  rw [← himage]
  refine ofRaw_image hvalid ?_ ?_
  · intro z _
    simp only [hφ]
    split_ifs with hz
    · rw [hz]
    · rfl
  · intro x hx y hy hxy hlt
    have hpts : ∀ z ∈ Raw.points (insert s((k, 4 * D.count k), v) S),
        z ≠ (k, 4 * D.count k) → z.1 = k → z.2 < 4 * D.count k := by
      intro z hz hne hzk
      rw [Raw.points_insert, Finset.mem_union] at hz
      rcases hz with hz | hz
      · rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact absurd rfl hne
        · exact hvk hzk
      · have := scaled_points_lt D z hz
        rwa [hzk] at this
    simp only [hφ]
    by_cases hx' : x = (k, 4 * D.count k)
    · by_cases hy' : y = (k, 4 * D.count k)
      · rw [hx', hy'] at hlt
        exact absurd hlt (lt_irrefl _)
      · have hyk : y.1 = k := by rw [← hxy, hx']
        have := hpts y hy hy' hyk
        rw [hx'] at hlt
        exact absurd hlt (by show ¬ 4 * D.count k < y.2; omega)
    · by_cases hy' : y = (k, 4 * D.count k)
      · rw [if_neg hx', if_pos hy']
        have hxk : x.1 = k := by rw [hxy, hy']
        have := hpts x hx hx' hxk
        show x.2 < 4 * h
        omega
      · rw [if_neg hx', if_neg hy']
        exact hlt

/-- The values of the weight on the four diagrams of a four-term relation that starts from a
diagram with one chord satisfy the relation. -/
theorem braidWeight_fourTerm {D : Diagram (Fin 3)} (hD : D.degree = 1) {p q : Fin 3 × ℕ}
    (hpq : s(p, q) ∈ D.chords) (r : Fin 3 × ℕ) :
    braidWeight (D.fourTerm p q r 0) + braidWeight (D.fourTerm p q r 2) =
      braidWeight (D.fourTerm p q r 1) + braidWeight (D.fourTerm p q r 3) := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hD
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
  have hp : p.2 < 2 := by
    have h1 : (p.1, p.2) ∈ Raw.points D.chords := by rw [hpts]; simp
    exact ((D.mem_points_iff p.1 p.2).mp h1).trans_le (hcount p.1)
  have hq : q.2 < 2 := by
    have h1 : (q.1, q.2) ∈ Raw.points D.chords := by rw [hpts]; simp
    exact ((D.mem_points_iff q.1 q.2).mp h1).trans_le (hcount q.1)
  have hp' : p.2 < D.count p.1 := (D.mem_points_iff p.1 p.2).mp (by rw [hpts]; simp)
  have hq' : q.2 < D.count q.1 := (D.mem_points_iff q.1 q.2).mp (by rw [hpts]; simp)
  obtain ⟨h', hh', hsat⟩ : ∃ h' ≤ 2, ∀ v : Fin 3 × ℕ, v.2 % 4 ≠ 2 → v.2 % 4 ≠ 0 →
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
  exact braidWeight_check ⟨p.2, hp⟩ ⟨q.2, hq⟩ p.1 q.1 r.1 ⟨h', Nat.lt_succ_of_le hh'⟩

/-- The values of the weight on the four diagrams of a four-term relation, stacked between two
diagrams, satisfy the relation. -/
theorem braidWeight_mul_fourTerm_mul (A B : Diagram (Fin 3)) {D : Diagram (Fin 3)}
    {p q : Fin 3 × ℕ} (hpq : s(p, q) ∈ D.chords) (r : Fin 3 × ℕ) :
    braidWeight (A * D.fourTerm p q r 0 * B) + braidWeight (A * D.fourTerm p q r 2 * B) =
      braidWeight (A * D.fourTerm p q r 1 * B) + braidWeight (A * D.fourTerm p q r 3 * B) := by
  have hpos : 1 ≤ D.degree := Finset.card_pos.mpr ⟨_, hpq⟩
  by_cases hdeg : A.degree = 0 ∧ B.degree = 0 ∧ D.degree = 1
  · rw [eq_one_of_degree_eq_zero hdeg.1, eq_one_of_degree_eq_zero hdeg.2.1]
    simp only [one_mul, mul_one]
    exact braidWeight_fourTerm hdeg.2.2 hpq r
  · have key : ∀ k, braidWeight (A * D.fourTerm p q r k * B) = 0 := by
      intro k
      apply braidWeight_eq_zero_of_degree_ne
      rw [degree_mul, degree_mul, degree_fourTerm]
      omega
    rw [key, key, key, key]

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The linear extension of the weight to combinations of diagrams on three strands. -/
noncomputable def braidSum : MonoidAlgebra R (Diagram (Fin 3)) →ₗ[R] R :=
  (Finsupp.linearCombination R fun D : Diagram (Fin 3) => ((braidWeight D : ℤ) : R)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The value of the linear extension of the weight on a diagram. -/
theorem braidSum_of (D : Diagram (Fin 3)) :
    braidSum R (MonoidAlgebra.of R (Diagram (Fin 3)) D) = ((braidWeight D : ℤ) : R) := by
  unfold braidSum
  rw [LinearMap.comp_apply, MonoidAlgebra.of_apply]
  show Finsupp.linearCombination R _ (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The linear extension of the weight takes the same value on the two sides of a four-term
relation multiplied on both sides by combinations of diagrams. -/
theorem braidSum_mul_mul (u v x y : MonoidAlgebra R (Diagram (Fin 3)))
    (h : FourTermRel R (Fin 3) x y) : braidSum R (u * x * v) = braidSum R (u * y * v) := by
  have key : ∀ A B : Diagram (Fin 3),
      braidSum R (MonoidAlgebra.of R _ A * x * MonoidAlgebra.of R _ B) =
        braidSum R (MonoidAlgebra.of R _ A * y * MonoidAlgebra.of R _ B) := by
    obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := h
    intro A B
    simp only [mul_add, add_mul, ← map_mul, map_add, braidSum_of]
    exact_mod_cast congrArg (Int.cast : ℤ → R) (braidWeight_mul_fourTerm_mul A B hpq r)
  clear h
  induction u using MonoidAlgebra.induction_on with
  | of A =>
    induction v using MonoidAlgebra.induction_on with
    | of B => exact key A B
    | add v₁ v₂ h₁ h₂ => rw [mul_add, mul_add, map_add, map_add, h₁, h₂]
    | smul c v hv => rw [mul_smul_comm, mul_smul_comm, map_smul, map_smul, hv]
  | add u₁ u₂ h₁ h₂ => rw [add_mul, add_mul, add_mul, add_mul, map_add, map_add, h₁, h₂]
  | smul c u hu => rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, map_smul,
      map_smul, hu]

/-- The additive map on the algebra of chord diagrams on three strands given by the weight. -/
noncomputable def braidFunctional : ChordAlgebra R (Fin 3) →+ R :=
  RingQuot.addLift (FourTermRel R (Fin 3)) (braidSum R).toAddMonoidHom
    (fun u v x y h => braidSum_mul_mul R u v x y h)

/-- The value of the additive map on the class of a diagram is the weight of the diagram. -/
theorem braidFunctional_of (D : Diagram (Fin 3)) :
    braidFunctional R (of R (Fin 3) D) = ((braidWeight D : ℤ) : R) := by
  have h := RingQuot.addLift_mkRingHom (FourTermRel R (Fin 3)) (braidSum R).toAddMonoidHom
    (fun u v x y h => braidSum_mul_mul R u v x y h) (MonoidAlgebra.of R (Diagram (Fin 3)) D)
  rw [← RingQuot.mkAlgHom_coe R] at h
  exact h.trans (braidSum_of R D)

/-- On three strands the chord joining the first two strands and the chord joining the first and
the last strand do not commute. -/
theorem chord_mul_chord_ne [Nontrivial R] :
    of R (Fin 3) (chord 0 2) * of R (Fin 3) (chord 0 1) ≠
      of R (Fin 3) (chord 0 1) * of R (Fin 3) (chord 0 2) := by
  intro h
  have h1 := congrArg (braidFunctional R) h
  rw [← map_mul, ← map_mul, braidFunctional_of, braidFunctional_of,
    show braidWeight (chord (0 : Fin 3) 2 * chord 0 1) = 1 by decide,
    show braidWeight (chord (0 : Fin 3) 1 * chord 0 2) = 0 by decide] at h1
  simp at h1

end ChordAlgebra

end StrandChord
