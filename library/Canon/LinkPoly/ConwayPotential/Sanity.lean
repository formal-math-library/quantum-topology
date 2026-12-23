import Canon.LinkPoly.ConwayPotential
import Canon.LinkPoly.Conway
import Canon.LinkPoly.Witnesses.Directed
import Canon.Lemmas.Diagram.Pieces
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Tests for the Conway potential function

* Faces and states: the relation `LinkPoly.SameFace` on the standard diagrams and numberings of
  their faces, the number of states of the standard diagrams, states as bijections between
  crossings and faces.
* Values: the unknot drawn with one and with two crossings has the potential `1 / (t - t⁻¹)`; the
  Hopf links have the potentials `1` and `-1`; the trefoils have `(t² - 1 + t⁻²) / (t - t⁻¹)`; the
  figure-eight knot; the torus link of type `(2, 4)` has `t₀ t₁ + t₀⁻¹ t₁⁻¹`, and a chain of three
  circles has `t - t⁻¹` for the middle circle; split diagrams have the potential `0`.
* Properties: the characteristic property of the potential function and its stated default, the
  same value from all base arcs of these diagrams, behaviour under ring homomorphisms, inversion
  of the variables.
-/

namespace LinkPoly.ConwayPotentialSanity

open Diagram

/-! ### General facts -/

section General

variable {R S : Type*} [CommRing R] [CommRing S] {D : PD} {o : D.Orientation} {x : D.Dart → Rˣ}
  {b : D.Dart}

/-- Every dart sees the same face as itself. -/
theorem sameFace_refl (d : D.Dart) : SameFace D d d := Equiv.Perm.SameCycle.refl _ d

/-- Seeing the same face is a symmetric relation. -/
theorem sameFace_symm {d e : D.Dart} (h : SameFace D d e) : SameFace D e d :=
  Equiv.Perm.SameCycle.symm h

/-- Seeing the same face is a transitive relation. -/
theorem sameFace_trans {d e f : D.Dart} (h : SameFace D d e) (h' : SameFace D e f) :
    SameFace D d f := Equiv.Perm.SameCycle.trans h h'

/-- Walking around a face: the dart after `d` on the boundary of the face seen by `d` is the next
dart counterclockwise after the other end of the arc of `d`. -/
theorem sameFace_rot_edge (d : D.Dart) : SameFace D d (D.rot (D.edge d)) :=
  ⟨1, rfl⟩

/-- The faces of a diagram are counted by `Diagram.PD.numFaces`: it is the number of classes of
darts that see the same face. -/
theorem numFaces_eq_natCard_quotient (D : PD) :
    D.numFaces = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm))) := by
  unfold PD.numFaces numCycles
  exact Fintype.card_eq_nat_card

/-- A state relative to `b` is a bijection from the crossings to the faces other than the two
faces along the arc of `b` which sends every crossing to a face at one of its corners: the chosen
faces avoid these two faces, the map from crossings to faces is injective, and every other face
is chosen. -/
theorem isPotentialState_iff (s : D.Crossing → ZMod 4) :
    IsPotentialState D b s ↔
      (∀ c, ¬ SameFace D (c, s c) b ∧ ¬ SameFace D (c, s c) (D.edge b)) ∧
        Function.Injective (fun c => Quotient.mk
          (Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) (c, s c)) ∧
        ∀ f : Quotient (Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)),
          f ≠ Quotient.mk _ b → f ≠ Quotient.mk _ (D.edge b) → ∃ c, f = Quotient.mk _ (c, s c) := by
  unfold IsPotentialState
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h c c' hcc
      exact h c c' (Quotient.exact hcc)
    · intro h c c' hcc
      exact h (Quotient.sound hcc)
  · constructor
    · intro h f
      induction f using Quotient.inductionOn with
      | _ d =>
        intro h1 h2
        rcases h d with h3 | h3 | ⟨c, h3⟩
        · exact absurd (Quotient.sound h3) h1
        · exact absurd (Quotient.sound h3) h2
        · exact ⟨c, Quotient.sound h3⟩
    · intro h d
      by_cases h1 : SameFace D d b
      · exact Or.inl h1
      by_cases h2 : SameFace D d (D.edge b)
      · exact Or.inr (Or.inl h2)
      obtain ⟨c, hc⟩ := h (Quotient.mk _ d) (fun e => h1 (Quotient.exact e))
        (fun e => h2 (Quotient.exact e))
      exact Or.inr (Or.inr ⟨c, Quotient.exact hc⟩)

/-- Two of the conditions on a state imply the third.  A diagram with `n` crossings in `p` connected
pieces has `n + 2 * p` faces; so when the `n` crossings choose different faces and only the two
faces along the arc of `b` may be left out, these two are left out. -/
theorem isPotentialState_iff_injective_and_exhaustive (s : D.Crossing → ZMod 4) :
    IsPotentialState D b s ↔ (∀ c c', SameFace D (c, s c) (c', s c') → c = c') ∧
      ∀ d, SameFace D d b ∨ SameFace D d (D.edge b) ∨ ∃ c, SameFace D d (c, s c) := by
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hp : 0 < D.numPieces := D.numPieces_pos_iff.2 b.1.pos
  have hF := D.numFaces_eq
  rw [numFaces_eq_natCard_quotient] at hF
  have key : ∀ e : D.Dart, ¬ ∀ d, SameFace D d e ∨ ∃ c, SameFace D d (c, s c) := by
    intro e he
    let g : Option D.Crossing → Quotient (Equiv.Perm.SameCycle.setoid (D.rotPerm * D.edgePerm)) :=
      fun o => Quotient.mk _ (o.elim e fun c => (c, s c))
    have hg : Function.Surjective g := fun q => q.inductionOn fun d => by
      obtain h | ⟨c, h⟩ := he d
      · exact ⟨none, (Quotient.sound h).symm⟩
      · exact ⟨some c, (Quotient.sound h).symm⟩
    have hle := Nat.card_le_card_of_surjective g hg
    rw [Finite.card_option, show Nat.card D.Crossing = D.numCrossings from Nat.card_fin _] at hle
    omega
  refine fun c => ⟨fun hc => key (D.edge b) fun d => ?_, fun hc => key b fun d => ?_⟩
  · obtain h | h | h := h.2 d
    · exact Or.inr ⟨c, h.trans hc.symm⟩
    · exact Or.inl h
    · exact Or.inr h
  · obtain h | h | h := h.2 d
    · exact Or.inl h
    · exact Or.inr ⟨c, h.trans hc.symm⟩
    · exact Or.inr h

/-- The state sum as a sum over the set of states. -/
theorem potentialSum_eq_of_states (h : D.loops = 0) (l : Finset (D.Crossing → ZMod 4))
    (hl : Finset.univ.filter (IsPotentialState D b) = l) :
    potentialSum D o x (Sum.inl b) = ∑ s ∈ l, ∏ c, potentialWeight D o x (c, s c) := by
  rw [potentialSum, if_pos h, ← hl, Finset.sum_filter]

/-- The number that a list gives to a dart: the dart `(c, i)` gets the entry of the list at the
place `4 * c + i`. -/
def dartLabel (D : PD) (l : List ℕ) (d : D.Dart) : ℕ := l.getD (4 * d.1.val + d.2.val) 0

/-- The states in terms of a numbering of the faces: if two darts have the same number exactly
when they see the same face, then the conditions on a state are conditions on the numbers. -/
theorem isPotentialState_iff_of_labels (f : D.Dart → ℕ)
    (hf : ∀ d e, SameFace D d e ↔ f d = f e) (s : D.Crossing → ZMod 4) :
    IsPotentialState D b s ↔
      (∀ c, f (c, s c) ≠ f b ∧ f (c, s c) ≠ f (D.edge b)) ∧
        (∀ c c', f (c, s c) = f (c', s c') → c = c') ∧
        ∀ d, f d = f b ∨ f d = f (D.edge b) ∨ ∃ c, f d = f (c, s c) := by
  simp only [IsPotentialState, hf]

/-- The state sum in terms of a numbering of the faces. -/
theorem potentialSum_eq_of_labels (h : D.loops = 0) (f : D.Dart → ℕ)
    (hf : ∀ d e, SameFace D d e ↔ f d = f e) :
    potentialSum D o x (Sum.inl b) =
      ∑ s : D.Crossing → ZMod 4,
        if (∀ c, f (c, s c) ≠ f b ∧ f (c, s c) ≠ f (D.edge b)) ∧
            (∀ c c', f (c, s c) = f (c', s c') → c = c') ∧
            ∀ d, f d = f b ∨ f d = f (D.edge b) ∨ ∃ c, f d = f (c, s c)
        then ∏ c, potentialWeight D o x (c, s c) else 0 := by
  rw [potentialSum, if_pos h]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [isPotentialState_iff_of_labels f hf]

/-- A diagram with a component without crossings has state sum `0` at every dart. -/
theorem potentialSum_of_loops_ne_zero (h : D.loops ≠ 0) : potentialSum D o x (Sum.inl b) = 0 := by
  rw [potentialSum, if_neg h]

/-- A diagram without states has state sum `0`. -/
theorem potentialSum_of_no_state (h : ∀ s, ¬ IsPotentialState D b s) :
    potentialSum D o x (Sum.inl b) = 0 := by
  rw [potentialSum]
  split_ifs
  · exact Finset.sum_eq_zero fun s _ => if_neg (h s)
  · rfl

/-- The state sum based at a component without crossings is `1` when this component is the whole
diagram. -/
theorem potentialSum_inr_of_unknot (k : Fin D.loops) (h0 : D.numCrossings = 0)
    (h1 : D.loops = 1) : potentialSum D o x (Sum.inr k) = 1 := by
  rw [potentialSum, if_pos ⟨h0, h1⟩]

/-- The state sum based at a component without crossings is `0` when the diagram has a crossing
or another component without crossings: the link is then split. -/
theorem potentialSum_inr_of_split (k : Fin D.loops) (h : D.numCrossings ≠ 0 ∨ D.loops ≠ 1) :
    potentialSum D o x (Sum.inr k) = 0 := by
  rw [potentialSum, if_neg]
  rintro ⟨h0, h1⟩
  exact h.elim (fun h => h h0) (fun h => h h1)

/-- The weight of a corner is a signed monomial in the two variables of its crossing, hence a
unit. -/
theorem isUnit_potentialWeight (d : D.Dart) : IsUnit (potentialWeight D o x d) := by
  unfold potentialWeight
  split_ifs <;> split <;>
    first
      | exact Units.isUnit _
      | exact isUnit_one
      | exact (Units.isUnit _).neg
      | exact (Units.isUnit _).mul (Units.isUnit _)

/-- Ring homomorphisms carry the weights of the corners to the weights of the corners. -/
theorem map_potentialWeight (f : R →+* S) (d : D.Dart) :
    f (potentialWeight D o x d) =
      potentialWeight D o (fun e => Units.map (f : R →* S) (x e)) d := by
  unfold potentialWeight
  split_ifs <;> split <;> simp

/-- The state sum is compatible with ring homomorphisms: it is the value of one Laurent polynomial
with integer coefficients in the variables of the components. -/
theorem map_potentialSum (f : R →+* S) (a : D.Dart ⊕ Fin D.loops) :
    f (potentialSum D o x a) = potentialSum D o (fun e => Units.map (f : R →* S) (x e)) a := by
  rcases a with b | k
  · rw [potentialSum, potentialSum]
    split_ifs
    · rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · rw [map_prod]
        exact Finset.prod_congr rfl fun c _ => map_potentialWeight f _
      · exact map_zero f
    · exact map_zero f
  · rw [potentialSum, potentialSum]
    split_ifs
    · exact map_one f
    · exact map_zero f

/-- The states relative to a dart are the states relative to the other end of its arc. -/
theorem isPotentialState_edge (s : D.Crossing → ZMod 4) :
    IsPotentialState D (D.edge b) s ↔ IsPotentialState D b s := by
  unfold IsPotentialState
  rw [D.edge_edge]
  refine and_congr (forall_congr' fun c => and_comm) (and_congr Iff.rfl (forall_congr' fun d => ?_))
  exact or_left_comm

/-- The state sum depends on the base arc only, not on the end at which it is marked. -/
theorem potentialSum_edge :
    potentialSum D o x (Sum.inl (D.edge b)) = potentialSum D o x (Sum.inl b) := by
  simp only [potentialSum, isPotentialState_edge]

section Potential

variable {K : Type*} [Field K] {y : D.Component → Kˣ}

/-- Setting `T = 1` in the scaled variable `t T` gives back `t`. -/
theorem map_scaledVariable (t : Kˣ) :
    Units.map ((LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) : LaurentPolynomial K →+* K) :
      LaurentPolynomial K →* K) (scaledVariable t) = t := by
  ext
  simp [scaledVariable]

/-- Setting `T = 1` in `t T - t⁻¹ T⁻¹` gives `t - t⁻¹`. -/
theorem eval_scaledVariable_sub_inv (t : Kˣ) :
    LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
        ((scaledVariable t : LaurentPolynomial K) -
          ((scaledVariable t)⁻¹ : (LaurentPolynomial K)ˣ)) =
      (t : K) - ((t⁻¹ : Kˣ) : K) := by
  simp [scaledVariable]

/-- The Laurent polynomial `t T - t⁻¹ T⁻¹` is not zero. -/
theorem scaledVariable_sub_inv_ne_zero (t : Kˣ) :
    (scaledVariable t : LaurentPolynomial K) -
      ((scaledVariable t)⁻¹ : (LaurentPolynomial K)ˣ) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : LaurentPolynomial K => p.coeff 1) h
  simp [scaledVariable, ← LaurentPolynomial.single_eq_C_mul_T] at h1

/-- Setting `T = 1` in the state sum with the scaled variables gives the state sum. -/
theorem eval_potentialSum_scaledVariable (b : D.Dart ⊕ Fin D.loops) :
    LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ)
        (potentialSum D o (fun d => scaledVariable (y (D.componentOf d))) b) =
      potentialSum D o (fun d => y (D.componentOf d)) b := by
  rw [map_potentialSum]
  simp only [map_scaledVariable]

/-- The characteristic property: if the state sum relative to every base arc is `v * (t - t⁻¹)`,
with `t` the variable of the base arc, and the variable of one base arc is neither `1` nor `-1`,
then the potential function has the value `v`. -/
theorem conwayPotential_eq_of_forall {v : K} (b₀ : D.Dart ⊕ Fin D.loops)
    (h₀ : (y (Sum.elim D.componentOf D.loopComponent b₀) : K) -
      ((y (Sum.elim D.componentOf D.loopComponent b₀))⁻¹ : Kˣ) ≠ 0)
    (h : ∀ b : D.Dart ⊕ Fin D.loops, potentialSum D o (fun d => y (D.componentOf d)) b =
      v * ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
        ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ))) :
    conwayPotential D o y = v := by
  have hu : ∃! w : K, ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => y (D.componentOf d)) b =
        w * ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ)) :=
    ⟨v, h, fun w hw => mul_right_cancel₀ h₀ ((hw b₀).symm.trans (h b₀))⟩
  unfold conwayPotential
  rw [dif_pos hu]
  exact (hu.choose_spec.2 v h).symm

/-- The characteristic property in terms of a numbering of the faces, for a diagram in which
every component has a crossing. -/
theorem conwayPotential_eq_of_labels {v : K} (h : D.loops = 0) (f : D.Dart → ℕ)
    (hf : ∀ d e, SameFace D d e ↔ f d = f e) (b₀ : D.Dart)
    (h₀ : (y (D.componentOf b₀) : K) - ((y (D.componentOf b₀))⁻¹ : Kˣ) ≠ 0)
    (hv : ∀ b : D.Dart,
      (∑ s : D.Crossing → ZMod 4,
        if (∀ c, f (c, s c) ≠ f b ∧ f (c, s c) ≠ f (D.edge b)) ∧
            (∀ c c', f (c, s c) = f (c', s c') → c = c') ∧
            ∀ d, f d = f b ∨ f d = f (D.edge b) ∨ ∃ c, f d = f (c, s c)
        then ∏ c, potentialWeight D o (fun d => y (D.componentOf d)) (c, s c) else 0) =
      v * ((y (D.componentOf b) : K) - ((y (D.componentOf b))⁻¹ : Kˣ))) :
    conwayPotential D o y = v := by
  refine conwayPotential_eq_of_forall (Sum.inl b₀) h₀ fun b => ?_
  rcases b with b | k
  · exact (potentialSum_eq_of_labels h f hf).trans (hv b)
  · exact (Fin.cast h k).elim0

/-- If a Laurent polynomial `Q` fits the state sums along the line through a point, then `Q(1)`
fits the state sums at the point. -/
theorem potentialSum_eq_eval_mul {Q : LaurentPolynomial K}
    (hQ : ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => scaledVariable (y (D.componentOf d))) b =
        Q * ((scaledVariable (y (Sum.elim D.componentOf D.loopComponent b)) :
            LaurentPolynomial K) -
          ((scaledVariable (y (Sum.elim D.componentOf D.loopComponent b)))⁻¹ :
            (LaurentPolynomial K)ˣ)))
    (b : D.Dart ⊕ Fin D.loops) :
    potentialSum D o (fun d => y (D.componentOf d)) b =
      LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) Q *
        ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ)) := by
  rw [← eval_potentialSum_scaledVariable, hQ b, map_mul, eval_scaledVariable_sub_inv]

/-- At a point where the variable of every base arc is `1` or `-1`, the potential function is
`Q(1)` for the Laurent polynomial `Q` that fits the state sums along the line through the
point. -/
theorem conwayPotential_eq_eval_of_forall (b₀ : D.Dart ⊕ Fin D.loops)
    (h0 : ∀ b : D.Dart ⊕ Fin D.loops, (y (Sum.elim D.componentOf D.loopComponent b) : K) -
      ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ) = 0)
    {Q : LaurentPolynomial K}
    (hQ : ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => scaledVariable (y (D.componentOf d))) b =
        Q * ((scaledVariable (y (Sum.elim D.componentOf D.loopComponent b)) :
            LaurentPolynomial K) -
          ((scaledVariable (y (Sum.elim D.componentOf D.loopComponent b)))⁻¹ :
            (LaurentPolynomial K)ˣ))) :
    conwayPotential D o y = LaurentPolynomial.eval₂ (RingHom.id K) (1 : Kˣ) Q := by
  have h1 : ¬ ∃! v : K, ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => y (D.componentOf d)) b =
        v * ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ)) := by
    rintro ⟨v, hv, huniq⟩
    have h1 : v + 1 = v := huniq (v + 1) fun b => by rw [hv b, h0 b, mul_zero, mul_zero]
    exact absurd h1 (by simp)
  have h2 : ∃! Q' : LaurentPolynomial K, ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => scaledVariable (y (D.componentOf d))) b =
        Q' * ((scaledVariable (y (Sum.elim D.componentOf D.loopComponent b)) :
            LaurentPolynomial K) -
          ((scaledVariable (y (Sum.elim D.componentOf D.loopComponent b)))⁻¹ :
            (LaurentPolynomial K)ˣ)) :=
    ⟨Q, hQ, fun Q' hQ' => mul_right_cancel₀ (scaledVariable_sub_inv_ne_zero _)
      ((hQ' b₀).symm.trans (hQ b₀))⟩
  unfold conwayPotential
  rw [dif_neg h1, dif_pos h2]
  exact congrArg _ (h2.choose_spec.2 Q hQ).symm

/-- Where the potential function is not `0`, the state sum relative to every base arc is the
potential function times `t - t⁻¹`. -/
theorem potentialSum_eq_conwayPotential_mul (h : conwayPotential D o y ≠ 0)
    (b : D.Dart ⊕ Fin D.loops) :
    potentialSum D o (fun d => y (D.componentOf d)) b =
      conwayPotential D o y * ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
        ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ)) := by
  unfold conwayPotential at h ⊢
  split_ifs at h ⊢ with hu hQ
  · exact hu.choose_spec.1 b
  · exact potentialSum_eq_eval_mul hQ.choose_spec.1 b
  · exact absurd rfl h

/-- The stated default: where the variable of a base arc is `1` or `-1` and the state sum
relative to it is not `0`, no value is fixed, and the value is `0`; such a point is a pole of
the potential function. -/
theorem conwayPotential_eq_zero_of_potentialSum_ne (b : D.Dart ⊕ Fin D.loops)
    (hd : (y (Sum.elim D.componentOf D.loopComponent b) : K) -
      ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ) = 0)
    (hS : potentialSum D o (fun d => y (D.componentOf d)) b ≠ 0) :
    conwayPotential D o y = 0 := by
  unfold conwayPotential
  split_ifs with hu hQ
  · have e := hu.choose_spec.1 b
    rw [hd, mul_zero] at e
    exact absurd e hS
  · have e := potentialSum_eq_eval_mul hQ.choose_spec.1 b
    rw [hd, mul_zero] at e
    exact absurd e hS
  · rfl

/-- The stated default: if the state sums relative to two base arcs do not give the same number,
the value is `0`. -/
theorem conwayPotential_eq_zero_of_ne (b b' : D.Dart ⊕ Fin D.loops)
    (h : potentialSum D o (fun d => y (D.componentOf d)) b *
        ((y (Sum.elim D.componentOf D.loopComponent b') : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b'))⁻¹ : Kˣ)) ≠
      potentialSum D o (fun d => y (D.componentOf d)) b' *
        ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ))) :
    conwayPotential D o y = 0 := by
  unfold conwayPotential
  split_ifs with hu hQ
  · have e1 := hu.choose_spec.1 b
    have e2 := hu.choose_spec.1 b'
    exact absurd (by rw [e1, e2]; ring) h
  · have e1 := potentialSum_eq_eval_mul hQ.choose_spec.1 b
    have e2 := potentialSum_eq_eval_mul hQ.choose_spec.1 b'
    exact absurd (by rw [e1, e2]; ring) h
  · rfl

/-- A split diagram with a trivial component has potential `0`, in every field and at every
point: a diagram with a component without crossings, and with a crossing or a second such
component. -/
theorem conwayPotential_eq_zero_of_loops (k : Fin D.loops)
    (h : D.numCrossings ≠ 0 ∨ D.loops ≠ 1) : conwayPotential D o y = 0 := by
  have hl : D.loops ≠ 0 := (Fin.pos k).ne'
  by_cases hall : ∀ b : D.Dart ⊕ Fin D.loops,
      (y (Sum.elim D.componentOf D.loopComponent b) : K) -
        ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ) = 0
  · refine (conwayPotential_eq_eval_of_forall (Q := 0) (Sum.inr k) hall fun b => ?_).trans
      (map_zero _)
    rcases b with d | j
    · rw [potentialSum_of_loops_ne_zero hl, zero_mul]
    · rw [potentialSum_inr_of_split j h, zero_mul]
  · obtain ⟨b₀, hb₀⟩ := not_forall.mp hall
    refine conwayPotential_eq_of_forall b₀ hb₀ fun b => ?_
    rcases b with d | j
    · rw [potentialSum_of_loops_ne_zero hl, zero_mul]
    · rw [potentialSum_inr_of_split j h, zero_mul]

/-- The potential function is compatible with homomorphisms of fields, at a point where the
variable of some base arc is neither `1` nor `-1`. -/
theorem map_conwayPotential {L : Type*} [Field L] (f : K →+* L) (b₀ : D.Dart ⊕ Fin D.loops)
    (hb₀ : (y (Sum.elim D.componentOf D.loopComponent b₀) : K) -
      ((y (Sum.elim D.componentOf D.loopComponent b₀))⁻¹ : Kˣ) ≠ 0) :
    f (conwayPotential D o y) = conwayPotential D o (fun c => Units.map (f : K →* L) (y c)) := by
  have hS : ∀ b : D.Dart ⊕ Fin D.loops,
      potentialSum D o (fun d => Units.map (f : K →* L) (y (D.componentOf d))) b =
        f (potentialSum D o (fun d => y (D.componentOf d)) b) := fun b =>
    (map_potentialSum f b).symm
  have hd : ∀ b : D.Dart ⊕ Fin D.loops,
      ((Units.map (f : K →* L) (y (Sum.elim D.componentOf D.loopComponent b)) : Lˣ) : L) -
          ((Units.map (f : K →* L) (y (Sum.elim D.componentOf D.loopComponent b)))⁻¹ : Lˣ) =
        f ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ)) := fun b => by
    rw [map_sub, ← map_inv]
    rfl
  by_cases hex : ∀ b : D.Dart ⊕ Fin D.loops, potentialSum D o (fun d => y (D.componentOf d)) b =
      (potentialSum D o (fun d => y (D.componentOf d)) b₀ /
        ((y (Sum.elim D.componentOf D.loopComponent b₀) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b₀))⁻¹ : Kˣ))) *
        ((y (Sum.elim D.componentOf D.loopComponent b) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b))⁻¹ : Kˣ))
  · rw [conwayPotential_eq_of_forall b₀ hb₀ hex]
    refine (conwayPotential_eq_of_forall b₀ ?_ fun b => ?_).symm
    · rw [hd b₀]
      exact (map_ne_zero f).mpr hb₀
    · rw [hS b, hd b, ← map_mul, ← hex b]
  · obtain ⟨b₁, hb₁⟩ := not_forall.mp hex
    have hne : potentialSum D o (fun d => y (D.componentOf d)) b₁ *
        ((y (Sum.elim D.componentOf D.loopComponent b₀) : K) -
          ((y (Sum.elim D.componentOf D.loopComponent b₀))⁻¹ : Kˣ)) ≠
        potentialSum D o (fun d => y (D.componentOf d)) b₀ *
          ((y (Sum.elim D.componentOf D.loopComponent b₁) : K) -
            ((y (Sum.elim D.componentOf D.loopComponent b₁))⁻¹ : Kˣ)) := by
      intro he
      apply hb₁
      field_simp
      exact he
    rw [conwayPotential_eq_zero_of_ne b₁ b₀ hne, map_zero]
    refine (conwayPotential_eq_zero_of_ne b₁ b₀ ?_).symm
    rw [hS b₁, hS b₀, hd b₀, hd b₁, ← map_mul, ← map_mul]
    exact fun he => hne ((injective_iff_map_eq_zero f).2 (fun a ha => (map_eq_zero f).1 ha) he)

end Potential

end General

/-! ### Faces and states -/

/-- In the diagram of the unknot with one crossing, the darts `0` and `2` see the outer face. -/
theorem sameFace_kink : SameFace Example.kink ((0 : Fin 1), 0) ((0 : Fin 1), 2) := by decide

/-- The two faces enclosed by the curl are different, and different from the outer face. -/
theorem not_sameFace_kink :
    ¬ SameFace Example.kink ((0 : Fin 1), 1) ((0 : Fin 1), 3) ∧
      ¬ SameFace Example.kink ((0 : Fin 1), 0) ((0 : Fin 1), 1) := by decide

/-- The five faces of the standard diagram of the left-handed trefoil, numbered from `0` to
`4`: two darts have the same number exactly when they see the same face. -/
theorem sameFace_trefoilLeft_iff : ∀ d e, SameFace Example.trefoilLeft d e ↔
    dartLabel Example.trefoilLeft [0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] d =
      dartLabel Example.trefoilLeft [0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] e := by decide +kernel

/-- The five faces of the standard diagram of the right-handed trefoil. -/
theorem sameFace_trefoilRight_iff : ∀ d e, SameFace Example.trefoilRight d e ↔
    dartLabel Example.trefoilRight [0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] d =
      dartLabel Example.trefoilRight [0, 1, 2, 3, 0, 4, 2, 1, 0, 3, 2, 4] e := by decide +kernel

/-- The six faces of the standard diagram of the figure-eight knot. -/
theorem sameFace_figureEight_iff : ∀ d e, SameFace Example.figureEight d e ↔
    dartLabel Example.figureEight [0, 1, 2, 3, 2, 4, 0, 3, 0, 4, 5, 1, 2, 1, 5, 4] d =
      dartLabel Example.figureEight [0, 1, 2, 3, 2, 4, 0, 3, 0, 4, 5, 1, 2, 1, 5, 4] e := by
  decide +kernel

/-- The six faces of the diagram of the torus link of type `(2, 4)`. -/
theorem sameFace_torus_iff : ∀ d e, SameFace Directed.torusDiagram d e ↔
    dartLabel Directed.torusDiagram [0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 5, 3, 5, 1, 0, 3] d =
      dartLabel Directed.torusDiagram [0, 1, 2, 3, 2, 1, 4, 3, 4, 1, 5, 3, 5, 1, 0, 3] e := by
  decide +kernel

/-- The six faces of the diagram of the chain of three circles. -/
theorem sameFace_chain_iff : ∀ d e, SameFace Directed.chainDiagram d e ↔
    dartLabel Directed.chainDiagram [0, 1, 2, 3, 2, 1, 0, 3, 1, 4, 5, 0, 5, 4, 1, 0] d =
      dartLabel Directed.chainDiagram [0, 1, 2, 3, 2, 1, 0, 3, 1, 4, 5, 0, 5, 4, 1, 0] e := by
  decide +kernel

/-- The diagram of the unknot with one crossing has one state for every base dart. -/
theorem card_states_kink :
    ∀ b, (Finset.univ.filter (IsPotentialState Example.kink b)).card = 1 := by decide

/-- Relative to the dart `0` the state of the curl chooses the corner seen by the dart `3`. -/
theorem states_kink :
    Finset.univ.filter (IsPotentialState Example.kink ((0 : Fin 1), 0)) = {![3]} := by decide

/-- The corner seen by the dart `0` lies in the outer face, along the base arc: it is not
chosen by a state. -/
theorem not_isPotentialState_kink :
    ¬ IsPotentialState Example.kink ((0 : Fin 1), 0) (fun _ => 0) := by decide

/-- The standard diagram of the Hopf link has two states for every base dart. -/
theorem card_states_hopf :
    ∀ b, (Finset.univ.filter (IsPotentialState Example.hopf b)).card = 2 := by decide

/-- The states of the Hopf diagram relative to the dart `0` of the first crossing. -/
theorem states_hopf :
    Finset.univ.filter (IsPotentialState Example.hopf ((0 : Fin 2), 0)) = {![2, 1], ![3, 2]} := by
  decide

/-- The standard diagram of the trefoil has three states. -/
theorem states_trefoil :
    Finset.univ.filter (IsPotentialState Example.trefoilLeft ((0 : Fin 3), 0)) =
      {![2, 1, 1], ![3, 1, 2], ![3, 2, 3]} := by decide +kernel

/-- The standard diagram of the figure-eight knot has five states. -/
theorem card_states_figureEight :
    (Finset.univ.filter (IsPotentialState Example.figureEight ((0 : Fin 4), 0))).card = 5 := by
  rw [Finset.filter_congr fun s _ => isPotentialState_iff_of_labels _ sameFace_figureEight_iff s]
  decide +kernel

/-- A diagram in two pieces has no state: it has more faces, counted piece by piece, than
crossings and faces along the base arc. -/
theorem card_states_twoKinks :
    ∀ b, (Finset.univ.filter (IsPotentialState Directed.twoKinksDiagram b)).card = 0 := by decide

/-! ### Weights -/

/-- The four corner weights at a positive crossing with over variable `2` and under variable
`3`: `u`, `u * v⁻¹`, `-v⁻¹` and `1`, at the corners between the two arriving darts, to the right
of both strands, between the two leaving darts, and to the left of both strands. -/
theorem potentialWeight_kink :
    (potentialWeight Example.kink Example.kinkOrientation
        (fun d => if d.2 = 1 then Directed.two else Directed.three) ((0 : Fin 1), 0),
      potentialWeight Example.kink Example.kinkOrientation
        (fun d => if d.2 = 1 then Directed.two else Directed.three) ((0 : Fin 1), 1),
      potentialWeight Example.kink Example.kinkOrientation
        (fun d => if d.2 = 1 then Directed.two else Directed.three) ((0 : Fin 1), 2),
      potentialWeight Example.kink Example.kinkOrientation
        (fun d => if d.2 = 1 then Directed.two else Directed.three) ((0 : Fin 1), 3))
      = ((2 : ZMod 101), 2 * 34, -34, 1) := by decide

/-- The four corner weights at a negative crossing with over variable `2` and under variable
`3`: `u⁻¹`, `1`, `-v` and `u⁻¹ * v`. -/
theorem potentialWeight_kinkNeg :
    (potentialWeight Example.kinkNeg Example.kinkNegOrientation
        (fun d => if d.2 = 0 then Directed.two else Directed.three) ((0 : Fin 1), 0),
      potentialWeight Example.kinkNeg Example.kinkNegOrientation
        (fun d => if d.2 = 0 then Directed.two else Directed.three) ((0 : Fin 1), 1),
      potentialWeight Example.kinkNeg Example.kinkNegOrientation
        (fun d => if d.2 = 0 then Directed.two else Directed.three) ((0 : Fin 1), 2),
      potentialWeight Example.kinkNeg Example.kinkNegOrientation
        (fun d => if d.2 = 0 then Directed.two else Directed.three) ((0 : Fin 1), 3))
      = ((51 : ZMod 101), 1, -3, 51 * 3) := by decide

/-! ### Values of the state sum -/

/-- The state sum of the positive curl is `1` for every base dart. -/
theorem potentialSum_kink :
    ∀ b, potentialSum Example.kink Example.kinkOrientation (fun _ => Directed.two) (Sum.inl b) =
      1 := by decide

/-- The state sum of the negative curl is `1` for every base dart. -/
theorem potentialSum_kinkNeg :
    ∀ b, potentialSum Example.kinkNeg Example.kinkNegOrientation (fun _ => Directed.two)
      (Sum.inl b) = 1 := by decide

/-- The state sum of the two-crossing diagram of the unknot is `1` for every base dart. -/
theorem potentialSum_twoCrossingUnknot :
    ∀ b, potentialSum Example.twoCrossingUnknot Example.twoCrossingUnknotOrientation
      (fun _ => Directed.two) (Sum.inl b) = 1 := by decide

/-- The state sum of the positive Hopf link is `t - t⁻¹`, with `t` the variable of the component
of the base dart. -/
theorem potentialSum_hopfPos :
    ∀ b, potentialSum Example.hopf Example.hopfOrientation
        (fun d => Directed.values Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)
          (Example.hopf.componentOf d)) (Sum.inl b) =
      (Directed.values Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)
          (Example.hopf.componentOf b) : ZMod 101) -
        ((Directed.values Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)
          (Example.hopf.componentOf b))⁻¹ : (ZMod 101)ˣ) := by decide

/-- The state sum of the negative Hopf link is `-(t - t⁻¹)`. -/
theorem potentialSum_hopfNeg :
    ∀ b, potentialSum Example.hopf Example.hopfOrientationNeg
        (fun d => Directed.values Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)
          (Example.hopf.componentOf d)) (Sum.inl b) =
      -((Directed.values Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)
          (Example.hopf.componentOf b) : ZMod 101) -
        ((Directed.values Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)
          (Example.hopf.componentOf b))⁻¹ : (ZMod 101)ˣ)) := by decide

/-- The state sum of the left-handed trefoil at `t = 2` is `t² - 1 + t⁻²`. -/
theorem potentialSum_trefoilLeft :
    potentialSum Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => Directed.two)
      (Sum.inl ((0 : Fin 3), 0)) = 2 ^ 2 - 1 + 51 ^ 2 := by decide +kernel

/-- The state sum of the right-handed trefoil at `t = 2`, at another base dart. -/
theorem potentialSum_trefoilRight :
    potentialSum Example.trefoilRight Example.trefoilRightOrientation (fun _ => Directed.two)
      (Sum.inl ((1 : Fin 3), 3)) = 2 ^ 2 - 1 + 51 ^ 2 := by decide +kernel

/-- A split diagram has state sum `0`. -/
theorem potentialSum_twoKinks :
    ∀ b, potentialSum Directed.twoKinksDiagram Directed.twoKinks (fun _ => Directed.two)
      (Sum.inl b) = 0 := by decide

/-- A diagram with a circle without crossings has state sum `0`. -/
theorem potentialSum_kinkLoop :
    ∀ b, potentialSum Directed.kinkLoopDiagram Directed.kinkLoop (fun _ => Directed.two)
      (Sum.inl b) = 0 := by decide

/-- Changing a crossing of the trefoil diagram gives a diagram of the unknot, with state sum
`1`. -/
theorem potentialSum_trefoil_crossingChange :
    potentialSum (Example.trefoilLeft.crossingChange (0 : Fin 3))
      ⟨fun d => decide (d.2 = 2 ∨ d.2 = 3), by decide, by decide, fun i => i.elim0⟩
      (fun _ => Directed.two) (Sum.inl ((0 : Fin 3), 0)) = 1 := by decide +kernel

/-- The state sum of the figure-eight knot at `t = 2` is `-t² + 3 - t⁻²`, that is,
`-5 / 6` times `t - t⁻¹`. -/
theorem potentialSum_figureEight :
    potentialSum Example.figureEight Example.figureEightOrientation (fun _ => Directed.twoQ)
      (Sum.inl ((0 : Fin 4), 0)) = -5 / 6 * (2 - 1 / 2) :=
  (potentialSum_eq_of_labels rfl _ sameFace_figureEight_iff).trans (by decide +kernel)

/-- The state sum of the torus link of type `(2, 4)` is `t₀ t₁ + t₀⁻¹ t₁⁻¹` times `t - t⁻¹`,
with `t` the variable of the base arc: at the point `(2, 3)`, from a base arc on each
component. -/
theorem potentialSum_torus :
    potentialSum Directed.torusDiagram Directed.torus
        (fun d => Directed.valuesQ Directed.torusDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)
          (Directed.torusDiagram.componentOf d)) (Sum.inl ((0 : Fin 4), 0)) =
        (6 + 1 / 6) * (2 - 1 / 2) ∧
      potentialSum Directed.torusDiagram Directed.torus
        (fun d => Directed.valuesQ Directed.torusDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)
          (Directed.torusDiagram.componentOf d)) (Sum.inl ((0 : Fin 4), 1)) =
        (6 + 1 / 6) * (3 - 1 / 3) :=
  ⟨(potentialSum_eq_of_labels rfl _ sameFace_torus_iff).trans (by decide +kernel),
    (potentialSum_eq_of_labels rfl _ sameFace_torus_iff).trans (by decide +kernel)⟩

/-- Inverting both variables of the torus link changes the sign of `t - t⁻¹` and keeps the
potential `t₀ t₁ + t₀⁻¹ t₁⁻¹`: the state sum changes its sign. -/
theorem potentialSum_torus_inv :
    potentialSum Directed.torusDiagram Directed.torus
        (fun d => (Directed.valuesQ Directed.torusDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)
          (Directed.torusDiagram.componentOf d))⁻¹) (Sum.inl ((0 : Fin 4), 0)) =
      -((6 + 1 / 6) * (2 - 1 / 2)) :=
  (potentialSum_eq_of_labels rfl _ sameFace_torus_iff).trans (by decide +kernel)

/-- Inverting the three variables of the chain of three circles, whose potential is `t - t⁻¹`
with `t` the variable of the middle circle, changes the sign of the potential: the state sums,
from a base arc on each circle, with the variables `2`, `3` and `5`, do not change. -/
theorem potentialSum_chain_inv :
    potentialSum Directed.chainDiagram Directed.chain
        (fun d => (Directed.valuesQ Directed.chainDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)
          (Directed.chainDiagram.componentOf d))⁻¹) (Sum.inl ((0 : Fin 4), 0)) =
        (2 - 1 / 2) * (2 - 1 / 2) ∧
      potentialSum Directed.chainDiagram Directed.chain
        (fun d => (Directed.valuesQ Directed.chainDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)
          (Directed.chainDiagram.componentOf d))⁻¹) (Sum.inl ((0 : Fin 4), 1)) =
        (2 - 1 / 2) * (3 - 1 / 3) ∧
      potentialSum Directed.chainDiagram Directed.chain
        (fun d => (Directed.valuesQ Directed.chainDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)
          (Directed.chainDiagram.componentOf d))⁻¹) (Sum.inl ((2 : Fin 4), 0)) =
        (2 - 1 / 2) * (5 - 1 / 5) :=
  ⟨(potentialSum_eq_of_labels rfl _ sameFace_chain_iff).trans (by decide +kernel),
    (potentialSum_eq_of_labels rfl _ sameFace_chain_iff).trans (by decide +kernel),
    (potentialSum_eq_of_labels rfl _ sameFace_chain_iff).trans (by decide +kernel)⟩

/-! ### Values of the potential function -/

/-- The potential function of the round circle, the diagram of the unknot without crossings, is
`1 / (t - t⁻¹)`, in every field. -/
theorem conwayPotential_unknot {K : Type*} [Field K] (o : Example.unknot.Orientation)
    (x : Example.unknot.Component → Kˣ)
    (h : (x (Example.unknot.loopComponent (0 : Fin 1)) : K) -
      ((x (Example.unknot.loopComponent (0 : Fin 1)))⁻¹ : Kˣ) ≠ 0) :
    conwayPotential Example.unknot o x =
      1 / ((x (Example.unknot.loopComponent (0 : Fin 1)) : K) -
        ((x (Example.unknot.loopComponent (0 : Fin 1)))⁻¹ : Kˣ)) := by
  refine conwayPotential_eq_of_forall (Sum.inr (0 : Fin 1)) h fun b => ?_
  rcases b with d | k
  · exact d.1.elim0
  · obtain ⟨i, hi⟩ := k
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact (potentialSum_inr_of_unknot _ rfl rfl).trans (one_div_mul_cancel h).symm

/-- The value of the potential function of the round circle at `t = 2` is `2 / 3`. -/
theorem conwayPotential_unknot_two :
    conwayPotential Example.unknot
      ⟨fun d => d.1.elim0, fun d => d.1.elim0, fun d => d.1.elim0, fun _ => true⟩
      (fun _ => Directed.twoQ) = 2 / 3 :=
  conwayPotential_eq_of_forall (Sum.inr (0 : Fin 1)) (by decide +kernel) (by decide +kernel)

/-- The state sum of the positive curl is `1`, for every base dart, over every commutative ring
and at every value of the variable. -/
theorem potentialSum_kink_const {R : Type*} [CommRing R] (t : Rˣ) (b : Example.kink.Dart) :
    potentialSum Example.kink Example.kinkOrientation (fun _ => t) (Sum.inl b) = 1 := by
  have h0 : Finset.univ.filter (IsPotentialState Example.kink ((0 : Fin 1), 0)) = {![3]} := by
    decide
  have h1 : Finset.univ.filter (IsPotentialState Example.kink ((0 : Fin 1), 1)) = {![3]} := by
    decide
  have h2 : Finset.univ.filter (IsPotentialState Example.kink ((0 : Fin 1), 2)) = {![1]} := by
    decide
  have h3 : Finset.univ.filter (IsPotentialState Example.kink ((0 : Fin 1), 3)) = {![1]} := by
    decide
  have w1 : potentialWeight Example.kink Example.kinkOrientation (fun _ => t) ((0 : Fin 1), 1) =
      (t : R) * ((t⁻¹ : Rˣ) : R) := rfl
  have w3 : potentialWeight Example.kink Example.kinkOrientation (fun _ => t) ((0 : Fin 1), 3) =
      1 := rfl
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨c, i⟩ := b
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rcases hi i with rfl | rfl | rfl | rfl
  · exact (potentialSum_eq_of_states rfl _ h0).trans
      ((Finset.sum_singleton _ _).trans ((Fin.prod_univ_one _).trans w3))
  · exact (potentialSum_eq_of_states rfl _ h1).trans
      ((Finset.sum_singleton _ _).trans ((Fin.prod_univ_one _).trans w3))
  · exact (potentialSum_eq_of_states rfl _ h2).trans
      ((Finset.sum_singleton _ _).trans ((Fin.prod_univ_one _).trans
        (w1.trans (Units.mul_inv t))))
  · exact (potentialSum_eq_of_states rfl _ h3).trans
      ((Finset.sum_singleton _ _).trans ((Fin.prod_univ_one _).trans
        (w1.trans (Units.mul_inv t))))

/-- The potential function of the unknot, drawn with one crossing, is `1 / (t - t⁻¹)`, in every
field: every base arc gives this value. -/
theorem conwayPotential_kink {K : Type*} [Field K] (t : Kˣ)
    (ht : (t : K) - ((t⁻¹ : Kˣ) : K) ≠ 0) :
    conwayPotential Example.kink Example.kinkOrientation (fun _ => t) =
      1 / ((t : K) - ((t⁻¹ : Kˣ) : K)) := by
  refine conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 1), 0)) ht fun b => ?_
  rcases b with d | k
  · exact (potentialSum_kink_const t d).trans (one_div_mul_cancel ht).symm
  · exact k.elim0

/-- The potential function of the unknot at `t = 2` is `1 / (t - t⁻¹) = 2 / 3`, for the positive
curl. -/
theorem conwayPotential_kink_two :
    conwayPotential Example.kink Example.kinkOrientation (fun _ => Directed.twoQ) = 2 / 3 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 1), 0)) (by decide +kernel) (by decide +kernel)

/-- The potential function of the unknot at `t = 2`, for the negative curl. -/
theorem conwayPotential_kinkNeg_two :
    conwayPotential Example.kinkNeg Example.kinkNegOrientation (fun _ => Directed.twoQ) = 2 / 3 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 1), 0)) (by decide +kernel) (by decide +kernel)

/-- The potential function of the unknot at `t = 2`, for the diagram with two crossings. -/
theorem conwayPotential_twoCrossingUnknot_two :
    conwayPotential Example.twoCrossingUnknot Example.twoCrossingUnknotOrientation
      (fun _ => Directed.twoQ) = 2 / 3 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel) (by decide +kernel)

/-- The stated default: the potential function of a knot has a pole at `t = 1`, and the value
there is `0`. -/
theorem conwayPotential_kink_one {K : Type*} [Field K] :
    conwayPotential (K := K) Example.kink Example.kinkOrientation (fun _ => 1) = 0 :=
  conwayPotential_eq_zero_of_potentialSum_ne (Sum.inl ((0 : Fin 1), 0)) (by simp)
    (by
      rw [potentialSum_kink_const]
      exact one_ne_zero)

/-- The potential function of the positive Hopf link is `1` at the point `(2, 3)`: the base
arcs on both components give this value. -/
theorem conwayPotential_hopfPos :
    conwayPotential Example.hopf Example.hopfOrientation
      (Directed.valuesQ Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)) = 1 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel) (by decide +kernel)

/-- The potential function of the negative Hopf link is `-1` at the point `(2, 3)`. -/
theorem conwayPotential_hopfNeg :
    conwayPotential Example.hopf Example.hopfOrientationNeg
      (Directed.valuesQ Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1)) = -1 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel) (by decide +kernel)

/-- The state sum of the positive Hopf link with one variable `t` on both components is
`t - t⁻¹`, for every base dart, over every commutative ring. -/
theorem potentialSum_hopfPos_const {R : Type*} [CommRing R] (t : Rˣ) (b : Example.hopf.Dart) :
    potentialSum Example.hopf Example.hopfOrientation (fun _ => t) (Sum.inl b) =
      (t : R) - ((t⁻¹ : Rˣ) : R) := by
  have w00 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((0 : Fin 2), 0) =
      (t : R) := rfl
  have w01 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((0 : Fin 2), 1) =
      (t : R) * ((t⁻¹ : Rˣ) : R) := rfl
  have w02 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((0 : Fin 2), 2) =
      -((t⁻¹ : Rˣ) : R) := rfl
  have w03 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((0 : Fin 2), 3) =
      1 := rfl
  have w10 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((1 : Fin 2), 0) =
      -((t⁻¹ : Rˣ) : R) := rfl
  have w11 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((1 : Fin 2), 1) =
      1 := rfl
  have w12 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((1 : Fin 2), 2) =
      (t : R) := rfl
  have w13 : potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((1 : Fin 2), 3) =
      (t : R) * ((t⁻¹ : Rˣ) : R) := rfl
  have key : ∀ (b : Example.hopf.Dart) (i j i' j' : ZMod 4),
      (![i, j] : Example.hopf.Crossing → ZMod 4) ≠ ![i', j'] →
      Finset.univ.filter (IsPotentialState Example.hopf b) =
        {(![i, j] : Example.hopf.Crossing → ZMod 4), ![i', j']} →
      potentialSum Example.hopf Example.hopfOrientation (fun _ => t) (Sum.inl b) =
        potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((0 : Fin 2), i) *
            potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((1 : Fin 2), j) +
          potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((0 : Fin 2), i') *
            potentialWeight Example.hopf Example.hopfOrientation (fun _ => t) ((1 : Fin 2), j') :=
      by
    intro b i j i' j' hne hs
    exact (potentialSum_eq_of_states rfl _ hs).trans ((Finset.sum_pair hne).trans
      (congrArg₂ (· + ·) (Fin.prod_univ_two _) (Fin.prod_univ_two _)))
  have hi : ∀ b : Fin 2 × ZMod 4, b = (0, 0) ∨ b = (0, 1) ∨ b = (0, 2) ∨ b = (0, 3) ∨
      b = (1, 0) ∨ b = (1, 1) ∨ b = (1, 2) ∨ b = (1, 3) := by decide
  have hu : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := Units.mul_inv t
  rcases hi b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (key _ 2 1 3 2 (by decide) (by decide)).trans (by rw [w02, w11, w03, w12]; ring)
  · exact (key _ 0 1 3 0 (by decide) (by decide)).trans (by rw [w00, w11, w03, w10]; ring)
  · exact (key _ 0 3 1 0 (by decide) (by decide)).trans (by rw [w00, w13, w01, w10, hu]; ring)
  · exact (key _ 1 2 2 3 (by decide) (by decide)).trans (by rw [w01, w12, w02, w13, hu]; ring)
  · exact (key _ 1 2 2 3 (by decide) (by decide)).trans (by rw [w01, w12, w02, w13, hu]; ring)
  · exact (key _ 0 3 1 0 (by decide) (by decide)).trans (by rw [w00, w13, w01, w10, hu]; ring)
  · exact (key _ 0 1 3 0 (by decide) (by decide)).trans (by rw [w00, w11, w03, w10]; ring)
  · exact (key _ 2 1 3 2 (by decide) (by decide)).trans (by rw [w02, w11, w03, w12]; ring)

/-- The potential function of the positive Hopf link is `1` at every point `(t, t)` of the
diagonal, in every field: also at the points `(1, 1)` and `(-1, -1)`, where the state sums
vanish and the value is found along the line through the point. -/
theorem conwayPotential_hopfPos_diagonal {K : Type*} [Field K] (t : Kˣ) :
    conwayPotential Example.hopf Example.hopfOrientation (fun _ => t) = 1 := by
  by_cases ht : (t : K) - ((t⁻¹ : Kˣ) : K) = 0
  · refine (conwayPotential_eq_eval_of_forall (Q := 1) (Sum.inl ((0 : Fin 2), 0))
      (fun b => ht) fun b => ?_).trans (map_one _)
    rcases b with d | k
    · rw [one_mul]
      exact potentialSum_hopfPos_const _ d
    · exact k.elim0
  · refine conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) ht fun b => ?_
    rcases b with d | k
    · rw [one_mul]
      exact potentialSum_hopfPos_const _ d
    · exact k.elim0

/-- The potential function of the positive Hopf link at the point `(1, 1)` is `1`, the linking
number of the two circles. -/
theorem conwayPotential_hopfPos_one {K : Type*} [Field K] :
    conwayPotential (K := K) Example.hopf Example.hopfOrientation (fun _ => 1) = 1 :=
  conwayPotential_hopfPos_diagonal 1

/-- Inverting both variables does not change the potential of the Hopf link, a link with two
components. -/
theorem conwayPotential_hopfNeg_inv :
    conwayPotential Example.hopf Example.hopfOrientationNeg
      (fun a => (Directed.valuesQ Example.hopf ((0 : Fin 2), 0) ((0 : Fin 2), 1) a)⁻¹) = -1 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel) (by decide +kernel)

/-- The potential function of the left-handed trefoil at `t = 2` is
`(t² - 1 + t⁻²) / (t - t⁻¹) = 13 / 6`: all base arcs give this value. -/
theorem conwayPotential_trefoilLeft_two :
    conwayPotential Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => Directed.twoQ) =
      13 / 6 :=
  conwayPotential_eq_of_labels rfl _ sameFace_trefoilLeft_iff ((0 : Fin 3), 0) (by decide +kernel)
    (by decide +kernel)

/-- The potential function of the right-handed trefoil at `t = 2` is also `13 / 6`. -/
theorem conwayPotential_trefoilRight_two :
    conwayPotential Example.trefoilRight Example.trefoilRightOrientation (fun _ => Directed.twoQ) =
      13 / 6 :=
  conwayPotential_eq_of_labels rfl _ sameFace_trefoilRight_iff ((0 : Fin 3), 0)
    (by decide +kernel) (by decide +kernel)

/-- Inverting the variable changes the sign of the potential of a knot. -/
theorem conwayPotential_trefoilLeft_inv :
    conwayPotential Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => Directed.twoQ⁻¹) =
      -(13 / 6) :=
  conwayPotential_eq_of_labels rfl _ sameFace_trefoilLeft_iff ((0 : Fin 3), 0) (by decide +kernel)
    (by decide +kernel)

/-- The potential function of the chain of three circles is `t - t⁻¹`, with `t` the variable of
the middle circle: here `t = 2`, the outer circles have the variables `3` and `5`, and the base
arcs on all three circles give the same value. -/
theorem conwayPotential_chain :
    conwayPotential Directed.chainDiagram Directed.chain
      (Directed.valuesQ Directed.chainDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)) = 2 - 1 / 2 :=
  conwayPotential_eq_of_labels rfl _ sameFace_chain_iff ((0 : Fin 4), 0) (by decide +kernel)
    (by decide +kernel)

/-- Inverting the three variables changes the sign of the potential of the chain of three
circles, a link with three components. -/
theorem conwayPotential_chain_inv :
    conwayPotential Directed.chainDiagram Directed.chain
      (fun a => (Directed.valuesQ Directed.chainDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1) a)⁻¹) =
      -(2 - 1 / 2) :=
  conwayPotential_eq_of_labels rfl _ sameFace_chain_iff ((0 : Fin 4), 0) (by decide +kernel)
    (by decide +kernel)

/-- The potential function of the torus link of type `(2, 4)` is `t₀ t₁ + t₀⁻¹ t₁⁻¹`, a value
that depends on both variables: it is `6 + 1 / 6` at the point `(2, 3)`, from the base arcs on
both components. -/
theorem conwayPotential_torus :
    conwayPotential Directed.torusDiagram Directed.torus
      (Directed.valuesQ Directed.torusDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1)) = 6 + 1 / 6 :=
  conwayPotential_eq_of_labels rfl _ sameFace_torus_iff ((0 : Fin 4), 0) (by decide +kernel)
    (by decide +kernel)

/-- The potential function of the torus link of type `(2, 4)` at the point `(2, 5)` is
`10 + 1 / 10`. -/
theorem conwayPotential_torus_two_five :
    conwayPotential Directed.torusDiagram Directed.torus
      (Directed.valuesQ Directed.torusDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 0)) = 10 + 1 / 10 :=
  conwayPotential_eq_of_labels rfl _ sameFace_torus_iff ((0 : Fin 4), 0) (by decide +kernel)
    (by decide +kernel)

/-- Inverting both variables does not change the potential of the torus link of type `(2, 4)`,
a link with two components. -/
theorem conwayPotential_torus_inv :
    conwayPotential Directed.torusDiagram Directed.torus
      (fun a => (Directed.valuesQ Directed.torusDiagram ((0 : Fin 4), 0) ((0 : Fin 4), 1) a)⁻¹) =
      6 + 1 / 6 :=
  conwayPotential_eq_of_labels rfl _ sameFace_torus_iff ((0 : Fin 4), 0) (by decide +kernel)
    (by decide +kernel)

/-- Split diagrams have potential `0`: two disjoint curls. -/
theorem conwayPotential_twoKinks :
    conwayPotential Directed.twoKinksDiagram Directed.twoKinks
      (Directed.valuesQ Directed.twoKinksDiagram ((0 : Fin 2), 0) ((1 : Fin 2), 0)) = 0 :=
  conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel) (by decide +kernel)

/-- A curl together with a disjoint circle has potential `0`, in every field and at every
point. -/
theorem conwayPotential_kinkLoop {K : Type*} [Field K]
    (x : Directed.kinkLoopDiagram.Component → Kˣ) :
    conwayPotential Directed.kinkLoopDiagram Directed.kinkLoop x = 0 :=
  conwayPotential_eq_zero_of_loops (0 : Fin 1) (Or.inl (by decide))

/-- Two disjoint circles without crossings have potential `0`, in every field and at every
point. -/
theorem conwayPotential_unlink_two {K : Type*} [Field K] (o : (Example.unlink 2).Orientation)
    (x : (Example.unlink 2).Component → Kˣ) : conwayPotential (Example.unlink 2) o x = 0 :=
  conwayPotential_eq_zero_of_loops (0 : Fin 2) (Or.inr (by decide))

/-! ### The Conway polynomial -/

/-- The value of the Conway polynomial `LinkPoly.conway` at a rational number, as a sum. -/
theorem aeval_conway (D : PD) (o : D.Orientation) (z : ℚ) :
    Polynomial.aeval z (conway D o) =
      ∑ k ∈ Finset.Iic D.numCrossings, (conway.coeff D o k : ℚ) * z ^ k := by
  simp [conway, Polynomial.aeval_monomial]

/-- In one variable the potential function of a knot is its Conway polynomial `C`, the
polynomial `LinkPoly.conway`, in the variable `t - t⁻¹`: `(t - t⁻¹) ∇(t) = C(t - t⁻¹)`, here at
`t = 2` for the two trefoils and for the unknot drawn with one crossing. -/
theorem sub_inv_mul_conwayPotential_eq_aeval_conway :
    (2 - 1 / 2 : ℚ) * conwayPotential Example.trefoilLeft Example.trefoilLeftOrientation
        (fun _ => Directed.twoQ) =
      Polynomial.aeval (2 - 1 / 2 : ℚ) (conway Example.trefoilLeft Example.trefoilLeftOrientation) ∧
    (2 - 1 / 2 : ℚ) * conwayPotential Example.trefoilRight Example.trefoilRightOrientation
        (fun _ => Directed.twoQ) =
      Polynomial.aeval (2 - 1 / 2 : ℚ)
        (conway Example.trefoilRight Example.trefoilRightOrientation) ∧
    (2 - 1 / 2 : ℚ) * conwayPotential Example.kink Example.kinkOrientation
        (fun _ => Directed.twoQ) =
      Polynomial.aeval (2 - 1 / 2 : ℚ) (conway Example.kink Example.kinkOrientation) := by
  rw [conwayPotential_trefoilLeft_two, conwayPotential_trefoilRight_two, conwayPotential_kink_two,
    aeval_conway, aeval_conway, aeval_conway]
  decide +kernel

/-- The same relation for the two Hopf links, on the diagonal `t₁ = t₂ = 2`: their potentials
are `1` and `-1`, and their Conway polynomials are `z` and `-z`. -/
theorem sub_inv_mul_conwayPotential_hopf_eq_aeval_conway :
    (2 - 1 / 2 : ℚ) * conwayPotential Example.hopf Example.hopfOrientation
        (fun _ => Directed.twoQ) =
      Polynomial.aeval (2 - 1 / 2 : ℚ) (conway Example.hopf Example.hopfOrientation) ∧
    (2 - 1 / 2 : ℚ) * conwayPotential Example.hopf Example.hopfOrientationNeg
        (fun _ => Directed.twoQ) =
      Polynomial.aeval (2 - 1 / 2 : ℚ) (conway Example.hopf Example.hopfOrientationNeg) := by
  have hN : conwayPotential Example.hopf Example.hopfOrientationNeg (fun _ => Directed.twoQ) =
      -1 :=
    conwayPotential_eq_of_forall (Sum.inl ((0 : Fin 2), 0)) (by decide +kernel)
      (by decide +kernel)
  rw [conwayPotential_hopfPos_diagonal, hN, aeval_conway, aeval_conway]
  decide +kernel

end LinkPoly.ConwayPotentialSanity
