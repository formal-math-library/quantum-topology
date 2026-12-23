/-
The oriented model is multiplicative.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Join
import Canon.Lemmas.PlanarAlgebra.Annular.Representation.Existence

/-!
# The oriented model is multiplicative

Every diagram is made of caps, cups, rotations and concentric curves, so it is enough that the
weights multiply along each of these.

## Main results

* `AnnularTL.Oriented.op_mul_op`: the product of the matrices of two diagrams is that of the
  composite times the loop value for each erased circle.
* `AnnularTL.Oriented.op_eq_of_looselyEquivalent`: Dehn twists keep the matrices.
-/

namespace AnnularTL.Oriented

variable {n p s t : ℕ} {r : ℝ}

/-- The weights of two diagrams multiply to those of the composite, times the loop value for each
erased circle. -/
def Multiplies (r : ℝ) (E : Diagram p s) (D : Diagram n p) : Prop :=
  op r E * op r D = loopValue r ^ E.circles D • op r (E.comp D)

/-- Reflection keeps the products. -/
theorem Multiplies.adjoint {E : Diagram p s} {D : Diagram n p} (h : Multiplies r E D) :
    Multiplies r D.adjoint E.adjoint := by
  rw [Multiplies, op_adjoint, op_adjoint, ← Matrix.transpose_mul, h, Matrix.transpose_smul,
    ← op_adjoint, Diagram.adjoint_comp, Diagram.circles_adjoint]

/-- The product with a composite from the products with its factors. -/
theorem Multiplies.comp_right (hr : 0 < r) {F : Diagram s t} {E : Diagram p s} {D : Diagram n p}
    (hFE : Multiplies r F E) (hFED : Multiplies r (F.comp E) D) (hED : Multiplies r E D) :
    Multiplies r F (E.comp D) := by
  have h₁ : loopValue r ^ E.circles D • (op r F * op r (E.comp D)) =
      loopValue r ^ (F.circles E + (F.comp E).circles D) • op r (F.comp (E.comp D)) := by
    rw [← Matrix.mul_smul, ← hED, ← Matrix.mul_assoc, hFE, Matrix.smul_mul, hFED, smul_smul,
      ← pow_add, Diagram.comp_assoc]
  rw [← Diagram.circles_assoc, pow_add, ← smul_smul] at h₁
  exact smul_right_injective _ (pow_ne_zero _ (loopValue_ne_zero hr)) h₁

/-- A diagram multiplies with a rotation on its inside. -/
theorem multiplies_rotation (D : Diagram n p) (c : ℤ) :
    Multiplies r D (Diagram.rotation n c) := by
  rw [Multiplies, op_mul_rotation, (Diagram.comp_rotation D c).1, (Diagram.comp_rotation D c).2,
    pow_zero, one_smul]

/-- A diagram multiplies with the cap at the last two points on its inside. -/
theorem multiplies_lastCap (hr : 0 < r) (D : Diagram n p) :
    Multiplies r D (Diagram.lastCap n) := by
  rw [Multiplies, op_mul_lastCap D r hr.ne', (circles_comp_lastCap D).1, pow_zero, one_smul]

/-- A diagram multiplies with a turned cap on its inside. -/
theorem multiplies_cap (hr : 0 < r) (D : Diagram n p) (a : ℤ) :
    Multiplies r D ((Diagram.lastCap n).shiftInner a) := by
  rw [← (Diagram.comp_rotation (Diagram.lastCap n) a).1]
  exact (multiplies_lastCap hr D).comp_right hr (multiplies_rotation _ a) (multiplies_rotation _ a)

/-- A diagram multiplies with a turned cup on its inside. -/
theorem multiplies_cup (hr : 0 < r) (D : Diagram (n + 2) p) (a : ℤ) :
    Multiplies r D ((Diagram.lastCap n).shiftInner a).adjoint := by
  obtain ⟨c, hc⟩ : ∃ c : ℤ, (Diagram.rotation (n + 2) a).adjoint = Diagram.rotation (n + 2) c := by
    refine Diagram.exists_eq_rotation _ (by omega) ?_
    rw [Diagram.throughCount_eq_iff]
    intro x
    simp [Diagram.adjoint, Diagram.rotation, Diagram.shiftInner, Diagram.id, Boundary.shiftInner]
  rw [← (Diagram.comp_rotation (Diagram.lastCap n) a).1, Diagram.adjoint_comp, hc]
  refine (multiplies_rotation D c).comp_right hr (op_mul_cup _ r hr.ne') ?_
  rw [← hc]
  exact (multiplies_rotation _ a).adjoint

/-- A diagram multiplies with concentric curves on its inside. -/
theorem multiplies_concentric (D : Diagram 0 p) (e : ℕ) :
    Multiplies r D (Diagram.concentric e) := by
  obtain ⟨ha, hl, hc⟩ := Diagram.comp_concentric D e
  have h : op r (Diagram.concentric e) = (2 : ℝ) ^ e • (1 : Matrix (Fin 0 → Bool) _ ℝ) := by
    rw [← op_id r]
    exact op_eq_of_arc_eq r (funext fun x => by rcases x with x | x <;> exact x.2.elim0)
      (by simp [Diagram.concentric, Diagram.id])
  rw [Multiplies, h, Matrix.mul_smul, Matrix.mul_one, hc, pow_zero, one_smul,
    op_eq_of_arc_eq r ha hl]

/-- A curve returning to the inner circle needs two points there. -/
theorem two_le_of_throughCount_ne (D : Diagram n p) (h : D.throughCount ≠ n) : 2 ≤ n := by
  obtain ⟨u, hu⟩ := D.exists_arc_eq_shift_one_of_throughCount_ne h
  by_contra hlt
  obtain rfl : n = 1 := by have := u.2.pos; omega
  have h₁ := D.arc_translate 1 (Sum.inl u)
  have e : u.translate 1 = u.shift 1 := by
    rw [← Point.shift_mul_eq_translate]
    norm_num
  rw [show Boundary.translate 1 (Sum.inl u : Boundary 1 p) = Sum.inl (u.translate 1) from rfl,
    e, ← hu, D.arc_arc, hu,
    show Boundary.translate 1 (Sum.inl (u.shift 1) : Boundary 1 p) =
      Sum.inl ((u.shift 1).translate 1) from rfl] at h₁
  have := congrArg Point.pos (Sum.inl_injective h₁)
  rw [Point.pos_translate, Point.pos_shift] at this
  omega

/-- A diagram with a curve returning to the inner circle is the composite of a turned cap and a
smaller diagram. -/
theorem exists_eq_comp_cap (D : Diagram (n + 2) p) (h : D.throughCount ≠ n + 2) :
    ∃ (a : ℤ) (D' : Diagram n p), D = D'.comp ((Diagram.lastCap n).shiftInner a) := by
  obtain ⟨u, hu⟩ := D.exists_arc_eq_shift_one_of_throughCount_ne h
  obtain ⟨a, E, harc, -, he, hl₀, hl⟩ := Diagram.exists_cap_factorisation D hu
  refine ⟨a, E, Diagram.ext (funext fun x => (harc x).symm) ?_⟩
  show D.loops = _ + E.loops + Gluing.essentialCircles E _
  rw [hl₀, he, hl]
  omega

/-- The product of the matrices of two diagrams is that of the composite times the loop value
for each erased circle. -/
theorem op_mul_op (hr : 0 < r) (E : Diagram p s) (D : Diagram n p) :
    op r E * op r D = loopValue r ^ E.circles D • op r (E.comp D) := by
  change Multiplies r E D
  induction hN : n + p using Nat.strong_induction_on generalizing n p s with
  | _ N ih =>
    subst hN
    by_cases hin : D.throughCount = n
    · by_cases hout : D.adjoint.throughCount = p
      · have hle := D.throughCount_le
        have hle' := D.adjoint.throughCount_le
        obtain rfl : n = p := by omega
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [Diagram.eq_concentric D]
          exact multiplies_concentric E _
        · obtain ⟨c, rfl⟩ := D.exists_eq_rotation hn hin
          exact multiplies_rotation E c
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (two_le_of_throughCount_ne D.adjoint hout)
        obtain ⟨a, D', hD⟩ := exists_eq_comp_cap D.adjoint hout
        have hD' := congrArg Diagram.adjoint hD
        rw [Diagram.adjoint_adjoint, Diagram.adjoint_comp] at hD'
        subst hD'
        exact (multiplies_cup hr E a).comp_right hr (ih _ (by omega) _ _ rfl)
          (multiplies_cap hr D' a).adjoint
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (two_le_of_throughCount_ne D hin)
      obtain ⟨a, D', rfl⟩ := exists_eq_comp_cap D hin
      exact (ih _ (by omega) E D' rfl).comp_right hr (multiplies_cap hr _ a)
        (multiplies_cap hr D' a)

/-- Dehn twists keep the matrices. -/
theorem op_eq_of_looselyEquivalent {D D' : Diagram n p} (h : D.LooselyEquivalent D') :
    op r D = op r D' := by
  obtain ⟨c, rfl⟩ := h
  ext g f
  rw [Diagram.twist, op_shiftInner]
  exact congrArg _ (funext fun i => by rw [Function.comp_apply, ← neg_mul, rotIndex_mul])

end AnnularTL.Oriented
