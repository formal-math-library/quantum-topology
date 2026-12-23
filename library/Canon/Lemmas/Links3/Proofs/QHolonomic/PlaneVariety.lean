/-
The characteristic variety of a sequence at `t = -1`, in the plane.
-/
import Canon.Bridge.Proofs.CharacterVariety.APolynomial
import Canon.Bridge.Proofs.QHolonomic.Recurrence
import Canon.Lemmas.QHolonomic.TorusEvaluation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.CharacteristicVariety
import Canon.Published3.QHolonomic.PlaneVariety

/-!
# The characteristic variety of a sequence in the plane

The proofs on the AJ conjecture take the characteristic variety at `t = -1` of a sequence of Laurent
polynomials in a quantum torus of their own, and its closure as a set of pairs of complex numbers.
The points are those of the characteristic variety of the sequence in the plane.

## Main results

* `Published3.Links.PlaneVariety.mem_negOneVariety_iff`: the two sets have the same points.
-/

noncomputable section

open SkewMonoidAlgebra QHolonomic

open scoped LaurentPolynomial

namespace Published3.Links.PlaneVariety

variable {R : Type*} [CommRing R] {φ : R →+* ℂ} {t : Rˣ}

/-- A Laurent polynomial in `M` has its value at `y`. -/
private theorem torusEval_laurentInM (ht : φ t * φ t = 1) (x y : ℂˣ) (a : R[T;T⁻¹]) :
    torusEval φ t ht x y (laurentInM t a) =
      LaurentPolynomial.eval₂ (RingHom.id ℂ) y (AddMonoidAlgebra.mapRingHom ℤ φ a) := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb]
  | C_mul_T n r =>
    rw [laurentInM_C_mul_T, torusEval_smul, torusEval_e, ← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.mapRingHom_single, LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.eval₂_C_mul_T]
    simp

/-- An operator has the same values in the two quantum tori. -/
private theorem eval₂_reduceTorus (ht : φ t * φ t = 1) (hq : φ ((t ^ 2 : Rˣ) : R) = 1) (x y : ℂˣ)
    (P : Canon.QuantumTorus R (t ^ 2)) :
    LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) y) x
      (Canon.reduceTorus φ hq P) = torusEval φ t ht x y (fromCanonTorus t P) := by
  induction P using SkewMonoidAlgebra.induction_on with
  | zero => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | single g a =>
    have hr : Canon.reduceTorus φ hq (single g a) =
        LaurentPolynomial.C (AddMonoidAlgebra.mapRingHom ℤ φ a) * LaurentPolynomial.T g.exp :=
      liftNC_single _ _ _ _
    rw [hr, LaurentPolynomial.eval₂_C_mul_T,
      show single g a = Canon.QuantumTorus.term (t ^ 2) a g.exp from rfl, fromCanonTorus_term,
      map_mul, torusEval_e, torusEval_laurentInM]
    simp

/-- The Zariski closures of a set of pairs and of the same set of points `![l, m]`. -/
private theorem mem_planeZariskiClosure_iff (V : Set (Fin 2 → ℂ)) (x : ℂ × ℂ) :
    x ∈ Canon.CharacterVariety.planeZariskiClosure {y | ![y.1, y.2] ∈ V} ↔
      ![x.1, x.2] ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) := by
  refine (APolynomial.toIterated (R := ℂ)).surjective.forall.trans (forall_congr' fun p => ?_)
  simp only [APolynomial.evalEval_toIterated]
  refine imp_congr_left ⟨fun h v hv => ?_, fun h y hy => h _ hy⟩
  have e : v = ![v 0, v 1] := List.ofFn_inj.1 rfl
  rw [e] at hv ⊢
  exact h (v 0, v 1) hv

/-- The characteristic varieties of a sequence in the two quantum tori. -/
private theorem characteristicVariety_recurrenceIdeal (ht : φ t * φ t = 1) {q : Rˣ}
    (hqt : q = t ^ 2) (hq : φ q = 1) (f : ℤ → R) :
    Canon.characteristicVariety φ hq (Canon.recurrenceIdeal q f) =
      {y | ![y.1, y.2] ∈ _root_.QHolonomic.characteristicVariety φ t ht (recurrenceIdeal t f)} := by
  subst hqt
  ext y
  rw [characteristicVariety_eq]
  refine exists₂_congr fun l m => ?_
  rw [Prod.ext_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [(fromCanonTorus_surjective t).forall]
  refine forall_congr' fun P => ?_
  rw [eval₂_reduceTorus ht]
  refine imp_congr_left ?_
  change Canon.QuantumTorus.act (t ^ 2) P f = 0 ↔ torusAction t (fromCanonTorus t P) f = 0
  rw [torusAction_fromCanonTorus]

/-- **The characteristic variety at `t = -1`** of a sequence in `ℤ[t, t⁻¹]`, as a subset of the
plane. -/
theorem mem_negOneVariety_iff {t : ℂ[T;T⁻¹]ˣ} (ht : (t : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (ht' : Canon.evalNegOne t * Canon.evalNegOne t = 1) (J : ℤ → ℤ[T;T⁻¹]) (x : ℂ × ℂ) :
    x ∈ Canon.negOneVariety J ↔ ![x.1, x.2] ∈ Published3.QHolonomic.planeCharacteristicVariety
      Canon.evalNegOne t ht' fun n => Canon.laurentComplexification (J n) := by
  rw [Canon.negOneVariety, characteristicVariety_recurrenceIdeal ht' (Units.ext ?_)]
  · exact mem_planeZariskiClosure_iff _ x
  · rw [Units.val_pow_eq_pow_val, ht, LaurentPolynomial.T_pow]
    rfl

end Published3.Links.PlaneVariety
