import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.EvalPairExchange
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.Mixing.Slides
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.NoncommRing

/-!
# Polynomials in the dots of two actions as values in endomorphism algebras

The polynomials in dots of two and three upward strands are the values of `KLR.evalPair` and
`KLR.dividedDiff` in endomorphism algebras. So they pass through morphisms that carry the dots,
and a crossing exchanges them up to a divided difference.

## Main statements

* `Canon.KLR.mul_evalPair_sub_evalPair_mul`: the commutator of a value with a crossing.
* `Canon.TwoKacMoody.Action.evalPair₂_eq`, `Canon.TwoKacMoody.Action.evalDiff₃_eq`
-/

noncomputable section

open CategoryTheory

namespace Canon.KLR

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {u v w t : A}

/-- If `t` turns `u` into `w` up to `1`, it turns powers up to the sum of the mixed powers. -/
lemma mul_pow_sub_pow_mul (h : t * u - w * t = 1) (huw : Commute u w) (m : ℕ) :
    t * u ^ m - w ^ m * t = ∑ n ∈ Finset.range m, u ^ n * w ^ (m - 1 - n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc t * u ^ (m + 1) - w ^ (m + 1) * t =
          (t * u - w * t) * u ^ m + w * (t * u ^ m - w ^ m * t) := by
          simp only [pow_succ']
          noncomm_ring
      _ = _ := by
        rw [h, one_mul, ih, Finset.mul_sum, Finset.sum_range_succ, add_comm, Nat.add_sub_cancel,
          Nat.sub_self, pow_zero, mul_one]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n hn => ?_) rfl
        rw [← mul_assoc, ← (huw.pow_left n).eq, mul_assoc, ← pow_succ']
        congr 2
        have := Finset.mem_range.1 hn
        omega

/-- If `t` turns `u` into `w` up to `1` and commutes with `v`, it turns the values of a polynomial
up to the divided difference. -/
lemma mul_evalPair_sub_evalPair_mul (p : MvPolynomial (Fin 2) k) (h : t * u - w * t = 1)
    (huw : Commute u w) (hv : Commute v t) :
    t * evalPair p u v - evalPair p w v * t = dividedDiff p u v w := by
  rw [evalPair, evalPair, dividedDiff, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  refine congrArg _ ?_
  rw [mul_assoc (w ^ m 0), (hv.pow_left (m 1)).eq, ← mul_assoc, ← mul_assoc, ← sub_mul,
    mul_pow_sub_pow_mul h huw]

end Canon.KLR

namespace Canon.TwoKacMoody.Action

open SignedIndex KLR MvPolynomial

universe u v w z

variable {k : Type z} [CommRing k] {D : Type v} [Category.{w} D] [Preadditive D] [Linear k D]

section intertwine

variable {M N : D} {a b c : End M} {a' b' c' : End N} {P : M ⟶ N}

lemma sum_intertwine {ι : Type*} (s : Finset ι) {x : ι → End M} {y : ι → End N}
    (h : ∀ n ∈ s, x n ≫ P = P ≫ y n) :
    (∑ n ∈ s, x n : End M) ≫ P = P ≫ (∑ n ∈ s, y n : End N) :=
  (Preadditive.sum_comp s x P).trans
    ((Finset.sum_congr rfl h).trans (Preadditive.comp_sum s P y).symm)

lemma smul_intertwine (r : k) {x : End M} {y : End N} (h : x ≫ P = P ≫ y) :
    (r • x : End M) ≫ P = P ≫ (r • y : End N) :=
  (Linear.smul_comp _ _ _ r x P).trans
    ((congrArg (r • ·) h).trans (Linear.comp_smul _ _ _ P r y).symm)

omit [Preadditive D] in
lemma mul_intertwine (ha : a ≫ P = P ≫ a') (hb : b ≫ P = P ≫ b') :
    (a * b : End M) ≫ P = P ≫ (a' * b' : End N) := by
  rw [End.mul_def, End.mul_def, Category.assoc, ha, reassoc_of% hb]

omit [Preadditive D] in
lemma pow_intertwine (h : a ≫ P = P ≫ a') (n : ℕ) :
    (a ^ n : End M) ≫ P = P ≫ (a' ^ n : End N) := by
  induction n with
  | zero => exact (Category.id_comp P).trans (Category.comp_id P).symm
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact mul_intertwine ih h

lemma evalPair_intertwine (p : MvPolynomial (Fin 2) k) (ha : a ≫ P = P ≫ a')
    (hb : b ≫ P = P ≫ b') :
    (evalPair p a b : End M) ≫ P = P ≫ (evalPair p a' b' : End N) :=
  sum_intertwine _ fun _ _ => smul_intertwine _
    (mul_intertwine (pow_intertwine ha _) (pow_intertwine hb _))

lemma dividedDiff_intertwine (p : MvPolynomial (Fin 2) k) (ha : a ≫ P = P ≫ a')
    (hb : b ≫ P = P ≫ b') (hc : c ≫ P = P ≫ c') :
    (dividedDiff p a b c : End M) ≫ P = P ≫ (dividedDiff p a' b' c' : End N) :=
  sum_intertwine _ fun _ _ => smul_intertwine _
    (mul_intertwine (sum_intertwine _ fun _ _ =>
      mul_intertwine (pow_intertwine ha _) (pow_intertwine hc _)) (pow_intertwine hb _))

lemma map_evalPair_end {E : Type*} [Category E] [Preadditive E] [Linear k E] (F : D ⥤ E)
    [F.Additive] [F.Linear k] (p : MvPolynomial (Fin 2) k) (a b : End M) :
    F.map (evalPair p a b : End M) =
      (evalPair p (F.mapEnd M a) (F.mapEnd M b) : End (F.obj M)) := by
  refine (F.map_sum (fun m => (coeff m p • (a ^ m 0 * b ^ m 1) : M ⟶ M)) p.support).trans
    (Finset.sum_congr rfl fun m _ => (F.map_smul _ _).trans (congrArg _ ?_))
  rw [← map_pow, ← map_pow, ← map_mul]
  rfl

end intertwine

variable {I : Type u}

/-- A polynomial in the dots of two strands is a value in the endomorphism algebra. -/
lemma evalPair₂_eq (A B : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    evalPair₂ A B p i j M = evalPair p (End.of ((A.dot i).app ((B.G (pos j)).obj M)))
      (End.of ((A.G (pos i)).map ((B.dot j).app M))) := by
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  rw [← dotPow_app_eq_pow A i (m 0), ← map_dotPow_app B (A.G (pos i)) j (m 1)]
  exact ((A.dotPow i (m 0)).naturality ((B.dotPow j (m 1)).app M)).symm

/-- A divided difference in the dots of three strands is a value in the endomorphism algebra. -/
lemma evalDiff₃_eq (A C B : Action k D I) (p : MvPolynomial (Fin 2) k) (i j : I) (M : D) :
    evalDiff₃ A C B p i j M =
      dividedDiff p (End.of ((A.dot i).app ((C.G (pos j)).obj ((B.G (pos i)).obj M))))
        (End.of ((A.G (pos i)).map ((C.dot j).app ((B.G (pos i)).obj M))))
        (End.of ((A.G (pos i)).map ((C.G (pos j)).map ((B.dot i).app M)))) := by
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  rw [← map_dotPow_app C (A.G (pos i)) j (m 1), End.mul_def]
  refine Eq.trans (Finset.sum_congr rfl fun n _ => ?_) (Preadditive.comp_sum _ _ _).symm
  have e : End.of ((A.G (pos i)).map ((C.G (pos j)).map ((B.dotPow i (m 0 - 1 - n)).app M))) =
      End.of ((A.G (pos i)).map ((C.G (pos j)).map ((B.dot i).app M))) ^ (m 0 - 1 - n) :=
    map_dotPow_app B (C.G (pos j) ⋙ A.G (pos i)) i _ M
  rw [← dotPow_app_eq_pow A i n, ← e, End.mul_def]
  have h₁ := (A.dotPow i n).naturality ((C.G (pos j)).map ((B.dotPow i (m 0 - 1 - n)).app M))
  have h₂ := (A.dotPow i n).naturality ((C.dotPow j (m 1)).app ((B.G (pos i)).obj M))
  have h₃ := congrArg (A.G (pos i)).map
    ((C.dotPow j (m 1)).naturality ((B.dotPow i (m 0 - 1 - n)).app M))
  simp only [Functor.map_comp] at h₃
  simp only [End.of, Category.assoc]
  rw [← reassoc_of% h₃, h₂, reassoc_of% h₁]

end Canon.TwoKacMoody.Action

end
