import Canon.Lemmas.StatementNotions.Supercohomology.GroupLaw

/-!
# Pontryagin squares of the Majorana layers

The phases of a cocycle can be multiplied by the fourth root of unity whose exponent is the
Pontryagin square of the Majorana layer.  This takes a stack of two cocycles with the Majorana
layers `n` and `m` to the stack of the two new ones up to a gauge transformation, if the phases of
the first stack are multiplied by the additional sign of `n ∪ m`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat

namespace StatementNotions

namespace Supersimplex

open Supercocycle BitExpr

variable {ι κ : Type} {n m : ι → ι → ι → ZMod 2}

/-- Twice the Pontryagin square `n ∪ n - n ∪₁ dn` of a cocycle of degree two. -/
def squareRoot (n : ι → ι → ι → ZMod 2) (a b c d e : ι) : ZMod 8 :=
  2 * (lift (n a b c) * lift (n c d e) -
    lift (n a d e) * (lift (n b c d) - lift (n a c d) + lift (n a b d) - lift (n a b c)) -
    lift (n a b e) * (lift (n c d e) - lift (n b d e) + lift (n b c e) - lift (n b c d)))

set_option maxRecDepth 100000 in
/-- The Pontryagin square is a cocycle. -/
theorem squareRoot_coboundary (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (v : Fin 7 → ι) :
    let N := squareRoot n
    N (v 1) (v 2) (v 3) (v 4) (v 5) - N (v 0) (v 2) (v 3) (v 4) (v 5) +
      N (v 0) (v 1) (v 3) (v 4) (v 5) - N (v 0) (v 1) (v 2) (v 4) (v 5) +
      N (v 0) (v 1) (v 2) (v 3) (v 5) - N (v 0) (v 1) (v 2) (v 3) (v 4) = 0 := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2 := fun _ p q r _ => n p q r
  have h0 := lift_triangle x v 0 hn rfl
  simp only [squareRoot, h0, sub_eq_add_neg, eval_add, eval_mul, eval_neg, eval_two]
  exact eval_eq_zero _ (by decide +kernel)

/-- The cochain whose coboundary compares the Pontryagin square of a sum with the sum of the
squares. -/
def crossRoot (n m : ι → ι → ι → ZMod 2) (a b c d : ι) : ZMod 8 :=
  2 * (lift (n a c d) * lift (m a b c) - lift (n a b d) * lift (m b c d)) +
    2 * (2 * lift (n a b c * n a c d * m a c d + n a b d * n b c d * m a b d +
      n a b c * m a b c * m a c d + n b c d * m a b d * m b c d))

set_option maxRecDepth 100000 in
/-- The Pontryagin square is quadratic. -/
theorem squareRoot_add (hn : ∀ a b c d, n b c d + n a c d + n a b d + n a b c = 0)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0) (v : Fin 7 → ι) :
    let F := crossRoot n m
    squareRoot (fun a b c => n a b c + m a b c) (v 0) (v 1) (v 2) (v 3) (v 4) =
      squareRoot n (v 0) (v 1) (v 2) (v 3) (v 4) + squareRoot m (v 0) (v 1) (v 2) (v 3) (v 4) +
        2 * (2 * lift (n (v 0) (v 1) (v 2) * m (v 2) (v 3) (v 4))) +
        (F (v 1) (v 2) (v 3) (v 4) - F (v 0) (v 2) (v 3) (v 4) + F (v 0) (v 1) (v 3) (v 4) -
          F (v 0) (v 1) (v 2) (v 4) + F (v 0) (v 1) (v 2) (v 3)) := by
  let x : ℕ → ι → ι → ι → ι → ZMod 2
    | 0 => fun p q r _ => n p q r
    | _ => fun p q r _ => m p q r
  have h0 := lift_triangle x v 0 hn rfl
  have h1 := lift_triangle x v 1 hm rfl
  simp only [squareRoot, crossRoot, lift_add, lift_mul, h0, h1, sub_eq_add_neg, eval_add, eval_mul,
    eval_neg, eval_two, eval_liftAdd]
  exact eval_eq_eval _ _ (by decide +kernel)

/-- The cocycle with the phases multiplied by a power of the eighth root of unity given by the
Pontryagin square of the Majorana layer. -/
noncomputable def square (k : ZMod 8) (x : Supersimplex ι) : Supersimplex ι :=
  x.change x.parity x.fermion (fun a b c d e => k * squareRoot x.majorana a b c d e)
    (fun _ => x.coboundary_fermion _ _ _ _ _)
    (fun v => by linear_combination k * squareRoot_coboundary x.majorana_coboundary v)

theorem square_add (j k : ZMod 8) (x : Supersimplex ι) :
    square (j + k) x = square k (square j x) := by
  refine Supersimplex.ext rfl rfl rfl ?_
  funext a b c d e
  refine (congrArg (x.phase a b c d e * root ·) (add_mul j k _)).trans ?_
  rw [root_add, ← mul_assoc]
  rfl

theorem square_zero (x : Supersimplex ι) : square 0 x = x := by
  refine Supersimplex.ext rfl rfl rfl ?_
  funext a b c d e
  refine (congrArg (x.phase a b c d e * root ·) (zero_mul _)).trans ?_
  rw [root_zero, mul_one]

/-- The stack of two cocycles with the additional sign of `n ∪ m` in the phases, multiplied by the
Pontryagin square, is the stack of the new cocycles up to a gauge transformation. -/
theorem square_stack {x y z : Supersimplex ι} (h : y.parity = x.parity)
    (hp : z.parity = x.parity) (hm : z.majorana = (stack x y h).majorana)
    (hf : z.fermion = (stack x y h).fermion)
    (hν : ∀ a b c d e, z.phase a b c d e = (stack x y h).phase a b c d e *
      (-1) ^ (x.majorana a b c * y.majorana c d e).val) :
    square 1 z = gauge 0 (crossRoot x.majorana y.majorana)
      (stack (square 1 x) (square 1 y) h) := by
  refine Supersimplex.ext hp hm ?_ ?_
  · refine hf.trans (funext fun a => funext fun b => funext fun c => funext fun d => ?_)
    simp only [gauge, change, coboundaryTwo, Pi.zero_apply, add_zero]
    rfl
  · funext a b c d e
    have h1 : squareRoot z.majorana a b c d e = _ := (congrArg (squareRoot · a b c d e) hm).trans
      (squareRoot_add x.majorana_coboundary y.majorana_coboundary ![a, b, c, d, e, e, e])
    have h2 (p q : ℂˣ) (s l j k f : ZMod 8) :
        p * q * root s * root (2 * (2 * l)) * root (j + k + 2 * (2 * l) + f) =
          p * root j * (q * root k) * root s * root (2 * (2 * lift 0) + f) := by
      have h3 : (8 : ZMod 8) = 0 := rfl
      have h4 : s + 2 * (2 * l) + (j + k + 2 * (2 * l) + f) =
          j + k + s + (2 * (2 * lift 0) + f) := by
        rw [show lift 0 = 0 from rfl]
        linear_combination l * h3
      rw [mul_assoc (p * q), mul_assoc (p * q), ← root_add, ← root_add, h4]
      simp only [root_add]
      ac_rfl
    simp only [square, gauge, change, one_mul, gaugeSign_zero]
    rw [hν, h1, neg_one_pow_val]
    exact h2 _ _ _ _ _ _ _

end Supersimplex

open Supercocycle Supersimplex

/-- The map of the superspace of supercohomology that multiplies the phases by a power of the eighth
root of unity given by the Pontryagin square of the Majorana layer. -/
noncomputable def squareMap (k : ZMod 8) : supercohomologySpace ⟶ supercohomologySpace where
  hom := { app := fun _ => ↾square k }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => Supersimplex.ext rfl rfl rfl rfl

variable [SSet.KanComplex supercohomologySpace.X]

/-- Multiplication of the phases by the Pontryagin square, on homotopy classes of maps. -/
noncomputable def squareEquiv (X : Superspace.{0}) :
    SSet.π₀ (Superspace.mapSpace X supercohomologySpace) ≃
      SSet.π₀ (Superspace.mapSpace X supercohomologySpace) where
  toFun := SSet.mapπ₀ (Superspace.mapSpacePost X (squareMap 1))
  invFun := SSet.mapπ₀ (Superspace.mapSpacePost X (squareMap (-1)))
  left_inv a := by
    induction a with | mk f
    refine congrArg SSet.π₀.mk (map_ext fun p => (square_add 1 (-1) (value f p)).symm.trans ?_)
    rw [add_neg_cancel, square_zero]
  right_inv a := by
    induction a with | mk f
    refine congrArg SSet.π₀.mk (map_ext fun p => (square_add (-1) 1 (value f p)).symm.trans ?_)
    rw [neg_add_cancel, square_zero]

/-- The sum of the classes of two maps is the class of their stack. -/
theorem classSum_of_isStack {X : Superspace.{0}}
    {f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (H : ∀ c b p, IsStack (f.1.app c b p) (g.1.app c b p) (h.1.app c b p)) :
    classSum (SSet.π₀.mk f) (SSet.π₀.mk g) = SSet.π₀.mk h := by
  refine congrArg SSet.π₀.mk (map_ext fun p => ?_)
  obtain ⟨h1, h2⟩ := isStack_iff.1 (H _ _ p)
  exact (sum_eq_stack _ _ h1).trans h2.symm

/-- Multiplication of the phases by the Pontryagin square takes stacks with the additional sign of
`n ∪ m` to sums of classes. -/
theorem classSum_squareEquiv {X : Superspace.{0}}
    {f g h : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌}
    (H : ∀ {c : SimplexCategoryᵒᵖ}
      (p : (homotopyFixedPoints.universalSpace BZTwo.{0}.X ⊗ X.X).obj c),
      ∃ e : (value g p).parity = (value f p).parity, (value h p).parity = (value f p).parity ∧
        (value h p).majorana = (stack (value f p) (value g p) e).majorana ∧
        (value h p).fermion = (stack (value f p) (value g p) e).fermion ∧
        ∀ i j k l m, (value h p).phase i j k l m =
          (stack (value f p) (value g p) e).phase i j k l m *
            (-1) ^ ((value f p).majorana i j k * (value g p).majorana k l m).val) :
    classSum (squareEquiv X (SSet.π₀.mk f)) (squareEquiv X (SSet.π₀.mk g)) =
      squareEquiv X (SSet.π₀.mk h) := by
  refine mk_eq_mk ![f, g] (fun w x => gauge 0
    (fun i j k l => lift (w i) * crossRoot (x 0).majorana (x 1).majorana i j k l)
    (sum (square 1 (x 0)) (square 1 (x 1)))) (fun φ w x => rfl)
    (fun p w x => ?_) (fun p => ?_) fun p => ?_
  · exact (congrArg (gauge _ _) (sum_translate p (square 1 (x 0)) (square 1 (x 1)))).trans
      (gauge_translate _ _ _ _)
  · refine (gauge_zero _).symm.trans (congrArg (gauge _ · _) ?_)
    exact funext fun i => funext fun j => funext fun k => funext fun l => (zero_mul _).symm
  · obtain ⟨e, h1, h2, h3, h4⟩ := H p
    have h5 := sum_eq_stack (square 1 (value f p)) (square 1 (value g p)) e
    refine (square_stack e h1 h2 h3 h4).trans (congrArg₂ (gauge 0) ?_ h5.symm)
    exact funext fun i => funext fun j => funext fun k => funext fun l => (one_mul _).symm

end StatementNotions
