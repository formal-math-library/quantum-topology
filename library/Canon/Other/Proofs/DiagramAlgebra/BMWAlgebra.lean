import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Birman–Murakami–Wenzl algebras

The algebra on `n` strands over a commutative ring is presented by crossings `g i`, their
inverses, and cup-caps `e i`, where `i : Fin (n - 1)` stands for the strands `i + 1` and `i + 2`.
The sign convention is that of the Kauffman polynomial `L₊ + L₋ = z (L₀ + L_∞)`, as in Zinno's
presentation and in Birman–Wenzl's, and not that of the Dubrovnik polynomial
`L₊ - L₋ = z (L₀ - L_∞)`.
-/

noncomputable section

namespace Canon

universe u v

/-- Parameters of a BMW algebra: a unit `a` for kinks, elements `z` for the skein relation and `δ`
for the loop value, tied by `a + a⁻¹ = z (δ + 1)`.

-/
structure BMWParameters (R : Type u) [CommRing R] where
  /-- The factor of a kink. -/
  a : Rˣ
  /-- The skein parameter. -/
  z : R
  /-- The value of a free loop. -/
  δ : R
  a_add_inv : (a : R) + ↑a⁻¹ = z * (δ + 1)

/-- The symbols that generate the BMW algebra on `n` strands. -/
inductive BMWGenerator (n : ℕ) : Type
  /-- The crossing of two neighbouring strands. -/
  | g (i : Fin (n - 1))
  /-- The opposite crossing. -/
  | gInv (i : Fin (n - 1))
  /-- The cup-cap on two neighbouring strands. -/
  | e (i : Fin (n - 1))

variable {R : Type u} [CommRing R]

/-- The free-algebra element of a generating symbol. -/
abbrev BMWGenerator.toFree (R : Type u) [CommRing R] {n : ℕ} (x : BMWGenerator n) :
    FreeAlgebra R (BMWGenerator n) :=
  FreeAlgebra.ι R x

open BMWGenerator in
/-- The defining relations of the BMW algebra.

-/
inductive BMWRel (p : BMWParameters R) (n : ℕ) :
    FreeAlgebra R (BMWGenerator n) → FreeAlgebra R (BMWGenerator n) → Prop
  | g_mul_inv (i) : BMWRel p n (toFree R (g i) * toFree R (gInv i)) 1
  | inv_mul_g (i) : BMWRel p n (toFree R (gInv i) * toFree R (g i)) 1
  | e_mul_self (i) : BMWRel p n (toFree R (e i) * toFree R (e i)) (p.δ • toFree R (e i))
  | braid (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
      BMWRel p n (toFree R (g i) * toFree R (g j) * toFree R (g i))
        (toFree R (g j) * toFree R (g i) * toFree R (g j))
  | g_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      BMWRel p n (toFree R (g i) * toFree R (g j)) (toFree R (g j) * toFree R (g i))
  | g_e_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      BMWRel p n (toFree R (g i) * toFree R (e j)) (toFree R (e j) * toFree R (g i))
  | e_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      BMWRel p n (toFree R (e i) * toFree R (e j)) (toFree R (e j) * toFree R (e i))
  | e_mul_e_mul_e (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      BMWRel p n (toFree R (e i) * toFree R (e j) * toFree R (e i)) (toFree R (e i))
  | g_mul_g_mul_e (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      BMWRel p n (toFree R (g i) * toFree R (g j) * toFree R (e i))
        (toFree R (e j) * toFree R (e i))
  | e_mul_g_mul_g (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      BMWRel p n (toFree R (e i) * toFree R (g j) * toFree R (g i))
        (toFree R (e i) * toFree R (e j))
  | skein (i) : BMWRel p n (toFree R (g i) + toFree R (gInv i)) (p.z • (1 + toFree R (e i)))
  | g_mul_e (i) : BMWRel p n (toFree R (g i) * toFree R (e i)) ((↑p.a⁻¹ : R) • toFree R (e i))
  | e_mul_g (i) : BMWRel p n (toFree R (e i) * toFree R (g i)) ((↑p.a⁻¹ : R) • toFree R (e i))
  | e_mul_g_mul_e (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      BMWRel p n (toFree R (e i) * toFree R (g j) * toFree R (e i))
        ((p.a : R) • toFree R (e i))

/-- The Birman–Murakami–Wenzl algebra on `n` strands, in the form of Birman–Wenzl and Zinno that
matches the Kauffman polynomial: the sum of a crossing and its inverse is `z (1 + e)`.


-/
abbrev BMWAlgebra (p : BMWParameters R) (n : ℕ) : Type u :=
  RingQuot (BMWRel p n)

namespace BMWAlgebra

variable {p : BMWParameters R} {n : ℕ}

/-- The image of a generating symbol in the BMW algebra. -/
def of (p : BMWParameters R) {n : ℕ} (x : BMWGenerator n) : BMWAlgebra p n :=
  RingQuot.mkAlgHom R _ (FreeAlgebra.ι R x)

lemma mk_rel {x y : FreeAlgebra R (BMWGenerator n)} (h : BMWRel p n x y) :
    RingQuot.mkAlgHom R (BMWRel p n) x = RingQuot.mkAlgHom R (BMWRel p n) y :=
  RingQuot.mkAlgHom_rel R h

/-- The crossing `g_{i+1}`, a unit of the BMW algebra.


-/
def g (p : BMWParameters R) {n : ℕ} (i : Fin (n - 1)) : (BMWAlgebra p n)ˣ where
  val := of p (.g i)
  inv := of p (.gInv i)
  val_inv := by simpa [of] using mk_rel (BMWRel.g_mul_inv (p := p) i)
  inv_val := by simpa [of] using mk_rel (BMWRel.inv_mul_g (p := p) i)

/-- The cup-cap `e_{i+1}` of the BMW algebra.


-/
def e (p : BMWParameters R) {n : ℕ} (i : Fin (n - 1)) : BMWAlgebra p n :=
  of p (.e i)

lemma e_mul_self (i : Fin (n - 1)) : e p i * e p i = p.δ • e p i := by
  simpa [e, of] using mk_rel (BMWRel.e_mul_self (p := p) i)

lemma g_add_inv (i : Fin (n - 1)) :
    (g p i : BMWAlgebra p n) + ↑(g p i)⁻¹ = p.z • (1 + e p i) := by
  simpa [g, e, of] using mk_rel (BMWRel.skein (p := p) i)

lemma g_mul_e (i : Fin (n - 1)) :
    (g p i : BMWAlgebra p n) * e p i = (↑p.a⁻¹ : R) • e p i := by
  simpa [g, e, of] using mk_rel (BMWRel.g_mul_e (p := p) i)

lemma e_mul_g (i : Fin (n - 1)) :
    e p i * (g p i : BMWAlgebra p n) = (↑p.a⁻¹ : R) • e p i := by
  simpa [g, e, of] using mk_rel (BMWRel.e_mul_g (p := p) i)

lemma braid (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j) :
    g p i * g p j * g p i = g p j * g p i * g p j :=
  Units.ext <| by simpa [g, of] using mk_rel (BMWRel.braid (p := p) i j h)

lemma g_comm (i j : Fin (n - 1)) (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    g p i * g p j = g p j * g p i :=
  Units.ext <| by simpa [g, of] using mk_rel (BMWRel.g_comm (p := p) i j h)

/-- The homomorphism out of the BMW algebra given by values of the generators that respect the
relations. -/
def lift {A : Type v} [Ring A] [Algebra R A] (f : BMWGenerator n → A)
    (hf : ∀ ⦃x y⦄, BMWRel p n x y → FreeAlgebra.lift R f x = FreeAlgebra.lift R f y) :
    BMWAlgebra p n →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, hf⟩

@[simp]
lemma lift_of {A : Type v} [Ring A] [Algebra R A] (f : BMWGenerator n → A)
    (hf : ∀ ⦃x y⦄, BMWRel p n x y → FreeAlgebra.lift R f x = FreeAlgebra.lift R f y)
    (x : BMWGenerator n) : lift f hf (of p x) = f x := by
  simp [lift, of]

/-- A generating symbol on `n` strands, read on `n + 1` strands. -/
def liftGenerator : BMWGenerator n → BMWGenerator (n + 1)
  | .g i => .g ⟨i, by omega⟩
  | .gInv i => .gInv ⟨i, by omega⟩
  | .e i => .e ⟨i, by omega⟩

lemma lift_liftGenerator_eq ⦃x y : FreeAlgebra R (BMWGenerator n)⦄ (h : BMWRel p n x y) :
    FreeAlgebra.lift R (fun x => of p (liftGenerator x)) x =
      FreeAlgebra.lift R (fun x => of p (liftGenerator x)) y := by
  induction h with
  | g_mul_inv i =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.g_mul_inv (p := p) (n := n + 1) ⟨i, by omega⟩)
  | inv_mul_g i =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.inv_mul_g (p := p) (n := n + 1) ⟨i, by omega⟩)
  | e_mul_self i =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.e_mul_self (p := p) (n := n + 1) ⟨i, by omega⟩)
  | braid i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.braid (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | g_comm i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.g_comm (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | g_e_comm i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.g_e_comm (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | e_comm i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.e_comm (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | e_mul_e_mul_e i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.e_mul_e_mul_e (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | g_mul_g_mul_e i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.g_mul_g_mul_e (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | e_mul_g_mul_g i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.e_mul_g_mul_g (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)
  | skein i =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.skein (p := p) (n := n + 1) ⟨i, by omega⟩)
  | g_mul_e i =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.g_mul_e (p := p) (n := n + 1) ⟨i, by omega⟩)
  | e_mul_g i =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.e_mul_g (p := p) (n := n + 1) ⟨i, by omega⟩)
  | e_mul_g_mul_e i j h =>
    simpa [of, liftGenerator] using
      mk_rel (BMWRel.e_mul_g_mul_e (p := p) (n := n + 1) ⟨i, by omega⟩ ⟨j, by omega⟩ h)

/-- The standard homomorphism from the BMW algebra on `n` strands to that on `n + 1` strands,
adding a strand on the right.

-/
def incl (p : BMWParameters R) (n : ℕ) : BMWAlgebra p n →ₐ[R] BMWAlgebra p (n + 1) :=
  lift (fun x => of p (liftGenerator x)) lift_liftGenerator_eq

end BMWAlgebra

namespace BMWParameters

/-- The parameters over the field `ℚ(a, z)` of rational functions in two indeterminates,
written as `ℚ(a)(z)`: `a`, `z` and the loop value `(a + a⁻¹) / z - 1`.

-/
def rationalFunctions : BMWParameters (RatFunc (RatFunc ℚ)) where
  a := Units.mk0 (RatFunc.C RatFunc.X) (by simp [RatFunc.X_ne_zero])
  z := RatFunc.X
  δ := (RatFunc.C ((RatFunc.X : RatFunc ℚ) + RatFunc.X⁻¹)) / RatFunc.X - 1
  a_add_inv := by
    simp [mul_div_cancel₀ _ (RatFunc.X_ne_zero (K := RatFunc ℚ))]

end BMWParameters

end Canon
