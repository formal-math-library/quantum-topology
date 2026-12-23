import Canon.Lemmas.StatementNotions.Supercohomology.BitPolynomial
import Canon.StatementNotions.SupercohomologySpace
import Mathlib.Algebra.CharP.Two

/-!
# Cochains on the faces of a simplex as expressions

A cocycle of degree two on a simplex is determined by its values on the faces with the first vertex,
and so is a cochain of degree three with a given coboundary.  The values on the other faces are sums
of these.  Identities between such cochains are therefore identities between expressions in free
variables.
-/

namespace StatementNotions.BitExpr

variable {ι : Type} (x : ℕ → ι → ι → ι → ι → ZMod 2) (v : Fin 7 → ι) (c : ℕ)

/-- The values of cochains on the tuples that begin with the first of seven vertices. -/
def values (n : ℕ) : ZMod 2 :=
  x (n / 343) (v 0) (v (Fin.ofNat 7 (n / 49))) (v (Fin.ofNat 7 (n / 7))) (v (Fin.ofNat 7 n))

/-- The value of a cochain on the first vertex and three others. -/
def tuple (i j k : Fin 7) : BitExpr := var (343 * c + 49 * i + 7 * j + k)

theorem lift_tuple (i j k : Fin 7) :
    lift (x c (v 0) (v i) (v j) (v k)) = eval (values x v) (tuple c i j k) := by
  have h1 : (343 * c + 49 * i + 7 * j + k : ℕ) / 343 = c := by omega
  have h2 : Fin.ofNat 7 ((343 * c + 49 * i + 7 * j + k : ℕ) / 49) = i := Fin.ext (by simp; omega)
  have h3 : Fin.ofNat 7 ((343 * c + 49 * i + 7 * j + k : ℕ) / 7) = j := Fin.ext (by simp; omega)
  have h4 : Fin.ofNat 7 (343 * c + 49 * i + 7 * j + k : ℕ) = k := Fin.ext (by simp; omega)
  rw [tuple, eval, values, h1, h2, h3, h4]

/-- The value of a cocycle of degree two on a triangle. -/
def triangle : Fin 7 → Fin 7 → Fin 7 → BitExpr
  | 0, j, k => tuple c j k 0
  | i, j, k => liftAdd (tuple c j k 0) (liftAdd (tuple c i k 0) (tuple c i j 0))

theorem lift_triangle {a : ι → ι → ι → ZMod 2}
    (ha : ∀ p q r s, a q r s + a p r s + a p q s + a p q r = 0) (hx : x c = fun p q r _ => a p q r)
    (i j k : Fin 7) : lift (a (v i) (v j) (v k)) = eval (values x v) (triangle c i j k) := by
  have h (j k : Fin 7) : lift (a (v 0) (v j) (v k)) = eval (values x v) (tuple c j k 0) := by
    rw [← lift_tuple, hx]
  unfold triangle
  split
  · exact h j k
  · have h1 := ha (v 0) (v i) (v j) (v k)
    rw [add_assoc, add_assoc, CharTwo.add_eq_zero] at h1
    rw [h1, lift_add, lift_add, h, h, h]
    rfl

/-- The value of a fermion layer on a tetrahedron, where `d` and `e` are the twist and the Majorana
layer. -/
def tetrahedron (d e : ℕ) : Fin 7 → Fin 7 → Fin 7 → Fin 7 → BitExpr
  | 0, j, k, l => tuple c j k l
  | i, j, k, l => liftAdd (tuple c j k l) (liftAdd (tuple c i k l)
      (liftAdd (tuple c i j l) (liftAdd (tuple c i j k)
        (mul (liftAdd (triangle d 0 i j) (triangle e 0 i j)) (triangle e j k l)))))

theorem lift_tetrahedron {t n : ι → ι → ι → ZMod 2} {β : ι → ι → ι → ι → ZMod 2}
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      Supercocycle.fermionCoboundary t n a b c d e) (hx : x c = β) {d e : ℕ}
    (ht : ∀ i j k, lift (t (v i) (v j) (v k)) = eval (values x v) (triangle d i j k))
    (hn : ∀ i j k, lift (n (v i) (v j) (v k)) = eval (values x v) (triangle e i j k))
    (i j k l : Fin 7) :
    lift (β (v i) (v j) (v k) (v l)) = eval (values x v) (tetrahedron c d e i j k l) := by
  have h (i j k : Fin 7) :
      lift (β (v 0) (v i) (v j) (v k)) = eval (values x v) (tuple c i j k) := by
    rw [← lift_tuple, hx]
  unfold tetrahedron
  split
  · exact h j k l
  · have h1 := hβ (v 0) (v i) (v j) (v k) (v l)
    rw [← CharTwo.add_eq_zero, add_assoc, add_assoc, add_assoc, add_assoc, CharTwo.add_eq_zero,
      Supercocycle.fermionCoboundary] at h1
    simp only [h1, lift_add, lift_mul, h, ht, hn]
    rfl

end StatementNotions.BitExpr
