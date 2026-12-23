/-
Alternating sums over the cube of products whose factors depend on single coordinates.
-/
import Canon.Lemmas.Vassiliev.Cube

/-!
# Alternating sums of products over the cube, coordinate by coordinate

The alternating sum over the vertices of a cube counts a vertex with the parity of its number
of `false` coordinates (`Vassiliev.Cube.numFalse`).  This sign is the product of the signs of
the coordinates (`Vassiliev.Cube.neg_one_pow_numFalse_eq_prod`), so the alternating sum of a
product of factors each of which depends on one coordinate only, the coordinates being
distinct and exhausting the cube, factors into the product of the differences of the factors
(`Vassiliev.Cube.sum_prod_eq_prod_sub`).  If no factor depends on some coordinate of the
vertex, the vertices cancel in pairs and the alternating sum vanishes
(`Vassiliev.Cube.sum_prod_eq_zero`).  Both statements hold over every commutative ring.
-/

namespace Vassiliev

namespace Cube

variable {k m : ℕ} {R : Type*} [CommRing R]

/-- The sign of a vertex of the cube is the product of the signs of its coordinates: `1` for a
coordinate `true`, `-1` for a coordinate `false`. -/
theorem neg_one_pow_numFalse_eq_prod {ι : Type*} [DecidableEq ι] [Fintype ι] (ε : ι → Bool) :
    (-1 : R) ^ numFalse ε = ∏ l, if ε l then (1 : R) else -1 := by
  unfold numFalse
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 2
  ext i
  simp

/-- Exchanging one coordinate of a vertex changes its sign, in every ring. -/
theorem neg_one_pow_numFalse_flip_ring {ι : Type*} [DecidableEq ι] [Fintype ι] (j : ι)
    (ε : ι → Bool) : (-1 : R) ^ numFalse (flip j ε) = -(-1 : R) ^ numFalse ε := by
  have h := congrArg (Int.cast : ℤ → R) (neg_one_pow_numFalse_flip j ε)
  push_cast at h
  exact h

/-- The vertex with one coordinate exchanged is another vertex. -/
theorem flip_ne {ι : Type*} [DecidableEq ι] (j : ι) (ε : ι → Bool) : flip j ε ≠ ε := by
  intro h
  have hj := congrFun h j
  simp [flip] at hj

/-- The alternating sum over the cube of a product of `k` factors, the factor `j`
depending only on the coordinate `σ j` of the vertex for a bijection `σ`, is the product of the
differences of the factors between the vertices all true and all false. -/
theorem sum_prod_eq_prod_sub (g : (Fin k → Bool) → Fin k → R) (σ : Fin k → Fin k)
    (hσ : Function.Bijective σ)
    (hg : ∀ (ε ε' : Fin k → Bool) (j : Fin k), ε (σ j) = ε' (σ j) → g ε j = g ε' j) :
    ∑ ε : Fin k → Bool, (-1 : R) ^ numFalse ε * ∏ j, g ε j =
      ∏ j, (g (fun _ => true) j - g (fun _ => false) j) := by
  have hs : ∀ ε : Fin k → Bool, (-1 : R) ^ numFalse ε * ∏ j, g ε j =
      ∏ j, (if ε (σ j) then (1 : R) else -1) * g (fun _ => ε (σ j)) j := by
    intro ε
    rw [neg_one_pow_numFalse_eq_prod, Finset.prod_mul_distrib,
      ← (Equiv.ofBijective σ hσ).prod_comp fun l => if ε l then (1 : R) else -1]
    congr 1
    exact Finset.prod_congr rfl fun j _ => hg ε _ j rfl
  have hr : ∑ ε : Fin k → Bool,
        ∏ j, (if ε (σ j) then (1 : R) else -1) * g (fun _ => ε (σ j)) j =
      ∑ δ : Fin k → Bool, ∏ j, (if δ j then (1 : R) else -1) * g (fun _ => δ j) j :=
    Fintype.sum_equiv ((Equiv.ofBijective σ hσ).symm.arrowCongr (Equiv.refl Bool)) _ _
      fun ε => rfl
  rw [Finset.sum_congr rfl fun ε _ => hs ε, hr, ← Fintype.prod_sum fun (j : Fin k) (b : Bool) =>
    (if b then (1 : R) else -1) * g (fun _ => b) j]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

/-- The alternating sum over the cube of a product whose factors do not depend on
one of the coordinates of the vertex vanishes. -/
theorem sum_prod_eq_zero (g : (Fin k → Bool) → Fin m → R) (l : Fin k)
    (hg : ∀ (ε : Fin k → Bool) (j : Fin m), g (flip l ε) j = g ε j) :
    ∑ ε : Fin k → Bool, (-1 : R) ^ numFalse ε * ∏ j, g ε j = 0 := by
  refine Finset.sum_involution (fun ε _ => flip l ε) (fun ε _ => ?_) (fun ε _ _ => flip_ne l ε)
    (fun ε _ => Finset.mem_univ _) fun ε _ => flip_flip l ε
  rw [neg_one_pow_numFalse_flip_ring, Finset.prod_congr rfl fun j _ => hg ε j]
  ring

end Cube

end Vassiliev
