import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.LinearStack
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Homogeneous functions on the space of a closed braid

The group of the edges multiplies the entries of the matrices of a closed braid by characters. So a
weighted homogeneous polynomial in the entries is a semi-invariant function.

## Main definitions

* `WebsterWilliamson.braidStack.placeWeight`: the weights of the entries.
* `WebsterWilliamson.braidStack.homogeneousFunction`: a weighted homogeneous polynomial, as a
  semi-invariant function.
-/

open MvPolynomial

noncomputable section

namespace WebsterWilliamson.braidStack

open QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] {A B : Type} [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B]

/-- The weight of the entry at a place: an edge acts from the left on the vertex where it ends and
from the right on the vertex where it starts. -/
def placeWeight (i : Place w) : Fin (w.length + 1) × Fin n → ℤ :=
  Pi.single (i.1.1, i.1.2.1) 1 - Pi.single (i.1.1 + 1, i.1.2.2) 1

/-- The character of the group of the edges with the exponents `m`. -/
def edgeCharacter (m : Fin (w.length + 1) × Fin n → ℤ) (g : (braidStack w k).Group A) : Aˣ :=
  let t : Fin (w.length + 1) × Fin n → Aˣ := g
  ∏ j, t j ^ m j

theorem map_edgeCharacter (f : A →ₐ[k] B) (m : Fin (w.length + 1) × Fin n → ℤ)
    (g : (braidStack w k).Group A) :
    Units.map f.toRingHom.toMonoidHom (edgeCharacter m g) = edgeCharacter m (mapGroup f g) := by
  refine (map_prod (Units.map f.toRingHom.toMonoidHom) _ _).trans ?_
  exact Finset.prod_congr rfl fun j _ ↦ map_zpow _ _ _

theorem edgeCharacter_weight (d : Place w →₀ ℕ) (g : (braidStack w k).Group A) :
    edgeCharacter (Finsupp.weight placeWeight d) g =
      d.prod fun i e ↦ edgeCharacter (placeWeight i) g ^ e := by
  let t : Fin (w.length + 1) × Fin n → Aˣ := g
  change ∏ j, t j ^ Finsupp.weight placeWeight d j =
    d.prod fun i e ↦ (∏ j, t j ^ placeWeight i j) ^ e
  simp_rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow, Finset.sum_apply]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp_rw [Pi.smul_apply, nsmul_eq_mul, mul_comm _ (placeWeight _ j), ← zpow_natCast, ← zpow_mul]
  exact map_sum (zmultiplesHom (Additive Aˣ) (.ofMul (t j))) (fun i ↦ placeWeight i j * d i) _

/-- The entries of the matrices of a point. -/
def entries (x : (braidStack w k).Points A) (i : Place w) : A :=
  ((x : LevelMatrices w A) i.1.1).1.1 i.1.2.1 i.1.2.2

theorem entries_smul (g : (braidStack w k).Group A) (x : (braidStack w k).Points A) (i : Place w) :
    entries (g • x) i = edgeCharacter (placeWeight i) g * entries x i := by
  let t : Fin (w.length + 1) × Fin n → Aˣ := g
  have h : edgeCharacter (k := k) (placeWeight i) t =
      t (i.1.1, i.1.2.1) * (t (i.1.1 + 1, i.1.2.2))⁻¹ := by
    simp only [edgeCharacter, placeWeight, Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, Pi.single_apply]
    simp
  refine (blockSubgroup.diagonal_mul_mul_apply ..).trans ?_
  refine .trans ?_ (congrArg (fun c : Aˣ ↦ (c : A) * _) h.symm)
  rw [Units.val_mul, mul_right_comm]
  rfl

variable {p : MvPolynomial (Place w) k} {m : Fin (w.length + 1) × Fin n → ℤ}
  (hp : p.IsWeightedHomogeneous placeWeight m)

include hp in
theorem aeval_entries_smul (g : (braidStack w k).Group A) (x : (braidStack w k).Points A) :
    aeval (entries (g • x)) p = edgeCharacter m g * aeval (entries x) p := by
  simp_rw [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [← hp (mem_support_iff.1 hd), edgeCharacter_weight]
  simp_rw [entries_smul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, Units.coe_prod,
    Units.val_pow_eq_pow_val]
  exact mul_left_comm _ _ _

theorem aeval_entries_mapPoint (p : MvPolynomial (Place w) k) (f : A →ₐ[k] B)
    (x : (braidStack w k).Points A) : aeval (entries (mapPoint f x)) p = f (aeval (entries x) p) :=
  (comp_aeval_apply (R := k) (entries x) f p).symm

/-- A weighted homogeneous polynomial in the entries, as a semi-invariant function. -/
def homogeneousFunction : SemiInvariant (braidStack w k) :=
  ⟨fun _ _ _ x ↦ aeval (entries x) p, fun _ _ _ _ _ _ f x ↦ (aeval_entries_mapPoint p f x).symm,
    fun _ _ _ g x ↦ ⟨(edgeCharacter m g)⁻¹,
      (congrArg (· * _) (aeval_entries_smul hp g x)).trans
        (by rw [mul_comm, Units.inv_mul_cancel_left])⟩⟩

end WebsterWilliamson.braidStack
