/-
Reversing the signs of an oriented triangulation.
-/
import Canon.FiniteGauge.StateSum
import Canon.StateSum.ManifoldInvariant

/-!
# Reversing the signs of an oriented triangulation

Minus a cycle is a cycle, so the signs of an oriented triangulation can all be reversed.  This
gives the opposite orientation: the chain changes sign, and the Dijkgraaf–Witten state sum
becomes its complex conjugate.

* `TriangulationB.Orientation.negSigns`: the oriented triangulation with every sign reversed.
* `TriangulationB.dijkgraafWitten_negSigns`: the state sum of the reversed signs.

No declaration of this file is a notion of a source.
-/

namespace TriangulationB

universe w

variable {X : Type w} [TopologicalSpace X] {T : TriangulationB X}

/-- The oriented triangulation with every sign reversed: minus a cycle is a cycle. -/
def Orientation.negSigns {d : ℕ} (o : T.Orientation d) : T.Orientation d where
  sign s := -o.sign s
  boundary_eq_zero t ht := by
    have h := o.boundary_eq_zero t ht
    rw [finsum_eq_sum_of_fintype] at h ⊢
    have key : ∀ (s : T.Simplex d) (i : Fin (d + 1)),
        (if s.1.erase (s.vertex i) = t then
            (-1) ^ (i : ℕ) * ((-o.sign s : ℤˣ) : ℤ) else 0) =
          -(if s.1.erase (s.vertex i) = t then
            (-1) ^ (i : ℕ) * ((o.sign s : ℤˣ) : ℤ) else 0) := by
      intro s i
      split_ifs <;> simp
    simp_rw [key, Finset.sum_neg_distrib, h, neg_zero]

/-- Reversing the signs twice gives the oriented triangulation back. -/
theorem Orientation.negSigns_negSigns {d : ℕ} (o : T.Orientation d) :
    o.negSigns.negSigns = o := by
  obtain ⟨f, hf⟩ := o
  simp only [Orientation.negSigns, neg_neg]

/-- The chain of the reversed signs is minus the chain. -/
theorem Orientation.singularChain_negSigns {d : ℕ} (o : T.Orientation d) :
    o.negSigns.singularChain = -o.singularChain := by
  simp only [Orientation.singularChain, Orientation.negSigns, Units.val_neg, Finsupp.single_neg,
    Finset.sum_neg_distrib]

/-- The Dijkgraaf–Witten state sum of the reversed signs is the complex conjugate of the state
sum: every tetrahedron contributes the inverse of its value, which has absolute value one. -/
theorem dijkgraafWitten_negSigns (o : T.Orientation 3) {G : Type*} [Group G]
    (ω : G → G → G → Circle) :
    T.dijkgraafWitten o.negSigns ω = starRingEnd ℂ (T.dijkgraafWitten o ω) := by
  unfold dijkgraafWitten
  rw [map_mul, map_pow, map_inv₀, Complex.conj_natCast]
  congr 1
  have hinj : Function.Injective (starRingEnd ℂ).toAddMonoidHom := (starRingEnd ℂ).injective
  refine Eq.trans ?_ ((starRingEnd ℂ).toAddMonoidHom.map_finsum_of_injective hinj _).symm
  refine finsum_congr fun g => ?_
  change _ = starRingEnd ℂ _
  rw [← Circle.coe_inv_eq_conj, ← finprod_inv_distrib]
  congr 2
  funext s
  change _ ^ ((-o.sign s : ℤˣ) : ℤ) = _
  rw [Units.val_neg, zpow_neg]

end TriangulationB
