/-
Winding numbers of the curves of a system of the torus which meets the diagonal evenly.
-/
import Canon.Lemmas.Surface.TorusEvenDegree

/-!
# Winding numbers and the diagonal of the torus

The torus is `Circle × Circle` and its diagonal is the curve of the points with equal
coordinates.  If a system of disjoint simple closed curves has an even geometric intersection
number with the diagonal, then the winding numbers of its curves around the first factor and
around the second factor have sums of the same parity.  This is the statement for the meridian
`Circle × {1}` (`Surface.TorusEven.even_sum_degree_of_even_geometricIntersection`) carried over
by the involution `(z, w) ↦ (z, z * w⁻¹)` of the torus, which exchanges the diagonal and the
meridian.

## Main results

* `Surface.TorusEven.diagonalFlip`: the involution `(z, w) ↦ (z, z * w⁻¹)` of the torus.
* `Surface.TorusEven.even_sum_degree_sub_of_even_geometricIntersection`: the statement above.
-/

open Set

namespace Surface.TorusEven

/-- The homeomorphism `(z, w) ↦ (z, z * w⁻¹)` of the torus onto itself.  It is an involution,
and it exchanges the diagonal and the meridian `Circle × {1}`. -/
noncomputable def diagonalFlip : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1, p.1 ^ (1 : ℤ) * p.2 ^ (-1 : ℤ))
  invFun p := (p.1, p.1 ^ (1 : ℤ) * p.2 ^ (-1 : ℤ))
  left_inv p := by
    refine Prod.ext rfl ?_
    show p.1 ^ (1 : ℤ) * (p.1 ^ (1 : ℤ) * p.2 ^ (-1 : ℤ)) ^ (-1 : ℤ) = p.2
    rw [zpow_one, zpow_neg_one, zpow_neg_one, mul_inv_rev, inv_inv, mul_left_comm,
      mul_inv_cancel, mul_one]
  right_inv p := by
    refine Prod.ext rfl ?_
    show p.1 ^ (1 : ℤ) * (p.1 ^ (1 : ℤ) * p.2 ^ (-1 : ℤ)) ^ (-1 : ℤ) = p.2
    rw [zpow_one, zpow_neg_one, zpow_neg_one, mul_inv_rev, inv_inv, mul_left_comm,
      mul_inv_cancel, mul_one]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The involution `(z, w) ↦ (z, z * w⁻¹)` sends the diagonal of the torus onto the meridian
`Circle × {1}`. -/
theorem diagonalFlip_image_diagonal :
    diagonalFlip '' {p : Circle × Circle | p.1 = p.2} = {p : Circle × Circle | p.2 = 1} := by
  ext ⟨z, w⟩
  constructor
  · rintro ⟨⟨a, b⟩, hp, h⟩
    have hab : a = b := hp
    have hw : a ^ (1 : ℤ) * b ^ (-1 : ℤ) = w := congrArg Prod.snd h
    show w = 1
    rw [← hw, hab, zpow_one, zpow_neg_one, mul_inv_cancel]
  · intro hp
    have hw : w = 1 := hp
    refine ⟨(z, z), rfl, ?_⟩
    show (z, z ^ (1 : ℤ) * z ^ (-1 : ℤ)) = (z, w)
    rw [hw, zpow_one, zpow_neg_one, mul_inv_cancel]

/-- **Winding numbers and the diagonal.**  If a system of disjoint simple closed curves of the
torus has an even geometric intersection number with the diagonal, then the differences of the
winding numbers of its curves around the first factor and around the second factor have an even
sum: the statement for the meridian, after the involution `(z, w) ↦ (z, z * w⁻¹)`. -/
theorem even_sum_degree_sub_of_even_geometricIntersection {n : ℕ}
    {γ : Fin n → C(Circle, Circle × Circle)} (hinj : ∀ i, Function.Injective (γ i))
    (hdisj : Pairwise (Function.onFun Disjoint fun i => range (γ i))) {m : ℕ} (hm : Even m)
    (hgi : geometricIntersection (⋃ i, range (γ i)) {p : Circle × Circle | p.1 = p.2} = m) :
    Even (∑ i, (Circle.degree (ContinuousMap.fst.comp (γ i)) -
      Circle.degree (ContinuousMap.snd.comp (γ i)))) := by
  let e : Circle × Circle ≃ₜ Circle × Circle := diagonalFlip
  let γ' : Fin n → C(Circle, Circle × Circle) := fun i =>
    ⟨fun ζ => e (γ i ζ), e.continuous.comp (γ i).continuous⟩
  have hr : ∀ i, range (γ' i) = e '' range (γ i) := fun i => by
    rw [← range_comp]
    rfl
  have hU : (⋃ i, range (γ' i)) = e '' ⋃ i, range (γ i) := by
    rw [image_iUnion]
    exact iUnion_congr hr
  have hgi' : geometricIntersection (⋃ i, range (γ' i)) {p : Circle × Circle | p.2 = 1} = m := by
    rw [hU, ← diagonalFlip_image_diagonal, geometricIntersection_image, hgi]
  have hdisj' : Pairwise (Function.onFun Disjoint fun i => range (γ' i)) := by
    intro i j hij
    show Disjoint (range (γ' i)) (range (γ' j))
    rw [hr i, hr j]
    exact (disjoint_image_iff e.injective).2 (hdisj hij)
  have hdeg : ∀ i, Circle.degree (ContinuousMap.snd.comp (γ' i)) =
      Circle.degree (ContinuousMap.fst.comp (γ i)) -
        Circle.degree (ContinuousMap.snd.comp (γ i)) := fun i => by
    have h := Circle.degree_zpow_mul_zpow (ContinuousMap.fst.comp (γ i))
      (ContinuousMap.snd.comp (γ i)) 1 (-1)
    have e' : ContinuousMap.snd.comp (γ' i) =
        ⟨fun z => (ContinuousMap.fst.comp (γ i)) z ^ (1 : ℤ) *
          (ContinuousMap.snd.comp (γ i)) z ^ (-1 : ℤ),
          ((continuous_zpow 1).comp (ContinuousMap.fst.comp (γ i)).continuous).mul
            ((continuous_zpow (-1)).comp (ContinuousMap.snd.comp (γ i)).continuous)⟩ :=
      ContinuousMap.ext fun z => rfl
    rw [e', h]
    ring
  have h := even_sum_degree_of_even_geometricIntersection (γ := γ')
    (fun i => e.injective.comp (hinj i)) hdisj' hm hgi'
  rwa [Finset.sum_congr rfl fun i _ => hdeg i] at h

end Surface.TorusEven
