import Canon.Lemmas.YangLeeNet.Hexagon

/-!
# Symmetries of the weight of a loop in a hexagon

The weight does not change when the corners are renumbered cyclically, when the orientation is
reversed, or when the labels before and after the fusion are exchanged. A map of the edges
carries hexagons and their loops along.
-/

namespace YangLeeNet

variable {K : Type*} [CommRing K] (p : Param K)

/-- The weight does not depend on where the cyclic numbering of the sides starts. -/
theorem weight_shift (k : Fin 6) (l x y : Fin 6 → Bool) :
    weight p (fun i => l (i + k)) (fun i => x (i + k)) (fun i => y (i + k)) = weight p l x y := by
  simp only [weight, add_right_comm _ 1 k]
  exact Equiv.prod_comp (Equiv.addRight k)
    fun i => corner p (l i) (x i) (x (i + 1)) (y i) (y (i + 1))

/-- The factor of a side in a mirrored corner is invertible. -/
theorem isUnit_rootDim_mul_rootDimInv (a b : Bool) :
    IsUnit (rootDim p a * rootDimInv p b) := by
  have hs : IsUnit p.s := IsUnit.of_mul_eq_one _ p.s_mul_sInv
  have hi : IsUnit p.sInv := IsUnit.of_mul_eq_one _ p.sInv_mul_s
  cases a <;> cases b <;> simp [rootDim, rootDimInv, hs, hi]

/-- The weight of the mirrored hexagon, whose corners are those of the hexagon in the opposite
order, is the same. -/
theorem weight_mirror (k : Fin 6) (l x y : Fin 6 → Bool) :
    weight p (fun i => l (k - i - 1)) (fun i => x (k - i)) (fun i => y (k - i)) =
      weight p l x y := by
  let r : Fin 6 → K := fun i => rootDim p (y i) * rootDimInv p (x i)
  have hr : IsUnit (∏ i, r i) :=
    IsUnit.prod_iff.2 fun i _ => isUnit_rootDim_mul_rootDimInv p _ _
  have h : weight p (fun i => l (k - i - 1)) (fun i => x (k - i)) (fun i => y (k - i)) =
      ∏ i, corner p (l i) (x (i + 1)) (x i) (y (i + 1)) (y i) := by
    rw [weight]
    refine Fintype.prod_equiv (Equiv.subLeft (k - 1)) _ _ fun i => ?_
    simp only [Equiv.subLeft_apply, sub_add_eq_sub_sub, sub_right_comm k 1 i, sub_add_cancel]
  refine hr.mul_right_cancel ?_
  rw [h]
  calc
    _ = (∏ i, corner p (l i) (x (i + 1)) (x i) (y (i + 1)) (y i)) * ∏ i, r (i + 1) := by
      rw [← Equiv.prod_comp (Equiv.addRight (1 : Fin 6)) r]
      rfl
    _ = _ := by
      rw [weight, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => corner_mirror p _ _ _ _ _

/-- The weight from `x` to `y` is the weight from `y` to `x`. -/
theorem weight_comm (l x y : Fin 6 → Bool) : weight p l y x = weight p l x y := by
  rw [← weight_mirror p 0 l y x]
  unfold weight
  refine Fintype.prod_equiv (Equiv.subLeft (-1 : Fin 6)) _ _ fun i => ?_
  simp only [Equiv.subLeft_apply, zero_sub]
  have h1 : -i - 1 = -1 - i := sub_eq_add_neg _ _ |>.trans (by abel)
  have h2 : -(i + 1) = -1 - i := by abel
  have h3 : -1 - i + 1 = -i := by abel
  rw [h1, h2, h3]
  exact corner_reverse p _ _ _ _ _

namespace Hexagon

variable {E E' : Type*} (h : Hexagon E)

/-- The same hexagon with its numbering started at side `k`. -/
def shift (k : Fin 6) : Hexagon E where
  side i := h.side (i + k)
  leg i := h.leg (i + k)
  side_injective _ _ hij := add_right_cancel (h.side_injective hij)
  leg_ne_side _ _ := h.leg_ne_side _ _

theorem relabel_shift (k : Fin 6) (c : E → Bool) (x : Fin 6 → Bool) :
    (h.shift k).relabel c (fun i => x (i + k)) = h.relabel c x := by
  funext e
  by_cases he : ∃ i, h.side i = e
  · obtain ⟨i, rfl⟩ := he
    have : h.side i = (h.shift k).side (i - k) := by simp [shift]
    rw [h.relabel_side, this, (h.shift k).relabel_side]
    simp
  · push Not at he
    rw [h.relabel_of_forall_ne _ _ he,
      (h.shift k).relabel_of_forall_ne _ _ fun i => he (i + k)]

/-- Renumbering the sides cyclically does not change the loop. -/
theorem loop_shift (k : Fin 6) : (h.shift k).loop p = h.loop p := by
  refine LinearMap.ext fun f => funext fun c => ?_
  rw [loop_apply, loop_apply]
  refine (Fintype.sum_equiv ((Equiv.addRight k).symm.arrowCongr (Equiv.refl Bool)) _ _
    fun x => ?_).symm
  have hx : (((Equiv.addRight k).symm.arrowCongr (Equiv.refl Bool)) x) = fun i => x (i + k) := by
    funext i; simp [Equiv.arrowCongr]
  rw [hx, h.relabel_shift]
  congr 1
  exact (weight_shift p k _ _ x).symm

/-- The hexagon mirrored, with side `i` the former side `k - i`. -/
def mirror (k : Fin 6) : Hexagon E where
  side i := h.side (k - i)
  leg i := h.leg (k - i - 1)
  side_injective _ _ hij := sub_right_injective (h.side_injective hij)
  leg_ne_side _ _ := h.leg_ne_side _ _

/-- Mirroring does not change the loop. -/
theorem loop_mirror (k : Fin 6) : (h.mirror k).loop p = h.loop p := by
  refine LinearMap.ext fun f => funext fun c => ?_
  rw [loop_apply, loop_apply]
  refine (Fintype.sum_equiv ((Equiv.subLeft k).symm.arrowCongr (Equiv.refl Bool)) _ _
    fun x => ?_).symm
  have hx : (((Equiv.subLeft k).symm.arrowCongr (Equiv.refl Bool)) x) = fun i => x (k - i) := by
    funext i; simp [Equiv.arrowCongr]
  rw [hx]
  congr 1
  · exact (weight_mirror p k _ _ x).symm
  · congr 1
    funext e
    by_cases he : ∃ i, h.side i = e
    · obtain ⟨i, rfl⟩ := he
      have : h.side i = (h.mirror k).side (k - i) := by simp [mirror]
      rw [h.relabel_side, this, (h.mirror k).relabel_side]
      simp
    · push Not at he
      rw [h.relabel_of_forall_ne _ _ he,
        (h.mirror k).relabel_of_forall_ne _ _ fun i => he (k - i)]

/-- A hexagon carried along an equivalence of the edges. -/
def map (φ : E ≃ E') : Hexagon E' where
  side := φ ∘ h.side
  leg := φ ∘ h.leg
  side_injective := φ.injective.comp h.side_injective
  leg_ne_side i j hij := h.leg_ne_side i j (φ.injective hij)

/-- The loop of a carried hexagon is the loop of the hexagon, carried. -/
theorem loop_map (φ : E ≃ E') (f : (E' → Bool) → K) (c : E' → Bool) :
    (h.map φ).loop p f c = h.loop p (fun d => f (d ∘ φ.symm)) (c ∘ φ) := by
  rw [loop_apply, loop_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  funext e'
  obtain ⟨e, rfl⟩ := φ.surjective e'
  by_cases he : ∃ i, h.side i = e
  · obtain ⟨i, rfl⟩ := he
    rw [show φ (h.side i) = (h.map φ).side i from rfl, (h.map φ).relabel_side]
    simp [map]
  · push Not at he
    rw [(h.map φ).relabel_of_forall_ne _ _ fun i hi => he i (φ.injective hi)]
    simp [h.relabel_of_forall_ne _ _ he]

end Hexagon

end YangLeeNet
