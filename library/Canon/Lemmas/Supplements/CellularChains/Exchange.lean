/-
The signs of the exchange of items.
-/
import Canon.Lemmas.Supplements.CellularChains.Frames
import Canon.Lemmas.Supplements.CellularChains.Slots

/-!
# The signs of the exchange of items

The chain that an ordered list of items presents is oriented by the velocities of the special points
and by the classes of discs, annuli, nodes and outgoing points.  Neighbours in the list commute up to
the Koszul sign of their degrees.

## Main definitions

* `Supplements.weight`: the sign of a frame of velocities for a list of items.

## Main results

* `Supplements.weight_exchange`
-/

open ChainFactorization CellItem Module

namespace Supplements

variable {L : Type*} {W CI OI OO : Type}

/-- The sign with which the classes of `x` pass the velocities and discs of a later item `y`. -/
noncomputable def crossing (x y : CellItem L W CI OI OO) : ℤˣ :=
  (-1) ^ (((isPiece x).toNat + (isRow x).toNat) * (itemForms y).length +
    (isRow x).toNat * (isPiece y).toNat)

/-- The sign that puts all velocities before the discs and annuli, and these before the classes in
degree `1`. -/
noncomputable def crossSign (d : ℤ) : List (CellItem L W CI OI OO) → ℤˣ
  | [] => 1
  | x :: l => (l.map (crossing x)).prod ^ d * crossSign d l

theorem crossSign_exchange (d : ℤ) (A B : List (CellItem L W CI OI OO)) (x y : CellItem L W CI OI OO) :
    crossSign d (A ++ x :: y :: B) = (crossing x y * crossing y x) ^ d *
      crossSign d (A ++ y :: x :: B) := by
  induction A with
  | nil =>
    simp only [List.nil_append, crossSign, List.map_cons, List.prod_cons, mul_zpow]
    have : crossing y x ^ d * crossing y x ^ d = 1 := Int.units_mul_self _
    generalize crossing x y ^ d = a at *
    generalize crossing y x ^ d = b at *
    generalize (List.map (crossing x) B).prod ^ d = e
    generalize (List.map (crossing y) B).prod ^ d = f
    calc a * e * (f * crossSign d B) = b * b * (a * e * (f * crossSign d B)) := by rw [this, one_mul]
      _ = _ := by simp only [mul_assoc, mul_left_comm]
  | cons a A ih =>
    rw [List.cons_append, List.cons_append, crossSign, crossSign, ih,
      (((List.Perm.swap y x B).append_left A).map (crossing a)).prod_eq]
    ac_rfl

theorem sign_exchange (d : ℤ) (x y : CellItem L W CI OI OO)
    (hx : ((itemForms x).length : ℤ) = x.cellDim) (hy : ((itemForms y).length : ℤ) = y.cellDim) :
    (crossing x y * crossing y x) ^ d * (-1) ^ ((itemForms x).length * (itemForms y).length) *
      ((-1) ^ ((isPiece x).toNat * (isPiece y).toNat + (isRow x).toNat * (isRow y).toNat)) ^ d =
      (x.degree d * y.degree d).negOnePow := by
  have h : ∀ n : ℕ, (-1 : ℤˣ) ^ n = (n : ℤ).negOnePow := fun n => (zpow_natCast _ n).symm
  have h' : ∀ n : ℤ, n.negOnePow ^ d = (n * d).negOnePow := fun n => (zpow_mul _ _ _).symm
  rw [crossing, crossing, ← pow_add, h, h, h, h', h', ← Int.negOnePow_add, ← Int.negOnePow_add,
    Int.negOnePow_eq_iff, CellItem.degree, CellItem.degree, ← hx, ← hy, detCount_eq, detCount_eq]
  push_cast
  generalize ((itemForms x).length : ℤ) = D
  generalize ((itemForms y).length : ℤ) = D'
  generalize ((isPiece x).toNat : ℤ) = v
  generalize ((isPiece y).toNat : ℤ) = v'
  generalize ((isRow x).toNat : ℤ) = w
  generalize ((isRow y).toNat : ℤ) = w'
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self d
  refine ⟨d * (w * D' + w' * D + w * v' + v * w') - k * (v - w) * (v' - w'), ?_⟩
  linear_combination -(v - w) * (v' - w') * hk

/-- The sign of a list of items and a frame: the sign of the determinant of the coordinates of the
frame, with the signs that come from passing velocities and classes. -/
noncomputable def weight (d : ℤ) (l : List (CellItem L W CI OI OO)) {n : ℕ} (v : Fin n → ℕ → ℝ) : ℤ :=
  crossSign d l * SignType.sign (formDet (l.flatMap itemForms) v)

theorem weight_exchange (d : ℤ) (A B : List (CellItem L W CI OI OO)) {x y : CellItem L W CI OI OO}
    (hx : ((itemForms x).length : ℤ) = x.cellDim) (hy : ((itemForms y).length : ℤ) = y.cellDim)
    {n : ℕ} (v : Fin n → ℕ → ℝ) :
    (((-1) ^ ((isPiece x).toNat * (isPiece y).toNat + (isRow x).toNat * (isRow y).toNat)) ^ d :
      ℤˣ) * weight d (A ++ x :: y :: B) v =
      (x.degree d * y.degree d).negOnePow * weight d (A ++ y :: x :: B) v := by
  have hs : ∀ (k : ℕ) (r : ℝ), ((SignType.sign ((-1) ^ k * r) : SignType) : ℤ) =
      ((-1 : ℤˣ) ^ k : ℤˣ) * (SignType.sign r : SignType) := fun k r => by
    rcases Nat.even_or_odd k with h | h <;> simp [h.neg_one_pow, Left.sign_neg]
  rw [weight, weight, crossSign_exchange, ← sign_exchange d x y hx hy]
  simp only [List.flatMap_append, List.flatMap_cons]
  rw [formDet_exchange, hs]
  push_cast
  ring

theorem formDet_comp {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (R : List (Dual ℝ N)) (φ : M →ₗ[ℝ] N) {n : ℕ} (v : Fin n → M) :
    formDet (R.map (· ∘ₗ φ)) v = formDet R fun j => φ (v j) := by
  unfold formDet
  by_cases h : n = R.length
  · rw [dif_pos h, dif_pos (by simpa using h)]
    simp
  · rw [dif_neg h, dif_neg (by simpa using h)]

theorem formDet_cast {M : Type*} [AddCommGroup M] [Module ℝ M] (R : List (Dual ℝ M)) {n k : ℕ}
    (h : n = k) (v : Fin k → M) : formDet R (fun j => v (j.cast h)) = formDet R v := by
  subst h
  rfl

/-- Renaming the slots of items and of velocities changes no determinant. -/
theorem formDet_mapSlots (σ : Equiv.Perm ℕ) (l : List (CellItem L W CI OI OO)) {n : ℕ}
    (v : Fin n → ℕ → ℝ) : formDet ((l.map (mapSlots σ)).flatMap itemForms) (fun j => v j ∘ σ.symm) =
      formDet (l.flatMap itemForms) v := by
  have h : (l.map (mapSlots σ)).flatMap itemForms =
      (l.flatMap itemForms).map (· ∘ₗ LinearMap.funLeft ℝ ℝ σ) := by
    rw [List.flatMap_map, List.map_flatMap]
    simp only [itemForms_mapSlots]
  rw [h, formDet_comp]
  congr
  funext j k
  simp [LinearMap.funLeft_apply]

/-- The signs of a list depend only on the kinds and dimensions of its items. -/
theorem crossSign_congr (d : ℤ) {x y : List (CellItem L W CI OI OO)}
    (h : List.Forall₂ (fun a b => isPiece b = isPiece a ∧ isRow b = isRow a ∧
      (itemForms b).length = (itemForms a).length) x y) : crossSign d y = crossSign d x := by
  induction h with
  | nil => rfl
  | @cons a b x y hab h ih =>
    have : y.map (crossing b) = x.map (crossing a) := by
      clear ih
      induction h with
      | nil => rfl
      | cons h _ ih => rw [List.map_cons, List.map_cons, ih, crossing, crossing, h.1, h.2.2, hab.1, hab.2.1]
    rw [crossSign, crossSign, ih, this]

theorem length_itemForms_mapSlots (σ : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    (itemForms (x.mapSlots σ)).length = (itemForms x).length := by
  rw [itemForms_mapSlots, List.length_map]

theorem Agrees.length_itemForms_eq {x y : CellItem L W CI OI OO} (h : Agrees x y) :
    (itemForms y).length = (itemForms x).length := by
  obtain rfl | ⟨w, w', h, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ := h
  · rfl
  · have h₁ := length_itemForms (x := (disc w : CellItem L W CI OI OO)) (by simp)
    have h₂ := length_itemForms (x := (disc w' : CellItem L W CI OI OO)) (by simp)
    rw [cellDim, ← h.perm.length_eq] at h₂
    exact Int.ofNat_inj.1 (h₂.trans h₁.symm)
  · rfl

end Supplements
