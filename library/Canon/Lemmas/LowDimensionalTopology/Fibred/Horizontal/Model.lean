/-
The groups of horizontal fibred vertices, their ends and their mirrors.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Base
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Horizontal vertices

The group of a horizontal vertex is the semidirect product of the infinite dihedral group and the
free group of a base, whose orientation character exchanges the two reflections.  The fibre is
the rotation, the end at a boundary circle is the circle with the dihedral group, and the mirrors
are the two reflections over an orientable base and the first one over a non-orientable base.

## Main definitions

* `LowDimensionalTopology.Fibred.HorizontalGroup`, `LowDimensionalTopology.Fibred.horizontalParity`.
* `LowDimensionalTopology.Fibred.horizontalEnd`, `LowDimensionalTopology.Fibred.horizontalMirror`.
* `LowDimensionalTopology.Fibred.IsHorizontalVertex`: a marked vertex of this model.

## Main results

* `LowDimensionalTopology.Fibred.conj_horizontalFibre`, `LowDimensionalTopology.Fibred.mem_range_horizontalEnd`.
* `LowDimensionalTopology.Fibred.commute_horizontalMirror_iff`.

This file contains lemmas and auxiliary definitions only.
-/

open DihedralGroup LowDimensionalTopology.GraphSystems LowDimensionalTopology.SeifertBordered

namespace LowDimensionalTopology.Fibred

/-- The exchanges of the pair of reflections compose. -/
theorem pairMap_pairMap (d d' : ℤˣ) (y : DihedralGroup 0) :
    pairMap d (pairMap d' y) = pairMap (d * d') y := by
  rcases Int.units_eq_one_or d with rfl | rfl <;> rcases Int.units_eq_one_or d' with rfl | rfl <;>
    rcases y with i | i <;> simp [pairMap]

/-- The trivial exchange. -/
theorem pairMap_one (y : DihedralGroup 0) : pairMap 1 y = y := by
  rcases y with i | i <;> simp [pairMap]

/-- The exchange as an automorphism. -/
def pairAut : ℤˣ →* MulAut (DihedralGroup 0) where
  toFun d :=
    (pairMap d).toMulEquiv (pairMap d)
      (MonoidHom.ext fun y => by
        rw [MonoidHom.comp_apply, pairMap_pairMap, Int.units_mul_self, pairMap_one]; rfl)
      (MonoidHom.ext fun y => by
        rw [MonoidHom.comp_apply, pairMap_pairMap, Int.units_mul_self, pairMap_one]; rfl)
  map_one' := MulEquiv.ext fun y => pairMap_one y
  map_mul' d d' := MulEquiv.ext fun y => (pairMap_pairMap d d' y).symm

/-- The value of the automorphism. -/
theorem pairAut_apply (d : ℤˣ) (y : DihedralGroup 0) : pairAut d y = pairMap d y := rfl

/-- The parity of the infinite dihedral group. -/
def dihedralParity : DihedralGroup 0 →* Multiplicative (ZMod 2) where
  toFun
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> simp [show (Multiplicative.ofAdd (1 : ZMod 2)) *
      Multiplicative.ofAdd 1 = 1 by decide]

/-- Exchanges keep the parity. -/
theorem dihedralParity_pairMap (d : ℤˣ) (y : DihedralGroup 0) :
    dihedralParity (pairMap d y) = dihedralParity y := by
  rcases y with i | i <;> rfl

variable {ε : Bool} {g n : ℕ}

/-- The action of the base on the reflections. -/
def baseAction (ε : Bool) (g n : ℕ) : HorizontalBase ε g n →* MulAut (DihedralGroup 0) :=
  pairAut.comp baseChar

/-- **The group of a horizontal vertex.** -/
abbrev HorizontalGroup (ε : Bool) (g n : ℕ) : Type :=
  DihedralGroup 0 ⋊[baseAction ε g n] HorizontalBase ε g n

/-- The value of the action. -/
theorem baseAction_apply (f : HorizontalBase ε g n) (y : DihedralGroup 0) :
    baseAction ε g n f y = pairMap (baseChar f) y := rfl

/-- The parity of a horizontal vertex: that of the dihedral part. -/
def horizontalParity : HorizontalGroup ε g n →* Multiplicative (ZMod 2) :=
  SemidirectProduct.lift dihedralParity 1 fun f => MonoidHom.ext fun y => by
    simp [baseAction_apply, dihedralParity_pairMap]

/-- The value of the parity. -/
theorem horizontalParity_apply (x : HorizontalGroup ε g n) :
    horizontalParity x = dihedralParity x.left := by
  simp [horizontalParity, SemidirectProduct.lift]

/-- The fibre of a horizontal vertex. -/
def horizontalFibre : HorizontalGroup ε g n := SemidirectProduct.inl (r 1)

/-- The reflections of the mirrors. -/
def horizontalMirror (k : ℕ) : HorizontalGroup ε g n := SemidirectProduct.inl (sr (k : ZMod 0))

/-- The reflection of a mirror is odd. -/
theorem parity_horizontalMirror (k : ℕ) :
    horizontalParity (horizontalMirror k : HorizontalGroup ε g n) = Multiplicative.ofAdd 1 := by
  rw [horizontalParity_apply]
  rfl

/-- **The end at a boundary circle.** -/
def horizontalEnd (j : Fin n) : AnnulusEnd →* HorizontalGroup ε g n :=
  MonoidHom.noncommCoprod (zpowersHom _ (SemidirectProduct.inr (basePeriph j)))
    SemidirectProduct.inl fun t y => by
      rw [zpowersHom_apply]
      refine Commute.zpow_left ?_ _
      rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, ← map_inv, ← SemidirectProduct.inl_aut,
        baseAction_apply,
        baseChar_periph, pairMap_one]

/-- The dihedral coordinate of an element of an end. -/
theorem horizontalEnd_left (j : Fin n) (v : AnnulusEnd) :
    (horizontalEnd j v : HorizontalGroup ε g n).left = v.2 := by
  simp [horizontalEnd, ← map_zpow, baseAction_apply]
  rw [map_zpow, baseChar_periph, one_zpow, pairMap_one]

/-- The base coordinate of an element of an end. -/
theorem horizontalEnd_right (j : Fin n) (v : AnnulusEnd) :
    (horizontalEnd j v : HorizontalGroup ε g n).right = basePeriph j ^ v.1.toAdd := by
  simp [horizontalEnd, ← map_zpow]

/-- **An end holds the elements over its circle.** -/
theorem mem_range_horizontalEnd {j : Fin n} {x : HorizontalGroup ε g n} :
    x ∈ (horizontalEnd j).range ↔ x.right ∈ Subgroup.zpowers (basePeriph j) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.1.toAdd, (horizontalEnd_right j v).symm⟩
  · obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 h
    exact ⟨(Multiplicative.ofAdd t, x.left),
      SemidirectProduct.ext (horizontalEnd_left j _) ((horizontalEnd_right j _).trans ht)⟩

/-- The end at a circle is injective over a large base. -/
theorem injective_horizontalEnd (hL : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ)) (j : Fin n) :
    Function.Injective (horizontalEnd j : AnnulusEnd →* HorizontalGroup ε g n) := by
  refine (injective_iff_map_eq_one _).2 fun v hv => ?_
  have h1 := congrArg SemidirectProduct.left hv
  have h2 := congrArg SemidirectProduct.right hv
  rw [horizontalEnd_left, SemidirectProduct.one_left] at h1
  rw [horizontalEnd_right, SemidirectProduct.one_right] at h2
  exact Prod.ext (Multiplicative.toAdd.injective (basePeriph_zpow_eq_one hL h2)) h1

/-- The reflections of an end are odd and its centre is even. -/
theorem parity_horizontalEnd (j : Fin n) (v : AnnulusEnd) :
    horizontalParity (horizontalEnd j v : HorizontalGroup ε g n) = dihedralParity v.2 := by
  rw [horizontalParity_apply, horizontalEnd_left]

/-- **The fibre is kept or inverted.** -/
theorem conj_horizontalFibre (x : HorizontalGroup ε g n) :
    x * horizontalFibre * x⁻¹ = horizontalFibre ∨ x * horizontalFibre *
        x⁻¹ = horizontalFibre⁻¹ := by
  have key : ∀ (y : DihedralGroup 0) (i : ZMod 0), i = 1 ∨ i = -1 →
      y * r i * y⁻¹ = r 1 ∨ y * r i * y⁻¹ = (r 1)⁻¹ := by
    rintro (l | l) i (rfl | rfl) <;> simp
  have e : x * horizontalFibre * x⁻¹ =
      SemidirectProduct.inl (x.left * pairMap (baseChar x.right) (r 1) * x.left⁻¹) := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
    rw [← baseAction_apply, map_mul, map_mul, map_inv, SemidirectProduct.inl_aut, horizontalFibre,
      map_inv]
    group
  have hr : pairMap (baseChar x.right) (r 1) = r (if baseChar x.right = 1 then 1 else -1) := rfl
  rw [e, horizontalFibre, ← map_inv, hr]
  exact (key x.left _ (by split <;> simp)).imp (congrArg _) (congrArg _)

/-- **An element of finite order of the even part is trivial.** -/
theorem eq_one_of_isOfFinOrder_horizontal (hn : 0 < n) {x : HorizontalGroup ε g n}
    (hev : horizontalParity x = 1) (hx : IsOfFinOrder x) : x = 1 := by
  have hr : x.right = 1 :=
    eq_one_of_isOfFinOrder_base hn (SemidirectProduct.rightHom.isOfFinOrder hx)
  have hxl : x = SemidirectProduct.inl x.left := SemidirectProduct.ext rfl hr
  obtain ⟨N, hN, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  rw [hxl, ← map_pow, ← map_one (SemidirectProduct.inl (φ := baseAction ε g n)),
    SemidirectProduct.inl_inj] at h
  rw [horizontalParity_apply] at hev
  rcases hl : x.left with i | i <;> rw [hl] at hev h
  · rw [← zpow_natCast, r_zpow, one_def, DihedralGroup.r.injEq] at h
    rw [hxl, hl, show i = 0 from (mul_eq_zero.1 h).resolve_right (by
      simpa using hN.ne'), r_zero, map_one]
  · exact absurd hev (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)

/-- An element that squares to one lies over the neutral element of the base. -/
theorem right_eq_one_of_sq (hn : 0 < n) {x : HorizontalGroup ε g n} (hx : x * x = 1) :
    x.right = 1 :=
  eq_one_of_isOfFinOrder_base hn (SemidirectProduct.rightHom.isOfFinOrder
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [pow_two, hx]⟩))

/-- **Who commutes with a mirror among the even elements.** -/
theorem commute_horizontalMirror_iff {x : HorizontalGroup ε g n} (k : ℕ)
    (hev : horizontalParity x = 1) :
    Commute x (horizontalMirror k) ↔ x.left = 1 ∧ baseChar x.right = 1 := by
  rw [horizontalParity_apply] at hev
  rcases hl : x.left with i | i <;> rw [hl] at hev
  swap
  · exact absurd hev (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
  rw [commute_iff_eq, SemidirectProduct.ext_iff]
  simp only [horizontalMirror, SemidirectProduct.mul_left, SemidirectProduct.left_inl, hl,
    SemidirectProduct.right_inl, map_one, MulAut.one_apply, SemidirectProduct.mul_right, mul_one,
    one_mul, and_true, baseAction_apply, one_def, DihedralGroup.r.injEq]
  rcases Int.units_eq_one_or (baseChar x.right) with h | h <;> rw [h] <;> simp [pairMap] <;>
    simp only [ZMod] at * <;> omega

/-- The reflections are conjugate over a non-orientable base. -/
theorem isConj_horizontalMirror (hg : 0 < g) (k : ℕ) (hk : k < 2) :
    IsConj (horizontalMirror 0 : HorizontalGroup false g n) (horizontalMirror k) := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rfl
  refine isConj_iff.2 ⟨SemidirectProduct.inr (PresentedGroup.of (Sum.inr (⟨0, hg⟩, ()))), ?_⟩
  rw [horizontalMirror, ← map_inv, ← SemidirectProduct.inl_aut, baseAction_apply,
    show baseChar (PresentedGroup.of (Sum.inr (⟨0, hg⟩, ())) : HorizontalBase false g n) = -1 from
      PresentedGroup.toGroup.of _]
  simp [horizontalMirror, pairMap]

/-- The rank of the mirrors: two over an orientable base and one over a non-orientable base. -/
abbrev numMirrors (ε : Bool) : ℕ := cond ε 2 1

variable {G : Type} [Group G]

/-- **A marked vertex of the horizontal model** with the lists of its ends and mirrors. -/
structure IsHorizontalVertex (X : MarkedVertex G) (ε : Bool) (g n : ℕ) (es ms : List ℕ)
    (e : G ≃* HorizontalGroup ε g n) : Prop where
  /-- The base is large. -/
  large : IsLarge ε g n (Fin.elim0 : Fin 0 → ℕ)
  /-- The parity is that of the model. -/
  parity : ∀ x, X.parity x = horizontalParity (e x)
  /-- The fibre is the rotation. -/
  fibre : e X.fibre = horizontalFibre
  /-- The ends are listed. -/
  ends : X.ends = es
  /-- There is one end for each circle. -/
  length_ends : es.length = n
  /-- The numbers of the ends differ. -/
  nodup_ends : es.Nodup
  /-- The ends are those of the circles, up to conjugation. -/
  mark : ∀ j : Fin n, ∃ m x, X.mark (es.getD j 0) = Sum.inr m ∧
    ∀ v, e (m v) = x * horizontalEnd j v * x⁻¹
  /-- The mirrors are listed. -/
  mirrors : X.mirrors = ms
  /-- There are as many mirrors as the model has. -/
  length_mirrors : ms.length = numMirrors ε
  /-- The numbers of the mirrors differ. -/
  nodup_mirrors : ms.Nodup
  /-- The mirrors are those of the model, up to conjugacy. -/
  mirror : ∀ k < numMirrors ε, IsConj (e (X.mirror (ms.getD k 0))) (horizontalMirror k)

/-- The ends are the numbers of the circles. -/
theorem IsHorizontalVertex.exists_circle {X : MarkedVertex G} {es ms : List ℕ}
    {e : G ≃* HorizontalGroup ε g n} (h : IsHorizontalVertex X ε g n es ms e) {i : ℕ}
    (hi : i ∈ X.ends) : ∃ j : Fin n, es.getD j 0 = i := by
  rw [h.ends] at hi
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  exact ⟨⟨j, h.length_ends ▸ hj⟩, List.getD_eq_getElem _ _ hj⟩

end LowDimensionalTopology.Fibred
