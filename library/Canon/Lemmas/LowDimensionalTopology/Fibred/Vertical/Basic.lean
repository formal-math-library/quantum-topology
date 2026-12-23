/-
The groups of vertical fibred vertices and their ends.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Fibre
import Canon.Lemmas.LowDimensionalTopology.Mirror.Group
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.EndModel
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Vertical vertices

The boundary circles of the base of a bordered Seifert fibration carry reflections: none at a
torus, one commuting with the circle and the fibre at a mirror, and any positive number in a
chain, each commuting with the fibre.  The chain `j` repeats along the integers, the circle
moving it by its length.  The ends are the tori and the neighbouring pairs in chains.

## Main definitions

* `LowDimensionalTopology.Fibred.VerticalGroup`: the group.
* `LowDimensionalTopology.Fibred.chainRefl`: the reflections along a chain.
* `LowDimensionalTopology.Fibred.verticalTorusEnd`, `LowDimensionalTopology.Fibred.verticalAnnulusEnd`: the ends.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems
open DihedralGroup

namespace LowDimensionalTopology.Fibred

/-- The homomorphism from the infinite dihedral group given by two involutions. -/
def dihedralLift {L : Type*} [Group L] (a b : L) (ha : a * a = 1) (hb : b * b = 1) :
    DihedralGroup 0 →* L where
  toFun
    | r i => (a * b) ^ (show ℤ from i)
    | sr i => a * (a * b) ^ (show ℤ from i)
  map_one' := zpow_zero _
  map_mul' := by
    have hflip : ∀ i : ℤ, a * (a * b) ^ i = (a * b) ^ (-i) * a := fun i => by
      have hab : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
        rw [← mul_assoc, ha, one_mul, mul_inv_rev, inv_eq_of_mul_eq_one_right hb]
      calc a * (a * b) ^ i = a * (a * b) ^ i * a⁻¹ * a := by group
        _ = _ := by rw [← conj_zpow, hab, inv_zpow']
    rintro (i | i) (j | j) <;> change ℤ at i j
    · show (a * b) ^ (i + j) = (a * b) ^ i * (a * b) ^ j
      exact zpow_add _ _ _
    · show a * (a * b) ^ (j - i) = (a * b) ^ i * (a * (a * b) ^ j)
      rw [← mul_assoc, ← neg_neg i, ← hflip, mul_assoc, ← zpow_add, neg_neg, neg_add_eq_sub]
    · show a * (a * b) ^ (i + j) = a * (a * b) ^ i * (a * b) ^ j
      rw [mul_assoc, ← zpow_add]
    · show (a * b) ^ (j - i) = a * (a * b) ^ i * (a * (a * b) ^ j)
      rw [hflip, mul_assoc, ← mul_assoc a a, ha, one_mul, ← zpow_add, neg_add_eq_sub]

/-- The value at a rotation. -/
theorem dihedralLift_r {L : Type*} [Group L] {a b : L} (ha : a * a = 1) (hb : b * b = 1) (i : ℤ) :
    dihedralLift a b ha hb (r (i : ZMod 0)) = (a * b) ^ i :=
  rfl

/-- The value at a reflection. -/
theorem dihedralLift_sr {L : Type*} [Group L] {a b : L} (ha : a * a = 1) (hb : b * b = 1) (i : ℤ) :
    dihedralLift a b ha hb (sr (i : ZMod 0)) = a * (a * b) ^ i :=
  rfl

/-- The first involution is the value at the reflection `sr 0`. -/
theorem dihedralLift_sr_zero {L : Type*} [Group L] {a b : L} (ha : a * a = 1) (hb : b * b = 1) :
    dihedralLift a b ha hb (sr 0) = a := by
  show a * (a * b) ^ (0 : ℤ) = a
  rw [zpow_zero, mul_one]

/-- The second involution is the value at the reflection `sr 1`. -/
theorem dihedralLift_sr_one {L : Type*} [Group L] {a b : L} (ha : a * a = 1) (hb : b * b = 1) :
    dihedralLift a b ha hb (sr 1) = b := by
  show a * (a * b) ^ (1 : ℤ) = b
  rw [zpow_one, ← mul_assoc, ha, one_mul]

variable {ε : Bool} {g r n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ} {full : Fin n → Bool}
  {len : Fin n → ℕ}

/-- The subgroup that a reflection centralises: the boundary subgroup at a mirror, the fibre in
a chain. -/
def reflectionSubgroup (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (full : Fin n → Bool)
    (len : Fin n → ℕ) (p : Σ j, Fin (len j)) : Subgroup (BorderedGroup ε g n α β) :=
  if full p.1 then peripheralSubgroup p.1 else Subgroup.zpowers fibre

/-- The group of a vertical vertex. -/
abbrev VerticalGroup (ε : Bool) (g : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (full : Fin n → Bool)
    (len : Fin n → ℕ) : Type :=
  MirrorGroup (reflectionSubgroup ε g α β full len)

/-- The bordered group inside. -/
abbrev vIncl : BorderedGroup ε g n α β →* VerticalGroup ε g α β full len :=
  MirrorGroup.incl _

/-- The reflections. -/
abbrev vMirror (p : Σ j, Fin (len j)) : VerticalGroup ε g α β full len :=
  MirrorGroup.mirror _ p

/-- The fibre is centralised by every reflection. -/
theorem fibre_mem_reflectionSubgroup (p : Σ j, Fin (len j)) :
    fibre ∈ reflectionSubgroup ε g α β full len p := by
  unfold reflectionSubgroup
  split
  exacts [Subgroup.subset_closure (Or.inr rfl), Subgroup.mem_zpowers _]

/-- The index in a chain of an integer. -/
def chainIndex {j : Fin n} (h : 0 < len j) (i : ℤ) : Fin (len j) :=
  ⟨(i % len j).toNat, by
    have h1 := Int.emod_lt_of_pos i (b := len j) (by exact_mod_cast h)
    have h2 := Int.emod_nonneg i (b := len j) (by omega)
    omega⟩

/-- **The reflections along a chain.** -/
def chainRefl {j : Fin n} (h : 0 < len j) (i : ℤ) : VerticalGroup ε g α β full len :=
  vIncl (periph j ^ (i / (len j : ℤ))) * vMirror ⟨j, chainIndex h i⟩ *
    (vIncl (periph j ^ (i / (len j : ℤ))))⁻¹

/-- The reflections along a chain are involutions. -/
theorem chainRefl_mul_self {j : Fin n} (h : 0 < len j) (i : ℤ) :
    (chainRefl h i : VerticalGroup ε g α β full len) * chainRefl h i = 1 := by
  rw [chainRefl, conj_mul, MirrorGroup.mirror_mul_self, mul_one, mul_inv_cancel]

/-- The reflections along a chain commute with the fibre. -/
theorem commute_fibre_chainRefl {j : Fin n} (h : 0 < len j) (i : ℤ) :
    Commute (vIncl fibre : VerticalGroup ε g α β full len) (chainRefl h i) := by
  have hc : Commute (fibre : BorderedGroup ε g n α β) (periph j ^ (i / (len j : ℤ))) :=
    (commute_periph_fibre j).symm.zpow_right _
  exact ((hc.map vIncl).mul_right
    (MirrorGroup.commute_mirror _ (fibre_mem_reflectionSubgroup _))).mul_right
      (hc.map vIncl).inv_right

/-- **The circle moves a chain by its length.** -/
theorem chainRefl_add_length {j : Fin n} (h : 0 < len j) (i q : ℤ) :
    (chainRefl h (i + q * len j) : VerticalGroup ε g α β full len) =
      vIncl (periph j ^ q) * chainRefl h i * (vIncl (periph j ^ q))⁻¹ := by
  have h0 : (len j : ℤ) ≠ 0 := by omega
  have hidx : chainIndex h (i + q * len j) = chainIndex h i :=
    Fin.ext (by simp [chainIndex, Int.add_mul_emod_self_right])
  rw [chainRefl, chainRefl, hidx, Int.add_mul_ediv_right _ _ h0, add_comm (i / _) q, zpow_add,
    map_mul]
  group

/-- The first reflections of a chain are the generators. -/
theorem chainRefl_natCast {j : Fin n} (h : 0 < len j) (i : Fin (len j)) :
    (chainRefl h (i : ℤ) : VerticalGroup ε g α β full len) = vMirror ⟨j, i⟩ := by
  have hi : ((i : ℕ) : ℤ) < len j := by exact_mod_cast i.isLt
  rw [chainRefl, Int.ediv_eq_zero_of_lt (by omega) hi, zpow_zero, map_one, one_mul, inv_one,
    mul_one]
  congr 1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [chainIndex, Int.emod_eq_of_lt _ hi])))

/-- The basis of a boundary torus in the bordered group. -/
def periphHom (j : Fin n) : TorusEnd →* BorderedGroup ε g n α β where
  toFun v := periph j ^ v.toAdd 0 * fibre ^ v.toAdd 1
  map_one' := by simp
  map_mul' v w := by
    rw [toAdd_mul, Pi.add_apply, Pi.add_apply, zpow_add, zpow_add,
      ((commute_periph_fibre j).zpow_zpow _ _).symm.mul_mul_mul_comm]

/-- The end at a boundary torus. -/
def verticalTorusEnd (j : Fin n) : TorusEnd →* VerticalGroup ε g α β full len :=
  vIncl.comp (periphHom j)

/-- The end at a neighbouring pair in a chain. -/
def verticalAnnulusEnd {j : Fin n} (h : 0 < len j) (i : ℤ) :
    AnnulusEnd →* VerticalGroup ε g α β full len :=
  MonoidHom.noncommCoprod (zpowersHom _ (vIncl fibre))
    (dihedralLift (chainRefl h i) (chainRefl h (i + 1)) (chainRefl_mul_self h i)
      (chainRefl_mul_self h _)) fun t y => by
    have hc : ∀ l, Commute ((vIncl fibre : VerticalGroup ε g α β full len) ^ t.toAdd)
        (chainRefl h l) := fun l => (commute_fibre_chainRefl h l).zpow_left _
    rcases y with l | l
    · exact ((hc _).mul_right (hc _)).zpow_right _
    · exact (hc _).mul_right (((hc _).mul_right (hc _)).zpow_right _)

/-- The value of the end at a pair on the centre. -/
theorem verticalAnnulusEnd_central {j : Fin n} (h : 0 < len j) (i : ℤ) (t : Multiplicative ℤ) :
    (verticalAnnulusEnd h i (t, 1) : VerticalGroup ε g α β full len) = vIncl fibre ^ t.toAdd := by
  simp [verticalAnnulusEnd]

/-- The value of the end at a pair on the first reflection. -/
theorem verticalAnnulusEnd_sr_zero {j : Fin n} (h : 0 < len j) (i : ℤ) :
    (verticalAnnulusEnd h i (1, sr 0) : VerticalGroup ε g α β full len) = chainRefl h i := by
  simp [verticalAnnulusEnd, dihedralLift_sr_zero]

/-- The value of the end at a pair on the second reflection. -/
theorem verticalAnnulusEnd_sr_one {j : Fin n} (h : 0 < len j) (i : ℤ) :
    (verticalAnnulusEnd h i (1, sr 1) : VerticalGroup ε g α β full len) = chainRefl h (i + 1) := by
  simp [verticalAnnulusEnd, dihedralLift_sr_one]

/-- The circle lies in its boundary subgroup. -/
theorem periph_mem_peripheralSubgroup (j : Fin n) :
    (periph j : BorderedGroup ε g n α β) ∈ peripheralSubgroup j :=
  Subgroup.subset_closure (Or.inl rfl)

end LowDimensionalTopology.Fibred
