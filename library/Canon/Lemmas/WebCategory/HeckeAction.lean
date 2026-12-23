/-
The Hecke algebra acting on the strands of a category with a rescaled crossing.
-/
import Canon.Hecke.Tower
import Canon.Lemmas.Hecke.Seminormal.Shift
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.WebCategory.EndAlgebra
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The action of the Hecke algebra on strands

Let `u` be an endomorphism of two strands with `u² = [2] u` and
`u₁ u₂ u₁ - u₁ = u₂ u₁ u₂ - u₂` on three strands. Then `T = v² - v u` satisfies
`(T - v²) (T + 1) = 0` and the braid relation, so that the Hecke algebra with parameter `v²` acts
on every number of strands.

* `LinearStrandCat.Crossing`: the data `u` with its two relations.
* `LinearStrandCat.Crossing.action`: the algebra map from the Hecke algebra on `m` strands.
* `LinearStrandCat.Crossing.image`: its image, closed under composition and tensor products.
-/

open QuantumGroup HeckeAlgebraB

universe u v

namespace LinearStrandCat

variable {k : Type u} [CommRing k] (v : kˣ) (S : LinearStrandCat.{u, v} k)

/-- An endomorphism of two strands with the relations of a split after a merge of two strands
labelled `1`. -/
structure Crossing where
  /-- the endomorphism -/
  u : S.End 2
  /-- the quadratic relation -/
  mul_self : u * u = qInt v 2 • u
  /-- the relation on three strands -/
  braid : S.padRight 2 1 u * S.padLeft 1 2 u * S.padRight 2 1 u - S.padRight 2 1 u =
    S.padLeft 1 2 u * S.padRight 2 1 u * S.padLeft 1 2 u - S.padLeft 1 2 u

variable {v S}

namespace Crossing

variable (X : Crossing v S)

/-- The crossing with eigenvalues `v²` and `-1`. -/
def T : S.End 2 := ((v : k) ^ 2) • (1 : S.End 2) - (v : k) • X.u

/-- The quadratic relation of the crossing. -/
theorem T_mul_self :
    X.T * X.T = ((v : k) ^ 2 - 1) • X.T + algebraMap k (S.End 2) ((v : k) ^ 2) := by
  rw [T, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, X.mul_self, one_mul, one_mul, mul_one, qInt_two,
    Algebra.algebraMap_eq_smul_one]
  match_scalars
  · ring
  · linear_combination (v : k) * (v.mul_inv : (v : k) * ((v⁻¹ : kˣ) : k) = 1)

/-- The braid relation of the crossing. -/
theorem T_braid : S.padRight 2 1 X.T * S.padLeft 1 2 X.T * S.padRight 2 1 X.T =
    S.padLeft 1 2 X.T * S.padRight 2 1 X.T * S.padLeft 1 2 X.T := by
  set a := S.padRight 2 1 X.u with ha
  set b := S.padLeft 1 2 X.u with hb
  have e1 : a * a = qInt v 2 • a := by rw [ha, ← map_mul, X.mul_self, map_smul]
  have e2 : b * b = qInt v 2 • b := by rw [hb, ← map_mul, X.mul_self, map_smul]
  have e3 : a * b * a = b * a * b + (a - b) := by
    have h := X.braid
    rw [← ha, ← hb] at h
    linear_combination (norm := abel) h
  simp only [T, map_sub, map_smul, map_one, ← ha, ← hb, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_sub, smul_smul]
  rw [e1, e2, e3, qInt_two]
  simp only [smul_add, smul_sub, smul_smul]
  match_scalars
  all_goals
    have hv : ∀ j : ℕ, (v : k) ^ (j + 1) * ((v⁻¹ : kˣ) : k) = (v : k) ^ j := fun j => by
      rw [pow_succ, mul_assoc, Units.mul_inv, mul_one]
    first
    | ring1
    | linear_combination hv 3
    | linear_combination -(1 : k) * hv 3

/-- The generators act by the crossing on two adjacent strands. -/
def gen (m : ℕ) (i : Fin (m - 1)) : S.End m :=
  S.pad m i.val (show i.val + 2 ≤ m by omega) X.T

/-- The action of the Hecke algebra on the endomorphisms of `m` strands. -/
def action (m : ℕ) : HeckeAlgebraB k ((v : k) ^ 2 - 1) ((v : k) ^ 2) m →ₐ[k] S.End m :=
  HeckeAlgebraB.lift _ _ (X.gen m)
    (fun i => by
      rw [gen, ← map_mul, X.T_mul_self, map_add, map_smul, AlgHom.commutes])
    (fun i j h => by
      have hj : i.val + 3 ≤ m := by have := j.isLt; omega
      have e1 : X.gen m i = S.pad m i.val hj (S.padRight 2 1 X.T) := by
        exact (S.pad_padRight (p := i.val) (a := 2) (r := 1) hj X.T).symm
      have e2 : X.gen m j = S.pad m i.val hj (S.padLeft 1 2 X.T) :=
        (S.pad_congr h _ _).trans (S.pad_padLeft (p := i.val) (a := 2) (r := 1) hj X.T).symm
      rw [e1, e2, ← map_mul, ← map_mul, ← map_mul, ← map_mul, X.T_braid])
    (fun i j h => S.commute_pad h _ _ _)

/-- The action on a generator. -/
theorem action_T (m : ℕ) (i : Fin (m - 1)) :
    X.action m (HeckeAlgebraB.T _ _ i) = X.gen m i :=
  HeckeAlgebraB.lift_T _ _ _ _ _ _ i

/-- The action of the smaller algebra on the first strands. -/
theorem action_incl {m r : ℕ} (x : HeckeAlgebraB k ((v : k) ^ 2 - 1) ((v : k) ^ 2) m) :
    X.action (m + r) (incl _ _ (Nat.le_add_right m r) x) = S.padRight m r (X.action m x) := by
  refine AlgHom.congr_fun (φ₁ := (X.action (m + r)).comp (incl _ _ (Nat.le_add_right m r)))
    (φ₂ := (S.padRight m r).comp (X.action m)) (HeckeAlgebraB.algHom_ext _ _ fun i => ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_T, action_T, action_T, gen, gen, S.padRight_pad]
  rfl

/-- The action of the smaller algebra on the last strands. -/
theorem action_shift {l m : ℕ} (x : HeckeAlgebraB k ((v : k) ^ 2 - 1) ((v : k) ^ 2) m) :
    X.action (l + m) (shift _ _ l x) = S.padLeft l m (X.action m x) := by
  refine AlgHom.congr_fun (φ₁ := (X.action (l + m)).comp (shift _ _ l))
    (φ₂ := (S.padLeft l m).comp (X.action m)) (HeckeAlgebraB.algHom_ext _ _ fun i => ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, shift_T, action_T, action_T, gen, gen, S.padLeft_pad]
  rfl

/-- The image of the Hecke algebra. -/
def image (m : ℕ) : Submodule k (S.Hom m m) := LinearMap.range (X.action m).toLinearMap

/-- Identities are in the image. -/
theorem one_mem_image (m : ℕ) : S.one m ∈ X.image m := ⟨1, map_one (X.action m)⟩

/-- The image is closed under composition. -/
theorem comp_mem_image {m : ℕ} {f g : S.Hom m m} (hf : f ∈ X.image m) (hg : g ∈ X.image m) :
    S.comp g f ∈ X.image m := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  exact ⟨y * x, map_mul (X.action m) y x⟩

/-- The image is closed under tensor products. -/
theorem tens_mem_image {a b : ℕ} {f : S.Hom a a} {g : S.Hom b b} (hf : f ∈ X.image a)
    (hg : g ∈ X.image b) : S.tens f g ∈ X.image (a + b) := by
  obtain ⟨x, rfl⟩ := hf
  obtain ⟨y, rfl⟩ := hg
  refine ⟨incl _ _ (Nat.le_add_right a b) x * shift _ _ a y, ?_⟩
  show X.action (a + b) _ = S.tens (X.action a x) (X.action b y)
  rw [map_mul, X.action_incl, X.action_shift, S.padRight_apply, S.padLeft_apply, End.mul_def,
    ← S.comp_tens, S.comp_one, S.one_comp]

end Crossing

end LinearStrandCat
