import Mathlib.Algebra.Module.ZMod
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Torsion subgroups as modules over the `ℓ`-adic integers

The elements of an abelian group that `ℓ ^ m` kills form a module over the `ℓ`-adic integers. For
`m' ≤ m` multiplication by `ℓ ^ (m - m')` leads from this module to that of `m'`, as for the roots
of unity.

## Main definitions

* `WebsterWilliamson.PowerTorsion`: the elements that `ℓ ^ m` kills.
* `WebsterWilliamson.PowerTorsion.map`: its functoriality in the group and in `m`.
-/

noncomputable section

namespace WebsterWilliamson

/-- The elements of an abelian group that `ℓ ^ m` kills. -/
def PowerTorsion (ℓ m : ℕ) (A : Type*) [AddCommGroup A] : Type _ :=
  (nsmulAddMonoidHom (ℓ ^ m) : A →+ A).ker

namespace PowerTorsion

variable {ℓ m m' m'' : ℕ} {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : AddCommGroup (PowerTorsion ℓ m A) :=
  inferInstanceAs (AddCommGroup (nsmulAddMonoidHom (ℓ ^ m) : A →+ A).ker)

/-- The inclusion in the group. -/
def val : PowerTorsion ℓ m A →+ A := (nsmulAddMonoidHom (ℓ ^ m) : A →+ A).ker.subtype

@[ext]
theorem ext {x y : PowerTorsion ℓ m A} (h : x.val = y.val) : x = y := Subtype.ext h

theorem pow_smul_val (x : PowerTorsion ℓ m A) : ℓ ^ m • x.val = 0 := x.2

/-- An element that `ℓ ^ m` kills. -/
def mk (x : A) (hx : ℓ ^ m • x = 0) : PowerTorsion ℓ m A := ⟨x, hx⟩

@[simp]
theorem val_mk (x : A) (hx : ℓ ^ m • x = 0) : (mk x hx).val = x := rfl

theorem pow_smul (x : PowerTorsion ℓ m A) : ℓ ^ m • x = 0 :=
  ext (by rw [map_nsmul, pow_smul_val, map_zero])

variable [Fact ℓ.Prime]

instance : Module ℤ_[ℓ] (PowerTorsion ℓ m A) :=
  letI := AddCommGroup.zmodModule (n := ℓ ^ m) (G := PowerTorsion ℓ m A) pow_smul
  Module.compHom _ (PadicInt.toZModPow (p := ℓ) m)

/-- On an element that `ℓ ^ m` kills an `ℓ`-adic integer acts as an integer. -/
theorem smul_eq_appr_smul {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] {x : M}
    (hx : ℓ ^ m • x = 0) (r : ℤ_[ℓ]) : r • x = r.appr m • x := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m r)
  rw [← sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] (r.appr m) x, ← sub_smul, ← hc, mul_smul,
    ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hx, smul_zero]

theorem val_smul (r : ℤ_[ℓ]) (x : PowerTorsion ℓ m A) : (r • x).val = r.appr m • x.val := by
  rw [smul_eq_appr_smul x.pow_smul, map_nsmul]

/-- The map of torsion elements that a homomorphism `φ` and an inequality `m' ≤ m` induce. -/
def map (h : m' ≤ m) (φ : A →+ B) : PowerTorsion ℓ m A →ₗ[ℤ_[ℓ]] PowerTorsion ℓ m' B :=
  let f : PowerTorsion ℓ m A →+ PowerTorsion ℓ m' B :=
    { toFun x := mk (ℓ ^ (m - m') • φ x.val) (by
        rw [smul_smul, ← pow_add, Nat.add_sub_cancel' h, ← map_nsmul, pow_smul_val, map_zero])
      map_zero' := ext (by simp)
      map_add' x y := ext (by simp) }
  { f with
    map_smul' r x := by
      change f (r • x) = r • f x
      rw [smul_eq_appr_smul x.pow_smul, map_nsmul,
        smul_eq_appr_smul (by rw [← map_nsmul, x.pow_smul, map_zero])] }

@[simp]
theorem val_map (h : m' ≤ m) (φ : A →+ B) (x : PowerTorsion ℓ m A) :
    (map h φ x).val = ℓ ^ (m - m') • φ x.val := rfl

theorem val_map_rfl (φ : A →+ B) (x : PowerTorsion ℓ m A) : (map le_rfl φ x).val = φ x.val := by
  simp

theorem map_id (x : PowerTorsion ℓ m A) : map le_rfl (.id A) x = x := ext (val_map_rfl _ x)

theorem map_map (h : m' ≤ m) (h' : m'' ≤ m') (φ : A →+ B) (ψ : B →+ C)
    (x : PowerTorsion ℓ m A) : map h' ψ (map h φ x) = map (h'.trans h) (ψ.comp φ) x := by
  refine ext ?_
  rw [val_map, val_map, val_map, map_nsmul, smul_smul, ← pow_add, Nat.add_comm,
    Nat.sub_add_sub_cancel h h', AddMonoidHom.comp_apply]

end PowerTorsion

end WebsterWilliamson
