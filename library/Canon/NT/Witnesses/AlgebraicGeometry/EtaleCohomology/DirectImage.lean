import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Data.ZMod.Basic

namespace NT.Witnesses.AlgebraicGeometry.EtaleCohomology.DirectImage

open CategoryTheory

/-- The term `M_n = ℤ/ℓ^n` of the constant `ℤ_ℓ`-sheaf. -/
abbrev zmodPowObj (ℓ n : ℕ) : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod (ℓ ^ n))

/-- The reduction map `ℤ/ℓ^{n+1} → ℤ/ℓ^n`. -/
def zmodPowTransition (ℓ n : ℕ) : zmodPowObj ℓ (n + 1) ⟶ zmodPowObj ℓ n :=
  AddCommGrpCat.ofHom (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))).toAddMonoidHom

lemma zmodPowTransition_intCast (ℓ n : ℕ) (k : ℤ) :
    zmodPowTransition ℓ n (k : ZMod (ℓ ^ (n + 1))) = (k : ZMod (ℓ ^ n)) :=
  map_intCast (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))) k

lemma zsmul_zmodPow_apply (ℓ m : ℕ) (a : ℤ) (x : zmodPowObj ℓ m) :
    ((a • 𝟙 (zmodPowObj ℓ m)) : zmodPowObj ℓ m ⟶ zmodPowObj ℓ m) x = a • x := rfl

lemma zmodPow_smul_id (ℓ n : ℕ) : ((ℓ ^ n : ℕ) : ℤ) • 𝟙 (zmodPowObj ℓ n) = 0 := by
  ext x
  change ((ℓ ^ n : ℕ) : ℤ) • x = 0
  rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- The constant `ℤ_ℓ`-sheaf on a point: `M_n = ℤ/ℓ^n`, transitions the reductions mod `ℓ^n`. -/
def zmodPowAdicSystem (ℓ : ℕ) : AdicSystem AddCommGrpCat.{0} ℓ where
  obj := zmodPowObj ℓ
  transition := zmodPowTransition ℓ
  torsion n := by exact_mod_cast zmodPow_smul_id ℓ n
  transition_w n := by
    ext x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change zmodPowTransition ℓ n (((ℓ : ℤ) ^ n) • (k : ZMod (ℓ ^ (n + 1)))) = 0
    rw [zsmul_eq_mul, ← Int.cast_mul, zmodPowTransition_intCast, Int.cast_mul]
    have : (((ℓ : ℤ) ^ n : ℤ) : ZMod (ℓ ^ n)) = 0 := by
      exact_mod_cast ZMod.natCast_self (ℓ ^ n)
    rw [this, zero_mul]
  exact n := (ShortComplex.ab_exact_iff _).2 fun x hx ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change zmodPowTransition ℓ n (k : ZMod (ℓ ^ (n + 1))) = 0 at hx
    rw [zmodPowTransition_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
    obtain ⟨q, rfl⟩ := hx
    refine ⟨(q : ZMod (ℓ ^ (n + 1))), ?_⟩
    change ((ℓ : ℤ) ^ n) • (q : ZMod (ℓ ^ (n + 1))) = _
    rw [zsmul_eq_mul]
    push_cast
    rfl
  epi n := (AddCommGrpCat.epi_iff_surjective _).2
    (ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow ℓ n.le_succ) (ZMod (ℓ ^ n))))

/-- The constant `ℤ_ℓ`-sheaf `(ℤ/ℓ^n)_n` is flat for `ℓ ≠ 0`: on `ℤ/ℓ^{n+s}` the kernel of
multiplication by `ℓ^n` is `ℓ^s ℤ/ℓ^{n+s}`. -/
theorem zmodPowAdicSystem_isFlat (ℓ : ℕ) (hℓ : ℓ ≠ 0) : (zmodPowAdicSystem ℓ).IsFlat := by
  intro n s
  have hw : ((ℓ ^ s : ℤ) • 𝟙 (zmodPowObj ℓ (n + s))) ≫ ((ℓ ^ n : ℤ) • 𝟙 (zmodPowObj ℓ (n + s)))
      = 0 := by
    ext x
    change ((ℓ : ℤ) ^ n) • (((ℓ : ℤ) ^ s) • x) = 0
    rw [smul_smul, ← pow_add]
    exact_mod_cast congrArg (fun f : zmodPowObj ℓ (n + s) ⟶ zmodPowObj ℓ (n + s) ↦ f x)
      (zmodPow_smul_id ℓ (n + s))
  refine ⟨hw, (ShortComplex.ab_exact_iff _).2 fun x hx ↦ ?_⟩
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  change ((ℓ : ℤ) ^ n) • (k : ZMod (ℓ ^ (n + s))) = 0 at hx
  rw [zsmul_eq_mul, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow,
    pow_add] at hx
  obtain ⟨q, hq⟩ := (mul_dvd_mul_iff_left (pow_ne_zero n (Int.natCast_ne_zero.2 hℓ))).1 hx
  refine ⟨(q : ZMod (ℓ ^ (n + s))), ?_⟩
  change ((ℓ : ℤ) ^ s) • (q : ZMod (ℓ ^ (n + s))) = _
  rw [zsmul_eq_mul, hq]
  push_cast
  rfl

/-- The constant `ℤ_2`-sheaf `ℤ_2 = (ℤ/2^n)_n` on a point, the standard `ℤ_ℓ`-sheaf of Milne,
*Lectures on étale cohomology*, §19, p. 124, at `ℓ = 2`. -/
def twoAdicIntegersSystem : AdicSystem AddCommGrpCat.{0} 2 := zmodPowAdicSystem 2

/-- The constant `ℤ_2`-sheaf is flat. -/
theorem twoAdicIntegersSystem_isFlat : twoAdicIntegersSystem.IsFlat :=
  zmodPowAdicSystem_isFlat 2 two_ne_zero

end NT.Witnesses.AlgebraicGeometry.EtaleCohomology.DirectImage
