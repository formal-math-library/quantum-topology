import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.NumberTheory.Real.Irrational

universe u

noncomputable section

open TensorProduct Polynomial

namespace Canon.Models.SplitDiagonalizableTorsor

section Trivial

variable (k : Type u) [Field k] (G : Type u) [CommGroup G]

/-- The coaction `id ⊗ Δ` of the split torsor, `g ↦ g ⊗ (1 ⊗ g)`. -/
def trivialCoact :
    MonoidAlgebra k G →ₐ[k] MonoidAlgebra k G ⊗[k] (k ⊗[k] MonoidAlgebra k G) :=
  (Algebra.TensorProduct.map (AlgHom.id k _)
    (Algebra.TensorProduct.lid k (MonoidAlgebra k G)).symm.toAlgHom).comp
    (Bialgebra.comulAlgHom k (MonoidAlgebra k G))

/-- The coaction of the split torsor on a group element: `g ↦ g ⊗ (1 ⊗ g)`. -/
theorem trivialCoact_single (g : G) :
    trivialCoact k G (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g 1 ⊗ₜ ((1 : k) ⊗ₜ MonoidAlgebra.single g 1) := by
  simp [trivialCoact]

/-- The coaction of the split torsor on a multiple of a group element. -/
theorem trivialCoact_single' (g : G) (c : k) :
    trivialCoact k G (MonoidAlgebra.single g c) =
      MonoidAlgebra.single g c ⊗ₜ ((1 : k) ⊗ₜ MonoidAlgebra.single g 1) := by
  have h := congrArg (c • ·) (trivialCoact_single k G g)
  simp only [← map_smul, MonoidAlgebra.smul_single', mul_one, TensorProduct.smul_tmul'] at h
  exact h

/-- The shear `g ↦ g⁻¹ ⊗ g`, a homomorphism into the units of `k[G] ⊗ k[G]`. -/
def shear : G →* MonoidAlgebra k G ⊗[k] MonoidAlgebra k G where
  toFun g := MonoidAlgebra.single g⁻¹ 1 ⊗ₜ MonoidAlgebra.single g 1
  map_one' := by simp [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
  map_mul' a b := by
    simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single, mul_comm]

/-- The inverse `p ⊗ (c ⊗ h) ↦ c • (p h⁻¹ ⊗ h)` of the Galois map of the split torsor. -/
def galoisInv :
    MonoidAlgebra k G ⊗[k] (k ⊗[k] MonoidAlgebra k G) →ₐ[k]
      MonoidAlgebra k G ⊗[k] MonoidAlgebra k G :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    ((MonoidAlgebra.lift k _ G (shear k G)).comp
      (Algebra.TensorProduct.lid k (MonoidAlgebra k G)).toAlgHom) fun _ _ => Commute.all _ _

/-- Translation by the point `χ ∈ D(k) = Hom(G, k)` on `O(D) = k[G]`, `g ↦ χ(g) g`. -/
def translate (χ : G →* k) : MonoidAlgebra k G →ₐ[k] MonoidAlgebra k G :=
  MonoidAlgebra.lift k _ G
    { toFun g := MonoidAlgebra.single g (χ g)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' a b := by simp [MonoidAlgebra.single_mul_single] }

/-- Translation by `χ` on a group element: `g ↦ χ(g) g`. -/
theorem translate_single (χ : G →* k) (g : G) :
    translate k G χ (MonoidAlgebra.single g 1) = MonoidAlgebra.single g (χ g) := by
  simp [translate]

/-- Translating twice by `χ` is translating by `χ²`: if `χ² = 1` it is the identity. -/
theorem translate_translate (χ : G →* k) (hχ : ∀ g, χ g * χ g = 1) :
    (translate k G χ).comp (translate k G χ) = AlgHom.id k _ := by
  ext g
  simp [translate, hχ]

end Trivial

section C₂

/-- The two elements of `ℤ/2`, written multiplicatively. -/
theorem c₂_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g
  decide

/-- The generator of `ℤ/2` squares to one. -/
theorem ofAdd_one_mul_self : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by
  decide

/-- The generator of `ℤ/2` is not the unit. -/
theorem ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  decide

/-- The sign character `ℤ/2 → ℚ`, `0 ↦ 1`, `1 ↦ -1`: the point `-1 ∈ μ₂(ℚ)`. -/
def signChar : Multiplicative (ZMod 2) →* ℚ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    rcases c₂_cases a with rfl | rfl <;> rcases c₂_cases b with rfl | rfl <;>
      simp [ofAdd_one_mul_self, show (1 : ZMod 2) ≠ 0 from by decide]

/-- The sign character squares to one. -/
theorem signChar_mul_self (g : Multiplicative (ZMod 2)) : signChar g * signChar g = 1 := by
  rcases c₂_cases g with rfl | rfl <;> simp [signChar, show (1 : ZMod 2) ≠ 0 from by decide]

/-- The `g`-coefficient `ℚ[ℤ/2] → ℚ`. -/
def coeffAt (g : Multiplicative (ZMod 2)) : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) →ₗ[ℚ] ℚ :=
  (Finsupp.lapply g).comp (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- The `g`-coefficient of `c h` is `c` if `h = g` and `0` otherwise. -/
theorem coeffAt_single (g h : Multiplicative (ZMod 2)) (c : ℚ) :
    coeffAt g (MonoidAlgebra.single h c) = if h = g then c else 0 := by
  simp [coeffAt, Finsupp.single_apply]

end C₂

section Kummer

/-- The polynomial `x² - 2`. -/
abbrev kummerPoly : ℚ[X] := X ^ 2 - C 2

/-- The ring `ℚ[x]/(x² - 2) = ℚ(√2)`. -/
abbrev KummerRing : Type := AdjoinRoot kummerPoly

/-- The root `√2` squares to `2`. -/
theorem root_mul_self :
    AdjoinRoot.root kummerPoly * AdjoinRoot.root kummerPoly = algebraMap ℚ KummerRing 2 := by
  have h := AdjoinRoot.mk_self (f := kummerPoly)
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero, sq] at h
  rw [h]
  rfl

/-- The ring `ℚ[x]/(x² - 2)` is not the zero ring. -/
theorem kummerRing_nontrivial : Nontrivial KummerRing :=
  AdjoinRoot.nontrivial kummerPoly (by
    rw [degree_X_pow_sub_C (by norm_num) 2]
    decide)

/-- `(√2 ⊗ √2) / 2` squares to one. -/
theorem half_root_tmul_sq :
    ((1 / 2 : ℚ) • (AdjoinRoot.root kummerPoly ⊗ₜ[ℚ] AdjoinRoot.root kummerPoly)) *
      ((1 / 2 : ℚ) • (AdjoinRoot.root kummerPoly ⊗ₜ[ℚ] AdjoinRoot.root kummerPoly)) =
      (1 : KummerRing ⊗[ℚ] KummerRing) := by
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, root_mul_self,
    Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul_smul, smul_smul,
    ← Algebra.TensorProduct.one_def]
  norm_num

/-- The shear `σ ↦ (√2 ⊗ √2) / 2` of `ℤ/2` into the units of `ℚ(√2) ⊗ ℚ(√2)`. -/
def kummerShear : Multiplicative (ZMod 2) →* KummerRing ⊗[ℚ] KummerRing where
  toFun g := if g = 1 then 1 else (1 / 2 : ℚ) •
    (AdjoinRoot.root kummerPoly ⊗ₜ[ℚ] AdjoinRoot.root kummerPoly)
  map_one' := by simp
  map_mul' a b := by
    rcases c₂_cases a with rfl | rfl <;> rcases c₂_cases b with rfl | rfl <;>
      simp only [ofAdd_one_mul_self, ofAdd_one_ne_one, mul_one, one_mul, if_true, if_false,
        half_root_tmul_sq]

/-- No rational number squares to `2`. -/
theorem rat_mul_self_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h
  have hR : ((q : ℝ)) * q = 2 := by exact_mod_cast h
  refine irrational_sqrt_two ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_mul_self (abs_nonneg (q : ℝ)), abs_mul_abs_self, hR]

/-- `ℚ(√2)` has no `ℚ`-point: there is no `ℚ`-algebra map `ℚ[x]/(x² - 2) → ℚ`. -/
theorem kummerRing_no_point (f : KummerRing →ₐ[ℚ] ℚ) : False := by
  have h := congrArg f root_mul_self
  rw [map_mul, AlgHom.commutes] at h
  exact rat_mul_self_ne_two _ h

end Kummer

end Canon.Models.SplitDiagonalizableTorsor
