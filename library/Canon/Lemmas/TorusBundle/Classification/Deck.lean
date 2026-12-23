import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The group of a torus bundle over the circle

For `A ∈ SL(2, ℤ)` the pairs `(v, n)` of a lattice vector and an integer, multiplied by
`(v, n) (w, m) = (v + A ^ n w, n + m)`, form the group of the torus bundle with monodromy `A`.
When `A` has no eigenvalue `1` an isomorphism between two such groups carries the lattice onto
the lattice, so it makes `A` conjugate in `GL(2, ℤ)` to the other monodromy or to its inverse.
-/

open Matrix
open scoped MatrixGroups

namespace TorusBundle

/-- An element of the group `ℤ² ⋊ ℤ` of the torus bundle with monodromy `A`. -/
@[ext]
structure Deck (A : SL(2, ℤ)) where
  /-- The translation part. -/
  vec : Fin 2 → ℤ
  /-- The degree over the circle. -/
  deg : ℤ

namespace Deck

variable {A B : SL(2, ℤ)}

instance : Group (Deck A) where
  mul g h := ⟨g.vec + ((A ^ g.deg : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ h.vec,
    g.deg + h.deg⟩
  one := ⟨0, 0⟩
  inv g := ⟨-(((A ^ (-g.deg) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ g.vec), -g.deg⟩
  mul_assoc a b c := by
    refine Deck.ext ?_ (add_assoc _ _ _)
    change a.vec + _ + _ = a.vec + _ *ᵥ (b.vec + _)
    rw [mulVec_add, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, ← zpow_add, add_assoc]
    rfl
  one_mul a := by
    refine Deck.ext ?_ (zero_add _)
    change (0 : Fin 2 → ℤ) + ((A ^ (0 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ _ = _
    simp
  mul_one a := by
    refine Deck.ext ?_ (add_zero _)
    change a.vec + _ *ᵥ (0 : Fin 2 → ℤ) = _
    simp
  inv_mul_cancel a := by
    refine Deck.ext ?_ (neg_add_cancel _)
    change -_ + _ = (0 : Fin 2 → ℤ)
    exact neg_add_cancel _

/-- The translation part of a product. -/
theorem vec_mul (g h : Deck A) :
    (g * h).vec = g.vec + ((A ^ g.deg : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ h.vec := rfl

/-- The degree of a product. -/
theorem deg_mul (g h : Deck A) : (g * h).deg = g.deg + h.deg := rfl

/-- The translation part of the identity. -/
theorem vec_one : (1 : Deck A).vec = 0 := rfl

/-- The degree of the identity. -/
theorem deg_one : (1 : Deck A).deg = 0 := rfl

/-- The product of two translations is the translation by the sum. -/
theorem translation_mul (v w : Fin 2 → ℤ) :
    (⟨v, 0⟩ : Deck A) * ⟨w, 0⟩ = ⟨v + w, 0⟩ := by
  ext <;> simp [vec_mul, deg_mul]

/-- The generator of degree one carries the translation by `v` to the translation by `A v`. -/
theorem generator_mul_translation (v : Fin 2 → ℤ) :
    (⟨0, 1⟩ : Deck A) * ⟨v, 0⟩ =
      ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v, 0⟩ * ⟨0, 1⟩ := by
  ext <;> simp [vec_mul, deg_mul]

/-- For `A` of trace other than two, the image of `A - 1` contains a non-zero multiple of every
lattice vector. -/
theorem exists_smul_eq_sub (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2)
    (v : Fin 2 → ℤ) : ∃ c : ℤ, c ≠ 0 ∧ ∃ w : Fin 2 → ℤ,
      c • v = (A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w - w := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := (A : Matrix (Fin 2) (Fin 2) ℤ) - 1
  refine ⟨M.det, ?_, M.adjugate *ᵥ v, ?_⟩
  · have h := A.det_coe
    rw [det_fin_two] at h
    rw [trace_fin_two] at hA
    simp only [M, det_fin_two, Matrix.sub_apply, one_apply_eq, Fin.isValue,
      one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
    intro h0
    exact hA (by linarith)
  · calc M.det • v = (M.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)) *ᵥ v := by simp
      _ = M *ᵥ (M.adjugate *ᵥ v) := by rw [← mul_adjugate, mulVec_mulVec]
      _ = _ := by rw [sub_mulVec, one_mulVec]

/-- A homomorphism between two groups of torus bundles carries translations to translations when
the monodromy of the source has trace other than two. -/
theorem deg_map_translation (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2)
    (φ : Deck A →* Deck B) (v : Fin 2 → ℤ) : (φ ⟨v, 0⟩).deg = 0 := by
  let d : (Fin 2 → ℤ) →+ ℤ :=
    AddMonoidHom.mk' (fun w => (φ ⟨w, 0⟩).deg) fun a b => by
      rw [← translation_mul, map_mul, deg_mul]
  have hd : ∀ w, d ((A : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) = d w := fun w => by
    have h := congrArg (fun g => (φ g).deg) (generator_mul_translation (A := A) w)
    simp only [map_mul, deg_mul] at h
    change (φ _).deg = (φ _).deg
    linarith
  obtain ⟨c, hc, w, hw⟩ := exists_smul_eq_sub hA v
  have h := congrArg d hw
  rw [map_zsmul, map_sub, hd, sub_self, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hc

/-- A homomorphism between two groups of torus bundles whose source has monodromy of trace other
than two acts on the lattice through a matrix. -/
theorem exists_matrix_of_hom (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2)
    (φ : Deck A →* Deck B) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℤ, ∀ v, φ ⟨v, 0⟩ = ⟨P *ᵥ v, 0⟩ := by
  let f : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) :=
    AddMonoidHom.mk' (fun w => (φ ⟨w, 0⟩).vec) fun a b => by
      rw [← translation_mul, map_mul, vec_mul, deg_map_translation hA φ a]
      simp
  refine ⟨LinearMap.toMatrix' f.toIntLinearMap, fun v => Deck.ext ?_ ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    rfl
  · exact deg_map_translation hA φ v

/-- The powers of an element have the multiples of its degree as degrees. -/
theorem deg_zpow (g : Deck A) (n : ℤ) : (g ^ n).deg = n * g.deg := by
  let d : Deck A →* Multiplicative ℤ :=
    MonoidHom.mk' (fun h => Multiplicative.ofAdd h.deg) fun a b => by rw [deg_mul]; rfl
  have h := congrArg Multiplicative.toAdd (map_zpow d g n)
  rw [toAdd_zpow, smul_eq_mul] at h
  exact h

/-- Every element is a translation times a power of the generator of degree one. -/
theorem eq_translation_mul_zpow (g : Deck A) : g = ⟨g.vec, 0⟩ * (⟨0, 1⟩ : Deck A) ^ g.deg := by
  have hv : ∀ n : ℤ, ((⟨0, 1⟩ : Deck A) ^ n).vec = 0 := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [_root_.zpow_add_one, vec_mul, ih]
      simp
    | pred k ih =>
      have h := congrArg Deck.vec (zpow_sub_one (⟨0, 1⟩ : Deck A) (-(k : ℤ)))
      rw [h, vec_mul, ih]
      change 0 + _ *ᵥ (-(_ *ᵥ (0 : Fin 2 → ℤ))) = 0
      simp
  ext <;> simp [vec_mul, deg_mul, hv, deg_zpow]

/-- The matrix by which a homomorphism acts on the lattice intertwines the monodromy of the
source with the power of that of the target given by the degree of the image of the generator. -/
theorem matrix_mul_eq_of_hom (φ : Deck A →* Deck B) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : ∀ v, φ ⟨v, 0⟩ = ⟨P *ᵥ v, 0⟩) :
    P * (A : Matrix (Fin 2) (Fin 2) ℤ) =
      ((B ^ (φ ⟨0, 1⟩).deg : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * P := by
  refine ext_of_mulVec_single fun i => ?_
  have h := congrArg (fun g => (φ g).vec) (generator_mul_translation (A := A) (Pi.single i 1))
  simp only [map_mul, hP, vec_mul, zpow_zero, SpecialLinearGroup.coe_one, one_mulVec] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [add_comm] at h
  exact (add_right_cancel h).symm

/-- An isomorphism that carries translations to translations carries the generator of degree one
to an element of degree `1` or `-1`. -/
theorem deg_map_generator (φ : Deck A ≃* Deck B) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : ∀ v, φ ⟨v, 0⟩ = ⟨P *ᵥ v, 0⟩) : (φ ⟨0, 1⟩).deg = 1 ∨ (φ ⟨0, 1⟩).deg = -1 := by
  obtain ⟨g, hg⟩ := φ.surjective ⟨0, 1⟩
  have h := congrArg Deck.deg hg
  rw [eq_translation_mul_zpow g, map_mul, map_zpow, deg_mul, hP, deg_zpow] at h
  simp only [zero_add] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one' h |>.elim (fun e => Or.inl e.2)
    (fun e => Or.inr e.2)

/-- **Isomorphic groups of torus bundles have conjugate monodromies, up to inversion.**  If the
traces of `A` and `B` are not two and the groups `ℤ² ⋊_A ℤ` and `ℤ² ⋊_B ℤ` are isomorphic, then
`A` is conjugate to `B` or to `B⁻¹` in `GL(2, ℤ)`. -/
theorem exists_conj_of_mulEquiv (hA : Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2)
    (hB : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) ≠ 2) (φ : Deck A ≃* Deck B) :
    ∃ P : GL (Fin 2) ℤ,
      P * SpecialLinearGroup.toGL A * P⁻¹ = SpecialLinearGroup.toGL B ∨
        P * SpecialLinearGroup.toGL A * P⁻¹ = (SpecialLinearGroup.toGL B)⁻¹ := by
  obtain ⟨P, hP⟩ := exists_matrix_of_hom hA φ.toMonoidHom
  obtain ⟨Q, hQ⟩ := exists_matrix_of_hom hB φ.symm.toMonoidHom
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe] at hP hQ
  have hQP : Q * P = 1 := by
    refine ext_of_mulVec_single fun i => ?_
    have h := hQ (P *ᵥ Pi.single i 1)
    rw [← hP, φ.symm_apply_apply] at h
    rw [← mulVec_mulVec, one_mulVec]
    exact (congrArg Deck.vec h).symm
  let Pu : GL (Fin 2) ℤ := ⟨P, Q, mul_eq_one_comm.1 hQP, hQP⟩
  set k := (φ ⟨0, 1⟩).deg with hk
  have hkey : P * (A : Matrix (Fin 2) (Fin 2) ℤ) =
      ((B ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) * P :=
    matrix_mul_eq_of_hom φ.toMonoidHom hP
  have hk1 : k = 1 ∨ k = -1 := deg_map_generator φ hP
  refine ⟨Pu, ?_⟩
  have hconj : Pu * SpecialLinearGroup.toGL A * Pu⁻¹ = SpecialLinearGroup.toGL (B ^ k) := by
    rw [mul_inv_eq_iff_eq_mul]
    exact Units.ext hkey
  rcases hk1 with e | e <;> rw [e] at hconj
  · exact Or.inl (by simpa using hconj)
  · exact Or.inr (by simpa using hconj)

end Deck

end TorusBundle
