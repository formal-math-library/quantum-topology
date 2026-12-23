/-
Symmetry of the twisted polynomials of a group of deficiency one.
-/
import Canon.Lemmas.TwistedAlexander.Detection.DeficiencyOne
import Canon.Lemmas.TwistedAlexander.IndexFactor
import Canon.Lemmas.TwistedAlexander.InvertClass
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Symmetric twisted polynomials in deficiency one

For a homomorphism `α` onto a finite group `G` the elements of `π` act on `ℤ[t^{±1}][G]` by
orthogonal monomial matrices, and the image of the boundary on the chains of the generators is
free, with a basis of determinant `t ^ d - 1`.  So the formula of
`TwistedAlexanderB.Detection.exists_isOrderB_mul_det` shows that the order of the first homology
is symmetric as soon as the determinant of the Fox Jacobian without the blocks of the last
generator is.

## Main results

* `TwistedAlexanderB.Detection.regularMatrix`: the monomial matrices.
* `TwistedAlexanderB.Detection.exists_isOrderB_regularRep_mul_det`: Wada's formula.
* `TwistedAlexanderB.Detection.associated_invert_of_deficiency_one`: the symmetry.
* `TwistedAlexanderB.Detection.associated_invert_of_isModuleOrder`: for spaces.
-/

noncomputable section

open Finsupp Matrix Gauge.SplittingTorsion LaurentPolynomial
open scoped LaurentPolynomial

namespace TwistedAlexanderB.Detection

variable {π G : Type} [Group π] [Group G] [Fintype G] [DecidableEq G]
  (φ : π →* Multiplicative ℤ) (α : π →* G)

/-- The monomial matrix of an element: `t ^ φ g` at the places `(α g * b, b)`. -/
def regularMatrix : π →* Matrix G G ℤ[T;T⁻¹] where
  toFun g := Matrix.of fun a b => if α g * b = a then T (φ g).toAdd else 0
  map_one' := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.of_apply, map_one, map_one, one_mul, toAdd_one, T_zero, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  map_mul' g h := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (α h * b) (fun c _ hc => by
        rw [Matrix.of_apply, Matrix.of_apply, if_neg (Ne.symm hc), mul_zero])
      fun h => absurd (Finset.mem_univ _) h]
    simp only [Matrix.of_apply, map_mul, toAdd_mul, mul_assoc, if_true, ite_mul, zero_mul, T_add]

theorem regularMatrix_apply (g : π) (a b : G) :
    regularMatrix φ α g a b = if α g * b = a then T (φ g).toAdd else 0 :=
  rfl

/-- The monomial matrices are those of the regular representation of the inverse class. -/
theorem regularRep_inv_single (g : π) (a b : G) :
    regularRep ℤ φ⁻¹ α g⁻¹ (Finsupp.single a 1) b = regularMatrix φ α g a b := by
  rw [regularRep_single, regularMatrix_apply, Finsupp.single_apply]
  refine if_congr ?_ ?_ rfl
  · rw [map_inv, inv_mul_eq_iff_eq_mul, eq_comm]
  · rw [map_inv, MonoidHom.inv_apply, inv_inv, mul_one]

/-- Inverting the variable transposes the inverse: the monomial matrices are orthogonal. -/
theorem map_invert_mul_transpose (g : π) :
    (regularMatrix φ α g).map invert * (regularMatrix φ α g)ᵀ = 1 := by
  refine Matrix.ext fun a a' => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single ((α g)⁻¹ * a) (fun c _ hc => by
    rw [Matrix.map_apply, regularMatrix_apply,
      if_neg fun h => hc (eq_inv_mul_iff_mul_eq.2 h)]
    simp) (by simp)]
  by_cases h : a = a'
  · subst h
    simp only [Matrix.map_apply, Matrix.transpose_apply, regularMatrix_apply, mul_inv_cancel_left,
      if_true, invert_T, Matrix.one_apply_eq]
    rw [← T_add, neg_add_cancel, T_zero]
  · simp [regularMatrix_apply, h]

/-- The determinants of the `X g - 1` are symmetric. -/
theorem associated_invert_det_sub_one (g : π) :
    Associated (invert (regularMatrix φ α g - 1).det) (regularMatrix φ α g - 1).det := by
  set P := regularMatrix φ α g
  have hu : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit g).map (regularMatrix φ α))
  have h : invert (P - 1).det * P.det = (-1) ^ Fintype.card G * (P - 1).det := by
    rw [show (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]) (P - 1).det = ((P - 1).map invert).det from
      AlgEquiv.map_det _ _, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      ← Matrix.det_transpose P, ← Matrix.det_mul, sub_mul, map_invert_mul_transpose, one_mul,
      ← neg_sub Pᵀ 1, Matrix.det_neg]
    rw [← Matrix.det_transpose (P - 1), Matrix.transpose_sub, Matrix.transpose_one]
  exact (((associated_mul_unit_left _ _ hu).symm.trans (Associated.of_eq h)).trans
    (associated_unit_mul_left _ _ (((isUnit_one (M := ℤ[T;T⁻¹])).neg).pow _)))

/-- The `X g - 1` with `φ g ≠ 1` are non-singular. -/
theorem det_regularMatrix_sub_one_ne_zero {g : π} (hg : φ g ≠ 1) :
    (regularMatrix φ α g - 1).det ≠ 0 := fun h => by
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at hv0
  refine hv ?_
  have hfix := eq_zero_of_regularRep_eq_self (R := ℤ) φ⁻¹ α g⁻¹
    (by simpa using hg) (Finsupp.equivFunOnFinite.symm v) (Finsupp.ext fun b => by
      rw [apply_eq_vecMul _ _ (regularRep_inv_single φ α)]
      exact congrFun hv0 b)
  exact congrArg DFunLike.coe hfix

/-- A basis of the image of the boundary. -/
private def basisMatrix (σ : G → π) (d : ℤ) : Matrix G G ℤ[T;T⁻¹] :=
  Matrix.of fun a b => if a = 1 then (if b = 1 then T d - 1 else 0)
    else (if b = a then 1 else 0) - if b = 1 then T (φ (σ a)).toAdd else 0

private theorem det_basisMatrix (σ : G → π) (d : ℤ) : (basisMatrix φ σ d).det = T d - 1 := by
  let f : G → ℕ := fun a => if a = 1 then 0 else (Fintype.equivFin G a : ℕ) + 1
  have hf : Function.Injective f := fun a b h => by
    simp only [f] at h
    split_ifs at h with ha hb
    · rw [ha, hb]
    · exact (Fintype.equivFin G).injective (Fin.ext (by omega))
  let _ : LinearOrder G := LinearOrder.lift' f hf
  have htri : (basisMatrix φ σ d).BlockTriangular OrderDual.toDual := fun a b hab => by
    have hlt : f a < f b := hab
    have hb : b ≠ 1 := fun h => by simp [f, h] at hlt
    have hne : b ≠ a := fun h => by simp [h] at hlt
    simp [basisMatrix, hb, hne]
  rw [Matrix.det_of_isLowerTriangular _ htri, Finset.prod_eq_single (1 : G)]
  · simp [basisMatrix]
  · intro b _ hb
    simp [basisMatrix, hb]
  · simp

/-- **Wada's formula** for a surjection onto a finite group and a generator that the class does
not kill: the order times the determinant of that generator is the determinant of the Jacobian
without its blocks times `t ^ d - 1`. -/
theorem exists_isOrderB_regularRep_mul_det (hα : Function.Surjective α) {m : ℕ}
    (q : FreeGroup (Fin (m + 1)) →* π) (hq : Function.Surjective q)
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (hker : q.ker = Subgroup.normalClosure (Set.range r))
    (hlast : φ (q (.of (Fin.last m))) ≠ 1) :
    ∃ (Δ : ℤ[T;T⁻¹]) (d : ℤ),
      Module.IsOrderB ℤ[T;T⁻¹] (groupHomology (Rep.of (regularRep ℤ φ⁻¹ α)) 1) Δ ∧
      Δ * (regularMatrix φ α (q (.of (Fin.last m))) - 1).det =
        ((foxJacobian ((regularMatrix φ α).comp q) r).submatrix id
          (Prod.map Fin.castSucc id)).det * (T d - 1) := by
  classical
  obtain ⟨x, rfl⟩ := FreeGroup.lift.surjective q
  set X := regularMatrix φ α
  set C := foxColumn (X.comp (FreeGroup.lift x))
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    (Subgroup.toAddSubgroup (φ.comp α.ker.subtype).range)
  have hd' : ∀ n : ℤ, (∃ k, α k = 1 ∧ (φ k).toAdd = n) ↔ d ∣ n := fun n => by
    have h : n ∈ Subgroup.toAddSubgroup (φ.comp α.ker.subtype).range ↔ d ∣ n := by
      rw [hd, ← AddSubgroup.zmultiples_eq_closure]
      exact Int.mem_zmultiples_iff
    refine Iff.trans ⟨fun ⟨k, hk, he⟩ => ?_, fun ⟨k, he⟩ => ⟨k.1, k.2, ?_⟩⟩ h
    · exact ⟨⟨k, hk⟩, he ▸ rfl⟩
    · exact congrArg Multiplicative.toAdd he
  obtain ⟨k₀, hk₀, hk₀d⟩ := (hd' d).2 dvd_rfl
  have hd0 : d ≠ 0 := fun h0 => by
    set g := FreeGroup.lift x (.of (Fin.last m))
    have h := (hd' ((orderOf (α g)) • (φ g).toAdd)).1 ⟨g ^ orderOf (α g), by
      rw [map_pow, pow_orderOf_eq_one], by rw [map_pow, toAdd_pow]⟩
    rw [h0, zero_dvd_iff, smul_eq_zero] at h
    exact h.elim (orderOf_pos (α g)).ne' fun h => hlast (Multiplicative.toAdd.injective h)
  have hσ' : ∀ a : G, ∃ g, α g = a ∧ (a = 1 → g = 1) := fun a => by
    by_cases h : a = 1
    · exact ⟨1, by simp [h], fun _ => rfl⟩
    · obtain ⟨g, hg⟩ := hα a
      exact ⟨g, hg, fun h' => absurd h' h⟩
  choose σ hσ hσ1 using hσ'
  let B := basisMatrix φ σ d
  have hBdet : B.det = T d - 1 := det_basisMatrix φ σ d
  have hB : B.det ≠ 0 := by
    rw [hBdet, sub_ne_zero, ← T_zero]
    exact fun h => hd0 ((Finsupp.single_left_inj one_ne_zero).1
      (congrArg AddMonoidAlgebra.coeff h))
  -- the rows of `X g - 1` lie in the image of the boundary
  have hrow : ∀ g a, ∃ v, v ᵥ* C = (X g - 1) a := fun g a => by
    obtain ⟨w, rfl⟩ := hq g
    refine ⟨fox (X.comp (FreeGroup.lift x)) w a, funext fun b => ?_⟩
    have h := congrFun₂ (fox_mul_foxColumn (X.comp (FreeGroup.lift x)) w) a b
    simpa [Matrix.mul_apply, vecMul, dotProduct] using h
  have hS : ∀ a, ∃ v, v ᵥ* C = B a := fun a => by
    by_cases h : a = 1
    · obtain ⟨v, hv⟩ := hrow k₀ 1
      refine ⟨v, hv.trans (funext fun b => ?_)⟩
      subst h
      simp only [B, basisMatrix, Matrix.of_apply, if_true, X, regularMatrix_apply, hk₀, one_mul,
        hk₀d, Matrix.sub_apply, Matrix.one_apply, eq_comm (a := (1 : G))]
      split_ifs <;> simp
    · obtain ⟨v, hv⟩ := hrow (σ a) a
      refine ⟨-v, ?_⟩
      rw [neg_vecMul, hv]
      funext b
      simp only [B, basisMatrix, Matrix.of_apply, if_neg h, Pi.neg_apply, X, regularMatrix_apply,
        hσ, Matrix.sub_apply, Matrix.one_apply, eq_comm (a := a) (b := b), mul_eq_left]
      split_ifs <;> simp
  choose S hS using hS
  -- and conversely
  let L : Submodule ℤ[T;T⁻¹] (G → ℤ[T;T⁻¹]) := LinearMap.range B.vecMulLinear
  have hmem : ∀ a, B a ∈ L := fun a => ⟨Pi.single a 1, funext fun b => by simp⟩
  have hone : (T d - 1 : ℤ[T;T⁻¹]) • (Pi.single 1 1 : G → ℤ[T;T⁻¹]) ∈ L := by
    convert hmem 1 using 1
    funext b
    by_cases hb : b = 1 <;> simp [B, basisMatrix, hb]
  let δ : G → G → ℤ[T;T⁻¹] := fun a => Pi.single a 1
  have hbas : ∀ a : G, δ a - (T (φ (σ a)).toAdd : ℤ[T;T⁻¹]) • δ 1 ∈ L := by
    intro a
    by_cases ha : a = 1
    · subst ha
      rw [hσ1 1 rfl, map_one, toAdd_one, T_zero, one_smul, sub_self]
      exact zero_mem _
    · convert hmem a using 1
      funext b
      simp [δ, B, basisMatrix, ha, Pi.single_apply, eq_comm]
  have hT : ∀ p : Fin (m + 1) × G, ∃ v, v ᵥ* B = C p := by
    rintro ⟨i, a⟩
    suffices h : C (i, a) ∈ L from h
    set g := x i
    set b₀ := (α g)⁻¹ * a
    have hC : C (i, a) = (T (φ g).toAdd : ℤ[T;T⁻¹]) • δ b₀ - δ a := by
      funext b
      have h1 : α g * b = a ↔ b = b₀ := eq_inv_mul_iff_mul_eq.symm
      simp [δ, C, foxColumn, X, regularMatrix_apply, Matrix.one_apply, Pi.single_apply, g, eq_comm]
        at h1 ⊢
      simp [h1]
    obtain ⟨k, hk, hkn⟩ : ∃ k, α k = 1 ∧
        (φ k).toAdd = (φ g).toAdd + (φ (σ b₀)).toAdd - (φ (σ a)).toAdd :=
      ⟨(σ a)⁻¹ * g * σ b₀, by simp [hσ, b₀, mul_assoc], by simp; ring⟩
    obtain ⟨c, hc⟩ := (hd' _).1 ⟨k, hk, hkn⟩
    obtain ⟨e, he⟩ : (T d - 1 : ℤ[T;T⁻¹]) ∣ T (d * c) - 1 := T_sub_one_dvd d c
    have key : C (i, a) = (T (φ g).toAdd : ℤ[T;T⁻¹]) • (δ b₀ -
        (T (φ (σ b₀)).toAdd : ℤ[T;T⁻¹]) • δ 1) - (δ a - (T (φ (σ a)).toAdd : ℤ[T;T⁻¹]) • δ 1) +
        ((T (φ (σ a)).toAdd : ℤ[T;T⁻¹]) * e) • ((T d - 1 : ℤ[T;T⁻¹]) • δ 1) := by
      rw [hC, smul_smul, mul_assoc, mul_comm e, ← he, mul_sub, ← T_add, mul_one, ← hc,
        add_sub_cancel, T_add]
      module
    rw [key]
    exact L.add_mem (L.sub_mem (L.smul_mem _ (hbas _)) (hbas _)) (L.smul_mem _ hone)
  choose T' hT using hT
  obtain ⟨Δ, hΔ, he⟩ := exists_isOrderB_mul_det (regularRep ℤ φ⁻¹ α) X
    (regularRep_inv_single φ α) x hq r hker B hB (S := Matrix.of S)
    (Matrix.ext fun a b => congrFun (hS a) b) (T := Matrix.of T')
    (Matrix.ext fun p b => congrFun (hT p) b)
  refine ⟨Δ, d, hΔ, ?_⟩
  rw [FreeGroup.lift_apply_of, ← hBdet, he]

/-- **Symmetry in deficiency one.**  If the determinant of the Fox Jacobian without the blocks
of the last generator is symmetric, so is every order of the first homology. -/
theorem associated_invert_of_deficiency_one (hα : Function.Surjective α) {m : ℕ}
    (q : FreeGroup (Fin (m + 1)) →* π) (hq : Function.Surjective q)
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (hker : q.ker = Subgroup.normalClosure (Set.range r))
    (hlast : φ (q (.of (Fin.last m))) ≠ 1)
    (hμ : Associated
      (invert ((foxJacobian ((regularMatrix φ α).comp q) r).submatrix id
        (Prod.map Fin.castSucc id)).det)
      ((foxJacobian ((regularMatrix φ α).comp q) r).submatrix id (Prod.map Fin.castSucc id)).det)
    {Δ : ℤ[T;T⁻¹]}
    (hΔ : Module.IsOrderB ℤ[T;T⁻¹] (groupHomology (Rep.of (regularRep ℤ φ⁻¹ α)) 1) Δ) :
    Associated (invert Δ) Δ := by
  obtain ⟨Δ₀, d, hΔ₀, he⟩ := exists_isOrderB_regularRep_mul_det φ α hα q hq r hker hlast
  set c := (regularMatrix φ α (q (.of (Fin.last m))) - 1).det
  have hc : c ≠ 0 := det_regularMatrix_sub_one_ne_zero φ α hlast
  have hd : Associated (invert (T d - 1 : ℤ[T;T⁻¹])) (T d - 1) := by
    rw [map_sub, map_one, invert_T]
    exact associated_T_neg_sub_one d
  have h1 : Associated (invert Δ₀ * invert c) (Δ₀ * c) := by
    rw [← map_mul, he, map_mul]
    exact hμ.mul_mul hd
  have h2 : Associated (invert Δ₀) Δ₀ :=
    Associated.of_mul_right h1 (associated_invert_det_sub_one φ α _) (by simpa using hc)
  have h3 := hΔ.associated hΔ₀
  exact ((h3.map (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹])).trans h2).trans h3.symm

/-- **Symmetry for spaces.**  A space whose group has deficiency one and a symmetric Fox
determinant has symmetric twisted Alexander polynomials. -/
theorem associated_invert_of_isModuleOrder {N : Type} [TopologicalSpace N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (α : FundamentalGroup N x₀ →* G)
    (hα : Function.Surjective α) {m : ℕ}
    (q : FreeGroup (Fin (m + 1)) →* FundamentalGroup N x₀) (hq : Function.Surjective q)
    (r : Fin m → FreeGroup (Fin (m + 1)))
    (hker : q.ker = Subgroup.normalClosure (Set.range r))
    (hlast : φ (q (.of (Fin.last m))) ≠ 1)
    (hμ : Associated
      (invert ((foxJacobian ((regularMatrix φ α).comp q) r).submatrix id
        (Prod.map Fin.castSucc id)).det)
      ((foxJacobian ((regularMatrix φ α).comp q) r).submatrix id (Prod.map Fin.castSucc id)).det)
    {Δ : ℤ[T;T⁻¹]}
    (hΔ : IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ) :
    Associated (invert Δ) Δ := by
  rw [← involutive_invert Δ, ← isModuleOrder_inv_iff,
    isModuleOrder_leftRegular_iff_isOrderB_regularRep] at hΔ
  have h := associated_invert_of_deficiency_one φ α hα q hq r hker hlast hμ hΔ
  rw [involutive_invert Δ] at h
  exact h.symm

end TwistedAlexanderB.Detection
