/-
The small quantum group of a torus is factorizable when the double braiding is non-degenerate.
-/
import Canon.ChainFactorization.RMatrix
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.Grading
import Canon.Lemmas.StatementNotions.SmallHopf.DivisibleWeight
import Canon.Lemmas.StatementNotions.SmallHopf.Generators
import Canon.Lemmas.StatementNotions.SmallHopf.SeparatingCharacters
import Mathlib.LinearAlgebra.FreeModule.ModN

/-!
# Factorizability for tori

For a torus, that is, without simple roots, the small quantum group at a root of unity of order `ℓ`
is the Hopf algebra of functions on `Λ / ℓ Λ`, and the R-matrix of two objects multiplies tensors
of vectors of the weights `x` and `y` by a value of the bicharacter of the data.

## Main results

* `Supplements.SmallHopf.exists_forall_map_eq_rMatrix_of_isEmpty`: if the root of `q` has `ℓ`-th
  power one, an element `R` of the square of the small quantum group acts as these R-matrices.
* `Supplements.SmallHopf.isUniversalRMatrix_of_isEmpty`: it is a universal R-matrix.
* `Supplements.SmallHopf.isFactorizable_iff_of_isEmpty`,
  `Supplements.SmallHopf.exists_isFactorizable_iff_of_isEmpty`: it is factorizable if and only if
  only the multiples of `ℓ` have trivial double braidings with all weights.
-/

open TensorProduct QuantumGroup ChainFactorization StatementNotions StatementNotions.SmallHopf
open Algebra.TensorProduct (productMap)

noncomputable section

namespace Supplements.SmallHopf

variable {I : Type*} [Fintype I] [IsEmpty I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

variable (G q) in
/-- The object of rank one of a weight of a torus. -/
private def line (x : Λ) : FreeLusztigRep G ℂ q :=
  ⟨LusztigRep.ofCharacter G ℂ q (x := x) (fun i => isEmptyElim i) ℂ,
    inferInstanceAs (Module.Finite ℂ ℂ), inferInstanceAs (Module.Free ℂ ℂ)⟩

private theorem one_mem_weight_line (x : Λ) : (1 : ℂ) ∈ (line G q x).obj.weight x := by
  change (1 : ℂ) ∈ singleDegree ℂ ℂ x x
  simp [singleDegree]

/-- The endomorphisms of the line are the scalars. -/
private def endHom : Module.End ℂ ℂ →ₐ[ℂ] ℂ :=
  AlgHom.ofLinearMap (LinearMap.applyₗ 1) rfl fun f g => by
    change f (g 1) = f 1 * g 1
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

variable (G q) in
/-- The small quantum group of a torus acts on the vectors of a weight through a character. -/
def weightHom (x : Λ) : SmallHopf G q →ₐ[ℂ] ℂ :=
  endHom.comp (rep (line G q x))

theorem weightHom_K (x : Λ) (μ : Λ →+ ℤ) : weightHom G q x (K G q μ) = ((q ^ μ x : ℂˣ) : ℂ) :=
  ((line G q x).obj.K_apply μ x (1 : ℂ) (one_mem_weight_line x)).trans
    (show ((q ^ μ x : ℂˣ) : ℂ) * (1 : ℂ) = _ from mul_one _)

/-- The action on the vectors of a weight. -/
theorem rep_apply_of_mem_weight (V : FreeLusztigRep G ℂ q) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) (a : SmallHopf G q) : rep V a v = weightHom G q x a • v := by
  let A : Subalgebra ℂ (SmallHopf G q) :=
    { carrier := {a | rep V a v = weightHom G q x a • v}
      mul_mem' := fun {a b} (ha : rep V a v = _) (hb : rep V b v = _) => by
        change rep V (a * b) v = _
        rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, map_mul, mul_comm]
      add_mem' := fun {a b} (ha : rep V a v = _) (hb : rep V b v = _) => by
        change rep V (a + b) v = _
        rw [map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
      algebraMap_mem' := fun c => by
        change rep V (algebraMap ℂ _ c) v = _
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
        rfl }
  have h : A = ⊤ := eq_top_of_generators (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    fun μ => (V.obj.K_apply μ x v hv).trans (by rw [weightHom_K])
  exact (h ▸ Algebra.mem_top : a ∈ A)

/-- The characters of the weights separate the elements. -/
theorem eq_zero_of_forall_weightHom (a : SmallHopf G q) (h : ∀ x, weightHom G q x a = 0) :
    a = 0 := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  refine hb ▸ Ideal.Quotient.eq_zero_iff_mem.2 fun V => V.obj.linearMap_ext fun x v hv => ?_
  refine Eq.trans ?_ ((rep_apply_of_mem_weight V hv a).trans
    (by rw [h, zero_smul, LinearMap.zero_apply]))
  rw [← hb]
  rfl

/-- The coproduct adds the weights. -/
theorem productMap_comul (x y : Λ) (a : SmallHopf G q) :
    productMap (weightHom G q x) (weightHom G q y) (Coalgebra.comul (R := ℂ) a) =
      weightHom G q (x + y) a := by
  refine productMap_comul_of_adjoin (S := Set.range (K G q)) (eq_top_of_generators
    (fun i => isEmptyElim i) (fun i => isEmptyElim i) fun μ => Algebra.subset_adjoin ⟨μ, rfl⟩)
    ?_ ?_ a
  · rintro _ ⟨μ, rfl⟩
    exact comul_K μ
  · rintro _ ⟨μ, rfl⟩
    rw [weightHom_K, weightHom_K, weightHom_K, map_add, zpow_add, Units.val_mul]

/-- Two weights have the same character if and only if they differ by a multiple of the order. -/
theorem weightHom_eq_iff {x y : Λ} :
    weightHom G q x = weightHom G q y ↔ ∃ z : Λ, x - y = orderOf q • z := by
  have h1 (μ : Λ →+ ℤ) : weightHom G q x (K G q μ) = weightHom G q y (K G q μ) ↔
      (orderOf q : ℤ) ∣ μ (x - y) := by
    rw [weightHom_K, weightHom_K, Units.val_inj, orderOf_dvd_iff_zpow_eq_one, map_sub, zpow_sub,
      mul_inv_eq_one]
  refine ⟨fun h => exists_eq_nsmul_of_forall_dvd fun μ => (h1 μ).1 (by rw [h]), fun ⟨z, hz⟩ =>
    algHom_ext (fun i => isEmptyElim i) (fun i => isEmptyElim i) fun μ => (h1 μ).2 ⟨μ z, ?_⟩⟩
  rw [hz, map_nsmul, nsmul_eq_mul]

private theorem finite_range_weightHom (hq : 0 < orderOf q) :
    Finite (Set.range (weightHom G q)) := by
  have : NeZero (orderOf q) := ⟨hq.ne'⟩
  refine Finite.of_surjective (α := ModN Λ (orderOf q))
    (fun m => ⟨weightHom G q (Quotient.out m), _, rfl⟩) ?_
  rintro ⟨_, x, rfl⟩
  refine ⟨ModN.mkQ _ x, Subtype.ext (weightHom_eq_iff.2 ?_)⟩
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq (LinearMap.range (LinearMap.lsmul ℤ Λ (orderOf q)))).1
    (Quotient.out_eq (ModN.mkQ (orderOf q) x))
  exact ⟨z, hz.symm.trans (by simp)⟩

/-- The R-matrix of a torus multiplies the tensors of weight vectors. -/
theorem rMatrix_tmul_of_isEmpty (V W : FreeLusztigRep G ℂ q) {x y : Λ} {v : V.obj.V}
    {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y) :
    rMatrix D V W (v ⊗ₜ[ℂ] w) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • v ⊗ₜ[ℂ] w := by
  have h : quasiOperator V W = 1 := by
    rw [quasiOperator, finsum_eq_single _ 0 fun ν hν => absurd (Subsingleton.elim ν 0) hν,
      isQuasiRMatrix_quasiFamily.zero]
    exact map_one (legAction V.obj W.obj)
  rw [rMatrix, h, one_mul, diagonalOperator_tmul _ V W hv hw]

/-- An element of the square of the small quantum group of a torus acts as the R-matrices if and
only if its values at the pairs of characters are those of the bicharacter. -/
theorem forall_map_eq_rMatrix_iff {R : SmallHopf G q ⊗[ℂ] SmallHopf G q} :
    (∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) ↔
      ∀ x y, productMap (weightHom G q x) (weightHom G q y) R =
        (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) := by
  have h1 (V W : FreeLusztigRep G ℂ q) {x y : Λ} {v : V.obj.V} {w : W.obj.V}
      (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y) :
      Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
        (Algebra.TensorProduct.map (rep V) (rep W) R) (v ⊗ₜ[ℂ] w) =
      productMap (weightHom G q x) (weightHom G q y) R • v ⊗ₜ[ℂ] w := by
    induction R with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
    | tmul a b =>
      refine (congrArg₂ (· ⊗ₜ[ℂ] ·) (rep_apply_of_mem_weight V hv a)
        (rep_apply_of_mem_weight W hw b)).trans ?_
      rw [Algebra.TensorProduct.productMap_apply_tmul, TensorProduct.smul_tmul_smul]
  refine ⟨fun h x y => ?_, fun h V W => TensorProduct.ext (V.obj.linearMap_ext fun x v hv =>
    W.obj.linearMap_ext fun y w hw => (h1 V W hv hw).trans ?_)⟩
  · have h2 : productMap (weightHom G q x) (weightHom G q y) R • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) =
        (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) :=
      (h1 _ _ (one_mem_weight_line x) (one_mem_weight_line y)).symm.trans ((LinearMap.congr_fun
        (h _ _) _).trans (rMatrix_tmul_of_isEmpty _ _ (one_mem_weight_line x)
          (one_mem_weight_line y)))
    simpa using congrArg (TensorProduct.lid ℂ ℂ) h2
  · rw [h]
    exact (rMatrix_tmul_of_isEmpty V W hv hw).symm

omit [IsEmpty I] in
private theorem bicharacter_inv_add_left (x y z : Λ) :
    (D.bicharacter (x + y) z)⁻¹ = (D.bicharacter x z)⁻¹ * (D.bicharacter y z)⁻¹ := by
  simp only [RibbonDatum.bicharacter, map_add, AddMonoidHom.add_apply, zpow_add, mul_inv]

omit [IsEmpty I] in
private theorem bicharacter_inv_add_right (x y z : Λ) :
    (D.bicharacter x (y + z))⁻¹ = (D.bicharacter x y)⁻¹ * (D.bicharacter x z)⁻¹ := by
  simp only [RibbonDatum.bicharacter, map_add, zpow_add, mul_inv]

section

variable (hq : 0 < orderOf q)
include hq

section

variable {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}
  (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
    (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
include hR

/-- An element that acts as the R-matrices of the data is a universal R-matrix. -/
theorem isUniversalRMatrix_of_isEmpty : Hopf.IsUniversalRMatrix ℂ R := by
  have := finite_range_weightHom (G := G) hq
  exact isUniversalRMatrix_of_characters (χ := weightHom G q)
    (b := fun x y => (D.bicharacter x y)⁻¹) eq_zero_of_forall_weightHom productMap_comul
    bicharacter_inv_add_left bicharacter_inv_add_right (forall_map_eq_rMatrix_iff.1 hR)

/-- **Factorizability of the small quantum group of a torus**: with an R-matrix that acts as those
of the data it is factorizable if and only if only the multiples of `ℓ` have trivial double
braidings with all weights. -/
theorem isFactorizable_iff_of_isEmpty :
    Hopf.IsFactorizable ℂ R ↔ ∀ x, (∀ y, D.bicharacter x y * D.bicharacter y x = 1) →
      ∃ z : Λ, x = orderOf q • z := by
  have := finite_range_weightHom (G := G) hq
  refine (isFactorizable_iff_of_characters (χ := weightHom G q)
    (b := fun x y => (D.bicharacter x y)⁻¹) eq_zero_of_forall_weightHom productMap_comul
    bicharacter_inv_add_left bicharacter_inv_add_right (forall_map_eq_rMatrix_iff.1 hR)).trans
    (forall_congr' fun x => imp_congr (forall_congr' fun y => ?_) ?_)
  · rw [← mul_inv, inv_eq_one]
  · rw [weightHom_eq_iff, sub_zero]

end

variable (hr : D.qRoot ^ orderOf q = 1)
include hr

/-- **The R-matrix of the small quantum group of a torus** exists if the root of `q` has `ℓ`-th
power one. -/
theorem exists_forall_map_eq_rMatrix_of_isEmpty : ∃ R : SmallHopf G q ⊗[ℂ] SmallHopf G q,
    ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W := by
  have := finite_range_weightHom (G := G) hq
  simp only [forall_map_eq_rMatrix_iff]
  refine exists_productMap_eq (χ := weightHom G q) fun x x' y y' hx hy => ?_
  obtain ⟨z, hz⟩ := weightHom_eq_iff.1 hx
  obtain ⟨w, hw⟩ := weightHom_eq_iff.1 hy
  rw [eq_add_of_sub_eq hz, eq_add_of_sub_eq hw]
  have h (z : ℤ) : D.qRoot ^ (orderOf q * z) = 1 := by
    rw [zpow_mul, zpow_natCast, hr, one_zpow]
  simp [RibbonDatum.bicharacter, zpow_add, h]

/-- **The braiding of a torus is factorizable** if and only if only the multiples of `ℓ` have
trivial double braidings with all weights. -/
theorem exists_isFactorizable_iff_of_isEmpty : (∃ R : SmallHopf G q ⊗[ℂ] SmallHopf G q,
    (∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) ∧ Hopf.IsFactorizable ℂ R) ↔
    ∀ x, (∀ y, D.bicharacter x y * D.bicharacter y x = 1) → ∃ z : Λ, x = orderOf q • z := by
  obtain ⟨R, hR⟩ := exists_forall_map_eq_rMatrix_of_isEmpty hq hr
  exact ⟨fun ⟨R, hR, hF⟩ => (isFactorizable_iff_of_isEmpty hq hR).1 hF,
    fun h => ⟨R, hR, (isFactorizable_iff_of_isEmpty hq hR).2 h⟩⟩

end

end Supplements.SmallHopf
