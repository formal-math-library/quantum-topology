/-
Tests for the quadratic Casimir tensor.
-/
import Canon.Lie.Casimir
import Canon.Lie.InvariantTensor
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.RingTheory.OrzechProperty

/-!
# Tests for `LieAlgebra.casimirTensor`

* the value `0` for a form that is not a perfect pairing;
* the contraction identities `∑ i, B (e i) z • e' i = z` and `∑ i, B z (e' i) • e i = z`, and
  the fact that the first one determines the tensor;
* the formula `∑ i, e i ⊗ e' i` for every basis `e` and family `e'` with
  `B (e i) (e' j) = δ i j`; over a field, for a nondegenerate form, the formula with Mathlib's
  dual basis;
* symmetry for symmetric forms, the behaviour under rescaling and under exchange of the
  arguments of the form, and ad-invariance for invariant forms on a Lie algebra;
* the values `∑ i j, E i j ⊗ E j i` for `gl_n` and `e ⊗ f + f ⊗ e + (1/2) h ⊗ h` for `sl₂`,
  both with the trace form, and `a⁻¹ • (1 ⊗ 1)` for the form `a x y` on a line;
* the tensor `e ⊗ f + f ⊗ e`, which lacks the Cartan term, is not ad-invariant.
-/

namespace LieAlgebra

open TensorProduct Module Matrix

section General

variable {K g : Type*} [CommRing K] [AddCommGroup g] [Module K g] [Module.Finite K g]
  [Module.Projective K g]

theorem casimirTensor_of_not_bijective (B : LinearMap.BilinForm K g)
    (hB : ¬ Function.Bijective B) : casimirTensor B = 0 :=
  dif_neg hB

theorem casimirTensor_of_bijective (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) :
    casimirTensor B = LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap
      ((dualTensorHomEquiv K g g).symm LinearMap.id) :=
  dif_pos hB

theorem bijective_flip (B : LinearMap.BilinForm K g) (hB : Function.Bijective B) :
    Function.Bijective B.flip :=
  (LinearMap.IsPerfPair.of_bijective B hB).bijective_right

omit [Module.Finite K g] [Module.Projective K g] in
theorem flip_flip_eq (B : LinearMap.BilinForm K g) : B.flip.flip = B := by
  ext x y; simp

theorem bijective_flip_iff (B : LinearMap.BilinForm K g) :
    Function.Bijective B.flip ↔ Function.Bijective B :=
  ⟨fun h => by
    have h2 := bijective_flip B.flip h
    rwa [flip_flip_eq] at h2, bijective_flip B⟩

/-- Contracting the first leg with `B · z`: `∑ i, B (e i) z • e' i = z`. -/
theorem contract_fst_casimirTensor (B : LinearMap.BilinForm K g) (hB : Function.Bijective B)
    (z : g) : TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) (casimirTensor B)) = z := by
  rw [casimirTensor_of_bijective B hB]
  have key : ∀ c : Module.Dual K g ⊗[K] g,
      TensorProduct.lid K g (LinearMap.rTensor g (B.flip z)
        (LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap c)) =
      dualTensorHom K g g c z := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul φ y =>
      have h : B ((LinearEquiv.ofBijective B hB).symm φ) = φ :=
        (LinearEquiv.ofBijective B hB).apply_symm_apply φ
      simp [h]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  rw [key]
  have h2 : dualTensorHom K g g ((dualTensorHomEquiv K g g).symm LinearMap.id) = LinearMap.id :=
    (dualTensorHomEquiv K g g).apply_symm_apply LinearMap.id
  rw [h2, LinearMap.id_apply]

/-- A tensor is determined by the contractions of its first leg with the maps `B · z`. -/
theorem tensor_ext_of_contract_fst (B : LinearMap.BilinForm K g) (hB : Function.Bijective B)
    {s s' : g ⊗[K] g}
    (h : ∀ z, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s) =
      TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s')) : s = s' := by
  let e : g ⊗[K] g ≃ₗ[K] (g →ₗ[K] g) :=
    (LinearEquiv.rTensor g (LinearEquiv.ofBijective B hB)).trans (dualTensorHomEquiv K g g)
  have he : ∀ (t : g ⊗[K] g) (z : g),
      e t z = TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) t) := by
    intro t z
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [e]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  apply e.injective
  ext z
  rw [he, he, h]

/-- The first contraction identity characterises the Casimir tensor. -/
theorem eq_casimirTensor_of_contract_fst (B : LinearMap.BilinForm K g)
    (hB : Function.Bijective B) (s : g ⊗[K] g)
    (h : ∀ z, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s) = z) :
    s = casimirTensor B :=
  tensor_ext_of_contract_fst B hB fun z => by rw [h, contract_fst_casimirTensor B hB]

/-- Exchanging the arguments of the form exchanges the factors of the Casimir tensor. -/
theorem casimirTensor_flip (B : LinearMap.BilinForm K g) :
    casimirTensor B.flip = TensorProduct.comm K g g (casimirTensor B) := by
  by_cases hB : Function.Bijective B
  · have hB' := bijective_flip B hB
    symm
    apply eq_casimirTensor_of_contract_fst B.flip hB'
    intro z
    rw [flip_flip_eq]
    have key : ∀ (c : Module.Dual K g ⊗[K] g) (x : g),
        B (TensorProduct.lid K g (LinearMap.rTensor g (B z)
          (TensorProduct.comm K g g
            (LinearMap.rTensor g (LinearEquiv.ofBijective B hB).symm.toLinearMap c)))) x =
        B z (dualTensorHom K g g c x) := by
      intro c x
      induction c using TensorProduct.induction_on with
      | zero => simp
      | tmul φ y =>
        have h : B ((LinearEquiv.ofBijective B hB).symm φ) = φ :=
          (LinearEquiv.ofBijective B hB).apply_symm_apply φ
        simp [h, mul_comm]
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    apply hB.1
    ext x
    rw [casimirTensor_of_bijective B hB, key]
    have h2 : dualTensorHom K g g ((dualTensorHomEquiv K g g).symm LinearMap.id) =
        LinearMap.id := (dualTensorHomEquiv K g g).apply_symm_apply LinearMap.id
    rw [h2, LinearMap.id_apply]
  · rw [casimirTensor_of_not_bijective B hB,
      casimirTensor_of_not_bijective B.flip (fun h => hB ((bijective_flip_iff B).1 h)), map_zero]

/-- Contracting the second leg with `B z ·`: `∑ i, B z (e' i) • e i = z`. -/
theorem contract_snd_casimirTensor (B : LinearMap.BilinForm K g) (hB : Function.Bijective B)
    (z : g) : TensorProduct.rid K g (LinearMap.lTensor g (B z) (casimirTensor B)) = z := by
  have h := contract_fst_casimirTensor B.flip (bijective_flip B hB) z
  rw [casimirTensor_flip, flip_flip_eq] at h
  have key : ∀ (φ : Module.Dual K g) (t : g ⊗[K] g),
      TensorProduct.lid K g (LinearMap.rTensor g φ (TensorProduct.comm K g g t)) =
        TensorProduct.rid K g (LinearMap.lTensor g φ t) := by
    intro φ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [← key, h]

/-- For a symmetric form the Casimir tensor is a symmetric tensor. -/
theorem comm_casimirTensor (B : LinearMap.BilinForm K g) (hs : B.IsSymm) :
    TensorProduct.comm K g g (casimirTensor B) = casimirTensor B := by
  have hflip : B.flip = B := by
    ext x y; simp [hs.eq y x]
  rw [← casimirTensor_flip, hflip]

/-- A family `e'` with `B (e i) (e' j) = δ i j` for a basis `e` exists only for perfect
forms. -/
theorem bijective_of_dual_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K g) (b : Basis ι K g) (b' : ι → g)
    (h : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0) : Function.Bijective B := by
  rw [← bijective_flip_iff]
  -- `B.flip` sends `b' j` to the coordinate `b.coord j`
  have hcoord : ∀ j, B.flip (b' j) = b.coord j := by
    intro j
    apply b.ext
    intro i
    simp [h, Finsupp.single_apply, eq_comm]
  have hsurj : Function.Surjective B.flip := by
    intro φ
    refine ⟨∑ j, φ (b j) • b' j, ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hcoord]
    apply b.ext
    intro i
    simp
  -- a surjective map between free modules of the same finite rank is injective
  have hinj : Function.Injective (b.toDualEquiv.symm.toLinearMap ∘ₗ B.flip) :=
    OrzechProperty.injective_of_surjective_endomorphism _
      (b.toDualEquiv.symm.surjective.comp hsurj)
  exact ⟨fun x y hxy => hinj (by simp [hxy]), hsurj⟩

/-- The formula of the source: `∑ i, e i ⊗ e' i` for a basis `e` and the family `e'` dual to
it with respect to the form. -/
theorem casimirTensor_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K g) (b : Basis ι K g) (b' : ι → g)
    (h : ∀ i j, B (b i) (b' j) = if i = j then 1 else 0) :
    casimirTensor B = ∑ i, b i ⊗ₜ[K] b' i := by
  have hB := bijective_of_dual_family B b b' h
  symm
  apply eq_casimirTensor_of_contract_fst B hB
  intro z
  simp only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
  -- compare the images under the injective map `B.flip`
  apply (bijective_flip B hB).1
  apply b.ext
  intro j
  simp [h]

/-- Rescaling the form by a unit `a` rescales the Casimir tensor by `a⁻¹`. -/
theorem casimirTensor_smul (B : LinearMap.BilinForm K g) (a : Kˣ) :
    casimirTensor ((a : K) • B) = ((a⁻¹ : Kˣ) : K) • casimirTensor B := by
  have hiff : Function.Bijective ((a : K) • B) ↔ Function.Bijective B := by
    have : ⇑((a : K) • B) = (fun φ : Module.Dual K g => (a : K) • φ) ∘ ⇑B := by
      ext x y; simp
    rw [this]
    have hbij : Function.Bijective (fun φ : Module.Dual K g => (a : K) • φ) :=
      ⟨fun φ ψ h => by simpa [smul_smul] using congrArg (fun χ => ((a⁻¹ : Kˣ) : K) • χ) h,
        fun φ => ⟨((a⁻¹ : Kˣ) : K) • φ, by simp [smul_smul]⟩⟩
    exact ⟨fun h => (Function.Bijective.of_comp_iff' hbij _).1 h, fun h => hbij.comp h⟩
  by_cases hB : Function.Bijective B
  · symm
    apply eq_casimirTensor_of_contract_fst _ (hiff.2 hB)
    intro z
    have h := contract_fst_casimirTensor B hB z
    have hz : ((a : K) • B).flip z = (a : K) • B.flip z := by ext y; simp
    rw [hz, LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul, h,
      smul_smul, Units.mul_inv, one_smul]
  · rw [casimirTensor_of_not_bijective B hB,
      casimirTensor_of_not_bijective _ (fun h => hB (hiff.1 h)), smul_zero]

end General

section Field

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g] [FiniteDimensional K g]

/-- Over a field the perfect forms on a finite-dimensional space are the nondegenerate ones. -/
theorem bijective_iff_nondegenerate (B : LinearMap.BilinForm K g) :
    Function.Bijective B ↔ B.Nondegenerate := by
  constructor
  · intro hB
    have hl : B.SeparatingLeft := by
      intro x hx
      apply hB.1
      ext y
      simpa using hx y
    have hr : B.SeparatingRight := by
      intro y hy
      apply (bijective_flip B hB).1
      ext x
      simpa using hy x
    exact ⟨hl, hr⟩
  · intro hB
    exact (B.toDual hB).bijective

/-- The source's tensor: for a nondegenerate form on a finite-dimensional vector space and a
basis `e`, with `e'` Mathlib's `B`-dual basis, the Casimir tensor is `∑ i, e' i ⊗ e i`; the
basis `e` is in turn the dual basis of `e'` in the sense `B (e' i) (e j) = δ i j`. -/
theorem casimirTensor_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K g) (hB : B.Nondegenerate) (b : Basis ι K g) :
    casimirTensor B = ∑ i, B.dualBasis hB b i ⊗ₜ[K] b i :=
  casimirTensor_eq_sum B (B.dualBasis hB b) b fun i j => by
    rw [LinearMap.BilinForm.apply_dualBasis_left]
    simp [eq_comm]

/-- A degenerate form has Casimir tensor `0`. -/
theorem casimirTensor_of_not_nondegenerate (B : LinearMap.BilinForm K g)
    (hB : ¬ B.Nondegenerate) : casimirTensor B = 0 :=
  casimirTensor_of_not_bijective B fun h => hB ((bijective_iff_nondegenerate B).1 h)

end Field

section Invariance

variable {K g : Type*} [CommRing K] [LieRing g] [LieAlgebra K g] [Module.Finite K g]
  [Module.Projective K g]

/-- For an invariant form the Casimir tensor is ad-invariant:
`∑ i, ⁅x, e i⁆ ⊗ e' i + e i ⊗ ⁅x, e' i⁆ = 0`. -/
theorem lie_casimirTensor (B : LinearMap.BilinForm K g) (hinv : B.lieInvariant g) (x : g) :
    ⁅x, casimirTensor B⁆ = 0 := by
  by_cases hB : Function.Bijective B
  · apply tensor_ext_of_contract_fst B hB
    intro z
    -- contracting `⁅x, s⁆` with `B · z` gives `⁅x, contraction of s⁆` plus the contraction of
    -- `s` with `B · ⁅x, z⁆`
    have key : ∀ s : g ⊗[K] g,
        TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) ⁅x, s⁆) =
          ⁅x, TensorProduct.lid K g (LinearMap.rTensor g (B.flip z) s)⁆ -
            TensorProduct.lid K g (LinearMap.rTensor g (B.flip ⁅x, z⁆) s) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        have h1 : B ⁅x, a⁆ z = - B a ⁅x, z⁆ := hinv x a z
        simp [TensorProduct.LieModule.lie_tmul_right, h1]
        abel
      | add a b ha hb => simp only [lie_add, map_add, ha, hb]; abel
    rw [key, contract_fst_casimirTensor B hB, contract_fst_casimirTensor B hB, sub_self,
      map_zero, map_zero]
  · rw [casimirTensor_of_not_bijective B hB, lie_zero]

/-- For a symmetric invariant form the Casimir tensor lies in `(S² g)^g`. -/
theorem isSymmInvariantTensor_casimirTensor (B : LinearMap.BilinForm K g) (hs : B.IsSymm)
    (hinv : B.lieInvariant g) : IsSymmInvariantTensor K (casimirTensor B) :=
  ⟨comm_casimirTensor B hs, lie_casimirTensor B hinv⟩

end Invariance

section Line

variable (K : Type*) [CommRing K]

/-- The form `a x y` on the line `K`. -/
def lineForm (a : K) : LinearMap.BilinForm K K := a • LinearMap.mul K K

theorem lineForm_apply (a x y : K) : lineForm K a x y = a * (x * y) := rfl

/-- On a line with the form `a x y`, `a` a unit, the Casimir tensor is `a⁻¹ • (1 ⊗ 1)`. -/
theorem casimirTensor_lineForm (a : Kˣ) :
    casimirTensor (lineForm K (a : K)) = ((a⁻¹ : Kˣ) : K) • ((1 : K) ⊗ₜ[K] (1 : K)) := by
  have h := casimirTensor_eq_sum (lineForm K (a : K)) (Basis.singleton Unit K)
    (fun _ => ((a⁻¹ : Kˣ) : K)) (fun i j => by simp [lineForm_apply])
  rw [h]
  simp only [Finset.univ_unique, Basis.singleton_apply, Finset.sum_singleton]
  rw [← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

/-- Over `ℤ` the form `2 x y` is nondegenerate but is not a perfect pairing, and its Casimir
tensor is the default value `0`; over `ℚ` the same form has Casimir tensor `(1/2) • (1 ⊗ 1)`. -/
theorem casimirTensor_lineForm_int_two : casimirTensor (lineForm ℤ 2) = 0 := by
  apply casimirTensor_of_not_bijective
  intro h
  obtain ⟨x, hx⟩ := h.2 (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have h1 := congrArg (fun φ : ℤ →ₗ[ℤ] ℤ => φ 1) hx
  simp only [lineForm_apply, LinearMap.id_apply, mul_one] at h1
  omega

theorem casimirTensor_lineForm_rat_two :
    casimirTensor (lineForm ℚ 2) = (2⁻¹ : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
  have h := casimirTensor_lineForm ℚ (Units.mk0 (2 : ℚ) two_ne_zero)
  simpa using h

theorem casimirTensor_lineForm_rat_two_ne_zero : casimirTensor (lineForm ℚ 2) ≠ 0 := by
  intro h
  have h2 := contract_fst_casimirTensor (lineForm ℚ 2)
    (bijective_of_dual_family (lineForm ℚ 2) (Basis.singleton Unit ℚ) (fun _ => (2⁻¹ : ℚ))
      (fun i j => by simp [lineForm_apply])) 1
  rw [h] at h2
  simp at h2

end Line

section Matrices

variable (n K : Type*) [Fintype n] [DecidableEq n] [CommRing K]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- The trace form `⟨x, y⟩ = Tr (x y)` on `n × n` matrices. -/
def matrixTraceForm : LinearMap.BilinForm K (Matrix n n K) :=
  (LinearMap.mul K (Matrix n n K)).compr₂ (Matrix.traceLinearMap n K K)

theorem matrixTraceForm_apply (x y : Matrix n n K) :
    matrixTraceForm n K x y = Matrix.trace (x * y) := rfl

theorem matrixTraceForm_single_right (x : Matrix n n K) (i j : n) :
    matrixTraceForm n K x (Matrix.single i j 1) = x j i := by
  simp [matrixTraceForm_apply, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem matrixTraceForm_isSymm : (matrixTraceForm n K).IsSymm :=
  ⟨fun x y => by simp [matrixTraceForm_apply, Matrix.trace_mul_comm x y]⟩

/-- The trace form on `gl_n` is invariant. -/
theorem matrixTraceForm_lieInvariant : (matrixTraceForm n K).lieInvariant (Matrix n n K) := by
  intro x y z
  simp only [matrixTraceForm_apply, Ring.lie_def]
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub,
    Matrix.trace_mul_cycle x y z, Matrix.trace_mul_cycle z x y,
    Matrix.mul_assoc y z x, Matrix.mul_assoc y x z]

/-- For `gl_n` with the trace form the Casimir tensor is `∑ i j, E i j ⊗ E j i`. -/
theorem casimirTensor_matrixTraceForm :
    casimirTensor (matrixTraceForm n K) =
      ∑ i, ∑ j, Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K) := by
  rw [casimirTensor_eq_sum (matrixTraceForm n K) (Matrix.stdBasis K n n)
    (fun p => Matrix.single p.2 p.1 1)
    (fun p q => by
      rw [matrixTraceForm_single_right, Matrix.stdBasis_eq_single, Matrix.single_apply]
      simp only [Prod.ext_iff]),
    Fintype.sum_prod_type]
  simp [Matrix.stdBasis_eq_single]

/-- The trace form on `gl_n` is a perfect pairing over every commutative ring. -/
theorem matrixTraceForm_bijective : Function.Bijective (matrixTraceForm n K) :=
  bijective_of_dual_family (matrixTraceForm n K) (Matrix.stdBasis K n n)
    (fun p => Matrix.single p.2 p.1 1)
    (fun p q => by
      rw [matrixTraceForm_single_right, Matrix.stdBasis_eq_single, Matrix.single_apply]
      simp only [Prod.ext_iff])

/-- The tensor `∑ i j, E i j ⊗ E j i` of `gl_n` is symmetric and ad-invariant. -/
theorem isSymmInvariantTensor_sum_single :
    IsSymmInvariantTensor K
      (∑ i : n, ∑ j : n, Matrix.single i j (1 : K) ⊗ₜ[K] Matrix.single j i (1 : K)) := by
  rw [← casimirTensor_matrixTraceForm]
  exact isSymmInvariantTensor_casimirTensor (matrixTraceForm n K) (matrixTraceForm_isSymm n K)
    (matrixTraceForm_lieInvariant n K)

end Matrices

section Sl2

variable (K : Type*) [Field K]

/-- The trace form `⟨x, y⟩ = Tr (x y)` on `sl₂`. -/
def sl2TraceForm : LinearMap.BilinForm K (SpecialLinear.sl (Fin 2) K) :=
  LinearMap.mk₂ K (fun x y => Matrix.trace (x.val * y.val))
    (fun x y z => by simp [add_mul]) (fun c x y => by simp)
    (fun x y z => by simp [mul_add]) (fun c x y => by simp)

/-- The raising element `e = E₁₂` of `sl₂`. -/
def sl2E : SpecialLinear.sl (Fin 2) K := SpecialLinear.single 0 1 (by decide) 1

/-- The lowering element `f = E₂₁` of `sl₂`. -/
def sl2F : SpecialLinear.sl (Fin 2) K := SpecialLinear.single 1 0 (by decide) 1

/-- The Cartan element `h = E₁₁ - E₂₂` of `sl₂`. -/
def sl2H : SpecialLinear.sl (Fin 2) K := SpecialLinear.singleSubSingle 0 1 1

theorem sl2TraceForm_E (z : SpecialLinear.sl (Fin 2) K) :
    sl2TraceForm K z (sl2E K) = z.val 1 0 := by
  simp [sl2TraceForm, sl2E, SpecialLinear.val_single, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem sl2TraceForm_F (z : SpecialLinear.sl (Fin 2) K) :
    sl2TraceForm K z (sl2F K) = z.val 0 1 := by
  simp [sl2TraceForm, sl2F, SpecialLinear.val_single, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]

theorem sl2_val_one_one (z : SpecialLinear.sl (Fin 2) K) : z.val 1 1 = - z.val 0 0 := by
  have h : Matrix.trace z.val = 0 := by
    have := z.property
    simpa [SpecialLinear.sl] using this
  rw [Matrix.trace, Fin.sum_univ_two] at h
  simp only [Matrix.diag_apply] at h
  exact eq_neg_of_add_eq_zero_right h

theorem sl2TraceForm_H (z : SpecialLinear.sl (Fin 2) K) :
    sl2TraceForm K z (sl2H K) = 2 * z.val 0 0 := by
  have h := sl2_val_one_one K z
  simp [sl2TraceForm, sl2H, SpecialLinear.val_singleSubSingle, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, h]
  ring

theorem sl2_decomp (z : SpecialLinear.sl (Fin 2) K) :
    z = z.val 1 0 • sl2F K + z.val 0 1 • sl2E K + z.val 0 0 • sl2H K := by
  have h := sl2_val_one_one K z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2E, sl2F, sl2H, SpecialLinear.val_single, SpecialLinear.val_singleSubSingle, h]

theorem sl2_lie_E_F : ⁅sl2E K, sl2F K⁆ = sl2H K := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2E, sl2F, sl2H, Ring.lie_def, SpecialLinear.val_single,
      SpecialLinear.val_singleSubSingle]

theorem sl2TraceForm_isSymm : (sl2TraceForm K).IsSymm :=
  ⟨fun x y => by simp [sl2TraceForm, Matrix.trace_mul_comm x.val y.val]⟩

theorem sl2TraceForm_lieInvariant :
    (sl2TraceForm K).lieInvariant (SpecialLinear.sl (Fin 2) K) := by
  intro x y z
  simp only [sl2TraceForm, LinearMap.mk₂_apply, SpecialLinear.sl_bracket]
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, neg_sub,
    Matrix.trace_mul_cycle x.val y.val z.val, Matrix.trace_mul_cycle z.val x.val y.val,
    Matrix.mul_assoc y.val z.val x.val, Matrix.mul_assoc y.val x.val z.val]

variable [CharZero K]

theorem sl2TraceForm_nondegenerate : (sl2TraceForm K).Nondegenerate := by
  have hl : (sl2TraceForm K).SeparatingLeft := by
    intro z hz
    have he := hz (sl2E K)
    have hf := hz (sl2F K)
    have hh := hz (sl2H K)
    rw [sl2TraceForm_E] at he
    rw [sl2TraceForm_F] at hf
    rw [sl2TraceForm_H] at hh
    have h0 : z.val 0 0 = 0 := by simpa using hh
    rw [sl2_decomp K z, he, hf, h0]
    simp
  refine ⟨hl, ?_⟩
  intro y hy
  apply hl
  intro x
  rw [(sl2TraceForm_isSymm K).eq]
  simpa using hy x

/-- For `sl₂` with the trace form the Casimir tensor is `e ⊗ f + f ⊗ e + (1/2) h ⊗ h`. -/
theorem casimirTensor_sl2TraceForm :
    casimirTensor (sl2TraceForm K) =
      sl2E K ⊗ₜ[K] sl2F K + sl2F K ⊗ₜ[K] sl2E K + (2 : K)⁻¹ • (sl2H K ⊗ₜ[K] sl2H K) := by
  symm
  apply eq_casimirTensor_of_contract_fst _
    ((bijective_iff_nondegenerate _).2 (sl2TraceForm_nondegenerate K))
  intro z
  have hE : (sl2TraceForm K).flip z (sl2E K) = z.val 1 0 := by
    rw [LinearMap.BilinForm.flip_apply, ← (sl2TraceForm_isSymm K).eq]
    simpa using sl2TraceForm_E K z
  have hF : (sl2TraceForm K).flip z (sl2F K) = z.val 0 1 := by
    rw [LinearMap.BilinForm.flip_apply, ← (sl2TraceForm_isSymm K).eq]
    simpa using sl2TraceForm_F K z
  have hH : (sl2TraceForm K).flip z (sl2H K) = 2 * z.val 0 0 := by
    rw [LinearMap.BilinForm.flip_apply, ← (sl2TraceForm_isSymm K).eq]
    simpa using sl2TraceForm_H K z
  simp only [map_add, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hE, hF, hH]
  conv_rhs => rw [sl2_decomp K z]
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ (two_ne_zero' K), one_mul]

/-- The Casimir tensor of `sl₂` is ad-invariant. -/
theorem lie_casimirTensor_sl2 (x : SpecialLinear.sl (Fin 2) K) :
    ⁅x, sl2E K ⊗ₜ[K] sl2F K + sl2F K ⊗ₜ[K] sl2E K + (2 : K)⁻¹ • (sl2H K ⊗ₜ[K] sl2H K)⁆ = 0 := by
  rw [← casimirTensor_sl2TraceForm]
  exact lie_casimirTensor _ (sl2TraceForm_lieInvariant K) x

/-- Without its Cartan term the tensor is no longer ad-invariant:
`⁅e, e ⊗ f + f ⊗ e⁆ = e ⊗ h + h ⊗ e ≠ 0`. -/
theorem lie_sl2E_tmul_add_tmul_ne_zero :
    ⁅sl2E K, sl2E K ⊗ₜ[K] sl2F K + sl2F K ⊗ₜ[K] sl2E K⁆ ≠ 0 := by
  intro h
  have h2 := congrArg (fun s => sl2TraceForm K (sl2H K)
    (TensorProduct.lid K _ (LinearMap.rTensor _ (sl2TraceForm K (sl2F K)) s))) h
  simp only [lie_add, TensorProduct.LieModule.lie_tmul_right, lie_self, sl2_lie_E_F,
    TensorProduct.zero_tmul, zero_add, map_add, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, map_smul, map_zero, sl2TraceForm_E, sl2TraceForm_H] at h2
  simp [sl2F, sl2H, SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] at h2

end Sl2

end LieAlgebra
