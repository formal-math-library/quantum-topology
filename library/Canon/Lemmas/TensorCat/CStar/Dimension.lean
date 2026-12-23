import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.SquaredNorm.Main
import Canon.Lemmas.TensorCat.CStar.DaggerPairing
import Canon.Lemmas.TensorCat.CStar.Decomposition
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.PositiveSpherical

/-!
# C*-fusion categories: the norms of the duality morphisms are the Frobenius–Perron dimensions

Let `C` be a unitary fusion category in the sense of C*-categories. An exact pairing of `X` with
`Y`, with coevaluation `η : 𝟙 ⟶ X ⊗ Y` and evaluation `ε : Y ⊗ X ⟶ 𝟙`, has a dagger
(`TensorCat.daggerExactPairing`): the exact pairing of `Y` with `X` with coevaluation `ε†` and
evaluation `η†`. So `Y` is a two-sided dual of `X`, and the right and the left trace of the identity
of `X` are the scalars of `η ≫ η†` and of `ε† ≫ ε`.

Suppose that for every class `i` of simple objects the chosen object has an exact pairing for
which these two scalars are one real number `d i`. Then `d` is the Frobenius–Perron dimension.
The product `d i * d j` is the sum of the `d l` with the traces of the double mate on the
morphisms from the simple objects to the tensor product as coefficients
(`SquaredNorm.IsNormalizedFrame.mul_eq_sum_tau`); the double mate is an involution, and for
dagger pairings and an orthonormal decomposition its matrix is a Gram matrix, divided by `d l`.
A positive semidefinite involution is the identity, so the coefficients are the fusion
multiplicities, and a positive function on the simple objects that is multiplicative for the
fusion rules is the Frobenius–Perron dimension.

## Main results

* `TensorCat.dagger_tensor_coevaluation`: the dagger of the coevaluation of a tensor product of
  exact pairings.
* `TensorCat.exists_decomp_dagger`: every object has an orthonormal decomposition into the
  chosen simple objects.
* `TensorCat.FPdim_out_eq_of_exactPairing`: normalised dagger pairings of the simple objects
  have the Frobenius–Perron dimensions as squared norms.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder Matrix

namespace TensorCat

open DaggerCategory

/-- A complex square matrix `M` with `M * M = 1` whose Hermitian form has non-negative real part
is the identity. -/
theorem eq_one_of_mul_self_eq_one_of_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (h : M * M = 1) (hpos : ∀ y : n → ℂ, 0 ≤ (star y ⬝ᵥ M *ᵥ y).re) :
    M = 1 := by
  have key : ∀ x : n → ℂ, M *ᵥ x = x := by
    intro x
    have h1 : M *ᵥ (M *ᵥ x - x) = -(M *ᵥ x - x) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, neg_sub]
    have h2 := hpos (M *ᵥ x - x)
    rw [h1, dotProduct_neg, Complex.neg_re] at h2
    have h3 : (star (M *ᵥ x - x) ⬝ᵥ (M *ᵥ x - x)).re =
        ∑ a, Complex.normSq ((M *ᵥ x - x) a) := by
      rw [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    have h4 : ∑ a, Complex.normSq ((M *ᵥ x - x) a) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have h5 : M *ᵥ x - x = 0 := funext fun a => Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp h4 a
        (Finset.mem_univ a))
    exact sub_eq_zero.mp h5
  ext a c
  have h6 := congrFun (key (Pi.single c 1)) a
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at h6
  rw [Matrix.one_apply, h6]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

section Unitary

variable [IsUnitaryFusion C]

/-- The dagger of the coevaluation of a tensor product of exact pairings. -/
theorem dagger_tensor_coevaluation {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    dagger (η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) =
      𝟙 _ ⊗≫ X₁ ◁ (dagger (η_ X₂ Y₂) ▷ Y₁) ⊗≫ dagger (η_ X₁ Y₁) := by
  have h : η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) = η_ X₁ Y₁ ≫ (ρ_ X₁).inv ▷ Y₁ ≫ (X₁ ◁ η_ X₂ Y₂) ▷ Y₁ ≫
      (α_ X₁ X₂ Y₂).inv ▷ Y₁ ≫ (α_ (X₁ ⊗ X₂) Y₂ Y₁).hom := by
    rw [ExactPairing.tensor_coevaluation]
    monoidal
  rw [h, dagger_comp, dagger_comp, dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_whiskerRight,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator_inv,
    IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv]
  monoidal

end Unitary

variable [IsCStarFusion C]

/-- Every object has an orthonormal decomposition into the chosen simple objects: for each
class an orthonormal basis of the morphisms from its chosen object, the projections being the
daggers of the inclusions. -/
theorem exists_decomp_dagger [Fintype (SimpleClass C)] (V : C) :
    ∃ D : SquaredNorm.Decomp (fun i : SimpleClass C => i.out) V,
      (∀ i, D.m i = Module.finrank ℂ (i.out ⟶ V)) ∧ ∀ i a, D.π i a = dagger (D.ι i a) := by
  classical
  choose w hw₁ hw₂ _ using fun i : SimpleClass C => exists_orthonormal_hom i.out V
  obtain ⟨d⟩ := nonempty_isometricDecomposition V
  refine ⟨⟨fun i => Module.finrank ℂ (i.out ⟶ V), w, fun i a => dagger (w i a), hw₁, ?_⟩,
    fun _ => rfl, fun _ _ => rfl⟩
  refine d.hom_ext fun a => ?_
  rw [Category.comp_id, Preadditive.comp_sum,
    Finset.sum_eq_single (d.cls a) (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ _) h)]
  · rw [Preadditive.comp_sum]
    simp only [← Category.assoc]
    exact hw₂ (d.cls a) (d.v a)
  · rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne (Ne.symm hi) (d.v a ≫ dagger (w i b)),
      Limits.zero_comp]

omit [IsCStarFusion C] in
/-- The form `daggerInner` of a linear combination in its second variable. -/
theorem daggerInner_sum_smul_right {S Z : C} [Simple S] {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (u : S ⟶ Z) (v : ι → (S ⟶ Z)) :
    daggerInner u (∑ a ∈ s, c a • v a) = ∑ a ∈ s, starRingEnd ℂ (c a) * daggerInner u (v a) := by
  rw [← conj_daggerInner, daggerInner_sum_left, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [daggerInner_smul_left, map_mul, conj_daggerInner]

/-- **The norms of normalised duality morphisms are the Frobenius–Perron dimensions.** In a
unitary fusion category in the sense of C*-categories, let the chosen object of every class `i`
of simple objects have an exact pairing with an object `Y i`, with coevaluation `η` and
evaluation `ε`, such that `η ≫ η†` and `ε† ≫ ε` are the same real multiple `d i` of the
identity of the unit object. Then `d i` is the Frobenius–Perron dimension of the chosen
object. -/
theorem FPdim_out_eq_of_exactPairing (Y : SimpleClass C → C)
    (p : ∀ i : SimpleClass C, ExactPairing i.out (Y i)) (d : SimpleClass C → ℝ)
    (hη : ∀ i, (p i).coevaluation' ≫ dagger (p i).coevaluation' = (d i : ℂ) • 𝟙 (𝟙_ C))
    (hε : ∀ i, dagger (p i).evaluation' ≫ (p i).evaluation' = (d i : ℂ) • 𝟙 (𝟙_ C))
    (i : SimpleClass C) : FPdim i.out = d i := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  let X : SimpleClass C → C := fun i => i.out
  let e1 : ∀ i, ExactPairing (X i) (Y i) := p
  let e2 : ∀ i, ExactPairing (Y i) (X i) := fun i => daggerExactPairing (X i) (Y i)
  -- the numbers `d i` are positive
  have hd0 : ∀ i, (d i : ℂ) ≠ 0 := by
    intro i h0
    have hη0 : η_ (X i) (Y i) = 0 :=
      IsCStarCat.eq_zero_of_comp_dagger_self _ ((hη i).trans (by rw [h0, zero_smul]))
    have h1 := ExactPairing.evaluation_coevaluation (X i) (Y i)
    rw [hη0, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp] at h1
    have h2 : 𝟙 (X i) = (λ_ (X i)).inv ≫ ((λ_ (X i)).hom ≫ (ρ_ (X i)).inv) ≫ (ρ_ (X i)).hom := by
      simp
    rw [← h1, Limits.zero_comp, Limits.comp_zero] at h2
    exact id_nonzero (X i) h2
  have hdpos : ∀ i, 0 < d i := by
    intro i
    have h1 : (d i : ℂ) • 𝟙 (𝟙_ C) = daggerInner (η_ (X i) (Y i)) (η_ (X i) (Y i)) • 𝟙 (𝟙_ C) :=
      (hη i).symm.trans (comp_dagger_eq_daggerInner_smul _ _)
    have h2 : (0 : ℂ) ≤ (d i : ℂ) := by
      rw [smul_id_injective ℂ (id_nonzero (𝟙_ C)) h1]
      exact daggerInner_self_nonneg _
    exact lt_of_le_of_ne (Complex.zero_le_real.mp h2)
      (fun h => hd0 i (by rw [← h, Complex.ofReal_zero]))
  -- the chosen simple objects with their dagger pairings are a normalised frame
  have hsplit : ∀ Z : C, Simple Z → SquaredNorm.IsSplit ℂ Z := fun Z _ => isSplit_of_simple ℂ Z
  have hframe : SquaredNorm.IsFrame ℂ X :=
    ⟨fun i => hsplit (X i) inferInstance, fun i j hij f => SimpleClass.hom_out_eq_zero_of_ne hij f⟩
  have hN : SquaredNorm.IsNormalizedFrame X Y (fun i => (d i : ℂ)) :=
    { frame := hframe
      splitDual := fun i => hsplit (Y i) (IsMultitensor.simple_of_exactPairing ℂ (X i) (Y i))
      splitUnit := isSplit_unit ℂ
      rightTrace_id := fun i => by
        rw [Pivotal.rightTrace, id_whiskerRight, Category.id_comp]
        exact hη i
      leftTrace_id := fun i => by
        rw [Pivotal.leftTrace, whiskerLeft_id, Category.id_comp]
        exact hε i
      ne_zero := hd0 }
  -- multiplicativity
  have hmul : ∀ x y, d x * d y = ∑ z, (fusionCoeff ℂ x.out y.out z.out : ℝ) * d z := by
    intro x y
    obtain ⟨D, hm, hπ⟩ := exists_decomp_dagger (X x ⊗ X y)
    have h := hN.mul_eq_sum_tau x y D
    have htau : ∀ l, SquaredNorm.tau (k := ℂ) Y (Y y ⊗ Y x) D l = (D.m l : ℂ) := by
      intro l
      let Θ : Matrix (Fin (D.m l)) (Fin (D.m l)) ℂ :=
        Matrix.of fun a b => SquaredNorm.theta (k := ℂ) Y (Y y ⊗ Y x) D l a b
      have hsq : Θ * Θ = 1 := by
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact SquaredNorm.theta_mul_theta Y (Y y ⊗ Y x) D hframe
          (hN.rightTrace_eq_leftTrace_tensor x y) hN.isNormalized hN.rightTrace_id_ne_zero l a c
      let u : Fin (D.m l) → (𝟙_ C ⟶ X l ⊗ (Y y ⊗ Y x)) := fun a =>
        η_ (X x ⊗ X y) (Y y ⊗ Y x) ≫ D.π l a ▷ (Y y ⊗ Y x)
      have hu : ∀ a b, Θ a b * (d l : ℂ) = daggerInner (u b) (u a) := by
        intro a b
        have h1 := SquaredNorm.rightTrace_π_ι Y (Y y ⊗ Y x) D hframe l a b
        rw [hN.rightTrace_id l, smul_smul] at h1
        have hε' : ε_ (Y y ⊗ Y x) (X x ⊗ X y) = dagger (η_ (X x ⊗ X y) (Y y ⊗ Y x)) := by
          rw [dagger_tensor_coevaluation, ExactPairing.tensor_evaluation]
          rfl
        have h2 : Pivotal.rightTrace (X x ⊗ X y) (Y y ⊗ Y x) (D.π l b ≫ D.ι l a) =
            u b ≫ dagger (u a) := by
          rw [Pivotal.rightTrace, hε']
          show _ = (η_ (X x ⊗ X y) (Y y ⊗ Y x) ≫ D.π l b ▷ (Y y ⊗ Y x)) ≫
            dagger (η_ (X x ⊗ X y) (Y y ⊗ Y x) ≫ D.π l a ▷ (Y y ⊗ Y x))
          rw [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, hπ l a, dagger_dagger,
            comp_whiskerRight, Category.assoc, Category.assoc]
        rw [h2, comp_dagger_eq_daggerInner_smul] at h1
        exact (smul_id_injective ℂ (id_nonzero (𝟙_ C)) h1).symm
      have hpos : ∀ z : Fin (D.m l) → ℂ, 0 ≤ (star z ⬝ᵥ Θ *ᵥ z).re := by
        intro z
        have h3 : (star z ⬝ᵥ Θ *ᵥ z) * (d l : ℂ) =
            daggerInner (∑ b, z b • u b) (∑ a, z a • u a) := by
          rw [daggerInner_sum_left]
          simp only [daggerInner_smul_left, daggerInner_sum_smul_right, ← hu, dotProduct,
            Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [Complex.star_def]
          ring
        have h4 := daggerInner_self_nonneg (∑ a, z a • u a)
        rw [← h3] at h4
        have h5 : 0 ≤ ((star z ⬝ᵥ Θ *ᵥ z) * (d l : ℂ)).re := (Complex.nonneg_iff.mp h4).1
        rw [Complex.re_mul_ofReal] at h5
        exact nonneg_of_mul_nonneg_left h5 (hdpos l)
      have hΘ : Θ = 1 := eq_one_of_mul_self_eq_one_of_nonneg Θ hsq hpos
      have h6 : ∀ a, SquaredNorm.theta (k := ℂ) Y (Y y ⊗ Y x) D l a a = 1 := fun a => by
        have h7 := congrFun (congrFun hΘ a) a
        rwa [Matrix.one_apply_eq] at h7
      rw [SquaredNorm.tau, Finset.sum_congr rfl fun a _ => h6 a, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h8 : ((d x * d y : ℝ) : ℂ) =
        ((∑ z, (fusionCoeff ℂ x.out y.out z.out : ℝ) * d z : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, h, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [htau l, hm l, Complex.ofReal_mul, Complex.ofReal_natCast]
      rfl
    exact Complex.ofReal_injective h8
  -- the value at the unit object
  have hunit : d (SimpleClass.unit ℂ C) = 1 := by
    have h1 := hmul (SimpleClass.unit ℂ C) (SimpleClass.unit ℂ C)
    simp only [SimpleClass.fusionCoeff_unit_left ℂ (fun Z hZ f => (hsplit Z hZ).exists_smul f)]
      at h1
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
    exact mul_right_cancel₀ (hdpos _).ne' (h1.trans (one_mul _).symm)
  exact FPdim_out_eq_of_mul_eq_sum ℂ d hdpos hunit hmul i

end TensorCat
