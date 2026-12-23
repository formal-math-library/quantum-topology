import Canon.Algebra.Superalgebra.SuperAlgebra
import Canon.LinearAlgebra.CliffordAlgebra.Lorentz
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod

open CliffordAlgebra
open scoped TensorProduct Quaternion
noncomputable section

namespace CliffordAlgebra

def signedForm (s : ℤ) : QuadraticForm ℝ (Fin s.natAbs → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ => (s.sign : ℝ)

end CliffordAlgebra

namespace TenfoldWay

abbrev SignProductSU2 {A : Type*} [Ring A] (H : Subgroup Aˣ) : Type _ :=
  (H × unitary ℍ[ℝ]) ⧸ Subgroup.normalClosure
    {x : H × unitary ℍ[ℝ] | ((x.1 : Aˣ) : A) = -1 ∧ (x.2 : ℍ[ℝ]) = -1}

abbrev GZero (n : ℕ) : Type :=
  SignProductSU2
    (spinGroup.toUnits (Q := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ))).range

abbrev GMinus (n : ℕ) : Type :=
  SignProductSU2 (Lorentz.pinMinusGroup n)

abbrev GPlus (n : ℕ) : Type :=
  SignProductSU2 (Lorentz.pinPlusGroup n)

inductive SymmetryType
  | real (s : ZMod 8)
  | complex (s : ZMod 2)
  deriving DecidableEq

def realRep (s : ZMod 8) : ℤ :=
  if s.val ≤ 4 then s.val else (s.val : ℤ) - 8

/-- The real super division algebra `D(s)` of a real symmetry class of type `s` modulo `8`, by
the table of its values: for the representatives `s = 0, -1, -2, -3, 4, 3, 2, 1` it is `ℝ`,
`Cliff_{-1}`, `Cliff_{-2}`, `Cliff_{-3}`, the quaternions with everything even, `Cliff_{+3}`,
`Cliff_{+2}`, `Cliff_{+1}`. Here `Cliff_s` is the real Clifford algebra on `|s|` generators, each
of square `+1` for `s > 0` and of square `-1` for `s < 0`, graded by its even and odd parts.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
Convention: this is the real case of D(s), for the type s modulo 8 of a real symmetry group, given by the table of its values; the complex case, for the type s modulo 2 of a complex symmetry group, is TenfoldWay.ComplexDivisionAlgebra. -/
def divisionAlgebra (s : ZMod 8) : SuperAlgebra ℝ :=
  if s = 4 then { carrier := ℍ[ℝ], grading := pureEvenGrading ℝ ℍ[ℝ] }
  else { carrier := CliffordAlgebra (signedForm (realRep s)), grading := evenOdd _ }

/-- The complex super division algebra `D(s)` of a complex symmetry class of type `s` modulo `2`:
the complex Clifford algebra on `s` generators of square `-1`, graded by its even and odd parts.
So `D(0) = ℂ` and `D(1) = Cliff^ℂ_{-1}`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
Convention: this is the complex case of D(s), for the type s modulo 2 of a complex symmetry group; the real case, for the type s modulo 8 of a real symmetry group, is TenfoldWay.divisionAlgebra. -/
def ComplexDivisionAlgebra (s : ZMod 2) : SuperAlgebra ℂ where
  carrier := CliffordAlgebra (QuadraticMap.weightedSumSquares ℂ fun _ : Fin s.val => (-1 : ℂ))
  grading := evenOdd _

section TensorGrading

variable {R ι A B : Type*} [CommRing ι] [DecidableEq ι] [Module ι (Additive ℤˣ)]
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  (𝒜 : ι → Submodule R A) (ℬ : ι → Submodule R B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

def tensorGrading (i : ι) : Submodule R (𝒜 ᵍ⊗[R] ℬ) :=
  ⨆ j, LinearMap.range ((GradedTensorProduct.of R 𝒜 ℬ).toLinearMap ∘ₗ
    TensorProduct.map (𝒜 j).subtype (ℬ (i - j)).subtype)

variable {𝒜 ℬ}

private theorem tmul_mem_tensorGrading {i j : ι} {a : A} {b : B} (ha : a ∈ 𝒜 j)
    (hb : b ∈ ℬ (i - j)) : a ᵍ⊗ₜ[R] b ∈ tensorGrading 𝒜 ℬ i :=
  Submodule.mem_iSup_of_mem j ⟨⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩, rfl⟩

private theorem tensorGrading_le {i : ι} {p : Submodule R (𝒜 ᵍ⊗[R] ℬ)}
    (h : ∀ j (a : A) (b : B), a ∈ 𝒜 j → b ∈ ℬ (i - j) → a ᵍ⊗ₜ[R] b ∈ p) :
    tensorGrading 𝒜 ℬ i ≤ p := by
  refine iSup_le fun j => ?_
  rintro _ ⟨t, rfl⟩
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul a b => exact h j a b a.2 b.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

private theorem GradedTensorProduct.induction_on' {P : 𝒜 ᵍ⊗[R] ℬ → Prop} (x : 𝒜 ᵍ⊗[R] ℬ) (h0 : P 0)
    (ht : ∀ a b, P (a ᵍ⊗ₜ[R] b)) (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of R 𝒜 ℬ).surjective x
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact h0
  | tmul a b => exact ht a b
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy

private theorem tmul_mul_tmul_mem_tensorGrading {i k j j' : ι} {a₁ a₂ : A} {b₁ b₂ : B}
    (ha₁ : a₁ ∈ 𝒜 j) (hb₁ : b₁ ∈ ℬ (i - j)) (ha₂ : a₂ ∈ 𝒜 j') (hb₂ : b₂ ∈ ℬ (k - j')) :
    (a₁ ᵍ⊗ₜ[R] b₁ * a₂ ᵍ⊗ₜ[R] b₂ : 𝒜 ᵍ⊗[R] ℬ) ∈ tensorGrading 𝒜 ℬ (i + k) := by
  show (a₁ ᵍ⊗ₜ[R] ((⟨b₁, hb₁⟩ : ℬ (i - j)) : B) * ((⟨a₂, ha₂⟩ : 𝒜 j') : A) ᵍ⊗ₜ[R] b₂ :
    𝒜 ᵍ⊗[R] ℬ) ∈ tensorGrading 𝒜 ℬ (i + k)
  rw [GradedTensorProduct.tmul_coe_mul_coe_tmul 𝒜 ℬ, Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ (tmul_mem_tensorGrading (j := j + j')
    (SetLike.GradedMul.mul_mem ha₁ ha₂) ?_)
  have : i + k - (j + j') = i - j + (k - j') := by ring
  rw [this]
  exact SetLike.GradedMul.mul_mem hb₁ hb₂

variable (𝒜 ℬ)

instance : SetLike.GradedMonoid (tensorGrading 𝒜 ℬ) where
  one_mem := tmul_mem_tensorGrading (j := 0) SetLike.GradedOne.one_mem
    (by rw [sub_zero]; exact SetLike.GradedOne.one_mem)
  mul_mem i k x y hx hy := by
    have h₁ : tensorGrading 𝒜 ℬ i ≤
        (tensorGrading 𝒜 ℬ (i + k)).comap (LinearMap.mulRight R y) :=
      tensorGrading_le fun j a₁ b₁ ha₁ hb₁ => by
        have h₂ : tensorGrading 𝒜 ℬ k ≤
            (tensorGrading 𝒜 ℬ (i + k)).comap (LinearMap.mulLeft R (a₁ ᵍ⊗ₜ[R] b₁)) :=
          tensorGrading_le fun j' a₂ b₂ ha₂ hb₂ => by
            rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
            exact tmul_mul_tmul_mem_tensorGrading ha₁ hb₁ ha₂ hb₂
        have h₃ := h₂ hy
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at h₃
        rw [Submodule.mem_comap, LinearMap.mulRight_apply]
        exact h₃
    have h₄ := h₁ hx
    rwa [Submodule.mem_comap, LinearMap.mulRight_apply] at h₄

variable [Fintype ι]

def tensorGradingProj (i : ι) : 𝒜 ᵍ⊗[R] ℬ →ₗ[R] 𝒜 ᵍ⊗[R] ℬ :=
  ∑ j, (GradedTensorProduct.of R 𝒜 ℬ).toLinearMap ∘ₗ
    TensorProduct.map (GradedAlgebra.proj 𝒜 j) (GradedAlgebra.proj ℬ (i - j)) ∘ₗ
      (GradedTensorProduct.of R 𝒜 ℬ).symm.toLinearMap

private theorem tensorGradingProj_tmul (i : ι) (a : A) (b : B) :
    tensorGradingProj 𝒜 ℬ i (a ᵍ⊗ₜ[R] b) =
      ∑ j, GradedAlgebra.proj 𝒜 j a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ (i - j) b := by
  simp only [tensorGradingProj, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, GradedTensorProduct.of_symm_of, TensorProduct.map_tmul]

private theorem tensorGradingProj_mem (i : ι) (x : 𝒜 ᵍ⊗[R] ℬ) :
    tensorGradingProj 𝒜 ℬ i x ∈ tensorGrading 𝒜 ℬ i := by
  induction x using GradedTensorProduct.induction_on' with
  | h0 => rw [map_zero]; exact Submodule.zero_mem _
  | ht a b =>
    exact (tensorGradingProj_tmul 𝒜 ℬ i a b).symm ▸ Submodule.sum_mem _ fun j _ =>
      tmul_mem_tensorGrading (SetLike.coe_mem _) (SetLike.coe_mem _)
  | ha x y hx hy => rw [map_add]; exact add_mem hx hy

omit [Module ι (Additive ℤˣ)] in
private theorem sum_proj_eq_self (b : B) : ∑ i, GradedAlgebra.proj ℬ i b = b := by
  conv_rhs => rw [← (DirectSum.decompose ℬ).symm_apply_apply b,
    ← DirectSum.sum_univ_of (DirectSum.decompose ℬ b)]
  rw [DirectSum.decompose_symm_sum]
  simp only [DirectSum.decompose_symm_of, GradedAlgebra.proj_apply]

private theorem sum_tensorGradingProj (x : 𝒜 ᵍ⊗[R] ℬ) : ∑ i, tensorGradingProj 𝒜 ℬ i x = x := by
  induction x using GradedTensorProduct.induction_on' with
  | h0 => simp only [map_zero, Finset.sum_const_zero]
  | ht a b =>
    simp only [tensorGradingProj_tmul]
    rw [Finset.sum_comm]
    have h : ∀ j, ∑ i, (GradedAlgebra.proj 𝒜 j a ᵍ⊗ₜ[R] GradedAlgebra.proj ℬ (i - j) b :
        𝒜 ᵍ⊗[R] ℬ) = GradedAlgebra.proj 𝒜 j a ᵍ⊗ₜ[R] b := by
      intro j
      simp only [GradedTensorProduct.tmul, ← map_sum, ← TensorProduct.tmul_sum]
      congr 2
      exact (Fintype.sum_equiv (Equiv.subRight j) _ (fun k => GradedAlgebra.proj ℬ k b)
        fun i => rfl).trans (sum_proj_eq_self ℬ b)
    simp only [h, GradedTensorProduct.tmul, ← map_sum, ← TensorProduct.sum_tmul,
      sum_proj_eq_self]
  | ha x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]

omit [Module ι (Additive ℤˣ)] [Fintype ι] in
private theorem proj_eq_ite_of_mem {C : Type*} [Ring C] [Algebra R C] (𝒞 : ι → Submodule R C)
    [GradedAlgebra 𝒞] {j k : ι} {c : C} (hc : c ∈ 𝒞 j) :
    GradedAlgebra.proj 𝒞 k c = if k = j then c else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same 𝒞 hc
  · exact DirectSum.decompose_of_mem_ne 𝒞 hc (Ne.symm h)

private theorem tensorGradingProj_of_mem {i k : ι} {x : 𝒜 ᵍ⊗[R] ℬ} (hx : x ∈ tensorGrading 𝒜 ℬ i) :
    tensorGradingProj 𝒜 ℬ k x = if k = i then x else 0 := by
  have key := tensorGrading_le (p := LinearMap.ker (tensorGradingProj 𝒜 ℬ k -
      if k = i then LinearMap.id else 0)) (fun j a b ha hb => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, tensorGradingProj_tmul,
      Finset.sum_eq_single j (fun j' _ hj' => by
        rw [proj_eq_ite_of_mem 𝒜 ha, if_neg hj', GradedTensorProduct.tmul,
          TensorProduct.zero_tmul, map_zero]) (by simp only [Finset.mem_univ,
            not_true_eq_false, IsEmpty.forall_iff]),
      proj_eq_ite_of_mem 𝒜 ha, if_pos rfl, proj_eq_ite_of_mem ℬ hb]
    by_cases h : k = i
    · subst h; simp only [↓reduceIte, LinearMap.id_apply]
    · rw [if_neg (fun h' => h (by simpa only [sub_left_inj] using h')), if_neg h,
        GradedTensorProduct.tmul, TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]) hx
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at key
  rw [key]
  split_ifs <;> rfl

instance : GradedAlgebra (tensorGrading 𝒜 ℬ) :=
  { (inferInstance : SetLike.GradedMonoid (tensorGrading 𝒜 ℬ)),
    DirectSum.Decomposition.ofLinearMap _
      (∑ i, DirectSum.lof R ι (fun i => tensorGrading 𝒜 ℬ i) i ∘ₗ
        LinearMap.codRestrict _ (tensorGradingProj 𝒜 ℬ i) (tensorGradingProj_mem 𝒜 ℬ i))
      (LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.codRestrict_apply, LinearMap.id_apply]
        exact sum_tensorGradingProj 𝒜 ℬ x)
      (DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, DirectSum.lof_eq_of,
          DirectSum.coeLinearMap_of, LinearMap.id_apply]
        rw [Finset.sum_eq_single i (fun k _ hk => by
          convert map_zero (DirectSum.of (fun i => tensorGrading 𝒜 ℬ i) k)
          exact Subtype.ext (by
            rw [LinearMap.codRestrict_apply, tensorGradingProj_of_mem 𝒜 ℬ x.2, if_neg hk]; rfl))
          (by simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff])]
        congr 1
        exact Subtype.ext (by
          rw [LinearMap.codRestrict_apply, tensorGradingProj_of_mem 𝒜 ℬ x.2, if_pos rfl])) with }

end TensorGrading

abbrev EuclideanAlgebra (n : ℕ) (s : ZMod 8) : Type :=
  evenOdd (signedForm n) ᵍ⊗[ℝ] (divisionAlgebra s).grading

def euclideanSuperAlgebra (n : ℕ) (s : ZMod 8) : SuperAlgebra ℝ where
  carrier := EuclideanAlgebra n s
  grading := tensorGrading _ _

def pqForm (p q : ℕ) : QuadraticForm ℝ (Fin (p + q) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun i => if (i : ℕ) < p then (1 : ℝ) else -1

abbrev LorentzAlgebra (d : ℕ) (s : ZMod 8) : Type :=
  evenOdd (pqForm d 1) ᵍ⊗[ℝ] (divisionAlgebra s).grading

def lorentzSuperAlgebra (d : ℕ) (s : ZMod 8) : SuperAlgebra ℝ where
  carrier := LorentzAlgebra d s
  grading := tensorGrading _ _

def lorentzEvenPart (d : ℕ) (s : ZMod 8) : Subalgebra ℝ (LorentzAlgebra d s) :=
  SetLike.GradeZero.subalgebra (tensorGrading (evenOdd (pqForm d 1)) (divisionAlgebra s).grading)

def lorentzEmbedding (d : ℕ) : spinGroup (pqForm d 1) →* (LorentzAlgebra d 0)ˣ :=
  (Units.map (GradedTensorProduct.includeLeft (evenOdd (pqForm d 1))
    (divisionAlgebra 0).grading).toMonoidHom).comp spinGroup.toUnits

end TenfoldWay
