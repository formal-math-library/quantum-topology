import Canon.Models.KlrOneVertexValues

noncomputable section

namespace KlrOneVertexPairProj

open CategoryTheory TensorProduct QuiverHecke SimpleGraph SimpleGraph.GradedKlrModule
  KlrOneVertexZero KlrOneVertexValues

/-- `(1_∅ ⊗ 1) • m = m` on a pair module at weights `0, 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36 (`R(∅) = k`).
-/
theorem e0_tmul_one_smul (M : G₁.GradedKlrPairModule.{0} ℚ 0 0) (m : M.carrier) :
    (G₁.klrEmptyIdem ℚ ⊗ₜ[ℚ] (1 : R0) : G₁.KlrPairHull ℚ 0 0) • m = m := by
  have hu := M.unit_smul m
  rw [klrUnit_zero_eq_klrEmptyIdem] at hu
  rw [← hu, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, e0_mul_e0, one_mul]

/-- `(1 ⊗ 1_∅) • m = m` on a pair module at weights `0, 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
theorem one_tmul_e0_smul (M : G₁.GradedKlrPairModule.{0} ℚ 0 0) (m : M.carrier) :
    ((1 : R0) ⊗ₜ[ℚ] G₁.klrEmptyIdem ℚ : G₁.KlrPairHull ℚ 0 0) • m = m := by
  have hu := M.unit_smul m
  rw [klrUnit_zero_eq_klrEmptyIdem] at hu
  rw [← hu, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, e0_mul_e0, one_mul]

/-- `(a ⊗ 1) • m = aug(a) • m` on a pair module at weights `0, 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
theorem tmul_one_smul (M : G₁.GradedKlrPairModule.{0} ℚ 0 0) (a : R0) (m : M.carrier) :
    (a ⊗ₜ[ℚ] (1 : R0) : G₁.KlrPairHull ℚ 0 0) • m = G₁.klrEmptyAug ℚ a • m := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ _ a
  induction a using FreeAlgebra.induction generalizing m with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      ← Algebra.TensorProduct.algebraMap_apply, algebraMap_smul]
  | grade1 g =>
    have hg : (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ g) : R0) = Hull.gen _ _ ∅ g := rfl
    rw [hg, gen_eq_klrEmptyIdem, e0_tmul_one_smul, klrEmptyIdem, klrEmptyAug_gen, one_smul]
  | mul x y hx hy =>
    have hmul : ∀ a b : R0, ((a * b) ⊗ₜ[ℚ] (1 : R0) : G₁.KlrPairHull ℚ 0 0) =
        (a ⊗ₜ[ℚ] 1) * (b ⊗ₜ[ℚ] 1) := fun a b => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [map_mul, map_mul, hmul, mul_smul, hy, hx, mul_smul]
  | add x y hx hy => rw [map_add, add_tmul, add_smul, hx, hy, map_add, add_smul]

/-- `(1 ⊗ b) • m = aug(b) • m` on a pair module at weights `0, 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
Proposition 3.3 (proof), pdf p. 36.
-/
theorem one_tmul_smul (M : G₁.GradedKlrPairModule.{0} ℚ 0 0) (b : R0) (m : M.carrier) :
    ((1 : R0) ⊗ₜ[ℚ] b : G₁.KlrPairHull ℚ 0 0) • m = G₁.klrEmptyAug ℚ b • m := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ _ b
  induction b using FreeAlgebra.induction generalizing m with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one, tmul_smul, ← Algebra.TensorProduct.one_def,
      smul_assoc, one_smul]
  | grade1 g =>
    have hg : (RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ g) : R0) = Hull.gen _ _ ∅ g := rfl
    rw [hg, gen_eq_klrEmptyIdem, one_tmul_e0_smul, klrEmptyIdem, klrEmptyAug_gen, one_smul]
  | mul x y hx hy =>
    have hmul : ∀ a b : R0, ((1 : R0) ⊗ₜ[ℚ] (a * b) : G₁.KlrPairHull ℚ 0 0) =
        (1 ⊗ₜ[ℚ] a) * (1 ⊗ₜ[ℚ] b) := fun a b => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [map_mul, map_mul, hmul, mul_smul, hy, hx, mul_smul]
  | add x y hx hy => rw [map_add, tmul_add, add_smul, hx, hy, map_add, add_smul]

/-- `R(∅) ⊗ R(∅)`, the pair hull at weights `0, 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35 (`R(ν) ⊗ R(ν′)`).
-/
abbrev PH : Type := G₁.KlrPairHull ℚ 0 0

/-- `1 ∈ E₀`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 36.
-/
theorem one_mem_E_zero : o ∈ E.grading 0 := by
  rw [E_grading, if_pos rfl]; trivial

/-- The element `1 ⊗ 1` of `E ⊠ E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`).
-/
abbrev oo : N.carrier := o ⊗ₜ[ℚ] o

/-- `1 ⊗ 1 ∈ (E ⊠ E)_0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.
-/
theorem oo_mem : oo ∈ N.grading 0 :=
  tmul_mem_boxGrading E E (a := 0) (b := 0) (by norm_num) one_mem_E_zero one_mem_E_zero

/-- `1 ⊗ 1 ≠ 0` in `E ⊠ E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.
-/
theorem oo_ne_zero : oo ≠ 0 := by
  intro h
  have h2 : TensorProduct.lid ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = TensorProduct.lid ℚ ℚ 0 :=
    congrArg (TensorProduct.lid ℚ ℚ) h
  rw [TensorProduct.lid_tmul, LinearEquiv.map_zero, one_smul] at h2
  exact one_ne_zero h2

/-- Every `c ∈ E ⊠ E = ℚ ⊗ ℚ` is `lid(c) • (1 ⊗ 1)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.
-/
theorem eq_lid_smul (c : N.carrier) : c = TensorProduct.lid ℚ ℚ c • oo := by
  have h : ∀ x : ℚ ⊗[ℚ] ℚ, x = TensorProduct.lid ℚ ℚ x • ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
    intro x
    apply (TensorProduct.lid ℚ ℚ).injective
    rw [LinearEquiv.map_smul, TensorProduct.lid_tmul, one_smul, smul_eq_mul, mul_one]
  exact h c

/-- `lid (q • c) = q · lid c` on `E ⊠ E`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34.
-/
theorem lid_smul (q : ℚ) (c : N.carrier) :
    TensorProduct.lid ℚ ℚ (q • c) = q * TensorProduct.lid ℚ ℚ c :=
  LinearEquiv.map_smul (TensorProduct.lid ℚ ℚ) q c

/-- `E ⊠ E` lies in degree `0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.6,
Lemma 2.20, pdf p. 34 (`M ⊗ N`, total degree: the library's reading).
-/
theorem eq_zero_of_mem {f : ℤ} (hf : f ≠ 0) {n : N.carrier} (hn : n ∈ N.grading f) : n = 0 := by
  refine (boxGrading_le_eqLocus E E f LinearMap.id 0 (fun a b m n hm hn hab => ?_)) hn
  change m ⊗ₜ[ℚ] n = 0
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by omega
    rw [show E.grading b = ⊥ from if_neg hb, Submodule.mem_bot] at hn
    rw [hn, tmul_zero]
  · rw [show E.grading a = ⊥ from if_neg ha, Submodule.mem_bot] at hm
    rw [hm, zero_tmul]

/-- `E ⊠ E` is finitely generated over `R(∅) ⊗ R(∅)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem N_finite : Module.Finite (G₁.KlrPairHull ℚ 0 0) N.carrier := by
  have : Module.Finite ℚ N.carrier := inferInstanceAs (Module.Finite ℚ (ℚ ⊗[ℚ] ℚ))
  exact Module.Finite.of_restrictScalars_finite ℚ _ _

/-- `E ⊠ E` as an object of `R(∅) ⊗ R(∅)-mod`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
abbrev Npm : G₁.KlrPairMod.{0} ℚ 0 0 := ⟨N, N_finite⟩

/-- The degree-`0` component `X → X₀` of a graded pair module.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25 (graded modules).
-/
def proj0 (X : G₁.GradedKlrPairModule.{0} ℚ 0 0) : X.carrier →ₗ[ℚ] X.grading 0 :=
  DirectSum.component ℚ ℤ (fun d => X.grading d) 0 ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) X.isInternal).symm.toLinearMap

/-- `proj0` is the identity on `X₀`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25.
-/
theorem proj0_of_mem (X : G₁.GradedKlrPairModule.{0} ℚ 0 0) {m : X.carrier}
    (hm : m ∈ X.grading 0) : proj0 X m = ⟨m, hm⟩ :=
  X.isInternal.ofBijective_coeLinearMap_same ⟨m, hm⟩

/-- `proj0` vanishes on `X_d`, `d ≠ 0`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.5,
p. 25.
-/
theorem proj0_of_mem_ne (X : G₁.GradedKlrPairModule.{0} ℚ 0 0) {d : ℤ} (hd : d ≠ 0)
    {m : X.carrier} (hm : m ∈ X.grading d) : proj0 X m = 0 :=
  X.isInternal.ofBijective_coeLinearMap_of_mem_ne hd hm

/-- `algebraMap (a + b) • (1 ⊗ 1) = algebraMap a • (1 ⊗ 1) + algebraMap b • (1 ⊗ 1)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem algebraMap_add_smul_oo (a b : ℚ) :
    algebraMap ℚ PH (a + b) • oo = algebraMap ℚ PH a • oo + algebraMap ℚ PH b • oo := by
  rw [RingHom.map_add]
  exact add_smul _ _ oo

/-- `algebraMap (a b) • (1 ⊗ 1) = algebraMap a • algebraMap b • (1 ⊗ 1)`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem algebraMap_mul_smul_oo (a b : ℚ) :
    algebraMap ℚ PH (a * b) • oo = algebraMap ℚ PH a • algebraMap ℚ PH b • oo := by
  rw [RingHom.map_mul]
  exact mul_smul _ _ oo

/-- `m ↦ χ(m₀) (1 ⊗ 1)` is additive.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem toNpm_map_add (X : G₁.KlrPairMod.{0} ℚ 0 0) (χ : Module.Dual ℚ (X.obj.grading 0))
    (m m' : X.obj.carrier) :
    algebraMap ℚ PH (χ (proj0 X.obj (m + m'))) • oo =
      algebraMap ℚ PH (χ (proj0 X.obj m)) • oo + algebraMap ℚ PH (χ (proj0 X.obj m')) • oo := by
  rw [map_add, map_add]
  exact algebraMap_add_smul_oo _ _

/-- `m ↦ χ(m₀) (1 ⊗ 1)` keeps degrees (everything lands in degree `0`, `X_d` for `d ≠ 0` goes to
`0`).
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §3.1,
pdf p. 35.
-/
theorem toNpm_map_mem (X : G₁.KlrPairMod.{0} ℚ 0 0) (χ : Module.Dual ℚ (X.obj.grading 0))
    (d : ℤ) (m : X.obj.carrier) (hm : m ∈ X.obj.grading d) :
    algebraMap ℚ PH (χ (proj0 X.obj m)) • oo ∈ N.grading d := by
  rw [algebraMap_smul]
  by_cases hd : d = 0
  · subst hd
    exact Submodule.smul_mem _ _ oo_mem
  · rw [proj0_of_mem_ne X.obj hd hm, LinearMap.map_zero, zero_smul]
    exact zero_mem _

end KlrOneVertexPairProj
