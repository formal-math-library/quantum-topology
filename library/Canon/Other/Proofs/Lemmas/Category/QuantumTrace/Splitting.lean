import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualBases
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Pairing
import Mathlib.LinearAlgebra.Trace

/-!
# Quantum traces through a splitting

Along a finite splitting family whose members have chosen morphisms `φ i` to their double duals, a
quantum trace at an object is the sum of the quantum traces of the `φ i`, each weighted by the
trace of a linear map on the morphisms between the member and the object.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace Canon

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C]

section Conjugation

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C]

variable (k) in
/-- The map `h ↦ a ≫ hᘁᘁ ≫ b` on the morphisms from `X` to `Y`. -/
def doubleDualConj {X Y : C} (a : X ⟶ (Xᘁ)ᘁ) (b : (Yᘁ)ᘁ ⟶ Y) : (X ⟶ Y) →ₗ[k] (X ⟶ Y) where
  toFun h := a ≫ (hᘁ)ᘁ ≫ b
  map_add' h h' := by simp [rightAdjointMate_add]
  map_smul' c h := by simp [rightAdjointMate]

@[simp]
theorem doubleDualConj_apply {X Y : C} (a : X ⟶ (Xᘁ)ᘁ) (b : (Yᘁ)ᘁ ⟶ Y) (h : X ⟶ Y) :
    doubleDualConj k a b h = a ≫ (hᘁ)ᘁ ≫ b :=
  rfl

variable (k) in
/-- The left quantum trace as a linear map. -/
def leftQuantumTraceHom (X : C) : (X ⟶ (Xᘁ)ᘁ) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := leftQuantumTrace
  map_add' := leftQuantumTrace_add
  map_smul' := leftQuantumTrace_smul

variable (k) in
/-- The right quantum trace as a linear map. -/
def rightQuantumTraceHom (X : C) : ((Xᘁ)ᘁ ⟶ X) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) where
  toFun := rightQuantumTrace
  map_add' := rightQuantumTrace_add
  map_smul' := rightQuantumTrace_smul

end Conjugation

namespace IsSplittingFamily

section Trace

variable [Preadditive C] [Linear k C] {ι : Type w} [Fintype ι] {s : ι → C}
  (h : IsSplittingFamily k s) {A : C} {i : ι}
include h

/-- The trace of a linear map on the morphisms out of a member, from its diagonal coefficients. -/
theorem trace_eq_sum_incl [Module.Finite k (s i ⟶ A)] (T : (s i ⟶ A) →ₗ[k] (s i ⟶ A))
    (c : Fin (finrank k (s i ⟶ A)) → k)
    (hc : ∀ b, T (h.incl A i b) ≫ h.proj A i b = c b • 𝟙 (s i)) :
    LinearMap.trace k (s i ⟶ A) T = ∑ b, c b := by
  choose φ hφ using fun b (g : s i ⟶ A) => h.exists_smul i (T g ≫ h.proj A i b)
  let φ' : Fin (finrank k (s i ⟶ A)) → (s i ⟶ A) →ₗ[k] k := fun b =>
    { toFun := φ b
      map_add' := fun g g' => smul_left_injective k (h.id_ne_zero i) <| by
        simp only [add_smul, ← hφ, map_add, Preadditive.add_comp]
      map_smul' := fun r g => smul_left_injective k (h.id_ne_zero i) <| by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, ← hφ, map_smul, Linear.smul_comp] }
  have hT : T = ∑ b, (φ' b).smulRight (h.incl A i b) := LinearMap.ext fun g => by
    rw [LinearMap.sum_apply]
    conv_lhs => rw [h.eq_sum_incl (T g)]
    exact Finset.sum_congr rfl fun b _ => by simp [φ', hφ]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => (LinearMap.trace_smulRight _ _).trans ?_
  exact smul_left_injective k (h.id_ne_zero i) ((hφ b _).symm.trans (hc b))

/-- The trace of a linear map on the morphisms to a member, from its diagonal coefficients. -/
theorem trace_eq_sum_proj [Module.Finite k (A ⟶ s i)] (T : (A ⟶ s i) →ₗ[k] (A ⟶ s i))
    (c : Fin (finrank k (s i ⟶ A)) → k)
    (hc : ∀ b, h.incl A i b ≫ T (h.proj A i b) = c b • 𝟙 (s i)) :
    LinearMap.trace k (A ⟶ s i) T = ∑ b, c b := by
  choose φ hφ using fun b (g : A ⟶ s i) => h.exists_smul i (h.incl A i b ≫ T g)
  let φ' : Fin (finrank k (s i ⟶ A)) → (A ⟶ s i) →ₗ[k] k := fun b =>
    { toFun := φ b
      map_add' := fun g g' => smul_left_injective k (h.id_ne_zero i) <| by
        simp only [add_smul, ← hφ, map_add, Preadditive.comp_add]
      map_smul' := fun r g => smul_left_injective k (h.id_ne_zero i) <| by
        simp only [RingHom.id_apply, smul_eq_mul, mul_smul, ← hφ, map_smul, Linear.comp_smul] }
  have hT : T = ∑ b, (φ' b).smulRight (h.proj A i b) := LinearMap.ext fun g => by
    rw [LinearMap.sum_apply]
    conv_lhs => rw [h.eq_sum_proj (T g)]
    exact Finset.sum_congr rfl fun b _ => by simp [φ', hφ]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => (LinearMap.trace_smulRight _ _).trans ?_
  exact smul_left_injective k (h.id_ne_zero i) ((hφ b _).symm.trans (hc b))

end Trace

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] {ι : Type w} [Fintype ι] {s : ι → C}
  (h : IsSplittingFamily k s) (φ : ∀ i, s i ≅ ((s i)ᘁ)ᘁ)
include h

/-- The right quantum trace through a splitting family. -/
theorem rightQuantumTrace_eq_sum {A : C} [∀ i, Module.Finite k (s i ⟶ A)]
    (a : (Aᘁ)ᘁ ⟶ A) :
    rightQuantumTrace a = ∑ i, LinearMap.trace k (s i ⟶ A) (doubleDualConj k (φ i).hom a) •
      rightQuantumTrace (φ i).inv := by
  choose c hc using fun i b => h.exists_smul i
    (doubleDualConj k (φ i).hom a (h.incl A i b) ≫ h.proj A i b)
  calc rightQuantumTrace a
      = rightQuantumTraceHom k A (a ≫ ∑ i, ∑ b, h.proj A i b ≫ h.incl A i b) := by
        rw [h.total, Category.comp_id]; rfl
    _ = ∑ i, ∑ b, rightQuantumTrace ((a ≫ h.proj A i b) ≫ h.incl A i b) := by
        simp only [Preadditive.comp_sum, map_sum, ← Category.assoc]
        rfl
    _ = ∑ i, ∑ b, c i b • rightQuantumTrace (φ i).inv := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        rw [rightQuantumTrace_comp, ← rightQuantumTrace_smul]
        congr 1
        rw [← Category.comp_id (φ i).inv, ← Linear.comp_smul, ← hc i b]
        simp [doubleDualConj]
    _ = _ := by simp only [← Finset.sum_smul, ← h.trace_eq_sum_incl _ _ (hc _)]

/-- The left quantum trace through a splitting family. -/
theorem leftQuantumTrace_eq_sum {A : C} [∀ i, Module.Finite k (A ⟶ s i)]
    (a : A ⟶ (Aᘁ)ᘁ) :
    leftQuantumTrace a = ∑ i, LinearMap.trace k (A ⟶ s i) (doubleDualConj k a (φ i).inv) •
      leftQuantumTrace (φ i).hom := by
  choose c hc using fun i b => h.exists_smul i
    (h.incl A i b ≫ doubleDualConj k a (φ i).inv (h.proj A i b))
  calc leftQuantumTrace a
      = leftQuantumTraceHom k A ((∑ i, ∑ b, h.proj A i b ≫ h.incl A i b) ≫ a) := by
        rw [h.total, Category.id_comp]; rfl
    _ = ∑ i, ∑ b, leftQuantumTrace (h.proj A i b ≫ h.incl A i b ≫ a) := by
        simp only [Preadditive.sum_comp, map_sum, Category.assoc]
        rfl
    _ = ∑ i, ∑ b, c i b • leftQuantumTrace (φ i).hom := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        rw [leftQuantumTrace_comp, ← leftQuantumTrace_smul]
        congr 1
        rw [← Category.id_comp (φ i).hom, ← Linear.smul_comp, ← hc i b]
        simp [doubleDualConj]
    _ = _ := by simp only [← Finset.sum_smul, ← h.trace_eq_sum_proj _ _ (hc _)]

end IsSplittingFamily

end Canon
