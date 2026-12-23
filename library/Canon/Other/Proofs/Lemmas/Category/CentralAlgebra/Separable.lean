import Canon.Other.Proofs.Category.Fusion.Basic
import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Category.Ribbon.Pivotal
import Canon.Other.Proofs.Category.SeparableAlgebra
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Connected algebras with a nondegenerate pairing

In a semisimple rigid category an algebra object with a functional whose pairing is nondegenerate
is self-dual and carries the two-sided section of a Frobenius algebra. If the algebra is
commutative and connected, has trivial twist, and dimensions are positive, the section can be
scaled to a splitting of the multiplication, so the algebra is separable.
-/

open CategoryTheory MonoidalCategory ExactPairing MonObj Limits

namespace Canon

universe w v u

section Pairing

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [IsSemisimpleCategory C] [∀ X Y : C, Module.Finite k (X ⟶ Y)]

include k in
/-- A pairing of an object with itself which kills no non-zero morphism into the object is the
evaluation of a self-duality. -/
theorem exists_exactPairing_of_nondegenerate {A : C} (e : A ⊗ A ⟶ 𝟙_ C)
    (he : ∀ (P : C) (x : P ⟶ A), x ▷ A ≫ e = 0 → x = 0) :
    ∃ p : ExactPairing A A, p.evaluation' = e := by
  let φ : A ⟶ (Aᘁ : C) := tensorRightHomEquiv A A (Aᘁ : C) (𝟙_ C) e ≫ (λ_ _).hom
  have hφ : φ ▷ A ≫ ε_ A (Aᘁ : C) = e := by
    have h := (tensorRightHomEquiv A A (Aᘁ : C) (𝟙_ C)).symm_apply_apply e
    refine Eq.trans ?_ h
    simp [φ, tensorRightHomEquiv, unitors_inv_equal]
  have : Mono φ := Preadditive.mono_of_cancel_zero _ fun x hx => he _ x <| by
    rw [← hφ, ← comp_whiskerRight_assoc, hx]
    simp
  have := injective_of_isSemisimpleCategory A
  let r : (Aᘁ : C) ⟶ A := Injective.factorThru (𝟙 A) φ
  have hr : φ ≫ r = 𝟙 A := Injective.comp_factorThru _ _
  let L : (A ⟶ A) →ₗ[k] ((Aᘁ : C) ⟶ (Aᘁ : C)) :=
    (Linear.rightComp k _ φ).comp (Linear.leftComp k _ r)
  have hL : Function.Injective L := fun f g h => by
    simpa [L, reassoc_of% hr, hr] using congrArg (fun a => φ ≫ a ≫ r) h
  obtain ⟨f, hf⟩ := (L.injective_iff_surjective_of_finrank_eq_finrank
    (HomFinrank.finrank_hom_dual (k := k) A (Aᘁ : C) A (Aᘁ : C)).symm).1 hL (𝟙 _)
  have hf1 : f = 𝟙 A := by
    simpa [L, reassoc_of% hr, hr] using congrArg (fun a => φ ≫ a ≫ r) hf
  let i : A ≅ (Aᘁ : C) := ⟨φ, r, hr, by simpa [L, hf1] using hf⟩
  exact ⟨exactPairingCongrRight i, hφ⟩

end Pairing

section Section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- For a self-duality whose evaluation is invariant under multiplication, the transpose of the
multiplication is a map of bimodules, read from either side. -/
theorem exists_bimodule_map [p : ExactPairing A A]
    (hinv : μ[A] ▷ A ≫ ε_ A A = (α_ A A A).hom ≫ A ◁ μ[A] ≫ ε_ A A) :
    ∃ s : A ⟶ A ⊗ A, s = (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] ∧
      μ[A] ≫ s = (A ◁ s) ≫ (α_ A A A).inv ≫ (μ[A] ▷ A) ∧
      μ[A] ≫ s = (s ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ[A]) := by
  let s : A ⟶ A ⊗ A := (λ_ A).inv ≫ η_ A A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]
  let s' : A ⟶ A ⊗ A := (ρ_ A).inv ≫ A ◁ η_ A A ≫ (α_ A A A).inv ≫ μ[A] ▷ A
  have hs : s = s' := by
    apply (tensorLeftHomEquiv A A A A).symm.injective
    refine ((tensorLeftHomEquiv A A A A).symm_apply_apply μ[A]).trans ?_
    symm
    show A ◁ s' ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom = μ[A]
    calc A ◁ s' ≫ (α_ A A A).inv ≫ ε_ A A ▷ A ≫ (λ_ A).hom
        = 𝟙 _ ⊗≫ (A ⊗ A) ◁ η_ A A ⊗≫ ((α_ A A A).inv ≫ (α_ A A A).hom ≫
            A ◁ μ[A] ≫ ε_ A A) ▷ A ⊗≫ 𝟙 _ := by simp only [s', Iso.inv_hom_id_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ η_ A A ≫ μ[A] ▷ (A ⊗ A)) ⊗≫ ε_ A A ▷ A ⊗≫ 𝟙 _ := by
          rw [← hinv]; monoidal
      _ = μ[A] ⊗≫ (A ◁ η_ A A ⊗≫ ε_ A A ▷ A) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = μ[A] := by rw [coevaluation_evaluation'']; monoidal
  refine ⟨s, rfl, ?_, ?_⟩
  · rw [hs]
    calc μ[A] ≫ s'
        = 𝟙 _ ⊗≫ (μ[A] ▷ 𝟙_ C ≫ A ◁ η_ A A) ⊗≫ μ[A] ▷ A := by simp only [s']; monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ A) ◁ η_ A A ⊗≫ (μ[A] ▷ A ≫ μ[A]) ▷ A ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = (A ◁ s') ≫ (α_ A A A).inv ≫ (μ[A] ▷ A) := by
          rw [MonObj.mul_assoc]; simp only [s']; monoidal
  · calc μ[A] ≫ s
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ μ[A] ≫ η_ A A ▷ A) ⊗≫ A ◁ μ[A] := by simp only [s]; monoidal
      _ = 𝟙 _ ⊗≫ η_ A A ▷ (A ⊗ A) ⊗≫ A ◁ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = (s ▷ A) ≫ (α_ A A A).hom ≫ (A ◁ μ[A]) := by
          rw [← MonObj.mul_assoc]; simp only [s]; monoidal

end Section

section Separable

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] {A : C} [MonObj A] [IsCommMonObj A]

/-- In a fusion category with positive dimensions an object with a non-zero morphism from the unit
has non-zero dimension. -/
theorem qdim_ne_zero_of_hom_unit (hpos : HasPositiveDimensions C) {X : C} {x : 𝟙_ C ⟶ X}
    (hx : x ≠ 0) : qdim ℂ X ≠ 0 := by
  classical
  have := simple_unit ℂ (C := C)
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have hge : ∀ s : SimpleClass C, ∃ r : ℝ, 0 < r ∧ qdim ℂ s.rep = r := fun s => by
    obtain ⟨r, hr, he⟩ := hpos s.rep inferInstance
    exact ⟨r, hr, endScalar_eq_iff.2 he⟩
  choose r hr he using hge
  rw [qdim_eq_sum_multiplicity]
  simp only [he, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Complex.ofReal_ne_zero]
  refine (Finset.sum_pos' (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hr s).le)
    ⟨SimpleClass.mk (𝟙_ C), Finset.mem_univ _, mul_pos (Nat.cast_pos.2 ?_) (hr _)⟩).ne'
  rw [multiplicity_eq_finrank_hom,
    HomFinrank.finrank_hom_congr (SimpleClass.rep_mk (𝟙_ C)).some (Iso.refl X)]
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨x, hx⟩

/-- A connected commutative algebra with trivial twist and a nondegenerate pairing in a fusion
category with positive dimensions is separable, and the pairing is a self-duality. -/
theorem isSeparableAlgebraObject_of_nondegenerate (hpos : HasPositiveDimensions C)
    (hconn : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (hone : η[A] ≠ 0) (t : A ⟶ 𝟙_ C)
    (ht : η[A] ≫ t = 𝟙 _) (he : ∀ (P : C) (x : P ⟶ A), x ▷ A ≫ μ[A] ≫ t = 0 → x = 0)
    (hθ : (RibbonCategory.twist A).hom = 𝟙 A) :
    IsSeparableAlgebraObject A ∧ ∃ p : ExactPairing A A, p.evaluation' = μ[A] ≫ t := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  obtain ⟨p, hp⟩ := exists_exactPairing_of_nondegenerate ℂ (μ[A] ≫ t) he
  have hev : ε_ A A = μ[A] ≫ t := hp
  obtain ⟨s, hs, hl, hr⟩ := exists_bimodule_map (p := p) (by
    simp [hev, MonObj.mul_assoc_assoc])
  obtain ⟨κ, hκ⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hone).1 hconn (η_ A A ≫ μ[A])
  have hsμ : s ≫ μ[A] = κ • 𝟙 A := by
    calc s ≫ μ[A] = (λ_ A).inv ≫ η_ A A ▷ A ≫ ((α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A]) := by
          simp [hs]
      _ = (λ_ A).inv ≫ (η_ A A ≫ μ[A]) ▷ A ≫ μ[A] := by
          rw [← MonObj.mul_assoc, comp_whiskerRight_assoc]
      _ = κ • 𝟙 A := by
          rw [← hκ, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, MonObj.one_mul,
            Linear.comp_smul, Iso.inv_hom_id]
  have hdim : catDim A = κ • 𝟙 (𝟙_ C) := by
    rw [catDim_eq_loop A A, hθ, id_whiskerRight, Category.id_comp, hev,
      IsCommMonObj.mul_comm_assoc, ← Category.assoc, ← hκ, Linear.smul_comp, ht]
  have hκ0 : κ ≠ 0 := fun h0 => by
    refine qdim_ne_zero_of_hom_unit hpos hone ?_
    rw [qdim, hdim, h0]
    exact (endScalar_eq_iff (k := ℂ)).2 rfl
  refine ⟨⟨κ⁻¹ • s, ?_, ?_, ?_⟩, p, hp⟩
  · rw [Linear.smul_comp, hsμ, smul_smul, inv_mul_cancel₀ hκ0, one_smul]
  · rw [Linear.comp_smul, hl, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
  · rw [Linear.comp_smul, hr, MonoidalLinear.smul_whiskerRight, Linear.smul_comp]

end Separable

end Canon
