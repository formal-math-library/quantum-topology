/-
Algebras of the centre transported along braided functors, and their connected summands.
-/
import Canon.Lemmas.Bimod.CornerAlgebra
import Canon.Lemmas.Center.LaxHalfBraiding
import Canon.Lemmas.Bimod.PrimitiveIdempotent
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Mathlib.CategoryTheory.Monoidal.CommMon_
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Central algebras and their connected summands

* `TensorCat.GroupTheoretical.isSeparableAlgebra_obj`: monoidal functors preserve separable
  algebras.
* `TensorCat.GroupTheoretical.sum_decomposition_obj`: additive monoidal functors preserve
  decompositions of free modules.
* `TensorCat.GroupTheoretical.map_center_mul_comm`: the image of a commutative algebra under a
  braided functor to the centre commutes with itself through its half-braiding.
* `TensorCat.GroupTheoretical.exists_connected_summand`: a separable algebra of a fusion category
  that is commutative in the centre maps onto a connected separable algebra with which it
  commutes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj
open Functor.OplaxMonoidal

universe w v₁ u₁ v u

namespace TensorCat.GroupTheoretical

open scoped Obj

section Transport

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] (G : V ⥤ C) [G.Monoidal] (A : V) [MonObj A]

/-- Monoidal functors preserve separable algebras. -/
theorem isSeparableAlgebra_obj (h : IsSeparableAlgebra A) : IsSeparableAlgebra (G.obj A) := by
  obtain ⟨s, h1, h2, h3⟩ := h
  refine ⟨G.map s ≫ δ G A A, ?_, ?_, ?_⟩
  · simp [← Functor.map_comp, h1]
  · have h2' := congrArg (fun f => Functor.LaxMonoidal.μ G A A ≫ G.map f ≫ δ G A A) h2
    simp only [Functor.map_comp, Category.assoc] at h2'
    simp only [Functor.obj.μ_def, Category.assoc]
    rw [← h2', Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator_inv,
      Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  · have h3' := congrArg (fun f => Functor.LaxMonoidal.μ G A A ≫ G.map f ≫ δ G A A) h3
    simp only [Functor.map_comp, Category.assoc] at h3'
    simp only [Functor.obj.μ_def, Category.assoc]
    rw [← h3', Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_associator,
      Functor.Monoidal.map_whiskerRight]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

variable [Preadditive V] [Preadditive C] [G.Additive]

/-- Additive monoidal functors preserve decompositions of free modules. -/
theorem sum_decomposition_obj {X : V} {n : ℕ} (p : Fin n → (X ⟶ A))
    (q : Fin n → (𝟙_ V ⟶ X ⊗ A))
    (h : ∑ i, p i ≫ (λ_ A).inv ≫ q i ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (ρ_ X).inv ≫ X ◁ η[A]) :
    ∑ i, G.map (p i) ≫ (λ_ (G.obj A)).inv ≫
        (Functor.LaxMonoidal.ε G ≫ G.map (q i) ≫ δ G X A) ▷ G.obj A ≫ (α_ (G.obj X) (G.obj A) (G.obj A)).hom ≫
          G.obj X ◁ μ[G.obj A] =
      (ρ_ (G.obj X)).inv ≫ G.obj X ◁ η[G.obj A] := by
  have h' := congrArg (fun f => G.map f ≫ δ G X A) h
  simp only [Functor.map_sum, Preadditive.sum_comp] at h'
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (h'.trans ?_)
  · simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor_inv,
      Functor.Monoidal.map_associator, Functor.obj.μ_def, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]
  · simp only [Functor.map_comp, Functor.Monoidal.map_whiskerLeft,
      Functor.Monoidal.map_rightUnitor_inv, Functor.obj.η_def, Category.assoc,
      MonoidalCategory.whiskerLeft_comp, Functor.Monoidal.μ_δ_assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]

end Transport

section Center

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] [BraidedCategory V] {C : Type u}
  [Category.{v} C] [MonoidalCategory C] (F : V ⥤ Center C) [F.Braided] (A : V) [MonObj A]
  [IsCommMonObj A]

/-- The image of a commutative algebra commutes with itself through its half-braiding. -/
theorem map_center_mul_comm :
    ((F.obj A).2.β ((F ⋙ Center.forget C).obj A)).hom ≫
        μ[(F ⋙ Center.forget C).obj A] = μ[(F ⋙ Center.forget C).obj A] := by
  have h : ((β_ (F.obj A) (F.obj A)).hom ≫ μ[F.obj A]).f = (μ[F.obj A]).f :=
    congrArg Center.Hom.f (IsCommMonObj.mul_comm (F.obj A))
  have e : μ[(F ⋙ Center.forget C).obj A] = (μ[F.obj A]).f := by
    simp only [Functor.obj.μ_def, Functor.LaxMonoidal.comp_μ, Functor.comp_map]
    simp
    exact congrArg (· ≫ _) (Category.id_comp _)
  rw [e]
  exact h

end Center

section Summand

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

/-- A separable algebra of a fusion category which is commutative in the centre maps onto a
connected separable algebra with which it commutes. -/
theorem exists_connected_summand (X : Center C) [MonObj X.1] (hsep : IsSeparableAlgebra X.1)
    (hcomm : (X.2.β X.1).hom ≫ μ[X.1] = μ[X.1]) (hη : η[X.1] ≠ 0) :
    ∃ (B : C) (_ : MonObj B) (φ : X.1 ⟶ B),
      IsSeparableAlgebra B ∧ Module.finrank k (𝟙_ C ⟶ B) = 1 ∧
        η[X.1] ≫ φ = η[B] ∧ μ[X.1] ≫ φ = (φ ⊗ₘ φ) ≫ μ[B] ∧
        (X.2.β B).hom ≫ B ◁ φ ≫ μ[B] = φ ▷ B ≫ μ[B] := by
  let A : Mon C := Mon.mk X.1
  have hic : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have hreg : ∀ {P Q : C} (f : P ⟶ Q), ∃ g : Q ⟶ P, f ≫ g ≫ f = f :=
    fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f
  obtain ⟨e, he, he0, -, hprim⟩ := exists_primitive_idempotent A k
    (fun P Q => IsLocallyFinite.finite_hom P Q) hsep hreg (𝟙 _) (Category.id_comp _)
    (by rwa [Category.id_comp])
  obtain ⟨K, hK⟩ := Corner.exists_of_idem A e he
  subst hK
  obtain ⟨c, hc, hfull⟩ := exists_central_full A hsep hreg K.e
  obtain ⟨b, hb, hb'⟩ := K.exists_copairing c hc hfull
  -- left and right multiplications agree
  have hRL : mulRightElt A K.e = mulLeftElt A K.e := by
    have h1 : X.1 ◁ K.e ≫ (X.2.β X.1).hom = (X.2.β (𝟙_ C)).hom ≫ K.e ▷ X.1 :=
      X.2.naturality K.e
    have h2 : (X.2.β (𝟙_ C)).hom = (ρ_ X.1).hom ≫ (λ_ X.1).inv :=
      HalfBraiding.β_unit_hom X.2
    change (ρ_ X.1).inv ≫ X.1 ◁ K.e ≫ μ[X.1] = (λ_ X.1).inv ≫ K.e ▷ X.1 ≫ μ[X.1]
    rw [← hcomm, reassoc_of% h1, h2]
    simp [hcomm]
  have hLR : ∀ f g : A.X ⟶ A.X, f = mulLeftElt A K.e → g = mulLeftElt A K.e →
      (f ⊗ₘ g) ≫ μ[A.X] = μ[A.X] ≫ K.π ≫ K.ι := by
    rintro f g rfl rfl
    rw [K.π_ι, MonoidalCategory.tensorHom_def, Category.assoc]
    conv_lhs => rw [← hRL, whiskerLeft_mulRightElt_mul, hRL, ← Category.assoc,
      mulLeftElt_whiskerRight_mul, Category.assoc]
    rw [hRL]
  have hπι : K.π ≫ K.ι = mulLeftElt A K.e := by
    rw [K.π_ι, hRL, K.mulLeftElt_idem]
  let _ : MonObj K.X := K.monObj
  have hmul : μ[X.1] ≫ K.π = (K.π ⊗ₘ K.π) ≫ μ[K.X] := by
    change μ[A.X] ≫ K.π = (K.π ⊗ₘ K.π) ≫ (K.ι ⊗ₘ K.ι) ≫ μ[A.X] ≫ K.π
    rw [tensorHom_comp_tensorHom_assoc, reassoc_of% hLR _ _ hπι hπι, K.ι_π, Category.comp_id]
  refine ⟨K.X, K.monObj, K.π, isSeparableAlgebra_of_central_copairing b hb hb', ?_, ?_, hmul,
    ?_⟩
  · rw [finrank_eq_one_iff_of_nonzero' η[K.X] (K.one_ne_zero he0)]
    intro y
    obtain ⟨t, ht⟩ := K.exists_eq_smul_one k hprim y
    exact ⟨t, ht.symm⟩
  · change η[A.X] ≫ K.π = K.e ≫ K.π
    have h : η[A.X] ≫ mulLeftElt A K.e = K.e := by
      unfold mulLeftElt
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
        rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
    calc η[A.X] ≫ K.π = η[A.X] ≫ (K.π ≫ K.ι) ≫ K.π := by simp [K.ι_π]
      _ = K.e ≫ K.π := by rw [hπι, reassoc_of% h]
  · have : IsSplitEpi (X.1 ◁ K.π) := IsSplitEpi.mk' ⟨X.1 ◁ K.ι, by
      rw [← MonoidalCategory.whiskerLeft_comp, K.ι_π, MonoidalCategory.whiskerLeft_id]⟩
    rw [← cancel_epi (X.1 ◁ K.π), X.2.naturality_assoc, ← tensorHom_def_assoc,
      ← tensorHom_def'_assoc, ← hmul, reassoc_of% hcomm]

end Summand

end TensorCat.GroupTheoretical
