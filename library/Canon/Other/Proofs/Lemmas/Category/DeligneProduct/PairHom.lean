import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.SimpleClass
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Morphisms between pairs in a Deligne product

For a monoidal functor exhibiting a fusion category as the Deligne product of two fusion
categories, the morphisms between images of two pairs are the tensor product of the morphisms
between their components.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Map

variable {k : Type w} [Field k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [Linear k C]
  {F : C₁ × C₂ ⥤ C} (hB : IsRightExactBilinear k (Functor.curry.obj F))

/-- The linear map from the tensor product of the morphisms between components to the morphisms
between the images of two pairs, induced by a bilinear bifunctor. -/
noncomputable def pairTensorHom (a b : C₁ × C₂) :
    TensorProduct k (a.1 ⟶ b.1) (a.2 ⟶ b.2) →ₗ[k] (F.obj a ⟶ F.obj b) :=
  TensorProduct.lift <| LinearMap.mk₂ k (fun f g => F.map (Prod.mkHom f g))
    (fun f f' g => by
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_right a.2
      rw [map_pair, map_pair, map_pair, ← Preadditive.add_comp]
      exact congrArg (· ≫ _) (((Functor.curry.obj F).flip.obj a.2).map_add (f := f) (g := f')))
    (fun c f g => by
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_right a.2
      rw [map_pair, map_pair, ← Linear.smul_comp]
      exact congrArg (· ≫ _) (((Functor.curry.obj F).flip.obj a.2).map_smul c f))
    (fun f g g' => by
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_left b.1
      rw [map_pair, map_pair, map_pair, ← Preadditive.comp_add, Functor.map_add])
    (fun c f g => by
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_left b.1
      rw [map_pair, map_pair, ← Linear.comp_smul, Functor.map_smul])

/-- The map on tensor products sends a pure tensor to the image of the pair. -/
@[simp]
theorem pairTensorHom_tmul (a b : C₁ × C₂) (f : a.1 ⟶ b.1) (g : a.2 ⟶ b.2) :
    pairTensorHom hB a b (f ⊗ₜ[k] g) = F.map (Prod.mkHom f g) :=
  rfl

/-- Composing with images of pairs on both sides acts componentwise on tensor products. -/
theorem map_comp_pairTensorHom_comp {a' a b b' : C₁ × C₂} (p : a' ⟶ a) (q : b ⟶ b')
    (x : TensorProduct k (a.1 ⟶ b.1) (a.2 ⟶ b.2)) :
    F.map p ≫ pairTensorHom hB a b x ≫ F.map q =
      pairTensorHom hB a' b' (TensorProduct.map
        (Linear.leftComp k _ p.1 ∘ₗ Linear.rightComp k _ q.1)
        (Linear.leftComp k _ p.2 ∘ₗ Linear.rightComp k _ q.2) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    simp only [TensorProduct.map_tmul, pairTensorHom_tmul, ← F.map_comp]
    exact congrArg F.map (Prod.ext rfl rfl)
  | add x y hx hy => simp [hx, hy]

end Map

section Bijective

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear k C₁] [RigidCategory C₁] [IsFusionCategory k C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear k C₂] [RigidCategory C₂] [IsFusionCategory k C₂]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
  {F : C₁ × C₂ ⥤ C} [F.Monoidal] (hF : IsDeligneProduct k (Functor.curry.obj F))

include hF

/-- Between images of pairs the morphisms are the tensor products of those between components. -/
theorem pairTensorHom_bijective (a b : C₁ × C₂) :
    Function.Bijective (pairTensorHom hF.isRightExactBilinear a b) := by
  classical
  have hB := hF.isRightExactBilinear
  have hs := isSplittingFamily_simpleRep k (C := C₁)
  have ht := isSplittingFamily_simpleRep k (C := C₂)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨m, i, p, q, ha⟩ := hs.exists_sum_eq_id a.1
    obtain ⟨n, j, p', q', ha'⟩ := ht.exists_sum_eq_id a.2
    obtain ⟨m', i', r, s, hb⟩ := hs.exists_sum_eq_id b.1
    obtain ⟨n', j', r', s', hb'⟩ := ht.exists_sum_eq_id b.2
    have key : ∀ (u u' : SimpleClass C₁) (v v' : SimpleClass C₂)
        (y : TensorProduct k (u.rep ⟶ u'.rep) (v.rep ⟶ v'.rep)),
        pairTensorHom hB (u.rep, v.rep) (u'.rep, v'.rep) y = 0 → y = 0 := by
      intro u u' v v' y hy
      by_cases h1 : u = u'
      · subst h1
        by_cases h2 : v = v'
        · subst h2
          obtain ⟨c, hc⟩ : ∃ c : k, y = c • (𝟙 u.rep ⊗ₜ[k] 𝟙 v.rep) := by
            clear hy
            induction y using TensorProduct.induction_on with
            | zero => exact ⟨0, (zero_smul k _).symm⟩
            | tmul f g =>
              obtain ⟨c, rfl⟩ := hs.exists_smul _ f
              obtain ⟨d, rfl⟩ := ht.exists_smul _ g
              exact ⟨c * d, by rw [TensorProduct.smul_tmul_smul]⟩
            | add y z hy hz =>
              obtain ⟨c, rfl⟩ := hy
              obtain ⟨d, rfl⟩ := hz
              exact ⟨c + d, (add_smul c d _).symm⟩
          have := simple_pairObj hF (u, v)
          rw [hc, map_smul, pairTensorHom_tmul] at hy
          erw [← prod_id, F.map_id] at hy
          rw [hc, (smul_eq_zero.1 hy).resolve_right (id_nonzero _), zero_smul]
        · clear hy
          induction y using TensorProduct.induction_on with
          | zero => rfl
          | tmul f g => rw [ht.eq_zero _ _ h2 g, TensorProduct.tmul_zero]
          | add y z hy hz => rw [hy, hz, add_zero]
      · clear hy
        induction y using TensorProduct.induction_on with
        | zero => rfl
        | tmul f g => rw [hs.eq_zero _ _ h1 f, TensorProduct.zero_tmul]
        | add y z hy hz => rw [hy, hz, add_zero]
    have hcomp : ∀ (α : Fin m) (β : Fin n) (γ : Fin m') (ε : Fin n'),
        TensorProduct.map (Linear.leftComp k _ (q α) ∘ₗ Linear.rightComp k _ (r γ))
          (Linear.leftComp k _ (q' β) ∘ₗ Linear.rightComp k _ (r' ε)) x = 0 := fun α β γ ε => by
      refine key _ _ _ _ _ ?_
      have h := map_comp_pairTensorHom_comp hB (a := a) (b := b)
        (Prod.mkHom (q α) (q' β) : ((i α).rep, (j β).rep) ⟶ a)
        (Prod.mkHom (r γ) (r' ε) : b ⟶ ((i' γ).rep, (j' ε).rep)) x
      rw [hx, zero_comp, comp_zero] at h
      exact h.symm
    have hsum : x = ∑ α, ∑ β, ∑ γ, ∑ ε,
        TensorProduct.map (Linear.leftComp k _ (p α) ∘ₗ Linear.rightComp k _ (s γ))
          (Linear.leftComp k _ (p' β) ∘ₗ Linear.rightComp k _ (s' ε))
          (TensorProduct.map (Linear.leftComp k _ (q α) ∘ₗ Linear.rightComp k _ (r γ))
            (Linear.leftComp k _ (q' β) ∘ₗ Linear.rightComp k _ (r' ε)) x) := by
      clear hcomp hx
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        have hf : f = ∑ α, ∑ γ, p α ≫ (q α ≫ f ≫ r γ) ≫ s γ := by
          conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← ha, ← hb]
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          exact Finset.sum_comm
        have hg : g = ∑ β, ∑ ε, p' β ≫ (q' β ≫ g ≫ r' ε) ≫ s' ε := by
          conv_lhs => rw [← Category.id_comp g, ← Category.comp_id g, ← ha', ← hb']
          simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
          exact Finset.sum_comm
        conv_lhs => rw [hf, hg]
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.map_tmul,
          LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply, Category.assoc]
        refine (Finset.sum_congr rfl fun β _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
      | add y z hy hz =>
        simp only [map_add, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) hy hz
    rw [hsum]
    simp [hcomp]
  · intro f
    change f ∈ LinearMap.range (pairTensorHom hB a b)
    obtain ⟨K, _, idx, p, q, hp⟩ := exists_pair_decomposition hF a
    obtain ⟨L, _, idx', r, s, hr⟩ := exists_pair_decomposition hF b
    have hf : f = ∑ α, ∑ γ, F.map (p α) ≫ (F.map (q α) ≫ f ≫ F.map (r γ)) ≫ F.map (s γ) := by
      conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← hp, ← hr]
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
      exact Finset.sum_comm
    rw [hf]
    refine Submodule.sum_mem _ fun α _ => Submodule.sum_mem _ fun γ _ => ?_
    obtain ⟨y, hy⟩ : ∃ y, pairTensorHom hB ((idx α).1.rep, (idx α).2.rep)
        ((idx' γ).1.rep, (idx' γ).2.rep) y = F.map (q α) ≫ f ≫ F.map (r γ) := by
      generalize F.map (q α) ≫ f ≫ F.map (r γ) = g
      generalize idx α = u at g ⊢
      generalize idx' γ = v at g ⊢
      by_cases h : u = v
      · subst h
        have := hasScalarEnd_pairObj hF u
        refine ⟨endScalar k g • (𝟙 u.1.rep ⊗ₜ[k] 𝟙 u.2.rep), ?_⟩
        rw [map_smul, pairTensorHom_tmul, ← prod_id, F.map_id]
        exact endScalar_smul_id g
      · exact ⟨0, by rw [map_zero]; exact (pairObj_hom_eq_zero hF h g).symm⟩
    exact ⟨_, ((congrArg (fun g => F.map (p α) ≫ g ≫ F.map (s γ)) hy.symm).trans
      (map_comp_pairTensorHom_comp hB (p α) (s γ) y)).symm⟩

/-- The dimension of the morphisms between images of pairs is the product of those of the
components. -/
theorem finrank_hom_pair (a b : C₁ × C₂) :
    Module.finrank k (F.obj a ⟶ F.obj b) =
      Module.finrank k (a.1 ⟶ b.1) * Module.finrank k (a.2 ⟶ b.2) := by
  rw [← (LinearEquiv.ofBijective _ (pairTensorHom_bijective hF a b)).finrank_eq,
    Module.finrank_tensorProduct]

end Bijective

end Canon
