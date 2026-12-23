/-
A linear category without cokernels to which the tensor product of modules does not extend.
-/
import Canon.Lemmas.TensorCat.FiniteModules.TensorBalanced
import Canon.TensorCat.RelativeDeligne
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The tensor product of modules and targets without cokernels

The tensor product over `ℝ` of finite-dimensional complex vector spaces is a finitely generated
module over `ℂ ⊗ ℂ`, and its real dimension is a multiple of four. As a functor into the full
subcategory `TensorCat.FiniteModules.fourfold` of such modules it is balanced, but it is not the
composite of the tensor product with a right exact functor defined on all finitely generated
modules: that functor would split the idempotent `(1 + i ⊗ i) / 2` of `ℂ ⊗ ℂ`, whose image has
dimension two. So the universal property of the tensor product of modules, which holds for target
categories with finite colimits, fails for this target category:
`TensorCat.FiniteModules.not_isEquivalence_postcompFunctor_fourfold`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u

namespace TensorCat

section Corestriction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A functor into a full subcategory is right exact when it is right exact as a functor into the
whole category. -/
theorem isRightExactLinear_of_comp_ι {S : ObjectProperty P} {G : M ⥤ S.FullSubcategory}
    (h : IsRightExactLinear k (G ⋙ S.ι)) : IsRightExactLinear k G := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨⟨fun {a b f g} => S.ι.map_injective ?_⟩, ⟨fun {a b} f r => S.ι.map_injective ?_⟩,
    ⟨fun J _ _ => preservesColimitsOfShape_of_reflects_of_preserves G S.ι⟩⟩
  · exact (G ⋙ S.ι).map_add
  · exact (G ⋙ S.ι).map_smul r f

/-- A balanced functor whose values lie in a full subcategory, with values there. -/
def BalancedFunctor.corestrict (B : BalancedFunctor k C M N P) (S : ObjectProperty P)
    (hS : ∀ m n, S ((B.functor.obj m).obj n)) : BalancedFunctor k C M N S.FullSubcategory where
  functor :=
    { obj := fun m => S.lift (B.functor.obj m) (hS m)
      map := fun f => { app := fun n => ObjectProperty.homMk ((B.functor.map f).app n) } }
  isRightExactBilinear :=
    ⟨fun m => isRightExactLinear_of_comp_ι (B.isRightExactBilinear.1 m),
      fun n => isRightExactLinear_of_comp_ι (B.isRightExactBilinear.2 n)⟩
  balancing m c n := S.isoMk (B.balancing m c n)
  balancing_naturality f g h := ObjectProperty.hom_ext _ (B.balancing_naturality f g h)
  pentagon m c c' n := ObjectProperty.hom_ext _ (B.pentagon m c c' n)
  triangle m n := ObjectProperty.hom_ext _ (B.triangle m n)

end Corestriction

namespace FiniteModules

open ModuleCat

attribute [local instance] vectRightAction vectLeftAction tensorModule isScalarTower_tensor

/-- The modules over `ℂ ⊗ ℂ` whose real dimension is a multiple of four. -/
def fourfold : ObjectProperty (FGModuleCat.{0} (ℂ ⊗[ℝ] ℂ)) := fun X => 4 ∣ Module.finrank ℝ X

/-- The tensor product of two modules is, as a vector space, their tensor product. -/
noncomputable def realEquiv (X Y : FGModuleCat.{0} ℂ) : X ⊗[ℝ] Y ≃ₗ[ℝ] tensorObj ℝ X Y :=
  { AddEquiv.refl (X ⊗[ℝ] Y) with
    map_smul' := fun c z => (algebraMap_smul (ℂ ⊗[ℝ] ℂ) c z).symm }

/-- The real dimension of a tensor product of complex vector spaces is a multiple of four. -/
theorem fourfold_tensorObj (X Y : FGModuleCat.{0} ℂ) : fourfold (tensorObj ℝ X Y) := by
  have h : ∀ Z : FGModuleCat.{0} ℂ, 2 ∣ Module.finrank ℝ Z := fun Z =>
    ⟨Module.finrank ℂ Z, by rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank]⟩
  change 4 ∣ Module.finrank ℝ (tensorObj ℝ X Y)
  rw [← (realEquiv X Y).finrank_eq, Module.finrank_tensorProduct]
  exact mul_dvd_mul (h X) (h Y)

/-- The tensor product of complex vector spaces over the reals, with values in the modules whose
real dimension is a multiple of four. -/
noncomputable def fourfoldBalanced : BalancedFunctor ℝ (FGModuleCat.{0} ℝ) (FGModuleCat.{0} ℂ)
    (FGModuleCat.{0} ℂ) fourfold.FullSubcategory :=
  (tensorBalanced ℝ ℂ ℂ).corestrict fourfold fourfold_tensorObj

/-- The endomorphism `i ⊗ i` of the tensor product of `ℂ` with itself. -/
noncomputable def double : tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ) ⟶
    tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ) :=
  tensorHom ℝ (Complex.I • 𝟙 _) (Complex.I • 𝟙 _)

/-- The values of `double` on pure tensors. -/
theorem double_tmul (x y : ℂ) :
    double.hom.hom (tensorObj.tmul ℝ (X := FGModuleCat.of ℂ ℂ) (Y := FGModuleCat.of ℂ ℂ) x y) =
      tensorObj.tmul ℝ (X := FGModuleCat.of ℂ ℂ) (Y := FGModuleCat.of ℂ ℂ)
        (Complex.I * x : ℂ) (Complex.I * y : ℂ) := rfl

/-- The endomorphism `i ⊗ i` is an involution. -/
theorem double_comp_double : double ≫ double = 𝟙 _ := by
  refine tensorObj_hom_ext ℝ fun x y => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ℂ, x' = x := ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ℂ, y' = y := ⟨y, rfl⟩
  change (Complex.I * (Complex.I * x)) ⊗ₜ[ℝ] (Complex.I * (Complex.I * y)) = x ⊗ₜ[ℝ] y
  rw [← mul_assoc, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_one_mul, TensorProduct.neg_tmul,
    TensorProduct.tmul_neg, neg_neg]

/-- The product of the real parts distinguishes `1 ⊗ 1` from the multiples of `i ⊗ i`. -/
theorem tmul_ne (c : ℝ) : (1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) ≠ c • (Complex.I ⊗ₜ[ℝ] Complex.I) := by
  intro h
  have := congrArg (LinearMap.mul' ℝ ℝ ∘ₗ TensorProduct.map Complex.reLm Complex.reLm) h
  simp at this

/-- The idempotent with the two-dimensional image on which `i ⊗ i` is the identity. -/
noncomputable def halfDouble : tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ) ⟶
    tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ) :=
  (2⁻¹ : ℝ) • (𝟙 _ + double)

/-- The endomorphism `halfDouble` is idempotent. -/
theorem halfDouble_comp_halfDouble : halfDouble ≫ halfDouble = halfDouble := by
  simp only [halfDouble, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, double_comp_double]
  module

/-- Twice `halfDouble` is the sum of the identity and `i ⊗ i`. -/
theorem halfDouble_add_halfDouble : halfDouble + halfDouble = 𝟙 _ + double := by
  rw [halfDouble]
  module

/-- The image of `halfDouble` is not of real dimension a multiple of four. -/
theorem not_fourfold_of_split {Z : FGModuleCat.{0} (ℂ ⊗[ℝ] ℂ)}
    (p : tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ) ⟶ Z)
    (q : Z ⟶ tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)) (hqp : q ≫ p = 𝟙 Z)
    (hpq : p ≫ q = halfDouble) : ¬ fourfold Z := by
  intro hZ
  obtain ⟨n, hn⟩ : 4 ∣ Module.finrank ℝ Z := hZ
  let e := realEquiv (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)
  have hX : Module.finrank ℝ (tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)) = 4 := by
    rw [← e.finrank_eq]
    exact (Module.finrank_tensorProduct ..).trans (by rw [Complex.finrank_real_complex])
  have : Module.Finite ℝ (tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)) :=
    Module.finite_of_finrank_pos (by rw [hX]; decide)
  let p' := p.hom.hom.restrictScalars ℝ
  let q' := q.hom.hom.restrictScalars ℝ
  have hp : Function.LeftInverse p' q' := fun z => congrArg (fun f => f.hom.hom z) hqp
  have : Module.Finite ℝ Z := Module.Finite.of_injective q' hp.injective
  have hd : q' (p' (e (1 ⊗ₜ 1))) + q' (p' (e (1 ⊗ₜ 1))) =
      e (1 ⊗ₜ 1) + double.hom.hom (e (1 ⊗ₜ 1)) :=
    congrArg (fun f => f.hom.hom (e (1 ⊗ₜ 1))) (hpq.symm ▸ halfDouble_add_halfDouble)
  have hI : double.hom.hom (e (1 ⊗ₜ 1)) = e (Complex.I ⊗ₜ Complex.I) := by
    have := double_tmul 1 1
    rw [mul_one] at this
    exact this
  have hle : Module.finrank ℝ Z ≤ 4 :=
    hX ▸ LinearMap.finrank_le_finrank_of_injective hp.injective
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have : Subsingleton Z := Module.finrank_zero_iff.1 hn
    rw [Subsingleton.elim (p' _) 0, map_zero, add_zero, hI, ← map_add] at hd
    refine tmul_ne (-1) ?_
    rw [neg_one_smul, eq_neg_iff_add_eq_zero]
    exact (LinearEquiv.map_eq_zero_iff e).1 hd.symm
  · have hq : Function.Surjective q' :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hn.trans hX.symm)).1 hp.injective
    rw [hp.rightInverse_of_surjective hq, hI, add_right_inj] at hd
    exact tmul_ne 1 ((e.injective hd).trans (one_smul ℝ _).symm)

/-- The tensor product of complex vector spaces over the reals, as a functor to the modules over
`ℂ ⊗ ℂ` whose real dimension is a multiple of four, does not factor through all modules. -/
theorem isEmpty_postcomp_iso (G : FGModuleCat.{0} (ℂ ⊗[ℝ] ℂ) ⥤ fourfold.FullSubcategory)
    (hG : IsRightExactLinear ℝ G) :
    IsEmpty ((tensorBalanced ℝ ℂ ℂ).postcomp G hG ≅ fourfoldBalanced) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨_, _, _⟩ := hG
  have hn : IsNoetherianRing (ℂ ⊗[ℝ] ℂ) := IsNoetherianRing.of_finite ℝ _
  let X := tensorObj ℝ (FGModuleCat.of ℂ ℂ) (FGModuleCat.of ℂ ℂ)
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split X halfDouble
    halfDouble_comp_halfDouble
  let a : G.obj X ≅ ⟨X, fourfold_tensorObj _ _⟩ :=
    ((BalancedFunctor.functorIso φ).app (FGModuleCat.of ℂ ℂ)).app (FGModuleCat.of ℂ ℂ)
  have hD : G.map double ≫ a.hom = a.hom ≫ ObjectProperty.homMk double := by
    let I : FGModuleCat.of ℂ ℂ ⟶ FGModuleCat.of ℂ ℂ := Complex.I • 𝟙 _
    let f : X ⟶ X := tensorHom ℝ I (𝟙 _)
    let g : X ⟶ X := tensorHom ℝ (𝟙 _) I
    have hf : G.map f ≫ a.hom = a.hom ≫ ObjectProperty.homMk f :=
      congrArg (fun t => t.app (FGModuleCat.of ℂ ℂ))
        ((BalancedFunctor.functorIso φ).hom.naturality I)
    have hg : G.map g ≫ a.hom = a.hom ≫ ObjectProperty.homMk g :=
      ((BalancedFunctor.functorIso φ).hom.app (FGModuleCat.of ℂ ℂ)).naturality I
    have hd : double = f ≫ g := tensorObj_hom_ext ℝ fun x y => rfl
    rw [hd, G.map_comp, Category.assoc, hg, reassoc_of% hf]
    rfl
  have hE : G.map halfDouble ≫ a.hom = a.hom ≫ ObjectProperty.homMk halfDouble := by
    rw [halfDouble, G.map_smul, G.map_add, G.map_id, Linear.smul_comp, Preadditive.add_comp, hD,
      Category.id_comp]
    have : (ObjectProperty.homMk ((2⁻¹ : ℝ) • (𝟙 X + double)) :
        (⟨X, fourfold_tensorObj _ _⟩ : fourfold.FullSubcategory) ⟶ ⟨X, fourfold_tensorObj _ _⟩) =
        (2⁻¹ : ℝ) • (𝟙 _ + ObjectProperty.homMk double) := rfl
    rw [this, Linear.comp_smul, Preadditive.comp_add, Category.comp_id]
  refine not_fourfold_of_split (a.inv ≫ G.map e).hom (G.map i ≫ a.hom).hom ?_ ?_ (G.obj Y).property
  · change (G.map i ≫ a.hom).hom ≫ (a.inv ≫ G.map e).hom = (𝟙 (G.obj Y) : _).hom
    rw [← ObjectProperty.FullSubcategory.comp_hom]
    simp [← G.map_comp, hie]
  · rw [← ObjectProperty.FullSubcategory.comp_hom, Category.assoc, ← G.map_comp_assoc, hei, hE,
      Iso.inv_hom_id_assoc]
    rfl

/-- Composition with the tensor product of complex vector spaces over the reals is not an
equivalence onto the balanced functors to the modules over `ℂ ⊗ ℂ` whose real dimension is a
multiple of four. -/
theorem not_isEquivalence_postcompFunctor_fourfold :
    ¬ ((tensorBalanced ℝ ℂ ℂ).postcompFunctor fourfold.FullSubcategory).IsEquivalence := by
  intro h
  let T := (tensorBalanced ℝ ℂ ℂ).postcompFunctor fourfold.FullSubcategory
  let G := T.objPreimage fourfoldBalanced
  exact (isEmpty_postcomp_iso G.obj G.property).false (T.objObjPreimageIso fourfoldBalanced)

end FiniteModules

end TensorCat
