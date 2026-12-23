/-
The de-equivariantization of a fusion category is a fusion category.
-/
import Canon.Lemmas.TensorCat.Gauging.CrossedBraiding
import Canon.Lemmas.TensorCat.Gauging.ModuleCategory

/-!
# Fusion categories of modules over the regular algebra

Let `T` be a central functor from the representations of a finite group `G` to a fusion category
`D` and let the modules over its algebra `A` carry a relative tensor product.  That tensor
product is linear in each variable, the endomorphisms of its unit are the scalars as soon as the
points of `A` are the multiples of the unit, and, once it is rigid, the category of modules is a
fusion category.
-/

noncomputable section

universe v₁ u₁ u

open CategoryTheory MonoidalCategory MonObj Limits
open CategoryTheory.Separable

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]
  [Linear k D] [MonoidalLinear k D] {T : CentralFunctor (Rep.FinDim k G) D}
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]

/-- The tensor product of a relative tensor product on modules is linear in each variable. -/
theorem monoidalLinear_of_isRelativeTensor
    (h : T.IsRelativeTensor inferInstance inferInstance)
    [MonoidalPreadditive (Mod D T.regularAlgebra.X)] :
    MonoidalLinear k (Mod D T.regularAlgebra.X) := by
  have hl : ∀ {M M' : Mod D T.regularAlgebra.X} (f : M ⟶ M') (N : Mod D T.regularAlgebra.X),
      proj T M N ≫ (f ▷ N).hom = f.hom ▷ N.X ≫ proj T M' N := fun f N =>
    (Functor.LaxMonoidal.μ_natural_left (Mod.forget (D := D) T.regularAlgebra.X) f N).symm
  have hr : ∀ (M : Mod D T.regularAlgebra.X) {N N' : Mod D T.regularAlgebra.X} (f : N ⟶ N'),
      proj T M N ≫ (M ◁ f).hom = M.X ◁ f.hom ≫ proj T M N' := fun M _ _ f =>
    (Functor.LaxMonoidal.μ_natural_right (Mod.forget (D := D) T.regularAlgebra.X) M f).symm
  refine
    { whiskerLeft_smul := fun X Y Z r f => Mod.hom_ext _ _ <| proj_hom_ext h _ _ ?_
      smul_whiskerRight := fun r {Y Z} f X => Mod.hom_ext _ _ <| proj_hom_ext h _ _ ?_ }
  · change proj T X Y ≫ (X ◁ (r • f)).hom = proj T X Y ≫ (r • (X ◁ f).hom)
    rw [Linear.comp_smul, hr, hr]
    exact (congrArg (· ≫ _) (MonoidalLinear.whiskerLeft_smul X.X r f.hom)).trans
      (Linear.smul_comp _ _ _ r _ _)
  · change proj T Y X ≫ ((r • f) ▷ X).hom = proj T Y X ≫ (r • (f ▷ X).hom)
    rw [Linear.comp_smul, hl, hl]
    exact (congrArg (· ≫ _) (MonoidalLinear.smul_whiskerRight r f.hom X.X)).trans
      (Linear.smul_comp _ _ _ r _ _)

omit [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal] in
/-- An endomorphism of the regular module is determined by its value at the unit. -/
theorem regular_hom_ext {f f' : Mod.regular T.regularAlgebra.X ⟶ Mod.regular T.regularAlgebra.X}
    (hf : η[T.regularAlgebra.X] ≫ f.hom = η[T.regularAlgebra.X] ≫ f'.hom) : f = f' := by
  have key : ∀ g : T.regularAlgebra.X ⟶ T.regularAlgebra.X,
      μ[T.regularAlgebra.X] ≫ g = T.regularAlgebra.X ◁ g ≫ μ[T.regularAlgebra.X] →
        g = (ρ_ T.regularAlgebra.X).inv ≫
          T.regularAlgebra.X ◁ (η[T.regularAlgebra.X] ≫ g) ≫ μ[T.regularAlgebra.X] :=
    fun g hg => by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hg, MonObj.mul_one_assoc,
        Iso.inv_hom_id_assoc]
  have h : ∀ e : Mod.regular T.regularAlgebra.X ⟶ Mod.regular T.regularAlgebra.X,
      e.hom = (ρ_ T.regularAlgebra.X).inv ≫
        T.regularAlgebra.X ◁ (η[T.regularAlgebra.X] ≫ e.hom) ≫ μ[T.regularAlgebra.X] :=
    fun e => key e.hom e.isModHom.smul_hom
  exact Mod.hom_ext _ _ ((h f).trans ((congrArg
    (fun x => (ρ_ T.regularAlgebra.X).inv ≫ T.regularAlgebra.X ◁ x ≫ μ[T.regularAlgebra.X])
      hf).trans (h f').symm))

/-- The endomorphisms of the unit module are the scalars when the points of `A` are the
multiples of its unit. -/
theorem unit_end_of_isRelativeTensor (h : T.IsRelativeTensor inferInstance inferInstance)
    (hconn : Function.Bijective fun a : k => a • η[T.regularAlgebra.X]) :
    Function.Bijective (algebraMap k (End (𝟙_ (Mod D T.regularAlgebra.X)))) := by
  obtain ⟨u, -⟩ := h.1
  have hreg : Function.Bijective fun a : k => a • 𝟙 (Mod.regular T.regularAlgebra.X) := by
    constructor
    · intro a b hab
      refine hconn.1 ?_
      have h' := congrArg (fun f => η[T.regularAlgebra.X] ≫ Mod.Hom.hom f) hab
      change η[T.regularAlgebra.X] ≫ (a • 𝟙 T.regularAlgebra.X) =
        η[T.regularAlgebra.X] ≫ (b • 𝟙 T.regularAlgebra.X) at h'
      rwa [Linear.comp_smul, Linear.comp_smul, Category.comp_id] at h'
    · intro f
      obtain ⟨a, ha⟩ := hconn.2 (η[T.regularAlgebra.X] ≫ f.hom)
      refine ⟨a, regular_hom_ext (Eq.trans ?_ ha)⟩
      change η[T.regularAlgebra.X] ≫ (a • 𝟙 T.regularAlgebra.X) = _
      rw [Linear.comp_smul, Category.comp_id]
  have hcomp : ∀ a : k, algebraMap k (End (𝟙_ (Mod D T.regularAlgebra.X))) a =
      u.inv ≫ (a • 𝟙 (Mod.regular T.regularAlgebra.X)) ≫ u.hom := fun a => by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
    exact Algebra.algebraMap_eq_smul_one a
  constructor
  · intro a b hab
    refine hreg.1 ?_
    have h' := congrArg (fun f : 𝟙_ (Mod D T.regularAlgebra.X) ⟶ _ => u.hom ≫ f ≫ u.inv)
      ((hcomp a).symm.trans (hab.trans (hcomp b)))
    simpa using h'
  · intro f
    obtain ⟨a, ha⟩ := hreg.2 (u.hom ≫ f ≫ u.inv)
    refine ⟨a, (hcomp a).trans ?_⟩
    simp only at ha
    simp [ha]

/-- The modules over the regular algebra in a fusion category form a fusion category for a
relative tensor product that is rigid, when the points of the algebra are the scalars. -/
theorem isFusion_mod_of_rigid [IsFusion k D]
    (h : T.IsRelativeTensor inferInstance inferInstance)
    (hconn : Function.Bijective fun a : k => a • η[T.regularAlgebra.X])
    (hrigid : Nonempty (RigidCategory (Mod D T.regularAlgebra.X))) :
    IsFusion k (Mod D T.regularAlgebra.X) := by
  have hbi : HasFiniteBiproducts D := IsLocallyFinite.hasFiniteBiproducts k D
  have hic : IsIdempotentComplete D := by
    let := IsLocallyFinite.toAbelian k D
    infer_instance
  have : HasFiniteBiproducts (Mod D T.regularAlgebra.X) := hasFiniteBiproducts_mod
  have : IsIdempotentComplete (Mod D T.regularAlgebra.X) := Mod.isIdempotentComplete_of _
  obtain ⟨n, S, hS⟩ := exists_generators_mod (A := T.regularAlgebra.X) k
  obtain ⟨s, hs⟩ := sep_D T
  classical
  let := Fintype.ofFinite G
  have hmp := monoidalPreadditive_of_isRelativeTensor h
  exact SemisimpleAbelian.isFusion_of_regular k
    (fun f => exists_comp_comp_eq_mod (A := T.regularAlgebra.X) (s := s) hs
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f)
    (finite_hom_mod k fun X Y => IsLocallyFinite.finite_hom X Y) S hS hrigid hmp
    (monoidalLinear_of_isRelativeTensor h) (unit_end_of_isRelativeTensor h hconn)

end TensorCat.Gauging
