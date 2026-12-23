import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Center.Rigid
import Canon.Other.Proofs.Lemmas.Category.Center.Projector
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple

/-!
# Semisimplicity of the Drinfeld centre

The centre of a fusion category over an algebraically closed field is semisimple once the sum
of the products of the left and right traces of isomorphisms of the simple objects with their
double duals is nonzero.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

/-- In a semisimple abelian category every morphism has a generalised inverse. -/
theorem exists_generalisedInverse {C : Type u} [Category.{v} C] [Abelian C]
    [IsSemisimpleCategory C] {A B : C} (f : A ⟶ B) : ∃ g : B ⟶ A, f ≫ g ≫ f = f := by
  obtain ⟨r₁, hr₁⟩ := exists_retract_of_epi (Abelian.factorThruImage f)
  obtain ⟨r₂, hr₂⟩ := exists_retract_of_mono (Abelian.image.ι f)
  refine ⟨r₂.r ≫ r₁.i, ?_⟩
  have hf : r₁.r ≫ r₂.i = f := by rw [hr₁, hr₂, Abelian.image.fac]
  calc f ≫ (r₂.r ≫ r₁.i) ≫ f = (r₁.r ≫ r₂.i) ≫ (r₂.r ≫ r₁.i) ≫ (r₁.r ≫ r₂.i) := by rw [hf]
    _ = r₁.r ≫ r₂.i := by simp
    _ = f := hf

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

instance finite_hom_drinfeldCenter (X Y : DrinfeldCenter C) : Module.Finite k (X ⟶ Y) :=
  Module.Finite.of_injective ((DrinfeldCenter.forget C).mapLinearMap k)
    (DrinfeldCenter.forget C).map_injective

namespace DrinfeldCenter

variable [IsAlgClosed k] [Finite (SimpleClass C)]
  {ψ : ∀ s : SimpleClass C, s.rep ≅ ((s.repᘁ)ᘁ : C)}

/-- If the sum over the simple classes of left times right dimension is nonzero, every morphism
of the centre has a generalised inverse. -/
theorem exists_generalisedInverse (δ e : SimpleClass C → k)
    (hδ : ∀ s, rightQuantumTrace (ψ s).inv = δ s • 𝟙 (𝟙_ C))
    (he : ∀ s, leftQuantumTrace (ψ s).hom = e s • 𝟙 (𝟙_ C))
    (hD : ∑ᶠ s, δ s * e s ≠ 0) {X Y : DrinfeldCenter C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  cases nonempty_fintype (SimpleClass C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := fun h =>
    (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h]))
  have : IsSemisimpleCategory C :=
    IsMultifusionCategory.toIsSemisimpleCategory (k := k)
  exact exists_pseudoInverse (isSplittingFamily_simpleRep k) h1 hδ e he
    (by rwa [← finsum_eq_sum_of_fintype]) (fun g => Canon.exists_generalisedInverse g) f

/-- The centre is semisimple if the dimension of `C` is nonzero. -/
theorem isSemisimpleCategory [IsIdempotentComplete (DrinfeldCenter C)]
    (δ e : SimpleClass C → k)
    (hδ : ∀ s, rightQuantumTrace (ψ s).inv = δ s • 𝟙 (𝟙_ C))
    (he : ∀ s, leftQuantumTrace (ψ s).hom = e s • 𝟙 (𝟙_ C))
    (hD : ∑ᶠ s, δ s * e s ≠ 0) : IsSemisimpleCategory (DrinfeldCenter C) :=
  isSemisimpleCategory_of_generalisedInverse k fun f =>
    exists_generalisedInverse k δ e hδ he hD f

end DrinfeldCenter

end Canon
