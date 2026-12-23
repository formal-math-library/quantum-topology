import Canon.Lemmas.Semisimple.BiadditiveExtension
import Canon.Lemmas.Semisimple.FamilyEquivalence
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Simples
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Multifusion categories with the same fusion data are linearly equivalent

Let `C` and `D` be multifusion categories over an algebraically closed field `k` and
`σ : SimpleClass C ≃ SimpleClass D` a bijection between their classes of simple objects that
preserves the fusion multiplicities and the multiplicities of the simple objects in the unit
object.  `TensorCat.Ocneanu.exists_equivalence_of_simpleClass_equiv` gives a `k`-linear
equivalence `F : C ⥤ D` together with isomorphisms `F X ⊗ F Y ≅ F (X ⊗ Y)`, natural in `X` and
`Y`, and an isomorphism `𝟙 ≅ F 𝟙`.  No compatibility of these isomorphisms with the
associativity and unit constraints is claimed: the constraints of `D` are transported along
them to other constraints on the tensor product of `C`.

The equivalence sends the representative of a class `a` to an object isomorphic to the
representative of `σ a` (`CategoryTheory.Semisimple.exists_equivalence_of_families`); the
objects `F a ⊗ F b` and `F (a ⊗ b)` then contain every simple object with the same multiplicity
and are isomorphic; any choice of isomorphisms at the pairs of representatives is natural with
respect to the morphisms between representatives, which are scalars, and extends to all pairs of
objects (`CategoryTheory.Semisimple.exists_natIso_of_decomposition`).
-/

namespace TensorCat.Ocneanu

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
  CategoryTheory.Prod

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsMultifusion k C]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsMultifusion k D]

/-- **Linear equivalence matching the tensor products.**  Two multifusion categories with the
same fusion multiplicities and the same multiplicities of the simple objects in the unit object
are equivalent as linear categories, by an equivalence `F` with isomorphisms
`F X ⊗ F Y ≅ F (X ⊗ Y)`, natural in `X` and `Y`, and `𝟙 ≅ F 𝟙`. -/
theorem exists_equivalence_of_simpleClass_equiv (σ : SimpleClass C ≃ SimpleClass D)
    (hσ : ∀ a b c : SimpleClass C,
      fusionCoeff k (σ a).out (σ b).out (σ c).out = fusionCoeff k a.out b.out c.out)
    (hunit : ∀ a : SimpleClass C,
      Module.finrank k ((σ a).out ⟶ 𝟙_ D) = Module.finrank k (a.out ⟶ 𝟙_ C)) :
    ∃ (F : C ⥤ D) (_ : F.Additive) (_ : F.Linear k) (_ : F.IsEquivalence)
      (μ : ∀ X Y : C, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y)),
      (∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
        (F.map f ⊗ₘ F.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ F.map (f ⊗ₘ g)) ∧
      Nonempty (𝟙_ D ≅ F.obj (𝟙_ C)) := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  -- the two families of simple objects, indexed by the classes of `C`
  let X : SimpleClass C → C := fun a => a.out
  let Y : SimpleClass C → D := fun a => (σ a).out
  have oX : HomOrthogonal X := SimpleClass.homOrthogonal_out
  have oY : HomOrthogonal Y :=
    (SimpleClass.homOrthogonal_out (C := D)).comp_of_injective σ.injective
  have hX : ∀ a, Function.Bijective (algebraMap k (End (X a))) := fun a =>
    IsLocallyFinite.bijective_algebraMap_end k a.out
  have hY : ∀ a, Function.Bijective (algebraMap k (End (Y a))) := fun a =>
    IsLocallyFinite.bijective_algebraMap_end k (σ a).out
  have hsY : ∀ a (f : Y a ⟶ Y a), ∃ c : k, f = c • 𝟙 (Y a) := fun a f => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq (hY a) f
    exact ⟨c, hc.symm⟩
  have h0Y : ∀ a, 𝟙 (Y a) ≠ 0 := fun a => id_ne_zero_of_bijective_algebraMap (hY a)
  have dX : ∀ Z : C, Nonempty (Decomposition X Z) := nonempty_decomposition_out k
  have dY : ∀ Z : D, Nonempty (Decomposition Y Z) := fun Z => by
    obtain ⟨d⟩ := nonempty_decomposition_out k Z
    exact ⟨d.mapIso σ.symm fun b =>
      eqToIso (congrArg SimpleClass.out (σ.apply_symm_apply b).symm)⟩
  -- the linear equivalence
  obtain ⟨F, hA, hL, hF⟩ := exists_equivalence_of_families oX hX Y oY hY dX dY
  -- it preserves the multiplicities of the simple objects
  have hmult : ∀ (c : SimpleClass C) (Z : C),
      Module.finrank k (Y c ⟶ F.functor.obj Z) = Module.finrank k (c.out ⟶ Z) := fun c Z =>
    ((LinearEquiv.ofBijective (F.functor.mapLinearMap k (X := c.out) (Y := Z))
      ⟨F.functor.map_injective, F.functor.map_surjective⟩).trans
      (Linear.homCongr k (hF c).some (Iso.refl _))).finrank_eq.symm
  -- the isomorphisms at the simple objects
  have hJ : ∀ a b : SimpleClass C,
      Nonempty (F.functor.obj a.out ⊗ F.functor.obj b.out ≅ F.functor.obj (a.out ⊗ b.out)) := by
    intro a b
    obtain ⟨d⟩ := dY (F.functor.obj a.out ⊗ F.functor.obj b.out)
    obtain ⟨d'⟩ := dY (F.functor.obj (a.out ⊗ b.out))
    refine d.nonempty_iso_of_finrank_hom_eq d' oY hsY h0Y fun c => ?_
    rw [hmult, (Linear.homCongr k (Iso.refl (Y c)) ((hF a).some ⊗ᵢ (hF b).some)).finrank_eq]
    exact hσ a b c
  have hε : Nonempty (𝟙_ D ≅ F.functor.obj (𝟙_ C)) := by
    obtain ⟨d⟩ := dY (𝟙_ D)
    obtain ⟨d'⟩ := dY (F.functor.obj (𝟙_ C))
    exact d.nonempty_iso_of_finrank_hom_eq d' oY hsY h0Y fun c => by rw [hmult, hunit]
  -- the two functors of two variables
  let P : C × C ⥤ D := F.functor.prod F.functor ⋙ tensor D
  let Q : C × C ⥤ D := tensor C ⋙ F.functor
  have hP : IsBiadditive P :=
    ⟨fun f f' g => by simp [P, MonoidalPreadditive.add_tensor],
      fun f g g' => by simp [P, MonoidalPreadditive.tensor_add]⟩
  have hQ : IsBiadditive Q :=
    ⟨fun f f' g => by simp [Q, MonoidalPreadditive.add_tensor],
      fun f g g' => by simp [Q, MonoidalPreadditive.tensor_add]⟩
  obtain ⟨τ, -⟩ := exists_natIso_of_decomposition dX dX hP hQ (fun a b => (hJ a b).some) (by
    intro a a' b b' u v
    by_cases ha : a = a'
    · subst ha
      by_cases hb : b = b'
      · subst hb
        obtain ⟨c, rfl⟩ := exists_smul_id_eq (hX a) u
        obtain ⟨c', rfl⟩ := exists_smul_id_eq (hX b) v
        simp [P, Q, X, tensorHom_def]
      · obtain rfl : v = 0 := oX.eq_zero hb v
        simp [P, Q, MonoidalPreadditive.tensor_zero]
    · obtain rfl : u = 0 := oX.eq_zero ha u
      simp [P, Q, MonoidalPreadditive.zero_tensor])
  exact ⟨F.functor, hA, hL, inferInstance, fun Z Z' => τ.app (Z, Z'),
    fun f g => τ.hom.naturality (f ×ₘ g), hε⟩

end TensorCat.Ocneanu
