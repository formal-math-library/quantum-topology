import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Restriction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.FamilyExtension

/-!
# The exchange of two families

Let `τ` be an isomorphism of the total spaces of two families and let `W` be the part off the
central fibre. If neither module has a submodule or a quotient supported on the central fibre, an
isomorphism on `W` between one of them and the inverse image of the other extends uniquely: this
carries the exchange of two modifications at distinct points to the central fibre.

## Main results

* `LanglandsSatake.existsUnique_hom_restrict_eq`: maps given on an open subscheme extend.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry Opposite
  TopologicalSpace

open ClassicalLanglands

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [CommRing k]

section Adjunction

/-- If a functor `F` makes the unit of an adjunction invertible, is faithful on maps into its
target and has unique lifts of maps, then so has the left adjoint. -/
private theorem existsUnique_map_eq_of_unit {A B C : Type*} [Category A] [Category B] [Category C]
    {L : A ⥤ C} {P : C ⥤ A} (adj : L ⊣ P) {F : A ⥤ B} {M N : A}
    (hinj : ∀ f g : M ⟶ P.obj (L.obj N), F.map f = F.map g → f = g)
    (hη : IsIso (F.map (adj.unit.app N)))
    (hext : ∀ ψ : F.obj M ⟶ F.obj N, ∃! f : M ⟶ N, F.map f = ψ) (φ : L.obj M ⟶ L.obj N) :
    ∃! f : M ⟶ N, L.map f = φ := by
  let g := adj.homEquiv _ _ φ
  have key (f : M ⟶ N) : F.map f = F.map g ≫ inv (F.map (adj.unit.app N)) ↔ L.map f = φ := by
    have h : L.map f = φ ↔ f ≫ adj.unit.app N = g := by
      rw [← (adj.homEquiv _ _).apply_eq_iff_eq, adj.homEquiv_unit, ← adj.unit_naturality]
    rw [h, IsIso.eq_comp_inv, ← F.map_comp]
    exact ⟨hinj _ _, congrArg _⟩
  obtain ⟨f, hf, huniq⟩ := hext (F.map g ≫ inv (F.map (adj.unit.app N)))
  exact ⟨f, (key f).1 hf, fun f' hf' => huniq f' ((key f').2 hf')⟩

variable {X : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W : X.Opens}
  {M N : SheafOfModules.{u} R} {C : Type*} [Category C]

/-- If the unit of an adjunction is invertible over `W` and maps over `W` extend uniquely, then so
do maps between the images under the left adjoint. -/
theorem existsUnique_map_eq_of_adjunction {L : SheafOfModules.{u} R ⥤ C}
    {P : C ⥤ SheafOfModules.{u} R} (adj : L ⊣ P)
    (hinj : ∀ U : X.Opens, Function.Injective
      ((P.obj (L.obj N)).val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hη : IsIso ((SheafOfModules.overFunctor _ W).map (adj.unit.app N)))
    (hext : ∀ ψ : M.over W ⟶ N.over W,
      ∃! f : M ⟶ N, (SheafOfModules.overFunctor _ W).map f = ψ)
    (φ : L.obj M ⟶ L.obj N) : ∃! f : M ⟶ N, L.map f = φ :=
  existsUnique_map_eq_of_unit adj (fun _ _ => hom_ext_of_over hinj) hη hext φ

end Adjunction

section Open

variable {V X : Over (Spec (CommRingCat.of k))} (j : V ⟶ X) [IsOpenImmersion j.left]
  {W : X.left.Opens} (hj : j.left.opensRange = W)

include hj

/-- The sections of a direct image from `W` are those on `W`. -/
theorem bijective_res_pushforwardDModules (N : SheafOfModules.{u} (differentialOperatorSheaf V))
    (U : X.left.Opens) :
    Function.Bijective (((pushforwardDModules j).obj N).val.map
      (homOfLE (inf_le_left : U ⊓ W ≤ U)).op) := by
  have h : IsIso ((Opens.map j.left.base).map (homOfLE (inf_le_left : U ⊓ W ≤ U))) :=
    ⟨homOfLE (fun x hx => ⟨hx, hj ▸ ⟨x, rfl⟩⟩), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ConcreteCategory.bijective_of_isIso (N.val.presheaf.map
    ((Opens.map j.left.base).map (homOfLE (inf_le_left : U ⊓ W ≤ U))).op)

/-- Inside `W` a module is the direct image of its restriction. -/
theorem isIso_overFunctor_map_unit (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsIso ((SheafOfModules.overFunctor _ W).map
      ((restrictDModulesAdjunction j).unit.app N)) := by
  set η := (SheafOfModules.overFunctor _ W).map
    ((restrictDModulesAdjunction j).unit.app N)
  have (T : (Over W)ᵒᵖ) : IsIso (η.val.app T) := by
    have hT : T.unop.left ≤ j.left.opensRange := hj.symm ▸ leOfHom T.unop.hom
    have h : IsIso (j.left.opensFunctorAdjunction.counit.app T.unop.left) :=
      ⟨homOfLE (fun x hx => by
          obtain ⟨y, rfl⟩ := hT hx
          exact ⟨y, hx, rfl⟩), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ConcreteCategory.bijective_of_isIso (N.val.presheaf.map
      (j.left.opensFunctorAdjunction.counit.app T.unop.left).op)
  have : IsIso ((SheafOfModules.forget _).map η) :=
    (PresheafOfModules.isoMk (fun T => asIso (η.val.app T))
      fun {_ _} i => η.val.naturality i).isIso_hom
  exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

variable (hW : ∀ U : X.left.Opens, IsAffineOpen U → IsCompact ((U ⊓ W : X.left.Opens) : Set X.left))
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

include hW

/-- **Maps given on an open subscheme extend uniquely**, into a module without sections off it
from one without quotients off it. -/
theorem existsUnique_hom_restrict_eq (hMq : isQuasicoherentDModule X M)
    (hNq : isQuasicoherentDModule X N)
    (hN : ∀ U : X.left.Opens, Function.Injective
      (N.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (hM : ∀ (Q : SheafOfModules.{u} (differentialOperatorSheaf X)) (p : M ⟶ Q), Epi p →
      isQuasicoherentDModule X Q → IsZero (Q.over W) → IsZero Q)
    (φ : (restrictDModules j).obj M ⟶ (restrictDModules j).obj N) :
    ∃! f : M ⟶ N, (restrictDModules j).map f = φ :=
  existsUnique_map_eq_of_adjunction (restrictDModulesAdjunction j)
    (fun U => (bijective_res_pushforwardDModules j hj _ U).injective)
    (isIso_overFunctor_map_unit j hj N) (existsUnique_hom_over_eq hW hMq hNq hN hM) φ

end Open

section Iso

variable {X Y : Over (Spec (CommRingCat.of k))} (τ : X ⟶ Y) [IsIso τ.left]
  {W : Y.left.Opens} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- The restriction along an isomorphism has no section off the preimage of `W` if the module has
none off `W`. -/
theorem injective_res_restrictDModules
    (hM : ∀ U : Y.left.Opens, Function.Injective
      (M.val.map (homOfLE (inf_le_left : U ⊓ W ≤ U)).op))
    (U : X.left.Opens) :
    Function.Injective (((restrictDModules τ).obj M).val.map
      (homOfLE (inf_le_left : U ⊓ τ.left ⁻¹ᵁ W ≤ U)).op) := fun a b h => by
  refine hM (τ.left ''ᵁ U) ?_
  have hle : τ.left ''ᵁ U ⊓ W ≤ τ.left ''ᵁ (U ⊓ τ.left ⁻¹ᵁ W) := fun x ⟨⟨y, hy, hyx⟩, hx⟩ =>
    ⟨y, ⟨hy, show τ.left.base y ∈ W from hyx.symm ▸ hx⟩, hyx⟩
  have hrec : ∀ c, M.val.presheaf.map (homOfLE hle).op (M.val.presheaf.map
      (homOfLE (τ.left.image_mono (inf_le_left : U ⊓ τ.left ⁻¹ᵁ W ≤ U))).op c) =
        M.val.presheaf.map (homOfLE (inf_le_left : τ.left ''ᵁ U ⊓ W ≤ τ.left ''ᵁ U)).op c :=
    fun c => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
  exact ((hrec a).symm.trans (congrArg (M.val.presheaf.map (homOfLE hle).op) h)).trans (hrec b)

end Iso

end SatakePackage.LanglandsSatake

end
