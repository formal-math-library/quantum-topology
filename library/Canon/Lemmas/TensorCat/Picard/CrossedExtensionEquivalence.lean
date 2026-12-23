/-
Equivalence of braided G-crossed extensions is symmetric and transitive.
-/
import Canon.TensorCat.Picard.CrossedExtension
import Canon.Lemmas.TensorCat.GCrossed.Equivalence

/-!
# Equivalence of braided G-crossed extensions is symmetric and transitive

* `TensorCat.BraidedGCrossed.Hom.exists_inverse`: a functor of braided `G`-crossed categories
  that is an equivalence of categories has a quasi-inverse functor of braided `G`-crossed
  categories, by a monoidal isomorphism compatible with the actions.
* `TensorCat.BraidedGCrossedExtension.IsEquivalent.symm`, `.trans`: equivalence of extensions is
  symmetric and transitive.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w w' v v' u u'

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D}

/-- A functor of braided `G`-crossed categories that is an equivalence has a quasi-inverse
functor of braided `G`-crossed categories, the isomorphism with the identity being monoidal and
compatible with the actions. -/
theorem Hom.exists_inverse (F : Hom S S') [F.functor.IsEquivalence] :
    ∃ F' : Hom S' S, F'.functor.IsEquivalence ∧
      ∃ u : F.functor ⋙ F'.functor ≅ 𝟭 C, NatTrans.IsMonoidal u.hom ∧
        ∀ (g : G) (X : C), (F'.η g).hom.app (F.functor.obj X) ≫ (S.action.F g).map (u.hom.app X) =
          F'.functor.map ((F.η g).inv.app X) ≫ u.hom.app ((S.action.F g).obj X) := by
  obtain ⟨F₀, hT, hdeg, η, hη, hγ, hc⟩ := F
  obtain ⟨e, rfl⟩ : ∃ e : C ≌ D, e.functor = F₀ := ⟨F₀.asEquivalence, rfl⟩
  have := hT.additive
  have := hT.linear
  let _ := e.inverseMonoidal
  have := isMonoidal_inverseMonoidal e
  have := hη
  refine ⟨⟨e.inverse, IsTensorFunctor.of_isEquivalence e.inverse, component_inverse_obj hdeg,
    Equivariant.inverseComparison e η, fun g => inferInstance,
    Equivariant.CompatibleWithγ.inverse hγ,
    inverse_map_braiding η hdeg (component_inverse_obj hdeg) hc⟩,
    inferInstance, e.unitIso.symm, inferInstanceAs (NatTrans.IsMonoidal e.unitIso.inv),
    fun g X => ?_⟩
  have n := (η g).inv.naturality (e.unit.app X)
  dsimp at n
  dsimp
  rw [Equivariant.inverseComparison_hom_app, e.counitInv_app_functor]
  simp only [Category.assoc]
  rw [← e.inverse.map_comp_assoc, n, e.inverse.map_comp_assoc]
  simp

end BraidedGCrossed

namespace BraidedGCrossedExtension

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  {E E' E'' : BraidedGCrossedExtension k G C}

/-- Equivalence of braided `G`-crossed extensions is transitive. -/
theorem IsEquivalent.trans (h : E.IsEquivalent E') (h' : E'.IsEquivalent E'') :
    E.IsEquivalent E'' := by
  obtain ⟨F, hF, θ, hθ⟩ := h
  obtain ⟨F', hF', θ', hθ'⟩ := h'
  refine ⟨F.comp F', inferInstanceAs (F.functor ⋙ F'.functor).IsEquivalence,
    (Functor.associator _ F.functor F'.functor).symm ≪≫
      Functor.isoWhiskerRight θ F'.functor ≪≫ θ', ?_⟩
  exact inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ F.functor F'.functor).inv ≫
      Functor.whiskerRight θ.hom F'.functor ≫ θ'.hom))

/-- Equivalence of braided `G`-crossed extensions is symmetric. -/
theorem IsEquivalent.symm (h : E.IsEquivalent E') : E'.IsEquivalent E := by
  obtain ⟨F, hF, θ, hθ⟩ := h
  obtain ⟨F', hF', u, hu, -⟩ := F.exists_inverse
  refine ⟨F', hF', Functor.isoWhiskerRight θ.symm F'.functor ≪≫
    Functor.associator _ F.functor F'.functor ≪≫
      Functor.isoWhiskerLeft _ u ≪≫ Functor.rightUnitor _, ?_⟩
  exact inferInstanceAs (NatTrans.IsMonoidal
    (Functor.whiskerRight θ.inv F'.functor ≫ (Functor.associator _ F.functor F'.functor).hom ≫
      Functor.whiskerLeft _ u.hom ≫ (Functor.rightUnitor _).hom))

end BraidedGCrossedExtension

end TensorCat
