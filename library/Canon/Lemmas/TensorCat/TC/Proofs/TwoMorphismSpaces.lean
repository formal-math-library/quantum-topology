/-
The spaces of 2-morphisms of two presentations of the 3-category of finite tensor categories.
-/
import Canon.Lemmas.HigherCat.Proofs.DiscreteHomNerve
import Canon.Lemmas.TensorCat.TC.Comparison
import Canon.Lemmas.TensorCat.TC.Proofs.ThreeCategory

/-!
# The complete Segal spaces of 2-morphisms of two presentations

In any two presentations of the 3-category of finite tensor categories the complete Segal spaces of
2-morphisms between the 1-morphisms of two bimodule categories are levelwise weakly equivalent, by
maps that match the labels: `TensorCat.LabelComparison.exists_isWeakEquivalence_twoHom`.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat.LabelComparison

variable {k : Type w} [Field k] [PerfectField k] {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}

/-- In two presentations of the 3-category of finite tensor categories the complete Segal spaces of
2-morphisms between the 1-morphisms of two bimodule categories are levelwise weakly equivalent: both
map by levelwise weak equivalences to one simplicial space `Z`, and there the 2-morphism of every
bimodule functor in the first is isomorphic to that in the second, naturally in the 3-morphisms of
bimodule transformations. -/
theorem exists_isWeakEquivalence_twoHom (P : TCPresentation k A) (P' : TCPresentation k A')
    {C D : FinTensorCat.{w, w, w + 1} k} (M N : FinBimodCat k C D) :
    ∃ (Z : NUpleSimplicialSpace.{w} 1) (φ : twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N) ⟶ Z)
      (φ' : twoHom (A'.obj (1 : ℕ)) (P'.one M) (P'.one N) ⟶ Z),
      (∀ K, IsWeakEquivalence (φ.app K)) ∧ (∀ K, IsWeakEquivalence (φ'.app K)) ∧
        ∃ i : ∀ f, (hoCat.map φ).obj (hoCat.mk (P.two f)) ≅
            (hoCat.map φ').obj (hoCat.mk (P'.two f)),
          ∀ {f g : M ⟶ N} (η : f ⟶ g),
            (hoCat.map φ).map (hoCat.homMk (P.three η)) ≫ (i g).hom =
              (i f).hom ≫ (hoCat.map φ').map (hoCat.homMk (P'.three η)) := by
  obtain ⟨e, ψ, hψ⟩ := exists_equivalence_two P P' M N
  have h : IsNCategory (twoHom (A.obj (1 : ℕ)) (P.one M) (P.one N)) := (P.isNCategory.2 _ _).2 _ _
  have h' : IsNCategory (twoHom (A'.obj (1 : ℕ)) (P'.one M) (P'.one N)) :=
    (P'.isNCategory.2 _ _).2 _ _
  obtain ⟨α, hα, ⟨a⟩⟩ := exists_isWeakEquivalence_isoNerve_hoCat h.1 fun x y ↦ (h.2 x y).2
  obtain ⟨β, hβ, ⟨b⟩⟩ := exists_isWeakEquivalence_isoNerve_hoCat h'.1 fun x y ↦ (h'.2 x y).2
  refine ⟨_, α ≫ ofSimplicial.map (isoNerveMap e.functor), β, fun K => ?_, hβ, ?_⟩
  · exact (hα K).comp (isWeakEquivalence_isoNerveMap_app e.functor _)
  · have c : hoCat.map (α ≫ ofSimplicial.map (isoNerveMap e.functor)) ≅ e.functor ⋙ isoNerveHo _ :=
      eqToIso (hoCat.map_comp _ _) ≪≫ Functor.isoWhiskerRight a _ ≪≫
        eqToIso (isoNerveHo_comp_map e.functor)
    refine ⟨fun f => c.app _ ≪≫ (isoNerveHo _).mapIso (ψ f) ≪≫ (b.app _).symm, fun {f g} η => ?_⟩
    have h₁ := c.hom.naturality (hoCat.homMk (P.three η))
    have h₂ := b.inv.naturality (hoCat.homMk (P'.three η))
    have h₃ := congrArg (isoNerveHo _).map (hψ η)
    simp only [Functor.map_comp] at h₃
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
      Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₃, h₂]

end TensorCat.LabelComparison
