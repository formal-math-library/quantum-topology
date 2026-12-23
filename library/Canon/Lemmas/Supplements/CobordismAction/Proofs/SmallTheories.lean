import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Reduction
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EndomorphismCategories
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EquivariantEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.HomotopicObjects
import Canon.Lemmas.Supplements.CobordismAction.Proofs.MapsToBrd
import Canon.Lemmas.SSet.ClassesTransport

/-!
# Rigid braided categories as objects of small targets

Let `ρ` be a map of small symmetric monoidal (∞,3)-categories with duals.  The equivariant map from
the framed theories with values in its source to the ∞-groupoid `Brd` takes a theory whose value at
the point has a rigid braided category as 2-endomorphisms to this category, in families.

## Main result

* `Supplements.exists_map_brd_of_small`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion CobordismLurie
open CobordismGeneral.FirstVertex (firstObject)
open CobordismLurie.AnyUniverse

noncomputable section

namespace Supplements

/-- **Theories with a rigid braided category of 2-endomorphisms.** There is an equivalence `f` from
the nerve of the category of rigid braided monoidal (∞,1)-categories to `Brd`, which takes each of
them to its graphical calculus, such that for every map `ρ` of small symmetric monoidal
(∞,3)-categories with duals some map `Φ` from the framed theories to `Brd` respects the rotations
and has the following property. Let `v` be a family of objects over the nerve of a category `R`
whose 2-endomorphisms over the identities are given by a functor `r`. Then `v` is the family of
values at the point of a family of theories that `Φ` takes to the image of `r` under `f`. -/
theorem exists_map_brd_of_small :
    ∃ f : nerve RigidBraided ⟶ Brd, IsWeakEquivalence f ∧
      (∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
        Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (f.app (op ⦋0⦌) (.mk₀ C)).1)) ∧
    ∀ {Z W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (_ : IsSymmetricMonoidalComplete Z)
      (_ : IsSymmetricMonoidalComplete W) (_ : HasDuals Z) (_ : HasDuals W) (ρ : Z ⟶ W),
    ∃ Φ : liftSSet.{1} (framedTheories Z) ⟶ Brd,
      (∀ {n : SimplexCategoryᵒᵖ} (g : rotations.obj n)
        (x : (liftSSet.{1} (framedTheories Z)).obj n),
        Φ.app n (smulApp rotations _ g x) = Brd.rotationAction.smul.app n (g, Φ.app n x)) ∧
      ∀ (R : Type) [SmallCategory R] (r : R ⥤ RigidBraided) (v : nerve R ⟶ (Z.obj (1 : ℕ)).core),
        AreEquivalent (Functor.uncurry.obj (firstObject R ⋙ r ⋙ EquivalenceCategory.forget _))
          (Functor.uncurry.obj
            (CategoryOfElements.map v ⋙ twoEndomorphismFamilies (ρ.app (1 : ℕ)))) →
        ∃ s : nerve R ⟶ framedTheories Z,
          HomotopyClass.mk (s ≫ PBordFrGamma.evalPoint 3 Z) = HomotopyClass.mk v ∧
          HomotopyClass.mk (liftSSet.map.{1} s ≫ Φ) =
            HomotopyClass.mk (liftedNerveMap r ≫ f) := by
  obtain ⟨f, hf, hf', hT⟩ := exists_classifying_brd
  refine ⟨f, hf, hf', fun {Z W} hZ hW hdZ hdW ρ => ?_⟩
  obtain ⟨Φ, H, hΦ, hH, hc⟩ := exists_isModHom_framedTheories hZ hW hdZ hdW ρ
  refine ⟨Φ, hΦ, fun R _ r v hv => ?_⟩
  have kZ (k) : SSet.KanComplex ((Z.obj (1 : ℕ)).obj k) := (hZ.2 _).2.1 k.unop
  have kW (k) : SSet.KanComplex ((W.obj (1 : ℕ)).obj k) := (hW.2 _).2.1 k.unop
  have : SSet.KanComplex (framedTheories Z) :=
    kanComplex_symmMonoidalFun_obj_of_hasKanLevels _ (hasKanLevels_of_complete hZ) _
  have : SSet.KanComplex (Z.obj (1 : ℕ)).core := kZ _
  let e : framedTheories Z ⟶ (Z.obj (1 : ℕ)).core := PBordFrGamma.evalPoint 3 Z
  have he : IsWeakEquivalence e := ((cobordism_hypothesis_framed_proved 3 Z hZ).2 hdZ).2
  obtain ⟨⟨s⟩, hs⟩ := (SSet.bijective_postcomp_of_isWeakEquivalence he).2 (HomotopyClass.mk v)
  obtain ⟨h⟩ := nonempty_homotopy_of_mk_eq (f := v) (g := s ≫ e) hs.symm
  have h' := areEquivalent_endomorphismFamilies_of_homotopy kZ kW h.h (ρ.app (1 : ℕ))
  rw [h.h₀, h.h₁] at h'
  exact ⟨s, hs, mk_comp_eq_of_areEquivalent (hT hH (T := endomorphismCategories (hZ.2 (1 : ℕ))
    (hW.2 (1 : ℕ)) (hdZ.2 2 (by decide) (by decide)) (ρ.app (1 : ℕ)) e)
      (hc.trans (areEquivalent_endomorphismFamilies kZ kW e ρ))) (hv.trans h')⟩

end Supplements

end
