import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.MainEquivalence.FreeAtlas
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Universal bundles of a given type change base

Let `P → M` be a homomorphism of groups and `V ⟶ V'` a base change of families of bundles for `M`.
If `E` is the universal bundle for `P` of type `V`, then the base change of `E` is the universal
bundle of type `V'`.

## Main results

* `MainEquivalence.exists_isInitial_of_hom`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard MonoidalCategory

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]

/-- **Universal bundles of a given type change base.** The algebra of the new bundle is the base
change of that of the old one. -/
theorem exists_isInitial_of_hom {V V' : BunPoint X M} (m : V ⟶ V') {E : BundlesOfType X π V}
    (hE : IsInitial E) : ∃ (E' : BundlesOfType X π V') (f : E.right ⟶ E'.right),
      Nonempty (IsInitial E') ∧ E.hom ≫ (inducedFunctor X π).map f = m ≫ E'.hom ∧
        IsPushout E.hom.map m.map f.map E'.hom.map := by
  let F := inducedFunctor X π
  have hp := IsPushout.of_hasPushout E.hom.map m.map
  let c : BunPoint X P := ⟨pushout E.hom.map m.map,
    E.right.torsor.pullback (X ◁ (algSpec (.of k)).map (pushout.inl E.hom.map m.map).op)⟩
  let f : E.right ⟶ c := { map := pushout.inl E.hom.map m.map, torsor := .ofPullback _ _ }
  obtain ⟨s, hs, hms⟩ : ∃ s : V' ⟶ F.obj c, s.map = pushout.inr E.hom.map m.map ∧
      m ≫ s = E.hom ≫ F.map f := (bunStack X M).exists_factor m _ _ hp.w
  rw [← hs] at hp
  let E' : BundlesOfType X π V' := StructuredArrow.mk s
  have h (T : BundlesOfType X π V') : Nonempty (Unique (E' ⟶ T)) := by
    let u : E ⟶ (StructuredArrow.map m).obj T := hE.to _
    have hu : E.hom ≫ F.map u.right = m ≫ T.hom := StructuredArrow.w u
    obtain ⟨r, hr, hfr⟩ : ∃ r : c ⟶ T.right,
        r.map = hp.desc u.right.map T.hom.map (congrArg BunPoint.Hom.map hu) ∧ f ≫ r = u.right :=
      (bunStack X P).exists_factor f _ _ (hp.inl_desc _ _ _).symm
    have hm : m ≫ s ≫ F.map r = m ≫ T.hom := by rw [reassoc_of% hms, ← F.map_comp, hfr, hu]
    have hsr : s ≫ F.map r = T.hom := (bunStack X M).hom_ext_of_factor m
      ((congrArg (s.map ≫ ·) hr).trans (hp.inr_desc _ _ _)) hm
    refine ⟨⟨⟨StructuredArrow.homMk r hsr⟩, fun g => StructuredArrow.hom_ext _ _ ?_⟩⟩
    have hw : E.hom ≫ F.map (f ≫ g.right) = m ≫ T.hom := by
      rw [F.map_comp, ← reassoc_of% hms]
      exact congrArg (m ≫ ·) (StructuredArrow.w g)
    let v : E ⟶ (StructuredArrow.map m).obj T := StructuredArrow.homMk (f ≫ g.right) hw
    have hg : f ≫ g.right = f ≫ r :=
      (congrArg CommaMorphism.right (hE.hom_ext v u)).trans hfr.symm
    exact (bunStack X P).hom_ext_of_factor f (hp.hom_ext (congrArg BunPoint.Hom.map hg)
      (congrArg BunPoint.Hom.map ((StructuredArrow.w g).trans hsr.symm))) hg
  have := fun T => (h T).some
  exact ⟨E', f, ⟨IsInitial.ofUnique E'⟩, hms.symm, hp⟩

end MainEquivalence

end
