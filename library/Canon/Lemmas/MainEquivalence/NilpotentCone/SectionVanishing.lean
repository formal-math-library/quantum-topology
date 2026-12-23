import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineTorsor
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.MainEquivalence.NilpotentCone.SectionValues

/-!
# Sections that vanish at the points seen by a torsor

Every point of the base of a torsor comes from a point of the torsor after a faithfully flat
extension of the algebra.  Hence the inverse image of a horizontal coadjoint section is zero as
soon as the section vanishes at the points of another torsor over the same base.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_point_over`
* `LanglandsSpectral.pullbackSection_eq_zero`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry Limits

namespace AlgebraicGeometry.SchemeTorsor

variable {k : Type u} [CommRing k] {G Y : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **A point of the base of a torsor comes from a point of the torsor** after an extension of the
algebra. -/
theorem exists_point_over (P : SchemeTorsor G Y) {R : Type u} [CommRing R] [Algebra k R]
    (b : (Spec (.of R)).asOver (Spec (.of k)) ⟶ Y) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (f : R →ₐ[k] R')
      (p : (Spec (.of R')).asOver (Spec (.of k)) ⟶ P.tot), Function.Injective f ∧
        p ≫ P.proj = algHomEquivSpec f ≫ b := by
  have := P.flat
  have := P.surjective
  have := P.locallyOfFinitePresentation
  let E : Over (Spec (CommRingCat.of R)) := Over.mk (pullback.snd P.proj.left b.left)
  have : Flat E.hom := inferInstanceAs (Flat (pullback.snd P.proj.left b.left))
  have : Surjective E.hom := inferInstanceAs (Surjective (pullback.snd P.proj.left b.left))
  have : LocallyOfFinitePresentation E.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd P.proj.left b.left))
  obtain ⟨O, hO, ⟨p⟩⟩ := exists_point_faithfullyFlat E
  let _ : Algebra k O := ((algebraMap R O).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R O := .of_algebraMap_eq fun _ => rfl
  let i : R →ₐ[k] O := IsScalarTower.toAlgHom k R O
  have hp : (p.left ≫ pullback.fst P.proj.left b.left) ≫ P.proj.left =
      (algHomEquivSpec i).left ≫ b.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ b.left) (Over.w p)
  refine ⟨O, _, _, i, Over.homMk (p.left ≫ pullback.fst P.proj.left b.left) ?_,
    FaithfulSMul.algebraMap_injective R O, Over.OverMorphism.ext hp⟩
  rw [← Over.w P.proj]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp).trans
    (Over.w (algHomEquivSpec i ≫ b)))

end AlgebraicGeometry.SchemeTorsor

open HopfAlgebra ClassicalLanglands WithConv
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  {A A' : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- **An inverse image of a section is zero** if the section vanishes at the points of the algebra
seen by a torsor over the same base. -/
theorem pullbackSection_eq_zero (m : A ⟶ A') (s : A.horizontalSections (coadjointComodule k H))
    {P : Over (Spec (CommRingCat.of k))} [GrpObj P] (E : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj
      (op A.toBunPoint.algebra)))
    (u : E.tot ⟶ A.toBunPoint.torsor.tot) (hu : u ≫ A.toBunPoint.torsor.proj = E.proj)
    (h : ∀ {R : Type u} [CommRing R] [Algebra k R] (ε : A'.toBunPoint.algebra →ₐ[k] R)
      (w : (Spec (.of R)).asOver (Spec (.of k)) ⟶ E.tot),
      w ≫ E.proj ≫ CartesianMonoidalCategory.snd _ _ =
        algHomEquivSpec (ε.comp m.toBunHom.map.hom) → ∀ ξ,
          pointValue (horizontalVector A s) (w ≫ u) ξ = 0) :
    (⟨_, pullbackSection_mem_horizontalSections m _ s⟩ :
      A'.horizontalSections (coadjointComodule k H)) = 0 := by
  refine eq_zero_of_pointValue _ fun B _ _ z ξ => ?_
  rw [pointValue_pullbackSection]
  obtain ⟨R, _, _, f, w, hf, hw⟩ := E.exists_point_over
    (z ≫ m.toBunHom.torsor.hom ≫ A.toBunPoint.torsor.proj)
  refine hf (Eq.trans ?_ (map_zero f).symm)
  rw [← pointValue_comp]
  obtain ⟨g, hg, -⟩ := A.toBunPoint.torsor.existsUnique_translation (w ≫ u)
    (algHomEquivSpec f ≫ z ≫ m.toBunHom.torsor.hom) (by
      rw [Category.assoc, hu, hw, Category.assoc, Category.assoc])
  obtain ⟨γ, rfl⟩ := algHomEquivSpec.surjective g
  obtain ⟨ε, hε⟩ := algHomEquivSpec.surjective (algHomEquivSpec f ≫ z ≫
    A'.toBunPoint.torsor.proj ≫ CartesianMonoidalCategory.snd _ _)
  have h₀ := h ε w (by
    have e : algHomEquivSpec (ε.comp m.toBunHom.map.hom) = algHomEquivSpec ε ≫
      (algSpec (.of k)).map m.toBunHom.map.op := algHomEquivSpec_comp _ _
    rw [reassoc_of% hw, m.toBunHom.torsor.isPullback.w_assoc, whiskerLeft_snd]
    refine Eq.trans ?_ ((congrArg (· ≫ _) hε).symm.trans e.symm)
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm)
  rw [← hg]
  refine (pointValue_act s.1.2 (w ≫ u) (toConv γ) ξ).trans ?_
  have h₁ : TensorProduct.lift ((LinearMap.mul k R).compl₁₂
      (pointValue (horizontalVector A s) (w ≫ u)) γ.toLinearMap) = 0 :=
    TensorProduct.ext' fun x y => (congrArg (· * _) (h₀ x)).trans (zero_mul _)
  exact LinearMap.congr_fun h₁ _

end LanglandsSpectral

end
