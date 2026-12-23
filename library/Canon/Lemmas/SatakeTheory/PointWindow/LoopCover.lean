import Canon.Lemmas.LanglandsTheory.LoopFamilies.Sections
import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass

/-!
# Points of the affine Grassmannian become classes of loops

A torsor on the disc with a section and a trivialisation on the punctured disc is the class of a
loop.  Over a domain of finite type a torsor on the disc has a section after an extension of the
domain with finite rational fibres, so every point of the affine Grassmannian becomes the class of a
loop there.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 1.3.6.

## Main results

* `SatakeTheory.OneLabel.exists_loopTorsorClass_eq_map`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement
open SatakeTheory.PointFibre (toClass_eq_ofSection)
open scoped PowerSeries

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]

/-- The class of a trivialised torsor with a section on the disc is that of a loop. -/
theorem exists_loopTorsorClass_of_section {R : CommAlgCat.{u} k}
    (a : TrivialisedTorsor (hopfGroup k H) (puncturedDiscInclusion k R))
    (s : discOver k R ⟶ a.torsor.tot) (hs : s ≫ a.torsor.proj = 𝟙 _) :
    ∃ g : LoopGroup k H R, loopTorsorClass k H R g = a.toClass := by
  let j := puncturedDiscInclusion k R
  let d := a.torsor.isPullback.lift a.triv (j ≫ s)
    (a.triv_proj.trans (((Category.assoc _ _ _).trans
      ((congrArg (j ≫ ·) hs).trans (Category.comp_id _))).symm))
  let b : puncturedDiscOver k R ⟶ hopfGroup k H := d ≫ snd _ _
  have hb : lift (j ≫ s) b ≫ a.torsor.act = a.triv := by
    rw [show lift (j ≫ s) b = d from CartesianMonoidalCategory.hom_ext _ _
      ((lift_fst _ _).trans (a.torsor.isPullback.lift_snd _ _ _).symm) (lift_snd _ _)]
    exact a.torsor.isPullback.lift_fst _ _ _
  refine ⟨(HopfAlgebra.Points.ofAlgHom k H (algHomEquivSpec.symm b))⁻¹, ?_⟩
  rw [toClass_eq_ofSection a s hs b hb, loopTorsorClass, inv_inv]
  exact congrArg (fun z => (TrivialisedTorsor.ofSection _ z).toClass)
    (algHomEquivSpec.apply_symm_apply b)

variable [CharZero k] [Algebra.FiniteType k H]

/-- **Points of the affine Grassmannian over a domain of finite type are classes of loops** after
an extension of the domain with finite rational fibres. -/
theorem exists_loopTorsorClass_eq_map {B : CommAlgCat.{u} k} [IsDomain B] [Algebra.FiniteType k B]
    (c : (torsorGrassmannian (hopfGroup k H)).obj B) :
    ∃ (B' : CommAlgCat.{u} k) (ι : B ⟶ B'), IsDomain B' ∧ Algebra.FiniteType k B' ∧
      Function.Injective ι.hom ∧ ringKrullDim B' = ringKrullDim B ∧
      (∀ z : B ⟶ CommAlgCat.of k k, {z' : B' ⟶ CommAlgCat.of k k | ι ≫ z' = z}.Finite) ∧
      ∃ g, loopTorsorClass k H B' g = (torsorGrassmannian (hopfGroup k H)).map ι c := by
  obtain ⟨a, rfl⟩ := TrivialisedTorsor.exists_toClass_eq c
  obtain ⟨B', ι, h₁, h₂, h₃, h₄, h₅, q, hq⟩ := LanglandsTheory.LoopFamilies.exists_torsor_point
    (R := CommAlgCat.of k (B : Type u)⟦X⟧) AlgEquiv.refl a.torsor
  refine ⟨B', ι, h₁, h₂, h₃, h₄, h₅, ?_⟩
  exact exists_loopTorsorClass_of_section
    (a.pullback (discOverMap ι) (puncturedDiscOverMap ι) (puncturedDiscOverMap_comp ι))
    ((a.torsor.isPullback_pullbackFst (discOverMap ι)).lift q (𝟙 _)
      (hq.trans (Category.id_comp _).symm))
    ((a.torsor.isPullback_pullbackFst (discOverMap ι)).lift_snd _ _ _)

end SatakeTheory.OneLabel

end
