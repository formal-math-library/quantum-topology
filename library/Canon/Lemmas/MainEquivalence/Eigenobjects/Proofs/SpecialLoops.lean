import Canon.Lemmas.MainEquivalence.Covectors.Proofs.Specialisation
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedImages

/-!
# Specialisation of loops that move a covector into a crystal

A family of loops changes a bundle over the ground field with a covector, over a larger field, into
one with a covector of a half-twisted crystal.  If the covectors of the crystal kill the derivations
of their fields, then so do all members of the family over the ground field.

## Main result

* `SatakeTheory.MainEquivalence.exists_isMoved_isCovectorOf`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands HopfAlgebra LanglandsStatement LaurentSeries Opposite
open DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open scoped LaurentSeries PowerSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))}
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}
  (hα : ∀ (E : BunPoint X (hopfGroup k H)) (_ : IsField E.algebra)
    (ξ : Covector (X := bunStack X (hopfGroup k H)) E),
    IsCovectorOf α ξ → ∀ D, ξ.toFun (𝟙 E) D = 0)
  {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] (D : CellDatum k H ι Λ Y) [Finite ι]
  [Module.Finite ℤ Λ] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {E E' : BunPoint X (hopfGroup k H)} {r : DiscFrame ht E} {r' : DiscFrame ht E'} {u : E ⟶ E'}
  (hu : r'.hom ≫ u.torsor.hom = (pointCover ht).disc.map u.map.op ≫ r.hom)
  {ξ : Covector (X := bunStack X (hopfGroup k H)) E}
  {ξ' : Covector (X := bunStack X (hopfGroup k H)) E'} (h : ξ.IsMap u ξ')

include hG hα D hu h in
/-- **Specialisation of loops** that move a covector into one of a crystal. -/
theorem exists_isMoved_isCovectorOf (hE : IsField E.algebra) (hE' : IsField E'.algebra)
    {R : CommAlgCat.{u} k} {f : E.algebra ⟶ R} {j : R ⟶ E'.algebra}
    (hj : Function.Injective j.hom) (hfj : f ≫ j = u.map) {v : R ⟶ E.algebra} (hv : f ≫ v = 𝟙 _)
    (g : LoopGroup k H R)
    {F' : Glueing (r'.offPoint.move
      (loopSection k H E'.algebra (pointsMap k H (mapCoeffAlgHom j.hom) g)))}
    {ζ' : Covector (X := bunStack X (hopfGroup k H)) F'.toBun}
    (hζ' : IsMoved r' ξ' (pointsMap k H (mapCoeffAlgHom j.hom) g) ζ') (hN : IsCovectorOf α ζ')
    (F : Glueing (r.offPoint.move
      (loopSection k H E.algebra (pointsMap k H (mapCoeffAlgHom v.hom) g)))) :
    ∃ ζ : Covector (X := bunStack X (hopfGroup k H)) F.toBun,
      IsMoved r ξ (pointsMap k H (mapCoeffAlgHom v.hom) g) ζ ∧ IsCovectorOf α ζ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  -- the bundle and the covector over `R`
  obtain ⟨G⟩ := Glueing.nonempty (r.offPoint.push f)
  let r₁ := discFrame G
  let i : E ⟶ G.toBun := r.toPush f G
  have hi : r₁.hom ≫ i.torsor.hom = (pointCover ht).disc.map i.map.op ≫ r.hom :=
    (Glueing.ofFrame (C := pointCover ht) E r.hom r.hom_proj).frame_hom G (r.offPoint.toPush f)
  obtain ⟨ξ₁, h₁, -⟩ := existsUnique_isMap_bunStack hμ ξ i
  obtain ⟨j', rfl, e'⟩ := (bunStack X (hopfGroup k H)).exists_factor i u j hfj.symm
  obtain ⟨v', rfl, e⟩ := (bunStack X (hopfGroup k H)).exists_factor i (𝟙 E) v hv.symm
  have h₂ := comp_torsor_hom_eq_of_comp e' hi hu
  have h₃ : r.hom ≫ v'.torsor.hom = (pointCover ht).disc.map v'.map.op ≫ r₁.hom :=
    comp_torsor_hom_eq_of_comp e hi ((Category.comp_id _).trans ((congrArg (· ≫ r.hom)
      ((pointCover ht).disc.map_id _)).trans (Category.id_comp _)).symm)
  have h₄ := isMap_of_comp hμ h₁ e' h
  have h₅ := isMap_of_comp hμ h₁ e ξ.isMap_id
  -- the covector of the bundle over `R` that is moved
  have h₆ (w : tangentSpace k H R⟦X⟧) : loopForm r₁ ξ₁ (tangentAdjoint g (integral w)) = 0 := by
    refine hj ((loopForm_of_isMap_of_frame h₂ h₄ _).symm.trans
      (Eq.trans ?_ (map_zero j'.map.hom).symm))
    have e₁ := tangentMap_tangentAdjoint (mapCoeffAlgHom j'.map.hom) g (integral w)
    refine (congrArg (loopForm r' ξ') (e₁.trans ?_)).trans
      (hζ'.loopForm_eq_zero (tangentBaseChange (PowerSeries.mapAlgHom j'.map.hom) w))
    exact congrArg _ (tangentBaseChange_integral j'.map.hom w)
  obtain ⟨F₁⟩ := Glueing.nonempty (r₁.offPoint.move (loopSection k H R g))
  obtain ⟨ζ₁, h₇⟩ := exists_isMoved r₁ ξ₁ g F₁ h₆
  -- its image over the ground field
  have h₈ (w : tangentSpace k H E.algebra⟦X⟧) : loopForm r ξ (tangentAdjoint
      (pointsMap k H (mapCoeffAlgHom v'.map.hom) g) (integral w)) = 0 := by
    let w' := tangentBaseChange (PowerSeries.mapAlgHom f.hom) w
    have hw : tangentBaseChange (PowerSeries.mapAlgHom v'.map.hom) w' = w := by
      refine (tangentBaseChange_comp _ _ w).trans (Subtype.ext (DFunLike.ext _ _ fun a =>
        PowerSeries.ext fun n => ?_))
      exact congrArg (fun q => q.hom (PowerSeries.coeff n (w.1 a))) hv
    have e₁ := tangentMap_tangentAdjoint (mapCoeffAlgHom v'.map.hom) g (integral w')
    rw [tangentBaseChange_integral, hw] at e₁
    exact (congrArg (loopForm r ξ) e₁.symm).trans ((loopForm_of_isMap_of_frame h₃ h₅ _).trans
      ((congrArg v'.map.hom (h₆ w')).trans (map_zero v'.map.hom)))
  obtain ⟨ζ, h₉⟩ := exists_isMoved r ξ _ F h₈
  exact ⟨ζ, h₉, IsCovectorOf.specialise hG hα (j := F₁.hom F' (moveOff h₂ rfl)) hj hE'
    (h₇.isMap h₂ rfl hG D h₄ hζ') hN (p := F₁.hom F (moveOff h₃ rfl)) hE
    (h₇.isMap h₃ rfl hG D h₅ h₉)⟩

end SatakeTheory.MainEquivalence

end
