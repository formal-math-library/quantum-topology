import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourSigns
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.ColourTwist
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FamilyTwist

/-!
# The half twist at the colours when scalars are colours

Sheaves over operators with a further label of the module that are half-twisted at the colours stay
so when scalars become colours: the new colours are base colours, so that nothing is asked there.

## Main results

* `SatakeTheory.isHalfTwisted_keepColours_family`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} (c : ColourPoints χ hχ)

include hH in
/-- **The half twist at the colours is kept** when scalars become colours. -/
theorem isHalfTwisted_keepColours_family
    {x : (pullback (nerveMap furtherLabel) (correspondenceFamily.proj (globalOperations χ hχ)
      (globalAlgebras χ hχ) (moduleFamilyProj k))) _⦋0⦌}
    (hx : IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ ((pullback.snd _
      (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
        (moduleFamilyProj k))).app _ x))) :
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ (c.family.app _ x)) := by
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 0 := (pullback.fst (nerveMap furtherLabel)
    (correspondenceFamily.proj (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k))).app _ x
  have key : ∀ (y : (globalHeckeSheaves χ hχ) _⦋0⦌) (τ : ComposableArrows HeckeActionOperad _)
      (_ : y.1 = τ), ∃ s, y = ⟨τ, s⟩ := by
    rintro ⟨_, s⟩ _ rfl
    exact ⟨s, rfl⟩
  obtain ⟨s, hs⟩ := key ((pullback.snd _ (correspondenceFamily.proj (globalOperations χ hχ)
    (globalAlgebras χ hχ) (moduleFamilyProj k))).app _ x) (σ ⋙ furtherLabel)
      (CorrespondenceSimplex.fst_comp (moduleFamilyProj k) x).symm
  have e := correspondenceFamily.span_app labelPositions (moduleFamilyProj k) c.map c.map_operation
    c.map_base x σ rfl s hs
  rw [ColourPoints.family, e]
  rw [hs] at hx
  refine (isHalfTwisted_keepColours_iff _ _).2 ?_
  have hx' := (isHalfTwisted_keepColours_iff _ _).1 hx
  rintro b l hb hl ⟨R, hR⟩ ⟨c₀, hc⟩
  let m := partPoints.span labelPositions c.map c.map_operation σ
  -- the new colours are no Hecke colours
  obtain ⟨a, rfl⟩ : ∃ a, b = Fin.castAdd (σ.obj 0).scalars.card a := by
    induction b using Fin.addCases with
    | left a => exact ⟨a, rfl⟩
    | right i =>
      exact nomatch hb.symm.trans (congrArg FactorisationColour.isHecke (WithBase.colour_right i))
  have ha : ((σ.obj 0).points.colour a).isHecke = true :=
    (congrArg FactorisationColour.isHecke (WithBase.colour_left a)).symm.trans hb
  -- the operation at the colour
  let κ : ColourScalarOperation.{u} := (SubOperation.toKeptOperation labelPositions σ).obj
    ⟨0, 0, 0, le_rfl, le_rfl, algebraEmbedding.toFun _ (Fin.castAdd (σ.obj 0).scalars.card a)⟩
  have hκ : κ.rootSlot = .colour a := slot_slotPosition (.colour a)
  obtain ⟨l₀, hl₀, hl₁⟩ := exists_familyPointsAt (K := KeptOperation.toKept labelPositions)
    (ω := globalOperations χ hχ) (κ := κ) (e := (partPoints.toKept labelPositions σ).app _ l) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
        partPoints.toKept labelPositions σ ≫ pullback.fst _ _ = _) (op ⦋1⦌)) l).trans ?_
      exact (congrArg ((nerveMap (SubOperation.toKeptOperation labelPositions σ)).app _) hl).trans
        ((σ_naturality_apply _ 0 _).trans (congrArg _ (ComposableArrows.ext₀ rfl))))
  have h₀ : (pullback.snd _ (globalOperations χ hχ)).app _ l =
      (pullback.snd _ (globalOperations χ hχ)).app _ l₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd _ _ _ :
      partPoints.toKept labelPositions σ ≫ pullback.snd _ _ = _) (op ⦋1⦌)) l).symm.trans hl₁
  obtain ⟨c₁, hc₁⟩ := c.exists_colourSign hH hκ ha (e := l₀) (R := R)
    ((congrArg ((globalAlgebras χ hχ).app _) h₀).symm.trans hR)
    ((congrArg ((dgPointChains χ hχ).app _) h₀).symm.trans hc)
  have hm : (pullback.snd _ (globalOperations χ hχ)).app _ (m.app _ l) =
      (changeAt c.map c.map_operation κ ≫ pullback.snd _ _).app _ l₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (partPoints.span_snd labelPositions c.map c.map_operation σ) (op ⦋1⦌)) l).trans
        ((congrArg (c.map.app _) hl₀.symm).trans
          (changeAt_snd_app c.map c.map_operation κ l₀).symm)
  have h₃ : m ≫ pullback.snd _ _ ≫ globalAlgebras χ hχ =
      pullback.snd _ _ ≫ globalAlgebras χ hχ := by
    have h := partPoints.span_base labelPositions c.map c.map_operation c.map_base σ =≫ fst _ _
    rwa [Category.assoc, partPoints.base, partPoints.base, lift_fst, lift_fst] at h
  have h := hx' (Fin.castAdd 0 a) (m.app _ l)
    ((congrArg FactorisationColour.isHecke (WithBase.colour_left a)).trans ha) (by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (partPoints.span_fst labelPositions c.map c.map_operation σ) (op ⦋1⦌)) l).trans ?_
      refine (congrArg ((nerveMap (SubOperation.span labelPositions σ)).app _) hl).trans ?_
      exact (σ_naturality_apply _ 0 _).trans (congrArg _ (ComposableArrows.ext₀
        (congrArg (SubOperation.mk (σ := σ ⋙ furtherLabel) 0 0 0 le_rfl le_rfl) (Fin.ext rfl)))))
    ⟨R, (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋1⦌)) l).trans hR⟩
    ⟨c₁, (congrArg _ hm).trans hc₁⟩
  rw [← δ_naturality_apply m 1 l] at h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ (op ⦋0⦌)) _) ▸ h

end SatakeTheory

end
