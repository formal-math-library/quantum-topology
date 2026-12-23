import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.AssocNatural
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.ModuleAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.SlideAt
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.UnitLaw
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone

/-!
# The action at the marked interval on the values of a gluing pattern

On the cocone of a gluing pattern the action from the right on modules puts the marked disc beside
the discs. Its unit is that of the marked disc, and the distinguished object is the free module of
rank one.

## Main definitions

* `Canon.GluingPattern.patternComparison`: the comparison with putting the marked disc.

## Main results

* `Canon.GluingPattern.patternComparison_unitIso`: the unit law.
* `Canon.GluingPattern.nonempty_distinguished_iso`: the distinguished object.
* `Canon.GluingPattern.exists_boundaryAction`: the action and its moduli algebra.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe w v u

variable (k : Type w) [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {a : Mon A} {n : ℕ} (P : GluingPattern n) {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J) (hmul : ∀ p, IsMultiplicativeJump (J p))
  (hone : ∀ p, (J p).hom.app (𝟙_ A) = 𝟙 _)

/-- Acting from the right on the values of the pattern puts the marked disc beside the discs. -/
def patternComparison :
    MarkedInterval.JoinCoconeIso P.markedInterval (P.patternCocone k hJ hmul hone)
      (moduleRightAction a) where
  comparison := joinComparisonIso J hJ
  comparison_relabel τ e c X :=
    joinValueAt_relabel (R := fun {_} τ => P.patternRelabel hJ τ)
      (fun τ e X => let ⟨q, hq⟩ := relabelAt_patternRelabel hJ τ e X; ⟨q, congrArg Iso.hom hq⟩)
      τ e c X
  comparison_fuse e c b d T :=
    joinValueAt_fuse (R := fun {_} τ => P.patternRelabel hJ τ)
      (fun τ e X => let ⟨q, hq⟩ := relabelAt_patternRelabel hJ τ e X; ⟨q, congrArg Iso.hom hq⟩)
      (S := P.patternFuse (isFusionNatural hJ hmul))
      (fun h X => NatTrans.congr_app
        (patternFuse_app_halfPlane (isFusionNatural hJ hmul) h) X)
      e c b d T
  comparison_unit e c T :=
    joinValueAt_unit (R := fun {_} τ => P.patternRelabel hJ τ)
      (fun τ e X => let ⟨q, hq⟩ := relabelAt_patternRelabel hJ τ e X; ⟨q, congrArg Iso.hom hq⟩)
      (U := P.patternUnit hJ hone)
      (fun _ X => ⟨keyList_key_shadow_drop _, (unitAt_patternUnit_hom hJ hone _ X).trans
        (blockValueIso_app (DiscTuple.addUnitBlockIso A) _ X).symm⟩) e c T

/-- The unit of the action is that of the marked disc. -/
theorem patternComparison_unitIso :
    (moduleRightActionUnitIso a).inv.app (P.patternCocone k hJ hmul hone).distinguished =
      (P.patternComparison k hJ hmul hone).unitIso.inv :=
  congrArg (fun t : _ ≅ _ => t.inv) (joinValueAt_unitIso (U := P.patternUnit hJ hone)
    (fun _ X => ⟨keyList_key_shadow_drop _, (unitAt_patternUnit_hom hJ hone _ X).trans
        (blockValueIso_app (DiscTuple.addUnitBlockIso A) _ X).symm⟩)
    (P.markedInterval.join_zero_discs _) (DiscEmbeddings.ext fun i => i.elim0))

/-- The distinguished object is the free module of rank one. -/
theorem nonempty_distinguished_iso :
    Nonempty ((P.patternCocone k hJ hmul hone).distinguished ≅ (freeModule a).obj (𝟙_ A)) := by
  have h : ∀ L : List (Fin 0),
      Nonempty ((value a L).obj (Fin.elim0 : Fin 0 → A) ≅ (freeModule a).obj (𝟙_ A))
    | [] => ⟨Iso.refl _⟩
    | i :: _ => i.elim0
  exact h _

variable [IsLocallyPresentable.{v} A]

/-- The values of the pattern carry an action at the marked interval whose moduli algebra is the
algebra. -/
theorem exists_boundaryAction :
    ∃ T : P.markedInterval.BoundaryAction (P.patternCocone k hJ hmul hone),
      T.IsModuliAlgebra a := by
  obtain ⟨φ⟩ := P.nonempty_distinguished_iso k hJ hmul hone
  have h : ∀ {r : ℕ} (e : DiscEmbeddings P.orientation r) (c d : A) (X : Fin r → A),
      (moduleRightActionTensorIso a c d).hom.app
          ((P.patternCocone k hJ hmul hone).value.obj e X) =
        ((P.patternComparison k hJ hmul hone).assocIso e c d X).hom := fun {r} e c d X => by
    have := P.pathConnectedSpace_patternDiscs r
    obtain ⟨e₀, w, he⟩ := P.exists_isLeftRound r
    exact (P.patternComparison k hJ hmul hone).assocIso_eq_of_app _ X e₀
      (he.joinValueAt_assoc (R := fun {_} τ => P.patternRelabel hJ τ)
        (fun τ e X => let ⟨q, hq⟩ := relabelAt_patternRelabel hJ τ e X; ⟨q, congrArg Iso.hom hq⟩)
        (S := P.patternFuse (isFusionNatural hJ hmul))
        (fun h X => NatTrans.congr_app
          (patternFuse_app_halfPlane (isFusionNatural hJ hmul) h) X) c d X) e
  exact ⟨_, MarkedInterval.isModuliAlgebra_moduleBoundaryAction P.markedInterval _ h
    (P.patternComparison_unitIso k hJ hmul hone) φ⟩

end Canon.GluingPattern

end
