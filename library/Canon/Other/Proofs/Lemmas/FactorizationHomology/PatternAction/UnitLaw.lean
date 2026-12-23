import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternAction.Comparison

/-!
# The unit at the marked interval is the unit of the action

The unit acting from the right on the value of no discs is the value of the marked disc labelled
by the unit, which is then forgotten. This composite is the unit of the action.

## Main results

* `Canon.ListedMove.appendObjIso_forget`: the identity on lists.
* `Canon.GluingPattern.joinValueAt_unitIso`: the unit law.
-/

open CategoryTheory MonoidalCategory Function

noncomputable section

namespace Canon

universe v u

namespace ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- The unit appended to an empty list and then left out is the unit of the action. -/
theorem appendObjIso_forget {L₁ : List (Fin 1)} {L₀ L₀' : List (Fin 0)}
    (h₁ : L₁ = appendZero L₀) (hd : L₀' = L₁.flatMap (DiscTuple.addUnitBlocks 0))
    (q : (value a L₀').obj Fin.elim0 = (value a L₀).obj Fin.elim0) :
    (appendObjIso a h₁ (𝟙_ A) Fin.elim0).hom ≫
        (blockValueIso a (DiscTuple.addUnitBlockIso A) hd).inv.app Fin.elim0 ≫ eqToHom q =
      (moduleRightActionUnitIso a).hom.app ((value a L₀).obj Fin.elim0) := by
  obtain rfl : L₀ = [] := List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0
  obtain rfl : L₀' = [] := List.eq_nil_iff_forall_not_mem.2 fun i => i.elim0
  subst h₁
  refine Monad.Algebra.Hom.ext ?_
  show ((α_ a.X (𝟙_ A) (𝟙_ A)).hom ≫ a.X ◁ (((λ_ (𝟙_ A)).hom ≫ (ρ_ (𝟙_ A)).inv) ≫ 𝟙 _)) ≫
      (a.X ◁ ((𝟙 (𝟙_ A) ⊗ₘ 𝟙 (𝟙_ A)) ≫ 𝟙_ A ◁ 𝟙 (𝟙_ A) ≫ (λ_ (𝟙_ A)).hom) ≫ 𝟙 _) ≫ 𝟙 _ =
    (ρ_ (a.X ⊗ 𝟙_ A)).hom
  monoidal

end ListedMove

namespace GluingPattern

open ListedMove

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  {hJ : P.JumpsExchange J}
  {U : ∀ r, FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ P.patternDiscValue hJ r ≅
      P.patternDiscValue hJ (r + 1) ⋙
        (Functor.whiskeringLeft _ _ (actionMonad a A).Algebra).obj (DiscTuple.addUnit A r)}
  (hU : ∀ {r : ℕ} {e : DiscEmbeddings P.orientation (r + 1)} {w : Fin (r + 1) → ℝ},
    P.IsHalfPlaneRound e w → ∀ X : Fin r → A,
    ∃ hd, (DiscValue.unitAt U e X).hom =
      (blockValueIso a (DiscTuple.addUnitBlockIso A)
        (L := keyList (P.key (P.shadow (r + 1) e))) hd).hom.app X)

include hU in
/-- The unit acting on no discs, seen as the marked disc labelled by it and then forgotten, is the
unit of the action. -/
theorem joinValueAt_unitIso
    (hd₀ : P.markedPush.join 0 (DiscEmbeddings.empty P.orientation) = P.markedInterval.disc)
    (h₀ : (DiscConfiguration.drop 0).precomp P.markedInterval.disc =
      DiscEmbeddings.empty P.orientation) :
    (moduleRightActionUnitIso a).app
        ((P.patternDiscValue hJ).obj (DiscEmbeddings.empty P.orientation) Fin.elim0) =
      (joinValueAt J hJ (DiscEmbeddings.empty P.orientation) (𝟙_ A) Fin.elim0 ≪≫
          (P.patternDiscValue hJ).cast hd₀ rfl) ≪≫
        (DiscValue.unitAt U P.markedInterval.disc Fin.elim0).symm ≪≫
        (P.patternDiscValue hJ).cast h₀ rfl := by
  obtain ⟨e, b, he⟩ := P.exists_isLeftRound 0
  obtain rfl : DiscEmbeddings.empty P.orientation = e := DiscEmbeddings.ext fun i => i.elim0
  generalize P.markedInterval.disc = d at hd₀ h₀ ⊢
  subst hd₀
  obtain ⟨hd, hu⟩ := hU he.join Fin.elim0
  refine Iso.ext ?_
  have hu' : (DiscValue.unitAt U (P.markedPush.join 0 (DiscEmbeddings.empty P.orientation))
      Fin.elim0).inv = (blockValueIso a (DiscTuple.addUnitBlockIso A)
        (L := keyList (P.key (P.shadow 1 (P.markedPush.join 0
          (DiscEmbeddings.empty P.orientation))))) hd).inv.app Fin.elim0 :=
    (Iso.inv_eq_inv (DiscValue.unitAt U _ _) ((blockValueIso a (DiscTuple.addUnitBlockIso A)
        (L := keyList (P.key (P.shadow 1 (P.markedPush.join 0
          (DiscEmbeddings.empty P.orientation))))) hd).app Fin.elim0)).2 hu
  refine (appendObjIso_forget a he.isLeftUpright.keyList_shadow_join hd
    (congrArg ((P.patternDiscValue hJ).obj · Fin.elim0) h₀)).symm.trans ?_
  show _ = ((joinValueAt J hJ _ _ _).hom ≫ 𝟙 _) ≫ (DiscValue.unitAt U _ _).inv ≫
      ((P.patternDiscValue hJ).cast h₀ rfl).hom
  rw [Category.comp_id, he.joinValueAt_hom, hu']
  rfl

end GluingPattern

end Canon

end
