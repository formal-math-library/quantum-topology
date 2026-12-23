import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontRelations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternReadClass
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.LoopLaws

/-!
# Relations of the loops of three standard discs

When the half turn of the first two of three standard discs is read as the half turn of points, the
loop of the first disc round a handle and its conjugate beneath the second satisfy the relations of
the loops of three points.

## Main definitions

* `Canon.GluingPattern.tripleFrontLoop`: the loop of the first of three standard discs.

## Main results

* `Canon.GluingPattern.readClass_loopTurnBack`, `Canon.GluingPattern.readClass_beneathLoop`
* `Canon.GluingPattern.eq_beneathLoop_comp_tripleFrontLoop`,
  `Canon.GluingPattern.isFrontLoop_tripleFrontLoop`
* `Canon.GluingPattern.tripleFrontLoop_unlinked`, `Canon.GluingPattern.tripleFrontLoop_nested`,
  `Canon.GluingPattern.tripleFrontLoop_linked`
-/

open CategoryTheory Equiv

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)
open DiscCocone (loopTurn loopTurnBack loopShift beneathLoop IsFrontLoop)

variable {n : ℕ} (P : GluingPattern n)

/-- The loop of the first of three standard discs round a handle. -/
def tripleFrontLoop (a : Fin n) : standard P.frontDisc 3 ⟶ standard P.frontDisc 3 :=
  P.standardLift (pathHom (P.frontLoop a 2))

theorem swapFirst_one_eq : swapFirst 1 = Equiv.swap (0 : Fin 3) 1 := by decide

/-- The standard family of three discs with the first two exchanged has their order. -/
theorem order_shadow_exchanged :
    P.order (P.shadow 3
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj
        (standard P.frontDisc 3)).as) = Equiv.swap (0 : Fin 3) 1 := by
  refine (order_shadow_relabel (swapFirst 1) (standard P.frontDisc 3).as).trans ?_
  rw [P.order_shadow_standard, swapFirst_one_eq]
  rfl

variable {P} in
/-- Exchanging the numbers of the first two of three discs exchanges those of the points. -/
theorem readClass_exchange {x y : FundamentalGroupoid (DiscEmbeddings P.orientation 3)}
    {ν ν' : Perm (Fin 3)} (h : P.order (P.shadow 3 x.as) = ν)
    (h' : P.order (P.shadow 3 y.as) = ν')
    (hS : P.order (P.shadow 3
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj x).as) =
      (Equiv.swap (0 : Fin 3) 1)⁻¹ * ν)
    (hS' : P.order (P.shadow 3
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj y).as) =
      (Equiv.swap (0 : Fin 3) 1)⁻¹ * ν')
    (f : x ⟶ y) :
    P.readClass
        (x := (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj x)
        (y := (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj y)
        hS hS' ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map f) =
      (FundamentalGroupoid.map P.exchangeFirst).map (P.readClass h h' f) := by
  revert hS hS'
  rw [swapFirst_one_eq]
  exact fun _ _ => readClass_relabel h h' (Equiv.swap 0 1) f

/-- Exchanging a loop of three standard discs. -/
theorem readClass_exchange_standard (f : standard P.frontDisc 3 ⟶ standard P.frontDisc 3) :
    P.readClass P.order_shadow_exchanged P.order_shadow_exchanged
        ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map f) =
      (FundamentalGroupoid.map P.exchangeFirst).map
        (P.readClass (P.order_shadow_standard 3) (P.order_shadow_standard 3) f) :=
  readClass_exchange (P.order_shadow_standard 3) (P.order_shadow_standard 3)
    P.order_shadow_exchanged P.order_shadow_exchanged f

variable (hturn : P.readClass (P.order_shadow_standard 3) P.order_shadow_exchanged
  (loopTurn P.frontDisc) = P.frontTurn 1 (one_mul _))

include hturn

/-- The half turn back is read as the half turn back of points. -/
theorem readClass_loopTurnBack :
    P.readClass P.order_shadow_exchanged (P.order_shadow_standard 3) (loopTurnBack P.frontDisc) =
      P.frontTurn (Equiv.swap 0 1) (Equiv.swap_mul_self _ _) := by
  suffices ∀ (μ : Perm (Fin 3)) (e : (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 1 = μ)
      (h₁ : P.order (P.shadow 3 (standard P.frontDisc 3).as) = μ)
      (k : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = μ),
      P.readClass P.order_shadow_exchanged h₁ (loopTurnBack P.frontDisc) =
        P.frontTurn (Equiv.swap 0 1) k from
    this 1 (inv_mul_cancel _) _ _
  rintro μ rfl h₁ k
  have h₂ : P.order (P.shadow 3 ((FundamentalGroupoid.map
      (DiscConfiguration.relabel (swapFirst 1)).precomp).obj
        ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).obj
          (standard P.frontDisc 3))).as) = (Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 1 := by
    refine (order_shadow_relabel (swapFirst 1) _).trans ?_
    rw [P.order_shadow_exchanged, swapFirst_one_eq]
  rw [loopTurnBack, readClass_comp (h' := h₂)]
  refine (congrArg₂ (· ≫ ·) ((readClass_exchange (P.order_shadow_standard 3)
    P.order_shadow_exchanged P.order_shadow_exchanged h₂ (loopTurn P.frontDisc)).trans
      ((congrArg _ hturn).trans (map_exchangeFirst_frontTurn P 1 (one_mul _))))
    (readClass_eqToHom _ h₁)).trans ?_
  exact Category.comp_id _

/-- The loop exchanged and conjugated by half turns is read as the loop beneath. -/
theorem readClass_beneathLoop (a : Fin n) :
    P.readClass (P.order_shadow_standard 3) (P.order_shadow_standard 3)
        (beneathLoop P.frontDisc (P.tripleFrontLoop a)) = P.beneathPointLoop a := by
  rw [beneathLoop, readClass_comp (h' := P.order_shadow_exchanged),
    readClass_comp (h' := P.order_shadow_exchanged), readClass_inv,
    P.readClass_loopTurnBack hturn, P.readClass_exchange_standard, tripleFrontLoop,
        readClass_standardLift]
  rfl

/-- The loops round unlinked handles commute, the second disc passing beneath. -/
theorem tripleFrontLoop_unlinked {i j : Fin n} (hij : P.IsUnlinked i j) :
    P.tripleFrontLoop i ≫ beneathLoop P.frontDisc (P.tripleFrontLoop j) =
      beneathLoop P.frontDisc (P.tripleFrontLoop j) ≫ P.tripleFrontLoop i := by
  refine readClass_injective (h := P.order_shadow_standard 3) (h' := P.order_shadow_standard 3) ?_
  rw [readClass_comp (h' := P.order_shadow_standard 3),
    readClass_comp (h' := P.order_shadow_standard 3), P.readClass_beneathLoop hturn,
    tripleFrontLoop, readClass_standardLift]
  exact P.frontLoop_comp_beneathPointLoop hij

/-- The relation of the loops round nested handles. -/
theorem tripleFrontLoop_nested {i j : Fin n} (hij : P.IsNested i j) :
    P.tripleFrontLoop i ≫ loopTurn P.frontDisc ≫
        (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map
          (P.tripleFrontLoop j) =
      beneathLoop P.frontDisc (P.tripleFrontLoop j) ≫ P.tripleFrontLoop i ≫
        loopTurn P.frontDisc := by
  refine readClass_injective (h := P.order_shadow_standard 3) (h' := P.order_shadow_exchanged) ?_
  rw [readClass_comp (h' := P.order_shadow_standard 3),
    readClass_comp (h' := P.order_shadow_exchanged),
    readClass_comp (h' := P.order_shadow_standard 3),
    readClass_comp (h' := P.order_shadow_standard 3), P.readClass_beneathLoop hturn, hturn,
    P.readClass_exchange_standard, tripleFrontLoop, tripleFrontLoop, readClass_standardLift,
        readClass_standardLift]
  exact P.frontLoop_frontTurn_secondLoop hij

/-- The relation of the loops round linked handles. -/
theorem tripleFrontLoop_linked {i j : Fin n} (hij : P.IsLinked i j) :
    P.tripleFrontLoop i ≫ loopTurn P.frontDisc ≫
        (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 1)).precomp).map
          (P.tripleFrontLoop j) ≫ loopTurnBack P.frontDisc =
      beneathLoop P.frontDisc (P.tripleFrontLoop j) ≫ P.tripleFrontLoop i := by
  refine readClass_injective (h := P.order_shadow_standard 3) (h' := P.order_shadow_standard 3) ?_
  rw [readClass_comp (h' := P.order_shadow_standard 3),
    readClass_comp (h' := P.order_shadow_exchanged),
    readClass_comp (h' := P.order_shadow_exchanged),
    readClass_comp (h' := P.order_shadow_standard 3), P.readClass_beneathLoop hturn, hturn,
    P.readClass_loopTurnBack hturn,
    P.readClass_exchange_standard, tripleFrontLoop, tripleFrontLoop, readClass_standardLift,
        readClass_standardLift]
  exact P.frontLoop_frontTurn_secondLoop_frontTurn hij

/-- A motion of three discs read as the two climbs of one band is one loop after the other. -/
theorem eq_beneathLoop_comp_tripleFrontLoop (a : Fin n)
    {f : standard P.frontDisc 3 ⟶ standard P.frontDisc 3}
    (hf : P.readClass (P.order_shadow_standard 3) (P.order_shadow_standard 3) f =
      P.beneathPointLoop a ≫ pathHom (P.frontLoop a 2)) :
    f = beneathLoop P.frontDisc (P.tripleFrontLoop a) ≫ P.tripleFrontLoop a := by
  refine readClass_injective (h := P.order_shadow_standard 3) (h' := P.order_shadow_standard 3) ?_
  rw [hf, readClass_comp (h' := P.order_shadow_standard 3), P.readClass_beneathLoop hturn,
    tripleFrontLoop, readClass_standardLift]

omit hturn in
/-- The loop of two discs with the last two of three in one is the loop of the first of three,
when both are read as the loop of the first point. -/
theorem isFrontLoop_tripleFrontLoop (a : Fin n)
    (p : standard P.frontDisc 2 ⟶ standard P.frontDisc 2)
    (hend : P.order (P.shadow 3
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (rotateThree 0)).precomp).obj
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).obj
          ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).obj
            (standard P.frontDisc 2)))).as) = 1)
    (hshift : P.readClass (P.order_shadow_standard 3) hend (loopShift P.frontDisc) = 𝟙 _)
    (hp : P.readClass hend hend
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (rotateThree 0)).precomp).map
        ((FundamentalGroupoid.map (DiscConfiguration.pair 1).precomp).map
          ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map p))) =
      pathHom (P.frontLoop a 2)) :
    IsFrontLoop p (P.tripleFrontLoop a) := by
  refine readClass_injective (h := P.order_shadow_standard 3) (h' := hend) ?_
  rw [readClass_comp (h' := hend), readClass_comp (h' := P.order_shadow_standard 3), hshift, hp,
    tripleFrontLoop, readClass_standardLift, Category.id_comp, Category.comp_id]

end Canon.GluingPattern

end
