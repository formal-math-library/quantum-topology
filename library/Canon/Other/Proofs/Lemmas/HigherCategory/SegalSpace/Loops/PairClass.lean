import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AlongDirection
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.PathClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.PairPaths

/-!
# Classes between loops and pairs

For a map into the strict loops in one direction, the class between two loops at `⟨2⟩` gives on
each part the class between the parts of the paths. So these classes respect the comparison of a
pair with its fold.

## Main results

* `Canon.GammaSpace.pairPathPart_loopClass`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon

namespace GammaSpace

open MultiSimplicialSpace

variable {k : ℕ} {B : GammaSpace.{0} (k + 1)}
  {e₀ : (B.obj (SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌}

/-- The index of the objects of a line. -/
abbrev lineVertex : MultiSimplex 1 :=
  (MultiSimplicialSpace.directionFunctor 0 fun _ ↦ ⦋0⦌).obj ⦋0⦌

variable (hB : IsInjectivelyFibrant B)
  (hB₀ : ∀ p, IsWeakEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from (B.obj (SegalGamma.mk 0, p))))
  [∀ m a, SSet.KanComplex (((B.strictLoops e₀).segalSpaces.obj m).obj a)]
  [∀ m, SSet.KanComplex (unitLoops B e₀ m lineVertex : SSet.{0})]
  {hΛ : (B.strictLoops e₀).IsSymmetricMonoidalNFoldSegalSpace}
  {A : GammaSpace.{0} 1} (g : A ⟶ B.strictLoops e₀)
  (v : ((A.segalSpaces.obj (SegalGamma.mk 2)) _⦋0⦌) _⦋0⦌)
  {σ : (unitLoops B e₀ (SegalGamma.mk 2) lineVertex : SSet.{0}) _⦋0⦌}
  {y : (loopCell B (SegalGamma.mk 2) lineVertex) _⦋0⦌}
  {G H : (loopCell B (SegalGamma.mk 2) lineVertex) _⦋1⦌}

/-- The part of the class of a pair is the class of the parts. -/
theorem pairPathPart_loopClass
    (h₁ : SimplicialObject.δ (loopCell B (SegalGamma.mk 2) lineVertex) 1 G = y)
    (h₀ : SimplicialObject.δ (loopCell B (SegalGamma.mk 2) lineVertex) 0 G =
      ((((segalSpacesMap g).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app (op ⦋0⦌) v).1)
    (hG : IsOverUnit G)
    (h₁' : SimplicialObject.δ (loopCell B (SegalGamma.mk 2) lineVertex) 1 H = y)
    (h₀' : SimplicialObject.δ (loopCell B (SegalGamma.mk 2) lineVertex) 0 H = σ.1)
    (hH : IsOverUnit H) (a : SegalGamma.mk 2 ⟶ SegalGamma.mk 1)
    {G₁ H₁ : (loopCell B (SegalGamma.mk 1) lineVertex) _⦋1⦌}
    {z : (loopCell B (SegalGamma.mk 1) lineVertex) _⦋0⦌}
    (eG : ((B.levels.map a).app _).app _ G = G₁) (eH : ((B.levels.map a).app _).app _ H = H₁)
    (k₁ : SimplicialObject.δ (loopCell B (SegalGamma.mk 1) lineVertex) 1 G₁ = z)
    (k₀ : SimplicialObject.δ (loopCell B (SegalGamma.mk 1) lineVertex) 0 G₁ =
      ((((segalSpacesMap g).app (SegalGamma.mk 1)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((A.segalSpaces.map a).app (op ⦋0⦌)).app (op ⦋0⦌) v)).1)
    (oG : IsOverUnit G₁)
    (k₁' : SimplicialObject.δ (loopCell B (SegalGamma.mk 1) lineVertex) 1 H₁ = z)
    (k₀' : SimplicialObject.δ (loopCell B (SegalGamma.mk 1) lineVertex) 0 H₁ =
      ((((B.strictLoops e₀).segalSpaces.map a).app (op ⦋0⦌)).app (op ⦋0⦌) σ).1)
    (oH : IsOverUnit H₁) :
    pairPathPart (hC := hΛ) g v
        (loopClass (m := SegalGamma.mk 2) (j := lineVertex) hB hB₀ h₁ h₀ hG h₁' h₀' hH) a =
      (SimplicialSpace.HomotopyCategory.ofPaths
        (hΛ.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map
          (loopClass (m := SegalGamma.mk 1) (j := lineVertex) hB hB₀ k₁ k₀ oG k₁' k₀' oH) := by
  have key : ∀ (τ : (unitLoops B e₀ (SegalGamma.mk 1) lineVertex : SSet.{0}) _⦋0⦌)
      (hτ : τ = (((B.strictLoops e₀).segalSpaces.map a).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((segalSpacesMap g).app (SegalGamma.mk 2)).app (op ⦋0⦌)).app (op ⦋0⦌) v))
      (k₀ : SimplicialObject.δ (loopCell B (SegalGamma.mk 1) lineVertex) 0 G₁ = τ.1),
      eqToHom (congrArg SimplicialSpace.HomotopyCategory.mk hτ) ≫
        (SimplicialSpace.HomotopyCategory.ofPaths
          (hΛ.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map
            ((PathGroupoid.map (((B.strictLoops e₀).segalSpaces.map a).app (op ⦋0⦌))).map
              (loopClass (m := SegalGamma.mk 2) (j := lineVertex) hB hB₀ h₁ h₀ hG h₁' h₀' hH)) =
        (SimplicialSpace.HomotopyCategory.ofPaths
          (hΛ.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map
            (loopClass (m := SegalGamma.mk 1) (j := lineVertex) hB hB₀ k₁ k₀ oG k₁' k₀' oH) := by
    rintro τ rfl k₀
    refine (Category.id_comp _).trans (congrArg (SimplicialSpace.HomotopyCategory.ofPaths
      (hΛ.isSegalSpace_segalSpaces (SegalGamma.mk 1))).map ?_)
    exact map_loopClass_levels hB hB₀ a h₁ h₀ hG h₁' h₀' hH rfl eG eH k₁ k₀ oG k₁' k₀' oH
  exact key _ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app ((segalSpacesMap g).naturality a) (op ⦋0⦌)) (op ⦋0⦌)) v) k₀

end GammaSpace

end Canon
