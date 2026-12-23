import Canon.Lemmas.PointedMorita.ClosedCoverRegions
import Canon.Lemmas.PointedMorita.Proofs.ClosedCoversFinal
import Canon.Lemmas.PointedMorita.Proofs.MovingSpaces
import Canon.Lemmas.PointedMorita.Proofs.PositionsContractible

/-!
# Moving and fixed hyperplanes

The spaces of cells with moving hyperplanes are the total spaces, over all covers of the axes, of
the spaces of factorization algebras that are constructible for the hyperplanes of a cover.  The
covers without overlaps form a contractible final part.  So the total spaces are weakly equivalent
to the spaces of factorization algebras for fixed hyperplanes.

## Main definitions

* `FactorizationHomology.ClosedCover.actDegeneracy`: the degeneracies of covers act on diagrams.

## Main results

* `FactorizationHomology.ClosedCover.hasContractibleFinalParts_toIndex`
* `FactorizationHomology.areWeaklyEquivalent_movingSpaces`
-/

universe u

open CategoryTheory HigherCat CobordismProgram Opposite InfinityCat PointedMorita

noncomputable section

namespace FactorizationHomology

variable {n m : ℕ}

namespace ClosedCover

variable {E : Type*} [Category* E]
  (Z : E × (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The degeneracies from the multi-indices of covers to those of their stratifications, acting on a
family of diagrams. -/
def actDegeneracy : (𝟭 E).prod (toStratification n m) ⋙ (𝟭 E).prod (Stratification.toIndex n m) ⋙
    Z ⟶ (𝟭 E).prod (toIndex n m) ⋙ Z :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 E)) (degeneracy n m)) Z

/-- The degeneracy of a cover whose intervals only touch acts by weak equivalences. -/
theorem isWeakEquivalence_actDegeneracy {R : ClosedCover n m}
    (h : ∀ d (j : Fin (R.index (Fin.castAdd m d.castSucc)).len),
      R.left d j.succ = R.right d j.castSucc) {K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ}
    {f : (toIndex n m).obj R ⟶ K} (hf : IsIso f) (e : E) : IsWeakEquivalence
      ((actDegeneracy Z).app (e, R) ≫ Z.map ((𝟙 e, f) : (e, (toIndex n m).obj R) ⟶ (e, K))) := by
  have h₁ : IsIso ((NatTrans.prod (𝟙 (𝟭 E)) (degeneracy n m)).app (e, R)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstanceAs (IsIso (𝟙 e)), isIso_degeneracy_app h⟩
  have h₂ : IsIso ((𝟙 e, f) : (e, (toIndex n m).obj R) ⟶ (e, K)) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, hf⟩
  exact (isWeakEquivalence_of_isIso (Z.map _)).comp (isWeakEquivalence_of_isIso (Z.map _))

/-- The covers without overlaps and repetitions form contractible final parts of the covers over a
multi-index. -/
theorem hasContractibleFinalParts_toIndex :
    HasContractibleFinalParts (toIndex n m) fun R K f => ∀ e : E, IsWeakEquivalence
      ((actDegeneracy Z).app (e, R) ≫ Z.map ((𝟙 e, f) : (e, (toIndex n m).obj R) ⟶ (e, K))) :=
  fun K => ⟨Stratification.Positions K.unop, inferInstance, Stratification.Positions.over K ⋙
    CostructuredArrow.pre Stratification.toClosedCover (toIndex n m) K, fun s =>
      isWeakEquivalence_actDegeneracy Z (R := Stratification.toClosedCover.obj s.toStratification)
        (fun d j => (Fin.snoc_castSucc (α := fun _ => EReal) ⊤ (fun i => (s.cut d i : EReal)) j).symm)
        (inferInstance : IsIso (𝟙 K)),
    Stratification.Positions.isWeakEquivalence_nerve K.unop, isWeakEquivalence_nerve_closedCover K⟩

end ClosedCover

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}
  {𝒯 : Set (Set (Fin n))}

/-- **The spaces of cells with moving hyperplanes are weakly equivalent to those with fixed
hyperplanes.** -/
theorem areWeaklyEquivalent_movingSpaces {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hZ : AreWeaklyEquivalent ((𝟭 SegalGamma).prod (Stratification.toIndex n m) ⋙
      Functor.uncurry.obj Z) (factorizationSpaces π 𝒯 h)) :
    AreWeaklyEquivalent (Functor.uncurry.obj (movingSpaces π 𝒯 h)) (Functor.uncurry.obj Z) :=
  have h : AreWeaklyEquivalent ((𝟭 SegalGamma).prod (ClosedCover.toStratification n m) ⋙
      factorizationSpaces π 𝒯 h) _ := AreWeaklyEquivalent.whiskerLeft _ (hZ.symm _ _)
  (h.uliftHomotopyLan (ClosedCover.toIndex n m)).trans _ _ _
    (ClosedCover.hasContractibleFinalParts_toIndex _).areWeaklyEquivalent_uliftHomotopyLan

end FactorizationHomology
