import Canon.Lemmas.StatementNotions.Supercohomology.Loops.Constant
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.Product
import Canon.Lemmas.StatementNotions.Supercohomology.WittGroup

/-!
# A superspace of degree five for copies of supercohomology

If `W` is a superspace of degree five for the supercohomology of degree four, then `K(A, 1) × W` is
one for the functor of pairs of a function from the components to `A` and a supercohomology class.

## Main definitions

* `StatementNotions.Delooping.copyClasses`: the delooping `K(A, 1) × W`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

namespace StatementNotions

section

variable {Y Z : Superspace.{1}} [SSet.KanComplex Y.X] [SSet.KanComplex Z.X]
  (o : Superspace.lift.obj (classifyingSuperspace .point) ⟶ Y)
  (o' : Superspace.lift.obj (classifyingSuperspace .point) ⟶ Z)

/-- The loops at the trivial map to a product are the pairs of loops. -/
noncomputable def prodAut (X : Superspace.{1}) :
    Aut (constMap (Superspace.prodLift o o') X) ≃* Aut (constMap o X) × Aut (constMap o' X) :=
  have := FurtherProofs.kanComplex_mapSpace X (Y := Y)
  have := FurtherProofs.kanComplex_mapSpace X (Y := Z)
  have := FurtherProofs.kanComplex_mapSpace X (Y := Y.prod Z)
  .ofBijective _ (bijective_mapAut_prod (Superspace.bijective_mapSpace_prod X Y Z) _)

/-- The loop of a pair is natural. -/
theorem prodAut_symm_mapAut {X X' : Superspace.{1}} (g : X ⟶ X')
    (a : Aut (constMap o X') × Aut (constMap o' X')) :
    (prodAut o o' X).symm ((mapCatPre g Y).mapAut (constMap o X') a.1,
        (mapCatPre g Z).mapAut (constMap o' X') a.2) =
      (mapCatPre g _).mapAut (constMap (Superspace.prodLift o o') X')
        ((prodAut o o' X').symm a) := by
  have := FurtherProofs.kanComplex_mapSpace X' (Y := Y.prod Z)
  obtain ⟨⟨m, n, h, h'⟩, rfl⟩ := (prodAut o o' X').surjective a
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  refine (MulEquiv.symm_apply_eq _).2 (Eq.trans ?_ (congrArg
    (fun b => prodAut o o' X ((mapCatPre g _).mapAut (constMap (Superspace.prodLift o o') X') b))
      ((prodAut o o' X').symm_apply_apply ⟨edgeHom e, n, h, h'⟩).symm))
  exact Prod.ext (Iso.ext rfl) (Iso.ext rfl)

end

/-- The product of `K(A, 1)` with a superspace of degree five for the supercohomology of degree
four. -/
noncomputable def Delooping.copyClasses (A : Type 1) [AddCommGroup A]
    (W : Delooping (supercohomologyFour ⋙ AddCommGrpCat.uliftFunctor.{1, 0})) :
    Delooping (StatementNotions.copyClasses A) where
  space := (groupSpace (Multiplicative A)).prod W.space
  zero := Superspace.prodLift (groupPoint (Multiplicative A)) W.zero
  loops X := MulEquiv.toAdditiveRight <| (MulEquiv.prodMultiplicative _ _).trans <|
    (((MulEquiv.funMultiplicative _ A).trans (.ofBijective _ bijective_loopHom)).prodCongr
      (AddEquiv.toMultiplicativeLeft (AddEquiv.ulift.symm.trans (W.loops X)))).trans
        (prodAut (groupPoint (Multiplicative A)) W.zero _).symm
  loops_map {X Y} f a := by
    refine congrArg Additive.ofMul (Eq.trans ?_ (prodAut_symm_mapAut (groupPoint (Multiplicative A))
      W.zero (Superspace.lift.map f) (loopHom _ a.1, (W.loops Y ⟨a.2⟩).toMul)))
    exact congrArg (prodAut _ _ _).symm (Prod.ext
      (mapAut_loopHom (A := Multiplicative A) (Superspace.lift.map f) a.1).symm
      (congrArg Additive.toMul (W.loops_map f ⟨a.2⟩)))

end StatementNotions
