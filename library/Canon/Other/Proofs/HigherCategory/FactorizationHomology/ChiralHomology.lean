import Canon.Other.Proofs.Category.GammaCategory
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.DiscsOver

/-!
# Topological chiral homology

An algebra over little discs gives a diagram on the category of discs over a framed manifold,
sending a family of discs to the tensor product of as many copies of the algebra. Its colimit is
the topological chiral homology of the manifold.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem SegalGamma.comp_sumMap {X Y : SegalGamma} (f : X ⟶ Y) (hf : ∀ i, f.toFun i ≠ none) :
    f ≫ sumMap Y.card = sumMap X.card := by
  refine SegalGamma.Hom.ext (funext fun i ↦ ?_)
  show (f.toFun i).bind (fun _ ↦ some 0) = some 0
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hf i)
  rw [hj]
  rfl

theorem SegalGamma.eqToHom_ne_none {X Y : SegalGamma} (h : X = Y) (i : Fin X.card) :
    (eqToHom h).toFun i ≠ none := by
  subst h
  exact Option.some_ne_none i

namespace DiscCone

variable {M : FramedSubmanifold n E}

/-- The forgetful functor followed by the inclusion of `A` into little discs. -/
noncomputable abbrev forgetToLittleDiscs (M : FramedSubmanifold n E) :
    discsOver M ⟶ LittleDiscs.nerve n :=
  discsOverForget M ≫ (LittleDiscs.activePart n).ι

/-- The maps of pointed sets under a simplex of `A_M` forget no point. -/
theorem chain_map_ne_none {m : SimplexCategoryᵒᵖ} (x : (discsOver M).obj m)
    {i j : Fin (m.unop.len + 1)} (f : i ⟶ j) (a : Fin _) :
    ((NerveSection.chain (forgetToLittleDiscs M ≫ LittleDiscs.toGamma n) x).map f).toFun a ≠
      none :=
  discsPart_active _ _ (isSome_vertexObj_lastFace x.2 i) (isSome_vertexObj_lastFace x.2 j) _
    (((((DiscCone.nerve M).map (DiscCone.lastFace m.unop).op x.1).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌))
      (ComposableArrows.mk₀ (CoherentProjection.twoPointPath
        (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{0} (Fin (m.unop.len + 1)))) ⟨⟨j⟩⟩ f.le))) a

end DiscCone

namespace DiscAlgebra

variable {S : SymmetricMonoidalQuasicategory.{u}}

/-- The diagram `A_M → A → S`: a family of `k` discs in `M` goes to the tensor product of `k`
copies of the algebra.

-/
noncomputable def discsDiagram (A : DiscAlgebra n S) (M : FramedSubmanifold n E) :
    SSet.uliftFunctor.{u, 0}.obj (discsOver M) ⟶ S.underlying :=
  (A.toSection.pullback (DiscCone.forgetToLittleDiscs M)).pushforward
    (fun x ↦ SegalGamma.sumMap _)
    fun g x ↦ (SegalGamma.comp_sumMap _ fun a h ↦ by
      rcases hb : (eqToHom (NerveSection.right_chain_map
        (DiscCone.forgetToLittleDiscs M ≫ LittleDiscs.toGamma n) g x)).toFun a with - | b
      · exact SegalGamma.eqToHom_ne_none _ a hb
      · change ((eqToHom (NerveSection.right_chain_map
          (DiscCone.forgetToLittleDiscs M ≫ LittleDiscs.toGamma n) g x)).toFun a).bind _ = none
            at h
        rw [hb] at h
        exact DiscCone.chain_map_ne_none x (homOfLE (Fin.le_last _)) b h).symm

/-- `X` is the topological chiral homology of the framed manifold `M` with coefficients in the
algebra `A`: the cone point of a colimit cocone under the diagram on discs over `M`.


-/
def IsChiralHomology (A : DiscAlgebra n S) (M : FramedSubmanifold n E)
    (X : S.underlying _⦋0⦌) : Prop :=
  ∃ η : (SSet.coconeSpace_o (A.discsDiagram M)) _⦋0⦌,
    SSet.IsColimitCocone_o η ∧ (SSet.coconeSpace_o.apex _).app _ η = X

end DiscAlgebra

end Canon
