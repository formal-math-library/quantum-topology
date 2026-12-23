/-
The braiding of the modules of the central Hopf monad and that of representations of the double.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Proofs.ModulesBraiding
import Canon.Lemmas.Hopf.DoubleCenter.CentralIso
import Canon.Lemmas.Hopf.DoubleCenter.InductionBraiding

/-!
# The braiding of the modules of the central Hopf monad of `H`-mod

The modules of the central Hopf monad of a rigid category are braided
(`CategoryTheory.Centralizer.Structure.modulesBraidingIso`), and so are the representations of a
quasitriangular Hopf algebra (`Hopf.FDRep.braidedCategory`). For the representations of a
finite-dimensional Hopf algebra `H` the modules are the representations of the Drinfeld double of
`H`, and the two braidings are the same linear maps. The central Hopf monad is taken in the monoidal
opposite, so the factors change places.

## Main results

* `SharedLemmasB.exists_modulesBraidingIso_eq`
-/

universe u

open CategoryTheory MonoidalCategory Hopf Hopf.FDRep Hopf.DrinfeldDouble

noncomputable section

namespace SharedLemmasB

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The module over induction from `H` to the Drinfeld double that is given by a module of an
isomorphic monad on the monoidal opposite. -/
def inducedModule {T : Monad (FDRep k H)ᴹᵒᵖ} (e : T ≅ (inductionMonad (inrBialgHom k H)).mop)
    (M : T.Algebra) : (inductionMonad (inrBialgHom k H)).Algebra where
  A := M.A.unmop
  a := (e.inv.app M.A ≫ M.a).unmop
  unit := congrArg Quiver.Hom.unmop ((Monad.algebraFunctorOfMonadHom e.inv).obj M).unit
  assoc := congrArg Quiver.Hom.unmop ((Monad.algebraFunctorOfMonadHom e.inv).obj M).assoc

/-- Two actions after isomorphisms of the objects that act. -/
private theorem comp_tensorHom_eq {C : Type*} [Category C] [MonoidalCategory C]
    {V A B A' B' M N : C} (r : V ⟶ A ⊗ B) (f : A ≅ A') (g : B ≅ B') (a : A ⟶ M) (b : B ⟶ N) :
    r ≫ (a ⊗ₘ b) = (r ≫ (f.hom ⊗ₘ g.hom)) ≫ ((f.inv ≫ a) ⊗ₘ (g.inv ≫ b)) := by
  simp

/-- The central Hopf monad of the representations of `H` is induction to the Drinfeld double, and
the braiding of two of its modules is the braiding of the representations of the double. -/
theorem exists_modulesBraidingIso_eq [RigidCategory (FDRep k H)ᴹᵒᵖ]
    {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure) [s.toMonad.IsBimonad] :
    ∃ e : s.toMonad ≅ (inductionMonad (inrBialgHom k H)).mop, Monad.IsBimonadHom e.hom ∧
      ∀ M N : s.toMonad.Algebra, (s.modulesBraidingIso M N).hom.f.unmop.1 =
        ((braidedCategory (isUniversalRMatrix_rMatrix k H)).braiding
          ((algebraToRep _).obj (inducedModule e N))
          ((algebraToRep _).obj (inducedModule e M))).hom.1 := by
  obtain ⟨e, he, hR, -⟩ := DoubleCenter.exists_iso_inductionMonad s
  refine ⟨e, he, fun M N => ?_⟩
  have h := (comp_tensorHom_eq (s.rMatrix M.A N.A) ((MonadIso.toNatIso e).app N.A)
    ((MonadIso.toNatIso e).app M.A) N.a M.a).trans (congrArg (· ≫ _) (hR M.A N.A))
  exact (congrArg (fun f => f.unmop.1) h).trans
    (inducedRMatrix_action (isUniversalRMatrix_rMatrix k H) (inducedModule e N) (inducedModule e M))

end SharedLemmasB
