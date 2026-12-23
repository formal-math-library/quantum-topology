import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootsFunctor
import Canon.Lemmas.LanglandsStatement.SquareRootGerbe.Trivial
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport
import Canon.Lemmas.SatakeTheory.Tori.Fibres.GerbeProduct

/-!
# Trivial roots on chains on the curve

When a line on the stack of bundles is trivial, the chains of modifications over an operation have
trivial roots at all their cuts.

## Main definitions and results

* `SatakeTheory.Tori.trivialRoots`: the chains with the trivial roots, with
  `trivialRoots_comp_forgetCurveRoots`.
* `SatakeTheory.Tori.trivialRootsCut`: the root at a cut is the trivial one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke SatakeTheory.ModuleFibre

namespace SatakeTheory.Tori

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  (t : StackLine.Iso (StackLine.trivial (bunStack X G)) L) (ρ : ModuleOperation.{u + 1})

/-- The trivial root at a bundle. -/
abbrev trivialRoot (b : (bunStack X G).obj) : RootAt L b :=
  ⟨(sqrtSectionPoint t b).root, (sqrtSectionPoint t b).invertible, (sqrtSectionPoint t b).square,
    (sqrtSectionPoint t b).square_surjective⟩

variable {ρ}

/-- The map of trivial roots at a cut of a map of chains. -/
def trivialRootMap {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (D : GlobalCut ρ) :
    (trivialRoot t ((cutFunctor D).obj a)).point ⟶ (trivialRoot t ((cutFunctor D).obj b)).point :=
  (sqrtSection t).map ((cutFunctor D).map φ)

theorem trivialRootMap_id (a : (curveFibre X G ρ).obj) (D : GlobalCut ρ) :
    trivialRootMap t (𝟙 a) D = 𝟙 _ := by
  rw [trivialRootMap, (cutFunctor D).map_id]
  exact (sqrtSection t).map_id _

theorem trivialRootMap_comp {a b c : (curveFibre X G ρ).obj} (φ : a ⟶ b) (ψ : b ⟶ c)
    (D : GlobalCut ρ) :
    trivialRootMap t (φ ≫ ψ) D = trivialRootMap t φ D ≫ trivialRootMap t ψ D := by
  rw [trivialRootMap, (cutFunctor D).map_comp]
  exact (sqrtSection t).map_comp _ _

theorem trivialRootMap_point {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (D : GlobalCut ρ) :
    (trivialRootMap t φ D).point = (cutFunctor D).map φ :=
  rfl

variable (ρ)

/-- **The chains over an operation with the trivial roots.** -/
def trivialRoots : (curveFibre X G ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory :=
  rootsFunctor (BasedFunctor.id _) (fun w D => trivialRoot t ((cutFunctor D).obj w))
    (fun φ D => trivialRootMap t φ D) (fun φ D => trivialRootMap_point t φ D)
    (fun w D => trivialRootMap_id t w D) fun φ ψ D => trivialRootMap_comp t φ ψ D

/-- The root at a cut of a chain with trivial roots. -/
theorem rootPoint_trivialRoots {ρ : ModuleOperation.{u + 1}} (a : (curveFibre X G ρ).obj)
    (D : GlobalCut ρ) : ((trivialRoots t ρ).obj a).1.rootPoint (cutAt a D) =
      (trivialRoot t ((cutFunctor D).obj a)).point :=
  rootPoint_withRoots a (fun D => trivialRoot t ((cutFunctor D).obj a)) D

/-- The chains of a map of chains with trivial roots. -/
theorem forgetCurveRoots_map_trivialRoots {ρ : ModuleOperation.{u + 1}}
    {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) :
    (forgetCurveRoots L ρ).map ((trivialRoots t ρ).map φ) = φ :=
  (rootsFunctorMap_spec (BasedFunctor.id _) (fun w D => trivialRoot t ((cutFunctor D).obj w))
    (fun φ D => trivialRootMap t φ D) (fun φ D => trivialRootMap_point t φ D) φ).1

/-- Its map of roots at a cut. -/
theorem rootHom_trivialRoots {ρ : ModuleOperation.{u + 1}} {a b : (curveFibre X G ρ).obj}
    (φ : a ⟶ b) (D : GlobalCut ρ) : rootHom ((trivialRoots t ρ).map φ) D =
      eqToHom (rootPoint_trivialRoots t a D) ≫ trivialRootMap t φ D ≫
        eqToHom (rootPoint_trivialRoots t b D).symm :=
  (rootsFunctorMap_spec (BasedFunctor.id _) (fun w D => trivialRoot t ((cutFunctor D).obj w))
    (fun φ D => trivialRootMap t φ D) (fun φ D => trivialRootMap_point t φ D) φ).2 D

/-- They are the given chains. -/
theorem trivialRoots_comp_forgetCurveRoots :
    (trivialRoots t ρ).comp (forgetCurveRoots L ρ) = BasedFunctor.id _ := by
  have ext : ∀ P Q : (curveFibre X G ρ).toBasedCategory ⥤ᵇ (curveFibre X G ρ).toBasedCategory,
      P.toFunctor = Q.toFunctor → P = Q := by
    rintro ⟨P, _⟩ ⟨Q, _⟩ (rfl : P = Q)
    rfl
  exact ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) fun a b φ =>
    (forgetCurveRoots_map_trivialRoots t φ).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

variable {ρ} (D : GlobalCut ρ)

/-- The root at a cut is the trivial one. -/
def trivialRootsCut : (trivialRoots t ρ).comp (rootFunctor L D) ⟶
    (cutFunctor D).comp (sqrtSection t) where
  app a := eqToHom (rootPoint_trivialRoots t a D)
  naturality a b φ := by
    have key : ∀ {A A' B B' : SquareRootPoint L} (e : A = A') (f : A' ⟶ B') (e' : B = B')
        (g : A ⟶ B), g = eqToHom e ≫ f ≫ eqToHom e'.symm → g ≫ eqToHom e' = eqToHom e ≫ f := by
      rintro A _ B _ rfl f rfl _ rfl
      simp
    exact key (rootPoint_trivialRoots t a D) (trivialRootMap t φ D) (rootPoint_trivialRoots t b D)
      _ (rootHom_trivialRoots t φ D)
  isHomLift' a := by
    have h : ∀ {P P' : SquareRootPoint L} (e : P = P'),
        (squareRootGerbe L).p.map (eqToHom e) = eqToHom (congrArg (squareRootGerbe L).p.obj e) := by
      rintro P _ rfl
      exact (squareRootGerbe L).p.map_id _
    refine IsHomLift.of_fac' _ _ _ rfl rfl ((h _).trans ?_)
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

/-- **The bundle at a cut with its trivial root and the tuple of points.** -/
def trivialRootsCutTuple : (trivialRoots t ρ).comp (cutTuple L D) ⟶
    (ClassicalPrestack.prodLift (cutFunctor D) (tupleFunctor X G ρ)).comp (prodSection _ t) :=
  prodLiftMap (trivialRootsCut t D) (eqToHom (congrArg (BasedFunctor.comp · (tupleFunctor X G ρ))
    (trivialRoots_comp_forgetCurveRoots t ρ)))

end SatakeTheory.Tori

end
