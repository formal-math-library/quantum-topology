import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.MainEquivalence.LeviTwist.RootEquivalence
import Canon.Lemmas.MainEquivalence.Lines.GerbeLoci
import Canon.MainEquivalence.TwistedChains

/-!
# Chains with roots of lines that differ by a square

Let two lines on the stack of bundles differ by the square of a line.  The product with this line
is an equivalence of the square roots of the first one with those of the second one, so chains of
modifications with roots of either line are the same.

## Main definitions

* `MainEquivalence.twistedFibre`: the product of the roots of chains over one operation with a line.

## Main results

* `MainEquivalence.isPointEquivalence_twistedFibre`: it is an equivalence.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SatakeTheory

namespace MainEquivalence

namespace LeviTwist

variable {k : Type u} [CommRing k] {Y : ClassicalPrestack k} {N R L : StackLine Y}
  (e : StackLine.Iso (N.tensor (R.tensor R)) L)

/-- Maps of square roots are those of their products with a line. -/
theorem bijective_map_rootTwistAlong (P Q : (squareRootGerbe N).obj) :
    Function.Bijective ((rootTwistAlong (.id _) e).map : (P ⟶ Q) → _) :=
  (SatakeTheory.MainEquivalence.bijective_map_squareRootGerbeMap (F := .id _) (L := L) e
    Function.bijective_id).comp (bijective_map_rootTwist N R P Q)

/-- Every square root is the product of one of the first line, at the same point. -/
theorem exists_untwisted (Q : SquareRootPoint L) :
    ∃ (M : ModuleCat.{u} (Y.p.obj Q.point)) (hM : Module.Invertible (Y.p.obj Q.point) M)
      (s : M →ₗ[Y.p.obj Q.point] M →ₗ[Y.p.obj Q.point] N.module Q.point)
      (hs : Function.Surjective (TensorProduct.lift s))
      (f : SquareRootPoint.Hom ((rootTwistAlong (.id _) e).obj ⟨Q.point, M, hM, s, hs⟩) Q),
      f.point = 𝟙 Q.point := by
  let S : SquareRootPoint (N.tensor (R.tensor R)) :=
    ⟨Q.point, Q.root, Q.invertible, Q.square.compr₂ (e.app Q.point).symm.toLinearMap, by
      rw [TensorProduct.lift_compr₂]
      exact (e.app Q.point).symm.surjective.comp Q.square_surjective⟩
  let U := untwistedRoot S
  refine ⟨U.root, U.invertible, U.square, U.square_surjective,
    ⟨𝟙 Q.point, (untwistedHom S).root, (untwistedHom S).root_smul,
      (untwistedHom S).span_range_root, fun x y => ?_⟩, rfl⟩
  exact (e.naturality (𝟙 Q.point) _).symm.trans ((congrArg (e.app Q.point)
    ((untwistedHom S).map_square x y)).trans ((e.app Q.point).apply_symm_apply _))

end LeviTwist

open LeviTwist

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L L' R : StackLine (bunStack X G)}
  (e : StackLine.Iso (L.tensor (R.tensor R)) L')

/-- Maps of chains with roots are those of the products of the roots with a line. -/
theorem bijective_map_twistedChains (A B : RootedGlobalChain.{u, w} L) :
    Function.Bijective ((twistedChains e).map : (A ⟶ B) → _) := by
  have key {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation} :=
    bijective_map_rootTwistAlong e (A.rootPoint D) (B.rootPoint c)
  let F {A B : RootedGlobalChain.{u, w} L} (f : A ⟶ B) :
    RootedGlobalChain.Hom ((twistedChains e).obj A) ((twistedChains e).obj B) :=
    (twistedChains e).map f
  refine ⟨fun f g (h : F f = F g) => RootedGlobalChain.Hom.ext' (congrArg (·.chain) h)
    fun h₁ h₂ => congrArg SquareRootPoint.Hom.root
      (key.1 (LanglandsSpectral.RootedGlobalChain.root_congr h h₁ h₂)),
    fun (g : RootedGlobalChain.Hom ((twistedChains e).obj A) ((twistedChains e).obj B)) => ?_⟩
  choose r hr using fun (D : GlobalCut A.chain.operation) (c : GlobalCut B.chain.operation)
    (h : D = c.lift g.chain.operation) => key.2 (g.root h)
  exact ⟨⟨g.chain, r _ _, fun h => (congrArg SquareRootPoint.Hom.point (hr _ _ h)).trans
    (g.root_point h)⟩, RootedGlobalChain.Hom.ext' rfl
      fun h _ => congrArg SquareRootPoint.Hom.root (hr _ _ h)⟩

/-- Every chain with roots of the second line comes from one with roots of the first. -/
theorem exists_twistedChains_hom (B : RootedGlobalChain.{u, w} L') :
    ∃ (A : RootedGlobalChain.{u, w} L) (h : A.chain = B.chain) (f : (twistedChains e).obj A ⟶ B),
      RootedGlobalChain.Hom.chain f = eqToHom h := by
  choose M hM s hs f hf using fun c => exists_untwisted e (B.rootPoint c)
  refine ⟨⟨B.chain, M, hM, s, hs⟩, rfl, ⟨𝟙 B.chain, fun {D c} h => f D ≫
    RootedGlobalChain.castPoint (RootedGlobalChain.eq_of_eq_lift_id h), fun {D c} h => ?_⟩, rfl⟩
  exact (congrArg (· ≫ _) (hf D)).trans ((Category.id_comp _).trans
    (RootedGlobalChain.castPoint_point (A := B) (RootedGlobalChain.eq_of_eq_lift_id h) _))

variable (ρ : ModuleOperation.{u + 1})

/-- **The product of the roots of chains over one operation with a line.** -/
def twistedFibre :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L' ρ).toBasedCategory :=
  fibreFunctor (twistedChains e) (𝟭 _) rfl (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) (rootedCurveBase_exists_lift L')
    (rootedCurveBase_existsUnique_factor L') ρ

/-- **Chains with roots of lines that differ by a square are the same.** -/
theorem isPointEquivalence_twistedFibre : IsPointEquivalence (twistedFibre e ρ) where
  bijective_map a b := by
    refine ⟨fun f g h => Subtype.ext ((bijective_map_twistedChains e _ _).1
      (congrArg Subtype.val h)), fun g => ?_⟩
    obtain ⟨f, hf⟩ := (bijective_map_twistedChains e _ _).2 g.1
    refine ⟨⟨f, IsHomLift.of_fac' _ _ _ a.2 b.2 ?_⟩, Subtype.ext hf⟩
    exact (congrArg (fun m => ((rootedCurveBase L').map m).1) hf).trans
      ((fiber_map_fst (rootedCurveBase L') g).trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
  reachesPoints b := by
    obtain ⟨A, h, f, hf⟩ := exists_twistedChains_hom e b.1
    have h₁ : A.chain.operation = ρ := (congrArg GlobalChain.operation h).trans b.2
    refine ⟨⟨A, h₁⟩, ⟨f, IsHomLift.of_fac' _ _ _ h₁ b.2 ?_⟩,
      IsHomLift.of_fac' _ _ _ (congrArg GlobalChain.algebra h) rfl ?_⟩
    · exact (congrArg (GlobalChain.toOperation.map ·) hf).trans ((eqToHom_map _ _).trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)
    · exact (congrArg (GlobalChain.toAlgebra.map ·) hf).trans ((eqToHom_map _ _).trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm)

end MainEquivalence
