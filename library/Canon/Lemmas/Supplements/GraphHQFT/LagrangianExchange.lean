/-
Subspaces of cohomology carried through composites of coloured cobordisms.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.HQFT.CarriedSubspaces
import Canon.Lemmas.Supplements.GraphHQFT.LagrangianTransport

/-!
# Subspaces of cohomology and composites of coloured cobordisms

A subspace of the first cohomology of an end carried through a composite is carried through the two
pieces one after the other, as classes of the pieces that agree on the middle surface come from a
class of the composite.  The restrictions of the classes of a cobordism to its two ends form a
Lagrangian relation, which gives the exchange identity of Maslov indices: composed of three in
either order, coloured cobordisms get the same sum of Maslov indices.

## Main results

* `Supplements.GraphHQFT.exists_glued_class`: classes of the pieces of a glued cobordism.
* `Supplements.GraphHQFT.push_composite`, `pull_composite`: subspaces carried through a composite.
* `Supplements.GraphHQFT.maslovIndex_exchange`: the Maslov indices of three coloured cobordisms.
-/

open Set Function Manifold AlgebraicTopology TensorCat CategoryTheory HQFT
open DefectTQFT.SurgeryHQFT FurtherTheory.GraphHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

/-- Restriction in two steps. -/
theorem map_map_apply {A B Z : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Z]
    (a : C(A, B)) (b : C(B, Z)) (c : C(A, Z)) (h : ∀ m, b (a m) = c m)
    (z : singularCohomologyB ℝ Z ℝ 1) : singularCohomologyB.map ℝ ℝ 1 a
      (singularCohomologyB.map ℝ ℝ 1 b z) = singularCohomologyB.map ℝ ℝ 1 c z := by
  obtain rfl : b.comp a = c := ContinuousMap.ext h
  exact (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 b a) z).symm

/-- **Glued classes.**  Classes of the two pieces of a glued cobordism with the same restriction to
the middle surface come from a class of the whole, as far as the restrictions to the outer surfaces
are concerned. -/
theorem exists_glued_class {Y : Type v'} [TopologicalSpace Y] {y : Y} {A B W : XCobordism.{0} Y y 2}
    {f : A.xBase₁.XHomeomorph B.xBase₀} (g : XCobordism.Gluing A B W f)
    (a : singularCohomologyB ℝ A.W ℝ 1) (b : singularCohomologyB ℝ B.W ℝ 1)
    (h : singularCohomologyB.map ℝ ℝ 1
        (⟨A.incl₁, A.isClosedEmbedding₁.continuous⟩ : C(A.xBase₁.M, A.W)) a =
      singularCohomologyB.map ℝ ℝ 1
        (⟨fun m => B.incl₀ (f.toDiffeomorph m),
          B.isClosedEmbedding₀.continuous.comp f.toDiffeomorph.continuous⟩ :
            C(A.xBase₁.M, B.W)) b) :
    ∃ c : singularCohomologyB ℝ W.W ℝ 1,
      singularCohomologyB.map ℝ ℝ 1 (⟨fun m => g.j₀ (A.incl₀ m),
          g.isClosedEmbedding₀.continuous.comp A.isClosedEmbedding₀.continuous⟩ :
            C(A.xBase₀.M, W.W)) c =
        singularCohomologyB.map ℝ ℝ 1
          (⟨A.incl₀, A.isClosedEmbedding₀.continuous⟩ : C(A.xBase₀.M, A.W)) a ∧
      singularCohomologyB.map ℝ ℝ 1 (⟨fun m => g.j₁ (B.incl₁ m),
          g.isClosedEmbedding₁.continuous.comp B.isClosedEmbedding₁.continuous⟩ :
            C(B.xBase₁.M, W.W)) c =
        singularCohomologyB.map ℝ ℝ 1
          (⟨B.incl₁, B.isClosedEmbedding₁.continuous⟩ : C(B.xBase₁.M, B.W)) b := by
  obtain ⟨j₀, j₁, hj, -⟩ := exists_bordismGluing g isClosed_empty (disjoint_bot_left (a := _))
  have e₁ : (cobordismBordism A).outEnd =
      (⟨A.incl₁, A.isClosedEmbedding₁.continuous⟩ : C(A.xBase₁.M, A.W)) :=
    ContinuousMap.ext (cobordismBordism_outCollar A)
  have e₀ : (cobordismBordism A).inEnd =
      (⟨A.incl₀, A.isClosedEmbedding₀.continuous⟩ : C(A.xBase₀.M, A.W)) :=
    ContinuousMap.ext (cobordismBordism_inCollar A)
  have e₂ : (attachedBordism f).inEnd = (⟨fun m => B.incl₀ (f.toDiffeomorph m),
      B.isClosedEmbedding₀.continuous.comp f.toDiffeomorph.continuous⟩ : C(A.xBase₁.M, B.W)) :=
    ContinuousMap.ext fun m => cobordismBordism_inCollar B _
  have e₃ : (attachedBordism f).outEnd =
      (⟨B.incl₁, B.isClosedEmbedding₁.continuous⟩ : C(B.xBase₁.M, B.W)) :=
    ContinuousMap.ext (cobordismBordism_outCollar B)
  have e₄ : (gluedBordism g).inEnd = (⟨fun m => g.j₀ (A.incl₀ m),
      g.isClosedEmbedding₀.continuous.comp A.isClosedEmbedding₀.continuous⟩ :
        C(A.xBase₀.M, W.W)) := ContinuousMap.ext (gluedBordism_inCollar g)
  have e₅ : (gluedBordism g).outEnd = (⟨fun m => g.j₁ (B.incl₁ m),
      g.isClosedEmbedding₁.continuous.comp B.isClosedEmbedding₁.continuous⟩ :
        C(B.xBase₁.M, W.W)) := ContinuousMap.ext (gluedBordism_outCollar g)
  obtain ⟨c, ha, hb⟩ := hj.exists_map_left_eq_and_map_right_eq ℝ ℝ a b (by
    refine (congrArg (fun q => singularCohomologyB.map ℝ ℝ 1 q a) e₁).trans (h.trans ?_)
    exact (congrArg (fun q => singularCohomologyB.map ℝ ℝ 1 q b) e₂).symm)
  obtain ⟨h₀, -, h₁⟩ := hj.map_ends_eq c
  refine ⟨c, ?_, ?_⟩
  · refine (congrArg (fun q => singularCohomologyB.map ℝ ℝ 1 q c) e₄).symm.trans ?_
    refine h₀.symm.trans ?_
    rw [ha]
    exact congrArg (fun q => singularCohomologyB.map ℝ ℝ 1 q a) e₀
  · refine (congrArg (fun q => singularCohomologyB.map ℝ ℝ 1 q c) e₅).symm.trans ?_
    refine h₁.symm.trans ?_
    rw [hb]
    exact congrArg (fun q => singularCohomologyB.map ℝ ℝ 1 q b) e₃

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The closed oriented surface under a coloured surface. -/
abbrev bareSurface (F : ColouredSurface S φ) : BordismB.ClosedOrientedManifold 2 where
  carrier := F.M
  orientation := F.orientation.toOrientation

/-! ### Subspaces carried through a composite -/

section Composite

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q : ColouredCobordism L N} (K : P.Composite R Q)

include K

/-- **Classes of the pieces of a composite** that agree on the middle surface come from a class of
the composite, as far as the restrictions to the outer surfaces are concerned. -/
theorem exists_composite_class (a : singularCohomologyB ℝ P.space.W ℝ 1)
    (b : singularCohomologyB ℝ R.space.W ℝ 1) (h : endRes P.target a = endRes R.source b) :
    ∃ c, endRes Q.source c = endRes P.source a ∧ endRes Q.target c = endRes R.target b := by
  let e := P.target.toDiffeomorph
  let r := P.source.toDiffeomorph
  let t := R.target.toDiffeomorph
  obtain ⟨c, h₀, h₁⟩ := exists_glued_class K.toManifoldGluing a b (by
    have h' := congrArg (singularCohomologyB.map ℝ ℝ 1
      (⟨e.symm, e.symm.continuous⟩ : C((endSurface P.space true).M, M.M))) h
    exact (map_map_apply _ _ _
      (fun m => congrArg P.space.incl₁ (e.apply_symm_apply m)) a).symm.trans
        (h'.trans (map_map_apply _ _ _ (fun _ => rfl) b)))
  refine ⟨c, ?_, ?_⟩
  · have h' := congrArg (singularCohomologyB.map ℝ ℝ 1
      (⟨r, r.continuous⟩ : C(L.M, (endSurface P.space false).M))) h₀
    exact (map_map_apply _ _ _ (fun m => (K.source_eq.1 m).symm) c).symm.trans
      (h'.trans (map_map_apply _ _ _ (fun _ => rfl) a))
  · have h' := congrArg (singularCohomologyB.map ℝ ℝ 1
      (⟨t, t.continuous⟩ : C(N.M, (endSurface R.space true).M))) h₁
    exact (map_map_apply _ _ _ (fun m => (K.target_eq.1 m).symm) c).symm.trans
      (h'.trans (map_map_apply _ _ _ (fun _ => rfl) b))

/-- A class of the composite restricts to classes of the two pieces that agree on the middle
surface. -/
theorem exists_pieces (c : singularCohomologyB ℝ Q.space.W ℝ 1) :
    ∃ a b, endRes P.target a = endRes R.source b ∧ endRes Q.source c = endRes P.source a ∧
      endRes Q.target c = endRes R.target b := by
  let j₀ : C(P.space.W, Q.space.W) := ⟨K.j₀, K.isClosedEmbedding₀.continuous⟩
  let j₁ : C(R.space.W, Q.space.W) := ⟨K.j₁, K.isClosedEmbedding₁.continuous⟩
  refine ⟨singularCohomologyB.map ℝ ℝ 1 j₀ c, singularCohomologyB.map ℝ ℝ 1 j₁ c, ?_,
    LinearMap.congr_fun (restriction_eq_comp P.source Q.source j₀ K.source_eq.1) c,
    LinearMap.congr_fun (restriction_eq_comp R.target Q.target j₁ K.target_eq.1) c⟩
  have hc : Continuous P.target.toFun :=
    P.space.isClosedEmbedding₁.continuous.comp P.target.toDiffeomorph.continuous
  refine (map_map_apply _ _ (j₀.comp ⟨P.target.toFun, hc⟩) (fun _ => rfl) c).trans
    (map_map_apply _ _ _ (fun m => ?_) c).symm
  refine ((K.glue (P.target.toDiffeomorph m)).trans
    (congrArg (fun z => K.j₁ (R.space.incl₀ z)) ?_)).symm
  exact congrArg R.source.toDiffeomorph (P.target.toDiffeomorph.symm_apply_apply m)

/-- **A subspace carried forwards through a composite** is carried through the two pieces. -/
theorem push_composite (V : Submodule ℝ (singularCohomologyB ℝ L.M ℝ 1)) :
    (V.comap (endRes Q.source)).map (endRes Q.target) =
      (((V.comap (endRes P.source)).map (endRes P.target)).comap (endRes R.source)).map
        (endRes R.target) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, b, h, h₀, h₁⟩ := exists_pieces K c
    exact ⟨b, ⟨a, Submodule.mem_comap.2 (h₀ ▸ hc), h⟩, h₁.symm⟩
  · rintro ⟨b, ⟨a, ha, h⟩, rfl⟩
    obtain ⟨c, h₀, h₁⟩ := exists_composite_class K a b h
    exact ⟨c, Submodule.mem_comap.2 (h₀ ▸ ha), h₁⟩

/-- **A subspace carried backwards through a composite** is carried through the two pieces. -/
theorem pull_composite (V : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)) :
    (V.comap (endRes Q.target)).map (endRes Q.source) =
      (((V.comap (endRes R.target)).map (endRes R.source)).comap (endRes P.target)).map
        (endRes P.source) := by
  ext z
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, b, h, h₀, h₁⟩ := exists_pieces K c
    exact ⟨a, ⟨b, Submodule.mem_comap.2 (h₁ ▸ hc), h.symm⟩, h₀.symm⟩
  · rintro ⟨a, ⟨b, hb, h⟩, rfl⟩
    obtain ⟨c, h₀, h₁⟩ := exists_composite_class K a b h.symm
    exact ⟨c, Submodule.mem_comap.2 (h₁ ▸ hb), h₀⟩

end Composite

/-! ### The exchange identity -/

/-- The collared bordism between the surfaces of a coloured cobordism. -/
def underlyingBordism {L M : ColouredSurface S φ} (P : ColouredCobordism L M) :
    BordismB (bareSurface L) (bareSurface M) :=
  ((cobordismBordism P.bare).relabelIn (M' := bareSurface L) P.source.toDiffeomorph
    ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 P.source.isPreserving)).relabelOut
      (N' := bareSurface M) P.target.toDiffeomorph.symm
        (Manifold.Orientation.Preserves.diffeomorph_symm
          ((ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 P.target.isPreserving))

/-- The subspace carried forwards through the bordism under a coloured cobordism. -/
theorem pushLagrangian_underlyingBordism {L M : ColouredSurface S φ} (P : ColouredCobordism L M)
    (V : Submodule ℝ (singularCohomologyB ℝ L.M ℝ 1)) :
    (underlyingBordism P).pushLagrangian V = (V.comap (endRes P.source)).map (endRes P.target) := by
  refine congrArg₂ (fun (p : C(L.M, P.space.W)) (q : C(M.M, P.space.W)) =>
    (V.comap (singularCohomologyB.map ℝ ℝ 1 p)).map (singularCohomologyB.map ℝ ℝ 1 q)) ?_ ?_
  · exact ContinuousMap.ext fun m => cobordismBordism_inCollar P.bare _
  · exact ContinuousMap.ext fun m => cobordismBordism_outCollar P.bare _

/-- The subspace carried backwards through the bordism under a coloured cobordism. -/
theorem pullLagrangian_underlyingBordism {L M : ColouredSurface S φ} (P : ColouredCobordism L M)
    (V : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)) :
    (underlyingBordism P).pullLagrangian V = (V.comap (endRes P.target)).map (endRes P.source) := by
  refine congrArg₂ (fun (p : C(L.M, P.space.W)) (q : C(M.M, P.space.W)) =>
    (V.comap (singularCohomologyB.map ℝ ℝ 1 q)).map (singularCohomologyB.map ℝ ℝ 1 p)) ?_ ?_
  · exact ContinuousMap.ext fun m => cobordismBordism_inCollar P.bare _
  · exact ContinuousMap.ext fun m => cobordismBordism_outCollar P.bare _

/-- **The Maslov indices of three coloured cobordisms.**  Let `PR` be composed of `P` and `R`, and
`RT` of `R` and `T`.  The Maslov indices by which the weights are corrected if `P`, `R` and `T` are
composed in this order and if `R` and `T` are composed first have the same sum. -/
theorem maslovIndex_exchange {K L M N : ColouredSurface S φ} {P : ColouredCobordism K L}
    {R : ColouredCobordism L M} {T : ColouredCobordism M N} {PR : ColouredCobordism K M}
    {RT : ColouredCobordism L N} (h₁ : P.Composite R PR) (h₂ : R.Composite T RT)
    {βL : LinearMap.BilinForm ℝ (singularCohomologyB ℝ L.M ℝ 1)}
    {βM : LinearMap.BilinForm ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    (hβL : (bareSurface L).IsCupPairing (p := 1) (q := 1) ℝ βL)
    (hβM : (bareSurface M).IsCupPairing (p := 1) (q := 1) ℝ βM)
    {lK : Submodule ℝ (singularCohomologyB ℝ K.M ℝ 1)}
    {lL : Submodule ℝ (singularCohomologyB ℝ L.M ℝ 1)}
    {lM : Submodule ℝ (singularCohomologyB ℝ M.M ℝ 1)}
    {lN : Submodule ℝ (singularCohomologyB ℝ N.M ℝ 1)}
    (hK : (bareSurface K).IsLagrangianB lK) (hL : (bareSurface L).IsLagrangianB lL)
    (hM : (bareSurface M).IsLagrangianB lM) (hN : (bareSurface N).IsLagrangianB lN) :
    βL.maslovIndexB ((lK.comap (endRes P.source)).map (endRes P.target)) lL
        ((lM.comap (endRes R.target)).map (endRes R.source)) +
      βM.maslovIndexB ((lK.comap (endRes PR.source)).map (endRes PR.target)) lM
        ((lN.comap (endRes T.target)).map (endRes T.source)) =
    βM.maslovIndexB ((lL.comap (endRes R.source)).map (endRes R.target)) lM
        ((lN.comap (endRes T.target)).map (endRes T.source)) +
      βL.maslovIndexB ((lK.comap (endRes P.source)).map (endRes P.target)) lL
        ((lN.comap (endRes RT.target)).map (endRes RT.source)) := by
  obtain ⟨βK, hβK, hK⟩ := hK
  obtain ⟨βN, hβN, hN⟩ := hN
  have hx := BordismB.maslovIndexB_exchange (underlyingBordism R) hβL hβM
    ((underlyingBordism P).isLagrangianB_pushLagrangian hβK hβL hK)
    (hL.of_isCupPairing hβL) (hM.of_isCupPairing hβM)
    ((underlyingBordism T).isLagrangianB_pullLagrangian hβM hβN hN)
  rw [pushLagrangian_underlyingBordism, pushLagrangian_underlyingBordism,
    pushLagrangian_underlyingBordism, pullLagrangian_underlyingBordism,
    pullLagrangian_underlyingBordism, pullLagrangian_underlyingBordism] at hx
  rw [push_composite h₁, pull_composite h₂]
  exact hx

end Supplements.GraphHQFT

end
