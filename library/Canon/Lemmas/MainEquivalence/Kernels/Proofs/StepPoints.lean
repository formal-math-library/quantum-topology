import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepFrames
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepLoops

/-!
# Frames of the discs of a chain on the curve

The first bundle of a chain on the curve has a section over the disc at a rational point.  Then the
discs of the chain at this point have a frame off the point, and maps of chains keep it.

## Main definitions

* `SatakeTheory.MainEquivalence.curveOuter`: the disc of a chain with this frame.

## Main results

* `SatakeTheory.MainEquivalence.isOuterHom_curveOuter`
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  InfinityCat DerivedGeometry LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsTheory (aroundAll)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

/-- The colours that act do so at one label. -/
def ActsAt (ρ : ModuleOperation.{w}) (l : Fin ρ.tgt.size) : Prop :=
  ∀ a j, ModuleOperation.Reaches ρ a j → j = l

/-- Off the label the first bundle is that of every part. -/
theorem start_le_lift_topNode {ρ : ModuleOperation.{u + 1}} {κ : ColourOperation.{u + 1}}
    (t : CrossMap ρ κ) {l : Fin ρ.tgt.size} (hl : ActsAt ρ l)
    (h : (colour (ColourOperation.toFactorisation.obj κ)).isHecke = true) :
    (GlobalCut.start ρ).1 ≤ t.lift (topNode h) := by
  refine ⟨fun j hj => hj.elim, fun a _ j hj => ?_⟩
  obtain ⟨c, hc⟩ := t.inputsBelow_nonempty h
  obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1 (t.inputsBelow_subset hc).1
  obtain ⟨-, c', h₁, h₂⟩ := hc
  obtain ⟨i, -, hi⟩ := t.exists_reaches h₁ h₂ ⟨l', hl', 0, rfl⟩
  exact ⟨i, trivial, hi.trans ((hl _ _ ⟨l', hl', 0, rfl⟩).trans (hl _ _ hj).symm)⟩

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : ModuleOperation.{u + 1}}

/-- Off the label the first bundle of a chain is that of every disc. -/
theorem cutAt_start_le_lift {l : Fin ρ.tgt.size} (hl : ActsAt ρ l) (a : (curveFibre X G ρ).obj)
    {B : ColourChain.{u, u + 1} X G} (t : CrossChain a.1 B)
    (h : (colour B.chain.operation).isHecke = true) :
    (cutAt a (GlobalCut.start ρ)).1 ≤ t.operation.lift (B.node (topNode h)) := by
  obtain ⟨τ, ⟨op, R, p, hp, tor, r, r₁, r₂⟩, e'⟩ := B
  dsimp only at e' h
  subst e'
  obtain ⟨⟨ρ, R', p', tor', r', r₁', r₂'⟩, hA⟩ := a
  obtain ⟨o, φ, hpts, res, hnat⟩ := t
  dsimp only
  revert o
  change ρ = _ at hA
  subst hA
  intro o hpts res hnat
  exact (congrArg Subtype.val (LanglandsTheory.Hecke.lift_id _)).le.trans
    (start_le_lift_topNode o hl h)

end Chains

section Outer

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {ρ ρ' : ModuleOperation.{u + 1}} {b : (squareRootGerbe L).obj}

/-- A map of chains takes maps to their first bundles to each other. -/
def StartsTo {a : (rootedCurveFibre L ρ).obj} {a' : (rootedCurveFibre L ρ').obj} (f : a.1 ⟶ a'.1)
    (q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a)
    (q' : b ⟶ (rootFunctor L (GlobalCut.start ρ')).obj a') : Prop :=
  ∃ h : cutAt ((forgetCurveRoots L ρ).obj a) (GlobalCut.start ρ) =
      (cutAt ((forgetCurveRoots L ρ').obj a') (GlobalCut.start ρ')).lift
        (GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain f)),
    q ≫ RootedGlobalChain.Hom.root f h = q'

namespace StartsTo

omit [IsAlgClosed k] [Algebra.FiniteType k H]

theorem comp {ρ'' : ModuleOperation.{u + 1}} {a : (rootedCurveFibre L ρ).obj}
    {a' : (rootedCurveFibre L ρ').obj} {a'' : (rootedCurveFibre L ρ'').obj} {f : a.1 ⟶ a'.1}
    {g : a'.1 ⟶ a''.1} {q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a}
    {q' : b ⟶ (rootFunctor L (GlobalCut.start ρ')).obj a'}
    {q'' : b ⟶ (rootFunctor L (GlobalCut.start ρ'')).obj a''} (hf : StartsTo f q q')
    (hg : StartsTo g q' q'') : StartsTo (f ≫ g) q q'' := by
  obtain ⟨h, rfl⟩ := hf
  obtain ⟨h', rfl⟩ := hg
  have e := h.trans ((congrArg (GlobalCut.lift _) h').trans (lift_lift _ _ _))
  exact ⟨e, (congrArg (q ≫ ·) (RootedGlobalChain.Hom.comp_root f g e h h')).trans
    (Category.assoc _ _ _).symm⟩

/-- A map of chains over one operation. -/
theorem of_map {a a' : (rootedCurveFibre L ρ).obj} (φ : a ⟶ a')
    (q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a) :
    StartsTo φ.1 q (q ≫ (rootFunctor L (GlobalCut.start ρ)).map φ) :=
  ⟨cutAt_lift ((forgetCurveRoots L ρ).map φ) _, rfl⟩

/-- A chain and its part, when nothing acts before this part. -/
theorem of_transport {o : ρ ⟶ ρ'} (h : GlobalCut.start ρ = (GlobalCut.start ρ').lift o)
    (a : (rootedCurveFibre L ρ).obj) (q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a) :
    StartsTo (toTransport L o a) q (q ≫ (startTransport L h).toNatTrans.app a) :=
  ⟨cutAt_toTransport L h a, rfl⟩

end StartsTo

variable {x : testScheme (CommAlgCat.of k k) ⟶ X}
  (σ : DiscSection x ((squareRootGerbeProj L).obj b))
  {a : (rootedCurveFibre L ρ).obj} (q : b ⟶ (rootFunctor L (GlobalCut.start ρ)).obj a)
  {B : RootedColourChain.{u, u + 1} k H X} (t : RootedCrossChain χ a.1 B)
  {l : Fin ρ.tgt.size} (hl : ActsAt ρ l) (h : (colour B.point.chain.operation).isHecke = true)
  (hx : ∀ i, B.point.chain.points i = constPoint x B.point.chain.algebra)

/-- **The disc of a chain** whose first bundle has a section there, with this frame off the
point. -/
def curveOuter : OuterChain H x where
  chain := B.point.chain
  isHecke := h
  points_eq := hx
  outer := nodeFrame σ t.chain ((squareRootGerbeProj L).map q)
    (cutAt_start_le_lift hl ((forgetCurveRoots L ρ).obj a) t.chain h) hx
  outer_proj := nodeFrame_proj σ t.chain _ _ hx

section Maps

variable {q t hl h hx} {a' : (rootedCurveFibre L ρ').obj}
  {q' : b ⟶ (rootFunctor L (GlobalCut.start ρ')).obj a'} {f : a.1 ⟶ a'.1}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The maps of algebras. -/
theorem StartsTo.map_eq (hf : StartsTo f q q') : BunPoint.Hom.map ((squareRootGerbeProj L).map q) ≫
    GlobalChain.Hom.map (RootedGlobalChain.Hom.chain f) =
      BunPoint.Hom.map ((squareRootGerbeProj L).map q') := by
  obtain ⟨hc, rfl⟩ := hf
  exact congrArg (((squareRootGerbeProj L).map q).map ≫ ·)
    (congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point f hc).symm)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The maps of bundles. -/
theorem StartsTo.torsor_eq (hf : StartsTo f q q') :
    (BunPoint.Hom.torsor ((squareRootGerbeProj L).map q')).hom =
      (HeckeKernel.cutTorsor (RootedGlobalChain.Hom.chain f)
        (congrArg Subtype.val hf.choose).le).hom ≫
          (BunPoint.Hom.torsor ((squareRootGerbeProj L).map q)).hom := by
  obtain ⟨hc, rfl⟩ := hf
  have key : ∀ {A B : BunPoint X (hopfGroup k H)} {p q : BunPoint.Hom A B}, p = q →
      p.torsor.hom = q.torsor.hom := by
    rintro A B p _ rfl
    rfl
  exact congrArg (· ≫ (BunPoint.Hom.torsor ((squareRootGerbeProj L).map q)).hom)
    ((key (RootedGlobalChain.Hom.root_point f hc)).trans (HeckeKernel.torsor_cutMap_hom _ _))

variable {B' : RootedColourChain.{u, u + 1} k H X} {t' : RootedCrossChain χ a'.1 B'}
  {l' : Fin ρ'.tgt.size} {hl' : ActsAt ρ' l'}
  {h' : (colour B'.point.chain.operation).isHecke = true}
  {hx' : ∀ i, B'.point.chain.points i = constPoint x B'.point.chain.algebra}

/-- **Maps of chains keep these frames.** -/
theorem isOuterHom_curveOuter (hf : StartsTo f q q') {ψ : B ⟶ B'}
    (e : t'.chain.precomp (RootedGlobalChain.Hom.chain f) =
      t.chain.postcomp (RootedColourChain.Hom.colourChain ψ))
    (ht : topNode h ≤ (topNode h').lift (ChainPoint.Hom.operation
      (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain ψ)))) :
    OuterChain.IsOuterHom (curveOuter σ q t hl h hx) (curveOuter σ q' t' hl' h' hx')
      (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain ψ)) :=
  ⟨ht, nodeFrame_naturality σ (hx := hx) (hx' := hx') e (congrArg Subtype.val hf.choose).le
    hf.torsor_eq hf.map_eq ht Set.univ_nonempty⟩

end Maps

end Outer

end SatakeTheory.MainEquivalence
