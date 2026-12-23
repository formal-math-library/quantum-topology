import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe

/-!
# Transport of chains by which one Hecke colour acts

Let one Hecke colour act over two operations, and let a map of operations keep the two cuts.  The
modification of a chain over the first, with the roots at its ends, goes to that of its transport.

## Main definitions

* `SatakeTheory.CoarseFunctor.chainEndsTransport`: the transformation.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsTheory.BunPicard

namespace SatakeTheory.CoarseFunctor

section Squares

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u} [Fintype ι]
  {A B B' C : GlobalChain.{u, u + 1} X G} {f : GlobalChain.Hom A B} {g : GlobalChain.Hom B C}
  {f' : GlobalChain.Hom A B'} {g' : GlobalChain.Hom B' C}

/-- A square of chains gives one of their modifications. -/
theorem chainPointMap_square (e : GlobalChain.Hom.comp f g = GlobalChain.Hom.comp f' g')
    {d c : GlobalCut A.operation} {N : GlobalNode A.operation} {l : ι → Fin A.operation.tgt.size}
    (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l)
    {d₁ c₁ : GlobalCut B.operation} {N₁ : GlobalNode B.operation}
    {l₁ : ι → Fin B.operation.tgt.size} (hd₁ : d₁.1 ≤ N₁) (hc₁ : c₁.1 ≤ N₁)
    (hl₁ : N₁.punctured ⊆ Set.range l₁) {d₂ c₂ : GlobalCut B'.operation}
    {N₂ : GlobalNode B'.operation} {l₂ : ι → Fin B'.operation.tgt.size} (hd₂ : d₂.1 ≤ N₂)
    (hc₂ : c₂.1 ≤ N₂) (hl₂ : N₂.punctured ⊆ Set.range l₂) {d₃ c₃ : GlobalCut C.operation}
    {N₃ : GlobalNode C.operation} {l₃ : ι → Fin C.operation.tgt.size} (hd₃ : d₃.1 ≤ N₃)
    (hc₃ : c₃.1 ≤ N₃) (hl₃ : N₃.punctured ⊆ Set.range l₃) (ed ec eN el) (ed₁ ec₁ eN₁ el₁)
    (ed₂ ec₂ eN₂ el₂) (ed₃ ec₃ eN₃ el₃) :
    chainPointMap f hd hc hl hd₁ hc₁ hl₁ ed ec eN el ≫
        chainPointMap g hd₁ hc₁ hl₁ hd₃ hc₃ hl₃ ed₁ ec₁ eN₁ el₁ =
      chainPointMap f' hd hc hl hd₂ hc₂ hl₂ ed₂ ec₂ eN₂ el₂ ≫
        chainPointMap g' hd₂ hc₂ hl₂ hd₃ hc₃ hl₃ ed₃ ec₃ eN₃ el₃ := by
  have key : ∀ {F F' : GlobalChain.Hom A C} (_ : F = F') (ed ec eN el ed' ec' eN' el'),
      chainPointMap F hd hc hl hd₃ hc₃ hl₃ ed ec eN el =
        chainPointMap F' hd hc hl hd₃ hc₃ hl₃ ed' ec' eN' el' := by
    rintro F _ rfl _ _ _ _ _ _ _ _
    rfl
  have le : ∀ {B : GlobalChain.{u, u + 1} X G} {f : GlobalChain.Hom A B} {g : GlobalChain.Hom B C}
      {n : GlobalNode A.operation} {m : GlobalNode B.operation} {p : GlobalNode C.operation},
      n ≤ m.lift f.operation → m ≤ p.lift g.operation →
        n ≤ p.lift (GlobalChain.Hom.comp f g).operation := fun h₁ h₂ =>
    h₁.trans ((GlobalNode.lift_monotone _ h₂).trans (GlobalNode.lift_comp _ _ _).ge)
  exact (chainPointMap_comp f g hd hc hl hd₁ hc₁ hl₁ hd₃ hc₃ hl₃ ed ec eN el ed₁ ec₁ eN₁ el₁
    (le ed ed₁) (le ec ec₁) (le eN eN₁) fun i => (el i).trans (congrArg _ (el₁ i))).symm.trans
      ((key e _ _ _ _ _ _ _ _).trans (chainPointMap_comp f' g' hd hc hl hd₂ hc₂ hl₂ hd₃ hc₃ hl₃ ed₂
        ec₂ eN₂ el₂ ed₃ ec₃ eN₃ el₃ (le ed₂ ed₃) (le ec₂ ec₃) (le eN₂ eN₃) fun i =>
          (el₂ i).trans (congrArg _ (el₃ i))))

variable {d c : GlobalCut A.operation} {N : GlobalNode A.operation}
  {l : ι → Fin A.operation.tgt.size} (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l)
  {d₁ c₁ : GlobalCut B.operation} {N₁ : GlobalNode B.operation} {l₁ : ι → Fin B.operation.tgt.size}
  (hd₁ : d₁.1 ≤ N₁) (hc₁ : c₁.1 ≤ N₁) (hl₁ : N₁.punctured ⊆ Set.range l₁)
  (ed : d.1 ≤ d₁.1.lift f.operation) (ec : c.1 ≤ c₁.1.lift f.operation)
  (eN : N ≤ N₁.lift f.operation) (el : ∀ i, l i = ModuleOperation.labelMap f.operation (l₁ i))

/-- The map of the first bundles. -/
theorem heckeSource_map_chainPointMap : (heckeSource X G ι).map
    (chainPointMap f hd hc hl hd₁ hc₁ hl₁ ed ec eN el) = GlobalChain.cutMap f ed :=
  rfl

/-- The map of the modified bundles. -/
theorem heckeModified_map_chainPointMap : (heckeModified X G ι).map
    (chainPointMap f hd hc hl hd₁ hc₁ hl₁ ed ec eN el) = GlobalChain.cutMap f ec :=
  rfl

end Squares

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  [Fintype ι] (L : StackLine (bunStack X (hopfGroup k H))) {ρ σ : ModuleOperation.{u + 1}}
  (o : ρ ⟶ σ)

/-- The morphism from a chain with roots to its transport. -/
abbrev toTransport (a : (rootedCurveFibre L ρ).obj) :
    a.1 ⟶ ((rootedCurveTransport L o).obj a).1 :=
  transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a

variable {o}

section Roots

variable {D : GlobalCut ρ} {c : GlobalCut σ} (hD : D = c.lift o)
include hD

/-- The cut of a chain over the lift of one of its transport. -/
theorem cutAt_toTransport (a : (rootedCurveFibre L ρ).obj) :
    cutAt ((forgetCurveRoots L ρ).obj a) D =
      (cutAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L o).obj a)) c).lift
        (toTransport L o a).chain.operation := by
  subst hD
  exact cutAt_rootedTransportHom o c a

/-- The root of a chain goes to that of its transport. -/
def rootAlong (a : (rootedCurveFibre L ρ).obj) :
    (rootFunctor L D).obj a ⟶ (rootFunctor L c).obj ((rootedCurveTransport L o).obj a) :=
  RootedGlobalChain.Hom.root _ (cutAt_toTransport L hD a)

/-- The maps of roots are natural. -/
theorem rootAlong_naturality {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    (rootFunctor L D).map φ ≫ rootAlong L hD b =
      rootAlong L hD a ≫ (rootFunctor L c).map ((rootedCurveTransport L o).map φ) := by
  subst hD
  exact (transportRoot_naturality o c φ).symm

end Roots

/-- The node of a chain over the lift of one of its transport. -/
theorem nodeAt_toTransport (N : GlobalNode σ) (a : (rootedCurveFibre L ρ).obj) :
    nodeAt ((forgetCurveRoots L ρ).obj a) (N.lift o) =
      (nodeAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L o).obj a)) N).lift
        (toTransport L o a).chain.operation := by
  have h : (toTransport L o a).chain.operation =
      eqToHom a.2 ≫ o ≫ eqToHom ((rootedCurveTransport L o).obj a).2.symm :=
    congrArg Prod.fst (map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) o a)
  refine (N.lift_comp (eqToHom _) o).symm.trans (Eq.trans ?_ (N.lift_comp _ _))
  refine congrArg (fun g => GlobalNode.lift g N) (Eq.trans ?_ (congrArg (· ≫ eqToHom _) h).symm)
  exact (eqToHom_conj_comp_eqToHom o _ _ _ _).symm

variable {l : ι → Fin σ.tgt.size} {l' : ι → Fin ρ.tgt.size} (h : IsStep l) (h' : IsStep l')
  (hs : GlobalCut.start ρ = (GlobalCut.start σ).lift o) (hf : finish ρ = (finish σ).lift o)
  (hl : ∀ i, l' i = ModuleOperation.labelMap o (l i))

include hs hl in
omit [Fintype ι] in
/-- The node off the labels is the lift of that of the part. -/
theorem offNode_eq_lift : offNode l' = (offNode l).lift o :=
  GlobalNode.ext (congrArg (fun D : GlobalCut ρ => D.1.inputs) hs)
    (((congrArg Set.range (funext hl)).trans (Set.range_comp _ _)))

/-- The modification of a chain goes to that of its transport. -/
def stepAlong (a : (rootedCurveFibre L ρ).obj) :
    (stepFunctor X H h').obj ((forgetCurveRoots L ρ).obj a) ⟶
      (stepFunctor X H h).obj ((forgetCurveRoots L σ).obj ((rootedCurveTransport L o).obj a)) :=
  chainPointMap (toTransport L o a).chain _ _ _ _ _ _
    (congrArg Subtype.val (cutAt_toTransport L hs a)).le
    (congrArg Subtype.val (cutAt_toTransport L hf a)).le
    ((congrArg (nodeAt _) (offNode_eq_lift hs hl)).trans (nodeAt_toTransport L _ a)).le fun i =>
      (congrArg (labelAt _) (hl i)).trans (labelAt_labelMap L o a (l i))

/-- The morphisms to transports are natural. -/
theorem toTransport_naturality {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    φ.1 ≫ toTransport L o b = toTransport L o a ≫ ((rootedCurveTransport L o).map φ).1 :=
  (existsUnique_transportMap (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) o φ).choose_spec.1.2.symm

/-- The maps of modifications are natural. -/
theorem stepAlong_naturality {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    (stepFunctor X H h').map ((forgetCurveRoots L ρ).map φ) ≫ stepAlong L h h' hs hf hl b =
      stepAlong L h h' hs hf hl a ≫ (stepFunctor X H h).map
        ((forgetCurveRoots L σ).map ((rootedCurveTransport L o).map φ)) :=
  chainPointMap_square (congrArg RootedGlobalChain.Hom.chain (toTransport_naturality L φ))
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ (nodeAt_lift ((forgetCurveRoots L ρ).map φ) _).le
    (fun i => labelAt_eq ((forgetCurveRoots L ρ).map φ) (l' i)) _ _ _ _ _ _ _ _ _ _
    (nodeAt_lift ((forgetCurveRoots L σ).map ((rootedCurveTransport L o).map φ)) _).le fun i =>
      labelAt_eq ((forgetCurveRoots L σ).map ((rootedCurveTransport L o).map φ)) (l i)

/-- The map of modifications is over that of the roots at the start. -/
theorem heckeSource_map_stepAlong (a : (rootedCurveFibre L ρ).obj) :
    (heckeSource X (hopfGroup k H) ι).map (stepAlong L h h' hs hf hl a) =
      SquareRootPoint.Hom.point (rootAlong L hs a) :=
  (heckeSource_map_chainPointMap _ _ _ _ _ _ _ _ _ _).trans
    (RootedGlobalChain.Hom.root_point _ (cutAt_toTransport L hs a)).symm

/-- The map of modifications is over that of the roots at the end. -/
theorem heckeModified_map_stepAlong (a : (rootedCurveFibre L ρ).obj) :
    (heckeModified X (hopfGroup k H) ι).map (stepAlong L h h' hs hf hl a) =
      SquareRootPoint.Hom.point (rootAlong L hf a) :=
  (heckeModified_map_chainPointMap _ _ _ _ _ _ _ _ _ _).trans
    (RootedGlobalChain.Hom.root_point _ (cutAt_toTransport L hf a)).symm

/-- **The modification of a chain with roots, with the roots at its ends, goes to that of its
transport.** -/
def chainEndsTransport : chainEnds L h' ⟶ (rootedCurveTransport L o).comp (chainEnds L h) where
  app a :=
    ⟨⟨stepAlong L h h' hs hf hl a, rootAlong L hf a, (Category.comp_id _).trans
      ((heckeModified_map_stepAlong L h h' hs hf hl a).trans (Category.id_comp _).symm)⟩,
      rootAlong L hs a, (Category.comp_id _).trans
        ((heckeSource_map_stepAlong L h h' hs hf hl a).trans (Category.id_comp _).symm)⟩
  naturality a b φ := ClassicalPrestack.FiberProductPoint.Hom.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext (stepAlong_naturality L h h' hs hf hl φ)
      (rootAlong_naturality L hf φ)) (rootAlong_naturality L hs φ)
  isHomLift' a := by
    refine IsHomLift.of_fac' _ _ _ rfl
      (((rootedCurveTransport L o).comp (chainEnds L h)).w_obj a) ?_
    refine (map_algebra_transportHom L o a).trans ?_
    rw [Category.id_comp]
    exact (eqToHom_trans _ _).symm

end SatakeTheory.CoarseFunctor

end
