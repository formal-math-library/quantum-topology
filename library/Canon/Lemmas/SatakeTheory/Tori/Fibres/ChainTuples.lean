import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.LanglandsStatement.LocalSystemPoints.KeptTuples
import Canon.LanglandsStatement.LocalSystemPoints.ModuleIdentity

/-!
# The tuples of points of chains of modifications

A chain of modifications over an operation of Hecke actions has a tuple of points of the curve with
the labels of the output, and maps of chains restrict it.  So the automorphic spaces over the
operations map to the tuples over them.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.4.

## Main definitions and results

* `SatakeTheory.chainTuple`, `SatakeTheory.chainTuple_map`: the tuple of a chain.
* `SatakeTheory.automorphicTuples`, `SatakeTheory.automorphicDgTuples`: the tuples of the points and of
  the dg points of the automorphic spaces.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory

section Labels

variable {ρ ρ' : ModuleOperation.{u + 1}} {τ : ColourOperation.{u + 1}}

/-- The output of an operation with the module as output. -/
theorem outputSlot_moduleOperation (ρ : ModuleOperation.{u + 1}) :
    outputSlot (ModuleOperation.toOperation.obj ρ) = .module :=
  (slot_natAdd _).trans Fin.lastCases_last

/-- The labels of the output are those of the module. -/
abbrev moduleLabel (ρ : ModuleOperation.{u + 1}) :
    Fin (outputSlot (ModuleOperation.toOperation.obj ρ)).labels → Fin ρ.tgt.size :=
  Fin.cast (congrArg Slot.labels (outputSlot_moduleOperation ρ))

/-- Maps of operations with the module as output on these labels. -/
theorem moduleLabel_outputSlotLabel (f : ρ ⟶ ρ')
    (i : Fin (outputSlot (ModuleOperation.toOperation.obj ρ')).labels) :
    moduleLabel ρ (outputSlotLabel (ModuleOperation.toOperation.map f) i) =
      ModuleOperation.labelMap f (moduleLabel ρ' i) := by
  have key : ∀ (s : Slot ρ'.tgt) (t : Slot ρ.tgt) (hs : s = .module) (ht : t = .module)
      (h : slotMap f.post s = some t) (i : Fin s.labels),
      Fin.cast (congrArg Slot.labels ht) (slotLabel f.post s t h i) =
        f.post.label (Fin.cast (congrArg Slot.labels hs) i) := by
    intro s t hs ht h i
    subst hs ht
    rfl
  exact key _ _ (outputSlot_moduleOperation ρ') (outputSlot_moduleOperation ρ)
    (slotMap_outputSlot (ModuleOperation.toOperation.map f)) i

/-- Maps to operations with a colour as output on these labels. -/
theorem moduleLabel_crossMap (f : CrossMap ρ τ)
    (i : Fin (outputSlot (ColourOperation.whole' τ)).labels) :
    moduleLabel ρ (outputSlotLabel (ρ := ModuleOperation.toOperation.obj ρ)
        (ρ' := ColourOperation.whole' τ) f i) = f.labelMap (τ.labelEquiv i) := by
  have key : ∀ (s : Slot τ.tgt) (t : Slot ρ.tgt) (hs : s = .colour τ.root) (ht : t = .module)
      (h : slotMap f.post s = some t) (i : Fin s.labels),
      Fin.cast (congrArg Slot.labels ht) (slotLabel f.post s t h i) =
        f.labelMap (Fin.cast (congrArg Slot.labels hs) i) := by
    intro s t hs ht h i
    subst hs ht
    rfl
  exact key _ _ τ.outputSlot_whole' (outputSlot_moduleOperation ρ)
    (slotMap_outputSlot (ρ := ModuleOperation.toOperation.obj ρ)
      (ρ' := ColourOperation.whole' τ) f) i

end Labels

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The tuple of a chain on discs, over its operation of the factorisation operad. -/
def discTuple (B : RootedColourChain.{u, u + 1} k H X) :
    OperationTuple X ((colourToFactorisation (k := k)).obj
      (B.operation, B.point.chain.algebra)) :=
  ⟨fun i => B.point.chain.points (B.colourChain.label i), by
    obtain ⟨τ, ⟨c, r⟩, e⟩ := B
    obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
    dsimp only at e
    subst e
    exact hx⟩

/-- Maps of chains on discs restrict the tuple. -/
theorem discTuple_map {B B' : RootedColourChain.{u, u + 1} k H X} (h : B ⟶ B') :
    OperationTuple.map X ((colourToFactorisation (k := k)).map
      ((h.operation, ChainPoint.Hom.map (RootedChainPoint.Hom.chain h.point)) :
        (B.operation, B.point.chain.algebra) ⟶ (B'.operation, B'.point.chain.algebra)))
      (discTuple B) = discTuple B' := by
  refine Subtype.ext (funext fun i => Eq.trans ?_ (ChainPoint.Hom.points_eq
    (RootedChainPoint.Hom.chain h.point) (B'.colourChain.label i)).symm)
  exact congrArg (fun j => _ ≫ B.point.chain.points j) (ColourChain.label_map h.colourChain i)

/-- The same over the operations of Hecke actions. -/
theorem colourTuple_map {B B' : RootedColourChain.{u, u + 1} k H X} (h : B ⟶ B') :
    colourTupleEquiv X (B'.operation, B'.point.chain.algebra) (HeckeTuple.map X
      ((RootedColourChain.toBase k H X).map h)
      ((colourTupleEquiv X (B.operation, B.point.chain.algebra)).symm (discTuple B))) =
        discTuple B' := by
  refine (colourTupleEquiv_map X ((h.operation, ChainPoint.Hom.map
    (RootedChainPoint.Hom.chain h.point)) :
      (B.operation, B.point.chain.algebra) ⟶ (B'.operation, B'.point.chain.algebra)) _).trans ?_
  rw [Equiv.apply_symm_apply]
  exact discTuple_map h

/-- **The tuple of points of a chain** over its operation and its algebra. -/
def chainTuple (c : HeckeChain χ hχ) : HeckeTuple X ((HeckeChain.toBase χ hχ).obj c) :=
  match c with
  | .left A => ⟨fun i => A.chain.points (moduleLabel _ i), fun i j h => (h (by
      have key : ∀ (s : Slot A.chain.operation.tgt) (_ : s = .module) (i j : Fin s.labels),
          s.SameCluster i j := by
        rintro _ rfl i j
        trivial
      exact key _ (outputSlot_moduleOperation _) i j)).elim⟩
  | .right (.inl B) => (colourTupleEquiv X (B.operation, B.point.chain.algebra)).symm (discTuple B)
  | .right (.inr s) => scalarTuple X s

/-- **Maps of chains restrict the tuple.** -/
theorem chainTuple_map {c c' : HeckeChain χ hχ} (f : c ⟶ c') :
    HeckeTuple.map X ((HeckeChain.toBase χ hχ).map f) (chainTuple χ hχ c) = chainTuple χ hχ c' := by
  rcases c with A | b <;> rcases c' with A' | b'
  · refine Subtype.ext (funext fun i => Eq.trans ?_
      (GlobalChain.Hom.points_eq (RootedGlobalChain.Hom.chain f) _).symm)
    exact congrArg (fun j => _ ≫ A.chain.points j) (moduleLabel_outputSlotLabel _ i)
  · rcases b' with B | s
    · refine Subtype.ext (funext fun i => Eq.trans ?_
        (CrossChain.points_eq (RootedCrossChain.chain f) _).symm)
      exact congrArg (fun j => _ ≫ A.chain.points j) (moduleLabel_crossMap _ i)
    · exact Subtype.ext (funext fun i =>
        (Fin.cast (congrArg Slot.labels (outputSlot_scalar s.1)) i).elim0)
  · exact PEmpty.elim f
  · induction (show b ⟶ b' from f) with
    | inl B B' h => exact ((colourTupleEquiv X _).eq_symm_apply).2 (colourTuple_map h)
    | inr s s' h =>
      exact Subtype.ext (funext fun i =>
        (Fin.cast (congrArg Slot.labels (outputSlot_scalar s'.1)) i).elim0)

/-- The tuples of chains, as elements. -/
def chainTupleFunctor : HeckeChain χ hχ ⥤ (heckeTupleFunctor X).Elements where
  obj c := ⟨(HeckeChain.toBase χ hχ).obj c, ⟨chainTuple χ hχ c⟩⟩
  map f := ⟨(HeckeChain.toBase χ hχ).map f, congrArg ULift.up (chainTuple_map χ hχ f)⟩
  map_id c := CategoryOfElements.ext _ _ _ ((HeckeChain.toBase χ hχ).map_id c)
  map_comp f g := CategoryOfElements.ext _ _ _ ((HeckeChain.toBase χ hχ).map_comp f g)

/-- They lie over the operations and the algebras. -/
theorem nerveMap_chainTupleFunctor :
    nerveMap (chainTupleFunctor χ hχ) ≫ nerveMap (CategoryOfElements.π (heckeTupleFunctor X)) =
      nerveMap (HeckeChain.toBase χ hχ) :=
  rfl

/-- **The tuples of the points of the automorphic spaces** over operations and algebras. -/
def automorphicTuples : (globalAutomorphicPoints χ hχ).left ⟶ (heckeTuples X).left :=
  pullback.lift (pullback.fst _ _)
    (globalAutomorphicPoints.toChains χ hχ ≫ nerveMap (chainTupleFunctor χ hχ))
    (pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·)
      (nerveMap_chainTupleFunctor χ hχ).symm).trans (Category.assoc _ _ _).symm))

/-- They lie over the operations and the algebras. -/
theorem automorphicTuples_hom :
    automorphicTuples χ hχ ≫ (heckeTuples X).hom = (globalAutomorphicPoints χ hχ).hom :=
  pullback.lift_fst _ _ _

/-- Their chains are the tuples of the chains. -/
theorem automorphicTuples_chains :
    automorphicTuples χ hχ ≫ pullback.snd _ _ =
      globalAutomorphicPoints.toChains χ hχ ≫ nerveMap (chainTupleFunctor χ hχ) :=
  pullback.lift_snd _ _ _

/-- **The tuples of the dg points of the automorphic spaces.** -/
abbrev automorphicDgTuples : dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) ⟶
    (heckeTuples X).left :=
  pullback.fst _ _ ≫ automorphicTuples χ hχ

/-- They lie over the operations. -/
theorem automorphicDgTuples_operations :
    automorphicDgTuples χ hχ ≫ (heckeTuples X).hom ≫ fst _ _ = globalOperations χ hχ := by
  rw [Category.assoc, reassoc_of% automorphicTuples_hom]

/-- They lie over the algebras that the dg algebras present. -/
theorem automorphicDgTuples_toAlgebras :
    automorphicDgTuples χ hχ ≫ heckeTuples.toAlgebras X = pullback.snd _ _ ≫ toAnimated k := by
  rw [Category.assoc, reassoc_of% automorphicTuples_hom]
  exact pullback.condition

end SatakeTheory
