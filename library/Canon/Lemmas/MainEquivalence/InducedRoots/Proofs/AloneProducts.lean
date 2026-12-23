import Canon.Lemmas.MainEquivalence.Families.Proofs.OperationSquares
import Canon.Lemmas.MainEquivalence.Families.Proofs.OwnReadings
import Canon.Lemmas.MainEquivalence.Hecke.AloneLifts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedReadings
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.JoinedSquares
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.RepresentationReadings

/-!
# Products of representations, read at chains

A product of representations without a module is read as a universal arrow at the chains by which
they act in turn.  This holds for all objects that a functor carries to chains, if the two
correspond over the operations with the module as output.

## Main results

* `SatakeTheory.MainEquivalence.readsUniversallyAlong_satakeReadings`: products beside a module.
* `SatakeTheory.MainEquivalence.hasProducts_satakeReadings`: products of representations alone.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory SatakeTheory.ModuleFibre
open CategoryTheory.Functor (BaseChange)
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)
open InfinityCat.SegalFibration (mapHo)
open LanglandsStatement.HeckeActionOperad

noncomputable section

namespace SatakeTheory.MainEquivalence

section Operations

variable {C : FactorisationOperad.{u + 1}} {n : ℕ}

/-- Colours that act in turn and their product act on the same module. -/
theorem toJoined_comp_toOutput (s : C ⟶ (heckeObject n).points) :
    toJoined s ≫ toOutput (joinedColours s).hom (joinedColours s).root =
      ModuleOperation.toOperation.map (toOneStep s) ≫
        toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl :=
  Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem exists_toFun_eq_position_single (n : ℕ) (j) :
    ∃ a, HeckeActionOperad.algebraEmbedding.toFun _ a = (RootTuple.single
      (toActingColour (heckeMap.{u + 1} n) (i := (0 : Fin 1)) rfl)).tuple.position j :=
  ⟨(0 : Fin 1), (PartTuple.position_mem_ofSet (F := toFinPtd) j).symm⟩

end Operations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q) (hH : IsReductive k H)
  (hF' : ∀ {ρ : HeckeOperation.{u}} (_ : moduleOutputs ρ) (R : CommAlgCat.{u} k), IsReduced R →
    (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (LanglandsTheory.Hecke.fibreFunctor F
      (𝟭 _) hF hlift hfac (exists_isHomLift_of_leftFibrations hG)
        (existsUnique_factor_of_leftFibrations hG) ρ) R)).IsEquivalence)
  {C : FactorisationOperad.{u + 1}} {n : ℕ} {s : C ⟶ (heckeObject n).points}
  {x y w : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory} {φ : x ⟶ y}
  (hφ : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsStronglyCocartesian
    (PlainOperator.besideModule.map s) φ)
  (f : (RootTuple.along (toJoined s)).obj (RootTuple.inputs (joinedColours s)) ⟶
    (RootTuple.along (ModuleOperation.toOperation.map (toOneStep s))).obj
      (.single (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl)))

include hH hF'

include hφ in
/-- **Products of representations beside a module are read as universal arrows** along the action of
the product. -/
theorem readsUniversallyAlong_satakeReadings :
    (satakeReadings hS hG hL hA hlift hfac hF).ReadsUniversallyAlong
      (ModuleOperation.toOperation.map (toOneStep s)) f φ := by
  have hv := (keepsLifts_satakeValues hχ hS hG hL hA).isStronglyCocartesian hφ
  refine ImagedReadings.ReadsUniversallyAlong.comap ?_
  exact readsUniversallyAlong_ofFamily (isPullback_globalChains χ hχ) hF hA
    (globalAutomorphicFamily χ hχ).ι rfl (toJoined_comp_toOutput s)
    (isObjectPullback_joined hH χ hχ s) (hF' rfl) (hF' rfl)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (ComposableArrows.mk₁ _) _)
    hv.toIsHomLift (readsUniversally_ownReadings hG hA hH (ρ := joinedColours s) hv) f

include hφ in
/-- So are these products, followed by maps that are isomorphisms of the representations. -/
theorem readsUniversallyAlong_comp_satakeReadings {e : y ⟶ w}
    (he : (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
      (𝟙 (PlainOperator.besideModule.obj (heckeObject n).points)) e)
    (hi : IsIso ((mapHo (pullback.fst _ _ ≫
      pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)).map e)) {g : x ⟶ w}
    (hg : φ ≫ e = g) :
    (satakeReadings hS hG hL hA hlift hfac hF).ReadsUniversallyAlong
      (ModuleOperation.toOperation.map (toOneStep s)) f g := by
  subst hg
  exact (readsUniversallyAlong_satakeReadings hS hG hL hA hF hH hF' hφ f).comp
    (isHomLift_comp_functor PlainOperator.toHecke he) fun h₁ h₂ =>
      isIso_read_satakeReadings hS hG hL hA hF (exists_toFun_eq_position_single n) hi h₁ h₂ _

omit hφ f in
/-- **Products of representations alone are read as universal arrows** at the chains by which they
act in turn. -/
theorem hasProducts_satakeReadings (z : RepresentationsAlone hχ S) :
    ColourReadings.HasProducts (z.readings (satakeReadings hS hG hL hA hlift hfac hF)) := by
  intro C n s _ T K hT hK a ha
  refine ColourReadings.isUniversalOver_joined hT hK ha.toIsHomLift fun f => ?_
  let b : ColourReadings.alone hT ⟶ ColourReadings.alone hK :=
    ⟨PlainOperator.besideModule.map s, a, ha.toIsHomLift⟩
  refine ImagedReadings.ReadsUniversallyAlong.comap ?_
  refine (z.exists_lift (isColouring_satakeFamily hχ hS hG hL hA) b ha).elim fun W h₁ =>
    h₁.elim fun φ h₂ => h₂.elim fun e h₃ => ?_
  exact readsUniversallyAlong_comp_satakeReadings hS hG hL hA hF hH hF' h₃.1 f h₃.2.1 h₃.2.2.1
    h₃.2.2.2

end SatakeTheory.MainEquivalence

end
