import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.ExchangingClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.DiagramParts
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PartValues

/-!
# Pairs of steps with one value

An arrow to two of some steps has values at them.  If the arrows to one step take them to one class,
the exchange of the two steps takes them to each other.

## Main definitions

* `SatakeTheory.SingleValue`: the value of an arrow at one step.

## Main results

* `SatakeTheory.SignDiagram.Parts.isExchanging`: exchanged classes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry DerivedGeometry.Koszul LanglandsStatement LanglandsStatement.FactorisationOperad
  LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory

namespace StepsPart

/-- One step alone is a step. -/
def toOne {l : ℕ} (a : Fin l) : single.{u} a ⟶ step (0 : Fin 1) :=
  toSecond (Category.comp_id _) 0 fun b _ =>
    ⟨a, (output_selectSteps.2 rfl).trans (congrArg some (Subsingleton.elim (0 : Fin 1) b)),
      fun _ ha => (output_selectSteps.1 ha).symm⟩

variable {l q : ℕ} {f : steps.{u} l ⟶ steps q} {i : Fin q → Fin l}
  (hf : ∀ b, f ≫ singleStep b = singleStep (i b))

include hf

/-- The inputs of chosen steps. -/
theorem index_of_singles {b : Fin q} {a : Fin l} : f.index a = some b ↔ i b = a := by
  refine output_comp_singleStep.symm.trans ?_
  rw [hf b]
  exact output_selectSteps

theorem existsUnique_of_singles (b : Fin q) : ∃! a, f.index a = some b :=
  ⟨i b, (index_of_singles hf).2 rfl, fun _ ha => ((index_of_singles hf).1 ha).symm⟩

/-- Chosen steps are steps. -/
def ofSingles (b : Fin q) : (⟨l, q, f, b⟩ : StepsPart.{u}) ⟶ step b :=
  toSecond (Category.comp_id f) b fun b' _ => existsUnique_of_singles hf b'

/-- A chosen step alone. -/
def singleTo (b : Fin q) : single.{u} (i b) ⟶ single b :=
  toSecond (hf b) 0 fun b' _ => existsUnique_of_singles hf b'

end StepsPart

open StepsPart

section

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  {q : C ⥤ FactorisationOperation.{u + 1} × CommAlgCat.{u} k} {R : CommAlgCat.{u} k}
  {𝒦 : StepsPart.{u + 1} ⥤ C}
  (h𝒦 : ∀ {x y : StepsPart.{u + 1}} (e : x ⟶ y),
    q.IsHomLift (Prod.mkHom e.operation (𝟙 R)) (𝒦.map e))
  {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation q)) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {A B : SheafHo ω β} {l : ℕ}

/-- The value of an arrow to one of some steps, as a class there. -/
def SingleValue (i : Fin l) (φ : A ⟶ B) (ξ : Fin l → ClassTuple k) (x : ClassTuple k) : Prop :=
  SpanValue hG (singleStep i) φ (b := (0 : Fin 1)) (partMark h𝒦 (single i))
    (fun a : Fin l => partMark h𝒦 (step a)) (partMark h𝒦 (step (0 : Fin 1)))
    (fun _ ha => (ReducedTest.ofObject q).map (𝒦.map (toStep (single i) ha)))
    ((ReducedTest.ofObject q).map (𝒦.map (toOne i))) ξ x

end

/-- The exchange of two steps, to a given one. -/
def StepsPart.swapTo (b : Fin 2) : step.{u} (Equiv.swap (0 : Fin 2) 1 b) ⟶ step b :=
  match b with
  | 0 => swap 1
  | 1 => swap 0

theorem StepsPart.singleTo_toStep (b : Fin 2)
    (h : (singleStep.{u + 1} b).index b = some (0 : Fin 1))
    (h' : (singleStep.{u + 1} (Equiv.swap (0 : Fin 2) 1 b)).index (Equiv.swap (0 : Fin 2) 1 b) =
      some (0 : Fin 1)) : singleTo swapSteps_singleStep b ≫ toStep (single b) h =
        toStep (single (Equiv.swap (0 : Fin 2) 1 b)) h' ≫ swapTo b :=
  match b with
  | 0 => StepsPart.Hom.ext (Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (swapSteps_singleStep 1).symm))
  | 1 => StepsPart.Hom.ext (Operation.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (swapSteps_singleStep 0).symm))

namespace SignDiagram.Parts

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  {D : SignDiagram k H X d} {𝒦 : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X}
  (P : D.Parts 𝒦) {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {A B E : SheafHo ω β} {l : ℕ}
  {f : steps.{u + 1} l ⟶ steps 2} {i : Fin 2 → Fin l}
  (hf : ∀ b, f ≫ singleStep b = singleStep (i b))

/-- The value of an arrow to two of some steps, as a class at a step of the diagram. -/
def StepValue (w : A ⟶ B) (b : Fin 2) (ξ : Fin l → ClassTuple k) (y : ClassTuple k) : Prop :=
  SpanValue hG f w (b := b) (partMark P.isMapOver ⟨l, 2, f, b⟩)
    (fun a : Fin l => partMark P.isMapOver (StepsPart.step a))
    (ReducedTest.mark (D.atPoint.obj_step b))
    (fun _ ha => (chainTests k H X).map (𝒦.map (toStep ⟨l, 2, f, b⟩ ha)))
    ((chainTests k H X).map (𝒦.map (ofSingles hf b) ≫ P.step b)) ξ y

variable {hG} {w : A ⟶ B} {ξ : Fin l → ClassTuple k} {n : ℤ}

/-- Classes of one degree have values of this degree. -/
theorem StepValue.degree_eq {b : Fin 2} {y : ClassTuple k} (hy : P.StepValue hG hf w b ξ y)
    (hn : ∀ a q, ((ξ a).cls q).1 = n) (q) : (y.cls q).1 = n :=
  (hy.degree (fun a _ => hn a) (I := {i b}) (fun _ => Finset.mem_singleton.trans
    (eq_comm.trans (index_of_singles hf).symm)) q).trans (Finset.sum_singleton _ _)

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f w]

include hα

/-- Arrows to two of some steps have values at the steps of the diagram. -/
theorem exists_stepValue (b : Fin 2) (hξ : ∀ a : Fin l,
      IsClassAt hG A (R := steps l) (partMark P.isMapOver (StepsPart.step a)) (ξ a)) :
    ∃ y, P.StepValue hG hf w b ξ y := by
  have h := ReducedTest.isHomLift_comp (P.isMapOver (ofSingles hf b)) (P.isMapOver_step b)
  exact exists_spanValue (f := f) hα
    (fun _ _ => ReducedTest.keepsAlgebra_map (P.isMapOver (toStep _ _))) hξ
    (fun _ _ => map_partMark P.isMapOver (toStep _ _))
    ((ReducedTest.map_mark h _ _).trans (congrArg _ (Category.comp_id _)))

variable {s : B ⟶ B} {φ : Fin 2 → (B ⟶ E)}
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift swapSteps s]
  [∀ b, (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
    (singleStep b) (φ b)]
  (hs : ∀ b, s ≫ φ b = φ (Equiv.swap 0 1 b)) {ζ : Fin 2 → ClassTuple k} {x : ClassTuple k}

include hs

/-- **The exchange of two steps takes their classes to each other**, if all steps have one value. -/
theorem isExchanging (hn : ∀ a q, ((ξ a).cls q).1 = n) (hζ : ∀ b, P.StepValue hG hf w b ξ (ζ b))
    (hx : ∀ b, SingleValue P.isMapOver hG (i b) (w ≫ φ b) ξ x)
    (hφ : ∀ (b : Fin 2) {z} {g : (ReducedTest.operation (RootedChainPoint.toBase k H X)).obj z ⟶
      operationAt (singleStep b) (0 : Fin 1)} {ζ ζ' : Fin 2 → ClassTuple k} {η : ClassTuple k},
      ArrowValue hG (singleStep b) (φ b) (0 : Fin 1) g ζ η →
        ArrowValue hG (singleStep b) (φ b) (0 : Fin 1) g ζ' η → ζ b = ζ' b) :
    D.IsExchanging hG s ζ := by
  have hb {q : ℕ} (b : Fin q) : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) b =
      some (0 : Fin 1) := (index_selectSteps.{u + 1} _).2 rfl
  have hu {q : ℕ} {b a : Fin q} (h : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) a =
      some (0 : Fin 1)) : b = a := (index_selectSteps.{u + 1} _).1 h
  have hi (b a : Fin 2) (ha : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) a =
      some (0 : Fin 1)) : IsMapOverParts (toInputAt ha) (𝟙 D.point)
        (𝒦.map (toStep (single b) ha) ≫ P.step a) := by
    have h := ReducedTest.isHomLift_comp (P.isMapOver (toStep (single b) ha)) (P.isMapOver_step a)
    rwa [Category.comp_id] at h
  refine D.isExchanging_of_values hα hs (Z := 𝒦.obj (StepsPart.step (0 : Fin 1)))
    (hZ := obj_eq P.isMapOver (StepsPart.step (0 : Fin 1))) (E := fun b => 𝒦.obj (single b))
    (hE := fun b => obj_eq P.isMapOver (single b)) hi (o := fun b => 𝒦.map (toOne b))
    (fun b => P.isMapOver (toOne b)) (e := fun b => 𝒦.map (singleTo swapSteps_singleStep b))
    (fun b => P.isMapOver (singleTo swapSteps_singleStep b)) (fun b ha ha' => ?_) (fun b => ?_)
    (fun b => (hζ b).isClassAt) (fun b => StepValue.degree_eq P hf (hζ b) hn) (x := x)
    (fun b => ?_) (fun b {ξ ξ' x} h h' => ?_)
  · have key (b : Fin 2) : P.step (Equiv.swap 0 1 b) ≫ D.swapTo b =
        𝒦.map (StepsPart.swapTo b) ≫ P.step b := match b with
      | 0 => P.step_swap 1
      | 1 => P.step_swap 0
    rw [Category.assoc, key, ← Category.assoc, ← Category.assoc, ← 𝒦.map_comp, ← 𝒦.map_comp]
    exact congrArg (𝒦.map · ≫ P.step b) (singleTo_toStep b ha ha')
  · exact (𝒦.map_comp _ _).symm.trans (congrArg 𝒦.map (StepsPart.Hom.ext
      (Operation.Hom.ext (swapSteps_singleStep b) (Category.comp_id _))))
  · obtain ⟨x', hx'⟩ := exists_spanValue (hG := hG) (f := singleStep b) (φ := φ b)
      (b := (0 : Fin 1)) (g := partMark P.isMapOver (single b))
      (gs := fun a : Fin 2 => ReducedTest.mark (D.atPoint.obj_step a))
      (gt := partMark P.isMapOver (StepsPart.step (0 : Fin 1)))
      (u := fun a ha => (chainTests k H X).map (𝒦.map (toStep (single b) ha) ≫ P.step a))
      (v := (chainTests k H X).map (𝒦.map (toOne b))) (ξ := ζ) hα
      (fun a ha => ReducedTest.keepsAlgebra_map (hi b a ha)) (fun a => (hζ a).isClassAt)
      (fun a ha => ReducedTest.map_mark (hi b a ha) _ _) (map_partMark P.isMapOver (toOne b))
    have key := SpanValue.comp (f := f) (f' := singleStep b) (c := (0 : Fin 1)) hα (hf b) (φ := w)
      (ψ := φ b) (j := fun b => (chainTests k H X).obj (𝒦.obj ⟨l, 2, f, b⟩))
      (t := fun b => (chainTests k H X).obj (D.atPoint.step b))
      (g := fun b => partMark P.isMapOver ⟨l, 2, f, b⟩)
      (gs := fun a : Fin l => partMark P.isMapOver (StepsPart.step a))
      (gt := fun b => ReducedTest.mark (D.atPoint.obj_step b))
      (u := fun b a ha => (chainTests k H X).map (𝒦.map (toStep ⟨l, 2, f, b⟩ ha)))
      (v := fun b => (chainTests k H X).map (𝒦.map (ofSingles hf b) ≫ P.step b))
      (g'' := partMark P.isMapOver (single (i b))) (ξ := ξ) (y := ζ) (z := x')
      (u'' := fun a ha => (chainTests k H X).map (𝒦.map (toStep (single (i b)) ha)))
      (v'' := (chainTests k H X).map (𝒦.map (toOne (i b)))) (d := fun _ => n)
      (fun b' _ => hζ b') hx'
      (fun b' h => (chainTests k H X).map (𝒦.map (StepsPart.toFirst (hf b) h)))
      ((chainTests k H X).map (𝒦.map (singleTo hf b)))
      (fun b' _ => ReducedTest.keepsAlgebra_map (P.isMapOver (StepsPart.toFirst (hf b) _)))
      (fun b' hb' => ReducedTest.keepsAlgebra_map (hi b b' hb'))
      (fun b' _ => map_partMark P.isMapOver (StepsPart.toFirst (hf b) _))
      (map_partMark P.isMapOver (singleTo hf b)) (fun b' hb' => ?_)
      (fun b' hb' a ha ha' => ?_) ?_ (fun a _ => hn a) (I := {i b}) fun a => ?_
    · have e := key.of_crossing (c := b) fun a ha => by
        obtain rfl := Finset.mem_singleton.1 ha
        exact (index_of_singles hf).2 rfl
      have e' : x = x' := by
        refine SpanValue.unique hα (fun _ _ => ?_) (hx b) e
        exact ReducedTest.keepsAlgebra_map (P.isMapOver (toStep (single (i b)) _))
      subst e'
      exact hx'
    · refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ ?_).trans (Functor.map_comp _ _ _))
      rw [← Category.assoc, ← Category.assoc, ← 𝒦.map_comp, ← 𝒦.map_comp]
      refine congrArg (𝒦.map · ≫ P.step b') (StepsPart.Hom.ext (Operation.Hom.ext ?_ ?_))
      exacts [(Category.id_comp _).trans (Category.comp_id _).symm,
        (Category.id_comp _).trans (Category.comp_id _).symm]
    · refine (congrArg _ ((congrArg 𝒦.map (StepsPart.Hom.ext (Operation.Hom.ext ?_ ?_))).trans
        (𝒦.map_comp _ _))).trans (Functor.map_comp _ _ _)
      exacts [(Category.id_comp _).symm, (hf b).symm]
    · refine (congrArg _ ((congrArg 𝒦.map (StepsPart.Hom.ext (Operation.Hom.ext ?_ ?_))).trans
        (𝒦.map_comp _ _))).trans (Functor.map_comp _ _ _)
      exacts [(hf b).symm, (Category.comp_id _).symm]
    · exact Finset.mem_singleton.trans ⟨fun h => h ▸ hb _, fun h => (hu h).symm⟩
  · exact h.input_eq hα (hb b) (ReducedTest.keepsAlgebra_map (P.isMapOver (toOne b))) (hφ b) h'

end SignDiagram.Parts

end SatakeTheory
