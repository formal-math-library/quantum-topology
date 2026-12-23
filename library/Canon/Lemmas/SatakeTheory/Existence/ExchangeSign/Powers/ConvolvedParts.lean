import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.SingleValues

/-!
# Convolutions of two of some steps

The value of an arrow over the convolution of two of some steps, seen at the output of the diagram
of the sign, is the value of the convolution of the classes at the steps of the diagram.

## Main results

* `SatakeTheory.ArrowValue.of_movesTo`: values are seen along maps that keep the algebra.
* `SatakeTheory.SignDiagram.Parts.exists_convolvedValue`: values of convolutions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry DerivedGeometry.Koszul LanglandsStatement LanglandsStatement.FactorisationOperad
  LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory

section

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {S : O}
  {k : Type u} [CommRing k] [Algebra ℚ k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest o) ⟶ W} {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  {A B : SheafHo ω β} [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  {α : nerve T ⟶ DGAlgebra k} (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α)

include hα in
/-- The value of a map over the identity is seen along a map that keeps the algebra. -/
theorem ArrowValue.of_movesTo {φ : A ⟶ B}
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift (𝟙 S) φ]
    {b : Fin (π.obj S).card} {z z' : T} {u : z ⟶ z'} (hu : KeepsAlgebra α u)
    {g : o.obj z ⟶ operationAt (𝟙 S) b} {g' : o.obj z' ⟶ operationAt (𝟙 S) b}
    {w : o.map u ≫ g' = g} {x x' y y' : ClassTuple k} (hx : MovesTo hG A u w x x')
    (hy : MovesTo hG B u w y y') (h : ArrowValue hG (𝟙 S) φ b g' (fun _ => x') y') :
    ArrowValue hG (𝟙 S) φ b g (fun _ => x) y := by
  have hb {a} (ha : InfinityCat.positionMap π (𝟙 S) a = some b) : b = a := by
    rw [InfinityCat.positionMap_id, Option.some_inj] at ha
    exact ha.symm
  have hm {a} (ha : InfinityCat.positionMap π (𝟙 S) a = some b) : ∃ w, MovesTo hG A u
      (g := g ≫ toInputAt ha) (g' := g' ≫ toInputAt ha) w x x' := by
    obtain rfl := hb ha
    have e {z : T} (g : o.obj z ⟶ operationAt (𝟙 S) b) : g ≫ toInputAt ha = g :=
      Category.comp_id g
    rw [e, e]
    exact ⟨w, hx⟩
  obtain ⟨y₁, h₁⟩ := exists_arrowValue (f := 𝟙 S) (φ := φ) (g := g) (ξ := fun _ => x) hα
    fun a ha => (hm ha).choose_spec.source
  have e {z : T} (g : o.obj z ⟶ operationAt (𝟙 S) b) : g ≫ toOutput (𝟙 S) b = g :=
    Category.comp_id g
  have h₂ := h₁.isClassAt_output
  rw [e] at h₂
  obtain ⟨y₂, h₂⟩ := h₂.exists_movesTo u w
  have h₃ : ∃ w, MovesTo hG B u (g := g ≫ toOutput (𝟙 S) b) (g' := g' ≫ toOutput (𝟙 S) b)
      w y₁ y₂ := by
    rw [e, e]
    exact ⟨w, h₂⟩
  obtain rfl := (h₁.map u w (fun a ha => (hm ha).choose_spec) h₃.choose_spec).unique hG hα h
  exact (hy.target.existsUnique_movesTo hα hu w).unique h₂ hy ▸ h₁

end

/-- Steps in their order are regrouped without a sign. -/
theorem crossing_of_lt {l : ℕ} {α : Fin l → Option (Fin 2)} {i : Fin 2 → Fin l}
    (hα : ∀ {a b}, α a = some b → i b = a) (hi : i 0 < i 1) (I : Finset (Fin l)) (d : Fin l → ℤ) :
    crossing α I d = 0 := by
  refine crossing_eq_zero d fun a _ a' _ => ?_
  rintro ⟨hlt, b, b', hb, hb', h⟩
  obtain rfl : b' = 0 := by omega
  obtain rfl : b = 1 := by omega
  exact lt_asymm hi (hα hb' ▸ hα hb ▸ hlt)

/-- The convolution of two chosen steps. -/
def StepsPart.toPair {l : ℕ} {f : steps.{u} l ⟶ steps 2} {i : Fin 2 → Fin l}
    (hf : ∀ b, f ≫ singleStep b = singleStep (i b)) :
    (⟨l, 1, f ≫ convolveSteps 1, 0⟩ : StepsPart.{u}) ⟶ pair :=
  toSecond rfl 0 fun b _ => existsUnique_of_singles hf b

namespace SignDiagram.Parts

open StepsPart

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  {D : SignDiagram k H X d} {𝒦 : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X}
  (P : D.Parts 𝒦) {l : ℕ} {f : steps.{u + 1} l ⟶ steps 2} {i : Fin 2 → Fin l}
  (hf : ∀ b, f ≫ singleStep b = singleStep (i b))

/-- The convolution of two chosen steps goes to the output of the diagram. -/
def toOne : 𝒦.obj ⟨l, 1, f ≫ convolveSteps 1, 0⟩ ⟶ D.one :=
  𝒦.map (toPair hf) ≫ P.pair ≫ D.convolvedToMerged 0 ≫ D.mergedToOne

theorem isMapOver_toOne : IsMapOverParts (toOutput (π := toFinPtd.{u + 1})
    (f ≫ convolveSteps 1) (0 : Fin 1)) (𝟙 D.point) (P.toOne hf) := by
  have h := ReducedTest.isHomLift_comp (P.isMapOver (toPair hf)) (ReducedTest.isHomLift_comp
    P.isMapOver_pair (ReducedTest.isHomLift_comp (D.isMapOver_convolvedToMerged 0)
      D.isMapOver_mergedToOne))
  have e : (toPair hf).operation ≫ 𝟙 _ ≫ convolveToMerge 0 ≫ mergeToOne =
      toOutput (π := toFinPtd.{u + 1}) (f ≫ convolveSteps 1) (0 : Fin 1) := by
    refine Operation.Hom.ext (congrArg (f ≫ ·) ?_) ?_
    · exact (Category.id_comp _).trans ((Category.assoc _ _ _).trans (reorder_join_mergeLabels 0))
    · exact (congrArg (· ≫ 𝟙 _) ((congrArg (· ≫ 𝟙 _) (Category.id_comp _)).trans
        (Category.id_comp _))).trans (Category.id_comp _)
  exact e ▸ h

end

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  {D : SignDiagram k H X d} {𝒦 : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X}
  (P : D.Parts 𝒦) {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X)) {A B E : SheafHo ω β} {w : A ⟶ B}
  {m : B ⟶ E} {l : ℕ} {f : steps.{u + 1} l ⟶ steps 2} {i : Fin 2 → Fin l}
  (hf : ∀ b, f ≫ singleStep b = singleStep (i b))
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f w]
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
    (convolveSteps 1) m] {ξ : Fin l → ClassTuple k} {ζ : Fin 2 → ClassTuple k} {y : ClassTuple k}
  {n : ℤ}

include hα

/-- **The convolution of two of some steps** is that of the steps of the diagram. -/
theorem exists_convolvedValue (hi : i 0 < i 1) (hn : ∀ a q, ((ξ a).cls q).1 = n)
    (hζ : ∀ b, P.StepValue hG hf w b ξ (ζ b))
    (hy : PartValue P.isMapOver hG (f ≫ convolveSteps 1) (w ≫ m) 0 ξ y) :
    ∃ z, D.ConvolvedValue hG 0 (𝟙 _) m ζ z ∧ ∃ w', MovesTo hG E (a := (0 : Fin 1))
      (R := steps 1) ((chainTests k H X).map (P.toOne hf))
        (g := partMark P.isMapOver ⟨l, 1, f ≫ convolveSteps 1, 0⟩ ≫
          toOutput (π := toFinPtd.{u + 1}) (f ≫ convolveSteps 1) (0 : Fin 1))
        (g' := ReducedTest.mark (D.obj_one 0)) w' y z := by
  have hu (b : Fin 2) := ReducedTest.isHomLift_comp (D.isMapOver_convolvedToJoin 0)
    (D.atPoint.isMapOver_toStep 0 b)
  have hv := ReducedTest.isHomLift_comp (D.isMapOver_convolvedToMerged 0) D.isMapOver_mergedToOne
  have hp := ReducedTest.isHomLift_comp (P.isMapOver (toPair hf)) P.isMapOver_pair
  obtain ⟨z, hz⟩ : ∃ z, D.ConvolvedValue hG 0 (𝟙 _) m ζ z := by
    refine exists_spanValue (f := convolveSteps 1) hα
      (fun b _ => ReducedTest.keepsAlgebra_map (hu b)) (fun b : Fin 2 => (hζ b).isClassAt)
      (fun b _ => ?_) ?_
    · refine (ReducedTest.map_mark (hu b) D.obj_convolved _).trans (Eq.trans (congrArg _ ?_)
        (congrArg (· ≫ _) (Category.comp_id _)).symm)
      exact Operation.Hom.ext (Category.comp_id _) joinSteps_mergeLabels
    · refine (ReducedTest.map_mark hv D.obj_convolved _).trans (Eq.trans (congrArg _ ?_)
        (congrArg (· ≫ _) (Category.comp_id _)).symm)
      exact Operation.Hom.ext ((Category.assoc _ _ _).trans (reorder_join_mergeLabels 0))
        (Category.comp_id _)
  have key := SpanValue.comp (f := f) (f' := convolveSteps 1) (c := (0 : Fin 1)) hα rfl (φ := w)
    (ψ := m) (j := fun b => (chainTests k H X).obj (𝒦.obj ⟨l, 2, f, b⟩))
    (t := fun b => (chainTests k H X).obj (D.atPoint.step b))
    (g := fun b => partMark P.isMapOver ⟨l, 2, f, b⟩)
    (gs := fun a : Fin l => partMark P.isMapOver (StepsPart.step a))
    (gt := fun b => ReducedTest.mark (D.atPoint.obj_step b))
    (u := fun b a ha => (chainTests k H X).map (𝒦.map (toStep ⟨l, 2, f, b⟩ ha)))
    (v := fun b => (chainTests k H X).map (𝒦.map (ofSingles hf b) ≫ P.step b))
    (g'' := partMark P.isMapOver ⟨l, 1, f ≫ convolveSteps 1, 0⟩) (ξ := ξ) (y := ζ) (z := z)
    (u'' := fun a ha => (chainTests k H X).map (𝒦.map (toStep ⟨l, 1, f ≫ convolveSteps 1, 0⟩ ha)))
    (v'' := (chainTests k H X).map (P.toOne hf)) (d := fun _ => n) (fun b _ => hζ b) hz
    (fun b hb => (chainTests k H X).map (𝒦.map (StepsPart.toFirst rfl hb)))
    ((chainTests k H X).map (𝒦.map (toPair hf) ≫ P.pair))
    (fun b hb => ReducedTest.keepsAlgebra_map (P.isMapOver (StepsPart.toFirst rfl hb)))
    (fun b _ => ReducedTest.keepsAlgebra_map (hu b))
    (fun b hb => map_partMark P.isMapOver (StepsPart.toFirst rfl hb)) ?_ (fun b hb => ?_)
    (fun b hb a ha ha' => ?_) ?_ (fun a _ => hn a)
    (I := Finset.univ.image i) fun a => ?_
  · have e : crossing (InfinityCat.positionMap toFinPtd f) (Finset.univ.image i) (fun _ => n) = 0 :=
      crossing_of_lt (fun h => (index_of_singles hf).1 h) hi _ _
    rw [e, Int.negOnePow_zero, ClassTuple.smul_one] at key
    obtain ⟨ξ', η, hη, hξ', _, h₀⟩ := hy
    obtain rfl := h₀.unique (h₀.source.movesTo_id _)
    obtain ⟨z', h'⟩ := h₀.target.exists_movesTo ((chainTests k H X).map (P.toOne hf))
      (ReducedTest.map_mark (P.isMapOver_toOne hf) _ (D.obj_one 0))
    have e' : z' = z := by
      refine SpanValue.unique hα (fun _ _ => ?_) ⟨ξ', _, hη, hξ', _, h'⟩ key
      exact ReducedTest.keepsAlgebra_map (P.isMapOver (toStep _ _))
    exact ⟨z, hz, _, e' ▸ h'⟩
  · refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ((ReducedTest.map_mark hp
      (obj_eq P.isMapOver _) _).trans (congrArg _ (Category.comp_id _)))
  · refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ ?_).trans (Functor.map_comp _ _ _))
    refine Eq.trans ?_ ((congrArg (𝒦.map (toPair hf) ≫ ·) (P.pair_toStep b)).symm.trans
      (Category.assoc _ _ _).symm)
    rw [← Category.assoc, ← Category.assoc, ← 𝒦.map_comp, ← 𝒦.map_comp]
    refine congrArg (𝒦.map · ≫ P.step b) (StepsPart.Hom.ext (Operation.Hom.ext ?_ ?_))
    exacts [(Category.id_comp _).trans (Category.comp_id _).symm,
      (Category.id_comp _).trans (Category.comp_id _).symm]
  · refine (congrArg _ ((congrArg 𝒦.map (StepsPart.Hom.ext (Operation.Hom.ext ?_ ?_))).trans
      (𝒦.map_comp _ _))).trans (Functor.map_comp _ _ _)
    exacts [(Category.id_comp _).symm, rfl]
  · exact (congrArg _ (Category.assoc _ _ _).symm).trans (Functor.map_comp _ _ _)
  · refine Finset.mem_image.trans ⟨fun ⟨b, _, hb⟩ => ?_, fun h => ?_⟩
    · exact comp_eq_some ((index_of_singles hf).2 hb) rfl
    · obtain ⟨b, hb, -⟩ := exists_of_comp_eq_some h
      exact ⟨b, Finset.mem_univ _, (index_of_singles hf).1 hb⟩

end SignDiagram.Parts

end SatakeTheory
