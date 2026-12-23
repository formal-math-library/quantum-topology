import Canon.Lemmas.SatakeTheory.Existence.ClassValues.MarkedTests
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.PartChains

/-!
# Values of arrows at parts of operators between steps

Let a functor give an object over each part of an operator between steps, over one algebra.  Then an
arrow of sheaves over such an operator takes classes at the steps to a class at each part.

## Main definitions

* `SatakeTheory.PartValue`: the value of an arrow at a part of its operator.
* `SatakeTheory.NextValue`: the value of the second arrow of a composite.

## Main results

* `SatakeTheory.PartValue.comp`: values of composites.
* `SatakeTheory.PartValue.comp_of_forall`, `SatakeTheory.PartValue.of_comp`: arrows with the same values
  and their composites.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsStatement FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.StepsPart (step toStep)
open SSet (Quasicategory)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  {q : C ⥤ FactorisationOperation.{u + 1} × CommAlgCat.{u} k} {R : CommAlgCat.{u} k}
  {𝒦 : StepsPart.{u + 1} ⥤ C}
  (h𝒦 : ∀ {x y : StepsPart.{u + 1}} (e : x ⟶ y),
    q.IsHomLift (Prod.mkHom e.operation (𝟙 R)) (𝒦.map e))

omit [CharZero k] in
include h𝒦 in
theorem StepsPart.obj_eq (x : StepsPart.{u + 1}) : q.obj (𝒦.obj x) = (x.operation, R) :=
  have := h𝒦 (𝟙 x)
  IsHomLift.domain_eq q (Prod.mkHom (StepsPart.Hom.operation (𝟙 x)) (𝟙 R)) (𝒦.map (𝟙 x))

/-- The test point of a part, at its operation. -/
@[reducible] def partMark (x : StepsPart.{u + 1}) :
    (ReducedTest.operation q).obj ((ReducedTest.ofObject q).obj (𝒦.obj x)) ⟶ x.operation :=
  ReducedTest.mark (StepsPart.obj_eq h𝒦 x)

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation q)) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {A B E : SheafHo ω β} {l m n : ℕ}

/-- The value of an arrow at a part of its operator. -/
def PartValue (f : steps.{u + 1} l ⟶ steps m) (φ : A ⟶ B) (b : Fin m) (ξ : Fin l → ClassTuple k)
    (y : ClassTuple k) : Prop :=
  SpanValue hG f φ (b := (b : Fin (steps.{u + 1} m).index.card)) (partMark h𝒦 ⟨l, m, f, b⟩)
    (fun a : Fin l => partMark h𝒦 (step a))
    (partMark h𝒦 ⟨l, m, f, b⟩ ≫ toOutput (π := toFinPtd.{u + 1}) f b)
    (fun _ ha => (ReducedTest.ofObject q).map (𝒦.map (toStep ⟨l, m, f, b⟩ ha))) (𝟙 _) ξ y

/-- The value of the second arrow of a composite at a part of the composite. -/
def NextValue {f : steps.{u + 1} l ⟶ steps m} {g : steps.{u + 1} m ⟶ steps n}
    {h : steps.{u + 1} l ⟶ steps n} (w : f ≫ g = h) (ψ : B ⟶ E) (c : Fin n)
    (y : Fin m → ClassTuple k) (z : ClassTuple k) : Prop :=
  SpanValue hG g ψ (b := (c : Fin (steps.{u + 1} n).index.card))
    (partMark h𝒦 ⟨l, n, h, c⟩ ≫ toSecond (π := toFinPtd.{u + 1}) w c)
    (fun b : Fin m => partMark h𝒦 ⟨l, m, f, b⟩ ≫ toOutput (π := toFinPtd.{u + 1}) f b)
    (partMark h𝒦 ⟨l, n, h, c⟩ ≫ toOutput (π := toFinPtd.{u + 1}) h c)
    (fun _ hb => (ReducedTest.ofObject q).map (𝒦.map (StepsPart.toFirst w hb))) (𝟙 _) y z

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation q) (𝟭 _)) ≫ ReducedTest.algebras q)
  {hG} {f : steps.{u + 1} l ⟶ steps m} {g : steps.{u + 1} m ⟶ steps n}
  {h : steps.{u + 1} l ⟶ steps n} {φ φ' : A ⟶ B} {ψ : B ⟶ E} {b : Fin m} {c : Fin n}
  {ξ : Fin l → ClassTuple k} {y : Fin m → ClassTuple k} {z : ClassTuple k}

omit [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))] in
/-- The test points of maps of parts. -/
theorem map_partMark {x y : StepsPart.{u + 1}} (e : x ⟶ y) :
    (ReducedTest.operation q).map ((ReducedTest.ofObject q).map (𝒦.map e)) ≫ partMark h𝒦 y =
      partMark h𝒦 x ≫ e.operation :=
  ReducedTest.map_mark (h𝒦 e) _ _

include hα

/-- **Arrows have values at all parts.** -/
theorem exists_partValue
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ] (b : Fin m)
    (hξ : ∀ a : Fin l, IsClassAt hG A (R := steps l) (partMark h𝒦 (step a)) (ξ a)) :
    ∃ y, PartValue h𝒦 hG f φ b ξ y :=
  exists_spanValue (f := f) hα (fun _ _ => ReducedTest.keepsAlgebra_map (h𝒦 _)) hξ
    (fun _ _ => map_partMark h𝒦 _) (Functor.map_id_comp _ _)

/-- Values at parts are unique. -/
theorem PartValue.unique {x y : ClassTuple k} (hx : PartValue h𝒦 hG f φ b ξ x)
    (hy : PartValue h𝒦 hG f φ b ξ y) : x = y := by
  refine SpanValue.unique hα (fun _ _ => ?_) hx hy
  exact ReducedTest.keepsAlgebra_map (h𝒦 _)

/-- The second arrow of a composite has a value at the values of the first one. -/
theorem exists_nextValue
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift g ψ]
    (w : f ≫ g = h) (c : Fin n)
    (hy : ∀ b : Fin m, PartValue h𝒦 hG f φ b ξ (y b)) : ∃ z, NextValue h𝒦 hG w ψ c y z := by
  refine exists_spanValue (f := g) hα (fun _ _ => ReducedTest.keepsAlgebra_map (h𝒦 _))
    (fun b : Fin m => (hy b).isClassAt) (fun (b : Fin m) hb => ?_) ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (map_partMark h𝒦 _)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg _ (toFirst_toOutput (π := toFinPtd.{u + 1}) w hb)
  · refine (Functor.map_id_comp _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg _ (toSecond_toOutput (π := toFinPtd.{u + 1}) w c).symm

/-- **Values of composites**, with the sign of regrouping. -/
theorem PartValue.comp
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift g ψ]
    (w : f ≫ g = h) {N : ℤ} (hN : ∀ a q, ((ξ a).cls q).1 = N)
    (hy : ∀ b : Fin m, g.index b = some c → PartValue h𝒦 hG f φ b ξ (y b))
    (hz : NextValue h𝒦 hG w ψ c y z) {I : Finset (Fin l)}
    (hI : ∀ a, a ∈ I ↔ h.index a = some c) :
    PartValue h𝒦 hG h (φ ≫ ψ) c ξ (z.smul (crossing f.index I fun _ => N).negOnePow) := by
  refine SpanValue.comp (f := f) (f' := g) (c := c) hα w hy hz
    (fun b hb => (ReducedTest.ofObject q).map (𝒦.map (StepsPart.toFirst w hb))) (𝟙 _)
    (fun _ _ => ReducedTest.keepsAlgebra_map (h𝒦 _))
    (fun _ _ => ReducedTest.keepsAlgebra_map (h𝒦 _)) (fun _ _ => map_partMark h𝒦 _)
    (Functor.map_id_comp _ _) (fun b hb => ?_) (fun b hb a ha ha' => ?_) ?_
    (fun a _ => hN a) hI
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have e : StepsPart.toFirst w hb ≫ toStep ⟨l, m, f, b⟩ ha' = toStep ⟨l, n, h, c⟩ ha :=
      StepsPart.Hom.ext (Operation.Hom.ext (Category.comp_id _) w)
    exact (congrArg _ ((congrArg _ e.symm).trans (𝒦.map_comp _ _))).trans (Functor.map_comp _ _ _)
  · exact (Category.id_comp _).symm

/-- Arrows with the same values have composites with the same values. -/
theorem PartValue.comp_of_forall
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ']
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift g ψ]
    {N : ℤ} (hN : ∀ a q, ((ξ a).cls q).1 = N)
    (hξ : ∀ a : Fin l, IsClassAt hG A (R := steps l) (partMark h𝒦 (step a)) (ξ a))
    (hφ : ∀ b y, PartValue h𝒦 hG f φ b ξ y → PartValue h𝒦 hG f φ' b ξ y)
    (w : f ≫ g = h) (hz : PartValue h𝒦 hG h (φ ≫ ψ) c ξ z) :
    PartValue h𝒦 hG h (φ' ≫ ψ) c ξ z := by
  choose y hy using fun b => exists_partValue h𝒦 hα (f := f) (φ := φ) b hξ
  obtain ⟨z', hz'⟩ := exists_nextValue h𝒦 hα (ψ := ψ) w c hy
  have hI (a : Fin l) := Finset.mem_filter_univ (p := fun a : Fin l => h.index a = some c) a
  rw [hz.unique h𝒦 hα (PartValue.comp h𝒦 hα w hN (fun b _ => hy b) hz' hI)]
  exact PartValue.comp h𝒦 hα w hN (fun b _ => hφ b _ (hy b)) hz' hI

/-- Arrows that have the same values after an arrow that sees the classes at an input have the same
values there. -/
theorem PartValue.of_comp
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift f φ']
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift g ψ]
    {N : ℤ} (hN : ∀ a q, ((ξ a).cls q).1 = N)
    (hξ : ∀ a : Fin l, IsClassAt hG A (R := steps l) (partMark h𝒦 (step a)) (ξ a))
    (w : f ≫ g = h) (hb : ∀ b', g.index b' = some c ↔ b' = b)
    (hψ : ∀ {y y' : Fin m → ClassTuple k} {z : ClassTuple k}, NextValue h𝒦 hG w ψ c y z →
      NextValue h𝒦 hG w ψ c y' z → y b = y' b)
    (hφ : ∀ z, PartValue h𝒦 hG h (φ ≫ ψ) c ξ z → PartValue h𝒦 hG h (φ' ≫ ψ) c ξ z)
    {x : ClassTuple k} (hx : PartValue h𝒦 hG f φ b ξ x) : PartValue h𝒦 hG f φ' b ξ x := by
  choose y hy using fun b => exists_partValue h𝒦 hα (f := f) (φ := φ) b hξ
  choose y' hy' using fun b => exists_partValue h𝒦 hα (f := f) (φ := φ') b hξ
  obtain ⟨z, hz⟩ := exists_nextValue h𝒦 hα (ψ := ψ) w c hy
  obtain ⟨z', hz'⟩ := exists_nextValue h𝒦 hα (ψ := ψ) w c hy'
  have hI (a : Fin l) := Finset.mem_filter_univ (p := fun a : Fin l => h.index a = some c) a
  have hI' (a : Fin l) (ha : a ∈ ({a | h.index a = some c} : Finset (Fin l))) :
      f.index a = some b := by
    obtain ⟨b', h₁, h₂⟩ := exists_of_comp_eq_some (w ▸ (hI a).1 ha)
    exact (hb b').1 h₂ ▸ h₁
  have key := hφ _ ((PartValue.comp h𝒦 hα w hN (fun b _ => hy b) hz hI).of_crossing hI')
  rw [key.unique h𝒦 hα ((PartValue.comp h𝒦 hα w hN (fun b _ => hy' b) hz' hI).of_crossing hI')]
    at hz
  rw [hx.unique h𝒦 hα (hy b), hψ hz hz']
  exact hy' b

end SatakeTheory
