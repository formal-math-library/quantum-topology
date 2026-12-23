import Canon.Lemmas.SatakeTheory.Existence.ClassValues.Proofs.UniversalArrows
import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.DiscClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.ExchangedClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.Proofs.NegatedClasses
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StrataTwist

/-!
# The comparison of both convolutions on classes

Let a map compare the convolutions of a half-twisted sheaf over one label with itself in both
orders.  Then it fixes the convolutions of classes of one degree at the steps of a sign diagram, if
the degree has the parity of the sign.

## Main results

* `SatakeTheory.OneLabelFunctor.IsExchangedBy.arrowValue`: classes that the comparison fixes.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory ClassicalLanglands
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement
  LanglandsStatement.FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory

section Universal

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {T : Type (u + 1)} [Category.{u} T]
  {o : T ⥤ Operation FactorisationOperad.toFinPtd.{u + 1}}
  {G : nerve (OperationTest o) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _)} {α : nerve T ⟶ DGAlgebra k}
  {A B : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)} {φ : A ⟶ B}
  {R S : FactorisationOperad.{u + 1}} {f : R ⟶ S}

/-- At outputs with one input the values of universal arrows along spans are injective. -/
theorem SpanValue.input_eq_of_isStronglyCocartesian (hH : HopfAlgebra.IsReductive k H)
    (hα : G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst o (𝟭 _)) ≫ α)
    (hφ : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsStronglyCocartesian f φ)
    {a : Fin (toFinPtd.{u + 1}.obj R).card} {b : Fin (toFinPtd.{u + 1}.obj S).card}
    (hone : ∀ p, InfinityCat.positionMap toFinPtd f p = some b ↔ p = a) {j t : T}
    {s : Fin (toFinPtd.{u + 1}.obj R).card → T} {g : o.obj j ⟶ operationAt f b}
    {gs : ∀ a, o.obj (s a) ⟶ operationAt (𝟙 R) a} {gt : o.obj t ⟶ operationAt (𝟙 S) b}
    {u : ∀ a, InfinityCat.positionMap toFinPtd f a = some b → (j ⟶ s a)} {v : j ⟶ t}
    (hv : KeepsAlgebra α v) {ξ ξ' : Fin (toFinPtd.{u + 1}.obj R).card → ClassTuple k}
    {y : ClassTuple k} (h : SpanValue hG f φ g gs gt u v ξ y)
    (h' : SpanValue hG f φ g gs gt u v ξ' y) : ξ a = ξ' a := by
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  exact h.input_eq hα ((hone a).2 rfl) hv (ArrowValue.input_eq hH hα hφ hone) h'

end Universal

section Sign

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (chainOperation k H X) (𝟭 _) ⋙ Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)

include hα hP hm

/-- The sign of the output of a sign diagram is that of classes of half-twisted sheaves. -/
theorem SignDiagram.moves_sign (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {d : ℤ} (D : SignDiagram k H X d)
    {A : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)}
    (hA : IsHalfTwisted (A.as.as : (localHeckeSheaves k H X) _⦋0⦌)) {η : ClassTuple k}
    (hη : IsClassAt hG A (ReducedTest.mark D.obj_output) η) :
    ReducedTest.Moves hG A D.sign D.obj_output D.obj_output η (η.smul d.negOnePow) := by
  obtain hd | hd := Int.even_or_odd d
  · rw [D.sign_eq_id hd, Int.negOnePow_even _ hd, ClassTuple.smul_one]
    exact .id hη
  · have hn := D.isNegation_sign hd
    have e : (RootedChainPoint.toBase k H X).map D.sign = 𝟙 _ := by
      obtain ⟨-, -, h, -⟩ := hn
      exact Prod.ext (congrArg ChainPoint.Hom.operation h) (congrArg ChainPoint.Hom.map h)
    have : (RootedChainPoint.toBase k H X).IsHomLift
        (Prod.mkHom (𝟙 (partAt (𝟙 (single apartLabels)) (0 : Fin 1))) (𝟙 D.punctured)) D.sign := by
      refine IsHomLift.of_fac _ _ _ D.obj_output D.obj_output ?_
      rw [e]
      simp
    obtain ⟨η', w, h⟩ := ReducedTest.exists_moves hη this D.obj_output
    have h' := h.eq_neg m hG hα hP hm hL hA hn (R := single apartLabels) (a := (0 : Fin 1)) rfl
    rw [Int.negOnePow_odd _ hd, ← Int.negOnePow_one, ← h']
    exact ⟨w, h⟩

end Sign

section Exchange

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (chainOperation k H X) (𝟭 _) ⋙ Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))} {V : C} {c : V ⊗ V ⟶ V ⊗ V}

/-- **The comparison fixes the convolutions of classes.** -/
theorem OneLabelFunctor.IsExchangedBy.arrowValue (hH : HopfAlgebra.IsReductive k H)
    (hα : G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
      ReducedTest.algebras (RootedChainPoint.toBase k H X))
    (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
    (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
      ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)
    (hc : F.IsExchangedBy c)
    (hV : IsHalfTwisted ((F.pair V V).as.as : (localHeckeSheaves k H X) _⦋0⦌))
    {d : ℤ} (D : SignDiagram k H X d) {s : F.pair V V ⟶ F.pair V V}
    (hs₀ : s ≫ F.fst V V = F.snd V V) (hs₁ : s ≫ F.snd V V = F.fst V V)
    {ξ : Fin 2 → ClassTuple k} {y : ClassTuple k} {n : ℤ} (hn : ∀ b q, ((ξ b).cls q).1 = n)
    (hd : Even (n + d)) (hξ : D.IsExchanging hG s ξ)
    (hy : D.ConvolvedValue hG 0 (𝟙 _) (F.mul V V) ξ y)
    (h : ∀ {η η' : ClassTuple k},
      IsClassAt hG (F.toFunctor.obj (V ⊗ V)) (ReducedTest.mark (D.obj_one 0)) η →
      IsClassAt hG (F.toFunctor.obj (V ⊗ V)) (ReducedTest.mark (D.obj_one 0)) η' →
        (∀ q, (η.cls q).1 = n + n + 1) → (∀ q, (η'.cls q).1 = n + n + 1) → η = η') :
    ArrowValue hG (𝟙 (steps 1)) (F.toFunctor.map c) (0 : Fin 1) (ReducedTest.mark (D.obj_one 0))
      (fun _ => y) y := by
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  obtain ⟨J, J', a, a', ρ, δ, ha, ha', hρ, hδ, haρ, haδ, hs⟩ := hc s hs₀ hs₁
  let Q := indexFunctor (correspondenceFamily.proj (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k))
  have : Q.IsHomLift (separateLabels 1) ρ := hρ.toIsHomLift
  have : Q.IsHomLift (mergeLabels 1) δ := hδ.toIsHomLift
  have : Q.IsHomLift (convolveSteps 1) (F.mul V V) := (F.isStronglyCocartesian_mul V V).toIsHomLift
  have : Q.IsHomLift swapSteps s :=
    (isStronglyCocartesian_swap (hasTuples_localHeckeSheaves hH) hs₀ hs₁).toIsHomLift
  have : Q.IsHomLift (𝟙 (steps 1)) (F.toFunctor.map c) := F.isHomLift_map c
  let α (i : Fin 2) : F.pair V V ⟶ J := match i with
    | 0 => a
    | 1 => a'
  have (i : Fin 2) : Q.IsHomLift (SatakeTheory.join i) (α i) := match i with
    | 0 => ha.toIsHomLift
    | 1 => ha'.toIsHomLift
  have hJ : IsHalfTwisted (J'.as.as : (localHeckeSheaves k H X) _⦋0⦌) :=
    isHalfTwisted_of_isStronglyCocartesian hH
      (isHalfTwisted_of_isStronglyCocartesian hH hV a (hφ := ha)) ρ (hφ := hρ)
  have h₁ {l : Fin 1 → Option (Fin 1)} (hl : l 0 = some 0) (p : Fin 1) : l p = some 0 ↔ p = 0 :=
    iff_of_true (Subsingleton.elim 0 p ▸ hl) (Subsingleton.elim p 0)
  exact D.exchange hα (a := α) (ρ := ρ) (δ := δ) haρ haδ hs hn hd hξ hy
    (SpanValue.input_eq_of_isStronglyCocartesian hH hα hρ (a := (0 : Fin 1)) (b := (0 : Fin 1))
      (h₁ rfl) (ReducedTest.keepsAlgebra_map D.isMapOver_separatedToOutput))
    (D.eq_of_restrict hα (δ := δ) (SpanValue.input_eq_of_isStronglyCocartesian hH hα hδ
      (a := (0 : Fin 1)) (b := (0 : Fin 1)) (h₁ rfl)
      (ReducedTest.keepsAlgebra_map D.isMapOver_mergedToOne)) h)
    (D.moves_sign m hG hα hP hm (leftFibrations_chains hH).1 hJ)

end Exchange

end SatakeTheory
