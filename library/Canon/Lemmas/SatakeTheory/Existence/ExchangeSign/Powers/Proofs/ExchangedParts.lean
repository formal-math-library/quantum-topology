import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.ConvolvedParts
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.PartCongruence

/-!
# The comparison of both convolutions fixes products of two equal classes

Let a map compare the convolutions of a value of a monoidal functor over one label with itself in
both orders.  If two of some steps have classes with one value, the map fixes their convolution.

## Main results

* `SatakeTheory.OneLabelFunctor.IsExchangedBy.hasValuesOf`
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory ClassicalLanglands
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement
  LanglandsStatement.FactorisationOperad LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory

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
    (automorphicPoints.toAlgebras k H X)))} {V : C} {c : V ⊗ V ⟶ V ⊗ V} {d : ℤ}
  {D : SignDiagram k H X d} {𝒦 : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X}
  (K : D.Parts 𝒦) {Z : SheafHo (localOperations k H X) (LocalHecke.localAlgebras k H X)} {l : ℕ}

/-- **The comparison fixes the convolution of two classes with one value.** -/
theorem OneLabelFunctor.IsExchangedBy.hasValuesOf (hH : HopfAlgebra.IsReductive k H)
    (hα : G ≫ LocalHecke.localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
      ReducedTest.algebras (RootedChainPoint.toBase k H X))
    (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
    (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
      ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)
    (hc : F.IsExchangedBy c)
    (hV : IsHalfTwisted ((F.pair V V).as.as : (localHeckeSheaves k H X) _⦋0⦌))
    {f : steps l ⟶ steps 2} {w : Z ⟶ F.pair V V}
    (hw : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift f w) {i j : Fin l} (hij : i < j)
    {ξ : Fin l → ClassTuple k} {x : ClassTuple k} {n : ℤ}
    (hξ : ∀ a, IsClassAt hG Z (R := steps l) (partMark K.isMapOver (StepsPart.step a)) (ξ a))
    (hn : ∀ a q, ((ξ a).cls q).1 = n) (hd : Even (n + d))
    (hi : SingleValue K.isMapOver hG i (w ≫ F.fst V V) ξ x)
    (hj : SingleValue K.isMapOver hG j (w ≫ F.snd V V) ξ x)
    (h : ∀ {η η' : ClassTuple k},
      IsClassAt hG (F.toFunctor.obj (V ⊗ V)) (ReducedTest.mark (D.obj_one 0)) η →
      IsClassAt hG (F.toFunctor.obj (V ⊗ V)) (ReducedTest.mark (D.obj_one 0)) η' →
        (∀ q, (η.cls q).1 = n + n + 1) → (∀ q, (η'.cls q).1 = n + n + 1) → η = η') :
    HasValuesOf K.isMapOver hG ξ ((w ≫ F.mul V V) ≫ F.toFunctor.map c) (w ≫ F.mul V V) := by
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  let Q := indexFunctor (correspondenceFamily.proj (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k))
  let φ (b : Fin 2) : F.pair V V ⟶ F.toFunctor.obj V := match b with
    | 0 => F.fst V V
    | 1 => F.snd V V
  have hφ (b : Fin 2) : Q.IsStronglyCocartesian (singleStep b) (φ b) := match b with
    | 0 => firstSteps_one.{u + 1} ▸ F.isStronglyCocartesian_fst V V
    | 1 => lastSteps_one.{u + 1} ▸ F.isStronglyCocartesian_snd V V
  have hx (b : Fin 2) : SingleValue K.isMapOver hG (![i, j] b) (w ≫ φ b) ξ x := match b with
    | 0 => hi
    | 1 => hj
  have (b : Fin 2) : Q.IsHomLift (singleStep b) (φ b) := (hφ b).toIsHomLift
  have : Q.IsHomLift f w := hw
  have hM : Q.IsHomLift (convolveSteps 1) (F.mul V V) :=
    (F.isStronglyCocartesian_mul V V).toIsHomLift
  have : Q.IsHomLift (𝟙 (steps 1)) (F.toFunctor.map c) := F.isHomLift_map c
  have hf (b : Fin 2) : f ≫ singleStep b = singleStep (![i, j] b) := by
    obtain ⟨_, _, ⟨_, _, ⟨e, he, he'⟩, -⟩, -⟩ := hx b
    have h : Q.IsHomLift (singleStep (![i, j] b)) (w ≫ φ b) :=
      he' ▸ isHomLift_homMk _ e _ (congrArg Sigma.fst he)
    obtain ⟨_, h'⟩ := exists_eq_of_isHomLift (isHomLift_comp hw (hφ b).toIsHomLift rfl) h
    exact (Category.comp_id _).symm.trans h'
  obtain ⟨s, hs, hs₀, hs₁⟩ := exists_swap (F := F) (hasTuples_localHeckeSheaves hH) V V
  have : Q.IsHomLift swapSteps s := hs
  choose ζ hζ using fun b => K.exists_stepValue hf hα (w := w) b hξ
  have hE := K.isExchanging hf hα (φ := φ) (s := s) (Fin.forall_fin_two.2 ⟨hs₀, hs₁⟩) hn hζ hx
    fun b => ArrowValue.input_eq hH hα (hφ b) fun _ =>
      (index_selectSteps.{u + 1} _).trans eq_comm
  have hw' : Q.IsHomLift (f ≫ convolveSteps 1) (w ≫ F.mul V V) := isHomLift_comp hw hM rfl
  intro q f' b y hy
  obtain ⟨rfl, hf'⟩ := exists_eq_of_isHomLift (isHomLift_comp hw' (F.isHomLift_map c)
    (Category.comp_id _).symm) hy.isHomLift
  obtain rfl : f ≫ convolveSteps 1 = f' := (Category.comp_id _).symm.trans hf'
  obtain rfl := Subsingleton.elim 0 b
  obtain ⟨y₀, hy₀⟩ := exists_partValue K.isMapOver hα (f := f ≫ convolveSteps 1)
    (φ := w ≫ F.mul V V) 0 hξ
  obtain ⟨z, hz, _, hy₁⟩ := K.exists_convolvedValue hα hf hij hn hζ hy₀
  have hv := hc.arrowValue m hG hH hα hP hm hV D hs₀ hs₁
    (fun b => SignDiagram.Parts.StepValue.degree_eq K hf (hζ b) hn) hd hE hz h
  have h₁ := ArrowValue.of_movesTo hα (φ := F.toFunctor.map c)
    (ReducedTest.keepsAlgebra_map (K.isMapOver_toOne hf)) hy₁ hy₁ hv
  have h₂ := SpanValue.comp_right hα (ψ := F.toFunctor.map c) hy₀ h₁ (fun a _ => hn a)
  exact hy.unique _ hα h₂ ▸ hy₀

end SatakeTheory
