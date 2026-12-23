import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.Pushforward
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.NewColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Mates.CarriedWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.InvertibleWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.KeptColours
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.ColourProducts
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# The word of a tensor product

The words that sheaves on the spread prestack give beside a module with labels have products, which
are those of the tensor products.

See more: Lurie, *Higher algebra*, Section 4.2.1.

## Main results

* `SatakeTheory.isTensorOfSheaves_pullback`: tensor products of families of sheaves.
* `SatakeTheory.exists_wordProducts_pullback`: natural products of words.
* `SatakeTheory.nonempty_wordProduct`: products of the words of sheaves.
-/

universe w u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.RanTuples (Labels wholeObj)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory

open LabelledOperator

/-- A constant functor followed by a functor. -/
theorem const_obj_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] (b : B)
    (F : B ⥤ C) : (Functor.const A).obj b ⋙ F = (Functor.const A).obj (F.obj b) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

section Pullback

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {Y Z : Prestack k}

/-- Pullback keeps tensor products of families of sheaves. -/
theorem isTensorOfSheaves_pullback (f : Y ⟶ Z)
    {T : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Z).IsTensorProduct T) {K : SSet.{u + 1}}
    (P Q : K ⟶ (QCoh Z : SSet.{u + 1})) :
    IsTensorOfSheaves ![P ≫ underlyingPullback f, Q ≫ underlyingPullback f]
      ((lift P Q ≫ T) ≫ underlyingPullback f) := by
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (lift P Q ≫ T))
  refine (ht.map (isSymMonFunctor_pullback hq f) (fun i => ?_) ?_).isTensorOfSheaves
  · fin_cases i
    · rfl
    · rfl
  · rfl

end Pullback

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {n : ℕ}

/-- **Products of the words of sheaves** that come from a prestack under the spread one. -/
theorem exists_wordProducts_pullback [Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} {Z : Prestack k}
    (f : spreadPrestack X W (Labels.{u} n) ⟶ Z)
    {T : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hT : (qcohMonoidal hq Z).IsTensorProduct T)
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    (V : (QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ Q : WordProducts ((fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht).obj
        ((mapHo (underlyingPullback f ≫ P) ⋙ fibreToFiber _ _).obj (hoObj V)))
        ((mapHo (underlyingPullback f ≫ P) ⋙ fibreToFiber _ _) ⋙
          fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht),
      Q.shift = mapHo (lift (𝟙 (QCoh Z : SSet.{u + 1})) (SSet.const V) ≫ T) := by
  have hR := isCoCartesianFibration_representationFamily X W
  let p := pullback.snd (representationFamily.proj X W) (nerveMap (relabel ⋙ PlainOperator.colours))
  have sp : IsPullback (pullback.fst _ _) p (representationFamily.proj X W)
    (nerveMap (relabel ⋙ PlainOperator.colours)) := .of_hasPullback _ _
  have hp : IsCoCartesianFibration p := .of_isPullback sp hR
  -- the tensor product with the sheaf
  let S : (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1}) := lift (𝟙 _) (SSet.const V) ≫ T
  have hN := isTensorOfSheaves_pullback f hT (𝟙 _) (SSet.const V)
  -- the two colours
  obtain ⟨E, hE⟩ : ∃ E : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (representationFamily.proj X W)
        (nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n)),
      E ≫ (fibre _ _).ι = fromSpreadSheaves X W n ≫ (fibre _ _).ι := by
    obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sp
      (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
      (v := nerveEquiv.symm (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n)) (ComposableArrows.ext₀ rfl)
    exact ⟨P ≫ c.hom, by rw [Category.assoc, hc]; exact hP⟩
  obtain ⟨w, hw₁, hw₂, hw₃, -⟩ := exists_twoColours_labelled hN hE
  obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback sp
    (s := nerveEquiv.symm (labelled (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n) n))
    (v := nerveEquiv.symm (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))
    (ComposableArrows.ext₀ rfl)
  have hwc : (w ≫ c.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = w ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← hc, c.inv_hom_id_assoc]
  have hPE (g : (QCoh Z : SSet.{u + 1}) ⟶ QCoh (spreadPrestack X W (Labels.{u} n))) :
      (g ≫ P) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = (g ≫ E) ≫ (fibre _ _).ι := by
    rw [Category.assoc, Category.assoc, hE]
    exact congrArg (g ≫ ·) hP
  let d := labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n
  obtain ⟨σ₁, hσ₁⟩ := (Carries.of_isPullback_of_heq sp hR rfl rfl HEq.rfl hwc (hPE _)
    hw₁).exists_natTrans_fibreToFiber hp.1
  obtain ⟨σ₂, hσ₂⟩ := (Carries.of_isPullback_of_heq sp hR rfl rfl HEq.rfl hwc (hPE _)
    hw₂).exists_natTrans_fibreToFiber hp.1
  obtain ⟨σ₃, hσ₃⟩ := (Carries.of_isPullback_of_heq sp hR rfl rfl HEq.rfl hwc (hPE _)
    hw₃).exists_natTrans_fibreToFiber hp.1
  let w₀ : hoFunctor.obj (QCoh Z : SSet.{u + 1}) ⥤
      (indexFunctor p).Fiber d :=
    mapHo (underlyingPullback f ≫ P) ⋙ fibreToFiber p _
  let A : hoFunctor.obj (QCoh Z : SSet.{u + 1}) ⥤
      (indexFunctor p).Fiber (labelled (withModule (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n) n) :=
    mapHo (w ≫ c.inv) ⋙ fibreToFiber p _
  obtain ⟨L, hL⟩ : ∃ L : A ⋙ Functor.Fiber.fiberInclusion ⟶ (Functor.const _).obj
      (Functor.Fiber.fiberInclusion.obj (w₀.obj (HomotopyCategory.mk V))),
      ∀ x, (indexFunctor p).IsStronglyCocartesian
        (actOn (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n) (L.app x) := by
    have e : (mapHo (((SSet.const V : (QCoh Z : SSet.{u + 1}) ⟶ _) ≫
        underlyingPullback f) ≫ P) ⋙ fibreToFiber p _) ⋙
          Functor.Fiber.fiberInclusion = (Functor.const _).obj
            (Functor.Fiber.fiberInclusion.obj (w₀.obj (HomotopyCategory.mk V))) := by
      rw [SSet.const_comp, SSet.const_comp, InfinityCat.SegalFibration.mapHo,
        mapHomotopyCategory_const, const_obj_comp, const_obj_comp]
      rfl
    exact e ▸ ⟨σ₁, hσ₁⟩
  obtain ⟨R, hR'⟩ : ∃ R : A ⋙ Functor.Fiber.fiberInclusion ⟶ w₀ ⋙ Functor.Fiber.fiberInclusion,
      ∀ x, (indexFunctor p).IsStronglyCocartesian (absorb (toModuleAlone d)) (R.app x) :=
    ⟨σ₂, hσ₂⟩
  obtain ⟨M, hM⟩ : ∃ M : A ⋙ Functor.Fiber.fiberInclusion ⟶
      (mapHo S ⋙ w₀) ⋙ Functor.Fiber.fiberInclusion, ∀ x, (indexFunctor p).IsStronglyCocartesian
        (absorb (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n)) (M.app x) := by
    have e : mapHo S ⋙ w₀ = mapHo ((S ≫ underlyingPullback f) ≫ P) ⋙
        fibreToFiber p _ := by
      rw [Category.assoc, InfinityCat.SegalFibration.mapHo_comp S]
      rfl
    exact e ▸ ⟨σ₃, hσ₃⟩
  have hid {P Q : FactorisationOperad.{u + 1}} (f : labelled P n ⟶ labelled Q n)
      (hf : Hom.label f = id) : absorb f ≫ toModuleAlone (labelled (withModule Q n) n) =
        toModuleAlone (labelled (withModule P n) n) := by
    refine (absorb_comp_toModuleAlone f).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact Hom.ext (X := labelled ⟨FinPtd.of 0, Fin.elim0⟩ n) (Y := labelled _ n)
      (LanglandsTheory.hom_moduleObject_ext rfl (fun a => Fin.elim0 a) hf fun a => Fin.elim0 a) hf
  exact ⟨wordProducts (w := w₀) (S := mapHo S) (v := w₀.obj (HomotopyCategory.mk V)) (M := M) ht
    (t' := toModuleAlone (labelled (withModule (withModule _ n) n) n)) ⟨_, rfl⟩ rfl
    (absorb_comp_actOn (toModuleAlone d)).symm (hid (toModuleAlone d) rfl)
    (absorb_comp_actOn (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n))
    (hid (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) rfl) hL hR' hM, rfl⟩

/-- **The word of a tensor product** of sheaves is the product of their words. -/
theorem nonempty_wordProduct
    {P : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ n) n))}
    (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W n ≫ (fibre _ _).ι)
    (ht : ForgetsColours n (toModuleAlone
      (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ n) n)))
    {A B C : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌}
    (h : sheafClass A = sheafClass B * sheafClass C) :
    let w := (mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ n) ht
    Nonempty (WordProduct (w.obj (hoObj A)) (w.obj (hoObj B)) (w.obj (hoObj C))) := by
  intro w
  have := quasicategory_dgAlgebra k
  obtain ⟨T, hT⟩ := Operators.exists_tensorProduct
    (qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) (spreadPrestack X W (Labels.{u} n)))
  have H := exists_wordProducts_pullback (𝟙 _) hT hP ht B
  rw [underlyingPullback_id, Category.id_comp] at H
  obtain ⟨Q, hQ⟩ := H
  have e : sheafClass (T.app (op ⦋0⦌) (C, B)) = sheafClass C * sheafClass B := by
    obtain ⟨i⟩ := nonempty_tensor_objColour_iso (C := qcohMonoidal _ _) hT (fst _ _) (snd _ _)
      ((C, B) : ((QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) ⊗
        (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1})) _⦋0⦌)
    rw [lift_fst_snd, Category.id_comp] at i
    exact sheafClass_eq_mul_iff.2 ⟨i.symm⟩
  have hB : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}).map
      ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op B = B := by
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨i⟩ := sheafClass_eq_iff.1 (e.trans ((mul_comm _ _).trans h.symm))
  exact ⟨(Q.product (hoObj C)).ofIso (w.mapIso (eqToIso ((congrArg (·.obj (hoObj C)) hQ).trans
    (congrArg (fun b => hoObj (T.app (op ⦋0⦌) (C, b))) hB)) ≪≫ i))⟩

end SatakeTheory

end
