import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorColours
import Canon.Lemmas.MainEquivalence.Exponential.Proofs.TensorTwist
import Canon.Lemmas.MainEquivalence.Kernels.Products
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.MainEquivalence.LineImages.HasDirectImage
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.ChartImages
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ChainSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts

/-!
# Pairings with the exponential of a function on a part

Let a crystal `W` be the exponential of a function on a part of a prestack, extended by zero.  The
pairing of crystals with `W`, with parameters, is the direct image along the part of their twists by
the function.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_iso_tensorLeft`: the pairing.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_comp_chartComplex_iso`: its values at points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsTheory LanglandsSpectral
  LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.CoarseFunctor.Joint
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

/-- A monoidal functor takes products with an object to products. -/
def tensorRightComp {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D]
    [MonoidalCategory D] [BraidedCategory D] {F : C ⥤ D} [F.Monoidal] {I : C ⥤ C} (a : I ⋙ F ≅ F)
    {K : C} {L : D} (c : F.obj K ≅ L) : (I ⋙ tensorRight K) ⋙ F ≅ F ⋙ tensorLeft L :=
  Functor.isoWhiskerLeft I (Functor.Monoidal.commTensorRight F K).symm ≪≫
    Functor.isoWhiskerRight a (tensorRight (F.obj K)) ≪≫
      Functor.isoWhiskerLeft F ((BraidedCategory.tensorLeftIsoTensorRight _).symm ≪≫
        (curriedTensor _).mapIso c)

/-- If a functor is a composite `F ⋙ N ⋙ T` on other models of the categories, and each of the three
has a counterpart, then it is the composite of the counterparts. -/
def underlyingCompIso {A A' B B' C C' : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* B'] [Category* C] [Category* C'] {a : A ⥤ A'} {b : B ⥤ B'} {c : C ⥤ C'} [c.Full]
    [c.Faithful] {Φ : A ⥤ C} {Ψ : A' ⥤ C'} (j : Φ ⋙ c ≅ a ⋙ Ψ) {F : A' ⥤ B'} {N : B' ⥤ B'}
    {T : B' ⥤ C'} (i : Ψ ≅ F ⋙ N ⋙ T) {F' : A ⥤ B} (f : F' ⋙ b ≅ a ⋙ F) {N' : B ⥤ B}
    (n : b ⋙ N ≅ N' ⋙ b) {T' : B ⥤ C} (t : b ⋙ T ≅ T' ⋙ c) : Φ ≅ F' ⋙ N' ⋙ T' :=
  Functor.fullyFaithfulCancelRight c (j ≪≫ Functor.isoWhiskerLeft a i ≪≫
    Functor.isoWhiskerRight f.symm (N ⋙ T) ≪≫
    Functor.isoWhiskerLeft F' (Functor.isoWhiskerRight n T ≪≫ Functor.isoWhiskerLeft N' t))

/-- A composite of functors, read off at functors `b` and `c` to other categories. -/
def compReadIso {A B C X Y : Type*} [Category* A] [Category* B] [Category* C] [Category* X]
    [Category* Y] {Φ : A ⥤ C} {F : A ⥤ B} {N : B ⥤ B} {T : B ⥤ C} (q : Φ ≅ F ⋙ N ⋙ T) {b : B ⥤ X}
    {E : X ⥤ X} (n : N ⋙ b ≅ b ⋙ E) {c : C ⥤ Y} {D : X ⥤ Y} {D' : Y ⥤ Y}
    (t : T ⋙ c ≅ b ⋙ D ⋙ D') : Φ ⋙ c ≅ F ⋙ (b ⋙ E ⋙ D) ⋙ D' :=
  Functor.isoWhiskerRight q c ≪≫ Functor.isoWhiskerLeft (F ⋙ N) t ≪≫
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight n (D ⋙ D'))

variable {k : Type u} [Field k] [CharZero k]

/-- Exponentials of functions on products with a prestack. -/
theorem nonempty_colourPullback_timesMap_iso
    {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {P O : ClassicalPrestack k}
    {o : O.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {χ : O.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory} {W : sheafColours P.deRham}
    (j : (colourPullback (deRhamMap o)).obj W ≅ lineColour χ e) (Z : ClassicalPrestack k) :
    Nonempty ((colourPullback (deRhamMap (timesMap o Z))).obj
      ((colourPullback (deRhamMap (prodFst P Z))).obj W) ≅
        lineColour ((prodFst O Z).comp χ) e) := by
  obtain ⟨a, -, -⟩ := exists_colourPullback_square (deRhamMap_timesMap o Z)
  have w : deRhamMap (prodFst O Z) ≫ deRhamMap χ = deRhamMap ((prodFst O Z).comp χ) :=
    deRhamMap_comp_eq _ _
  let b : (colourPullback (deRhamMap (prodFst O Z))).obj (lineColour χ e) ≅
      lineColour ((prodFst O Z).comp χ) e := (colourPullbackIso w).app _
  exact ⟨a.app W ≪≫ (colourPullback (deRhamMap (prodFst O Z))).mapIso j ≪≫ b⟩

namespace HasKernel

variable {e : (Prestack.QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
  {P O Z : ClassicalPrestack k} {o : O.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {χ : O.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory} {W : sheafColours P.deRham}
  (hW : Nonempty ((colourPullback (deRhamMap o)).obj W ≅ lineColour χ e))
  (hW₀ : zeroColours (Kashiwara.avoiding _ {Q | ∃ z, Nonempty (o.obj z ⟶ Q)}) W)
  {Ψ : sheafColours (P.prod Z).deRham ⥤ sheafColours Z.deRham}
  (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd P Z))
    ((colourPullback (deRhamMap (prodFst P Z))).obj W) Ψ)
  {T : sheafColours (O.prod Z).deRham ⥤ sheafColours Z.deRham}
  (hT : (zeroColours (Kashiwara.avoiding (P.prod Z)
    {Q | ∃ z, Nonempty (o.obj z ⟶ Q.fst)})).HasDirectImage
      (colourPullback (deRhamMap (timesMap o Z))) (colourPullback (deRhamMap (prodSnd P Z))) T)

include hW hW₀ hΨ hT

/-- **The pairing with the exponential of a function on a part** is the direct image along the part
of the products with the exponential. -/
theorem nonempty_iso_tensorLeft : Nonempty (Ψ ≅ colourPullback (deRhamMap (timesMap o Z)) ⋙
    tensorLeft (lineColour ((prodFst O Z).comp χ) e) ⋙ T) := by
  obtain ⟨η, hη⟩ := hΨ
  have hK : zeroColours (Kashiwara.avoiding (P.prod Z) {Q | ∃ z, Nonempty (o.obj z ⟶ Q.fst)})
      ((colourPullback (deRhamMap (prodFst P Z))).obj W) :=
    zeroColours.pullback (prodFst P Z) (S := {Q | ∃ z, Nonempty (o.obj z ⟶ Q)})
      (fun f ⟨z, ⟨g⟩⟩ => ⟨z, ⟨g ≫ f⟩⟩) hW₀
  obtain ⟨i⟩ := hT.nonempty_iso (fun F => zeroColours_tensor_right mem_avoiding_of_hom hK _) hη
  obtain ⟨j⟩ := hW
  obtain ⟨c⟩ := nonempty_colourPullback_timesMap_iso j Z
  let l := tensorRightComp (colourPullbackIso (Category.comp_id _)) c
  exact ⟨i ≪≫ Functor.isoWhiskerRight l T⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (he : IsExponentialCrystal e) {v : (O.prod Z).obj} {z : Z.obj} [Algebra.Smooth k (Z.p.obj z)]
  [hv : Algebra.Smooth k ((O.prod Z).p.obj v)]
  {φ : Z.p.obj z →ₐ[k] (O.prod Z).p.obj v} {d : ℤ} (hd : IsDirectImageAt T z v φ d)
  {Φ : StableHomotopy (isStableCategory_qcoh (P.prod Z).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh Z.deRham)}
  (hΦ : Nonempty (Φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ))

include he hd hΦ

/-- **The pairing with the exponential of a function on a part** at a smooth point is the
coefficient along the part. -/
theorem nonempty_comp_chartComplex_iso : Nonempty (Φ ⋙ chartComplex z ≅
    hoPull (deRhamMap (timesMap o Z)) ⋙
      coefficient v φ (lineValue ((prodFst O Z).comp χ) v) ⋙ shiftFunctor _ d) := by
  obtain ⟨i⟩ := nonempty_iso_tensorLeft hW hW₀ hΨ hT
  obtain ⟨j⟩ := hΦ
  let χ' := (prodFst O Z).comp χ
  let F := deRhamMap (timesMap o Z)
  obtain ⟨N, ⟨n⟩⟩ := exists_iso_comp_toSheafColours (tensorLeft (lineColour χ' e))
  obtain ⟨G, ⟨g⟩⟩ := exists_iso_comp_toSheafColours T
  obtain ⟨t⟩ := nonempty_tensorTwist_iso he χ' v n.symm
  obtain ⟨l⟩ := hd.nonempty_iso g
  let c : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  exact ⟨compReadIso (underlyingCompIso (c := c) j i (toSheafColoursIso F) n g) t l⟩

end HasKernel

end SatakeTheory.MainEquivalence

end
