import Canon.Lemmas.CategoryTheory.Monoidal.CouniversalMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PushLifts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.TupleLifts

/-!
# Lifts of internal homomorphisms on framed bundles

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Couniversal arrows over pairs of tuples give such arrows on framed bundles near `x` and the entries.
They stay compatible with permutations of the entries and with maps of the given sheaf.  Therefore
internal homomorphisms from the pushforward of a framed sheaf lift for maps from all pushforwards
from tuples.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.isNaturalAlong_framedArrows`,
  `SatakeTheory.CoarseFunctor.isCompatible_framedArrows`: permutations of the entries.
* `SatakeTheory.CoarseFunctor.isMap_framedArrows`: maps of the given sheaf.
* `SatakeTheory.CoarseFunctor.framedLift`: the lifts.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits InfinityCat DerivedGeometry LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory CartesianMonoidalCategory TensorPullback
  LanglandsStatement
open DerivedGeometry.Prestack (algebraPoints isStableCategory_qcoh IsPerfectArtinStack)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

section Squares

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : (algebraPoints X).sections} {W E : Prestack k} (e : E ⟶ W)
  (he : SSet.leftFibrations (Prestack.Hom.points e)) {J Q : Type u}
  [Finite J] [Nonempty J] [Finite Q] [Nonempty Q] {V : FramedFamily x}
  {t : V ⟶ tuples x Q} {t₁ : V ⟶ tuples x J}

theorem consPoint_relabel (r : J → J) : consPoint x J ≫ SubsetFamily.relabel (Option.map r) =
    (relabel x r).hom ≫ consPoint x J := by
  refine SubsetFamily.Hom.ext ?_
  ext R n
  funext i
  cases i <;> rfl

theorem forgetTo_consPoint_relabel (r : J → J) : forgetTo e he (consPoint x J) ≫
    (spreads X W).map (SubsetFamily.relabel (Option.map r)) =
      (framedSpreads x e he).map (relabel x r) ≫ forgetTo e he (consPoint x J) := by
  rw [forgetTo_map, map_forgetTo, consPoint_relabel]

theorem forgetTo_unionMap_relabel {r : J → J} {s : Q → Q} {v : V ⟶ V}
    (h : v ≫ t = t ≫ relabel x s) (h₁ : v ≫ t₁ = t₁ ≫ relabel x r) :
    forgetTo e he (unionMap t t₁ (consPoint x J)) ≫
        (spreads X W).map (SubsetFamily.relabelPair (Option.map r) s) =
      (framedSpreads x e he).map v ≫ forgetTo e he (unionMap t t₁ (consPoint x J)) :=
  (map_forgetTo_unionMap e he h h₁ (n := SubsetFamily.relabel s)
    (n₁ := SubsetFamily.relabel (Option.map r)) (u := SubsetFamily.relabelPair (Option.map r) s)
      rfl rfl rfl (consPoint_relabel r).symm).symm

theorem forgetTo_unionMap_relabel_id {s : Q → Q} {v : V ⟶ V}
    (h : v ≫ t = t ≫ relabel x s) (h₁ : v ≫ t₁ = t₁ ≫ 𝟙 _) :
    forgetTo e he (unionMap t t₁ (consPoint x J)) ≫
        (spreads X W).map (SubsetFamily.relabelPair id s) =
      (framedSpreads x e he).map v ≫ forgetTo e he (unionMap t t₁ (consPoint x J)) := by
  have h := forgetTo_unionMap_relabel e he (r := id) h h₁
  rwa [Option.map_id] at h

end Squares

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {x : (algebraPoints X).sections}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {hH : HopfAlgebra.IsReductive k H} {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} {hη : IsClassifyingStack k H η}
  {hL : IsPerfectArtinStack (localSystems X B)} {Q : Type u} [Finite Q] [Nonempty Q] {κ : Type*}
  {J : κ → Type u} [∀ j, Finite (J j)] [∀ j, Nonempty (J j)] {𝒞 : Type*} [Category* 𝒞]
  {M : 𝒞 ⥤ ColoursQCoh hm ((spreads X B).obj (.ofKind ⊤))}
  {M' : 𝒞 ⥤ ColoursQCoh hm ((framedBundles x η).obj (all x))}
  {i : M' ≅ M ⋙ (colourPullbacks hm).map (forgetAll x _ _)}
  {C C' : ColoursQCoh hm ((spreads X B).obj (.tuples X Q))} {R R' : 𝒞 ⥤ 𝒞}
  {θ : TupleArrows hm B (fun j => Option (J j)) M C R}
  {θ' : TupleArrows hm B (fun j => Option (J j)) M C' R'}
  {V : κ → FramedFamily x} {t : ∀ j, V j ⟶ tuples x Q} {t₁ : ∀ j, V j ⟶ tuples x (J j)}
  {hV : ∀ j, IsLimit (BinaryFan.mk (t j) (t₁ j))}
  {c c' : ColoursQCoh hm ((framedBundles x η).obj (tuples x Q))} {hc : factorsFiniteSums.{u} _ c}
  {hc' : factorsFiniteSums.{u} _ c'}
  {κ₁ : c ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).obj C} [IsIso κ₁]
  {κ₁' : c' ⟶ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).obj C'} [IsIso κ₁']

/-- Permutations of the further tuple. -/
theorem isNaturalAlong_framedArrows (hθ : θ.IsSymmetric) {j : κ} (r : Equiv.Perm (J j))
    {v : V j ⟶ V j} (ht ht₁ hr hv) : CouniversalArrows.IsNaturalAlong
      (framedArrows hH hη hL i θ hV hc κ₁) (r := relabel x r) (s := v) ht ht₁ hr hv :=
  CouniversalArrows.IsNaturalAlong.pull (G := framedBundles x η) θ (hθ j r.optionCongr)
    ht ht₁ hr hv (forgetTo_consPoint_relabel _ _ r) (forgetTo_unionMap_relabel _ _ (s := id) ht ht₁)

/-- Permutations of the tuple of the sheaf. -/
theorem isCompatible_framedArrows {s : Equiv.Perm Q}
    {f : C ⟶ ((colourPullbacks hm).map ((spreads X B).map (SubsetFamily.relabel s))).obj C'} {F : 𝒞}
    {ρ : R'.obj F ⟶ R.obj F} (hθ : θ.IsCompatibleWith θ' s f ρ)
    {f' : c ⟶ ((framedPullbacks hm _ _).map (relabel x s)).obj c'}
    {w : (framedBundles x η).obj (tuples x Q) ⟶ (spreads X B).obj (.tuples X Q)}
    (hw : forgetPoint x _ _ (.tuples X Q) ≫ (spreads X B).map (SubsetFamily.relabel s) = w)
    (hw' : (framedBundles x η).map (relabel x s) ≫ forgetPoint x _ _ (.tuples X Q) = w)
    (hf : f' ≫ ((colourPullbacks hm).map ((framedBundles x η).map (relabel x s))).map κ₁' ≫
      ((colourPullbacks hm).comp hw').hom.app C' =
        κ₁ ≫ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).map f ≫
          ((colourPullbacks hm).comp hw).hom.app C') {v : ∀ j, V j ⟶ V j} (ht ht₁ hv) :
    CouniversalArrows.IsCompatible (framedArrows hH hη hL i θ hV hc κ₁)
      (framedArrows hH hη hL i θ' hV hc' κ₁') (r := relabel x s) f' (s := v) ht ht₁ hv ρ :=
  CouniversalArrows.IsCompatible.pull (G := framedBundles x η) θ hθ ht ht₁ hv hw hw'
    (fun j => forgetTo_unionMap_relabel_id _ _ (ht j) (ht₁ j)) hf

/-- Maps of the sheaf near the tuple. -/
theorem isMap_framedArrows {f : C ⟶ C'} {F : 𝒞} {ρ : R'.obj F ⟶ R.obj F}
    (hθ : CouniversalArrows.IsMap θ θ' f ρ) {φ : c ⟶ c'}
    (hφ : φ ≫ κ₁' = κ₁ ≫ ((colourPullbacks hm).map (forgetPoint x _ _ (.tuples X Q))).map f) :
    CouniversalArrows.IsMap (framedArrows hH hη hL i θ hV hc κ₁)
      (framedArrows hH hη hL i θ' hV hc' κ₁') φ ρ :=
  CouniversalArrows.IsMap.pull (G := framedBundles x η) hθ hφ

variable {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  {L : 𝒞 ⥤ 𝒞} (adj : L ⊣ R) (Θ : CouniversalArrows (framedPullbacks hm _ _)
    (fun j => fst (tuples x Q) (tuples x (J j))) (fun j => snd (tuples x Q) (tuples x (J j)))
    (fun j => toAll (tuples x (J j))) (fun j => toAll (tuples x Q ⊗ tuples x (J j)))
    (N ⋙ toColours hm _) c R)

/-- **Internal homomorphisms from the pushforward of a framed sheaf lift.** -/
def framedLift : HomLift (fun i : Σ j, ColoursQCoh hm ((framedBundles x η).obj (tuples x (J j))) =>
    FramedConvolution.tuplePush i.2) N (FramedConvolution.tuplePush c) :=
  (FramedConvolution.hasPush_tuples c).homLift (F := framedPullbacks hm _ _)
    (fun _ => FramedConvolution.hasPush_tuples)
    (fun _ => tensorProductIsBinaryProduct _ _) (fun _ => rfl) adj Θ

variable (hH hη hL i θ hc κ₁) in
/-- The lifts from couniversal arrows over pairs of tuples. -/
def colourLift (i : N ⋙ toColours hm _ ≅ M ⋙ (colourPullbacks hm).map (forgetAll x _ _)) :
    HomLift (fun i : Σ j, ColoursQCoh hm ((framedBundles x η).obj (tuples x (J j))) =>
      FramedConvolution.tuplePush i.2) N (FramedConvolution.tuplePush c) :=
  framedLift adj (framedArrows hH hη hL i θ (fun _ => tensorProductIsBinaryProduct _ _) hc κ₁)

end SatakeTheory.CoarseFunctor

end
