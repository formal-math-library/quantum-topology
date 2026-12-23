import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedCompact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.KilledColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.PowerLifts

/-!
# Lifts of internal homomorphisms from framed sheaves of colours

Let `B` be the classifying stack of a connected reductive group and `x` a point of a complete curve.
Compact sheaves on the tuples of points with a `B`-bundle near them give framed sheaves.  Let there
be couniversal arrows over pairs of tuples for such a sheaf.  Then internal homomorphisms from the
framed sheaf lift for the maps from products of pushforwards from tuples with tensor powers.  For an
exterior power of a sheaf with one entry these are the internal homomorphisms from the tensor power,
and the permutations of its factors lift as well.

## Main results

* `SatakeTheory.CoarseFunctor.FramedConvolution.exists_tuplePush_generators`: pushforwards from tuples
  that detect zero.
* `SatakeTheory.CoarseFunctor.exists_productsLift`: the lifts for the framed sheaf of a colour.
* `SatakeTheory.CoarseFunctor.exists_powerProductsLift`: the lifts for tensor powers.
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat Limits LanglandsTheory LanglandsSpectral
  LanglandsSpectral.RankOne LanglandsStatement TensorPullback
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open BraidRep (tensorPow)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open FramedFamily

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] [SSet.Quasicategory (DGAlgebra k)]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {x : (algebraPoints X).sections} {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H) {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B))

include hH hη hL

namespace FramedConvolution

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  hasCoproductsColours isTriangulated_pullbackColourMap isTriangulatedColours
  Tori.preservesCoproducts_pullbackColourMap commShiftToColours isTriangulated_toColours

/-- **Pushforwards of compact sheaves from tuples** detect zero. -/
theorem exists_tuplePush_generators {E : Prestack k} {e : E ⟶ B}
    {he : SSet.leftFibrations (Prestack.Hom.points e)} (hea : IsAffineMorphism (Hom.points e))
    (hm : IsCoCartesianFamily (moduleFamilyProj k)) : ∃ (κ : Type u) (n : κ → ℕ)
      (a : ∀ i, ColoursQCoh hm
        ((framedSpreads x e he).obj (tuples x (ULift.{u} (Fin (n i + 1)))))),
      (∀ i, factorsFiniteSums.{u} _ (tuplePush (a i))) ∧
        ∀ Y, (∀ i (m : ℤ) (f : (tuplePush (a i))⟦m⟧ ⟶ Y), f = 0) → IsZero Y := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh ((framedSpreads x e he).obj (all x))) (isCocomplete_qcoh _)
  let A (n : ULift.{u} ℕ) := tuples x (ULift.{u} (Fin (n.down + 1)))
  have hF {A B : FramedFamily x} (f : A ⟶ B) (J : Type u) :
      PreservesColimitsOfShape (Discrete J) ((framedPullbacks hm e he).map f) :=
    Tori.preservesCoproducts_pullbackColourMap ((framedSpreads x e he).map f) J
  choose _ ι G hG hdet using fun n : ULift.{u} ℕ =>
    (generatesAlong_framedTuples x (ULift.{u} (Fin (n.down + 1))) hη hH hL e he
      hea).hasCompactGenerators (hasCompactGenerators_index (hm := hm) x _)
  let R (n) := toColours hm _ ⋙ pullbackColourMap hm ((framedSpreads x e he).map (toAll (A n)))
  have adj (n) : pushFunctor (F := framedPullbacks hm e he) (d := toAll (A n))
      (E' := toColours hm _) hasPush_tuples ⊣ R n := pushAdjunction (F := framedPullbacks hm e he) _
  refine ⟨Σ n, ι n, fun i => i.1.down, fun i => G i.1 i.2, fun i =>
    Triangulated.factorsFiniteSums_obj (adj i.1) (hG i.1 i.2), fun Y hY =>
      isZero_of_conservative adj (fun M hM => ?_) hdet fun n i => hY ⟨n, i⟩⟩
  exact IsZero.of_full_of_faithful_of_isZero (toColours hm _) M
    (isZero_of_framedTuples x e he hM)

end FramedConvolution

open FramedConvolution

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable [Algebra.FiniteType k H] {𝒞 : Type*} [Category* 𝒞]
  {N : 𝒞 ⥤ StableHomotopy (isStableCategory_qcoh (ranSpread X B))} {Q : Type u} [Finite Q]
  [Nonempty Q] {C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B Q))} {L R : 𝒞 ⥤ 𝒞}
  (adj : L ⊣ R) {θ : TupleArrows (isCoCartesianFamily_moduleFamilyProj k) B
    (fun n : ℕ => Option (ULift.{u} (Fin (n + 1))))
      (N ⋙ toColours _ _ ⋙ (colourPullbacks _).map (allSpreadIso X B).hom)
        (((colourPullbacks _).map (tuplesSpreadIso X B Q).hom).obj ((toColours _ _).obj C)) R}
  (hθ : θ.IsSymmetric) {κ ι : Type*}
  {P : κ → StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))} {n : κ → ℕ}
  {a : ∀ i, ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    ((framedBundles x η).obj (tuples x (ULift.{u} (Fin (n i + 1)))))}
  (eP : ∀ i, P i ≅ tuplePush (a i))
  {A : ι → StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (all x)))}
  {c : ι → ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    ((framedBundles x η).obj (tuples x (ULift.{u} (Fin 1))))}
  (eA : ∀ i, A i ≅ tuplePush (c i))

include adj hθ eP eA

/-- **Internal homomorphisms from the framed sheaf of a colour lift** for products. -/
theorem exists_productsLift (hC : factorsFiniteSums.{u} _ C) : ∃ T : HomLift
    (fun j : κ × ℕ × ι => P j.1 ⊗ tensorPow (A j.2.2) j.2.1) (N ⋙ hoPull (framedToRan x η))
    ((framedColours _ (pointSlice.leftFibrations_points B
      (η.left.app _ (trivialTorsor k H))) Q).obj C), T.right = R ∧
        ∀ j σ, T.NaturalAlong j (P j.1 ◁ (permPow (A j.2.2) j.2.1 σ).hom) := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let hB := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  let i := Functor.isoWhiskerLeft N
    (toColoursPullComp hm (forgetAll x _ hB) (allSpreadIso X B).hom)
  let j := (toColoursPullComp hm (forgetPoint x _ hB (.tuples X Q))
    (tuplesSpreadIso X B Q).hom).app C
  have hC' := HasCocontinuousPush.factorsFiniteSums_toColours (hm := hm)
    ((hasCocontinuousPush_forgetPoint_tuples x Q hη hH hL _ hB
      (isAffineMorphism_trivialTorsor hη).1).comp (.of_iso (tuplesSpreadIso X B Q))) hC
  have := j.isIso_hom
  exact ⟨tupleProducts eP eA (colourLift hH hη hL θ hC' j.hom adj i), rfl,
    naturalAlong_tupleProducts eP eA fun n a φ f => naturalAlong_colourLift hθ φ f⟩

/-- **Internal homomorphisms from the tensor powers of the framed sheaf of a colour lift** for
products, with the permutations of the factors. -/
theorem exists_powerProductsLift
    (hθ' : ∀ (s : Equiv.Perm Q) f F, ∃ ρ, θ.IsCompatibleWith θ s (F := F) f ρ)
    {O : StableHomotopy (isStableCategory_qcoh (spreadPrestack X B (Labels.{u} 0)))}
    (hO : factorsFiniteSums.{u} _ O) {m : ℕ} (φ : Fin m ≃ Q)
    (u : (tensorTuple fun j => ((colourPullbacks (isCoCartesianFamily_moduleFamilyProj k)).map
      ((spreads X B).map (SubsetFamily.relabel fun _ : Labels.{u} 0 => φ j))).obj
        (((colourPullbacks _).map (tuplesSpreadIso X B _).hom).obj ((toColours _ _).obj O))) ≅
      ((colourPullbacks _).map (tuplesSpreadIso X B Q).hom).obj ((toColours _ _).obj C)) :
    ∃ T : HomLift (fun j : κ × ℕ × ι => P j.1 ⊗ tensorPow (A j.2.2) j.2.1)
      (N ⋙ hoPull (framedToRan x η)) (tensorPow ((framedColours _
        (pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H)))
          (Labels.{u} 0)).obj O) m), T.left = L ∧ T.LiftsPerm ∧
            ∀ j σ, T.NaturalAlong j (P j.1 ◁ (permPow (A j.2.2) j.2.1 σ).hom) := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let hB := pointSlice.leftFibrations_points B (η.left.app _ (trivialTorsor k H))
  let i : (N ⋙ hoPull (framedToRan x η)) ⋙ toColours hm _ ≅
      (N ⋙ toColours hm _ ⋙ (colourPullbacks hm).map (allSpreadIso X B).hom) ⋙
        (colourPullbacks hm).map (forgetAll x _ hB) :=
    Functor.isoWhiskerLeft N (toColoursPullComp hm (forgetAll x _ hB) (allSpreadIso X B).hom)
  let j := (toColoursPullComp hm (forgetPoint x _ hB (.tuples X (Labels.{u} 0)))
    (tuplesSpreadIso X B (Labels.{u} 0)).hom).app O
  have hO' := HasCocontinuousPush.factorsFiniteSums_toColours (hm := hm)
    ((hasCocontinuousPush_forgetPoint_tuples x (Labels.{u} 0) hη hH hL _ hB
      (isAffineMorphism_trivialTorsor hη).1).comp (.of_iso (tuplesSpreadIso X B _))) hO
  have := j.isIso_hom
  let _ : Unique (Labels.{u} 0) := inferInstanceAs (Unique (ULift.{u} (Fin 1)))
  obtain ⟨T, hT, hT', h⟩ := exists_powerLift hH hη hL i adj hθ hθ' hO' j.hom φ u
  exact ⟨tupleProducts eP eA T, hT, hT'.extend _ fun l X g => by simp [Retract.ofIso],
    naturalAlong_tupleProducts eP eA fun n a φ f => h n a φ f⟩

end SatakeTheory.CoarseFunctor

end
