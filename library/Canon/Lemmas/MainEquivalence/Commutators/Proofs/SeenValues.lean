import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinedValues
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SemisimpleClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PointClassExistence
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.BaseLinearActions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CanonicalArrows
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.OpenPoints

/-!
# Maps of Hecke colours that act as zero over an open part of the curve

The action of Hecke colours is linear over crystals on the curve.  So a map of Hecke colours with
one label that acts on a half-twisted crystal as zero over an open part of the curve acts as zero
with all coefficients that are seen over this part.  If a sheaf is joined before the map, it is
enough that maps from the given crystal do not see, over this part, how the map acts on other
crystals.

## Main results

* `SatakeTheory.MainEquivalence.hoHeckeValue_eq_zero_of_isSeenOver`: maps that are zero over a part.
* `SatakeTheory.MainEquivalence.actsAsZero_of_isSeenOver`: maps with a sheaf joined before them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry Opposite
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre LanglandsTheory CartesianMonoidalCategory
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal (ε)

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours quasicategory_dgAlgebra

/-- A composite is zero if a fully faithful functor takes its second factor, up to isomorphisms, to
a map that kills the first one. -/
theorem comp_eq_zero_of_map_comp {C D : Type*} [Category* C] [Category* D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] {F : C ⥤ D} [F.Full] [F.Faithful]
    {a b c : C} {w : D} {r : a ⟶ b} {f : b ⟶ c} {j : F.obj b ⟶ F.obj b} {d : F.obj c ≅ w}
    {m : F.obj b ⟶ w} (hd : F.map f ≫ d.hom = j ≫ m) (h : (F.map r ≫ j) ≫ m = 0) : r ≫ f = 0 :=
  F.map_injective ((cancel_mono d.hom).1 (by
    rw [F.map_comp, Category.assoc, hd, ← Category.assoc, h, F.map_zero, Limits.zero_comp]))

/-- Two functors take a map to zero if they do so with its first factors, after isomorphisms at the
source. -/
theorem map_map_eq_zero_of_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Limits.HasZeroMorphisms E] (F : C ⥤ D) (G : D ⥤ E) {a a' b c d : C} {w : E}
    (i : w ≅ G.obj (F.obj a')) (u : a' ≅ a) {f : a ⟶ d} {g : a ⟶ b} {r : b ⟶ c} {e : c ≅ d}
    (hf : f = g ≫ r ≫ e.hom)
    (h : (i.hom ≫ G.map (F.map (u.hom ≫ g))) ≫ G.map (F.map r) = 0) : G.map (F.map f) = 0 := by
  rw [← cancel_epi (i ≪≫ G.mapIso (F.mapIso u)).hom, Limits.comp_zero, hf]
  simpa using h =≫ G.map (F.map e.hom)

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} (hG : HopfAlgebra.IsReductive k H)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  {Z : CommAlgCat.{u} k} (z : (algSpec (.of k)).obj (op Z) ⟶ X)

include ha₀ in
/-- **Coefficients that are seen over an open part `Z` of the curve**: a map of Hecke colours with
one label that acts as zero over `Z` acts as zero with such coefficients. -/
theorem hoHeckeValue_eq_zero_of_isSeenOver [IsOpenImmersion z.left]
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
    {P : sheafColours (tuplesDeRham X (Labels.{u} 0))} {v : 𝟙_ _ ⟶ P}
    (hv : IsSeenOver z.left.opensRange ⟨0⟩ v)
    {U C K : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
    {A₀ A : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    (i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ A₀)
    (c : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ A)
    (b : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj K ≅
      A ⊗ (colourPullback (spreadProj X BG _)).obj P)
    {r : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C}
    {κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj K}
    (hκ : hoSatakeHom hG hS hΦ i b κ = hoSatakeHom hG hS hΦ i c r ≫
      (colourImage (spreadReading X BG) hΦ 0).map ((ρ_ A).inv ≫
        A ◁ (ε (colourPullback (spreadProj X BG _)) ≫
          (colourPullback (spreadProj X BG _)).map v)))
    {y : HoHalfTwisted L}
    (h : (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => z))).map
      ((tupleColours L 1).map (((hoHeckeValue hG a₀).map r).app y)) = 0) :
    ((hoHeckeValue hG a₀).map κ).app y = 0 := by
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  let m : A ⟶ A ⊗ (colourPullback (spreadProj X BG (Labels.{u} 0))).obj P :=
    (ρ_ A).inv ≫ A ◁ (ε (colourPullback (spreadProj X BG _)) ≫
      (colourPullback (spreadProj X BG _)).map v)
  obtain ⟨f, hf⟩ := (toSheafColours _).map_surjective (c.hom ≫ m ≫ b.inv)
  replace hf := (Iso.eq_comp_inv b).1 (hf.trans (Category.assoc _ _ _).symm)
  obtain ⟨j, d, hd⟩ := exists_hoHeckeValue_tensor_iso hG hS hI ha₀ c b hf y
  have hr : κ = r ≫ (hoSatake hG hS 0).map f := (hoSatakeHom hG hS hΦ i b).injective
    (hκ.trans (hoSatakeHom_comp_map hG hS hΦ i c b r hf).symm)
  obtain ⟨Z', a, e, sq, he⟩ := exists_isPullback_overTuples L z rfl
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))).quasicategory
  have := quasicategory_qcoh ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham
  have hE : (toSheafColours ((squareRootGerbe L).prod (pointsStack X
    (Labels.{u} 0))).deRham).IsEquivalence := Operators.isEquivalence_underlyingToColours _
  let Φ := (hoFunctor.map (halfTwistedProd L (pointsStack X (Labels.{u} 0))).ι).toFunctor
  obtain ⟨_, _⟩ : Φ.Full ∧ Φ.Faithful := OneLabel.full_faithful_fullSubcomplex_ι _
  let F : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) ⥤
    sheafColours (rootedTuples L 1).deRham := tupleColours L 1
  have : F.Full := @Functor.Full.comp _ _ _ _ _ _ Φ (toSheafColours _) ‹_› hE.full
  have : F.Faithful := @Functor.Faithful.comp _ _ _ _ _ _ Φ (toSheafColours _) ‹_› hE.faithful
  have h₁ : (colourPullback e).map (F.map (((hoHeckeValue hG a₀).map r).app y) ≫ j.hom) = 0 :=
    ((colourPullback e).map_comp _ _).trans ((congrArg (· ≫ _) (he h)).trans Limits.zero_comp)
  have h₂ := comp_eq_zero_of_map_comp (F := F) hd (hv sq h₁)
  rw [hr]
  exact (NatTrans.congr_app ((hoHeckeValue hG a₀).map_comp r _) y).trans h₂

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- Half-twisted crystals on bundles, over an affine scheme with a point of the curve. -/
theorem nonempty_overTuples_iso (y : HoHalfTwisted L) :
    Nonempty ((colourPullback (deRhamMap (rootOver L))).obj
        ((toSheafColours (squareRootGerbe L).deRham).obj ((ofHalfTwisted L).obj y)) ≅
      (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => z))).obj
        ((tupleColours L 1).obj ((hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))).obj y))) := by
  obtain ⟨i⟩ := nonempty_halfTwistedFst_iso L 1
  have e := (colourPullback_comp rfl).symm.trans (congrArg colourPullback
    (deRhamMap_comp_eq (overTuples L fun _ : Fin 1 => z) (fiberProductFst _ _)))
  exact ⟨(eqToIso e).symm.app _ ≪≫ (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 =>
    z))).mapIso (i.symm.app y)⟩

variable (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (Limits.pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))
  (hP : HasTuples (indexFunctor (representationFamily.proj X BG)))
  (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))
  {h' : AreJointlySurjective (id : Fin 1 → Fin 1) id} {y : HoHalfTwisted L}
  {C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {A B V : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  {a : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ A}
  {b : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C' ≅ B}
  {r : (hoSatake hG hS 0).obj C ⟶ (hoSatake hG hS 0).obj C'}
  (h : ∀ {t : heckeColours k H X 0 ⊗
        (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (_ : ModuleFibre.IsAction χ hχ (id : Fin 1 → Fin 1) (fst _ _)
      ((snd _ _ ≫ labelPullback L (id : Fin 1 → Fin 1)) ≫ crystalsToFibre hC 1)
        (t ≫ crystalsToFibre hC 1)) (N : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)))
    (f : (colourPullback (deRhamMap (rootOver L))).obj
        ((toSheafColours (squareRootGerbe L).deRham).obj ((ofHalfTwisted L).obj y)) ⟶
      (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => z))).obj
        ((tupleColours L 1).obj (((StableHomotopy.map₂
          (isStableCategory_fibre_automorphicFamily (X := X) hG _)
          (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwistedProd L _) t).obj
            ((hoSatake hG hS 0).obj C)).obj N))),
    f ≫ (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => z))).map
      ((tupleColours L 1).map (((StableHomotopy.map₂ _ _ _ t).map r).app N)) = 0)
  {f : (colourImage (spreadReading X BG) hΦ 0).obj (𝟙_ _) ⟶
    (colourImage (spreadReading X BG) hΦ 0).obj (V ⊗ A)}

include ha₀ hU h in
/-- **A map with a sheaf joined before it** acts on a crystal `y` as zero, over an affine scheme `Z`
with a point of the curve, if the maps from `y` do not see there how the map acts. -/
theorem map_hoHeckeValue_act_eq_zero
    {K : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
    {i : (toSheafColours _).obj (hoObj (structureSheaf (spreadPrestack X BG (Labels.{u} 0)))) ≅
      𝟙_ _} {c : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj K ≅ V ⊗ B}
    {κ : (hoSatake hG hS 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS 0).obj K}
    (hκ : hoSatakeHom hG hS hΦ i c κ =
      f ≫ (joinAction hΦ h' hP hQ).act V (hoSatakeHom hG hS hΦ a b r)) :
    (colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => z))).map
      ((tupleColours L 1).map (((hoHeckeValue hG a₀).map κ).app y)) = 0 := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨t, ht⟩ := exists_crystalAction hC hL hA (id : Fin 1 → Fin 1)
    (fst (heckeColours k H X 0) (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}))
    (snd _ _ ≫ labelPullback L (id : Fin 1 → Fin 1))
  obtain ⟨N, g, e, h₁⟩ := exists_hoHeckeValue_act_eq hG hS hΦ hP hQ ha₀ ht hκ y
  obtain ⟨u⟩ := nonempty_iso_structureSheaf hG hS hU ha₀
  obtain ⟨w⟩ := nonempty_overTuples_iso z y
  let F : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) ⥤
    sheafColours (rootedTuples L 1).deRham := tupleColours L 1
  exact map_map_eq_zero_of_comp F _ w (u.app y) h₁ (h ht N _)

include ha₀ hU h in
/-- **A map with a sheaf joined before it** acts on a crystal `y` as zero, with coefficients seen
over an open part `Z` of the curve, if the maps from `y` do not see over `Z` how the map acts. -/
theorem actsAsZero_of_isSeenOver [IsOpenImmersion z.left] (hI : IsIdentityOnTuples S)
    {P : sheafColours (tuplesDeRham X (Labels.{u} 0))} {v : 𝟙_ _ ⟶ P}
    (hv : IsSeenOver z.left.opensRange ⟨0⟩ v) :
    ActsAsZero hG hS hΦ a₀ y ((f ≫ (joinAction hΦ h' hP hQ).act V (hoSatakeHom hG hS hΦ a b r)) ≫
      (colourImage _ hΦ 0).map ((ρ_ _).inv ≫ _ ◁ (ε (colourPullback (spreadProj X BG _)) ≫
        (colourPullback (spreadProj X BG _)).map v))) := by
  intro K i j κ hκ
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  let c := (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).objObjPreimageIso (V ⊗ B)
  obtain ⟨κ₀, hκ₀⟩ := (hoSatakeHom hG hS hΦ i c).surjective
    (f ≫ (joinAction hΦ h' hP hQ).act V (hoSatakeHom hG hS hΦ a b r))
  exact hoHeckeValue_eq_zero_of_isSeenOver hG hΦ ha₀ z hS hI hv i c j
    (hκ.trans (congrArg (· ≫ _) hκ₀.symm))
      (map_hoHeckeValue_act_eq_zero hG hΦ ha₀ z hS hU hP hQ h hκ₀)

end SatakeTheory.MainEquivalence
