import Canon.Lemmas.MainEquivalence.Hecke.KilledMaps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PulledIntegral

/-!
# Hecke colours, and then a map that acts as zero

Let a map out of the Hecke colour of the structure sheaf act as zero on a compact half-twisted
crystal.  Convolve it with a Hecke colour that acts first, at other labels.  The result need not act
as zero, but it kills all maps from the compact crystal to the integral over the points: integrals
over the other points commute with the action at the first point, and the integral of a pullback is
a sum of shifts.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_structureSheaf`: structure sheaves act as pullbacks.
* `SatakeTheory.MainEquivalence.comp_map_heckeValue_eq_zero`: maps to integrals at one point.
* `SatakeTheory.MainEquivalence.comp_map_colourProduct_eq_zero`: a colour, and then a map that acts as
  zero.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels wholeObj)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H Hd : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing Hd] [HopfAlgebra k Hd]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))

include hU in
/-- **The Hecke colour of the structure sheaf acts as pullback.** -/
theorem nonempty_iso_structureSheaf {n : ℕ}
    {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a) :
    Nonempty (hoHalfTwistedFst L (pointsStack X (Labels.{u} n)) ≅
      (hoHeckeValue hG a).obj ((hoSatake hG hS n).obj
        (hoObj (structureSheaf (spreadPrestack X BG (Labels.{u} n)))))) := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hP := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  have := hP.quasicategory
  let c := (fromSpreadSheaves X BG n ≫ fibreMap S hS.choose _).app _ (structureSheaf _)
  have h := ha.isAction (lift (SSet.const c) (𝟙 _)) (lift_fst _ _) (lift_snd _ _)
  rw [Category.id_comp] at h
  have h' := Tori.isAction_structureSheaf hS hU hC hL hA
    (carries_halfTwistedFst hC hA (m := 0) (relabelModule _ Fin.elim0))
    (sheafClass_structureSheaf (spreadPrestack X BG (Labels.{u} n)))
  rw [SSet.const_comp] at h'
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L) (hD := hP)
    ((isEquivalence_crystalsToFibre (hχ := hχ) hC (n + 1)).cancel_right (h'.unique hC hL hA h))
  exact ⟨i ≪≫ eqToIso (StableHomotopy.map₂_obj a c).symm⟩

section Universal

variable {n r t : ℕ} {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)}
  {a : heckeColours k H X r ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} r))} (ha : IsHeckeValue hC a)
  {b : heckeColours k H X r ⊗ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} t))}
  (hb : IsAction χ hχ ψ (fst _ _) ((snd _ _ ≫ labelPullback L φ) ≫ crystalsToFibre hC (t + 1))
    (b ≫ crystalsToFibre hC (t + 1)))
  (α : StableHomotopy.map₂ (isStableCategory_fibre_automorphicFamily (X := X) hG
      (nerveEquiv.symm (wholeObj.{u} r))) (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwistedProd L _) b ⋙
        (Functor.whiskeringLeft _ _ _).obj (hoHalfTwistedFst L _) ≅
    hoHeckeValue hG a ⋙ (Functor.whiskeringRight _ _ _).obj (StableHomotopy.map
      (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwistedProd L _)
        (labelPullback L ψ)))

include hU ha hb in
/-- **Hecke colours of sheaves keep universal arrows** at other labels. -/
theorem isUniversalArrowTo_map_heckeValue (hI : IsIdentityOnTuples S)
    (hφψ : Function.Bijective (Sum.elim φ ψ))
    (C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} r))))
    {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n))} {F : HoHalfTwisted L}
    {ζ : N ⟶ (hoHalfTwistedFst L _).obj F} (hζ : (hoHalfTwistedFst L _).IsUniversalArrowTo ζ) :
    (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwistedProd L _) (labelPullback L ψ)).IsUniversalArrowTo
        (((StableHomotopy.map₂ _ _ _ b).obj ((hoSatake hG hS r).obj C)).map ζ ≫
          (α.hom.app ((hoSatake hG hS r).obj C)).app F) := by
  obtain ⟨C, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective C
  have hT := isStableCategory_halfTwisted L
  have hP (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  let c := (fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _).app _ C
  have hc {K : SSet.{u + 1}} : (SSet.const c : K ⟶ _) =
    SSet.const C ≫ fromSpreadSheaves X BG r ≫ fibreMap S hS.choose _ := (SSet.const_comp _ _).symm
  have h₁ := isAction_comp hb (lift (SSet.const c) (𝟙 _)) ((lift_fst _ _).trans hc)
    ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
  have h₂ := ha.isAction (lift (SSet.const c) (𝟙 _)) ((lift_fst _ _).trans hc) (lift_snd _ _)
  rw [Category.id_comp] at h₂
  have key {A : HoHalfTwistedProd L (pointsStack X (Labels.{u} n)) ⥤ _} {B : HoHalfTwisted L ⥤ _}
      (hA : A = StableHomotopy.map (hP n) (hP t) (lift (SSet.const c) (𝟙 _) ≫ b))
      (hB : B = StableHomotopy.map hT (hP r) (lift (SSet.const c) (𝟙 _) ≫ a))
      (β : hoHalfTwistedFst L _ ⋙ A ≅
        B ⋙ StableHomotopy.map (hP r) (hP t) (labelPullback L ψ)) :
      (StableHomotopy.map (hP r) (hP t) (labelPullback L ψ)).IsUniversalArrowTo
        (A.map ζ ≫ β.hom.app F) := by
    subst hA hB
    exact isUniversalArrowTo_map_action hS hG hI hU hφψ h₁ h₂ β hζ
  exact key (StableHomotopy.map₂_obj b c) (StableHomotopy.map₂_obj a c) (α.app _)

end Universal

variable {m : ℕ}
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  {y : HoHalfTwisted L} (hy : factorsFiniteSums.{u} (HoHalfTwisted L) y) {i : ℤ}

include hU ha₀ hy in
/-- **A map that acts as zero on a compact object** kills the maps from this object to integrals
over the point. -/
theorem comp_map_heckeValue_eq_zero {C : HoHeckeColours (X := X) hG 0}
    {κ : (hoSatake hG hS 0).obj (hoObj (structureSheaf _)) ⟶ C}
    (hκ : ((hoHeckeValue hG a₀).map κ).app y = 0)
    {J : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)) ⥤ HoHalfTwisted L}
    (adj : J ⊣ hoHalfTwistedFst L (pointsStack X (Labels.{u} 0))) {F : HoHalfTwisted L}
    (f : y⟦i⟧ ⟶ J.obj (((hoHeckeValue hG a₀).obj _).obj F)) :
    f ≫ J.map (((hoHeckeValue hG a₀).map κ).app F) = 0 := by
  obtain ⟨u⟩ := nonempty_iso_structureSheaf hG hS hU ha₀
  have := adj.isLeftAdjoint
  have : HasCoproducts.{u} (HoHalfTwisted L) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_halfTwisted L)
  have h := comp_app_eq_zero_of_integral hG adj
    (τ := Functor.whiskerRight (u.hom ≫ (hoHeckeValue hG a₀).map κ) J)
    (ObjectProperty.le_shift _ i _ hy) (fun n => ?_) (f ≫ J.map (u.inv.app F))
  · rwa [Functor.whiskerRight_app, Category.assoc, ← J.map_comp, NatTrans.comp_app,
      u.inv_hom_id_app_assoc] at h
  · rw [Functor.whiskerRight_app, NatTrans.comp_app,
      map_shift_eq_zero hG ha₀ (map_shift_eq_zero hG ha₀ hκ i) n, comp_zero, J.map_zero]

variable {a : heckeColours k H X (m + 1) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} (m + 1)))} (ha : IsHeckeValue hC a)
  (hI : IsIdentityOnTuples S) {V : (heckeColours k H X m) _⦋0⦌}
  {D : heckeColours k H X 0 ⟶ heckeColours k H X (m + 1)}

include hU hI ha₀ ha hy in
/-- **A colour, and then a map that acts as zero**: maps from a compact object to the integral are
killed. -/
theorem comp_map_colourProduct_eq_zero
    {C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
    {κ : (hoSatake hG hS 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS 0).obj C}
    (hκ : ((hoHeckeValue hG a₀).map κ).app y = 0)
    (hD : IsColourProduct Fin.succ (fun _ => 0) (SSet.const V) (𝟙 _) D)
    {J : HoHalfTwistedProd L (pointsStack X (Labels.{u} (m + 1))) ⥤ HoHalfTwisted L}
    (adjJ : J ⊣ hoHalfTwistedFst L (pointsStack X (Labels.{u} (m + 1))))
    {F : HoHalfTwisted L} (f : y⟦i⟧ ⟶ J.obj (((hoHeckeValue hG a).obj ((StableHomotopy.map _
      (isStableCategory_fibre_automorphicFamily hG _) D).obj _)).obj F)) :
    f ≫ J.map (((hoHeckeValue hG a).map ((StableHomotopy.map _
      (isStableCategory_fibre_automorphicFamily hG _) D).map κ)).app F) = 0 := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hK (n : ℕ) := isStableCategory_fibre_automorphicFamily (X := X) hG
    (nerveEquiv.symm (wholeObj.{u} n))
  have hT := isStableCategory_halfTwisted L
  have hP (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  let ψ : Fin (0 + 1) → Fin (m + 1 + 1) := fun _ => 0
  have hψ : Function.Bijective (Sum.elim (Fin.succ : Fin (m + 1) → _) ψ) :=
    ⟨(Fin.succ_injective _).sumElim (Function.injective_of_subsingleton (α := Fin 1) _)
      fun a _ => Fin.succ_ne_zero a,
        fun i => i.cases ⟨Sum.inr 0, rfl⟩ fun j => ⟨Sum.inl j, rfl⟩⟩
  obtain ⟨v, hv⟩ := exists_crystalAction hC hL hA id (SSet.const V) (halfTwistedFst L _)
  obtain ⟨b, hb⟩ := exists_crystalAction hC hL hA ψ (fst (heckeColours k H X 0) _)
    (snd _ (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ≫
      labelPullback L Fin.succ)
  obtain ⟨w⟩ := StableHomotopy.nonempty_map₂_iso (hA := hK 0) (hC := hT) (hD := hP (m + 1))
    (ha.whiskerRight_colourProduct hC hL hA hb hv hD)
  obtain ⟨α⟩ := StableHomotopy.nonempty_map₂_iso (hA := hK 0) (hC := hT) (hD := hP (m + 1))
    (ha₀.whiskerLeft_halfTwistedFst hC hL hA hb)
  let E := StableHomotopy.map₂ (hK 0) (hP m) (hP (m + 1)) b
  let w' : StableHomotopy.map (hK 0) (hK (m + 1)) D ⋙ hoHeckeValue hG a ≅
      E ⋙ (Functor.whiskeringLeft _ _ _).obj (StableHomotopy.map hT (hP m) v) :=
    eqToIso (StableHomotopy.map₂_whiskerRight (hA := hK (m + 1)) a D).symm ≪≫ w ≪≫
      eqToIso (StableHomotopy.map₂_whiskerLeft (hC := hP m) b v)
  let α' : E ⋙ (Functor.whiskeringLeft _ _ _).obj (hoHalfTwistedFst L _) ≅
      hoHeckeValue hG a₀ ⋙ (Functor.whiskeringRight _ _ _).obj
        (StableHomotopy.map (hP 0) (hP (m + 1)) (labelPullback L ψ)) :=
    eqToIso (StableHomotopy.map₂_whiskerLeft (hC := hP m) b (halfTwistedFst L _)).symm ≪≫ α ≪≫
      eqToIso (StableHomotopy.map₂_comp (hD := hP 0) a₀ (labelPullback L ψ))
  have i : hoHalfTwistedFst L (pointsStack X (Labels.{u} 0)) ⋙
      StableHomotopy.map (hP 0) (hP (m + 1)) (labelPullback L ψ) ≅ hoHalfTwistedFst L _ :=
    eqToIso ((StableHomotopy.map_comp _ _).symm.trans
      (congrArg (StableHomotopy.map hT (hP _)) (CoarseFunctor.halfTwistedFst_comp_labelPullback L ψ)))
  obtain ⟨_, -, ⟨adj₀⟩⟩ := exists_halfTwistedIntegral X (Labels.{u} 0) L
  obtain ⟨_, -, ⟨adj₁⟩⟩ := exists_halfTwistedIntegral X (Labels.{u} m) L
  have h := Functor.IsUniversalArrowTo.comp_map_eq_zero α' i adjJ adj₀ (κ := κ)
    (isUniversalArrowTo_map_heckeValue hG hS hU ha₀ hb α' hI hψ C (adj₁.isUniversalArrowTo_unit _))
    (fun f => comp_map_heckeValue_eq_zero hG hS hU ha₀ hy hκ adj₀ f)
    (f ≫ J.map ((w'.hom.app _).app F))
  have e := congr_app (w'.hom.naturality κ) F
  dsimp at e
  rw [← cancel_mono (J.map ((w'.hom.app _).app F)), zero_comp, Category.assoc, ← J.map_comp]
  refine (congrArg (f ≫ J.map ·) e).trans ?_
  rw [J.map_comp, ← Category.assoc]
  exact h

end SatakeTheory.MainEquivalence

end
