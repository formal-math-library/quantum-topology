import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WindowSums
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Cones of maps from simple objects

Let a complex have no cohomology below a degree.  A map to it, not zero, from a simple object placed
in this degree is the inclusion of a part of the lowest cohomology, so its cone has no cohomology
below the degree either.  This is seen through windows: the cone of a map of crystals, not zero,
whose source is there a simple D-module in the degree of the window keeps the bound zero.

## Main results

* `SatakeTheory.MainEquivalence.injective_comp_of_simple`: maps from simple objects.
* `SatakeTheory.MainEquivalence.hasChartBound_of_simple`,
  `SatakeTheory.MainEquivalence.hasChartBound_pullback_of_simple`: bounds of cones.
* `SatakeTheory.MainEquivalence.zeroOver_of_distTriang`: supports of cones.
-/

noncomputable section

universe w u v

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory DerivedGeometry
open DerivedGeometry.ClassicalPrestack (dmodPullback restrictPoints restrictPointsι)
open DerivedGeometry.Prestack (isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open LanglandsTheory.CrystalPoint (schemePrestack)
open SatakeTheory.OneLabel (ZeroOver)

namespace SatakeTheory.MainEquivalence

section Complexes

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- A monomorphism of objects placed in one degree is injective on maps from complexes without
higher cohomology. -/
theorem injective_comp_single_map {M N : A} (φ : M ⟶ N) [Mono φ] {d : ℤ} {Y : DerivedCategory A}
    [hY : Y.IsLE d] :
    Function.Injective fun g : Y ⟶ (singleFunctor A d).obj M => g ≫ (singleFunctor A d).map φ := by
  let t : TStructure (DerivedCategory A) := TStructure.t
  have hd (P : A) : t.IsGE ((singleFunctor A d).obj P) d := inferInstanceAs (IsGE _ d)
  have : t.IsLE Y d := hY
  have : ((t.truncGE d).obj Y).IsGE d := inferInstanceAs (t.IsGE _ d)
  have : ((t.truncGE d).obj Y).IsLE d := inferInstanceAs (t.IsLE _ d)
  obtain ⟨Q, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE d).obj Y) d
  have key (x : Y ⟶ (singleFunctor A d).obj M) (h : x ≫ (singleFunctor A d).map φ = 0) :
      x = 0 := by
    obtain ⟨ψ, hψ⟩ := (singleFunctor A d).map_surjective (e.inv ≫ t.descTruncGE x d)
    have h₁ : (t.truncGEπ d).app Y ≫ e.hom ≫ (singleFunctor A d).map ψ = x := by
      rw [hψ, Iso.hom_inv_id_assoc, t.π_descTruncGE]
    have h₂ : e.hom ≫ (singleFunctor A d).map (ψ ≫ φ) = 0 := by
      refine t.from_truncGE_obj_ext ?_
      rw [Functor.map_comp, comp_zero, ← h, ← h₁]
      simp only [Category.assoc]
    have h₃ : ψ ≫ φ = 0 := (singleFunctor A d).map_injective (by
      rw [Functor.map_zero]
      exact (cancel_epi e.hom).1 (h₂.trans comp_zero.symm))
    rw [← h₁, (cancel_mono φ).1 (h₃.trans zero_comp.symm), Functor.map_zero, comp_zero, comp_zero]
  intro g g' h
  refine sub_eq_zero.1 (key _ ?_)
  rw [Preadditive.sub_comp, sub_eq_zero]
  exact h

/-- **A map from a simple object in the lowest degree** is injective on maps from complexes without
higher cohomology. -/
theorem injective_comp_of_simple {M : A} [Simple M] {K : DerivedCategory A} {d : ℤ} [K.IsGE d]
    {τ : (singleFunctor A d).obj M ⟶ K} (hτ : τ ≠ 0) {Y : DerivedCategory A} [Y.IsLE d] :
    Function.Injective fun g : Y ⟶ _ => g ≫ τ := by
  obtain ⟨τ₀, h₁, h₂⟩ := exists_lowestCohomology_lifts K d
  obtain ⟨g, rfl⟩ := h₁ _ (inferInstance : ((singleFunctor A d).obj M).IsLE d) τ
  obtain ⟨φ, rfl⟩ := (singleFunctor A d).map_surjective g
  have : Mono φ := mono_of_nonzero_from_simple fun h => hτ (by simp [h])
  have hY : Y.IsLE (d + 1) := TStructure.t.isLE_of_le _ d _ (lt_add_one d).le
  have h := (h₂ Y hY).comp (injective_comp_single_map φ (Y := Y) (d := d))
  refine (iff_of_eq (congrArg _ (funext fun g => ?_))).1 h
  simp

end Complexes

attribute [local instance] preadditiveCrystals

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}
  {c : CatCenter (HoCrystals P)} {S : ObjectProperty (HoCrystals P)} {d : ℤ}

/-- **The cone of a map of crystals from a simple object**, seen through a window, keeps the bound
zero. -/
theorem hasChartBound_of_simple [IsAlgClosed k] {A : Type*} [Category* A] [Abelian A]
    [HasDerivedCategory.{w} A] {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {U : StableHomotopy (isStableCategory_qcoh P.deRham) ⥤ D} [U.CommShift ℤ] [U.IsTriangulated]
    {Z : ObjectProperty A} {V : DerivedCategory A ⥤ D} [V.PreservesZeroMorphisms]
    (W : IsCrystalWindow c S U Z V d) (hs : ∀ {K : DerivedCategory A}, withCohomology Z K →
      Nonempty (V.obj (K⟦(-1 : ℤ)⟧) ≅ (V.obj K)⟦(-1 : ℤ)⟧))
    {T : Triangle (StableHomotopy (isStableCategory_qcoh P.deRham))} (hT : T ∈ distTriang _)
    (h₁ : S T.obj₁) (h₂ : negatedCrystals c T.obj₂) (h₃ : S T.obj₃) {M : A} [Simple M] (hM : Z M)
    (e₁ : U.obj T.obj₁ ≅ V.obj ((singleFunctor A d).obj M)) (h : T.mor₁ ≠ 0)
    (hb : HasChartBound P 0 T.obj₂.as.as) : HasChartBound P 0 T.obj₃.as.as := by
  obtain ⟨K, hK, ⟨e₂⟩⟩ := W.exists_window h₂
  obtain ⟨L, hL, ⟨e₃⟩⟩ := W.exists_window (W.le_negated _ h₃)
  have hKd : K.IsGE d := by
    have := W.isGE (G := T.obj₂.as.as) (s := 0) h₂ hK e₂ hb
    rwa [sub_zero] at this
  obtain ⟨τ, hτ⟩ := (W.bijective_window (W.withCohomology_singleFunctor hM)).2
    (e₁.inv ≫ U.map T.mor₁ ≫ e₂.hom)
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    refine h ((W.bijective_source h₁ h₂).1 (?_ : U.map T.mor₁ = U.map 0))
    rw [U.map_zero, ← cancel_epi e₁.inv, ← cancel_mono e₂.hom, Category.assoc, ← hτ, V.map_zero,
      comp_zero, zero_comp]
  have hL' := isGE_of_distTriang V (Z := withCohomology Z) W.bijective_window (fun {K} hK n => ?_)
    hs (d := d - 1) (L := L) (fun n => ?_) (τ := τ) (fun Y hY g => ⟨0, ?_⟩) (fun Y hY => ?_)
    (U.map_distinguished _ hT) e₁ e₂ e₃ ?_
  · refine W.hasChartBound (F := T.obj₃.as.as) h₃ hL e₃ ?_
    rwa [sub_zero, ← sub_add_cancel d 1]
  · let j : (homologyFunctor A n).obj (K⟦(-1 : ℤ)⟧) ≅ (homologyFunctor A (-1 + n)).obj K :=
      ((homologyFunctor A 0).shiftIso (-1) n _ rfl).app K
    exact W.of_mono j.hom (hK _)
  · have := mono_homologyFunctor_map_truncLEι L (d - 1) n
    exact W.of_mono ((homologyFunctor A n).map ((TStructure.t.truncLEι (d - 1)).app L)) (hL n)
  · exact zero_comp.trans
      (TStructure.t.zero_of_isLE_of_isGE g (d - 1) d (sub_one_lt d) hY hKd).symm
  · have : Y.IsLE d := sub_add_cancel d 1 ▸ hY
    exact injective_comp_of_simple hτ0
  · exact ((congrArg (e₁.hom ≫ ·) hτ).trans (e₁.hom_inv_id_assoc _)).symm

/-- **The same for the pullback of a triangle**, through a window to D-modules. -/
theorem hasChartBound_pullback_of_simple [IsAlgClosed k]
    {Y : (smoothSeparatedFiniteType k).FullSubcategory} [HasDerivedCategory.{w} (DModule Y.obj)]
    {E : DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
    (hE : IsCrystalComparison Y E) {P₀ R : ClassicalPrestack k}
    {q : P.toBasedCategory ⥤ᵇ P₀.toBasedCategory} {G : R.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {F : R.toBasedCategory ⥤ᵇ (schemePrestack Y.obj).toBasedCategory}
    {Z : ObjectProperty (DModule Y.obj)}
    (W : IsCrystalWindow c S (hoPullback G) Z (E ⋙ hoPullback F) d)
    {T : Triangle (StableHomotopy (isStableCategory_qcoh P₀.deRham))} (hT : T ∈ distTriang _)
    (h₁ : S ((hoPullback q).obj T.obj₁)) (h₂ : negatedCrystals c ((hoPullback q).obj T.obj₂))
    (h₃ : S ((hoPullback q).obj T.obj₃)) {B : StableHomotopy (isStableCategory_qcoh P₀.deRham)}
    (e : T.obj₁ ≅ B) (hB : Function.Injective ((hoPullback q).map : (B ⟶ T.obj₂) → _))
    {M : DModule Y.obj} [Simple M] (hM : Z M)
    (e₁ : (hoPullback G).obj ((hoPullback q).obj B) ≅
      (hoPullback F).obj (E.obj ((singleFunctor (DModule Y.obj) d).obj M))) (h : T.mor₁ ≠ 0)
    (hb : HasChartBound P 0 ((dmodPullback q).app _ T.obj₂.as.as)) :
    HasChartBound P 0 ((dmodPullback q).app _ T.obj₃.as.as) := by
  have hc {X₁ X₂ : ClassicalPrestack k} (f : X₁.toBasedCategory ⥤ᵇ X₂.toBasedCategory) :=
    StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh X₂.deRham)
      (hD := isStableCategory_qcoh X₁.deRham) (F := dmodPullback f)
      (preservesSmallColimits_underlyingPullback_field _)
  obtain ⟨_, _⟩ := hc q
  obtain ⟨_, _⟩ := hc G
  obtain ⟨_, _⟩ := hc F
  have hX := isStableCategory_qcoh (schemePrestack Y.obj).deRham
  let p := StableHomotopy.map (isStableCategory_qcoh P₀.deRham) (isStableCategory_qcoh P.deRham)
    (dmodPullback q)
  have h' : p.map T.mor₁ ≠ 0 := fun h0 => by
    have h₅ : p.map (e.inv ≫ T.mor₁) = p.map 0 := by rw [p.map_comp, h0, comp_zero, p.map_zero]
    exact h ((cancel_epi e.inv).1 ((hB h₅).trans comp_zero.symm))
  let E' : DerivedCategory (DModule Y.obj) ⥤ StableHomotopy hX := E
  let V := E' ⋙ StableHomotopy.map hX (isStableCategory_qcoh R.deRham) (dmodPullback F)
  have : E'.IsEquivalence := hE.isEquivalence
  have : PreservesFiniteCoproducts E' := ⟨fun _ => inferInstance⟩
  have : PreservesFiniteCoproducts V := comp_preservesFiniteCoproducts E' _
  have : V.PreservesZeroMorphisms := inferInstance
  exact hasChartBound_of_simple (U := StableHomotopy.map _ _ (dmodPullback G)) (V := V) W
    (fun {K} _ => StableHomotopy.nonempty_map_obj_iso hX
      (preservesSmallColimits_underlyingPullback_field _)
      (hE.isShift (Iso.refl (K⟦(-1 : ℤ)⟧)) (Iso.refl (E.obj K)) (Iso.refl _)))
    (T := p.mapTriangle.obj T) (p.map_distinguished _ hT) h₁ h₂ h₃ hM
    ((hoPullback G).mapIso (p.mapIso e) ≪≫ e₁) h' hb

/-- **The third crystal of a triangle** vanishes over a class of points if the others do. -/
theorem zeroOver_of_distTriang {O : ObjectProperty P.obj}
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → O a → O b)
    {T : Triangle (StableHomotopy (isStableCategory_qcoh P.deRham))} (hT : T ∈ distTriang _)
    (h₁ : ZeroOver {a | O a} T.obj₁) (h₂ : ZeroOver {a | O a} T.obj₂) :
    ZeroOver {a | O a} T.obj₃ := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh P.deRham)
    (hD := isStableCategory_qcoh (restrictPoints P O hO).deRham)
    (F := dmodPullback (restrictPointsι P O hO))
    (preservesSmallColimits_underlyingPullback_field _)
  let F := StableHomotopy.map (isStableCategory_qcoh P.deRham)
    (isStableCategory_qcoh (restrictPoints P O hO).deRham) (dmodPullback (restrictPointsι P O hO))
  have h {M} : IsZero (F.obj M) ↔ ZeroOver {a | O a} M := isZero_restrictCrystals_iff hO
  exact h.1 (Triangle.isZero₃_of_isZero₁₂ _ (F.map_distinguished _ hT) (h.2 h₁) (h.2 h₂))

end SatakeTheory.MainEquivalence
