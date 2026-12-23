import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitSections
import Canon.Lemmas.MainEquivalence.Deformations.ActedOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SectionsOverCurve
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SheafFunctor
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SystemVectors
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.ParabolicTraces
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.SectionsOfFamilies
import Canon.Lemmas.MainEquivalence.SplitSections.Proofs.BundleSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.RepresentationBundles

/-!
# Sections of local systems that act nilpotently at a point of the curve

Let `M` be a sheaf on the local systems on a curve, with an operator `b` whose coefficients are the
values of a representation `A` at a point `z` of the curve, of degree two.  If `M` and its products
with such values have no maps to high shifts, then `b` gives nilpotent operators.  So a section of
`A` over the curve that describes `b` on a family without parameters acts nilpotently at `z`.

## Main results

* `SatakeTheory.MainEquivalence.bijective_algebraMap_end_unit`: functions without parameters.
* `SatakeTheory.MainEquivalence.exists_coefficientPow_eq_zero`: operators of degree two.
* `SatakeTheory.MainEquivalence.isNilpotent_systemVector`: the section is nilpotent.
-/

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.Tori SatakeTheory.CoarseFunctor
open SSet (hoObj Quasicategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours linearColours

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

section

attribute [local instance] commShiftPullback commShiftLeftColours commShiftToColours
  linear_pullbackColourMap monoidalPreadditiveColours

/-- **The functions on a contractible prestack** are the elements of the ground field. -/
theorem bijective_algebraMap_end_unit {S : Prestack k} (hS : IsPointwiseEquivalence (toPoint S)) :
    Function.Bijective (algebraMap k (End (𝟙_ (ColoursQCoh hm S)))) := by
  have := isEquivalence_pullbackColourMap hm _ (isEquivalence_points_of_isPointwiseEquivalence hS)
  let F := pullbackColourMap hm (toPoint S)
  let G := CoarseFunctor.toColours hm (point k) ⋙ F
  let ι := Functor.Monoidal.εIso F
  obtain ⟨i⟩ := nonempty_toColours_unitObject_iso hm (point k)
  let e : G.obj (unitObject (point k)) ≅ 𝟙_ _ := F.mapIso i ≪≫ ι.symm
  have : Nontrivial (End (𝟙_ (ColoursQCoh hm S))) := by
    refine ⟨𝟙 _, 0, fun h => MainEquivalence.id_tensorUnit_ne_zero (hm := hm) (F.map_injective ?_)⟩
    rw [CategoryTheory.Functor.map_id, F.map_zero, ← ι.inv_hom_id, ← Category.id_comp ι.hom, h,
      Limits.zero_comp, Limits.comp_zero]
  refine ⟨(algebraMap k _).injective, fun f => ?_⟩
  obtain ⟨f', hf⟩ := G.map_surjective (e.hom ≫ f ≫ e.inv)
  obtain ⟨c, rfl⟩ := exists_eq_smul_unitObject f'
  have h : (c • (1 : End (𝟙_ (ColoursQCoh hm S)))) ≫ e.inv = c • e.inv :=
    (Linear.smul_comp _ _ _ c (𝟙 _) e.inv).trans (congrArg (c • ·) (Category.id_comp _))
  refine ⟨c, ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, ← cancel_epi e.hom, ← cancel_mono e.inv]
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans hf.symm).symm
  rw [G.map_smul, G.map_id]
  exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) h).trans
    ((Linear.comp_smul _ _ _ e.hom c e.inv).trans (congrArg (c • ·) e.hom_inv_id)))

/-- The second shift of the structure sheaf changes base. -/
theorem nonempty_toPoint_shift_iso {ℓ : sheafColours (point k)}
    (hℓ : Nonempty (ℓ ≅ (MainEquivalence.toColours _).obj ((hoObj (structureSheaf (point k)) :
      StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧))) (Y : Prestack k) :
    Nonempty ((pullbackColourMap hm (toPoint Y)).obj ℓ ≅ (𝟙_ _)⟦(2 : ℤ)⟧) := by
  obtain ⟨i⟩ := hℓ
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hm (point k)
  let F := pullbackColourMap hm (toPoint Y)
  let T := CoarseFunctor.toColours hm (point k)
  let i' : ℓ ≅ T.obj ((unitObject (point k))⟦(2 : ℤ)⟧) := i
  exact ⟨F.mapIso (i' ≪≫ (T.commShiftIso (2 : ℤ)).app _) ≪≫ (F.commShiftIso (2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso (F.mapIso j ≪≫ (Functor.Monoidal.εIso F).symm)⟩

/-- **Operators of degree two** on a sheaf without maps to high shifts are nilpotent. -/
theorem exists_coefficientPow_eq_zero {Y : Prestack k} {N ℓ : ColoursQCoh hm Y}
    (hℓ : Nonempty (ℓ ≅ (𝟙_ _)⟦(2 : ℤ)⟧)) {m : ℤ} (h : ∀ i, m < i → ∀ f : N ⟶ N⟦i⟧, f = 0)
    (φ : N ⟶ N ⊗ ℓ) : ∃ n, coefficientPow φ n = 0 := by
  obtain ⟨i⟩ := hℓ
  have key (n : ℕ) : Nonempty (twisted ℓ N n ≅ N⟦(2 * n : ℤ)⟧) := by
    induction n with
    | zero => exact ⟨(shiftFunctorZero' _ _ (by simp)).symm.app N⟩
    | succ n ih =>
      obtain ⟨j⟩ := ih
      exact ⟨(j ⊗ᵢ i) ≪≫ ((tensorLeft (N⟦(2 * n : ℤ)⟧)).commShiftIso (2 : ℤ)).app (𝟙_ _) ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso (ρ_ _) ≪≫
          ((shiftFunctorAdd' _ (2 * n : ℤ) 2 _ (by push_cast; ring)).app N).symm⟩
  obtain ⟨j⟩ := key (m.toNat + 1)
  refine ⟨m.toNat + 1, (cancel_mono j.hom).1 ?_⟩
  rw [Limits.zero_comp]
  exact h _ (by have := Int.self_le_toNat m; push_cast; omega) _

variable {X : Over (Spec (CommRingCat.of k))} {S Y : Prestack k}

/-- A functional on the values of a family at a point of the curve that is given by a section over
the curve is given by the value of the section at the point. -/
theorem exists_eqToHom_functional {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
    {ℓ : sheafColours (point k)} {ρ : S ⟶ Y}
    {E : ColoursQCoh hm (prod Y (tuplesDeRham X PUnit.{u + 1}))} {L : ColoursQCoh hm S}
    {c : Module.Dual k ((pullbackColourMap hm ρ).obj (pointCoefficients z ℓ E) ⟶ L)}
    {s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map ρ (𝟙 _))).obj E}
    {a : Module.Dual k ((𝟙_ (ColoursQCoh hm S) ⊗ (pullbackColourMap hm (toPoint S)).obj ℓ) ⟶ L)}
    (ha : Function.Injective a)
    (hs : ∀ e, c e = a ((ε (pullbackColourMap hm (pointSection S z)) ≫
      (pullbackColourMap hm (pointSection S z)).map s) ▷ _ ≫
        (pointCoefficientsIso z ℓ ρ E).inv ≫ e)) :
    ∃ (x : (pullbackColourMap hm (pointSection S z)).obj
        ((pullbackColourMap hm (prod.map ρ (𝟙 _))).obj E) ⟶
          (pullbackColourMap hm ρ).obj ((pullbackColourMap hm (pointSection Y z)).obj E))
      (a' : Module.Dual k ((𝟙_ (ColoursQCoh hm S) ⊗
        (pullbackColourMap hm ρ).obj ((pullbackColourMap hm (toPoint Y)).obj ℓ)) ⟶ L)),
      (∃ e, x = eqToHom e) ∧ Function.Injective a' ∧ ∀ e, c e =
        a' (((ε (pullbackColourMap hm (pointSection S z)) ≫
          (pullbackColourMap hm (pointSection S z)).map s) ≫ x) ▷ _ ≫
            μ (pullbackColourMap hm ρ) _ _ ≫ e) := by
  let h := ((colourPullback_obj_comp (comp_pointSection ρ z) E).trans
    (colourPullback_obj_comp rfl E).symm).symm
  let y : (pullbackColourMap hm (toPoint S)).obj ℓ ⟶ (pullbackColourMap hm ρ).obj
    ((pullbackColourMap hm (toPoint Y)).obj ℓ) := eqToHom (colourPullback_constantColour ρ ℓ).symm
  refine ⟨eqToHom h, a ∘ₗ Linear.leftComp k L (𝟙_ _ ◁ y), ⟨h, rfl⟩,
    ha.comp fun f g h => (cancel_epi (𝟙_ _ ◁ y)).1 h, fun e => (hs e).trans (congrArg a ?_)⟩
  have h₁ : (pointCoefficientsIso z ℓ ρ E).inv =
    (eqToHom h ⊗ₘ y) ≫ μ (pullbackColourMap hm ρ) _ _ := rfl
  have h₂ {C : Type _} [Category C] [MonoidalCategory C] {B T M M' L : C} (s : 𝟙_ C ⟶ B)
      (x : B ⟶ T) (y : M ⟶ M') (e : T ⊗ M' ⟶ L) :
      s ▷ M ≫ (x ⊗ₘ y) ≫ e = 𝟙_ C ◁ y ≫ (s ≫ x) ▷ M' ≫ e := by
    rw [whisker_exchange_assoc, comp_whiskerRight, MonoidalCategory.tensorHom_def, Category.assoc,
      Category.assoc]
  rw [h₁, Category.assoc]
  exact h₂ _ _ _ _

end

variable {X : Over (Spec (CommRingCat.of k))} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {G : (TrivialTorsors.sections k H : SSet.{u + 1}) ⟶ (QCohTensor BG : SSet.{u + 1})}

/-- **The section is nilpotent at the point** of the curve. -/
theorem isNilpotent_systemVector (hη : IsClassifyingStack k H η) (hG : IsRealisation η G)
    {S : Prestack k} (p : point k ⟶ S) (hS : IsPointwiseEquivalence (toPoint S))
    {ρ : S ⟶ localSystems X BG} {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
    {ℓ : sheafColours (point k)} (hℓ : Nonempty (ℓ ≅ (MainEquivalence.toColours _).obj
      ((hoObj (structureSheaf (point k)) :
        StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
    {M : ColoursQCoh hm (localSystems X BG)} {A : FDComod.{u, u} k H}
    {b : M ⟶ M ⊗ pointCoefficients z ℓ ((ColourProduct.pointValues X hG.sheaves).obj A)}
    (hM : ∀ U {N : ColoursQCoh hm (localSystems X BG)} (_ : N ≅ (pullbackColourMap hm
      (pointSection _ z)).obj ((ColourProduct.pointValues X hG.sheaves).obj U) ⊗ M),
        ∃ n : ℤ, ∀ i, n < i → ∀ f : N ⟶ N⟦i⟧, f = 0)
    {L : ColoursQCoh hm S} (hL : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧))
    {c : Module.Dual k ((pullbackColourMap hm ρ).obj (pointCoefficients z ℓ _) ⟶ L)}
    (hc : ∀ {Z} {N : ℕ} {i : Fin N → (_ ⟶ Z)} {p : Fin N → (Z ⟶ _)} (_ : ∑ a, p a ≫ i a = 𝟙 Z)
      {φ : Z ⟶ Z ⊗ L} {n : ℕ} (_ : coefficientPow φ n = 0) {e : Fin N → Fin N → (_ ⟶ L)}
      (_ : ∀ a a', i a ≫ φ ≫ p a' ▷ L = withCoefficients (pullbackColourMap hm ρ) b (e a a')),
        IsNilpotent (Matrix.of fun a a' => c (e a a')))
    {s : 𝟙_ _ ⟶ (pullbackColourMap hm (prod.map ρ (𝟙 _))).obj
      ((pullbackColourMap hm (restrictToTuple X BG PUnit.{u + 1} ≫
        entryValue X BG PUnit.unit)).obj (hG.sheaves.obj A))}
    {a : Module.Dual k ((𝟙_ (ColoursQCoh hm S) ⊗ (pullbackColourMap hm (toPoint S)).obj ℓ) ⟶ L)}
    (ha : Function.Injective a)
    (hs : ∀ e, c e = a ((ε (pullbackColourMap hm (pointSection S z)) ≫
      (pullbackColourMap hm (pointSection S z)).map s) ▷ _ ≫
        (pointCoefficientsIso z ℓ ρ _).inv ≫ e))
    {g : schemeDeRham X ⟶ tuplesDeRham X PUnit.{u + 1}} (hg : g ≫ entryPoint X PUnit.unit = 𝟙 _)
    (hg' : entryPoint X PUnit.unit ≫ g = 𝟙 _) {V : FDComod.{u, u} k H} (t : A ⊗ V ⟶ V) :
    IsNilpotent (End.of ((pullbackColourMap hm (p ≫ pointSection S z ≫
      prod.map (𝟙 S) (entryPoint X PUnit.unit))).map (sectionMap
        (W := hG.sheaves ⋙ pullbackColourMap hm (prod.map ρ (𝟙 _) ≫ universalMap X BG))
          (systemVector ρ hg s) t))) := by
  let Y := localSystems X BG
  let r := restrictToTuple X BG PUnit.{u + 1} ≫ entryValue X BG PUnit.unit
  let P := pullbackColourMap hm ρ
  let Ω : FDComod.{u, u} k H ⥤ ColoursQCoh hm Y :=
    hG.sheaves ⋙ pullbackColourMap hm r ⋙ pullbackColourMap hm (pointSection Y z)
  let τ : Ω.obj A ⊗ Ω.obj V ⟶ Ω.obj V := μ Ω A V ≫ Ω.map t
  obtain ⟨m, hm'⟩ := hM V (N := Ω.obj V ⊗ M) (Iso.refl _)
  obtain ⟨n, hn⟩ := exists_coefficientPow_eq_zero (nonempty_toPoint_shift_iso (hm := hm) hℓ Y) hm'
    (actedOperator (E := Ω.obj A) τ b)
  obtain ⟨i₁⟩ := nonempty_toPoint_shift_iso (hm := hm) hℓ S
  obtain ⟨i₂⟩ := hL
  let κ : P.obj ((pullbackColourMap hm (toPoint Y)).obj ℓ) ≅ L :=
    eqToIso (colourPullback_constantColour ρ ℓ) ≪≫ i₁ ≪≫ i₂.symm
  have hk := bijective_algebraMap_end_unit (hm := hm) hS
  have hκ : κ.hom ≠ 0 := fun h => by
    let T := shiftFunctor (ColoursQCoh hm S) (2 : ℤ)
    have h₁ : 𝟙 (T.obj (𝟙_ (ColoursQCoh hm S))) = 0 := by
      rw [← i₂.inv_hom_id, ← Category.id_comp i₂.hom, ← κ.inv_hom_id, h, Limits.comp_zero,
        Limits.zero_comp, Limits.comp_zero]
    have h₂ : 𝟙 (𝟙_ (ColoursQCoh hm S)) = 0 :=
      T.map_injective ((T.map_id _).trans (h₁.trans (T.map_zero _ _).symm))
    exact one_ne_zero
      (hk.1 (((algebraMap k _).map_one.trans h₂).trans (algebraMap k _).map_zero.symm))
  have hE : toSkeleton (P.obj (Ω.obj V)) ∈ bundleClasses S :=
    toSkeleton_mem_bundleClasses ρ (toSkeleton_mem_bundleClasses (pointSection Y z)
      (toSkeleton_mem_bundleClasses r
        (mem_bundleClasses_of_isRepresentationClass hη (hG.isRepresentationClass_sheaves V))))
  obtain ⟨w, hw, -⟩ := exists_isStronglyInitial_of_isPointwiseEquivalence hS
  obtain ⟨N, i, j, hi⟩ := MainEquivalence.exists_coordinates (hm := hm) hE hw
  obtain ⟨x, a', hx, ha', hs'⟩ := exists_eqToHom_functional (hm := hm) ha hs
  have := monoidalPreadditiveColours hm S
  have := monoidalLinearColours hm S
  let := commShiftPullback hm ρ
  have := isTriangulated_pullbackColourMap hm ρ
  have : P.Additive := inferInstance
  have : ((colourPullbacks hm).map p).PreservesZeroMorphisms :=
    preservesZeroMorphisms_pullbackColourMap hm _
  have h := isNilpotent_sectionMap_of_coefficientPow (W := P) hk τ b hκ (A := c)
    (fun h₁ => fun h₂ => fun h₃ => hc h₁ h₂ h₃) ha' hs' hi hn
  have h₃ : (p ≫ pointSection S z ≫ prod.map (𝟙 S) (entryPoint X PUnit.unit)) ≫
      prod.map (𝟙 S) g = p ≫ pointSection S z := by
    rw [Category.assoc, Category.assoc, prodMap_comp_prodMap, hg', Category.comp_id,
      prod.map_id_id, Category.comp_id]
  exact isNilpotent_map_sectionMap (isStrict_colourPullbacks hm) (comp_pointSection ρ z)
    (prodMap_restrictToTuple ρ hg) h₃ s t hx h

end SatakeTheory.MainEquivalence

end
