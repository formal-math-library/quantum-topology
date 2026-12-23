import Canon.Lemmas.LanglandsSatake.Exact.DualityInvariance
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateCells
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateShifted

/-!
# Generation by one class passes along a smooth proper map, on extensions

Let `f : X ⟶ Y` be smooth of relative dimension `d` and proper, `M` a holonomic module supported
on a closed `Y₀` whose direct image is a module `N`, and `X₀ ⊇ f(Y₀)` filtered by cells with
sections in `Y₀`. Classes `w ∈ Ext^p(O_Y, N)` are classes `v ∈ Ext^{p+d}(O_X, M)`, and when
composites with the restriction of `v` to `Y₀` give every class with supports in `Y₀`, composites
with the restriction of `w` to `X₀` give every class with supports in `X₀`.

## Main results

* `SatakeTheory.exists_addEquiv_surjective_comp`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedCategory
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.Strata LanglandsSatake
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Y : SmoothVariety k} (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.hom.left] [IsProper (toSchemeHom f)]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  (φ : ((P.holPush f).obj ⟨_, haveI := X.property.1; holonomicComplexes_of_module hM⟩).obj ≅
    (singleFunctor _ 0).obj N)
  (Y₀ : Closeds X.obj.left) (Z : ℕ → Closeds Y.obj.left) (s : ℕ) (h₀ : Z 0 = ⊥) (hmono : Monotone Z)
  (hle : (Y₀ : Set X.obj.left) ⊆ toSchemeHom f ⁻¹' (Z s : Set Y.obj.left))
  (hM₀ : ∀ x, x ∉ Y₀ → IsZero ((SheafOfModules.stalkAb _ x).obj M))

set_option maxHeartbeats 2000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include hM φ h₀ hmono hle hM₀ in
/-- **Generation passes along `f`, on extensions.** The hypothesis in the degree `r` is that on
each step of `Z` either there are no classes of that degree or there are sections into `Y₀` with
small boundary. -/
theorem exists_addEquiv_surjective_comp (p : ℕ) :
    ∃ Φ : Ext.{u} (structureModule Y.obj) N p ≃+ Ext.{u} (structureModule X.obj) M (p + d),
      ∀ (w : Ext.{u} (structureModule Y.obj) N p) (q r : ℕ) (hqr : p + q = r),
      (∀ n < s,
        (∃ hC : IsLocallyClosed ((Z (n + 1) : Set Y.obj.left) \ Z n),
          Subsingleton (Ext.{u} ((extendByZero hC).obj (structureModule Y.obj))
            (structureModule Y.obj) r)) ∨
        ∃ (S : Closeds X.obj.left) (_ : Y₀.compl ≤ S.compl)
          (_ : toSchemeHom f ⁻¹ᵁ (Z (n + 1)).compl ≤ S.compl) (C : SmoothVariety k)
          (σ : C ⟶ restrictOpen X (toSchemeHom f ⁻¹ᵁ (Z n).compl))
          (_ : IsClosedImmersion (toSchemeHom σ)) (i : C ⟶ restrictOpen Y (Z n).compl)
          (_ : IsClosedImmersion (toSchemeHom i)),
          σ ≫ restrictHom f (Z n).compl _ le_rfl = i ∧
          (∀ z, z ∈ toSchemeHom (openInclusion X (toSchemeHom f ⁻¹ᵁ (Z n).compl)) ⁻¹ᵁ S.compl ↔
            z ∉ Set.range (toSchemeHom σ)) ∧
          (∀ z, z ∈ toSchemeHom (openInclusion Y (Z n).compl) ⁻¹ᵁ (Z (n + 1)).compl ↔
            z ∉ Set.range (toSchemeHom i)) ∧
          Subsingleton (Ext.{u} ((extendByZero (S.isClosed.inter
            ((Z n).isClosed.preimage (toSchemeHom f).continuous)).isLocallyClosed).obj
              (structureModule X.obj)) (structureModule X.obj) (r + 2 * d + 1))) →
      (Function.Surjective fun b : Ext.{u} ((extendByZero Y₀.isClosed.isLocallyClosed).obj M)
          (structureModule X.obj) (q + d) =>
        (restrictedClass Y₀.isClosed.isLocallyClosed (Φ w)).comp b
          (show p + d + (q + d) = r + 2 * d by omega)) →
      Function.Surjective fun b : Ext.{u} ((extendByZero (Z s).isClosed.isLocallyClosed).obj N)
          (structureModule Y.obj) q =>
        (restrictedClass (Z s).isClosed.isLocallyClosed w).comp b hqr := by
  have := X.property.1
  have := Y.property.1
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨e⟩ : Nonempty (P.holBang f ≅ P.holPush f) :=
    LanglandsSatake.nonempty_holBang_iso_holPush P f
  let O := I.operations
  let V : X.obj.left.Opens := Y₀.compl
  let UX : Y.obj.left.Opens := (Z s).compl
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X.obj))) :=
    HasDerivedCategory.standard _
  let : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing UX (differentialOperatorSheaf Y.obj))) :=
    HasDerivedCategory.standard _
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_of_module hM⟩
  let Mp : Hol.{w} X := M₀⟦(p : ℤ)⟧
  have hM₀V : O.vanishesOn X V M₀ :=
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes _).ι _
      ((isZero_shriekPullback_openInclusion_iff X V M₀.property).2
        (supportOutside_single_of_isZero_stalkAb fun x hx => hM₀ x hx))
  have hMpV : O.vanishesOn X V Mp := ((shiftFunctor _ (p : ℤ)).map_isZero hM₀V).of_iso
    (((O.pull (openInclusion X V)).commShiftIso (p : ℤ)).app M₀)
  have hUV : toSchemeHom f ⁻¹ᵁ UX ≤ V := fun x hx h => hx (hle h)
  have hpushV : ∀ K, O.vanishesOn X V K → O.vanishesOn Y UX ((O.push f).obj K) :=
    fun K hK => O.vanishesOn_push f (O.vanishesOn_mono hUV hK)
  let e₁ : ((O.push f).obj Mp).obj ≅ ((singleFunctor _ 0).obj N)⟦(p : ℤ)⟧ :=
    (holonomicComplexes Y.obj).ι.mapIso (((O.push f).commShiftIso (p : ℤ)).app M₀) ≪≫
      ((holonomicComplexes Y.obj).ι.commShiftIso (p : ℤ)).app _ ≪≫
        (shiftFunctor _ (p : ℤ)).mapIso φ
  let e₂ : (Mp⟦(d : ℤ)⟧).obj ≅ ((singleFunctor _ 0).obj M)⟦((p + d : ℕ) : ℤ)⟧ :=
    (holonomicComplexes X.obj).ι.mapIso
        ((shiftFunctorAdd' _ (p : ℤ) (d : ℤ) ((p + d : ℕ) : ℤ) (by push_cast; ring)).app M₀).symm ≪≫
      ((holonomicComplexes X.obj).ι.commShiftIso _).app M₀
  obtain ⟨eS⟩ := nonempty_holStar_structureModule_iso I f d
  have : (O.star f).Additive := Adjunction.left_adjoint_additive (O.starAdj f)
  let adj := (shiftEquiv (Hol.{w} X) (d : ℤ)).symm.toAdjunction
  have : (shiftEquiv (Hol.{w} X) (d : ℤ)).symm.functor.Additive :=
    inferInstanceAs (shiftFunctor (Hol.{w} X) (-(d : ℤ))).Additive
  let Φ : Ext.{u} (structureModule Y.obj) N p ≃+ Ext.{u} (structureModule X.obj) M (p + d) :=
    ((Ext.homAddEquiv (C := SheafOfModules.{u} (differentialOperatorSheaf Y.obj))).trans
      ({ e₁.symm.homToEquiv with
         map_add' := fun a b => Preadditive.add_comp _ _ _ a b e₁.inv } :
        ShiftedHom ((singleFunctor _ 0).obj (structureModule Y.obj)) ((singleFunctor _ 0).obj N)
          (p : ℤ) ≃+ ((holStructureModule Y).obj ⟶ ((O.push f).obj Mp).obj))).trans <|
    (({ (holonomicComplexes Y.obj).fullyFaithfulι.homEquiv with
        map_add' := fun _ _ => rfl } :
      (holStructureModule Y ⟶ (O.push f).obj Mp) ≃+
        ((holStructureModule Y).obj ⟶ ((O.push f).obj Mp).obj))).symm.trans <|
    ((O.starAdj f).homAddEquiv _ _).symm.trans <|
    ({ eS.homFromEquiv with map_add' := fun a b => Preadditive.comp_add _ _ _ eS.inv a b } :
      ((O.star f).obj (holStructureModule Y) ⟶ Mp) ≃+
        ((holStructureModule X)⟦(-(d : ℤ))⟧ ⟶ Mp)).trans <|
    (adj.homAddEquiv (holStructureModule X) Mp).trans <|
    (({ ((holonomicComplexes X.obj).fullyFaithfulι.homEquiv.trans e₂.homToEquiv) with
        map_add' := fun a b => Preadditive.add_comp _ _ _ a.hom b.hom e₂.hom } :
      (holStructureModule X ⟶ Mp⟦(d : ℤ)⟧) ≃+
        ShiftedHom ((singleFunctor _ 0).obj (structureModule X.obj)) ((singleFunctor _ 0).obj M)
          ((p + d : ℕ) : ℤ))).trans Ext.homAddEquiv.symm
  refine ⟨Φ, fun w q r hqr hcell hY => ?_⟩
  let x : holStructureModule Y ⟶ (O.push f).obj Mp := ObjectProperty.homMk (w.hom ≫ e₁.inv)
  have hΦ : (Φ w).hom = (adj.homEquiv (holStructureModule X) Mp
      (eS.inv ≫ ((O.starAdj f).homEquiv _ _).symm x)).hom ≫ e₂.hom :=
    Ext.homEquiv.apply_symm_apply _
  obtain ⟨G, ε, hG, -, -, hε⟩ := exists_holonomic_supportedPart P Y UX
    ((holStructureModule Y)⟦(r : ℤ)⟧)
  obtain ⟨F, δ, hF, -, -, hδ⟩ := exists_holonomic_supportedPart P X V
    ((O.pull f).obj ((holStructureModule Y)⟦(r : ℤ)⟧))
  obtain ⟨t, ht⟩ := (hε _ (hpushV F hF)).2
    ((((O.bangAdj f).ofNatIsoLeft e).homEquiv F _).symm δ)
  obtain ⟨v', hv', hvY⟩ := exists_extension_surjective_comp_iff Y₀.isClosed hM₀ (Φ w)
  have hsY : Function.Surjective fun b : (Mp⟦(d : ℤ)⟧).obj ⟶
      ((singleFunctor _ 0).obj (structureModule X.obj))⟦((r + 2 * d : ℕ) : ℤ)⟧ =>
        (v'.hom ≫ e₂.inv) ≫ b :=
    (surjective_comp_iff_surjective_ext_comp (show p + d + (q + d) = r + 2 * d by omega) e₂ _ v'
      ((Category.assoc _ _ _).trans
        ((congrArg (v'.hom ≫ ·) e₂.inv_hom_id).trans (Category.comp_id _)))).2
      ((hvY _ _ _ _).1 hY)
  have hxY : (singleFunctor _ 0).map (restrictToClosed (structureModule X.obj) Y₀.isClosed) ≫
      (v'.hom ≫ e₂.inv) = (adj.homEquiv (holStructureModule X) Mp
        (eS.inv ≫ ((O.starAdj f).homEquiv _ _).symm x)).hom := by
    have h := congrArg Ext.hom hv'
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, hΦ] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e₂.inv) h).trans ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) e₂.hom_inv_id).trans (Category.comp_id _))
  have hxF := surjective_comp_push_map_of_extension (q := r) I f d hδ hF Y₀.isClosed
    (rfl : (V : Set X.obj.left) = _) hMpV eS x _ hxY hsY
  have hsN : supportOutside UX (differentialOperatorSheaf Y.obj) ((O.push f).obj M₀).obj :=
    (supportedPart_universal P (hpushV M₀ hM₀V) (ε := 𝟙 _) fun K _ => by
      convert (Function.bijective_id (α := K ⟶ (O.push f).obj M₀)) using 1
      funext a
      exact Category.comp_id a).1
  have hN₀ : ∀ y, y ∉ (Z s : Set Y.obj.left) → IsZero ((SheafOfModules.stalkAb _ y).obj N) :=
    fun y hy => (isZero_stalkAb_homology_of_mem hsN 0 (x := y) hy).of_iso
      ((SheafOfModules.stalkAb _ y).mapIso (((singleFunctorCompHomologyFunctorIso _ 0).app N).symm ≪≫
        (homologyFunctor _ 0).mapIso φ.symm))
  obtain ⟨w', hw', hwX⟩ := exists_extension_surjective_comp_iff (Z s).isClosed hN₀ w
  have hxX : (singleFunctor _ 0).map (restrictToClosed (structureModule Y.obj) (Z s).isClosed) ≫
      (w'.hom ≫ e₁.inv) = x.hom := by
    have h := congrArg Ext.hom hw'
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp] at h
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e₁.inv) h)
  have hconcl := surjective_comp_extension_of_cells (q := r) I f d e hG hε hδ ht Z s h₀ rfl hmono
    hcell (hpushV Mp hMpV) x hxF _ hxX
  exact (hwX _ _ _ hqr).2 ((surjective_comp_iff_surjective_ext_comp hqr e₁ _ w'
    ((Category.assoc _ _ _).trans
      ((congrArg (w'.hom ≫ ·) e₁.inv_hom_id).trans (Category.comp_id _)))).1 hconcl)

end SatakeTheory

end
