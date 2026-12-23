import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineProduct
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.ImmersedCrystals
import Canon.Lemmas.MainEquivalence.Averaging.SphericalAverage
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.Proofs.CrystalUniversal
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.InvariantPoints

/-!
# Direct images along projections from an affine factor

Let `S = Y × T` be a product of smooth schemes with `Y` affine of one dimension, and `M` a holonomic
complex of D-modules on `S`.  The scheme `Y` immerses into a smooth proper scheme `Q`, and the
crystal of `M`, extended by zero to `Q × T`, has a universal arrow to a pullback from `T`: to that
of the crystal of the direct image of `M`, up to a shift.

## Main results

* `SatakeTheory.MainEquivalence.exists_universalArrow_immersion`: immersions into proper families.
* `SatakeTheory.MainEquivalence.exists_properKernel`: projections from an affine factor.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsSatake
open ClassicalLanglands hiding schemePrestack
open ClassicalLanglands.ProperComparison (SmoothVariety)
open DerivedGeometry.ClosedSupport (pointRange)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.Kashiwara (avoiding)
open SatakeTheory.OneLabel (ZeroOver crystalPullback)

namespace SatakeTheory.MainEquivalence

/-- Equal functors have isomorphic values. -/
theorem nonempty_iso_of_eq {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} {X : C} {Y : D}
    (i : Nonempty (F.obj X ≅ Y)) (h : F = G) : Nonempty (G.obj X ≅ Y) :=
  h ▸ i

/-- Equal functors have the same universal arrows. -/
theorem exists_universalArrow_of_eq {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} {X : C}
    {Y : D} (i : ∃ η : Y ⟶ F.obj X, F.IsUniversalArrowTo η) (h : F = G) :
    ∃ η : Y ⟶ G.obj X, G.IsUniversalArrowTo η :=
  h ▸ i

section

variable {k : Type u} [Field k] {Y Q S T : Over (Spec (CommRingCat.of k))}

/-- **Affine schemes of finite type** immerse into smooth proper schemes of one dimension. -/
theorem exists_isImmersion_smoothProper (Y : Over (Spec (CommRingCat.of k))) [IsAffine Y.left]
    [LocallyOfFiniteType Y.hom] : ∃ (Q : Over (Spec (CommRingCat.of k))) (v : Y ⟶ Q) (n : ℕ),
      SmoothOfRelativeDimension n Q.hom ∧ IsProper Q.hom ∧ IsImmersion v.left := by
  obtain ⟨Q, t, j, ⟨n, hn⟩, ht, hj, e⟩ := exists_isImmersion_lineProduct
    (fun _ q => ∃ n, SmoothOfRelativeDimension n q) ⟨1, inferInstance⟩
    (fun _ _ q r ⟨m, hm⟩ ⟨n, hn⟩ => ⟨n + m, smoothOfRelativeDimension_comp (n := n) (m := m)
      (hf := (smoothOfRelativeDimension_isStableUnderBaseChange (n := n)).of_isPullback
        (IsPullback.of_hasPullback q r).flip hn) _ _⟩) Y.hom
  exact ⟨.mk t, Over.homMk j e, n, hn, ht, hj⟩

/-- Schemes isomorphic to a product are fibre products. -/
theorem isPullback_left_of_isIso_lift (q : S ⟶ Y) (p : S ⟶ T) [IsIso (prod.lift q p)] :
    IsPullback q.left p.left Y.hom T.hom :=
  have : IsIso (prod.lift q p).left := inferInstanceAs (IsIso ((Over.forget _).map (prod.lift q p)))
  .of_iso_pullback ⟨(Over.w q).trans (Over.w p).symm⟩
    (asIso (prod.lift q p).left ≪≫ Over.prodLeftIsoPullback Y T)
    (by
      rw [Iso.trans_hom, Category.assoc, Over.prodLeftIsoPullback_hom_fst]
      exact congrArg Over.Hom.left (prod.lift_fst q p))
    (by
      rw [Iso.trans_hom, Category.assoc, Over.prodLeftIsoPullback_hom_snd]
      exact congrArg Over.Hom.left (prod.lift_snd q p))

/-- Products of immersions with a scheme are immersions. -/
theorem isImmersion_lift (q : S ⟶ Y) (p : S ⟶ T) [IsIso (prod.lift q p)] (v : Y ⟶ Q)
    [IsImmersion v.left] : IsImmersion (prod.lift (q ≫ v) p).left := by
  have h : IsPullback q.left ((prod.lift (q ≫ v) p).left ≫ (prod.snd : Q ⨯ T ⟶ T).left)
      (v.left ≫ Q.hom) T.hom := by
    rw [← Over.comp_left, prod.lift_snd, Over.w]
    exact isPullback_left_of_isIso_lift q p
  refine MorphismProperty.of_isPullback (P := @IsImmersion)
    (IsPullback.of_bot h ?_ (LanglandsSatake.isPullback_prod_left Q T)) ‹_›
  rw [← Over.comp_left, ← Over.comp_left, prod.lift_fst]

end

section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
  [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y)

/-- **Direct images** vanish on an open if the complex does over it. -/
theorem isZeroOn_homology_directImage_of_preimage
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hM : holonomicComplexes X M) {U : Y.left.Opens}
    (hU : ∀ n, IsZeroOn ((homologyFunctor _ n).obj M) (f.left ⁻¹ᵁ U)) (n : ℤ) :
    IsZeroOn ((homologyFunctor _ n).obj ((directImage f).obj M)) U := by
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : SmoothVariety k, Y'.obj = Y := ⟨⟨Y, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f' : X ⟶ Y, f'.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨I⟩ := nonempty_holonomicInputs (k := k) holonomicPreservation.{w}
  exact isZeroOn_homology_of_vanishesOn I (I.operations.vanishesOn_push f
    (vanishesOn_of_isZeroOn_homology I (A := ⟨M, hM⟩) hU)) n

/-- **The crystal of an extended complex** has a universal arrow to the pullback of the crystal of
the direct image. -/
theorem exists_universalArrow_comp [Smooth Z.hom] [IsSeparated Z.hom] [QuasiCompact Z.hom]
    [HasDerivedCategory.{w} (DModule Y)] [HasDerivedCategory.{w} (DModule Z)]
    [(fromKFlat Z ⋙ Q).IsLocalization ((qcQuasiIso Z).inverseImage (fromKFlat Z))]
    {CY CZ : Type*} [Category* CY] [Category* CZ] {EY : DerivedCategory (DModule Y) ⥤ CY}
    [EY.IsEquivalence] {EZ : DerivedCategory (DModule Z) ⥤ CZ} [EZ.IsEquivalence]
    (g : Y ⟶ Z) [IsProper g.left] (d : ℕ) [SmoothOfRelativeDimension d g.left] {H : CZ ⥤ CY}
    (i : transferKFlat g ⋙ (fromKFlat Y ⋙ Q) ⋙ EY ≅ ((fromKFlat Z ⋙ Q) ⋙ EZ) ⋙ H)
    {M : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (hM : holonomicComplexes X M) {s : ℤ} {K : DerivedCategory (DModule Y)}
    (e : (isQuasicoherentDModule Y).ι.mapDerivedCategory.obj K ≅ (directImage f).obj (M⟦s⟧)) :
    ∃ R : DerivedCategory (DModule Z),
      Nonempty ((isQuasicoherentDModule Z).ι.mapDerivedCategory.obj R ≅
        ((directImage (f ≫ g)).obj M)⟦s + d⟧) ∧
      ∃ η : EY.obj K ⟶ H.obj (EZ.obj R), H.IsUniversalArrowTo η := by
  have : Y.left.IsSeparated := Scheme.Modules.isSeparated_of_spec Y.hom
  have : Z.left.IsSeparated := Scheme.Modules.isSeparated_of_spec Z.hom
  have hM' := (holonomicComplexes X).le_shift s _ hM
  have hK := (holonomicComplexes Y).prop_of_iso e.symm (holonomicComplexes_directImage f _ hM')
  obtain ⟨R, ⟨e'⟩⟩ := exists_mapDerivedCategory_iso (holonomicComplexes_directImage g _ hK)
  obtain ⟨c⟩ := DModuleFunctors.nonempty_directImage_comp_iso f g
  exact ⟨_, ⟨((isQuasicoherentDModule Z).ι.mapDerivedCategory.commShiftIso (d : ℤ)).app R ≪≫
    (shiftFunctor _ (d : ℤ)).mapIso (e' ≪≫ (directImage g).mapIso e ≪≫ c.app ⟨_, hM'⟩ ≪≫
      ((directImage (f ≫ g)).commShiftIso s).app _) ≪≫ ((shiftFunctorAdd _ s (d : ℤ)).app _).symm⟩,
    exists_universalArrow_crystal g d i hK e'.symm⟩

end

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        crystalPullback (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom))))

include hE hloc hpull in
/-- **Direct images along an immersion and a smooth proper map**, as universal arrows of
crystals. -/
theorem exists_universalArrow_immersion {S P T : (smoothSeparatedFiniteType k).FullSubcategory}
    (f : S ⟶ P) [IsImmersion f.hom.left] (r : P ⟶ T) [IsProper r.hom.left] {p : S.obj ⟶ T.obj}
    (hp : f.hom ≫ r.hom = p) (N d : ℕ) [SmoothOfRelativeDimension N r.hom.left]
    [SmoothOfRelativeDimension d p.left] {M : DerivedCategory (DModule S.obj)}
    (hM : holonomicComplexes S.obj ((isQuasicoherentDModule S.obj).ι.mapDerivedCategory.obj M)) :
    ∃ (R : DerivedCategory (DModule T.obj)) (c : ℤ) (K : HoCrystals (schemePrestack P.obj)),
      Nonempty ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj R ≅ ((directImage p).obj
        ((isQuasicoherentDModule S.obj).ι.mapDerivedCategory.obj M))⟦c⟧) ∧
      Nonempty ((crystalPullback (schemeMap f.hom)).obj K ≅ (E S).obj M) ∧
      ZeroOver (avoiding _ {x | pointRange x ⊆ Set.range f.hom.left}) K ∧
      (∀ U : T.obj.left.Opens,
        (∀ n, IsZeroOn ((homologyFunctor _ n).obj M).obj (p.left ⁻¹ᵁ U)) →
        ZeroOver {x | pointRange x ⊆ r.hom.left ⁻¹ᵁ U} K) ∧
      ∃ η : K ⟶ (crystalPullback (schemeMap r.hom)).obj ((E T).obj R),
        (crystalPullback _).IsUniversalArrowTo η := by
  subst hp
  have := S.property.2.2
  have := T.property.2.2
  have := P.property.2.2
  -- the codimension
  have hc (a : ℕ × ℕ) (ha : dimensionPairLocus f.hom a ≠ ⊥) :
      (a.1 : ℤ) - a.2 = -((N : ℤ) - d) := by
    obtain ⟨x, hx⟩ := (Opens.ne_bot_iff_nonempty _).1 ha
    obtain ⟨n, hn⟩ := Opens.mem_iSup.1
      ((iSup_dimensionLocus T.obj).ge (Set.mem_univ (r.hom.left (f.hom.left x))))
    have h₁ : a.1 = d + n :=
      eq_add_of_mem_dimensionPairLocus (f.hom ≫ r.hom) d (p := (a.1, n)) ⟨hx.1, hn⟩
    have h₂ : a.2 = N + n :=
      eq_add_of_mem_dimensionPairLocus r.hom N (p := (a.2, n)) (x := f.hom.left x) ⟨hx.2, hn⟩
    rw [h₁, h₂]
    push_cast
    ring
  have := fun Z => (hE Z).isEquivalence
  obtain ⟨i⟩ := hpull f
  obtain ⟨i'⟩ := hpull r
  obtain ⟨K, ⟨e⟩, hK, hz⟩ := exists_immersedCrystal (hE P) f
    ((qcQuasiIso P.obj).inverseImage (fromKFlat P.obj)) i hc hM
  obtain ⟨R, hR, hη⟩ := exists_universalArrow_comp f.hom r.hom N i' hM e
  refine ⟨R, _, (E P).obj K, hR, nonempty_iso_of_eq hK rfl, hz, fun U hU =>
    zeroOver_of_isZeroOn (hE P) (U := r.hom.left ⁻¹ᵁ U) fun n => ?_,
    exists_universalArrow_of_eq hη rfl⟩
  have hM' := (holonomicComplexes S.obj).le_shift (-((N : ℤ) - d)) _ hM
  refine (isZeroOn_homology_directImage_of_preimage f.hom hM' (U := r.hom.left ⁻¹ᵁ U)
    (fun m => (hU (-((N : ℤ) - d) + m)).of_iso ?_) n).of_iso
      ((((isQuasicoherentDModule P.obj).ι.mapDerivedHomologyIso n).app K).symm ≪≫
        (homologyFunctor _ n).mapIso e).symm
  exact (((isQuasicoherentDModule S.obj).ι.mapDerivedHomologyIso _).app M).symm ≪≫
    (((homologyFunctor _ 0).shiftIso (-((N : ℤ) - d)) m _ rfl).app _).symm

include hE hloc hpull in
/-- **Direct images along projections from an affine factor**, as universal arrows of crystals. -/
theorem exists_properKernel {Y S T : (smoothSeparatedFiniteType k).FullSubcategory} (q : S ⟶ Y)
    (p : S ⟶ T) [IsIso (prod.lift q.hom p.hom)] [IsAffine Y.obj.left] (d : ℕ)
    [SmoothOfRelativeDimension d Y.obj.hom] {M : DerivedCategory (DModule S.obj)}
    (hM : holonomicComplexes S.obj ((isQuasicoherentDModule S.obj).ι.mapDerivedCategory.obj M)) :
    ∃ (Q : Over (Spec (.of k))) (_ : smoothSeparatedFiniteType k Q) (_ : IsProper Q.hom)
      (v : Y.obj ⟶ Q) (_ : IsImmersion v.left) (R : DerivedCategory (DModule T.obj)) (c : ℤ)
      (K : HoCrystals (schemePrestack (Q ⨯ T.obj))),
      Nonempty ((isQuasicoherentDModule T.obj).ι.mapDerivedCategory.obj R ≅ ((directImage p.hom).obj
        ((isQuasicoherentDModule S.obj).ι.mapDerivedCategory.obj M))⟦c⟧) ∧
      Nonempty ((crystalPullback (schemeMap (prod.lift (q.hom ≫ v) p.hom))).obj K ≅
        (E S).obj M) ∧
      ZeroOver (avoiding _ {x | pointRange x ⊆ Set.range (prod.lift (q.hom ≫ v) p.hom).left}) K ∧
      (∀ U : T.obj.left.Opens,
        (∀ n, IsZeroOn ((homologyFunctor _ n).obj M).obj (p.hom.left ⁻¹ᵁ U)) →
        ZeroOver {x | pointRange x ⊆ (prod.snd : Q ⨯ T.obj ⟶ _).left ⁻¹ᵁ U} K) ∧
      ∃ η : K ⟶ (crystalPullback (schemeMap prod.snd)).obj ((E T).obj R),
        (crystalPullback _).IsUniversalArrowTo η := by
  obtain ⟨Q, v, N, hN, hQ, hv⟩ := exists_isImmersion_smoothProper Y.obj
  have hQ' : smoothSeparatedFiniteType k Q :=
    ⟨SmoothOfRelativeDimension.smooth N Q.hom, inferInstance, inferInstance⟩
  let P : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨Q ⨯ T.obj, smoothSeparated_prod hQ' T.property⟩
  let f : S ⟶ P := ObjectProperty.homMk (prod.lift (q.hom ≫ v) p.hom)
  let r : P ⟶ T := ObjectProperty.homMk prod.snd
  have : IsImmersion f.hom.left := isImmersion_lift q.hom p.hom v
  have : IsProper r.hom.left :=
    MorphismProperty.of_isPullback (P := @IsProper)
      (LanglandsSatake.isPullback_prod_left Q T.obj) hQ
  have : SmoothOfRelativeDimension N r.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := N)).of_isPullback
      (LanglandsSatake.isPullback_prod_left Q T.obj) hN
  have : SmoothOfRelativeDimension d p.hom.left :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := d)).of_isPullback
      (isPullback_left_of_isIso_lift q.hom p.hom) ‹_›
  obtain ⟨R, c, K, hR, hK, hz, hU, hη⟩ :=
    exists_universalArrow_immersion hE hloc hpull f r (prod.lift_snd _ _) N d hM
  exact ⟨Q, hQ', hQ, v, hv, R, c, K, hR, nonempty_iso_of_eq hK rfl, hz, hU,
    exists_universalArrow_of_eq hη rfl⟩

end SatakeTheory.MainEquivalence

end
