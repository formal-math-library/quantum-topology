import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.CrystalParts
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.OpenPieces
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.SmoothPieces

/-!
# A single local point gives a covector

Let `T` be a smooth proper scheme and `E` a crystal on `T × Z`.  A covector of `Z` with only one
local point belongs to the direct image of `E` if it belongs to the extensions by zero of `E` near
this point.

## Main results

* `SatakeTheory.MainEquivalence.exists_iso_of_distTriang`: multiples of `E` by the parts of a crystal.
* `SatakeTheory.MainEquivalence.isCharacteristic_of_localPoints`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory LanglandsTheory Pretriangulated
open DerivedGeometry.ClassicalPrestack (FunctorCovector ofFunctor)
open DerivedGeometry.Prestack (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {T Z : Over (Spec (CommRingCat.of k))} {E : SchemeCrystals (T ⊗ Z)} {γ : A →ₐ[k] End E}

/-- **Multiples by the parts of a crystal agree near the open part.** -/
theorem exists_iso_of_distTriang {P : SchemeCrystals (T ⊗ Z) ⥤ SchemeCrystals (T ⊗ Z)}
    [P.CommShift ℤ] [P.IsTriangulated] {β : ∀ K, A →ₐ[k] End (P.obj K)}
    (hβ : ∀ ⦃K K'⦄ (u : K ⟶ K') a, β K a ≫ P.map u = P.map u ≫ β K' a)
    (hP : ∀ K, IsMultiple K γ (β K)) {D : Triangle (SchemeCrystals T)}
    (hD : D ∈ distTriang (SchemeCrystals T)) {S : Set T.left} (hS : vanishesOff T S D.obj₁)
    {V : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType V.hom] [LocallyOfFiniteType Z.hom]
    (a : V ⟶ T) (ha : Disjoint (Set.range a.left) S) :
    ∃ e : (schemeInverse (a ▷ Z)).obj (P.obj ((schemeInverse (fst T Z)).obj D.obj₂)) ≅
        (schemeInverse (a ▷ Z)).obj (P.obj ((schemeInverse (fst T Z)).obj D.obj₃)),
      ∀ r, (schemeInverse (a ▷ Z)).map (β _ r) ≫ e.hom =
        e.hom ≫ (schemeInverse (a ▷ Z)).map (β _ r) := by
  obtain ⟨_, _⟩ := exists_isTriangulated_inverse ((Scheme.schemePoints (.of k)).map (fst T Z))
  obtain ⟨_, _⟩ := exists_isTriangulated_inverse ((Scheme.schemePoints (.of k)).map (a ▷ Z))
  have : LocallyOfFiniteType (V ⊗ Z).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst V.hom Z.hom ≫ V.hom))
  have h₀ : IsZero
      ((schemeInverse (a ▷ Z)).obj (P.obj ((schemeInverse (fst T Z)).obj D.obj₁))) := by
    refine isZero_schemeInverse (a ▷ Z) (S := (fst T Z).left ⁻¹' S) ?_
      ((hP _).vanishesOff (vanishesOff_inverseImage (fst T Z) hS))
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ hx
    refine ha.le_bot ⟨⟨(fst V Z).left x, ?_⟩, hx⟩
    exact congrArg (fun t => t.left x) (whiskerRight_fst a Z).symm
  have h₁ := (Triangle.isZero₁_iff_isIso₂ _ (((schemeInverse (fst T Z) ⋙ P) ⋙
    schemeInverse (a ▷ Z)).map_distinguished D hD)).1 h₀
  refine ⟨@asIso _ _ _ _ _ h₁, fun r => ?_⟩
  have h₂ := (schemeInverse (a ▷ Z)).congr_map (hβ ((schemeInverse (fst T Z)).map D.mor₂) r)
  rwa [Functor.map_comp, Functor.map_comp] at h₂

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsNoetherianRing A]
  [IsProper T.hom] [Smooth T.hom] [IsAffine Z.left] [Smooth Z.hom] {K : Type u} [Field K]
  [Algebra k K] [IsAlgClosed K] {χ : A →ₐ[k] CommAlgCat.of k K}
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj (.of k K)} {θ : FunctorCovector z}

/-- **A single local point gives a covector of the direct image**, if it belongs to the extensions
by zero of `E` near the point. -/
theorem isCharacteristic_of_localPoints (hline : IsCovectorFactor (projectiveLine k).hom)
    {M : SchemeCrystals Z} {β : A →ₐ[k] End M} {η : E ⟶ (schemeInverse (snd T Z)).obj M}
    (hη : (schemeInverse (snd T Z)).IsUniversalArrowTo η)
    (hγ : ∀ r, γ r ≫ η = η ≫ (schemeInverse (snd T Z)).map (β r))
    {s : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ T ⊗ Z} (hs : localPoints γ χ θ ⊆ {s})
    {ι : Type*} [Finite ι] {U : ι → T.left.Opens}
    (hU : ∀ j, IsAffineOpen (U j) ∧ Set.range (s ≫ fst T Z).left ⊆ U j) (hU' : ⨆ j, U j = ⊤)
    (h : ∀ (C V : Over (Spec (CommRingCat.of k))) (i : V ⟶ C) (a : V ⟶ T)
      (G : SchemeCrystals (C ⊗ Z)) (δ : A →ₐ[k] End G)
      (e : (schemeInverse (i ▷ Z)).obj G ≅ (schemeInverse (a ▷ Z)).obj E)
      (v : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ V ⊗ Z), IsAffine C.left →
        Smooth C.hom → IsClosedImmersion i.left → IsOpenImmersion a.left → v ≫ a ▷ Z = s →
        vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G →
        (∀ r, (schemeInverse (i ▷ Z)).map (δ r) ≫ e.hom =
          e.hom ≫ (schemeInverse (a ▷ Z)).map (γ r)) →
        (v ≫ i ▷ Z : (algSpec (CommRingCat.of k)).obj (.op (.of k K)) ⟶ C ⊗ Z) ∈
          characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ) :
    IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (.of k)).obj Z))
      (x := (⟨_, z⟩ : ((Scheme.schemePoints (.of k)).obj Z).Elements)) β χ θ := by
  have hZ : IsSeparatedFiniteType Z := ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨P, _, ε, _, hε, hP⟩ := exists_isMultiple γ
  obtain ⟨_, _⟩ := exists_isTriangulated_inverse ((Scheme.schemePoints (.of k)).map (fst T Z))
  let t : PrimeSpectrum K := default
  obtain ⟨p, hp, hx⟩ := exists_linePiece_of_affineCover IsCovectorFactor hline
    (fun _ _ _ _ => .prod) (x := (s ≫ fst T Z).left t) (fun j => ⟨(hU j).1, (hU j).2 ⟨t, rfl⟩⟩) hU'
  have hsp : Set.range (s ≫ fst T Z).left ⊆ Set.range p.incl := by
    rintro _ ⟨y, rfl⟩
    rwa [show y = t from Subsingleton.elim (α := PrimeSpectrum K) y t]
  have ho : IsOpen (Set.range p.incl) := p.incl.isOpenEmbedding.isOpen_range
  obtain ⟨D, hD, hM, h₁, h₃⟩ := exists_distTriang_of_isOpen ho
    (CoarseFunctor.unitObject ((schemeDeRham k).obj T) : SchemeCrystals T)
  have h₂ : IsMultiple ((schemeInverse (fst T Z)).obj D.obj₂) γ γ := by
    rw [hM]
    exact isMultiple_unitObject.of_iso_left (eqToIso (CoarseFunctor.hoPull_obj_unitObject _).symm)
  obtain ⟨i₀, hi₀⟩ := h₂.exists_iso (hP _)
  -- the part on the complement has no covector
  have h₄ : ¬ IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z))
      (ε ((schemeInverse (fst T Z)).obj (D.obj₁⟦(1 : ℤ)⟧))) χ θ := fun h => by
    obtain ⟨s', hs', hr⟩ := exists_mem_localPoints hZ ho.isClosed_compl (hP _) hline
      (vanishesOff_shift ho.isClosed_compl h₁ 1) h
    obtain rfl : s' = s := hs hs'
    exact hr ⟨t, rfl⟩ (hsp ⟨t, rfl⟩)
  -- the part on the piece has one
  have h₅ : IsDirectImageCovector ((Scheme.schemePoints (.of k)).map (snd T Z))
      (ε ((schemeInverse (fst T Z)).obj D.obj₃)) χ θ := by
    refine isDirectImageCovector_of_piece hZ (hP _) p h₃ hs hsp
      fun C V i a G δ e v hC hC' hi ha har hv hG he => ?_
    have : LocallyOfFiniteType V.hom := by
      rw [← Over.w a]
      infer_instance
    obtain ⟨e₁, he₁⟩ := exists_iso_of_distTriang hε hP hD h₁ a
      (disjoint_compl_right.mono_left har)
    refine h C V i a G δ (e ≪≫ e₁.symm ≪≫ (schemeInverse (a ▷ Z)).mapIso i₀.symm) v hC hC' hi ha hv
      hG fun r => ?_
    have h₆ : ε _ r ≫ i₀.inv = i₀.inv ≫ γ r := by
      rw [Iso.eq_inv_comp, ← reassoc_of% hi₀, i₀.hom_inv_id, Category.comp_id]
    have h₇ := (schemeInverse (a ▷ Z)).congr_map h₆
    have h₈ := (Iso.eq_inv_comp e₁).2 ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq e₁).2
      (he₁ r).symm))
    rw [Functor.map_comp, Functor.map_comp] at h₇
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, ← h₇,
      reassoc_of% he r, reassoc_of% h₈]
  rw [← isDirectImageCovector_iff hη hγ, isDirectImageCovector_iff_of_iso i₀ hi₀]
  exact (h₅.of_distTriang (exists_schemeImage (snd T Z) hZ)
    ((schemeInverse (fst T Z) ⋙ P).map_distinguished _ (rot_of_distTriang D hD)) (hε _)
      (hε _)).resolve_right h₄

end SatakeTheory.MainEquivalence

end
