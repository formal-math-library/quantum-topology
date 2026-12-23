import Canon.Lemmas.ModularExtension.Mext.IsingMinimal
import Canon.Lemmas.ModularExtension.Mext.BosonDecomposition
import Canon.Lemmas.ModularExtension.Mext.SVecEmbedding
import Canon.Lemmas.ModularExtension.Mext.ProductCharge
import Canon.Lemmas.TensorCat.LocalModule.FreeCentralize
import Canon.ModularExtension.Product
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.TensorCat.FPGauss.Phase
import Canon.Lemmas.TensorCat.LocalBridge.Equivalence

/-!
# Diagonal condensations of minimal extensions of slightly degenerate categories

Let `ι : C ⥤ M` be a minimal extension of a braided fusion category whose transparent simple
objects are the unit object and a fermion `ψ`, `ι' : sVec ⥤ K` a minimal extension of super
vector spaces, and `A` the algebra on `𝟙 ⊕ T (ι ψ, ι' f)` in a Deligne product of `M` and `K`.
The free module functor of `c ↦ T (ι c, 𝟙)` to the local `A`-modules is a minimal extension of
`C`, and the phase of the Gauss sum of the local modules is the product of those of `M` and
`K`.

* `TensorCat.LocalMod.nonempty_freeFunctor_iso`: a functor to the local modules with generators
  is the free module functor.
* `TensorCat.ProjMod.isMinimalExtension_centralRevCentralizer`: the second central functor as
  a minimal extension.
* `TensorCat.IsMinimalExtension.freeFunctor_diagonal`: the free module functor as a minimal
  extension.
* `TensorCat.IsDiagonalCondensation.isMinimalExtension_of_transparent`,
  `TensorCat.IsDiagonalCondensation.gaussPhase_eq_mul`: the two facts for any diagonal
  condensation.
-/

open CategoryTheory MonoidalCategory Limits MonObj

universe u u₁ u₂ u₃

namespace TensorCat

/-- A functor to the local modules, with a natural family of morphisms from `G d` to its values
that induce isomorphisms from the free modules, is the free module functor of `G`. -/
theorem LocalMod.nonempty_freeFunctor_iso {C : Type u₁} [Category.{0} C] [MonoidalCategory C]
    [BraidedCategory C] {A : C} [MonObj A] [IsCommMonObj A] {D : Type u₂} [Category.{0} D]
    (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A) (F : D ⥤ LocalMod A)
    (g : ∀ d, G.obj d ⟶ (F.obj d).X)
    (hg : ∀ {X Y : D} (f : X ⟶ Y), G.map f ≫ g Y = g X ≫ (F.map f).1)
    (hiso : ∀ d, IsIso (g d ▷ A ≫ (F.obj d).act)) : Nonempty (freeFunctor G h ≅ F) := by
  have hc : ∀ d, IsIso (freeFunctorDesc G h (F.obj d) (g d)) := fun d => by
    refine isIso_of_isIso_underlying _ ?_
    have h1 : IsIso ((freeFunctorObjIso G h d).hom ≫
        (freeFunctorDesc G h (F.obj d) (g d)).1) := by
      rw [freeFunctorObjIso_hom_desc]
      exact hiso d
    exact IsIso.of_isIso_comp_left (freeFunctorObjIso G h d).hom _
  refine ⟨NatIso.ofComponents (fun d => @asIso _ _ _ _ _ (hc d)) fun {X Y} f => ?_⟩
  apply freeFunctor_hom_ext
  simp only [asIso_hom, comp_val, freeFunctorGen_map_assoc, freeFunctorGen_desc,
    freeFunctorGen_desc_assoc]
  exact hg f

/-- The second central functor, to the centralizer of the image of the central functor with the
reverse braiding, is a minimal extension of its source when the free module functor is full and
faithful on the values of `G`, the centralizer is a non-degenerate fusion category and the
objects of the centralizer that centralize the images of the transparent objects are values of
the second central functor. -/
theorem ProjMod.isMinimalExtension_centralRevCentralizer {C : Type u₁} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] {A : C} [MonObj A] [IsCommMonObj A]
    [IsFusion ℂ (centralizer (central A).essImage).FullSubcategory]
    (hK : HasTrivialMugerCenter (centralizer (central A).essImage).FullSubcategory)
    {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
    [BraidedCategory B] (G : B ⥤ C) [G.Braided] [G.Additive] [G.Linear ℂ]
    (h : ∀ c, Centralize (G.obj c) A) [(G ⋙ free A).Full] [(G ⋙ free A).Faithful]
    (hmin : ∀ Z : DrinfeldCenter (ProjMod A), centralizer (central A).essImage Z →
      (∀ t : B, mugerCenter B t → Centralize Z ((centralRev G h).obj t)) →
        ∃ c : B, Nonempty (Z ≅ (centralRev G h).obj c)) :
    IsMinimalExtension (centralRevCentralizer G h) where
  isFusion := inferInstanceAs (IsFusion ℂ (centralizer (central A).essImage).FullSubcategory)
  hasTrivialMugerCenter := RevBraided.hasTrivialMugerCenter_iff.2 hK
  additive := SubcategoryLift.additive _ (centralRev G h) _
  linear := SubcategoryLift.linear _ (centralRev G h) _
  full :=
    haveI := centralRev_full G h
    inferInstanceAs ((centralizer (central A).essImage).lift (centralRev G h)
      (centralizer_essImage_centralRev G h)).Full
  faithful :=
    haveI := centralRev_faithful G h
    inferInstanceAs ((centralizer (central A).essImage).lift (centralRev G h)
      (centralizer_essImage_centralRev G h)).Faithful
  centralizer_map_mugerCenter := by
    ext X
    constructor
    · intro hX
      let X' : (centralizer (central A).essImage).FullSubcategory := X
      obtain ⟨c, ⟨e⟩⟩ := hmin X'.obj X'.property fun t ht =>
        Centralize.map (centralizer (central A).essImage).ι
          ((RevBraided.centralize_iff _ _).1 (hX _ ((mugerCenter B).prop_map_obj _ ht)))
      exact ⟨c, ⟨(centralizer (central A).essImage).isoMk e.symm⟩⟩
    · rintro ⟨c, ⟨e⟩⟩ Y ⟨t, ht, ⟨e'⟩⟩
      exact ((Centralize.map (centralRevCentralizer G h)
        ((mugerCenter_iff B).1 ht c).symm).of_iso_left e).of_iso_right e'

variable {C : Type u} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {ι : C ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] {ψ : C}

section Free

variable {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {T : M × K ⥤ P} [T.Monoidal]

/-- **The free module functor to the local modules over the diagonal algebra is a minimal
extension.** -/
theorem IsMinimalExtension.freeFunctor_diagonal (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hψm : mugerCenter C ψ) (eψ : ψ ⊗ ψ ≅ 𝟙_ C)
    (hψ : ∀ c : C, Simple c → mugerCenter C c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ ψ))
    (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T) (A : P) [MonObj A] [IsCommMonObj A]
    (h : ∀ c : C, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, ι'.obj SVec.fermion)))
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (φ : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (hφ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    letI := Functor.constUnitMonoidalB C (D := K)
    letI := prodConstCompBraided ι T hT'
    IsMinimalExtension (LocalMod.freeFunctor
      (Functor.prod' ι ((Functor.const C).obj (𝟙_ K)) ⋙ T) h) := by
  have := hι.isFusion
  have := hι'.isFusion
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι.faithful
  have hP : IsFusion ℂ P := hT.isFusion
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hM : HasTrivialMugerCenter P :=
    hasTrivialMugerCenter_of_isDeligneProduct hT hT' hι.hasTrivialMugerCenter
      hι'.hasTrivialMugerCenter
  have : IsIdempotentComplete P :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := ℂ)
  let _ := Functor.constUnitMonoidalB C (D := K)
  let _ := prodConstCompBraided ι T hT'
  let G : C ⥤ P := Functor.prod' ι ((Functor.const C).obj (𝟙_ K)) ⋙ T
  have hGa : G.Additive := hT.additive_prod'_const_comp ι (𝟙_ K)
  have hGl : G.Linear ℂ := hT.linear_prod'_const_comp ι (𝟙_ K)
  have hs : Simple (𝟙_ K) := IsFusion.simple_unit ℂ K
  have : G.Full := hT.full_prod'_const_comp ι (𝟙_ K)
    fun g => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ _ hs g
  have : G.Faithful := hT.faithful_prod'_const_comp ι (𝟙_ K) (id_nonzero _)
  have hbos := IsBosonSum.of_binaryBicone hb e hη φ hφ
  have hf : (G ⋙ ProjMod.free A).Full := by
    refine hbos.full_comp_free G fun c c' g => ?_
    have h0 : ∀ t : 𝟙_ K ⟶ 𝟙_ K ⊗ ι'.obj SVec.fermion, t = 0 := fun t => by
      rw [← cancel_mono (λ_ (ι'.obj SVec.fermion)).hom,
        hι'.hom_unit_fermion_eq_zero (t ≫ (λ_ _).hom), zero_comp]
    have hq : g ≫ Functor.LaxMonoidal.μ T (ι.obj c', 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion) = 0 :=
      hT.eq_zero_of_forall_right_eq_zero (X := ι.obj c) (X' := ι.obj c' ⊗ ι.obj ψ) h0 _
    rw [← cancel_mono (Functor.LaxMonoidal.μ T (ι.obj c', 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion)),
      hq, zero_comp]
  have hff : (G ⋙ ProjMod.free A).Faithful := hbos.faithful_comp_free G
  obtain ⟨-, hKf, hKM⟩ := ProjMod.factorization_central ℂ hM hA
  have hmin : IsMinimalExtension (ProjMod.centralRevCentralizer G h) :=
    ProjMod.isMinimalExtension_centralRevCentralizer hKM G h fun Z hZ hZt =>
      hbos.exists_iso_centralRev_of_centralize G h eψ
        (fun S hS h1 h2 => hbos.exists_free_iso_of_simple_of_centralize hT' hT hι hψ eψ hι' hS
          h1 h2) hZ (hZt ψ hψm)
  obtain ⟨F, hFb, hFe, hFa, hFl, t, -⟩ :=
    LocalMod.isEquivalentExtension_freeFunctor_centralRevCentralizer G h hA.2.1
  let E := F.asEquivalence
  let _ : E.functor.Braided := hFb
  let _ : E.inverse.Braided := inverseBraided E
  have : E.functor.Additive := hFa
  have : E.functor.Linear ℂ := hFl
  exact ((hmin.of_iso t.symm).comp_equivalence E.inverse).of_iso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _)

end Free

variable {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z] {j : C ⥤ Z} [j.Braided]

/-- **A diagonal condensation along a transparent fermion is a minimal extension.** -/
theorem IsDiagonalCondensation.isMinimalExtension_of_transparent (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') (hψm : mugerCenter C ψ) (eψ : ψ ⊗ ψ ≅ 𝟙_ C)
    (hψ : ∀ c : C, Simple c → mugerCenter C c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ ψ))
    (hd : IsDiagonalCondensation ι ι' j ψ) : IsMinimalExtension j := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩, H, hHb, _, hHa, hHl, u, -, hiso⟩ := hd
  have h : ∀ c : C, Centralize (T.obj (ι.obj c, 𝟙_ K)) A := fun c =>
    ((IsBosonSum.of_binaryBicone hb e hη φ hφ).centralize (hT'.centralize_obj_obj
      (Centralize.map ι ((mugerCenter_iff C).1 hψm c)) (centralize_unit_right _))).symm
  let _ := Functor.constUnitMonoidalB C (D := K)
  let _ := prodConstCompBraided ι T hT'
  let G := Functor.prod' ι ((Functor.const C).obj (𝟙_ K)) ⋙ T
  have hF := hι.freeFunctor_diagonal hι' hψm eψ hψ hT hT' A h hA b hb e hη φ hφ
  obtain ⟨t⟩ := LocalMod.nonempty_freeFunctor_iso G h (j ⋙ H) (fun c => u.app c)
    (fun f => u.naturality f) hiso
  have hjH : IsMinimalExtension (j ⋙ H) := hF.of_iso t
  let E := H.asEquivalence
  let _ : E.functor.Braided := hHb
  let _ : E.inverse.Braided := inverseBraided E
  have : E.functor.Additive := hHa
  have : E.functor.Linear ℂ := hHl
  exact (hjH.comp_equivalence E.inverse).of_iso
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j E.unitIso.symm ≪≫ j.rightUnitor)

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [IsFusion ℂ C] [ι.Braided] [ι'.Braided]
  [j.Braided] in
/-- **The phase of a diagonal condensation is the product of the phases.** -/
theorem IsDiagonalCondensation.gaussPhase_eq_mul [ι.Monoidal] [j.Monoidal] [IsFusion ℂ M]
    [IsFusion ℂ K] [IsFusion ℂ Z] (hM : HasTrivialMugerCenter M)
    (hK : HasTrivialMugerCenter K) (hd : IsDiagonalCondensation ι ι' j ψ) :
    gaussPhase Z = gaussPhase M * gaussPhase K := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA, -, H, hHb, _, hHa, hHl,
    -⟩ := hd
  have hP : IsFusion ℂ P := hT.isFusion
  let _ : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  have hPM : HasTrivialMugerCenter P := hasTrivialMugerCenter_of_isDeligneProduct hT hT' hM hK
  have hL : IsFusion ℂ (LocalMod A) := LocalMod.isFusion_of_isNondegenerate ℂ hPM hA
  have hE : IsBraidedEquivalent ℂ Z (LocalMod A) :=
    ⟨H, hHb, IsTensorFunctor.of_isEquivalence H, ‹_›⟩
  rw [hE.gaussPhase_eq, gaussPhase_localMod hPM hA,
    hT.gaussPhase_eq_mul hT']

end TensorCat
