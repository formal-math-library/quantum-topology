import Canon.Other.Proofs.Category.Fusion.PseudoUnitary
import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Other.Proofs.Lemmas.Category.Condensation.Morphisms
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.PairHom
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.Condensation
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVector
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Lift
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Image

/-!
# The extension obtained by stacking

Let `G` exhibit a Deligne product of the carriers of a minimal modular extension `M` of `B` and of
one of super vector spaces, and let `F` condense the pair of fermions to a modular category `P`.
Then `X ↦ X ⊠ 𝟙` followed by condensation embeds `B` in `P` as the centralizer of its Müger
centre, so `P` is a stacking of the two extensions.
-/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v v' v₁ v₂ u u' u₁ u₂

section Pairs

variable {C₁ : Type u₁} [Category.{v₁} C₁] [MonoidalCategory C₁] [BraidedCategory C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [MonoidalCategory C₂] [BraidedCategory C₂]
  {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q]
  {G : C₁ × C₂ ⥤ Q} [G.Monoidal]
  (hβ : ∀ X Y : C₁ × C₂,
    μ G X Y ≫ G.map (X := X ⊗ Y) (Y := Y ⊗ X) ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) =
      (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X)

include hβ

/-- A functor on pairs which carries pairs of braidings to braidings carries pairs of double
braidings to double braidings. -/
theorem μ_comp_map_monodromy_pair (X Y : C₁ × C₂) :
    μ G X Y ≫ G.map (Prod.mkHom ((β_ X.1 Y.1).hom ≫ (β_ Y.1 X.1).hom)
        ((β_ X.2 Y.2).hom ≫ (β_ Y.2 X.2).hom) : X ⊗ Y ⟶ X ⊗ Y) =
      ((β_ (G.obj X) (G.obj Y)).hom ≫ (β_ (G.obj Y) (G.obj X)).hom) ≫ μ G X Y := by
  calc _ = μ G X Y ≫ G.map (Prod.mkHom (β_ X.1 Y.1).hom (β_ X.2 Y.2).hom : X ⊗ Y ⟶ Y ⊗ X) ≫
        G.map (Prod.mkHom (β_ Y.1 X.1).hom (β_ Y.2 X.2).hom : Y ⊗ X ⟶ X ⊗ Y) := by
        rw [← G.map_comp]; rfl
    _ = _ := by
        have h₁ := hβ X Y
        have h₂ := hβ Y X
        rw [reassoc_of% h₁, h₂, Category.assoc]

/-- Pairs that centralize each other componentwise have images that centralize each other. -/
theorem centralizes_obj_pair {X Y : C₁ × C₂} (h₁ : Centralizes X.1 Y.1)
    (h₂ : Centralizes X.2 Y.2) : Centralizes (G.obj X) (G.obj Y) := by
  have h := μ_comp_map_monodromy_pair hβ X Y
  rw [h₁, h₂] at h
  unfold Centralizes
  rw [← cancel_mono (μ G X Y), ← h, Category.id_comp]
  exact (congrArg (μ G X Y ≫ ·) (G.map_id (X ⊗ Y))).trans (Category.comp_id _)

end Pairs

namespace MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]

/-- An object centralizing the image of a transparent fermion lies in the image of `B`. -/
theorem mem_essImage_of_centralizes (M : MinimalModularExtension B)
    (hB : HasSuperVectorMuegerCentre B) {f : B} (hf : IsFermion f) (hfc : muegerCentre B f)
    {X : M.carrier} (hX : Centralizes X (M.incl.obj f)) : M.incl.essImage X := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  obtain ⟨f₀, -, -, hall⟩ := hB
  have hf₀ : Nonempty (f ≅ f₀) := (hall f hf.simple hfc).resolve_left
    fun ⟨e⟩ => Test.not_isFermion_of_iso_unit e hf
  rw [← M.centralizer_eq]
  rintro Y ⟨Z, hZ, ⟨e⟩⟩
  refine Centralizes.of_iso_right e ?_
  obtain ⟨n, s, hs, b, ⟨hb⟩, ⟨i⟩⟩ := IsSemisimpleCategory.isSemisimpleObject Z
  refine Centralizes.of_iso_right (M.incl.mapIso i.symm) ?_
  refine Centralizes.of_isBilimit_right (b := M.incl.mapBicone b)
    (isBilimitOfPreserves M.incl hb) fun j => ?_
  have hj : muegerCentre B (s j) := (muegerCentre B).prop_of_retract
    ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp [b.ι_π]⟩ hZ
  rcases hall (s j) (hs j) hj with h | h
  · exact (Centralizes.unit_right X).of_iso_right
      (Functor.Monoidal.εIso M.incl ≪≫ M.incl.mapIso h.some.symm)
  · exact hX.of_iso_right (M.incl.mapIso (hf₀.some ≪≫ h.some.symm))

variable {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]
  (M : MinimalModularExtension B) (N : MinimalModularExtension E) {f : B} {g : E}
  {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [IsFusionCategory ℂ Q]
  [BraidedCategory Q] [RibbonCategory Q]
  {G : M.carrier × N.carrier ⥤ Q} [G.Monoidal]

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [IsFusionCategory ℂ E]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [IsFusionCategory ℂ Q]
  [RibbonCategory Q] [Abelian Q] [Linear ℂ Q] in
/-- The first factor lands in the centralizer of the pair of fermions. -/
theorem centralizer_firstFactor
    (hβ : ∀ X Y : M.carrier × N.carrier,
      μ G X Y ≫ G.map (X := X ⊗ Y) (Y := Y ⊗ X) ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) =
        (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X)
    (hfc : muegerCentre B f) (X : B) :
    centralizer (ObjectProperty.singleton (G.obj (M.incl.obj f, N.incl.obj g)))
      ((M.incl ⋙ firstFactor M.carrier N.carrier ⋙ G).obj X) := by
  intro Y hY
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
  exact centralizes_obj_pair hβ ((muegerCentre_iff.1 hfc X).symm.map M.incl)
    (Centralizes.unit_right _).symm

omit [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [IsFusionCategory ℂ B]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [IsFusionCategory ℂ E]
  [BraidedCategory Q] [RibbonCategory Q] in
/-- In a Deligne product of the carriers, morphisms between objects `X ⊠ Y` and `X' ⊠ Y'` vanish
when there are none between `Y` and `Y'`. -/
theorem hom_eq_zero_of_snd (hG : IsDeligneProduct ℂ (Functor.curry.obj G))
    {a b : M.carrier × N.carrier} (h : ∀ t : a.2 ⟶ b.2, t = 0) (t : G.obj a ⟶ G.obj b) : t = 0 := by
  obtain ⟨x, rfl⟩ := (pairTensorHom_bijective hG a b).2 t
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul p q => simp [h q]
  | add x y hx hy => simp [hx, hy]

variable {P : Type u} [Category.{v} P] [Abelian P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] [RigidCategory P] [BraidedCategory P]
  [IsFusionCategory ℂ P]
  {F : (centralizer (ObjectProperty.singleton
    (G.obj (M.incl.obj f, N.incl.obj g)))).FullSubcategory ⥤ P} [F.Braided] [F.Additive]
  [F.Linear ℂ]

/-- Condensing the pair of fermions, the first factor embeds `B` fully faithfully, linearly and
braidedly onto the centralizer of the image of its Müger centre. -/
theorem exists_stackedEmbedding (hB : HasSuperVectorMuegerCentre B) (hE : IsSuperVectorCategory E)
    (hf : IsFermion f) (hfc : muegerCentre B f) (hg : IsFermion g)
    (hG : letI := M.ribbon; letI := N.ribbon; IsRibbonDeligneProduct ℂ G)
    (hF : IsCondensation ℂ (G.obj (M.incl.obj f, N.incl.obj g)) F) :
    ∃ (J : B ⥤ (centralizer (ObjectProperty.singleton
        (G.obj (M.incl.obj f, N.incl.obj g)))).FullSubcategory) (_ : J.Braided)
      (i : J ⋙ (centralizer _).ι ≅ M.incl ⋙ firstFactor M.carrier N.carrier ⋙ G),
      NatTrans.IsMonoidal i.hom ∧ (J ⋙ F).Additive ∧ (J ⋙ F).Linear ℂ ∧ (J ⋙ F).Full ∧
        (J ⋙ F).Faithful ∧
        centralizer ((muegerCentre B).map (J ⋙ F)) = (J ⋙ F).essImage := by
  classical
  let := M.ribbon
  let := N.ribbon
  have hβ := hG.map_braiding
  have hD := hG.isDeligneProduct
  have := Abelian.hasFiniteBiproducts (C := B)
  have := Abelian.hasFiniteBiproducts (C := P)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := B)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := P)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have hgψ := hg.simple
  have hg1 : ¬ Nonempty (g ≅ 𝟙_ E) := fun ⟨e⟩ => Test.not_isFermion_of_iso_unit e hg
  have hfM := M.isFermion_incl_obj hf
    (have := hf.simple; finrank_endomorphism_simple_eq_one ℂ f)
  have hgN := N.isFermion_incl_obj hg (finrank_endomorphism_simple_eq_one ℂ g)
  have hfi : IsInvertibleObject (M.incl.obj f) := ⟨_, hfM.tensor_self, hfM.tensor_self⟩
  have hgi : IsInvertibleObject (N.incl.obj g) := ⟨_, hgN.tensor_self, hgN.tensor_self⟩
  have := simple_unit ℂ (C := N.carrier)
  have := hgN.simple
  have : HasScalarEnd_o ℂ (𝟙_ N.carrier) :=
    HasScalarEnd_o.of_finrank ℂ (IsFusionCategory.finrank_end_unit (k := ℂ) (C := N.carrier))
  let φ := G.obj (M.incl.obj f, N.incl.obj g)
  let K := centralizer (ObjectProperty.singleton φ)
  let T : B ⥤ Q := M.incl ⋙ firstFactor M.carrier N.carrier ⋙ G
  have hT : ∀ X, K (T.obj X) := M.centralizer_firstFactor N hβ hfc
  let instM := liftMonoidal K T hT
  let J := K.lift T hT
  have hTb : ∀ X Y : B, μ T X Y ≫ T.map (β_ X Y).hom =
      (β_ (T.obj X) (T.obj Y)).hom ≫ μ T Y X := fun X Y => by
    have h := hβ (M.incl.obj X, 𝟙_ N.carrier) (M.incl.obj Y, 𝟙_ N.carrier)
    have hμT : ∀ X Y : B, μ T X Y =
        μ G (M.incl.obj X, 𝟙_ N.carrier) (M.incl.obj Y, 𝟙_ N.carrier) ≫
          G.map (Prod.mkHom (μ M.incl X Y) (λ_ (𝟙_ N.carrier)).hom) := fun X Y => by
      simp only [T, Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Category.assoc,
        Functor.comp_map, ← G.map_comp]
      refine congrArg (μ G _ _ ≫ ·) (congrArg G.map (Prod.ext ?_ ?_))
      · change 𝟙 _ ≫ μ M.incl X Y = μ M.incl X Y
        exact Category.id_comp _
      · change (λ_ (𝟙_ N.carrier)).hom ≫ 𝟙 _ = (λ_ (𝟙_ N.carrier)).hom
        exact Category.comp_id _
    rw [hμT, hμT]
    change (μ G (M.incl.obj X, 𝟙_ N.carrier) (M.incl.obj Y, 𝟙_ N.carrier) ≫
      G.map (Prod.mkHom (μ M.incl X Y) (λ_ (𝟙_ N.carrier)).hom)) ≫ G.map
          (Prod.mkHom (M.incl.map (β_ X Y).hom) (𝟙 (𝟙_ N.carrier))) =
      (β_ (G.obj (M.incl.obj X, 𝟙_ N.carrier)) (G.obj (M.incl.obj Y, 𝟙_ N.carrier))).hom ≫ _
    rw [Category.assoc]
    rw [← reassoc_of% h, ← G.map_comp, ← G.map_comp]
    refine congrArg (μ G _ _ ≫ ·) (congrArg G.map (Prod.ext ?_ ?_))
    · exact Functor.LaxBraided.braided X Y
    · simp [← unitors_equal]
  let _ : J.Braided := { instM with braided := fun X Y => K.hom_ext (hTb X Y) }
  obtain ⟨_, _, -⟩ := hD.isRightExactBilinear.rightExactLinear_right (𝟙_ N.carrier)
  have hTmap : ∀ {X Y : B} (h : X ⟶ Y),
      T.map h = ((Functor.curry.obj G).flip.obj (𝟙_ N.carrier)).map (M.incl.map h) :=
    fun h => rfl
  have : J.Additive := ⟨fun {X Y a b} => K.hom_ext (by
    change T.map (a + b) = T.map a + T.map b
    simp only [hTmap, Functor.map_add]
    rfl)⟩
  have : J.Linear ℂ := ⟨fun {X Y} a c => K.hom_ext (by
    change T.map (c • a) = c • T.map a
    simp only [hTmap, Functor.map_smul]
    rfl)⟩
  have hself := hF.centralizer_self
  let φ' : K.FullSubcategory := ⟨φ, hself⟩
  obtain ⟨eu⟩ := hF.1
  obtain ⟨u, hu, -, hbij⟩ := hF.exists_trivialisation hself (K.isoMk eu)
  have hzero : ∀ {X Y : B} (t : J.obj X ⟶ J.obj Y ⊗ φ'), t = 0 := fun {X Y} t => by
    refine K.hom_ext ?_
    change t.hom = 0
    apply (cancel_mono (μ G (M.incl.obj Y, 𝟙_ N.carrier) (M.incl.obj f, N.incl.obj g))).1
    refine (M.hom_eq_zero_of_snd N hD (fun q => ?_) _).trans zero_comp.symm
    refine (cancel_mono (λ_ (N.incl.obj g)).hom).1 ?_
    rw [zero_comp]
    by_contra h0
    let q₀ : 𝟙_ N.carrier ⟶ N.incl.obj g := q ≫ (λ_ (N.incl.obj g)).hom
    have : IsIso q₀ := isIso_of_hom_simple h0
    exact Test.not_isFermion_of_iso_unit (asIso q₀).symm hgN
  have : (J ⋙ F).Faithful := ⟨fun {X Y} a b hab => M.incl.map_injective <| sub_eq_zero.1 <| by
    have h1 : J.map a = J.map b := congrArg Prod.fst
      ((hbij (J.obj X) (J.obj Y)).1 (a₁ := (J.map a, 0)) (a₂ := (J.map b, 0))
        (by simpa [condensedTerm] using hab))
    have h2 : T.map a = T.map b := congrArg (fun t => t.hom) h1
    have h3 : (M.incl.map a - M.incl.map b) ⊗ₜ[ℂ] 𝟙 (𝟙_ N.carrier) = 0 :=
      (pairTensorHom_bijective hD (M.incl.obj X, 𝟙_ N.carrier) (M.incl.obj Y, 𝟙_ N.carrier)).1 <| by
        rw [TensorProduct.sub_tmul, map_sub, map_zero, pairTensorHom_tmul, pairTensorHom_tmul]
        exact sub_eq_zero.2 h2
    let ev : (𝟙_ N.carrier ⟶ 𝟙_ N.carrier) →ₗ[ℂ] ℂ :=
      { toFun := endScalar ℂ
        map_add' := endScalar_add
        map_smul' := endScalar_smul }
    have h4 := congrArg (TensorProduct.rid ℂ _ ∘ TensorProduct.map LinearMap.id ev) h3
    simpa [ev, endScalar_id] using h4⟩
  have : (J ⋙ F).Full := ⟨fun {X Y} t => by
    obtain ⟨⟨x, y⟩, hxy⟩ := (hbij (J.obj X) (J.obj Y)).2 t
    obtain ⟨z, hz⟩ := (pairTensorHom_bijective hD (M.incl.obj X, 𝟙_ N.carrier)
      (M.incl.obj Y, 𝟙_ N.carrier)).2 x.hom
    obtain ⟨p, hp⟩ : ∃ p, z = p ⊗ₜ[ℂ] 𝟙 (𝟙_ N.carrier) := by
      clear hz
      induction z using TensorProduct.induction_on with
      | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
      | tmul p q =>
        refine ⟨endScalar ℂ q • p, ?_⟩
        conv_lhs => rw [← endScalar_smul_id (k := ℂ) q]
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      | add z w hz hw =>
        obtain ⟨p, rfl⟩ := hz
        obtain ⟨q, rfl⟩ := hw
        exact ⟨p + q, (TensorProduct.add_tmul p q _).symm⟩
    obtain ⟨r, hr⟩ := M.incl.map_surjective p
    refine ⟨r, Eq.trans ?_ hxy⟩
    have hx : x = J.map r := K.hom_ext (by rw [← hz, hp, ← hr, pairTensorHom_tmul]; rfl)
    rw [condensedHom_apply, hzero y, hx]
    simp [condensedTerm]⟩
  refine ⟨J, inferInstance, Iso.refl _, ?_, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · constructor
    · rw [Functor.LaxMonoidal.comp_ε]
      simp only [Iso.refl_hom, NatTrans.id_app, Category.comp_id]
      exact Category.id_comp _
    · intro X Y
      rw [Functor.LaxMonoidal.comp_μ]
      simp only [Iso.refl_hom, NatTrans.id_app, id_tensorHom_id, Category.comp_id]
      exact (Category.id_comp _).trans (Category.id_comp _).symm
  ext Y
  constructor
  · intro hY
    -- the embedding is closed under sums, and every summand of `Y` lies in its image
    obtain ⟨n, s, hs, b, ⟨hb⟩, ⟨i⟩⟩ := IsSemisimpleCategory.isSemisimpleObject Y
    suffices hall : ∀ j, (J ⋙ F).essImage (s j) by
      choose Z eZ using hall
      refine ⟨⨁ Z, ⟨(J ⋙ F).mapBiproduct Z ≪≫
        biproduct.mapIso (fun j => (eZ j).some) ≪≫ (biproduct.uniqueUpToIso _ hb).symm ≪≫ i.symm⟩⟩
    intro j
    have := hs j
    have hW : IsInvertibleObject ((J ⋙ F).obj f) := by
      obtain ⟨ef⟩ := hf.tensor_self
      exact ⟨_, ⟨Functor.Monoidal.μIso (J ⋙ F) f f ≪≫ (J ⋙ F).mapIso ef ≪≫
        (Functor.Monoidal.εIso (J ⋙ F)).symm⟩, ⟨Functor.Monoidal.μIso (J ⋙ F) f f ≪≫
        (J ⋙ F).mapIso ef ≪≫ (Functor.Monoidal.εIso (J ⋙ F)).symm⟩⟩
    have hc : Centralizes (s j) ((J ⋙ F).obj f) :=
      (((hY ((J ⋙ F).obj f) ⟨f, hfc, ⟨Iso.refl _⟩⟩).of_iso_left i).symm.of_retract_right
        ⟨b.ι j, b.π j, by simp [b.ι_π]⟩).symm
    obtain ⟨X, ⟨r⟩⟩ := hF.2.1 (s j)
    -- a pair of simple objects of the centralizer maps nontrivially to the summand
    obtain ⟨ε₀, hε₀⟩ := exists_equiv_simpleClass hD
    obtain ⟨m, idx, p, q, hpq⟩ := (isSplittingFamily_simpleRep ℂ (C := Q)).exists_sum_eq_id X.obj
    have hmem : ∀ l, q l ≠ 0 → K (idx l).rep := fun l hl => by
      have := mono_of_nonzero_from_simple hl
      obtain ⟨ρ', hρ'⟩ := exists_retraction_of_simple (q l)
      exact K.prop_of_retract ⟨q l, ρ', hρ'⟩ X.property
    obtain ⟨Z, hZK, t, ht⟩ : ∃ (x : SimpleClass M.carrier × SimpleClass N.carrier)
        (h : K (pairObj G x)), ∃ t : F.obj ⟨pairObj G x, h⟩ ⟶ s j, t ≠ 0 := by
      by_contra! hno
      refine id_nonzero (s j) ?_
      rw [← r.retract]
      have : r.r = 0 := by
        let p' : ∀ l, (h : K (idx l).rep) → (X ⟶ ⟨(idx l).rep, h⟩) := fun l h =>
          ObjectProperty.homMk (p l)
        let q' : ∀ l, (h : K (idx l).rep) → ((⟨(idx l).rep, h⟩ : K.FullSubcategory) ⟶ X) :=
          fun l h => ObjectProperty.homMk (q l)
        have hid : 𝟙 X = ∑ l, if h : K (idx l).rep then p' l h ≫ q' l h else 0 := by
          refine K.hom_ext ?_
          change 𝟙 X.obj = K.ι.map _
          rw [Functor.map_sum, ← hpq]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs with h
          · rfl
          · have : q l = 0 := by_contra fun hl => h (hmem l hl)
            simp [this]
        rw [← Category.id_comp r.r, ← F.map_id, hid, F.map_sum, Preadditive.sum_comp]
        refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs with h
        · obtain ⟨x, hx⟩ := ε₀.surjective (idx l)
          obtain ⟨ex⟩ := hε₀ x
          rw [hx] at ex
          have hx' : K (pairObj G x) := K.prop_of_iso ex h
          let c : (⟨pairObj G x, hx'⟩ : K.FullSubcategory) ≅ ⟨(idx l).rep, h⟩ := K.isoMk ex.symm
          have : F.map (q' l h) ≫ r.r = 0 := by
            rw [← cancel_epi (F.map c.hom), comp_zero]
            exact hno x hx' (F.map c.hom ≫ F.map (q' l h) ≫ r.r)
          rw [F.map_comp, Category.assoc, this, comp_zero]
        · simp
      rw [this, comp_zero]
    obtain ⟨xM, xN⟩ := Z
    let Z' : K.FullSubcategory := ⟨pairObj G (xM, xN), hZK⟩
    have := hfi.simple_tensor_right xM.rep
    have := hgi.simple_tensor_right xN.rep
    have : HasScalarEnd_o ℂ (xM.rep ⊗ M.incl.obj f) :=
      HasScalarEnd_o.of_finrank ℂ (finrank_endomorphism_simple_eq_one ℂ _)
    have : HasScalarEnd_o ℂ (xN.rep ⊗ N.incl.obj g) :=
      HasScalarEnd_o.of_finrank ℂ (finrank_endomorphism_simple_eq_one ℂ _)
    let c := endScalar ℂ ((β_ xM.rep (M.incl.obj f)).hom ≫ (β_ (M.incl.obj f) xM.rep).hom)
    let d := endScalar ℂ ((β_ xN.rep (N.incl.obj g)).hom ≫ (β_ (N.incl.obj g) xN.rep).hom)
    have hc1 : c = 1 := by
      -- the double braiding of the pair with the first fermion is this scalar
      have hZf : (β_ Z' (J.obj f)).hom ≫ (β_ (J.obj f) Z').hom = c • 𝟙 _ := by
        refine K.hom_ext ?_
        change (β_ (pairObj G (xM, xN)) (G.obj (M.incl.obj f, 𝟙_ N.carrier))).hom ≫
          (β_ (G.obj (M.incl.obj f, 𝟙_ N.carrier)) (pairObj G (xM, xN))).hom = c • 𝟙 _
        rw [← cancel_mono (μ G (xM.rep, xN.rep) (M.incl.obj f, 𝟙_ N.carrier)),
          ← μ_comp_map_monodromy_pair hβ,
          ← endScalar_smul_id (k := ℂ)
            ((β_ xM.rep (M.incl.obj f)).hom ≫ (β_ (M.incl.obj f) xM.rep).hom),
          show (β_ xN.rep (𝟙_ N.carrier)).hom ≫ (β_ (𝟙_ N.carrier) xN.rep).hom =
            (1 : ℂ) • 𝟙 _ by rw [one_smul]; exact Centralizes.unit_right _,
          map_pair_smul hD, mul_one, Linear.comp_smul]
        erw [G.map_id, Category.comp_id, Linear.smul_comp, Category.id_comp]
      have h1 := μ_comp_map_monodromy F Z' (J.obj f)
      rw [hZf, F.map_smul, F.map_id, Linear.comp_smul, Category.comp_id] at h1
      have h2 : ((β_ (F.obj Z') ((J ⋙ F).obj f)).hom ≫ (β_ ((J ⋙ F).obj f) (F.obj Z')).hom) =
          c • 𝟙 _ := by
        rw [← cancel_mono (μ F Z' (J.obj f)), Linear.smul_comp, Category.id_comp]
        exact h1.symm
      have h3 := whiskerRight_comp_monodromy t ((J ⋙ F).obj f)
      rw [show (β_ (s j) ((J ⋙ F).obj f)).hom ≫ (β_ ((J ⋙ F).obj f) (s j)).hom = 𝟙 _ from hc,
        Category.comp_id, h2, Linear.smul_comp, Category.id_comp] at h3
      have h4 : t ▷ (J ⋙ F).obj f ≠ 0 := fun h0 => ht <| hW.whiskerLeft_injective <| by
        rw [← cancel_mono (β_ _ _).hom, BraidedCategory.braiding_naturality_right, h0]
        simp
      by_contra hne
      refine h4 ((smul_eq_zero.1 (?_ : (c - 1) • t ▷ (J ⋙ F).obj f = 0)).resolve_left
        (sub_ne_zero.2 hne))
      rw [sub_smul, one_smul, ← h3, sub_self]
    have hd1 : d = 1 := by
      have h := μ_comp_map_monodromy_pair hβ (xM.rep, xN.rep) (M.incl.obj f, N.incl.obj g)
      rw [show (β_ (G.obj (xM.rep, xN.rep)) φ).hom ≫ (β_ φ (G.obj (xM.rep, xN.rep))).hom = 𝟙 _
          from hZK φ ((ObjectProperty.singleton_iff _ _).2 rfl), Category.id_comp,
        ← endScalar_smul_id (k := ℂ)
          ((β_ xM.rep (M.incl.obj f)).hom ≫ (β_ (M.incl.obj f) xM.rep).hom),
        ← endScalar_smul_id (k := ℂ)
          ((β_ xN.rep (N.incl.obj g)).hom ≫ (β_ (N.incl.obj g) xN.rep).hom),
        map_pair_smul hD, Linear.comp_smul] at h
      erw [G.map_id, Category.comp_id] at h
      by_contra hne
      have : Simple (pairObj G (xM, xN)) := simple_pairObj hD (xM, xN)
      have hμ : μ G (xM.rep, xN.rep) (M.incl.obj f, N.incl.obj g) = 0 := by
        have : (c * d - 1) • μ G (xM.rep, xN.rep) (M.incl.obj f, N.incl.obj g) = 0 := by
          rw [sub_smul, one_smul]
          exact sub_eq_zero.2 h
        exact (smul_eq_zero.1 this).resolve_left (by rw [hc1, one_mul]; exact sub_ne_zero.2 hne)
      have hinv : IsInvertibleObject φ := ⟨φ, hF.1, hF.1⟩
      have := hinv.simple_tensor_right (pairObj G (xM, xN))
      refine id_nonzero (pairObj G (xM, xN) ⊗ φ) ?_
      rw [← Functor.Monoidal.μ_δ G, hμ, zero_comp]
    have hxM : Centralizes xM.rep (M.incl.obj f) := by
      rw [Centralizes, ← endScalar_smul_id (k := ℂ) ((β_ _ _).hom ≫ (β_ _ xM.rep).hom)]
      change c • _ = _
      rw [hc1, one_smul]
    have hxN : Centralizes xN.rep (N.incl.obj g) := by
      rw [Centralizes, ← endScalar_smul_id (k := ℂ) ((β_ _ _).hom ≫ (β_ _ xN.rep).hom)]
      change d • _ = _
      rw [hd1, one_smul]
    obtain ⟨X₀, ⟨e₀⟩⟩ := M.mem_essImage_of_centralizes hB hf hfc hxM
    have hX₀ : Module.finrank ℂ (X₀ ⟶ X₀) = 1 := by
      rw [(LinearEquiv.ofBijective (M.incl.mapLinearMap ℂ)
        ⟨M.incl.map_injective, M.incl.map_surjective⟩).finrank_eq,
        HomFinrank.finrank_hom_congr e₀ e₀]
      exact finrank_endomorphism_simple_eq_one ℂ xM.rep
    have hsimp : ∀ X : B, Module.finrank ℂ (X ⟶ X) = 1 → Simple ((J ⋙ F).obj X) := fun X hX => by
      refine GrothendieckRing.simple_of_finrank_end_eq_one ℂ ?_
      rw [← hX]
      exact (LinearEquiv.ofBijective ((J ⋙ F).mapLinearMap ℂ)
        ⟨(J ⋙ F).map_injective, (J ⋙ F).map_surjective⟩).finrank_eq.symm
    obtain ⟨X₁, hX₁, ⟨e₁⟩⟩ : ∃ X₁ : B, Module.finrank ℂ (X₁ ⟶ X₁) = 1 ∧
        Nonempty (F.obj Z' ≅ (J ⋙ F).obj X₁) := by
      rcases N.nonempty_iso_of_centralizes hE g hg1 xN.rep hxN with ⟨⟨eN⟩⟩ | ⟨⟨eN⟩⟩
      · exact ⟨X₀, hX₀, ⟨F.mapIso (K.isoMk (G.mapIso (Iso.prod e₀.symm eN)))⟩⟩
      · obtain ⟨ef⟩ := hfM.tensor_self
        have hfinv : IsInvertibleObject f := ⟨_, hf.tensor_self, hf.tensor_self⟩
        have : Simple X₀ := GrothendieckRing.simple_of_finrank_end_eq_one ℂ hX₀
        have := hfinv.simple_tensor_right X₀
        refine ⟨X₀ ⊗ f, finrank_endomorphism_simple_eq_one ℂ _, ⟨F.mapIso (K.isoMk ?_ :
          Z' ≅ J.obj (X₀ ⊗ f) ⊗ φ') ≪≫ (Functor.Monoidal.μIso F _ _).symm ≪≫
          whiskerLeftIso (F.obj (J.obj (X₀ ⊗ f))) (asIso u) ≪≫ ρ_ _⟩⟩
        exact G.mapIso (Iso.prod (e₀.symm ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ ef.symm ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso M.incl X₀ f) _)
          (eN ≪≫ (λ_ _).symm)) ≪≫
          (Functor.Monoidal.μIso G (M.incl.obj (X₀ ⊗ f), 𝟙_ N.carrier)
            (M.incl.obj f, N.incl.obj g)).symm
    have := hsimp X₁ hX₁
    have ht' : e₁.inv ≫ t ≠ 0 := fun h => ht ((cancel_epi e₁.inv).1 (h.trans comp_zero.symm))
    have := isIso_of_hom_simple ht'
    exact ⟨X₁, ⟨asIso (e₁.inv ≫ t)⟩⟩
  · rintro ⟨X, ⟨e⟩⟩ W ⟨Z, hZ, ⟨e'⟩⟩
    exact ((((muegerCentre_iff.1 hZ X).symm.map J).map F).of_iso_left e).of_iso_right e'

/-- The minimal modular extension with a given carrier and embedding obtained by condensing the
pair of fermions is a stacking of the two extensions. -/
theorem exists_isStacking_of_condensation (hB : HasSuperVectorMuegerCentre B)
    (hE : IsSuperVectorCategory E) (hf : IsFermion f) (hfc : muegerCentre B f) (hg : IsFermion g)
    (hgc : muegerCentre E g)
    (hG : letI := M.ribbon; letI := N.ribbon; IsRibbonDeligneProduct ℂ G)
    (hF : IsCondensation ℂ (G.obj (M.incl.obj f, N.incl.obj g)) F)
    (r : RibbonCategory P) (hP : IsModularCategory ℂ P) :
    ∃ P' : MinimalModularExtension B, M.IsStacking N P' ∧
      (HasPositiveDimensions P → letI := P'.ribbon; HasPositiveDimensions P'.carrier) ∧
      (IsPseudoUnitary P → IsPseudoUnitary P'.carrier) ∧
      (IsUnitary P → IsUnitary P'.carrier) := by
  obtain ⟨J, _, i, hi, _, _, _, _, hc⟩ := M.exists_stackedEmbedding N hB hE hf hfc hg hG hF
  let P' : MinimalModularExtension B :=
    { carrier := P
      isModular := hP
      incl := J ⋙ F
      centralizer_eq := hc }
  exact ⟨P', ⟨hB, hE, f, g, hf, hfc, hg, hgc, Q, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, G, inferInstance, hG, F, inferInstance, inferInstance, inferInstance, hF, J,
      inferInstance, i, Iso.refl _, hi, inferInstanceAs (NatTrans.IsMonoidal (𝟙 (J ⋙ F)))⟩,
    fun h => h, fun h => h, fun h => h⟩

end MinimalModularExtension

end Canon
