import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.Other.Proofs.Category.MuegerCentre.Subcategory
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Sliding

/-!
# A non-degenerate subcategory and its centralizer generate

Let a finite family `s` of simple objects of a tensor subcategory `K` with trivial Müger centre
have a weighted closed strand that absorbs the double braidings with `K` and is non-zero on the
unit. Then every simple object receives a non-zero map from the product of an object of `K` with
one of the centralizer of `K`: the image of the strand lies in the centralizer, and closing the
nested strands shows that it is non-zero on some product of a member with the given object.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing

namespace Canon

universe w v u z

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C]

/-- The image of an endomorphism absorbing the double braiding with `U` centralizes `U`. -/
theorem centralizes_image_of_comp_monodromy {U V : C} (f : V ⟶ V)
    (h : U ◁ f ≫ (β_ U V).hom ≫ (β_ V U).hom = U ◁ f) : Centralizes U (Abelian.image f) := by
  have : (tensorLeft U).IsRightAdjoint := (tensorLeftAdjunction U Uᘁ).isRightAdjoint
  have : (tensorLeft U).IsLeftAdjoint := (tensorLeftAdjunction (ᘁU) U).isLeftAdjoint
  have hm : Mono (U ◁ Abelian.image.ι f) :=
    inferInstanceAs (Mono ((tensorLeft U).map (Abelian.image.ι f)))
  have he : Epi (U ◁ Abelian.factorThruImage f) :=
    inferInstanceAs (Epi ((tensorLeft U).map (Abelian.factorThruImage f)))
  rw [Centralizes, ← cancel_mono (U ◁ Abelian.image.ι f),
    ← cancel_epi (U ◁ Abelian.factorThruImage f), Category.id_comp, Category.assoc,
    ← Centralizes.whiskerLeft_comp_monodromy, ← whiskerLeft_comp_assoc, Abelian.image.fac,
    ← whiskerLeft_comp, Abelian.image.fac, h]

variable {ι : Type w} [Fintype ι] {s D : ι → C} [∀ i, ExactPairing (s i) (D i)]
  [∀ i, ExactPairing (D i) (s i)]

omit [Abelian C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Fintype ι] in
/-- A closed strand round an open one is natural in the open one. -/
theorem loopLeft_monodromy_naturality (i : ι) {V V' : C} (f : V ⟶ V') :
    f ≫ loopLeft (s i) (D i) ((β_ (s i) V').hom ≫ (β_ V' (s i)).hom) =
      loopLeft (s i) (D i) ((β_ (s i) V).hom ≫ (β_ V (s i)).hom) ≫ f := by
  calc f ≫ loopLeft (s i) (D i) ((β_ (s i) V').hom ≫ (β_ V' (s i)).hom)
      = 𝟙 _ ⊗≫ η_ (D i) (s i) ▷ V ⊗≫ D i ◁ (s i ◁ f ≫ (β_ (s i) V').hom ≫ (β_ V' (s i)).hom) ⊗≫
          ε_ (s i) (D i) ▷ V' ⊗≫ 𝟙 _ := by
        rw [loopLeft]
        calc _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ f ≫ η_ (D i) (s i) ▷ V') ⊗≫
                D i ◁ ((β_ (s i) V').hom ≫ (β_ V' (s i)).hom) ⊗≫
                ε_ (s i) (D i) ▷ V' ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [Centralizes.whiskerLeft_comp_monodromy, loopLeft]
        calc _ = 𝟙 _ ⊗≫ η_ (D i) (s i) ▷ V ⊗≫ D i ◁ ((β_ (s i) V).hom ≫ (β_ V (s i)).hom) ⊗≫
                ((D i ⊗ s i) ◁ f ≫ ε_ (s i) (D i) ▷ V') ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [whisker_exchange]; monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] in
/-- The weighted closed strand is natural. -/
theorem loopSum_naturality (w : ι → k) {V V' : C} (f : V ⟶ V') :
    f ≫ loopSum s D w V' = loopSum s D w V ≫ f := by
  simp only [loopSum, Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul,
    Linear.smul_comp, loopLeft_monodromy_naturality]

omit [MonoidalLinear k C] [BraidedCategory C] [Fintype ι]
  [∀ i, ExactPairing (s i) (D i)] [∀ i, ExactPairing (D i) (s i)] in
/-- A splitting family of a tensor subcategory decomposes its objects in the ambient category. -/
theorem exists_dual_decomposition_fullSubcategory {κ : Type z} [Fintype κ] {K : TensorSubcategory C}
    {t : κ → K.prop.FullSubcategory} (ht : IsSplittingFamily k t) {X : C} (hX : K.prop X) :
    ∃ (α : Type z) (_ : Fintype α) (c : α → κ) (p : ∀ a, X ⟶ (t (c a)).obj)
      (q : ∀ a, (t (c a)).obj ⟶ X), (∑ a, p a ≫ q a = 𝟙 X) ∧ (∀ a, q a ≫ p a = 𝟙 _) ∧
        (∀ a b, a ≠ b → q a ≫ p b = 0) := by
  obtain ⟨α, hα, c, p, q, htot, hid, hne⟩ := ht.exists_dual_decomposition ⟨X, hX⟩
  exact ⟨α, hα, c, fun a => (p a).hom, fun a => (q a).hom,
    (K.prop.ι.map_sum _ _).symm.trans (congrArg (fun g => g.hom) htot),
    fun a => congrArg (fun g => g.hom) (hid a), fun a b h => congrArg (fun g => g.hom) (hne a b h)⟩

variable [IsSemisimpleCategory C] (K : TensorSubcategory C) (w : ι → k) {u : ι}

omit [MonoidalLinear k C] in
/-- If the closed strand absorbs the double braidings with a subcategory with trivial Müger centre,
then it vanishes on the simple objects of the subcategory other than the unit. -/
theorem loopSum_eq_zero [Simple (𝟙_ C)] (hK : HasTrivialMuegerCentre K.prop.FullSubcategory)
    (hkill : ∀ U, K.prop U → ∀ V, U ◁ loopSum s D w V ≫ (β_ U V).hom ≫ (β_ V U).hom =
      U ◁ loopSum s D w V)
    {X : C} [Simple X] (hX : K.prop X) (hne : ¬ Nonempty (X ≅ 𝟙_ C)) : loopSum s D w X = 0 := by
  by_contra h
  have hι : Abelian.image.ι (loopSum s D w X) ≠ 0 := fun e => h (by
    rw [← Abelian.image.fac (loopSum s D w X), e, comp_zero])
  have := isIso_of_mono_of_nonzero hι
  let X' : K.prop.FullSubcategory := ⟨X, hX⟩
  have : Simple X' := K.simple_iff.2 (inferInstanceAs (Simple X))
  have : Simple (𝟙_ K.prop.FullSubcategory) := K.simple_iff.2 (inferInstanceAs (Simple (𝟙_ C)))
  have hc : muegerCentre K.prop.FullSubcategory X' :=
    (muegerCentre_fullSubcategory_iff X').2 fun U hU =>
      ((centralizes_image_of_comp_monodromy _ (hkill U hU X)).of_iso_right
        (asIso (Abelian.image.ι (loopSum s D w X)))).symm
  obtain ⟨e⟩ := hasTrivialMuegerCentre_iff_simple.1 hK X' inferInstance hc
  exact hne ⟨K.prop.ι.mapIso e⟩

/-- A subcategory with trivial Müger centre and its centralizer generate: every simple object
receives a non-zero map from a product of an object of each. -/
theorem exists_ne_zero_tensor_hom [Simple (𝟙_ C)]
    (hK : HasTrivialMuegerCentre K.prop.FullSubcategory) (hs : ∀ i, K.prop (s i))
    (hD : ∀ i, K.prop (D i)) (hsimple : ∀ i, Simple (s i)) (e : s u ≅ 𝟙_ C)
    (huniq : ∀ i, Nonempty (s i ≅ 𝟙_ C) → i = u)
    (hunit : ∀ A : C, w u • loopLeft (s u) (D u) (𝟙 (s u ⊗ A)) = 𝟙 A)
    (hkill : ∀ U, K.prop U → ∀ V, U ◁ loopSum s D w V ≫ (β_ U V).hom ≫ (β_ V U).hom =
      U ◁ loopSum s D w V)
    {c : k} (hc0 : c ≠ 0) (hc : loopSum s D w (𝟙_ C) = c • 𝟙 _) (Z : C) [Simple Z] :
    ∃ X V : C, K.prop X ∧ K.centralizer.prop V ∧ ∃ g : X ⊗ V ⟶ Z, g ≠ 0 := by
  classical
  have hu : loopSum s D w (s u) = c • 𝟙 _ := by
    rw [← Category.comp_id (loopSum s D w (s u)), ← e.hom_inv_id, ← Category.assoc,
      ← loopSum_naturality, hc]
    simp
  have hne : ∀ i, i ≠ u → loopSum s D w (s i) = 0 := fun i hi =>
    have := hsimple i
    loopSum_eq_zero K w hK hkill (hs i) fun h => hi (huniq i h)
  have hM : (β_ (s u) Z).hom ≫ (β_ Z (s u)).hom = 𝟙 _ :=
    ((Centralizes.unit_right Z).symm).of_iso_left e.symm
  have key : ∑ j, w j • loopLeft (s j) (D j) (loopSum s D w (s j ⊗ Z)) = c • 𝟙 Z := by
    have h1 : ∀ j, loopLeft (s j) (D j) (loopSum s D w (s j ⊗ Z)) = ∑ i, w i •
        loopLeft (s j) (D j) (loopLeft (s i) (D i)
          ((β_ (s i) (s j ⊗ Z)).hom ≫ (β_ (s j ⊗ Z) (s i)).hom)) := fun j => by
      simp only [loopSum, loopLeft, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
        Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
    have h2 : ∀ i, loopLeft (s i) (D i) (loopSum s D w (s i) ▷ Z ≫
        (β_ (s i) Z).hom ≫ (β_ Z (s i)).hom) = ∑ j, w j • loopLeft (s i) (D i)
          (loopLeft (s j) (D j) ((β_ (s j) (s i)).hom ≫ (β_ (s i) (s j)).hom) ▷ Z ≫
            (β_ (s i) Z).hom ≫ (β_ Z (s i)).hom) := fun i => by
      simp only [loopSum, loopLeft, sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
        whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
        Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
    calc _ = ∑ i, w i • loopLeft (s i) (D i) (loopSum s D w (s i) ▷ Z ≫
            (β_ (s i) Z).hom ≫ (β_ Z (s i)).hom) := by
          simp only [h1, h2, loopLeft_loopLeft_monodromy, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [mul_comm]
      _ = w u • loopLeft (s u) (D u) (c • 𝟙 (s u ⊗ Z)) := by
          rw [Finset.sum_eq_single u (fun i _ hi => ?_) (by simp), hu, hM,
            MonoidalLinear.smul_whiskerRight, id_whiskerRight, Category.comp_id]
          simp [hne i hi, loopLeft]
      _ = c • (w u • loopLeft (s u) (D u) (𝟙 (s u ⊗ Z))) := by
          simp only [loopLeft, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp,
            smul_smul, mul_comm]
      _ = c • 𝟙 Z := by rw [hunit]
  obtain ⟨j, hj⟩ : ∃ j, loopSum s D w (s j ⊗ Z) ≠ 0 := by
    by_contra! h
    refine smul_ne_zero hc0 (id_nonzero Z) (key.symm.trans ?_)
    simp [h, loopLeft]
  let I := Abelian.image (loopSum s D w (s j ⊗ Z))
  have hI : K.centralizer.prop I := fun U hU =>
    (centralizes_image_of_comp_monodromy _ (hkill U hU _)).symm
  have hIι : Abelian.image.ι (loopSum s D w (s j ⊗ Z)) ≠ 0 := fun h => hj (by
    rw [← Abelian.image.fac (loopSum s D w (s j ⊗ Z)), h, comp_zero])
  refine ⟨D j, I, hD j, hI, (tensorLeftHomEquiv I (s j) (D j) Z).symm (Abelian.image.ι _),
    fun h => hIι ?_⟩
  rw [← (tensorLeftHomEquiv I (s j) (D j) Z).apply_symm_apply (Abelian.image.ι _), h]
  simp [tensorLeftHomEquiv]

end Canon
