import Canon.Lemmas.ModularExtension.ChargedTruncation.CutBraided
import Canon.Lemmas.ModularExtension.ChargedTruncation.CutZigzag
import Canon.Lemmas.ModularExtension.ChargedTruncation.ExtensionCriterion
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The minimal extension cut out by a charged truncation

* `HigherFusion.exists_extension_of_isCharged`: a coherent charged truncation of a braided fusion
  category whose first part is the image of a slightly degenerate category `C` gives a minimal
  non-degenerate extension of `C`.
-/

universe v u u₂

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] (T : Truncation Z)
  [IsIdempotentComplete Z] (lam : ℂ) {τ k : ℂ} (hT : T.IsCoherent τ k)
  (hlam : lam * lam * τ = 1)

/-- The tensor product of the cut category is additive in each variable. -/
theorem monoidalPreadditive_cut :
    @MonoidalPreadditive T.Cut _ _ (T.cutMonoidal lam hT hlam) :=
  letI := T.cutMonoidal lam hT hlam
  { whiskerLeft_zero := fun {a b c} => InducedCategory.hom_ext
      (show T.cutι _ ≫ a.obj ◁ (0 : b.obj ⟶ c.obj) ≫ T.cutρ _ = 0 by simp)
    zero_whiskerRight := fun {a b c} => InducedCategory.hom_ext
      (show T.cutι _ ≫ (0 : b.obj ⟶ c.obj) ▷ a.obj ≫ T.cutρ _ = 0 by simp)
    whiskerLeft_add := fun {a b c} g h => InducedCategory.hom_ext
      (show T.cutι _ ≫ a.obj ◁ (g.hom + h.hom) ≫ T.cutρ _ =
          T.cutι _ ≫ a.obj ◁ g.hom ≫ T.cutρ _ + T.cutι _ ≫ a.obj ◁ h.hom ≫ T.cutρ _ by simp)
    add_whiskerRight := fun {a b c} g h => InducedCategory.hom_ext
      (show T.cutι _ ≫ (g.hom + h.hom) ▷ a.obj ≫ T.cutρ _ =
          T.cutι _ ≫ g.hom ▷ a.obj ≫ T.cutρ _ + T.cutι _ ≫ h.hom ▷ a.obj ≫ T.cutρ _ by simp) }

/-- The tensor product of the cut category is linear in each variable. -/
theorem monoidalLinear_cut :
    letI := T.cutMonoidal lam hT hlam
    letI := T.monoidalPreadditive_cut lam hT hlam
    MonoidalLinear ℂ T.Cut := by
  let _ := T.cutMonoidal lam hT hlam
  have := T.monoidalPreadditive_cut lam hT hlam
  exact
    { whiskerLeft_smul := fun a {b c} s g => InducedCategory.hom_ext
        (show T.cutι _ ≫ a.obj ◁ (s • g.hom) ≫ T.cutρ _ =
            s • (T.cutι _ ≫ a.obj ◁ g.hom ≫ T.cutρ _) by simp)
      smul_whiskerRight := fun s {b c} g a => InducedCategory.hom_ext
        (show T.cutι _ ≫ (s • g.hom) ▷ a.obj ≫ T.cutρ _ =
            s • (T.cutι _ ≫ g.hom ▷ a.obj ≫ T.cutρ _) by simp) }

variable [RightRigidCategory Z] {c' : ℂ} (hc : lam * c' = 1)
  (hdual : ∀ {a : Z}, T.inCut a → T.inCut (aᘁ : Z))

/-- The rescaled coevaluation and the evaluation pair an object with its dual. -/
noncomputable abbrev cutPairing (a : T.Cut) :
    letI := T.cutMonoidal lam hT hlam
    ExactPairing a (⟨(a.objᘁ : Z), hdual a.property⟩ : T.Cut) :=
  letI := T.cutMonoidal lam hT hlam
  { coevaluation' := InducedCategory.homMk (T.cutCoevaluation c' a.obj ≫ T.cutρ _)
    evaluation' := InducedCategory.homMk (T.cutι _ ≫ ε_ a.obj (a.objᘁ : Z))
    coevaluation_evaluation' := InducedCategory.hom_ext
      (T.cut_zigzag' hc (hdual a.property) a.property)
    evaluation_coevaluation' := InducedCategory.hom_ext (T.cut_zigzag hc (hdual a.property)) }

/-- The cut category is right rigid. -/
noncomputable abbrev cutRightRigid :
    letI := T.cutMonoidal lam hT hlam
    RightRigidCategory T.Cut :=
  letI := T.cutMonoidal lam hT hlam
  { rightDual := fun a =>
      { rightDual := ⟨(a.objᘁ : Z), hdual a.property⟩
        exact := T.cutPairing lam hT hlam hc hdual a } }

end Truncation

end HigherFusion

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] {f : C}
  {Z : Type u₂} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [MonoidalPreadditive Z] [MonoidalLinear ℂ Z] [BraidedCategory Z] [RightRigidCategory Z]
  [IsFusion ℂ Z] (F : C ⥤ Z) [F.Braided] [F.Additive] [F.Linear ℂ] [F.Full] [F.Faithful]

/-- A coherent charged truncation of `Z` whose first part is the image of the slightly
degenerate category `C` cuts out a minimal non-degenerate extension of `C`. -/
theorem exists_extension_of_isCharged (hC : IsSlightlyDegenerate ℂ C)
    (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hf' : ∀ c : C, mugerCenter C c → Simple c → Nonempty (c ≅ 𝟙_ C) ∨ Nonempty (c ≅ f))
    {T : Truncation Z} (hT : T.IsCharged (F.obj f)) (hD : ∀ a, T.inD a ↔ F.essImage a)
    {τ k : ℂ} (hcoh : T.IsCoherent τ k) (hτ : τ ≠ 0) (hk : k ≠ 0) :
    ∃ (M : Type u) (_ : Category.{v} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (_ : RightRigidCategory M)
      (_ : IsFusion ℂ M) (ι : C ⥤ M) (_ : ι.Braided),
      HasTrivialMugerCenter M ∧ IsTensorFunctor ℂ ι ∧ ι.Full ∧
        IsMinimalExtension ι ∧ IsFusionSubcategory ℂ ι.essImage ∧
        centralizer ι.essImage = (mugerCenter C).map ι ∧
        IsBraidedEquivalent ℂ (centralizer ι.essImage).FullSubcategory (SuperVec ℂ).1 ∧
        globalDim ℂ M = 2 * globalDim ℂ C := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  obtain ⟨lam, hlam'⟩ := IsAlgClosed.exists_pow_nat_eq τ⁻¹ two_pos
  have hlam : lam * lam * τ = 1 := by rw [← sq, hlam', inv_mul_cancel₀ hτ]
  have hlam0 : lam ≠ 0 := fun h => one_ne_zero (α := ℂ) (by simpa [h] using hlam.symm)
  obtain ⟨mu, hmu'⟩ := IsAlgClosed.exists_pow_nat_eq (lam * k) two_pos
  have hmu : mu * mu = lam * k := by rw [← sq, hmu']
  have hmu0 : mu ≠ 0 := fun h => mul_ne_zero hlam0 hk (by simpa [h] using hmu.symm)
  let _ := T.cutMonoidal lam hcoh hlam
  let _ := T.cutBraided lam mu mu⁻¹ hcoh hlam hmu (mul_inv_cancel₀ hmu0)
  let _ := T.cutRightRigid lam hcoh hlam (mul_inv_cancel₀ hlam0)
    (fun ha => hT.inCut_rightDual T ha)
  have hadd := T.monoidalPreadditive_cut lam hcoh hlam
  have : Simple (T.cutUnit).obj := IsFusion.simple_unit ℂ Z
  have hM : IsFusion ℂ T.Cut := T.isFusion_cut (u := T.cutUnit)
    ⟨BraidedCategory.rigidCategoryOfRightRigidCategory⟩ hadd (T.monoidalLinear_cut lam hcoh hlam)
    (Iso.refl _)
  -- the image of `C` is the part in `D`
  have hF (c : C) : T.inD (F.obj c) := (hD _).2 (F.obj_mem_essImage c)
  have hcut (a b : C) : T.cut.app (F.obj a ⊗ F.obj b) = 𝟙 _ :=
    T.cut_eq_id (T.inCut_of_inD (T.inD_tensor (hF a) (hF b)))
  let ι : C ⥤ T.Cut := ObjectProperty.lift _ F fun c => T.inCut_of_inD (hF c)
  let core : ι.CoreMonoidal :=
    { εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso F)
      μIso := fun a b =>
        { hom := InducedCategory.homMk (T.cutι _ ≫ Functor.LaxMonoidal.μ F a b)
          inv := InducedCategory.homMk (Functor.OplaxMonoidal.δ F a b ≫ T.cutρ _)
          hom_inv_id := InducedCategory.hom_ext
            (show (T.cutι _ ≫ Functor.LaxMonoidal.μ F a b) ≫ Functor.OplaxMonoidal.δ F a b ≫
                T.cutρ _ = 𝟙 _ by simp)
          inv_hom_id := InducedCategory.hom_ext
            (show (Functor.OplaxMonoidal.δ F a b ≫ T.cutρ _) ≫ T.cutι _ ≫
                Functor.LaxMonoidal.μ F a b = 𝟙 _ by simp [hcut]) }
      μIso_hom_natural_left := fun {a b} g c => InducedCategory.hom_ext
        (show (T.cutι _ ≫ F.map g ▷ F.obj c ≫ T.cutρ _) ≫ T.cutι _ ≫
            Functor.LaxMonoidal.μ F b c =
          (T.cutι _ ≫ Functor.LaxMonoidal.μ F a c) ≫ F.map (g ▷ c) by simp [hcut])
      μIso_hom_natural_right := fun {a b} c g => InducedCategory.hom_ext
        (show (T.cutι _ ≫ F.obj c ◁ F.map g ≫ T.cutρ _) ≫ T.cutι _ ≫
            Functor.LaxMonoidal.μ F c b =
          (T.cutι _ ≫ Functor.LaxMonoidal.μ F c a) ≫ F.map (c ◁ g) by simp [hcut])
      associativity := fun a b c => InducedCategory.hom_ext
        (show (T.cutι _ ≫ (T.cutι _ ≫ Functor.LaxMonoidal.μ F a b) ▷ F.obj c ≫ T.cutρ _) ≫
            (T.cutι _ ≫ Functor.LaxMonoidal.μ F (a ⊗ b) c) ≫ F.map (α_ a b c).hom =
          T.cutAssocHom lam (F.obj a) (F.obj b) (F.obj c) ≫
            (T.cutι _ ≫ F.obj a ◁ (T.cutι _ ≫ Functor.LaxMonoidal.μ F b c) ≫ T.cutρ _) ≫
              T.cutι _ ≫ Functor.LaxMonoidal.μ F a (b ⊗ c) by
          rw [Truncation.cutAssocHom, T.twistScalar_inD lam (.inl (hF a))]
          simp [hcut, reassoc_of% T.cut_comp (F.obj a ◁ T.cutι (F.obj b ⊗ F.obj c)),
            reassoc_of% T.cut_comp (F.obj a ◁ Functor.LaxMonoidal.μ F b c)]
          rw [← whiskerLeft_comp_assoc (F.obj a) (T.cutρ _), T.cutρ_ι, hcut]
          simp)
      left_unitality := fun a => InducedCategory.hom_ext
        (show T.cutι _ ≫ (λ_ (F.obj a)).hom =
          (T.cutι _ ≫ Functor.LaxMonoidal.ε F ▷ F.obj a ≫ T.cutρ _) ≫
            (T.cutι _ ≫ Functor.LaxMonoidal.μ F (𝟙_ C) a) ≫ F.map (λ_ a).hom by simp [hcut])
      right_unitality := fun a => InducedCategory.hom_ext
        (show T.cutι _ ≫ (ρ_ (F.obj a)).hom =
          (T.cutι _ ≫ F.obj a ◁ Functor.LaxMonoidal.ε F ≫ T.cutρ _) ≫
            (T.cutι _ ≫ Functor.LaxMonoidal.μ F a (𝟙_ C)) ≫ F.map (ρ_ a).hom by simp [hcut]) }
  let _ := core.toMonoidal
  let _ : ι.Braided :=
    { braided := fun a b => InducedCategory.hom_ext
        (show (T.cutι _ ≫ Functor.LaxMonoidal.μ F a b) ≫ F.map (β_ a b).hom =
          T.cutBraidHom mu (F.obj a) (F.obj b) ≫ T.cutι _ ≫ Functor.LaxMonoidal.μ F b a by
          rw [Truncation.cutBraidHom, T.cutBraid_inD mu (.inl (hF a))]
          simp [hcut]) }
  have : ι.Additive := ⟨fun {_ _ g h} => InducedCategory.hom_ext F.map_add⟩
  have : ι.Linear ℂ := ⟨fun g r => InducedCategory.hom_ext (F.map_smul r g)⟩
  have : ι.Faithful := ⟨fun h => F.map_injective (congrArg (fun m => m.hom) h)⟩
  have : ι.Full := ⟨fun g => ⟨F.preimage g.hom, InducedCategory.hom_ext (F.map_preimage _)⟩⟩
  have hmem {s : T.Cut} (h : T.inD s.obj) : ι.essImage s :=
    let ⟨c, ⟨e⟩⟩ := (hD _).1 h
    ⟨c, ⟨ObjectProperty.isoMk _ e⟩⟩
  refine exists_extension_of_forall_charged hff hf' ι (fun s hs => ?_) ?_ hC
  · have hs' : Simple s.obj := (T.simple_cut_iff s).1 hs
    have : FiniteDimensional ℂ (s.obj ⟶ s.obj) := IsLocallyFinite.finite_hom (k := ℂ) _ _
    obtain ⟨r, hr⟩ := endomorphism_simple_eq_smul_id ℂ (X := s.obj) (T.d.app s.obj)
    have hsum : T.d.app s.obj + T.x.app s.obj = 𝟙 s.obj := s.property
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_smul] at hr
      rw [← hr, zero_add] at hsum
      have hm := hT.monodromy_fermion s.obj hsum
      refine Or.inr (InducedCategory.hom_ext ?_)
      change T.cutBraidHom mu (F.obj f) s.obj ≫ T.cutBraidHom mu s.obj (F.obj f) = -𝟙 _
      rw [Truncation.cutBraidHom, Truncation.cutBraidHom, T.cutBraid_inD mu (.inl (hF f)),
        T.cutBraid_inD mu (.inr (hF f))]
      simp only [Category.assoc, Truncation.cutρ_ι_assoc]
      rw [reassoc_of% T.cut_comp (β_ s.obj (F.obj f)).hom, T.cut_cutρ, reassoc_of% hm]
      simp
    · refine Or.inl (hmem ?_)
      have h := T.d_comp_d s.obj
      erw [← hr, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at h
      have h1 : r * r = r := smul_left_injective ℂ (id_nonzero s.obj) h
      exact hr.symm.trans (by rw [mul_eq_left₀ hr0 |>.1 h1, one_smul])
  · obtain ⟨a, ha, hx⟩ := hT.exists_simple
    refine ⟨⟨a, T.inCut_of_inX hx⟩, (T.simple_cut_iff _).2 ha, ?_⟩
    rintro ⟨c, ⟨e⟩⟩
    exact id_nonzero a (T.hom_eq_zero (T.inD_of_iso ((T.inCut.ι).mapIso e) (hF c)) hx (𝟙 a))

end HigherFusion
