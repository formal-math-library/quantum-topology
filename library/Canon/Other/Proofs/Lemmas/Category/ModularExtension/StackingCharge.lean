import Canon.Other.Proofs.Category.ModularExtension.Stacking
import Canon.Other.Proofs.Category.MuegerCentre.Subcategory
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidedImage
import Canon.Other.Proofs.Lemmas.Category.Modular.DeligneGaussSum
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionCentralizerCases
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVector
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre.Modular

/-!
# The central charge of a stacking

Condensing the product of two fermions in the Deligne product of two modular categories with
positive dimensions multiplies the central charges: on the centralizer the Gauss sums of the
factors multiply, as the classes outside cancel, and condensation halves both the Gauss sum and
the dimension.
-/

open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v u v' u' v₂ u₂ v₃ u₃

section Centralizer

variable {Q : Type u} [Category.{v} Q] [Abelian Q] [MonoidalCategory Q] [MonoidalPreadditive Q]
  [RigidCategory Q] [BraidedCategory Q]

/-- The centralizer of a class of objects as a tensor subcategory. -/
def centralizerSubcategory (K : ObjectProperty Q) : TensorSubcategory Q where
  prop := centralizer K
  prop_unit := (centralizer K).prop_unit
  prop_tensor _ _ := (centralizer K).prop_tensor
  prop_rightDual _ := centralizer_rightDual K
  prop_leftDual X h :=
    letI : ExactPairing X (ᘁX) := BraidedCategory.exactPairing_swap (ᘁX) X
    centralizer_exactPairing K h
  isClosedUnderSubobjects := inferInstance
  isClosedUnderQuotients := inferInstance
  isClosedUnderFiniteProducts := inferInstance

end Centralizer

section Sum

variable {Q : Type u} [Category.{v} Q] [Abelian Q] (K : ObjectProperty Q)
  [K.IsClosedUnderSubobjects] [K.ContainsZero]

/-- A sum over the simple classes of a subobject-closed full subcategory is the sum over the
ambient classes that lie in it. -/
theorem sum_simpleClass_fullSubcategory [Fintype (SimpleClass K.FullSubcategory)]
    [Fintype (SimpleClass Q)] [DecidablePred fun z : SimpleClass Q => K z.rep]
    {a : SimpleClass K.FullSubcategory → ℂ} {b : SimpleClass Q → ℂ}
    (hab : ∀ (s : SimpleClass K.FullSubcategory) (z : SimpleClass Q),
      Nonempty (s.rep.obj ≅ z.rep) → a s = b z) :
    ∑ s, a s = ∑ z, if K z.rep then b z else 0 := by
  have hs : ∀ s : SimpleClass K.FullSubcategory, Simple s.rep.obj := fun s =>
    (simple_fullSubcategory_iff K).1 inferInstance
  have hK : ∀ {X Y : Q}, (X ≅ Y) → K X → K Y := fun e h => K.prop_of_mono e.inv h
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun s _ => haveI := hs s; SimpleClass.mk s.rep.obj) (fun s _ => ?_)
    (fun s _ t _ h => ?_) (fun z hz => ?_) (fun s _ => ?_)
  · have := hs s
    exact Finset.mem_filter.2
      ⟨Finset.mem_univ _, hK (SimpleClass.rep_mk s.rep.obj).some.symm s.rep.property⟩
  · have := hs s
    have := hs t
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 h
    rw [← SimpleClass.mk_rep s, ← SimpleClass.mk_rep t, SimpleClass.mk_eq_mk_iff]
    exact ⟨K.isoMk e⟩
  · let X : K.FullSubcategory := ⟨z.rep, (Finset.mem_filter.1 hz).2⟩
    have : Simple X := (simple_fullSubcategory_iff K).2 (inferInstanceAs (Simple z.rep))
    refine ⟨SimpleClass.mk X, Finset.mem_univ _, ?_⟩
    have := hs (SimpleClass.mk X)
    refine (SimpleClass.mk_eq_mk_iff.2 ?_).trans (SimpleClass.mk_rep z)
    exact (SimpleClass.rep_mk X).map K.ι.mapIso
  · have := hs s
    exact hab s _ ((SimpleClass.rep_mk s.rep.obj).map Iso.symm)

end Sum

section Fermion

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]

/-- The double braiding of a simple object with a fermion is a sign, the Hopf link divided by the
dimension. -/
theorem IsFermion.monodromy_eq_hopfLinkScalar_div {f : C} (hf : IsFermion f)
    (hpos : HasPositiveDimensions C) (X : C) [Simple X] :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ hopfLinkScalar ℂ X f = c * qdim ℂ X ∧
      (β_ X f).hom ≫ (β_ f X).hom = c • 𝟙 (X ⊗ f) := by
  have := hf.simple
  have := hf.isInvertibleObject.simple_tensor_right X
  have hd : qdim ℂ (X ⊗ f) = qdim ℂ X := by rw [qdim_tensor, hf.qdim_eq_one hpos, mul_one]
  rcases hf.hopfLinkScalar_eq_or X with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_mul], monodromy_eq_smul X f
      (by rw [hd]; exact qdim_simple_ne_zero X) (by rw [h, hd, one_mul])⟩
  · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul], monodromy_eq_smul X f
      (by rw [hd]; exact qdim_simple_ne_zero X) (by rw [h, hd, neg_one_mul])⟩

/-- Weighted by dimensions and twists, the Hopf links with a fermion sum to minus the Gauss
sum. -/
theorem IsFermion.sum_twist_qdim_mul_hopfLinkScalar {f : C} (hf : IsFermion f)
    (hpos : HasPositiveDimensions C) :
    ∑ X : SimpleClass C, twistScalar ℂ X.rep * qdim ℂ X.rep * hopfLinkScalar ℂ X.rep f =
      -gaussSum ℂ C := by
  have := hf.simple
  rw [Canon.sum_twist_qdim_mul_hopfLinkScalar f, hf.twistScalar_eq hpos, hf.qdim_eq_one hpos]
  norm_num

/-- In a modular category the Hopf links with a fermion, weighted by dimensions, sum to zero. -/
theorem IsFermion.sum_qdim_mul_hopfLinkScalar {f : C} (hf : IsFermion f)
    (hpos : HasPositiveDimensions C) (hS : IsUnit (sMatrix ℂ C)) :
    ∑ X : SimpleClass C, qdim ℂ X.rep * hopfLinkScalar ℂ X.rep f = 0 := by
  classical
  have := hf.simple
  have := simple_unit ℂ (C := C)
  have hne : SimpleClass.mk f ≠ unitClass ℂ C := fun h =>
    hf.not_nonempty_iso_unit hpos (SimpleClass.mk_eq_mk_iff.1 h)
  have h := sum_sMatrix_mul_qdim hS (SimpleClass.mk f)
  rw [if_neg hne] at h
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sMatrix_comm, sMatrix, Matrix.of_apply,
    hopfLinkScalar_congr (Iso.refl _) (SimpleClass.rep_mk f).some, mul_comm]

end Fermion

section Dimension

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]

/-- The dimension of a sum of two objects is the sum of their dimensions. -/
theorem qdim_biprod (X Y : C) :
    qdim ℂ (X ⊞ Y) = qdim ℂ X + qdim ℂ Y := by
  rw [qdim_eq_sum_multiplicity (k := ℂ) (X ⊞ Y), qdim_eq_sum_multiplicity (k := ℂ) X,
    qdim_eq_sum_multiplicity (k := ℂ) Y, ← Finset.sum_add_distrib]
  simp only [multiplicity_biprod, Nat.cast_add, add_mul]

/-- With positive dimensions the dimension of the category is a positive real number. -/
theorem HasPositiveDimensions.exists_sphericalDim_eq (h : HasPositiveDimensions C) :
    ∃ r : ℝ, 0 < r ∧ sphericalDim ℂ C = r := by
  choose r hr he using fun t : SimpleClass C => h.exists_qdim_eq t.rep
  refine ⟨∑ t, r t ^ 2, Finset.sum_pos (fun t _ => pow_pos (hr t) 2)
    ⟨unitClass ℂ C, Finset.mem_univ _⟩, ?_⟩
  simp [sphericalDim, he]

end Dimension

section Product

variable {C₁ : Type u'} [Category.{v'} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]
  {G : C₁ × C₂ ⥤ Q} [G.Monoidal] (hG : IsRibbonDeligneProduct ℂ G)

include hG

/-- A Deligne product of categories with positive dimensions has positive dimensions. -/
theorem IsRibbonDeligneProduct.hasPositiveDimensions (h₁ : HasPositiveDimensions C₁)
    (h₂ : HasPositiveDimensions C₂) : HasPositiveDimensions Q := by
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C₁)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C₂)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := Q)
  intro X hX
  obtain ⟨e, he⟩ := exists_equiv_simpleClass hG.isDeligneProduct
  obtain ⟨p, hp⟩ := e.surjective (SimpleClass.mk X)
  obtain ⟨r, hr, h₁'⟩ := h₁.exists_qdim_eq p.1.rep
  obtain ⟨r', hr', h₂'⟩ := h₂.exists_qdim_eq p.2.rep
  refine ⟨r * r', mul_pos hr hr', endScalar_eq_iff.1 ?_⟩
  change qdim ℂ X = _
  rw [qdim_congr ((SimpleClass.rep_mk X).some.symm ≪≫ eqToIso (congrArg _ hp.symm) ≪≫ (he p).some),
    qdim_map_pair hG, h₁', h₂']
  push_cast
  rfl

omit [IsFusionCategory ℂ C₁] [IsFusionCategory ℂ C₂] [IsFusionCategory ℂ Q] in
/-- The double braiding of two images of pairs is the product of the double braidings. -/
theorem map_pair_monodromy {X X' : C₁} {Y Y' : C₂} {c d : ℂ}
    (h : (β_ X X').hom ≫ (β_ X' X).hom = c • 𝟙 (X ⊗ X'))
    (h' : (β_ Y Y').hom ≫ (β_ Y' Y).hom = d • 𝟙 (Y ⊗ Y')) :
    (β_ (G.obj (X, Y)) (G.obj (X', Y'))).hom ≫ (β_ (G.obj (X', Y')) (G.obj (X, Y))).hom =
      (c * d) • 𝟙 _ := by
  rw [← cancel_mono (μ G (X, Y) (X', Y')), Category.assoc, ← hG.map_braiding (X', Y') (X, Y),
    ← Category.assoc, ← hG.map_braiding (X, Y) (X', Y'), Category.assoc, ← G.map_comp,
    Linear.smul_comp, Category.id_comp]
  refine Eq.trans (congrArg (μ G (X, Y) (X', Y') ≫ ·) (a₂ := (c * d) • 𝟙 _) ?_)
    (by simp)
  exact ((congrArg₂ (fun a b => G.map (Prod.mkHom a b)) h h').trans
    (map_pair_smul hG.isDeligneProduct _ _ _ _)).trans (congrArg _ (G.map_id _))

variable {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear ℂ P] [RigidCategory P] [BraidedCategory P]
  [RibbonCategory P] [IsFusionCategory ℂ P]

/-- A linear braided functor from a subcategory of the objects centralizing the product of two
fermions whose image generates, and whose right adjoint takes the unit to the sum of the unit and
that product, multiplies the central charges. -/
theorem multiplicativeCentralCharge_eq_mul_of_subcategory {f : C₁} (hf : IsFermion f) {g : C₂}
    (hg : IsFermion g) [Finite (SimpleClass C₁)] (hS₁ : IsUnit (sMatrix ℂ C₁))
    (h₁ : HasPositiveDimensions C₁) (h₂ : HasPositiveDimensions C₂)
    (hP : HasPositiveDimensions P) (K : TensorSubcategory Q)
    (hK : K.prop = centralizer (ObjectProperty.singleton (G.obj (f, g))))
    (F : K.prop.FullSubcategory ⥤ P) [F.Braided] [F.Additive] [F.Linear ℂ]
    (hgen : ∀ Y : P, ∃ X, Nonempty (Retract Y (F.obj X))) {R : P ⥤ K.prop.FullSubcategory}
    (adj : F ⊣ R) (i : (R.obj (𝟙_ P)).obj ≅ 𝟙_ Q ⊞ G.obj (f, g)) :
    multiplicativeCentralCharge P =
      multiplicativeCentralCharge C₁ * multiplicativeCentralCharge C₂ := by
  classical
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C₁)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C₂)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := Q)
  have := IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := P)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  set φ := G.obj (f, g) with hφ
  have : IsFusionCategory ℂ K.prop.FullSubcategory := K.isFusionCategory ℂ
  have : Finite (SimpleClass K.prop.FullSubcategory) :=
    IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := K.prop.FullSubcategory)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := P)
  have := hf.simple
  have := hg.simple
  have hQ := hG.hasPositiveDimensions h₁ h₂
  have hD : HasPositiveDimensions K.prop.FullSubcategory := fun X hX => by
    have := K.simple_iff.1 hX
    obtain ⟨r, hr, he⟩ := hQ.exists_qdim_eq X.obj
    exact ⟨r, hr, endScalar_eq_iff.1 ((qdim_fullSubcategory ℂ K X).trans he)⟩
  obtain ⟨hgauss, hdim⟩ := gaussSum_and_sphericalDim_of_generating
    F hD hP hgen
  -- the weight of the unit is two
  have hw : imageWeight F (unitClass ℂ P) = 2 := by
    have h1 : qdim ℂ (R.obj (𝟙_ P)) = 2 := by
      rw [qdim_fullSubcategory ℂ K, qdim_congr i, qdim_biprod, qdim_tensorUnit,
        qdim_map_pair hG, hf.qdim_eq_one h₁, hg.qdim_eq_one h₂]
      norm_num
    have hm : ∀ s : SimpleClass K.prop.FullSubcategory,
        multiplicity ℂ (F.obj s.rep) (unitClass ℂ P) = multiplicity ℂ (R.obj (𝟙_ P)) s := by
      intro s
      let a : (F.obj s.rep ⟶ 𝟙_ P) ≃ₗ[ℂ] (s.rep ⟶ R.obj (𝟙_ P)) :=
        LinearEquiv.symm
          { (adj.homEquiv s.rep (𝟙_ P)).symm with
            map_add' := fun x y => by simp [Adjunction.homEquiv_counit]
            map_smul' := fun c x => by simp [Adjunction.homEquiv_counit] }
      have := simple_unit ℂ (C := P)
      rw [multiplicity_eq_finrank_hom, multiplicity_eq_finrank_hom, ← a.finrank_eq,
        GrothendieckRing.finrank_hom_comm ℂ]
      exact HomFinrank.finrank_hom_congr (Iso.refl _) (nonempty_unitClass_iso (k := ℂ)).some
    have h2 : qdim ℂ (R.obj (𝟙_ P)) =
        ((imageWeight F (unitClass ℂ P) : ℝ) : ℂ) := by
      rw [qdim_eq_sum_multiplicity, imageWeight]
      push_cast
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hm, ← (qdim_re hD s).2, mul_comm]
    exact_mod_cast h2.symm.trans h1
  -- the sums over the centralizer
  obtain ⟨e, he⟩ := exists_equiv_simpleClass hG.isDeligneProduct
  have hscal := hasScalarEnd_pairObj hG.isDeligneProduct
  choose c hc hcl hcm using fun X : SimpleClass C₁ => hf.monodromy_eq_hopfLinkScalar_div h₁ X.rep
  choose d hd hdl hdm using fun X : SimpleClass C₂ => hg.monodromy_eq_hopfLinkScalar_div h₂ X.rep
  have hmem : ∀ p : SimpleClass C₁ × SimpleClass C₂,
      K.prop (e p).rep ↔ c p.1 * d p.2 = 1 := by
    intro p
    have hmono := map_pair_monodromy hG (hcm p.1) (hdm p.2)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hcen : Centralizes (pairObj G p) φ :=
        (((centralizer (ObjectProperty.singleton φ)).prop_of_iso (he p).some (hK ▸ h)) φ
          (by simp))
      have h0 : (c p.1 * d p.2 - 1) • 𝟙 (pairObj G p ⊗ φ) = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero, ← hmono]
        exact hcen
      refine sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right fun hz => ?_)
      have hq : qdim ℂ (pairObj G p ⊗ φ) ≠ 0 := by
        rw [qdim_tensor, qdim_map_pair hG, hφ, qdim_map_pair hG, hf.qdim_eq_one h₁,
          hg.qdim_eq_one h₂, one_mul, mul_one]
        exact mul_ne_zero (qdim_simple_ne_zero _) (qdim_simple_ne_zero _)
      refine hq ?_
      rw [qdim, ← catTrace_id, hz, ← zero_smul ℂ (𝟙 (pairObj G p ⊗ φ)), catTrace_smul,
        endScalar_smul, zero_mul]
    · rw [hK]
      refine (centralizer (ObjectProperty.singleton φ)).prop_of_iso (he p).some.symm fun Y hY => ?_
      obtain rfl : φ = Y := by simpa using hY
      rw [Centralizes]
      refine hmono.trans ?_
      rw [h, one_smul]
  have hθ : ∀ p, twistScalar ℂ (e p).rep = twistScalar ℂ p.1.rep * twistScalar ℂ p.2.rep :=
    fun p => (twistScalar_congr (he p).some).trans (twistScalar_pairObj hG p)
  have hq : ∀ p, qdim ℂ (e p).rep = qdim ℂ p.1.rep * qdim ℂ p.2.rep := fun p =>
    (qdim_congr (he p).some).trans (qdim_map_pair hG _ _)
  have key : ∀ (a : SimpleClass K.prop.FullSubcategory → ℂ) (b : SimpleClass Q → ℂ)
      (b₁ : SimpleClass C₁ → ℂ) (b₂ : SimpleClass C₂ → ℂ),
      (∀ s z, Nonempty (s.rep.obj ≅ z.rep) → a s = b z) →
      (∀ p, b (e p) = b₁ p.1 * b₂ p.2) →
      ∑ s, a s = ((∑ x, b₁ x) * (∑ y, b₂ y) + (∑ x, c x * b₁ x) * (∑ y, d y * b₂ y)) / 2 := by
    intro a b b₁ b₂ ha hb
    rw [sum_simpleClass_fullSubcategory K.prop ha, ← e.sum_comp, Finset.sum_mul_sum,
      Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
      ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hb]
    rcases hc p.1 with h | h <;> rcases hd p.2 with h' | h' <;>
      simp only [hmem, h, h'] <;> norm_num
  have htw : ∀ (s : SimpleClass K.prop.FullSubcategory) (z : SimpleClass Q),
      Nonempty (s.rep.obj ≅ z.rep) →
        twistScalar ℂ s.rep = twistScalar ℂ z.rep ∧ qdim ℂ s.rep = qdim ℂ z.rep := by
    rintro s z ⟨j⟩
    have : Simple s.rep.obj := K.simple_iff.1 inferInstance
    refine ⟨?_, (qdim_fullSubcategory ℂ K s.rep).trans (qdim_congr j)⟩
    rw [← twistScalar_congr (k := ℂ) j, eq_comm, twistScalar, endScalar_eq_iff]
    exact congrArg (fun w => w.hom) (twist_eq_smul (k := ℂ) s.rep)
  have hgD : gaussSum ℂ K.prop.FullSubcategory = gaussSum ℂ C₁ * gaussSum ℂ C₂ := by
    have hs₁ : ∑ x, c x * (twistScalar ℂ x.rep * qdim ℂ x.rep ^ 2) = -gaussSum ℂ C₁ := by
      rw [← hf.sum_twist_qdim_mul_hopfLinkScalar h₁]
      exact Finset.sum_congr rfl fun x _ => by rw [hcl x]; ring
    have hs₂ : ∑ y, d y * (twistScalar ℂ y.rep * qdim ℂ y.rep ^ 2) = -gaussSum ℂ C₂ := by
      rw [← hg.sum_twist_qdim_mul_hopfLinkScalar h₂]
      exact Finset.sum_congr rfl fun y _ => by rw [hdl y]; ring
    rw [gaussSum, key _ (fun z => twistScalar ℂ z.rep * qdim ℂ z.rep ^ 2)
      (fun x => twistScalar ℂ x.rep * qdim ℂ x.rep ^ 2)
      (fun y => twistScalar ℂ y.rep * qdim ℂ y.rep ^ 2)
      (fun s z h => by rw [(htw s z h).1, (htw s z h).2])
      (fun p => by rw [hθ, hq]; ring), hs₁, hs₂, ← gaussSum, ← gaussSum]
    ring
  have hdD : sphericalDim ℂ K.prop.FullSubcategory =
      sphericalDim ℂ C₁ * sphericalDim ℂ C₂ / 2 := by
    have hs₁ : ∑ x, c x * qdim ℂ x.rep ^ 2 = 0 := by
      rw [← hf.sum_qdim_mul_hopfLinkScalar h₁ hS₁]
      exact Finset.sum_congr rfl fun x _ => by rw [hcl x]; ring
    rw [sphericalDim, key _ (fun z => qdim ℂ z.rep ^ 2) (fun x => qdim ℂ x.rep ^ 2)
      (fun y => qdim ℂ y.rep ^ 2) (fun s z h => by rw [(htw s z h).2])
      (fun p => by rw [hq]; ring), hs₁, ← sphericalDim, ← sphericalDim]
    ring
  rw [hw] at hgauss hdim
  push_cast at hgauss hdim
  have hgP : gaussSum ℂ P = gaussSum ℂ C₁ * gaussSum ℂ C₂ / 2 := by
    linear_combination (-1 / 2 : ℂ) * hgauss + (1 / 2 : ℂ) * hgD
  have hdP : sphericalDim ℂ P = sphericalDim ℂ C₁ * sphericalDim ℂ C₂ / 4 := by
    linear_combination (-1 / 2 : ℂ) * hdim + (1 / 2 : ℂ) * hdD
  obtain ⟨r₁, hr₁, he₁⟩ := h₁.exists_sphericalDim_eq
  obtain ⟨r₂, hr₂, he₂⟩ := h₂.exists_sphericalDim_eq
  rw [multiplicativeCentralCharge, multiplicativeCentralCharge, multiplicativeCentralCharge, hgP,
    hdP, he₁, he₂, ← Complex.ofReal_mul, show ((r₁ * r₂ : ℝ) : ℂ) / 4 = ((r₁ * r₂ / 4 : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_mul hr₁.le,
    show Real.sqrt 4 = 2 by norm_num [Real.sqrt_eq_iff_eq_sq]]
  have n₁ : ((Real.sqrt r₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr₁).ne'
  have n₂ : ((Real.sqrt r₂ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hr₂).ne'
  push_cast
  field_simp

/-- Condensing the product of two fermions in the Deligne product of two modular categories with
positive dimensions gives a category whose central charge is the product of theirs. -/
theorem IsCondensation.multiplicativeCentralCharge_eq {f : C₁} (hf : IsFermion f) {g : C₂}
    (hg : IsFermion g) [Finite (SimpleClass C₁)] (hS₁ : IsUnit (sMatrix ℂ C₁))
    (h₁ : HasPositiveDimensions C₁) (h₂ : HasPositiveDimensions C₂)
    (hP : HasPositiveDimensions P)
    {F : (centralizer (ObjectProperty.singleton (G.obj (f, g)))).FullSubcategory ⥤ P}
    [F.Braided] [F.Additive] [F.Linear ℂ] (hF : IsCondensation ℂ (G.obj (f, g)) F) :
    multiplicativeCentralCharge P =
      multiplicativeCentralCharge C₁ * multiplicativeCentralCharge C₂ := by
  obtain ⟨-, hgen, R, ⟨adj⟩, ⟨i⟩⟩ := hF
  let K := centralizerSubcategory (ObjectProperty.singleton (G.obj (f, g)))
  let F' : K.prop.FullSubcategory ⥤ P := F
  let : F'.Braided := ‹F.Braided›
  have : F'.Additive := ‹F.Additive›
  have : F'.Linear ℂ := ‹F.Linear ℂ›
  exact multiplicativeCentralCharge_eq_mul_of_subcategory hG hf hg hS₁ h₁ h₂ hP K rfl F' hgen
    (R := R) adj i

end Product

namespace MinimalModularExtension

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {E : Type u'} [Category.{v'} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

/-- The central charge of a stacking is the product of the central charges. -/
theorem IsStacking.multiplicativeCentralCharge_eq {M : MinimalModularExtension B}
    {N : MinimalModularExtension E} {P : MinimalModularExtension B} (h : M.IsStacking N P)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier)
    (hP : letI := P.ribbon; HasPositiveDimensions P.carrier) :
    letI := M.ribbon; letI := N.ribbon; letI := P.ribbon
    multiplicativeCentralCharge P.carrier =
      multiplicativeCentralCharge M.carrier * multiplicativeCentralCharge N.carrier := by
  let := M.ribbon
  let := N.ribbon
  let := P.ribbon
  have : Finite (SimpleClass M.carrier) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  obtain ⟨-, -, f, g, hf, -, hg, -, Q, _, _, _, _, _, _, _, _, _, _, G, _, hG, F, _, _, _, hF, -⟩ :=
    h
  have := hf.simple
  have := hg.simple
  exact IsCondensation.multiplicativeCentralCharge_eq hG
    (M.isFermion_incl_obj hf (finrank_endomorphism_simple_eq_one ℂ f))
    (N.isFermion_incl_obj hg (finrank_endomorphism_simple_eq_one ℂ g))
    M.isModular.isUnit_sMatrix hM hN hP hF

/-- Additive central charges add under stacking. -/
theorem IsStacking.isAdditiveCentralCharge_add {M : MinimalModularExtension B}
    {N : MinimalModularExtension E} {P : MinimalModularExtension B} (h : M.IsStacking N P)
    (hM : letI := M.ribbon; HasPositiveDimensions M.carrier)
    (hN : letI := N.ribbon; HasPositiveDimensions N.carrier)
    (hP : letI := P.ribbon; HasPositiveDimensions P.carrier) {a b : ℚ}
    (ha : letI := M.ribbon; IsAdditiveCentralCharge M.carrier a)
    (hb : letI := N.ribbon; IsAdditiveCentralCharge N.carrier b) :
    letI := P.ribbon; IsAdditiveCentralCharge P.carrier (a + b) := by
  let := M.ribbon
  let := N.ribbon
  let := P.ribbon
  rw [IsAdditiveCentralCharge] at ha hb ⊢
  rw [h.multiplicativeCentralCharge_eq hM hN hP, ha, hb, ← Complex.exp_add]
  push_cast
  ring_nf

end MinimalModularExtension

end Canon
