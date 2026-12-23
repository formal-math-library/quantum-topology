import Canon.Lemmas.Links3.Proofs.ModularExtension.GluingModules
import Canon.Lemmas.Links3.Proofs.ModularExtension.GluingPairs

/-!
# The pairing algebra in a Deligne product

Let `K₁ : B ⥤ C₁` and `K₂ : B ⥤ C₂` be fully faithful braided functors and `G` the Deligne product
of `C₁` and of `C₂` with the reversed braiding. The proofs about stacking of extensions use an
algebra of the product with the properties of `Canon.IsGluing`. Such an algebra is the same as the
pairing algebra `FurtherTheorems.IsPairingAlgebra` of `B` for the functor `(x, y) ↦ K₁ x ⊠ K₂ y`.

* `exists_isGluing_of_isPairingAlgebra`, `isPairingAlgebra_of_isGluing`: the two directions.
* `isPairingAlgebra_iff`: the equivalence.
-/

namespace Published3.Links.GluingAlgebra

open CategoryTheory MonoidalCategory Limits Canon ExactPairing
open FurtherTheorems (IsPairingAlgebra)
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)

universe v v₁ v₂ v₃ u u₁ u₂ u₃ v' u'

section Representation

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  {Q : Type u'} [Category.{v'} Q] [Preadditive Q] [Linear ℂ Q] {F : B × B ⥤ Q} {L : Q}

section Natural

variable (φ : ∀ x y : B, (x ⊗ y ⟶ 𝟙_ B) ≃ (F.obj (x, y) ⟶ L))
  (hφ : ∀ {x x' y y' : B} (a : x ⟶ x') (b : y ⟶ y') (f : x' ⊗ y' ⟶ 𝟙_ B),
    φ x y ((a ⊗ₘ b) ≫ f) = F.map (Prod.mkHom a b) ≫ φ x' y' f)

include hφ

omit [Linear ℂ B] [Linear ℂ Q] in
/-- A natural correspondence is additive when the functor is additive in the first variable. -/
theorem map_add_of_natural [MonoidalPreadditive B] [HasBinaryBiproducts B]
    (hF : ∀ {x x' : B} (a a' : x ⟶ x') (y : B), F.map (Prod.mkHom (a + a') (𝟙 y)) =
      F.map (Prod.mkHom a (𝟙 y)) + F.map (Prod.mkHom a' (𝟙 y)))
    {x y : B} (f g : x ⊗ y ⟶ 𝟙_ B) : φ x y (f + g) = φ x y f + φ x y g := by
  let h : (x ⊞ x) ⊗ y ⟶ 𝟙_ B := biprod.fst ▷ y ≫ f + biprod.snd ▷ y ≫ g
  have h1 : (biprod.inl ⊗ₘ 𝟙 y) ≫ h = f := by
    simp [h, ← comp_whiskerRight_assoc]
  have h2 : (biprod.inr ⊗ₘ 𝟙 y) ≫ h = g := by
    simp [h, ← comp_whiskerRight_assoc]
  have h3 : ((biprod.inl + biprod.inr) ⊗ₘ 𝟙 y) ≫ h = f + g := by
    rw [MonoidalPreadditive.add_tensor, Preadditive.add_comp, h1, h2]
  rw [← h3, hφ, hF, Preadditive.add_comp, ← hφ, ← hφ, h1, h2]

/-- A natural correspondence is linear when the functor is linear in the first variable. -/
theorem map_smul_of_natural [MonoidalPreadditive B] [MonoidalLinear ℂ B]
    (hF : ∀ {x x' : B} (c : ℂ) (a : x ⟶ x') (y : B), F.map (Prod.mkHom (c • a) (𝟙 y)) =
      c • F.map (Prod.mkHom a (𝟙 y)))
    {x y : B} (c : ℂ) (f : x ⊗ y ⟶ 𝟙_ B) : φ x y (c • f) = c • φ x y f := by
  have h : ((c • 𝟙 x) ⊗ₘ 𝟙 y) ≫ f = c • f := by
    simp [MonoidalLinear.smul_whiskerRight]
  rw [← h, hφ, hF, Linear.smul_comp, ← hφ]
  simp

end Natural

variable {L₀ : Q} (R₀ : HomRepresentation ℂ F (centralTensor B) L₀)
  (φ : ∀ x, ((centralTensor B).obj x ⟶ 𝟙_ B) ≃ₗ[ℂ] (F.obj x ⟶ L))
  (hφ : ∀ {x y : B × B} (f : x ⟶ y) (u : (centralTensor B).obj y ⟶ 𝟙_ B),
    F.map f ≫ φ y u = φ x ((centralTensor B).map f ≫ u))

/-- The comparison of a representing object with another object that has the same morphisms. -/
def comparison : L₀ ⟶ L :=
  ∑ i, R₀.proj i ≫ φ _ (R₀.functional i)

include hφ in
/-- Morphisms between values of the functor act on both correspondences in the same way. -/
theorem comp_eq_of_natural {x y : B × B} (g : F.obj x ⟶ F.obj y)
    (u : (centralTensor B).obj y ⟶ 𝟙_ B) :
    g ≫ φ y u = φ x ((R₀.ι x).symm (g ≫ R₀.ι y u)) := by
  induction R₀.mem_span x y g using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨g₀, rfl⟩ := hg
    rw [hφ, R₀.natural, LinearEquiv.symm_apply_apply]
  | zero => simp
  | add a b _ _ ha hb => simp only [Preadditive.add_comp, map_add, ha, hb]
  | smul c a _ ha => simp only [Linear.smul_comp, map_smul, ha]

include hφ in
/-- The comparison takes one correspondence to the other. -/
theorem ι_comp_comparison {x : B × B} (u : (centralTensor B).obj x ⟶ 𝟙_ B) :
    R₀.ι x u ≫ comparison R₀ φ = φ x u := by
  rw [comparison, Preadditive.comp_sum]
  simp only [← Category.assoc, comp_eq_of_natural R₀ φ hφ]
  rw [← map_sum, ← map_sum]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, R₀.total, Category.comp_id, LinearEquiv.symm_apply_apply]

/-- A section of the comparison makes the other object a representing object. -/
def representation (s : L ⟶ L₀) (hs : s ≫ comparison R₀ φ = 𝟙 L) :
    HomRepresentation ℂ F (centralTensor B) L where
  ι := φ
  natural := hφ
  n := R₀.n
  index := R₀.index
  proj i := s ≫ R₀.proj i
  functional := R₀.functional
  total := by
    rw [← hs, comparison, Preadditive.comp_sum]
    simp only [Category.assoc]
  mem_span := R₀.mem_span

end Representation

variable {B : Type u} [Category.{v} B] [Abelian B] [Linear ℂ B] [MonoidalCategory B]
  [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B] [BraidedCategory B]
  [IsFusionCategory ℂ B]
  {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear ℂ C₁] [MonoidalCategory C₁]
  [MonoidalPreadditive C₁] [MonoidalLinear ℂ C₁] [RigidCategory C₁] [BraidedCategory C₁]
  [RibbonCategory C₁] [IsFusionCategory ℂ C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear ℂ C₂] [MonoidalCategory C₂]
  [MonoidalPreadditive C₂] [MonoidalLinear ℂ C₂] [RigidCategory C₂] [BraidedCategory C₂]
  [RibbonCategory C₂] [IsFusionCategory ℂ C₂]
  {Q : Type u₃} [Category.{v₃} Q] [Abelian Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q] [BraidedCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]
  {K₁ : B ⥤ C₁} [K₁.Braided] {K₂ : B ⥤ C₂} [K₂.Braided]

section Properties

variable {J₁ : C₁ ⥤ Q} [J₁.Monoidal] {J₂ : C₂ ⥤ Q} [J₂.Monoidal]
  {e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q} {L : Q} [MonObj L] [IsCommMonObj L]
  [ExactPairing L L] {t : L ⟶ 𝟙_ Q} (h : IsGluing K₁ K₂ J₁ J₂ e L t)

include h

/-- The images of `B` under the first functor meet the algebra in the unit alone. -/
theorem bijective_of_isGluing [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful] [J₁.Additive]
    [J₁.Linear ℂ] [J₁.Faithful] (z : B) :
    Function.Bijective fun f : z ⟶ 𝟙_ B =>
      (K₁ ⋙ J₁).map f ≫ η (K₁ ⋙ J₁) ≫ MonObj.one (X := L) := by
  constructor
  · intro f g hfg
    have h1 := hfg =≫ t
    simp only [Category.assoc] at h1
    rw [h.one_comp, Category.comp_id, cancel_mono] at h1
    exact (K₁ ⋙ J₁).map_injective h1
  · intro g
    have hs := isSplittingFamily_simpleRep ℂ (C := B)
    obtain ⟨n, s, p, r, hpr⟩ := hs.exists_sum_eq_id z
    have key (k : Fin n) : ∃ f : (s k).rep ⟶ 𝟙_ B,
        (K₁ ⋙ J₁).map f ≫ η (K₁ ⋙ J₁) ≫ MonObj.one (X := L) = (K₁ ⋙ J₁).map (r k) ≫ g := by
      by_cases h0 : (K₁ ⋙ J₁).map (r k) ≫ g = 0
      · exact ⟨0, by rw [h0, (K₁ ⋙ J₁).map_zero, zero_comp]⟩
      have : Simple (K₁.obj (s k).rep) := simple_obj_of_fullyFaithful (k := ℂ) K₁ _
      obtain ⟨i⟩ := h.iso_unit_left (K₁.obj (s k).rep) this _ h0
      let j : (s k).rep ≅ 𝟙_ B := K₁.preimageIso (i ≪≫ Functor.Monoidal.εIso K₁)
      have := simple_unit ℂ (C := Q)
      have hone : MonObj.one (X := L) ≠ 0 := fun h0 => id_nonzero (𝟙_ Q) (by
        rw [← h.one_comp, h0, zero_comp])
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hone).1 h.finrank_hom_unit
        (ε (K₁ ⋙ J₁) ≫ (K₁ ⋙ J₁).map (j.inv ≫ r k) ≫ g)
      refine ⟨c • j.hom, ?_⟩
      rw [Functor.map_smul, Linear.smul_comp, ← Linear.comp_smul, ← Linear.comp_smul, hc,
        Functor.Monoidal.η_ε_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc]
    choose f hf using key
    refine ⟨∑ k, p k ≫ f k, ?_⟩
    calc _ = ∑ k, (K₁ ⋙ J₁).map (p k) ≫ (K₁ ⋙ J₁).map (f k) ≫ η (K₁ ⋙ J₁) ≫
          MonObj.one (X := L) := by
          simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc]
      _ = (K₁ ⋙ J₁).map (∑ k, p k ≫ r k) ≫ g := by
          simp only [hf, Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc]
      _ = g := by rw [hpr, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The images of pairs generate the algebra. -/
theorem hom_ext_of_isGluing {Z : Q} (u v : L ⟶ Z)
    (huv : ∀ (x y : B) (g : (K₁ ⋙ J₁).obj x ⊗ (K₂ ⋙ J₂).obj y ⟶ L), g ≫ u = g ≫ v) : u = v := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  by_contra hne
  obtain ⟨s, _, r, hr⟩ := exists_simple_retract_comp_ne_zero (sub_ne_zero.2 hne)
  obtain ⟨i⟩ := SimpleClass.rep_mk s
  obtain ⟨p, hp⟩ := e.surjective (SimpleClass.mk s)
  have hm : multiplicity ℂ L (e p) ≠ 0 := by
    rw [multiplicity_eq_finrank_hom, ← pos_iff_ne_zero, Module.finrank_pos_iff_exists_ne_zero, hp]
    exact ⟨i.hom ≫ r.i, fun h0 => hr (by
      rw [(cancel_epi i.hom).1 (h0.trans comp_zero.symm), zero_comp])⟩
  obtain ⟨⟨x, ⟨a⟩⟩, ⟨y, ⟨b⟩⟩⟩ := h.essImage_of_multiplicity_ne_zero p hm
  obtain ⟨l⟩ := h.rep_iso p
  let q : (K₁ ⋙ J₁).obj x ⊗ (K₂ ⋙ J₂).obj y ≅ s :=
    tensorIso (J₁.mapIso a) (J₂.mapIso b) ≪≫ l.symm ≪≫ eqToIso (congrArg SimpleClass.rep hp) ≪≫ i
  refine hr ((cancel_epi q.hom).1 ?_)
  have := huv x y (q.hom ≫ r.i)
  rw [comp_zero, Preadditive.comp_sub, Preadditive.comp_sub, sub_eq_zero, ← Category.assoc,
    ← Category.assoc, this]

end Properties

variable [K₁.Additive] [K₁.Linear ℂ] [K₁.Full] [K₁.Faithful] [K₂.Additive] [K₂.Linear ℂ] [K₂.Full]
  [K₂.Faithful] {G : C₁ × Reversed C₂ ⥤ Q} [G.Monoidal]

/-- The pairing algebra represents the functionals on pairs. -/
theorem exists_homRepresentation (hG : IsRibbonDeligneProduct ℂ G) {L : Q} [M : MonObj L]
    (h : IsPairingAlgebra (TensorAlgebra.pairs K₁ K₂ G) L) :
    ∃ R : HomRepresentation ℂ (TensorAlgebra.pairs K₁ K₂ G) (centralTensor B) L, M = R.monObj ∧
      ∀ i, ∃ b : B, ∃ h : R.index i = (b, (bᘁ : B)),
        (centralTensor B).map (eqToHom h.symm) ≫ R.functional i =
          (β_ b (bᘁ : B)).hom ≫ ε_ b (bᘁ : B) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  obtain ⟨e, he⟩ := TensorAlgebra.exists_pairs_equiv K₁ K₂ hG
  obtain ⟨L₀, R₀, hR₀⟩ := TensorAlgebra.exists_representation K₁ K₂ hG
  have hadd : ∀ {x x' : B} (a a' : x ⟶ x') (y : B),
      (TensorAlgebra.pairs K₁ K₂ G).map (Prod.mkHom (a + a') (𝟙 y)) =
        (TensorAlgebra.pairs K₁ K₂ G).map (Prod.mkHom a (𝟙 y)) +
          (TensorAlgebra.pairs K₁ K₂ G).map (Prod.mkHom a' (𝟙 y)) := fun {x x'} a a' y => by
    rw [← he (x, y) (x', y), ← he (x, y) (x', y), ← he (x, y) (x', y), TensorProduct.add_tmul,
      map_add]
  have hsmul : ∀ {x x' : B} (c : ℂ) (a : x ⟶ x') (y : B),
      (TensorAlgebra.pairs K₁ K₂ G).map (Prod.mkHom (c • a) (𝟙 y)) =
        c • (TensorAlgebra.pairs K₁ K₂ G).map (Prod.mkHom a (𝟙 y)) := fun {x x'} c a y => by
    rw [← he (x, y) (x', y), ← he (x, y) (x', y), ← TensorProduct.smul_tmul', map_smul]
  have := Abelian.hasBinaryBiproducts (C := B)
  let ψ : ∀ x : B × B, ((centralTensor B).obj x ⟶ 𝟙_ B) ≃ₗ[ℂ]
      ((TensorAlgebra.pairs K₁ K₂ G).obj x ⟶ L) := fun x =>
    { φ x.1 x.2 with
      map_add' := map_add_of_natural φ h1 hadd
      map_smul' := map_smul_of_natural φ h1 hsmul }
  have hψ : ∀ {x y : B × B} (f : x ⟶ y) (u : (centralTensor B).obj y ⟶ 𝟙_ B),
      (TensorAlgebra.pairs K₁ K₂ G).map f ≫ ψ y u = ψ x ((centralTensor B).map f ≫ u) :=
    fun f u => (h1 f.1 f.2 u).symm
  have : Epi (comparison R₀ ψ) := ⟨fun u v huv => h4 u v fun x y f => by
    have := ι_comp_comparison R₀ ψ hψ (x := (x, y)) f
    change ψ (x, y) f ≫ u = ψ (x, y) f ≫ v
    rw [← this, Category.assoc, Category.assoc, huv]⟩
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  obtain ⟨r, hr⟩ := exists_retract_of_epi (comparison R₀ ψ)
  let R := representation R₀ ψ hψ r.i (hr ▸ r.retract)
  refine ⟨R, MonObj.ext _ _ ?_, hR₀⟩
  refine R.hom_ext₂ fun x u y v => ?_
  exact (h3 u v).symm.trans (R.ι_tensor_mul u v).symm

/-- The pairing algebra has the properties that the stacking of extensions uses. -/
theorem exists_isGluing_of_isPairingAlgebra [RibbonCategory B] (hG : IsRibbonDeligneProduct ℂ G)
    (hB : HasPositiveDimensions B) (h₁ : HasPositiveDimensions C₁) (h₂ : HasPositiveDimensions C₂)
    {L : Q} [MonObj L] (h : IsPairingAlgebra (TensorAlgebra.pairs K₁ K₂ G) L) :
    ∃ (_ : IsCommMonObj L) (_ : ExactPairing L L) (t : L ⟶ 𝟙_ Q)
      (e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q),
      IsGluing K₁ K₂ (GluingData.leftImage G) (GluingData.rightImage G) e L t := by
  obtain ⟨R, rfl, hR⟩ := exists_homRepresentation hG h
  let := R.monObj
  have hQ := hasPositiveDimensions_deligneProduct hG h₁ (Reversed.hasPositiveDimensions C₂ h₂)
  obtain ⟨hc, hrank, htw, hsep, t, p, hone, hp⟩ :=
    TensorAlgebra.isCommMonObj_and_separable hG R hB h₁ h₂ hQ hR
  obtain ⟨e, he⟩ := exists_equiv_simpleClass hG.isDeligneProduct
  refine ⟨hc, p, t, e, ?_⟩
  exact
    { pos := hQ
      map_braiding_inv := GluingData.map_braiding_right hG
      centralizes := GluingData.centralizes_images hG
      rep_iso := fun q => ⟨(he q).some ≪≫ G.mapIso (Iso.prod (ρ_ q.1.rep).symm
        (λ_ ((Reversed.lift (𝟭 C₂)).obj q.2.rep)).symm) ≪≫
          (Functor.Monoidal.μIso G (q.1.rep, 𝟙_ (Reversed C₂))
            (𝟙_ C₁, (Reversed.lift (𝟭 C₂)).obj q.2.rep)).symm⟩
      twist_eq := fun q => by
        have := hasScalarEnd_pairObj hG.isDeligneProduct q
        have : HasScalarEnd_o ℂ (C := Reversed C₂) (SimpleClass.rep (C := C₂) q.2) :=
          inferInstanceAs (HasScalarEnd_o ℂ (SimpleClass.rep (C := C₂) q.2))
        exact (twistScalar_congr (k := ℂ) (he q).some).trans
          ((twistScalar_pairObj hG q).trans
            (congrArg _ (Reversed.twistScalar_eq C₂ q.2.rep)))
      finrank_hom_unit := hrank
      one_comp := hone
      evaluation_eq := hp
      twist_algebra := htw
      separable := hsep
      iso_unit_left := fun x _ g hg => GluingData.iso_unit_of_hom_left hG R x g hg
      iso_unit_right := fun y _ g hg => GluingData.iso_unit_of_hom_right hG R y g hg
      essImage_of_multiplicity_ne_zero :=
        GluingData.essImage_of_multiplicity_ne_zero hG R fun q => he q
      hopfLink_eq := fun q => GluingData.hopfLinkScalar_algebra hG R (fun q => he q) h₂ q
      exists_free_natIso := GluingData.exists_images_free_natIso hG R }

omit [K₂.Additive] [K₂.Linear ℂ] [K₂.Full] [K₂.Faithful] in
/-- An algebra with the properties that the stacking of extensions uses is the pairing algebra. -/
theorem isPairingAlgebra_of_isGluing (hG : IsRibbonDeligneProduct ℂ G)
    {e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q} {L : Q} [MonObj L] [IsCommMonObj L]
    [ExactPairing L L] {t : L ⟶ 𝟙_ Q}
    (h : IsGluing K₁ K₂ (GluingData.leftImage G) (GluingData.rightImage G) e L t) :
    IsPairingAlgebra (TensorAlgebra.pairs K₁ K₂ G) L := by
  obtain ⟨⟨_, _⟩, _, _⟩ := GluingData.linear_images hG
  let : (GluingData.leftImage G).Braided :=
    { braided := fun x y => GluingData.map_braiding_left hG x y }
  have : Simple (C := Reversed C₂) (𝟙_ (Reversed C₂)) := simple_unit ℂ (C := Reversed C₂)
  have : (GluingData.leftImage G).Faithful :=
    ⟨fun {x y} => (GluingData.map_bijective_left hG x y (𝟙_ (Reversed C₂))).1⟩
  obtain ⟨θ, hθ⟩ := h.exists_free_natIso
  let F := FreeModule.free (CentralAlgebra.centralOf L)
  let θ' : (K₁ ⋙ GluingData.leftImage G) ⋙ F ≅ (K₂ ⋙ GluingData.rightImage G) ⋙ F :=
    Functor.associator _ _ _ ≪≫ θ ≪≫ (Functor.associator _ _ _).symm
  have : NatTrans.IsMonoidal θ'.hom := by
    simp only [θ', Iso.trans_hom, Iso.symm_hom]
    infer_instance
  have := isMonoidal_factorIso K₁ K₂ G hG.map_braiding
  refine isPairingAlgebra_of_iso (factorIso K₁ K₂ G)
    (isPairingAlgebra_of_natIso L θ' (fun x y => ?_) (bijective_of_isGluing h)
      (hom_ext_of_isGluing h))
  exact (h.centralizes (K₁.obj x) (K₂.obj y)).symm

/-- In the Deligne product of two extensions, the second with the reversed braiding, the pairing
algebra is the algebra with the properties that the stacking of extensions uses. -/
theorem isPairingAlgebra_iff [RibbonCategory B] (hG : IsRibbonDeligneProduct ℂ G)
    (hB : HasPositiveDimensions B) (h₁ : HasPositiveDimensions C₁) (h₂ : HasPositiveDimensions C₂)
    (L : Q) [MonObj L] :
    IsPairingAlgebra (TensorAlgebra.pairs K₁ K₂ G) L ↔
      ∃ (_ : IsCommMonObj L) (_ : ExactPairing L L) (t : L ⟶ 𝟙_ Q)
        (e : SimpleClass C₁ × SimpleClass C₂ ≃ SimpleClass Q),
        IsGluing K₁ K₂ (GluingData.leftImage G) (GluingData.rightImage G) e L t :=
  ⟨exists_isGluing_of_isPairingAlgebra hG hB h₁ h₂,
    fun ⟨_, _, _, _, h⟩ => isPairingAlgebra_of_isGluing hG h⟩

end Published3.Links.GluingAlgebra
