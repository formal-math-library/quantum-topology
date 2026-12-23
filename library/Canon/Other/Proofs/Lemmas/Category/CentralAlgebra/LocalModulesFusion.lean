import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.LocalModules
import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency
import Canon.Other.Proofs.Lemmas.Category.Ribbon.FunctorDim
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Semisimple.Subcategory
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The fusion category of local modules

The local modules over a separable connected commutative algebra with trivial twist form a braided
ribbon fusion category. The dimension of a local module, times the dimension of the algebra, is the
dimension of its underlying object, so positive dimensions pass to local modules.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents Limits MonoidalCategory ExactPairing
open scoped MonObj

namespace Canon

universe w v u

variable {Q : Type u} [Category.{v} Q] [MonoidalCategory Q] [BraidedCategory Q] {A : Q}
  [MonObj A] [IsCommMonObj A]

open CentralAlgebra FreeModule

section Preadditive

variable [Preadditive Q] [MonoidalPreadditive Q]

omit [IsCommMonObj A] in
/-- The zero map absorbs the double braiding. -/
theorem FreeModule.absorbsMonodromy_zero (X Y : FreeModule (centralOf A)) :
    AbsorbsMonodromy (0 : X ⟶ Y) := by
  simp [AbsorbsMonodromy]

omit [IsCommMonObj A] in
/-- A sum of absorbing maps absorbs. -/
theorem FreeModule.AbsorbsMonodromy.add {X Y : FreeModule (centralOf A)} {f g : X ⟶ Y}
    (hf : AbsorbsMonodromy f) (hg : AbsorbsMonodromy g) : AbsorbsMonodromy (f + g) := by
  simp only [AbsorbsMonodromy] at hf hg ⊢
  simp only [add_map, Preadditive.comp_add, hf, hg]

instance : (isLocalModule A).ContainsZero := by
  obtain ⟨Z, hZ⟩ : ∃ Z : ModuleCompletion (centralOf A), IsZero Z :=
    ⟨⟨𝟙_ _, 0, by simp⟩, by
      rw [IsZero.iff_id_eq_zero]
      exact Karoubi.hom_ext _ _ rfl⟩
  refine ⟨Z, hZ, ?_⟩
  have h : Z.p = 0 := congrArg Karoubi.Hom.f ((IsZero.iff_id_eq_zero Z).1 hZ)
  change AbsorbsMonodromy Z.p
  rw [h]
  exact absorbsMonodromy_zero _ _

omit [IsCommMonObj A] in
/-- A finite sum of absorbing maps absorbs. -/
theorem FreeModule.absorbsMonodromy_sum {J : Type*} (s : Finset J) {X Y : FreeModule (centralOf A)}
    (f : J → (X ⟶ Y)) (h : ∀ j, AbsorbsMonodromy (f j)) : AbsorbsMonodromy (∑ j ∈ s, f j) :=
  Finset.sum_induction _ AbsorbsMonodromy (fun _ _ => AbsorbsMonodromy.add)
    (absorbsMonodromy_zero X Y) fun j _ => h j

instance : (isLocalModule A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨fun X ⟨pr⟩ => by
    classical
    cases nonempty_fintype J
    have hl := (IsLimit.postcomposeHomEquiv Discrete.natIsoFunctor _).symm pr.isLimit
    have ht := IsBilimit.total (biconeIsBilimitOfLimitConeOfIsLimit hl)
    have hp : X.p = ∑ j, ((Bicone.ofLimitCone hl).π j).f ≫ ((Bicone.ofLimitCone hl).ι j).f := by
      have h := congrArg Karoubi.Hom.f ht
      rw [Karoubi.sum_hom] at h
      exact h.symm
    change AbsorbsMonodromy X.p
    rw [hp]
    refine absorbsMonodromy_sum _ _ fun j => ?_
    rw [← Karoubi.comp_p ((Bicone.ofLimitCone hl).π j)]
    exact (AbsorbsMonodromy.comp_left (pr.prop_diag_obj ⟨j⟩) _).comp _⟩

instance [HasFiniteBiproducts Q] : HasFiniteBiproducts (LocalModules A) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end Preadditive

namespace LocalModules

section Fusion

variable {k : Type w} [Field k] [Abelian Q] [Linear k Q] [MonoidalPreadditive Q]
  [MonoidalLinear k Q] [RigidCategory Q] [IsFusionCategory k Q]

include k

/-- Local modules over a separable algebra are closed under subobjects. -/
theorem isClosedUnderSubobjects (hA : CentralAlgebra.IsSeparable (centralOf A)) :
    (isLocalModule A).IsClosedUnderSubobjects :=
  ⟨fun {_ _} f _ hY => by
    obtain ⟨g, hg⟩ := ModuleCompletion.exists_generalisedInverse (k := k) hA f
    exact ObjectProperty.prop_of_retract _
      ⟨f, g, by rw [← cancel_mono f, Category.assoc, hg, Category.id_comp]⟩ hY⟩

/-- Local modules over a separable algebra are closed under quotients. -/
theorem isClosedUnderQuotients (hA : CentralAlgebra.IsSeparable (centralOf A)) :
    (isLocalModule A).IsClosedUnderQuotients :=
  ⟨fun {_ _} f _ hX => by
    obtain ⟨g, hg⟩ := ModuleCompletion.exists_generalisedInverse (k := k) hA f
    exact ObjectProperty.prop_of_retract _
      ⟨g, f, by rw [← cancel_epi f, hg, Category.comp_id]⟩ hX⟩

/-- Local modules over a separable algebra form an abelian category. -/
@[instance_reducible]
def abelian (hA : CentralAlgebra.IsSeparable (centralOf A)) : Abelian (LocalModules A) :=
  letI := ModuleCompletion.abelian (k := k) hA
  haveI := isClosedUnderSubobjects (k := k) hA
  haveI := isClosedUnderQuotients (k := k) hA
  inferInstance

/-- Local modules over a separable connected algebra form a fusion category. -/
theorem isFusionCategory (hA : CentralAlgebra.IsSeparable (centralOf A))
    (hconn : Module.finrank k (𝟙_ Q ⟶ A) = 1) :
    letI := abelian (k := k) hA
    IsFusionCategory k (LocalModules A) := by
  let := ModuleCompletion.abelian (k := k) hA
  have := ModuleCompletion.isFusionCategory hA hconn
  have := isClosedUnderSubobjects (k := k) hA
  have := isClosedUnderQuotients (k := k) hA
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := ModuleCompletion (centralOf A))
  have : Finite (SimpleClass (ModuleCompletion (centralOf A))) :=
    IsMultifusionCategory.finite_simpleClass (k := k)
  have := isSemisimpleCategory_fullSubcategory (isLocalModule A)
  let := abelian (k := k) hA
  exact
    { finiteDimensional_hom := fun X Y => finite_hom_fullSubcategory (isLocalModule A) k X Y
      finite_simpleClass := finite_simpleClass_fullSubcategory (isLocalModule A)
      finrank_end_unit := (InducedCategory.homLinearEquiv (R := k)).finrank_eq.trans
        (IsFusionCategory.finrank_end_unit (k := k) (C := ModuleCompletion (centralOf A))) }

end Fusion

section Dimension

variable [RigidCategory Q] [RibbonCategory Q]

/-- The closure of an endomorphism of a free module, seen in `Q`. -/
theorem _root_.Canon.FreeModule.closure_map {X : FreeModule (centralOf A)} (f : X ⟶ X) :
    ((FreeModule.free (centralOf A)).map (pivotalCoevaluation X.of) ≫ Xᘁ ◁ f ≫ ε_ X Xᘁ).map =
      (λ_ A).hom ≫ leftPartialTrace X.of f.map ≫ (λ_ A).inv := by
  change (pivotalCoevaluation X.of ▷ A) ≫ (Xᘁ ◁ f).map ≫
    (𝟙 _ ≫ (ε_ X.of X.ofᘁ ▷ A) ≫ 𝟙 _) = _
  rw [whiskerLeft_map]
  simp [leftPartialTrace]
  rfl

/-- Creating, twisting and braiding free generators gives the pivotal coevaluation. -/
theorem _root_.Canon.FreeModule.coevaluation_twist_braid (X : FreeModule (centralOf A)) :
    η_ X Xᘁ ≫ (generatorTwist X).hom ▷ Xᘁ ≫ (braid X Xᘁ).hom =
      (FreeModule.free (centralOf A)).map (pivotalCoevaluation X.of) := by
  refine hom_ext ?_
  rw [pivotalCoevaluation_eq_leftCoevaluation, RibbonCategory.leftCoevaluation,
    ← BraidedCategory.braiding_naturality_left]
  change (𝟙 _ ≫ η_ X.of X.ofᘁ ▷ A ≫ 𝟙 _) ≫ ((generatorTwist X).hom ▷ Xᘁ).map ≫
    (braid X Xᘁ).hom.map = (η_ X.of X.ofᘁ ≫ (RibbonCategory.twist X.of).hom ▷ X.ofᘁ ≫
      (β_ X.of X.ofᘁ).hom) ▷ A
  rw [whiskerRight_map, generatorTwist_hom_map, braid_hom_map]
  simp only [swap, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc, Category.id_comp, comp_whiskerRight]
  set Y : Q := (X.ofᘁ : Q)
  set b := (β_ Y A).hom
  set θ := (RibbonCategory.twist X.of).hom
  calc _ = η_ X.of Y ▷ A ⊗≫ (X.of ◁ b ≫ θ ▷ (A ⊗ Y)) ⊗≫ X.of ◁ (β_ Y A).inv ⊗≫
        (β_ X.of Y).hom ▷ A := by monoidal
    _ = η_ X.of Y ▷ A ⊗≫ θ ▷ (Y ⊗ A) ⊗≫ X.of ◁ (b ≫ (β_ Y A).inv) ⊗≫
        (β_ X.of Y).hom ▷ A := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [Iso.hom_inv_id]; monoidal

variable (hθ : (RibbonCategory.twist A).hom = 𝟙 A)

include hθ

/-- The dimension of a local module is the closure of its idempotent. -/
theorem catDim_hom_f (P : LocalModules A) :
    letI := ribbonCategory hθ
    (catDim P).hom.f = (FreeModule.free (centralOf A)).map (pivotalCoevaluation P.obj.X.of) ≫
      (P.obj.X)ᘁ ◁ P.obj.p ≫ ε_ P.obj.X (P.obj.X)ᘁ := by
  let := ribbonCategory hθ
  rw [catDim_eq_loop P Pᘁ (p := HasRightDual.exact)]
  change (η_ P.obj.X (P.obj.X)ᘁ ≫ (P.obj.p ⊗ₘ rightAdjointMate P.obj.p)) ≫
    (((generatorTwist P.obj.X).hom ≫ P.obj.p) ⊗ₘ rightAdjointMate P.obj.p) ≫
      ((P.obj.p ⊗ₘ rightAdjointMate P.obj.p) ≫ (braid P.obj.X (P.obj.X)ᘁ).hom) ≫
        (rightAdjointMate P.obj.p ⊗ₘ P.obj.p) ≫ ε_ P.obj.X (P.obj.X)ᘁ = _
  simp only [Category.assoc]
  have hR : AbsorbsMonodromy (rightAdjointMate P.obj.p) := (P : LocalModules A)ᘁ.property
  have hp' : rightAdjointMate P.obj.p ≫ rightAdjointMate P.obj.p = rightAdjointMate P.obj.p := by
    rw [← comp_rightAdjointMate, Karoubi.idem]
  rw [tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, hp', hp',
    idem_comp_twist hθ, Category.assoc, Karoubi.idem,
    ← tensor_comp_braid _ hR, tensorHom_comp_tensorHom_assoc, hp', Category.assoc, Karoubi.idem]
  rw [← whiskerRight_comp_tensorHom, Category.assoc,
    reassoc_of% (hR.tensorHom_comp_braid P.obj.p), tensorHom_def', Category.assoc,
    rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc, Karoubi.idem,
    reassoc_of% (coevaluation_twist_braid P.obj.X)]
  rfl

end Dimension

section PositiveDimensions

variable [Abelian Q] [Linear ℂ Q] [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [RigidCategory Q]
  [RibbonCategory Q] [IsFusionCategory ℂ Q]

/-- The dimension of a local module times that of the algebra is the trace of its idempotent. -/
theorem qdim_mul_qdim (hA : CentralAlgebra.IsSeparable (centralOf A))
    (hconn : Module.finrank ℂ (𝟙_ Q ⟶ A) = 1) (hθ : (RibbonCategory.twist A).hom = 𝟙 A)
    (P : LocalModules A) :
    letI := abelian (k := ℂ) hA
    letI := ribbonCategory hθ
    haveI := isFusionCategory (k := ℂ) hA hconn
    qdim ℂ P * qdim ℂ A = scalarTrace ℂ (P.obj.X.of ⊗ A) P.obj.p.map := by
  let := abelian (k := ℂ) hA
  let := ribbonCategory hθ
  have := isFusionCategory (k := ℂ) hA hconn
  rw [← scalarTrace_leftPartialTrace]
  set d := qdim ℂ P
  have he : catDim P = d • 𝟙 (𝟙_ (LocalModules A)) := endScalar_eq_iff.1 rfl
  have h : (catDim P).hom.f.map = d • 𝟙 (𝟙_ Q ⊗ A) := by rw [he]; rfl
  rw [catDim_hom_f hθ P, closure_map] at h
  have h' : leftPartialTrace P.obj.X.of P.obj.p.map = d • 𝟙 A := by
    have := congrArg (fun g => (λ_ A).inv ≫ g ≫ (λ_ A).hom) h
    simpa using this
  rw [h', map_smul, scalarTrace_id, smul_eq_mul]

/-- An object other than zero has positive dimension. -/
theorem _root_.Canon.HasPositiveDimensions.exists_qdim_eq_of_id_ne_zero
    (hpos : HasPositiveDimensions Q) {X : Q} (hX : 𝟙 X ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ qdim ℂ X = r := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := Q)
  have : Finite (SimpleClass Q) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := simple_unit ℂ (C := Q)
  choose r hr he using fun s : SimpleClass Q => hpos s.rep inferInstance
  obtain ⟨n, T, p, i, hT, -, htot⟩ := (IsSemisimpleCategory.isSemisimpleObject X).exists_total
  obtain ⟨a, ha⟩ : ∃ a, i a ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hX (by rw [← htot]; exact Finset.sum_eq_zero fun a _ => by rw [hall a, comp_zero])
  have := hT a
  obtain ⟨e⟩ := SimpleClass.rep_mk (T a)
  refine ⟨∑ s : SimpleClass Q, (multiplicity ℂ X s : ℝ) * r s,
    Finset.sum_pos' (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hr s).le)
      ⟨SimpleClass.mk (T a), Finset.mem_univ _, mul_pos (Nat.cast_pos.2 ?_) (hr _)⟩, ?_⟩
  · rw [multiplicity_eq_finrank_hom]
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨e.hom ≫ i a, fun h => ha (by
      rw [← cancel_epi e.hom, h, comp_zero])⟩
  · rw [qdim_eq_sum_multiplicity]
    push_cast
    exact Finset.sum_congr rfl fun s _ => by
      rw [show qdim ℂ s.rep = r s from endScalar_eq_iff.2 (he s)]

/-- Positive dimensions pass to local modules. -/
theorem hasPositiveDimensions (hA : CentralAlgebra.IsSeparable (centralOf A))
    (hconn : Module.finrank ℂ (𝟙_ Q ⟶ A) = 1) (hθ : (RibbonCategory.twist A).hom = 𝟙 A)
    (hpos : HasPositiveDimensions Q) :
    letI := abelian (k := ℂ) hA
    letI := ribbonCategory hθ
    HasPositiveDimensions (LocalModules A) := by
  let := abelian (k := ℂ) hA
  let := ribbonCategory hθ
  have := isFusionCategory (k := ℂ) hA hconn
  intro P hP
  obtain ⟨U, i, e, hie, hei⟩ := ModuleCompletion.exists_underlying P.obj
  have hA0 : 𝟙 A ≠ 0 := fun h => by
    have : Subsingleton (𝟙_ Q ⟶ A) :=
      ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hU : 𝟙 U ≠ 0 := fun h => id_nonzero P <| ObjectProperty.hom_ext _ <| Karoubi.hom_ext _ _ <|
    FreeModule.hom_ext (by
      change P.obj.p.map = 0
      rw [← hei, ← Category.id_comp i, h, zero_comp, comp_zero])
  obtain ⟨a, ha, hqa⟩ := hpos.exists_qdim_eq_of_id_ne_zero hA0
  obtain ⟨u, hu, hqu⟩ := hpos.exists_qdim_eq_of_id_ne_zero hU
  refine ⟨u / a, div_pos hu ha, endScalar_eq_iff.1 ?_⟩
  have h := qdim_mul_qdim hA hconn hθ P
  rw [← hei, scalarTrace_comm, hie, scalarTrace_id, hqa, hqu] at h
  change qdim ℂ P = _
  rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 ha.ne'), h]

end PositiveDimensions

end LocalModules

end Canon
