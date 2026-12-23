/-
Over indecomposable multifusion categories the endomorphisms of the unit object of the product
act faithfully on a nonzero bimodule.
-/
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.Finite.DeligneHom
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingModule
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi

/-!
# Faithfulness of the action of the product on a nonzero bimodule

Let `C` and `D` be indecomposable multifusion categories over an algebraically closed field and
`M` a bimodule category between them that is not zero.

* `TensorCat.exists_sum_smul_idem`: the idempotents of the components span the endomorphisms of
  the unit object of a multifusion category.
* `TensorCat.exists_unitEnd_actionHomLeft_ne_zero`: every component acts nontrivially on some
  object `x ⊙ₗ n`, for each nonzero `n`.
* `TensorCat.FinTensorCat.Product.exists_faithful_obj`: some object of `M` is acted on
  faithfully by the endomorphisms of the unit object of `C ⊠ Dᵐᵒᵖ`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u v₂ u₂

noncomputable section

namespace TensorCat

section Components

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include k in
/-- The idempotents of the components of the unit object span its endomorphisms. -/
theorem exists_sum_smul_idem [IsAlgClosed k] {n : ℕ} {c : Fin n → UnitComponent C}
    (hsum : ∑ a, (c a).idem = 𝟙 (𝟙_ C)) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ r : Fin n → k, f = ∑ a, r a • (c a).idem := by
  have hr : ∀ a, ∃ r : k, (c a).idem ≫ f = r • (c a).idem := fun a => by
    obtain ⟨r, hr⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple k (c a).obj
      ((c a).simple_obj k) ((c a).ι ≫ f ≫ (c a).π)
    refine ⟨r, ?_⟩
    calc (c a).idem ≫ f = (c a).idem ≫ f ≫ (c a).idem := by
          rw [unit_end_comm f, ← Category.assoc, (c a).idem_comp_idem]
      _ = (c a).π ≫ ((c a).ι ≫ f ≫ (c a).π) ≫ (c a).ι := by
          rw [← (c a).π_comp_ι]
          simp only [Category.assoc]
      _ = r • (c a).idem := by
          rw [hr, Linear.smul_comp, Linear.comp_smul, Category.id_comp, (c a).π_comp_ι]
  choose r hr using hr
  refine ⟨r, ?_⟩
  rw [← Category.id_comp f, ← hsum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun a _ => hr a

variable {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

include k in
/-- In an indecomposable multifusion category acting on `M`, every component of the unit object
acts nontrivially on some translate of each nonzero object. -/
theorem exists_unitEnd_actionHomLeft_ne_zero (hC : MonoidalCategory.IsIndecomposable C)
    (d : UnitComponent C) {n : M} (hn : ¬ IsZero n) :
    ∃ X : C, d.idem ⊵ₗ (X ⊙ₗ n) ≠ 0 := by
  by_contra! hd
  let := IsLocallyFinite.toAbelian k C
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  obtain ⟨t, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := C)
  have hc : ∀ j, (c j).idem ⊵ₗ n = 0 := fun j => by
    have : Simple (c j).obj := (c j).simple_obj k
    obtain ⟨X, hX, hX0⟩ := Column.exists_mem_of_isIndecomposable k
      (⟨(c j).ι, (c j).π, (c j).ι_comp_π⟩ : Retract (c j).obj (𝟙_ C)) hC d
    have hXj : X ◁ (c j).idem = 𝟙 (X ⊗ 𝟙_ C) := by
      rw [← (c j).π_comp_ι]
      exact hX.2
    have hXn : IsZero (X ⊙ₗ n) := by
      rw [IsZero.iff_id_eq_zero, ← MonoidalLeftAction.id_actionHomLeft,
        ← ((componentSubcategory_iff_unitor X).1 hX).1, MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
        hd X, zero_comp, comp_zero, zero_comp, comp_zero]
    have hY : IsZero (((Xᘁ : C) ⊗ X) ⊙ₗ n) := by
      rw [IsZero.iff_id_eq_zero]
      have h : 𝟙 (((Xᘁ : C) ⊗ X) ⊙ₗ n) =
          (αₗ (Xᘁ : C) X n).hom ≫ (Xᘁ : C) ⊴ₗ 𝟙 (X ⊙ₗ n) ≫ (αₗ (Xᘁ : C) X n).inv := by
        simp
      rw [h, (IsZero.iff_id_eq_zero _).1 hXn, ActionLinear.actionHomRight_zero k, zero_comp,
        comp_zero]
    let g : (Xᘁ : C) ⊗ X ⟶ (c j).obj := ε_ X Xᘁ ≫ (c j).π
    have hg : g ≠ 0 := fun h => by
      apply hX0
      have h1 : ε_ X Xᘁ ≫ (c j).idem = 0 := by
        rw [← (c j).π_comp_ι, ← Category.assoc]
        exact by rw [show ε_ X Xᘁ ≫ (c j).π = 0 from h, zero_comp]
      have h2 := congrArg (fun f => f ≫ X ◁ (c j).idem)
        (ExactPairing.evaluation_coevaluation X Xᘁ)
      simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h1,
        MonoidalPreadditive.whiskerLeft_zero, comp_zero] at h2
      rw [hXj, Category.comp_id] at h2
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
        _ = 0 := by rw [← h2, zero_comp, comp_zero]
    have : Epi g := epi_of_nonzero_to_simple hg
    have : IsSplitEpi g := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k g
    have hfac : (c j).idem = ((c j).π ≫ section_ g ≫ 𝟙 _) ≫ ε_ X Xᘁ ≫ (c j).idem := by
      calc (c j).idem = (c j).π ≫ (section_ g ≫ g) ≫ (c j).ι := by
            rw [IsSplitEpi.id, Category.id_comp, (c j).π_comp_ι]
        _ = _ := by simp only [g, Category.assoc, Category.id_comp, (c j).π_comp_ι]
    rw [hfac, MonoidalLeftAction.comp_actionHomLeft,
      hY.eq_of_tgt (((c j).π ≫ section_ g ≫ 𝟙 _) ⊵ₗ n) 0, zero_comp]
  apply hn
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (𝟙_ C ⊙ₗ n) = 0 := by
    rw [← MonoidalLeftAction.id_actionHomLeft, ← hsum]
    change (MonoidalLeftAction.actionRight C n).map (∑ a, (c a).idem) = 0
    have : (MonoidalLeftAction.actionRight C n).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g n⟩
    rw [Functor.map_sum]
    exact Finset.sum_eq_zero fun a _ => hc a
  calc 𝟙 n = (λₗ[C] n).inv ≫ 𝟙 _ ≫ (λₗ[C] n).hom := by simp
    _ = 0 := by rw [h1, zero_comp, comp_zero]

end Components

section Right

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [IsMultifusion k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction D M]

include k in
/-- In an indecomposable multifusion category acting on `M` from the right, every component of
the unit object acts nontrivially on some translate of each nonzero object. -/
theorem exists_actionHomRight_unitEnd_ne_zero (hD : MonoidalCategory.IsIndecomposable D)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction D M))
    (d : UnitComponent D) {n : M} (hn : ¬ IsZero n) :
    ∃ X : D, (n ⊙ᵣ X) ⊴ᵣ d.idem ≠ 0 := by
  by_contra! hd
  let := IsLocallyFinite.toAbelian k D
  let _ : RigidCategory D := IsMultitensor.rigidCategory k D
  have : ((MonoidalRightAction.curriedAction D M).flip.obj n).Additive := (hM.2 n).1
  obtain ⟨t, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := D)
  have hc : ∀ j, n ⊴ᵣ (c j).idem = 0 := fun j => by
    have : Simple (c j).obj := (c j).simple_obj k
    have : Simple d.obj := d.simple_obj k
    obtain ⟨X, hX, hX0⟩ := Column.exists_mem_of_isIndecomposable k
      (⟨d.ι, d.π, d.ι_comp_π⟩ : Retract d.obj (𝟙_ D)) hD (c j)
    have hXd : componentSubcategory (c j).idem d.idem X := by
      rw [← d.π_comp_ι]
      exact hX
    have hXn : IsZero (n ⊙ᵣ X) := by
      rw [IsZero.iff_id_eq_zero, ← MonoidalRightAction.actionHomRight_id,
        ← ((componentSubcategory_iff_unitor X).1 hXd).2, MonoidalRightAction.actionHomRight_comp,
        MonoidalRightAction.actionHomRight_comp, MonoidalRightAction.whiskerRight_actionHomLeft,
        hd X, zero_comp, comp_zero, zero_comp, comp_zero]
    have hY : IsZero (n ⊙ᵣ (X ⊗ (ᘁX : D))) := by
      have : ((MonoidalRightAction.curriedAction D M).obj (ᘁX : D)).Additive := (hM.1 _).1
      exact (Functor.map_isZero ((MonoidalRightAction.curriedAction D M).obj (ᘁX : D)) hXn).of_iso
        (αᵣ n X (ᘁX : D))
    let g : X ⊗ (ᘁX : D) ⟶ (c j).obj := ε_ (ᘁX : D) X ≫ (c j).π
    have hg : g ≠ 0 := fun h => by
      apply hX0
      have h1 : ε_ (ᘁX : D) X ≫ (c j).idem = 0 := by
        rw [← (c j).π_comp_ι, ← Category.assoc, show ε_ (ᘁX : D) X ≫ (c j).π = 0 from h, zero_comp]
      have h2 := congrArg (fun f => f ≫ (c j).idem ▷ X)
        (ExactPairing.coevaluation_evaluation (ᘁX : D) X)
      simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, h1,
        MonoidalPreadditive.zero_whiskerRight, comp_zero] at h2
      rw [hXd.1, Category.comp_id] at h2
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
        _ = 0 := by rw [← h2, zero_comp, comp_zero]
    have : Epi g := epi_of_nonzero_to_simple hg
    have : IsSplitEpi g := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k g
    have hfac : (c j).idem = ((c j).π ≫ section_ g ≫ 𝟙 _) ≫ ε_ (ᘁX : D) X ≫ (c j).idem := by
      calc (c j).idem = (c j).π ≫ (section_ g ≫ g) ≫ (c j).ι := by
            rw [IsSplitEpi.id, Category.id_comp, (c j).π_comp_ι]
        _ = _ := by simp only [g, Category.assoc, Category.id_comp, (c j).π_comp_ι]
    rw [hfac, MonoidalRightAction.actionHomRight_comp,
      hY.eq_of_tgt (n ⊴ᵣ ((c j).π ≫ section_ g ≫ 𝟙 _)) 0, zero_comp]
  apply hn
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (n ⊙ᵣ 𝟙_ D) = 0 := by
    rw [← MonoidalRightAction.actionHomRight_id, ← hsum]
    change ((MonoidalRightAction.curriedAction D M).flip.obj n).map (∑ a, (c a).idem) = 0
    rw [Functor.map_sum]
    exact Finset.sum_eq_zero fun a _ => hc a
  calc 𝟙 n = (ρᵣ[D] n).inv ≫ 𝟙 _ ≫ (ρᵣ[D] n).hom := by simp
    _ = 0 := by rw [h1, zero_comp, comp_zero]

end Right

namespace FinTensorCat.Product

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] FinBimodCat.pairAction

variable {k : Type w} [Field k] [IsAlgClosed k] {C D A : FinTensorCat.{w, v, v + 1} k}
  [IsMultifusion k C.carrier] [IsMultifusion k D.carrier] (P : Product C D.mop A)
  (M : FinBimodCat k C D)

omit [IsAlgClosed k] in
/-- For indecomposable multifusion categories every pair of components of the units acts
nontrivially on some object of a nonzero bimodule category. -/
theorem exists_pair_idem_ne_zero (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n)
    (a : UnitComponent C.carrier) (b : UnitComponent D.carrier) :
    ∃ p : M.carrier, a.idem ⊵ₗ (p ⊙ᵣ 𝟙_ D.carrier) ≫ 𝟙_ C.carrier ⊴ₗ p ⊴ᵣ b.idem ≠ 0 := by
  have : ActionLinear k C.carrier M.carrier :=
    actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  obtain ⟨n, hn⟩ := hM
  obtain ⟨X, hX⟩ := exists_unitEnd_actionHomLeft_ne_zero k hC a hn
  have hU : ¬ IsZero (a.obj ⊙ₗ (X ⊙ₗ n)) := fun h => hX (by
    rw [← a.π_comp_ι, MonoidalLeftAction.comp_actionHomLeft, h.eq_of_tgt (a.π ⊵ₗ _) 0, zero_comp])
  obtain ⟨d, hd⟩ := exists_actionHomRight_unitEnd_ne_zero k hD M.rightAction_bilinear b hU
  refine ⟨(X ⊙ₗ n) ⊙ᵣ d, fun h => hd ?_⟩
  let p : M.carrier := (X ⊙ₗ n) ⊙ᵣ d
  have hι : ∀ q : M.carrier, a.ι ⊵ₗ q ≫ a.π ⊵ₗ q = 𝟙 (a.obj ⊙ₗ q) := fun q => by
    rw [← MonoidalLeftAction.comp_actionHomLeft, a.ι_comp_π,
      MonoidalLeftAction.id_actionHomLeft]
  have h1 : a.π ⊵ₗ (p ⊙ᵣ 𝟙_ D.carrier) ≫ a.obj ⊴ₗ p ⊴ᵣ b.idem ≫
      a.ι ⊵ₗ (p ⊙ᵣ 𝟙_ D.carrier) = 0 := by
    rw [MonoidalLeftAction.action_exchange, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      a.π_comp_ι]
    exact h
  have h2 : a.obj ⊴ₗ p ⊴ᵣ b.idem = 0 := by
    have h' := congrArg
      (fun t => a.ι ⊵ₗ (p ⊙ᵣ 𝟙_ D.carrier) ≫ t ≫ a.π ⊵ₗ (p ⊙ᵣ 𝟙_ D.carrier)) h1
    simpa only [Category.assoc, reassoc_of% (hι (p ⊙ᵣ 𝟙_ D.carrier)), hι, Category.comp_id,
      zero_comp, comp_zero] using h'
  let e := BimoduleCategory.middleAssocIso a.obj p (𝟙_ D.carrier)
  have h3 : (a.obj ⊙ₗ p) ⊴ᵣ b.idem = 0 := by
    rw [← cancel_mono e.hom, BimoduleCategory.middle_natural_right, h2, comp_zero, zero_comp]
  let m := BimoduleCategory.middleAssocIso a.obj (X ⊙ₗ n) d
  calc ((a.obj ⊙ₗ (X ⊙ₗ n)) ⊙ᵣ d) ⊴ᵣ b.idem
      = ((a.obj ⊙ₗ (X ⊙ₗ n)) ⊙ᵣ d) ⊴ᵣ b.idem ≫ m.hom ⊵ᵣ 𝟙_ D.carrier ≫
          m.inv ⊵ᵣ 𝟙_ D.carrier := by
        rw [MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
    _ = 0 := by
        rw [MonoidalRightAction.action_exchange_assoc, h3, zero_comp, comp_zero]

/-- Every endomorphism of the unit object of `C ⊠ Dᵐᵒᵖ` is a linear combination of the images of
the pairs of component idempotents. -/
theorem exists_sum_map_idem {n n' : ℕ} {c : Fin n → UnitComponent C.carrier}
    {d : Fin n' → UnitComponent D.carrier} (hc : ∑ a, (c a).idem = 𝟙 _)
    (hd : ∑ b, (d b).idem = 𝟙 _) (e : P.functor.obj (𝟙_ _) ⟶ P.functor.obj (𝟙_ _)) :
    ∃ r : Fin n × Fin n' → k,
      e = ∑ x, r x • P.functor.map (Prod.mkHom (c x.1).idem (d x.2).idem.mop :
        (𝟙_ (C.carrier × D.mop.carrier)) ⟶ 𝟙_ _) := by
  obtain ⟨E, hE⟩ := P.isDeligneTensorProduct.exists_linearEquiv_hom (𝟙_ C.carrier)
    (𝟙_ C.carrier) (𝟙_ D.mop.carrier) (𝟙_ D.mop.carrier)
  obtain ⟨t, rfl⟩ := E.surjective e
  have hfac : ∀ (f : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier) (g : 𝟙_ D.mop.carrier ⟶ 𝟙_ D.mop.carrier),
      E (f ⊗ₜ g) = P.functor.map (Prod.mkHom f g) := fun f g => by
    rw [hE]
    change P.functor.map (Prod.mkHom f (𝟙 _)) ≫ P.functor.map (Prod.mkHom (𝟙 _) g) = _
    rw [← P.functor.map_comp]
    simp
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨r₁, h₁⟩ := h₁
    obtain ⟨r₂, h₂⟩ := h₂
    exact ⟨r₁ + r₂, by rw [map_add, h₁, h₂, ← Finset.sum_add_distrib]; simp [add_smul]⟩
  | tmul f g =>
    obtain ⟨r, hr⟩ := exists_sum_smul_idem k hc f
    obtain ⟨r', hr'⟩ := exists_sum_smul_idem k hd g.unmop
    let : Preadditive D.carrierᴹᵒᵖ := mopPreadditiveStructure D.carrier
    let : Linear k D.carrierᴹᵒᵖ := mopLinearStructure D.carrier k
    have := mopFunctor_additive D.carrier
    have := mopFunctor_linear D.carrier k
    let φ : (𝟙_ D.carrier ⟶ 𝟙_ D.carrier) →ₗ[k] (𝟙_ D.mop.carrier ⟶ 𝟙_ D.mop.carrier) :=
      (mopFunctor D.carrier).mapLinearMap k
    have hg : g = ∑ b, r' b • φ (d b).idem := by
      calc g = φ g.unmop := rfl
        _ = ∑ b, r' b • φ (d b).idem := by rw [hr', map_sum]; simp only [map_smul]
    refine ⟨fun x => r x.1 * r' x.2, ?_⟩
    rw [hr, hg, TensorProduct.sum_tmul, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [TensorProduct.smul_tmul_smul, map_smul, hfac]
    rfl

/-- **Some object of a nonzero bimodule category between indecomposable multifusion categories
is acted on faithfully by the endomorphisms of the unit object of `C ⊠ Dᵐᵒᵖ`.** -/
theorem exists_faithful_obj (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier) (hM : ∃ n : M.carrier, ¬ IsZero n) :
    letI := P.envelopingModuleAction M
    ∃ m : M.carrier, ∀ e : 𝟙_ A.carrier ⟶ 𝟙_ A.carrier, e ⊵ₗ m = 0 → e = 0 := by
  let actA := P.envelopingModuleAction M
  have : ActionLinear k A.carrier M.carrier := P.actionLinear_envelopingAction M
  obtain ⟨n, c, hc₀, hc, -⟩ := exists_fin_unitComponent k (C := C.carrier)
  obtain ⟨n', d, hd₀, hd, -⟩ := exists_fin_unitComponent k (C := D.carrier)
  choose p hp using fun x : Fin n × Fin n' =>
    exists_pair_idem_ne_zero M hC hD hM (c x.1) (d x.2)
  have := IsLocallyFinite.hasFiniteBiproducts k M.carrier
  let m : M.carrier := ⨁ p
  refine ⟨m, fun e he => ?_⟩
  let one : C.carrier × D.mop.carrier := 𝟙_ _
  let ι : Fin n × Fin n' → (one ⟶ one) := fun x => Prod.mkHom (c x.1).idem (d x.2).idem.mop
  have hAC : ActionLinear k C.carrier M.carrier :=
    actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  have hR : ∀ q : M.carrier,
      ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj q).Additive :=
    fun q => (M.rightAction_bilinear.2 q).1
  have hzero : ∀ (q : M.carrier) (f : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier)
      (g : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier), f = 0 ∨ g = 0 →
      (Prod.mkHom f g.mop : one ⟶ one) ⊵ₗ q = 0 := by
    intro q f g hfg
    change f ⊵ₗ (q ⊙ᵣ 𝟙_ D.carrier) ≫ 𝟙_ C.carrier ⊴ₗ q ⊴ᵣ g = 0
    rcases hfg with rfl | rfl
    · rw [ActionLinear.zero_actionHomLeft k, zero_comp]
    · rw [show q ⊴ᵣ (0 : 𝟙_ D.carrier ⟶ 𝟙_ D.carrier) = 0 from
        ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj q).map_zero _ _,
        ActionLinear.actionHomRight_zero k, comp_zero]
  have hne : ∀ x, ι x ⊵ₗ m ≠ 0 := fun x h => hp x (by
    change ι x ⊵ₗ p x = 0
    calc ι x ⊵ₗ p x = (one ⊴ₗ biproduct.ι p x ≫ one ⊴ₗ biproduct.π p x) ≫ ι x ⊵ₗ p x := by
          rw [← MonoidalLeftAction.actionHomRight_comp, biproduct.ι_π_self,
            MonoidalLeftAction.actionHomRight_id, Category.id_comp]
      _ = 0 := by
          rw [Category.assoc, MonoidalLeftAction.action_exchange, h, zero_comp, comp_zero])
  have horth : ∀ x y, x ≠ y → ι x ⊵ₗ m ≫ ι y ⊵ₗ m = 0 := fun x y hxy => by
    rw [← MonoidalLeftAction.comp_actionHomLeft]
    refine hzero m ((c x.1).idem ≫ (c y.1).idem) ((d x.2).idem ≫ (d y.2).idem) ?_
    by_cases h : x.1 = y.1
    · exact Or.inr (hd₀ _ _ fun h' => hxy (Prod.ext h h'))
    · exact Or.inl (hc₀ _ _ h)
  have hsq : ∀ x, ι x ⊵ₗ m ≫ ι x ⊵ₗ m = ι x ⊵ₗ m := fun x => by
    rw [← MonoidalLeftAction.comp_actionHomLeft]
    congr 1
    exact Prod.ext (c x.1).idem_comp_idem
      (Quiver.Hom.unmop_inj (d x.2).idem_comp_idem)
  let e' := η P.functor ≫ e ≫ ε P.functor
  obtain ⟨r, hr⟩ := P.exists_sum_map_idem hc hd e'
  let l := P.envelopingLinearOver M
  have hact : ∀ x, P.functor.map (ι x) ⊵ₗ m =
      (l.compareIso one m).inv ≫ ι x ⊵ₗ m ≫ (l.compareIso one m).hom := fun x => by
    rw [l.compareIso_natural_left, Iso.inv_hom_id_assoc]
  have hsum : ∑ x, r x • ι x ⊵ₗ m = 0 := by
    have h0 : e' ⊵ₗ m = 0 := by
      simp only [e', MonoidalLeftAction.comp_actionHomLeft, he, zero_comp, comp_zero]
    have : (MonoidalLeftAction.actionRight A.carrier m).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
    have h1 : ∑ x, r x • P.functor.map (ι x) ⊵ₗ m = 0 := by
      rw [← h0, hr]
      change _ = (MonoidalLeftAction.actionRight A.carrier m).map (∑ x, r x • _)
      rw [Functor.map_sum]
      exact Finset.sum_congr rfl fun x _ =>
        (ActionLinear.smul_actionHomLeft (k := k) (r x) _ m).symm
    have h2 := congrArg
      (fun t => (l.compareIso one m).hom ≫ t ≫ (l.compareIso one m).inv) h1
    simpa only [hact, Preadditive.sum_comp, Preadditive.comp_sum, Linear.comp_smul,
      Linear.smul_comp, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc, Category.comp_id,
      zero_comp, comp_zero] using h2
  have hr0 : ∀ x, r x = 0 := fun x => by
    have h := congrArg (fun t => t ≫ ι x ⊵ₗ m) hsum
    simp only [Preadditive.sum_comp, Linear.smul_comp, zero_comp] at h
    rw [Finset.sum_eq_single x (fun y _ hy => by rw [horth y x hy, smul_zero])
      (fun hx => absurd (Finset.mem_univ x) hx), hsq] at h
    exact (smul_eq_zero.1 h).resolve_right (hne x)
  have he' : e' = 0 := by simp [hr, hr0]
  calc e = ε P.functor ≫ e' ≫ η P.functor := by simp [e']
    _ = 0 := by rw [he', zero_comp, comp_zero]

end FinTensorCat.Product

end TensorCat
