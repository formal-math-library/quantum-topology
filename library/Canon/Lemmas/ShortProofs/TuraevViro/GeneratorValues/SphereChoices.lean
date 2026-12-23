/-
Sphere values for other orientations of the edges and other first sides of the faces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.NetTransfer
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PlainNetVertex
import Canon.Lemmas.StringNet.ExtendedReorient
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# Sphere values and the choices on a cell decomposition

Reading the empty graph for another orientation of the edges or from other first sides of the
faces gives the empty graph.  So having a sphere value does not depend on these choices.

## Main results

* `turnWalk_unitWordIso`: a trivial vertex turned around.
* `extendedReorient_plainNet`, `extendedRebase_plainNet`: the empty graph.
* `hasSphereValue_choices_iff`: any two choices.
-/

universe w v u t

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat

namespace ShortProofs.TuraevViroExtended

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- A trivial vertex with two legs, turned. -/
theorem turnEquiv_unit : turnEquiv (𝟙_ C) (𝟙_ C) (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by
  rw [turnEquiv_apply]
  have hε : Pivotal.bendLeft (𝟙_ C) (unitDual C) (λ_ (𝟙_ C)).inv = (unitDualIso C).hom := by
    change (ρ_ (unitDual C)).inv ≫ unitDual C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv ≫
      ε_ (𝟙_ C) (unitDual C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
    rw [← unitDualIso_hom_whiskerRight_comp]
    monoidal
  refine (congrArg (fun m => pivotalCoevaluation (𝟙_ C) ≫ m ▷ 𝟙_ C) hε).trans ?_
  rw [pivotalCoevaluation_unit, unitors_inv_equal]

variable {D : Type t} (s : D → Bool)

/-- A trivial vertex with its first legs turned to the end. -/
theorem turnList_unitWordIso {K K' : List D} (L₁ L₂ : List D) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) :
    turnList (fun d => signed (s d) (𝟙_ C)) L₁ L₂ e₁ e₂ (unitWordIso (C := C) s K).inv =
      (unitWordIso s K').inv := by
  subst e₁ e₂
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.trans_hom, castIso_refl, Iso.refl_hom, Iso.symm_hom, Iso.refl_symm, Category.comp_id]
  rw [unitWordIso_append, unitWordIso_append, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, turnEquiv_comp_tensorHom, turnEquiv_unit, Category.assoc]

/-- A trivial vertex read from another side of its face. -/
theorem turnWalk_unitWordIso {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (s : D → Bool) {d d' : D} (h : M.face d = M.face d') :
    turnWalk M (fun d => signed (s d) (𝟙_ C)) h (unitWordIso (C := C) s (walk M d)).inv =
      (unitWordIso s (walk M d')).inv :=
  turnList_unitWordIso s _ _ _ _

/-- A trivial strand read for another sign. -/
def reverseUnitIso : ∀ t : Bool, cond t (𝟙_ C) (unitDual C) ≅ 𝟙_ C
  | true => Iso.refl _
  | false => unitDualIso C

/-- A trivial strand and its reading for another sign. -/
theorem signedUnitIso_comp_reverseLeg : ∀ (b b' t : Bool) (h : (b == b') = t),
    (signedUnitIso (C := C) b).inv ≫ (reverseLeg b b' t h (𝟙_ C)).hom =
      (signedUnitIso b').inv ≫
        signedMap b' (reverseUnitIso t).inv (reverseUnitIso t).hom
  | true, true, true, _ => rfl
  | false, false, true, _ =>
    (Category.comp_id _).trans ((congrArg (_ ≫ ·) (@rightAdjointMate_id _ _ _ (𝟙_ C)
      (RightRigidCategory.rightDual _))).trans (Category.comp_id _)).symm
  | true, false, false, _ => by
    change 𝟙 (𝟙_ C) ≫ (PivotalCategoryB.pivotalIso (𝟙_ C)).hom =
      (unitDualIso C).inv ≫ @rightAdjointMate C _ _ (unitDual C) (𝟙_ C) _
        (RightRigidCategory.rightDual _) (unitDualIso C).hom
    rw [Category.id_comp]
    apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := unitDual C)
    rw [comp_whiskerRight, Category.assoc]
    refine Eq.trans ?_ (congrArg _ (@rightAdjointMate_comp_evaluation C _ _ (unitDual C) (𝟙_ C) _
      (RightRigidCategory.rightDual _) (unitDualIso C).hom)).symm
    refine Eq.trans (pivotalEvaluation_unit (C := C)) ?_
    rw [← whisker_exchange_assoc, ← unitDualIso_hom_whiskerRight_comp, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, ← unitors_equal, leftUnitor_naturality]
  | false, true, false, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | true, true, false, h => absurd h (by decide)
  | false, false, false, h => absurd h (by decide)
  | true, false, true, h => absurd h (by decide)
  | false, true, true, h => absurd h (by decide)

end Unit

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- **The empty graph read for another orientation.** -/
theorem extendedReorient_plainNet (o o' : Orientation M) (base : F → D) :
    extendedReorient k M o o' base (fun _ => none) (plainNet k (C := C) M o base) =
      plainNet k M o' base := by
  set μ := fun e => reverseUnitIso (C := C) (agree M o o' e) with hμ
  have key := extendedMk_comp_signedMap k o' base (fun _ => none) (X := fun _ => 𝟙_ C)
    (X' := reverseColour M o o' fun _ => 𝟙_ C) (fun e => (μ e).inv) (fun e => (μ e).hom)
    fun f => (unitWordIso o'.1 (walk M (base f))).inv
  refine (extendedReorient_mk k M o o' base _ _ _).trans
    (Eq.trans (congrArg _ (funext fun f => ?_))
      (key.trans (congrArg _ (funext fun f => (congrArg (_ ≫ ·)
        (((listMap_congr fun x _ => (congrArg (fun m => signedMap (o'.1 x) m (𝟙 _))
          (μ (M.edge x)).inv_hom_id).trans (signedMap_id _ _))).trans (listMap_id _))).trans
          (Category.comp_id _)))))
  have hword : ∀ l : List D,
      (unitWordIso (C := C) o.1 l).inv ≫
          listMap (fun d => (reverseLegIso M o o' (fun _ => 𝟙_ C) d).hom) l =
        (unitWordIso o'.1 l).inv ≫
          listMap (fun d => signedMap (o'.1 d) (μ (M.edge d)).inv (μ (M.edge d)).hom) l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have key : ∀ {A₁ A₂ B₁ B₂ : C} (a : 𝟙_ C ⟶ A₁) (b : 𝟙_ C ⟶ A₂) (c : A₁ ⟶ B₁)
          (d : A₂ ⟶ B₂), ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ≫ (c ⊗ₘ d) =
            (λ_ (𝟙_ C)).inv ≫ ((a ≫ c) ⊗ₘ (b ≫ d)) := by
        intro A₁ A₂ B₁ B₂ a b c d
        rw [Category.assoc, tensorHom_comp_tensorHom]
      exact (key _ _ _ _).trans ((congrArg₂ (fun m n => (λ_ (𝟙_ C)).inv ≫ (m ⊗ₘ n))
        (signedUnitIso_comp_reverseLeg _ _ _ _) ih).trans (key _ _ _ _).symm)
  exact hword _

variable {o : Orientation M} {base base' : F → D}

/-- **The empty graph read from other first sides.** -/
theorem extendedRebase_plainNet (h : ∀ f, M.face (base f) = M.face (base' f)) :
    extendedRebase k o (Y := fun _ => none) h (fun _ hn => absurd rfl hn)
      (plainNet k (C := C) M o base) = plainNet k M o base' :=
  (extendedRebase_mk k o h _ _ _).trans
    (congrArg _ (funext fun f => turnWalk_unitWordIso M o.1 (h f)))

/-- A bijection that keeps the empty graph and commutes with the loops keeps sphere values. -/
theorem hasSphereValue_iff_of_equiv {o' : Orientation M}
    (τ : extendedSpace k C M o base (fun _ => none) ≃ₗ[k]
      extendedSpace k C M o' base' (fun _ => none))
    (hplain : τ (plainNet k M o base) = plainNet k M o' base')
    (hl : ∀ (p : V) (X : C), τ.toLinearMap ∘ₗ extendedLoops k M o base _ (loopAt p X) =
      extendedLoops k M o' base' _ (loopAt p X) ∘ₗ τ.toLinearMap) :
    HasSphereValue k C M o base ↔ HasSphereValue k C M o' base' := by
  refine hasSphereValue_iff_of_transfer (τ := τ.toLinearMap) τ.surjective hplain
    (fun ψ' hψ' p X => ?_) fun ψ hψ => ⟨ψ ∘ₗ τ.symm.toLinearMap, fun p X => ?_, ?_⟩
  · rw [LinearMap.comp_assoc, hl, ← LinearMap.comp_assoc, hψ' p X, LinearMap.smul_comp]
  · refine LinearMap.ext fun y => ?_
    have key := LinearMap.congr_fun (hl p X) (τ.symm y)
    have h2 := LinearMap.congr_fun (hψ p X) (τ.symm y)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at key h2 ⊢
    rw [← key, LinearEquiv.symm_apply_apply, h2]
  · exact LinearMap.ext fun x => congrArg ψ (τ.symm_apply_apply x)

/-- **Having a sphere value does not depend on the orientation and the first sides.** -/
theorem hasSphereValue_choices_iff (o' : Orientation M)
    (h : ∀ f, M.face (base f) = M.face (base' f)) :
    HasSphereValue k C M o base ↔ HasSphereValue k C M o' base' := by
  refine (hasSphereValue_iff_of_equiv k (extendedReorient k M o o' base fun _ => none)
    (extendedReorient_plainNet k o o' base) fun p X => extendedHom_ext fun W ψ => ?_).trans
    (hasSphereValue_iff_of_equiv k (extendedRebase k o' h fun _ hn => absurd rfl hn)
      (extendedRebase_plainNet k h) fun p X =>
        TuraevViro.Excision.extendedRebase_comp_loops k o' h (fun _ hn => absurd rfl hn)
          (loopAt p X))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, extendedLoops_mk, extendedReorient_mk,
    extendedCornerVertex]
  have hc := extendedReorient_coupon (k := k) o o' base (fun _ => none) (loopAt p X)
    (fun d => η_ _ _) W ψ (fun d => 𝟙 _)
  simp only [listMap_id, Category.id_comp, extendedReorient_mk] at hc
  convert hc using 3 with f
  simp

end Net

end ShortProofs.TuraevViroExtended
