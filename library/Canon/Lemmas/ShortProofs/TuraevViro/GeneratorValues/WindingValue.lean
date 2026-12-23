/-
The value of the flip that winds the edge of a tube: the inverse twist on the second disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.WindingStates
import Canon.Lemmas.TensorCat.TraceCasimir

/-!
# The flip of the tube is the inverse twist

The states of the tube that come from the states of two paired discs, carried by the flip to the
edge wound once more around the tube, are those that come from the states with the inverse twist
of the colour of the second disc on its leg.

## Main results

* `windFlip_tubeState_strand`: the value on the states of the tube of a strand.
* `windFlip_tubeInsertion`: the value of the flip.
* `exists_discHom_inverse_twist`: morphisms of the colours as the theorem takes them exist.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat TensorNetwork StateSum
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TuraevViro.Excision (eraseEdgeState rebaseState)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  (base : {b : F → D // ∀ f, M.face (b f) = f}) {f g : F} (h : f ≠ g)
  (o : StringNet.Orientation M) {Y : F → Option (Center C)}
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The vertex of a tube bent from a morphism, linear in the morphism. -/
def tubeBendLinear (K A B : C) :
    (K ⟶ A ⊗ (K ⊗ B)) →ₗ[k] (𝟙_ C ⟶ A ⊗ (K ⊗ (B ⊗ (Kᘁ : C)))) where
  toFun p := η_ K (Kᘁ : C) ≫ p ▷ (Kᘁ : C) ≫ (α_ _ _ _).hom ≫ A ◁ (α_ _ _ _).hom
  map_add' p q := by simp
  map_smul' c p := by simp

/-- A weighted sum of the values of a linear map as the value on the sum with squared weights. -/
theorem sum_weight_smul_map {R : Type*} [CommSemiring R] {A B : Type*} [AddCommMonoid A]
    [Module R A] [AddCommMonoid B] [Module R B] {J : Type*} [Fintype J] {ι : J → Type*}
    [∀ j, Fintype (ι j)] (a d : J → R) (hd : ∀ j, a j ^ 2 = d j) (b : R) (T : A →ₗ[R] B)
    (x : ∀ j, ι j → A) :
    ∑ j, ∑ t, (a j * (b * a j)) • T (x j t) = b • T (∑ j, ∑ t, d j • x j t) := by
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ← hd]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ring

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The states of the tube do not see the vertices at the second disc. -/
theorem tubeState_congr_old (lT : E ⊕ PUnit.{t + 1} → SimpleClass C)
    {ψ ψ' : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) a)}
    (hψ : ∀ a, a ≠ g → ψ a = ψ' a) :
    tubeState k base h o lT ψ = tubeState k base h o lT ψ' := by
  refine LinearMap.ext fun c => ?_
  rw [tubeState_apply, tubeState_apply]
  refine congrArg (fun φ' => discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
    (tubeBase M base h) (tubeColours f g Y) lT (PiTensorProduct.tprod k φ')) (funext fun a => ?_)
  by_cases ha : a.1 = f
  · obtain rfl : a = ⟨f, h⟩ := Subtype.ext ha
    rw [tubeFamily_tube, tubeFamily_tube]
  · rw [tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha, tubeFamily_of_ne _ _ _ _ _ _ _ _ a ha, hψ a.1 a.2]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The states of the tube with an equal labelling, for the transported vertices. -/
theorem tubeState_labels {lT lT' : E ⊕ PUnit.{t + 1} → SimpleClass C} (hl : lT = lT')
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) a))
    (ψ' : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lT' (Sum.inl e)).out) a))
    (hψ : HEq ψ ψ')
    (c : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) f ⊗
      ((lT (Sum.inr PUnit.unit)).out ⊗ (boundaryWord M o base.1 (fun e => (lT (Sum.inl e)).out) g ⊗
        ((lT (Sum.inr PUnit.unit)).outᘁ : C))))
    (c' : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (lT' (Sum.inl e)).out) f ⊗
      ((lT' (Sum.inr PUnit.unit)).out ⊗
        (boundaryWord M o base.1 (fun e => (lT' (Sum.inl e)).out) g ⊗
          ((lT' (Sum.inr PUnit.unit)).outᘁ : C))))
    (hc : HEq c c') :
    tubeState k base h o lT ψ c = tubeState k base h o lT' ψ' c' := by
  subst hl
  rw [eq_of_heq hψ, eq_of_heq hc]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C]
  [IsFusion k C] in
/-- The labels of the tube with the second edge in the place of the first. -/
theorem tubeState_map_inl (lW : (E ⊕ PUnit.{t + 1}) ⊕ PUnit.{t + 1} → SimpleClass C)
    (φ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a)
      (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) a))
    (c : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) f ⊗
      ((lW (Sum.inr PUnit.unit)).out ⊗
        (boundaryWord M o base.1 (fun e => (lW (Sum.inl (Sum.inl e))).out) g ⊗
          ((lW (Sum.inr PUnit.unit)).outᘁ : C)))) :
    tubeState k base h o (fun e => lW (Sum.map Sum.inl id e)) φ c =
      tubeState k base h o
        (Sum.elim (fun e => lW (Sum.inl (Sum.inl e))) fun _ => lW (Sum.inr PUnit.unit)) φ c :=
  tubeState_labels k base h o (lT := fun e => lW (Sum.map Sum.inl id e))
    (lT' := Sum.elim (fun e => lW (Sum.inl (Sum.inl e))) fun _ => lW (Sum.inr PUnit.unit))
    (funext fun e => by rcases e with e | e <;> rfl) φ φ HEq.rfl c c HEq.rfl

omit [IsSpherical C] in
/-- **Erasing the second edge from the sum over its colours**: by completeness it gives the
states of the tube of the strand. -/
theorem eraseEdgeState_sum_windStateTurned [Fintype (SimpleClass C)]
    (hv : M.vert (base.1 f) ≠ M.vert (base.1 g)) (l : E → SimpleClass C)
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => (l e).out) a))
    (z : Center C) (R : z.1 ⟶ boundaryWord M o base.1 (fun e => (l e).out) f)
    (v : 𝟙_ C ⟶ z.1 ⊗ boundaryWord M o base.1 (fun e => (l e).out) g) (κ : SimpleClass C)
    {ι : SimpleClass C → Type*} [∀ L, Fintype (ι L)]
    (β : ∀ L, ι L → (κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g ⟶ L.out))
    (β' : ∀ L, ι L → (L.out ⟶ κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g))
    (hb : ∀ L, IsDualPair (tracePairing (scalarTraceForm k)
      (κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g) L.out) (β L) (β' L)) :
    eraseEdgeState k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
        (tubeColours_faceMap_face base h hv Y) r
        (∑ L, r.1 L • ∑ t, windStateTurned k base h o (Sum.elim (Sum.elim l fun _ => κ) fun _ => L)
          ψ (tubeColours_faceMap base h hv Y) (strand z R v κ.out ≫ _ ◁ β L t) (β' L t)) =
      rebaseState k (base := tubeBase M base h) (base' := tubeBase' M base h)
        (tubeOrientation base o h) (tubeColours f g Y)
        (fun _ ha => tubeBase_eq_tubeBase' base h Y ha) r
        (tubeState k base h o (Sum.elim l fun _ => κ) ψ (circleVertex z R v κ.out)) := by
  have hC : IsFusion k C := inferInstance
  rw [← coevaluation_comp_strand z R v κ.out]
  refine Eq.trans ?_ (rebaseState_tubeState k base h o r (Sum.elim l fun _ => κ) ψ
    (strand z R v κ.out) fun _ ha => tubeBase_eq_tubeBase' base h Y ha).symm
  simp only [map_sum, map_smul]
  have hid : ∑ L, PivotalCategoryB.scalarDim k L.out • ∑ t, β L t ≫ β' L t =
      𝟙 (κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g) :=
    sum_scalarDim_smul_sum_comp k hC _ β' β fun L => BoxOp.isDualPair_flip (k := k) (hb L)
  have hsum : ∑ L, PivotalCategoryB.scalarDim k L.out • ∑ t,
      strand z R v κ.out ≫ _ ◁ (β L t ≫ β' L t) = strand z R v κ.out := by
    conv_rhs => rw [← Category.comp_id (strand z R v κ.out), ← MonoidalCategory.whiskerLeft_id,
      ← hid]
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
      Linear.comp_smul]
  refine Eq.trans (Finset.sum_congr rfl fun L _ => ?_) (((map_sum _ _ _).symm).trans
    (congrArg (tubeStateTurned k base h o (Sum.elim l fun _ => κ) ψ) hsum))
  refine (congrArg (r.1 L • ·) (Finset.sum_congr rfl fun t _ =>
    eraseEdgeState_windStateTurned k base h o r hv (Sum.elim (Sum.elim l fun _ => κ) fun _ => L) ψ
      (strand z R v κ.out) (β L t) (β' L t))).trans ?_
  refine (congrArg (r.1 L • ·) Finset.smul_sum.symm).trans ((smul_smul _ _ _).trans ?_)
  rw [show r.1 (Sum.elim (Sum.elim l fun _ => κ) (fun _ => L) (Sum.inr PUnit.unit)) = r.1 L
      from rfl,
    ← pow_two, sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 L)]
  exact ((map_smul _ _ _).trans (congrArg (_ • ·) (map_sum _ _ _))).symm

omit [IsSpherical C] in
/-- **Erasing the first edge from a state of the tube with two edges.** -/
theorem eraseEdgeState_rebaseState_windStateTurned (hv : M.vert (base.1 f) ≠ M.vert (base.1 g))
    (l : E → SimpleClass C)
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => (l e).out) a))
    (κ L : SimpleClass C)
    (s : κ.out ⟶ boundaryWord M o base.1 (fun e => (l e).out) f ⊗
      (κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g))
    (β : κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g ⟶ L.out)
    (β' : L.out ⟶ κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g) :
    eraseEdgeState k (eraseCompatible_windMap_inclusion base h o hv) (tubeColours f g Y)
        (tubeColours_faceMap_inclusion_face base h hv Y) r
        (colourCast k (windMap M base h) (windOrientation base h o) (windBase₂ M base h)
          (fun a => (tubeColours_faceMap base h hv Y a).trans
            (tubeColours_faceMap_inclusion base h hv Y a).symm)
          (rebaseState k (base := windBase₁ M base h) (base' := windBase₂ M base h)
            (windOrientation base h o)
            (fun a => tubeColours f g Y ((windMap_isEdgeErasure M base h hv).faceMap a))
            (fun _ ha => windBase₁_eq_windBase₂ base h hv Y ha) r
            (windStateTurned k base h o (Sum.elim (Sum.elim l fun _ => κ) fun _ => L) ψ
              (tubeColours_faceMap base h hv Y) (s ≫ _ ◁ β) β'))) =
      r.1 κ • tubeState k base h o (Sum.elim l fun _ => L) ψ (tubeBendLinear k L.out _ _
        (β' ≫ s ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (β ▷ _))) := by
  refine (congrArg _ ((congrArg _ (rebaseState_windStateTurned k base h o r
    (Sum.elim (Sum.elim l fun _ => κ) fun _ => L) ψ (tubeColours_faceMap base h hv Y) _ _ _)).trans
      (colourCast_windState k base h o (Sum.elim (Sum.elim l fun _ => κ) fun _ => L) ψ _
        (tubeColours_faceMap_inclusion base h hv Y) _ _ _))).trans ?_
  refine (eraseEdgeState_windState k base h o r hv
    (Sum.elim (Sum.elim l fun _ => κ) fun _ => L) ψ _ _).trans (congrArg (r.1 κ • ·) ?_)
  have hp : β' ≫ (s ≫ boundaryWord M o base.1 (fun e => (l e).out) f ◁ β) ▷
        boundaryWord M o base.1 (fun e => (l e).out) g ≫ (α_ _ _ _).hom =
      β' ≫ s ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (β ▷ _) := by
    simp
  refine (tubeState_map_inl k base h o (Sum.elim (Sum.elim l fun _ => κ) fun _ => L) ψ _).trans ?_
  exact congrArg (fun p => tubeState k base h o (Sum.elim l fun _ => L) ψ
    (tubeBendLinear k L.out _ _ p)) hp

/-- **The flip on the states of the tube of a strand** coloured by an object of the centre:
the inverse twist of this object. -/
theorem windFlip_tubeState_strand [Fintype (SimpleClass C)]
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (hv : M.vert (base.1 f) ≠ M.vert (base.1 g)) (l : E → SimpleClass C)
    (ψ : ∀ a : F, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => (l e).out) a))
    (z : DrinfeldCenter C)
    (R : (z : Center C).1 ⟶ boundaryWord M o base.1 (fun e => (l e).out) f)
    (v : 𝟙_ C ⟶ (z : Center C).1 ⊗ boundaryWord M o base.1 (fun e => (l e).out) g) :
    windFlip k o base h hv Y r
        (∑ κ, r.1 κ • tubeState k base h o (Sum.elim l fun _ => κ) ψ
          (circleVertex (z : Center C) R v κ.out)) =
      ∑ L, r.1 L • tubeState k base h o (Sum.elim l fun _ => L) ψ
        (circleVertex (z : Center C) R (v ≫ ((DrinfeldCenter.forget C).map
          ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app z)) ▷ _)
          L.out) := by
  have hC : IsFusion k C := inferInstance
  choose β β' hb using fun κ L : SimpleClass C => exists_isDualPair_scalarTraceForm k hC
    (κ.out ⊗ boundaryWord M o base.1 (fun e => (l e).out) g) L.out
  have h₁ : ∀ κ, rebaseState k (base := tubeBase M base h) (base' := tubeBase' M base h)
        (tubeOrientation base o h) (tubeColours f g Y)
        (fun _ ha => tubeBase_eq_tubeBase' base h Y ha) r
        (tubeState k base h o (Sum.elim l fun _ => κ) ψ (circleVertex (z : Center C) R v κ.out)) =
      eraseEdgeState k (eraseCompatible_windMap base h o hv) (tubeColours f g Y)
        (tubeColours_faceMap_face base h hv Y) r
        (∑ L, r.1 L • ∑ t, windStateTurned k base h o (Sum.elim (Sum.elim l fun _ => κ) fun _ => L)
          ψ (tubeColours_faceMap base h hv Y) (strand (z : Center C) R v κ.out ≫ _ ◁ β κ L t)
          (β' κ L t)) := fun κ =>
    (eraseEdgeState_sum_windStateTurned k base h o r hv l ψ (z : Center C) R v κ
      (β κ) (β' κ) (hb κ)).symm
  have h₂ : ∀ κ, windFlip k o base h hv Y r
        (tubeState k base h o (Sum.elim l fun _ => κ) ψ (circleVertex (z : Center C) R v κ.out)) =
      ∑ L, r.1 L • ∑ t, r.1 κ • tubeState k base h o (Sum.elim l fun _ => L) ψ
        (tubeBendLinear k L.out _ _ (β' κ L t ≫ strand (z : Center C) R v κ.out ▷ _ ≫
          (α_ _ _ _).hom ≫ _ ◁ (β κ L t ▷ _))) := fun κ => by
    simp only [windFlip, LinearEquiv.trans_apply]
    rw [h₁, LinearEquiv.symm_apply_apply]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun L _ => congrArg (r.1 L • ·) (Finset.sum_congr rfl fun t _ =>
      eraseEdgeState_rebaseState_windStateTurned k base h o r hv l ψ κ L _ (β κ L t) (β' κ L t))
  rw [map_sum]
  simp only [map_smul, h₂, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ => ?_
  have hflip := sum_scalarDim_smul_strand_comp_dualPair k hC hθ z R v L.out
    (fun κ => β κ L) (fun κ => β' κ L) fun κ => hb κ L
  refine Eq.trans ?_ (congrArg (fun c => r.1 L • tubeState k base h o (Sum.elim l fun _ => L) ψ c)
    ((congrArg (tubeBendLinear k L.out _ _) hflip).trans
      (coevaluation_comp_strand (z : Center C) R _ L.out)))
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  exact sum_weight_smul_map r.1 (fun κ => PivotalCategoryB.scalarDim k κ.out)
    (fun κ => sq_eq_scalarDim_of_smul_id_eq_dim k (r.2 κ)) (r.1 L)
    (tubeState k base h o (Sum.elim l fun _ => L) ψ) _

/-- **The flip of the tube is the inverse twist** of the colour of the second disc. -/
theorem windFlip_tubeInsertion
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (hv : M.vert (base.1 f) ≠ M.vert (base.1 g)) {z₁ : Center C} {z₂ : DrinfeldCenter C}
    (hf : Y f = some z₁) (hg : Y g = some (z₂ : Center C))
    (π : (z₂ : Center C) ⊗ z₁ ⟶ 𝟙_ (Center C)) (γ : ∀ a, DiscHom (Y a) (Y a))
    (hγ : ∀ a, a ≠ g → ∀ W, discWordMap (γ a) W = 𝟙 (discWord (Y a) W))
    (hγg : ∀ W, discWordMap (γ g) W ≫ eqToHom (congrArg (discWord · W) hg) =
      eqToHom (congrArg (discWord · W) hg) ≫ ((DrinfeldCenter.forget C).map
        ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app z₂)) ▷ W)
    (x : extendedStateSpace k C M o base Y) :
    windFlip k o base h hv Y r (tubeInsertion k o h Y hf hg π r.1 x) =
      tubeInsertion k o h Y hf hg π r.1 (extendedStateSpaceMap k M o base γ x) := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  suffices H : (windFlip k o base h hv Y r).toLinearMap ∘ₗ tubeInsertion k o h Y hf hg π r.1 =
      tubeInsertion k o h Y hf hg π r.1 ∘ₗ extendedStateSpaceMap k M o base γ from
    LinearMap.congr_fun H x
  refine discLabelIncl_hom_ext k M o base Y fun l y => ?_
  refine LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext fun ψ => ?_) :
    ((windFlip k o base h hv Y r).toLinearMap ∘ₗ tubeInsertion k o h Y hf hg π r.1) ∘ₗ
        discLabelIncl k M o base Y l =
      (tubeInsertion k o h Y hf hg π r.1 ∘ₗ extendedStateSpaceMap k M o base γ) ∘ₗ
        discLabelIncl k M o base Y l) y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [extendedStateSpaceMap_discLabelIncl, discWordMapTensor, PiTensorProduct.map_tprod,
    tubeInsertion_tprod k base h o r hf hg π, tubeInsertion_tprod k base h o r hf hg π,
    windFlip_tubeState_strand k base h o r hθ hv l ψ z₂]
  refine Finset.sum_congr rfl fun L _ => congrArg (r.1 L • ·) ?_
  refine congrArg₂ (fun T c => T c) (tubeState_congr_old k base h o (Sum.elim l fun _ => L)
    fun a ha => (Category.comp_id (ψ a)).symm.trans (congrArg (ψ a ≫ ·) (hγ a ha _).symm)) ?_
  show circleVertex _ _ _ _ = circleVertex _
    (contractLeg _ ((ψ f ≫ discWordMap (γ f) _) ≫ eqToHom _))
    ((ψ g ≫ discWordMap (γ g) _) ≫ eqToHom _) _
  rw [hγ f h, Category.comp_id]
  refine congrArg (fun w => circleVertex (z₂ : Center C) _ w L.out) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (ψ g ≫ ·) (hγg _).symm).trans
    (Category.assoc _ _ _).symm)

omit [Preadditive C] [MonoidalPreadditive C] [IsSpherical C] in
/-- There are morphisms of the colours that are the inverse twist at one disc and the identity
elsewhere. -/
theorem exists_discHom_inverse_twist (g : F) {z₂ : DrinfeldCenter C}
    (hg : Y g = some (z₂ : Center C)) :
    ∃ γ : ∀ a, DiscHom (Y a) (Y a),
      (∀ a, a ≠ g → ∀ W, discWordMap (γ a) W = 𝟙 (discWord (Y a) W)) ∧
      ∀ W, discWordMap (γ g) W ≫ eqToHom (congrArg (discWord · W) hg) =
        eqToHom (congrArg (discWord · W) hg) ≫ ((DrinfeldCenter.forget C).map
          ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app z₂)) ▷ W := by
  classical
  have hid : ∀ y : Option (Center C), ∃ γ : DiscHom y y, ∀ W, discWordMap γ W = 𝟙 _ := by
    rintro (_ | y)
    · exact ⟨PUnit.unit, fun _ => rfl⟩
    · exact ⟨𝟙 y, fun W => id_whiskerRight y.1 W⟩
  have hone : ∃ γ : DiscHom (Y g) (Y g), ∀ W,
      discWordMap γ W ≫ eqToHom (congrArg (discWord · W) hg) =
        eqToHom (congrArg (discWord · W) hg) ≫ ((DrinfeldCenter.forget C).map
          ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app z₂)) ▷ W := by
    revert hg
    generalize Y g = y
    intro hg
    subst hg
    exact ⟨(pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app z₂,
      fun W => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  obtain ⟨γg, hγg⟩ := hone
  choose γ hγ using fun a => hid (Y a)
  refine ⟨Function.update γ g γg, fun a ha W => ?_, fun W => ?_⟩
  · rw [Function.update_of_ne ha]
    exact hγ a W
  · rw [Function.update_self]
    exact hγg W

end ShortProofs.TuraevViroExtended
