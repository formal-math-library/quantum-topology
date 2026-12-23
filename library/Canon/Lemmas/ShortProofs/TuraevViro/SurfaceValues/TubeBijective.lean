/-
The states of the tube as the states of two discs with all simple colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.CircleAlgebra
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeCylinder
import Canon.Lemmas.StateSum.SurfaceSpaces

/-!
# The states of the tube from all colours of the two discs

The maps from the states of two discs to those of the tube between them, added up over a family of
pairs of colours that glues a circle bijectively, form a bijection. The simple objects of the
Drinfeld centre, each paired with a dual, are such a family.

## Main definitions

* `tubeGlue`: the vertices of the tube from pairs of vertices of the discs.
* `tubeSum`: the states of the tube from the states of the discs with every pair of colours.

## Main results

* `bijective_tubeGlue`: the simple objects of the centre glue bijectively.
* `bijective_tubeSum`: the states of the tube from those of the two discs with all colours.
* `cylinderOperator_comp_tubeSum`, `bijOn_tubeSum`: the sum between the images of the cylinder
  operators.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet TensorCat StateSum
open TuraevViro.Excision
open scoped TensorProduct DirectSum

section Glue

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The mate of a vertex under a pairing of the legs, linear in the vertex. -/
def contractLegLinear {A B : C} (e : B ⊗ A ⟶ 𝟙_ C) (W : C) :
    (𝟙_ C ⟶ A ⊗ W) →ₗ[k] (B ⟶ W) where
  toFun φ := contractLeg e φ
  map_add' _ _ := by simp [contractLeg]
  map_smul' _ _ := by simp [contractLeg]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The mate under the evaluation of an exact pairing is a bijection. -/
theorem bijective_contractLeg (A B W : C) [ExactPairing A B] :
    Function.Bijective fun φ : 𝟙_ C ⟶ A ⊗ W => contractLeg (ε_ A B) φ :=
  ((tensorLeftHomEquiv (𝟙_ C) A B W).symm.trans (Iso.homFromEquiv (ρ_ B))).bijective

variable [RigidCategory C] {I : Type*} (z₁ z₂ : I → Center C)
  (π : ∀ i, (z₂ i).1 ⊗ (z₁ i).1 ⟶ 𝟙_ C)

open Classical in
/-- The sum over the pairs of colours of the vertices of the tube made from two vertices. -/
def tubeGlue (A B : C) :
    (⨁ i : I, (𝟙_ C ⟶ (z₁ i).1 ⊗ A) ⊗[k] (𝟙_ C ⟶ (z₂ i).1 ⊗ B)) →ₗ[k]
      ((κ : SimpleClass C) → (𝟙_ C ⟶ A ⊗ (κ.out ⊗ (B ⊗ (κ.outᘁ : C))))) :=
  DirectSum.toModule k I _ fun i => LinearMap.pi fun κ => TensorProduct.lift
    (circleVertexBilinear k (z₂ i) A B κ.out ∘ₗ contractLegLinear k (π i) A)

open Classical in
/-- The vertices of the tube made from one pair. -/
theorem tubeGlue_lof_tmul (A B : C) (i : I) (x : 𝟙_ C ⟶ (z₁ i).1 ⊗ A)
    (y : 𝟙_ C ⟶ (z₂ i).1 ⊗ B) (κ : SimpleClass C) :
    tubeGlue k z₁ z₂ π A B
        (DirectSum.lof k I (fun i => (𝟙_ C ⟶ (z₁ i).1 ⊗ A) ⊗[k] (𝟙_ C ⟶ (z₂ i).1 ⊗ B)) i
          (x ⊗ₜ[k] y)) κ = circleVertex (z₂ i) (contractLeg (π i) x) y κ.out := by
  simp [tubeGlue, contractLegLinear]
  rfl

end Glue

section Simples

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **The simple objects of the centre glue a circle bijectively.** -/
theorem bijective_tubeGlue
    (hdim : (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0)
    (z₁ : SimpleClass (DrinfeldCenter C) → Center C)
    (π : ∀ z : SimpleClass (DrinfeldCenter C), (z.out : Center C).1 ⊗ (z₁ z).1 ⟶ 𝟙_ C)
    (hπ : ∀ z (W : C), Function.Bijective fun φ : 𝟙_ C ⟶ (z₁ z).1 ⊗ W => contractLeg (π z) φ)
    (A B : C) :
    Function.Bijective (tubeGlue k z₁ (fun z => (z.out : Center C)) π A B) := by
  let Q := DFinsupp.mapRange.linearEquiv fun z : SimpleClass (DrinfeldCenter C) =>
    TensorProduct.congr (LinearEquiv.ofBijective (contractLegLinear k (π z) A) (hπ z A))
      (LinearEquiv.refl k (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B))
  have key : tubeGlue k z₁ (fun z => (z.out : Center C)) π A B =
      circleGlue k A B ∘ₗ Q.toLinearMap := by
    refine DirectSum.linearMap_ext k fun z => TensorProduct.ext' fun x y => funext fun κ => ?_
    have hQ : Q (DirectSum.lof k (SimpleClass (DrinfeldCenter C))
        (fun z => (𝟙_ C ⟶ (z₁ z).1 ⊗ A) ⊗[k] (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B)) z (x ⊗ₜ[k] y)) =
        DirectSum.lof k (SimpleClass (DrinfeldCenter C))
          (fun z => ((z.out : Center C).1 ⟶ A) ⊗[k] (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B)) z
          (contractLeg (π z) x ⊗ₜ[k] y) := by
      change Q (DFinsupp.single z (x ⊗ₜ[k] y)) = DFinsupp.single z _
      simp [Q]
      rfl
    refine (tubeGlue_lof_tmul k z₁ _ π A B z x y κ).trans ?_
    exact ((congrFun (congrArg (circleGlue k A B) hQ) κ).trans
      (circleGlue_lof_tmul k A B z _ y κ)).symm
  rw [key, LinearMap.coe_comp]
  exact (bijective_circleGlue k hdim A B).comp Q.bijective

end Simples

section Sum

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  {I : Type*} {Y₀ : F → Option (Center C)} {Y : I → F → Option (Center C)}
  {z₁ z₂ : I → Center C} (hf : ∀ i, Y i f = some (z₁ i)) (hg : ∀ i, Y i g = some (z₂ i))
  (hY : ∀ i c, c ≠ f → c ≠ g → Y i c = Y₀ c) (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C))

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
include hY in
/-- The colours with the tube do not see the colours of the two discs. -/
theorem tubeColours_eq (i : I) : tubeColours f g (Y i) = tubeColours f g Y₀ := by
  funext c
  by_cases hc : c.1 = f
  · simp [tubeColours, hc]
  · simp [tubeColours, hc, hY i c.1 hc c.2]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The states of one labelling under an identification of the colours. -/
theorem eqToHom_lof_tprod {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    {Y₁ Y₂ : F' → Option (Center C)} (e : Y₁ = Y₂) (l : E' → SimpleClass C)
    (ψ : ∀ c, 𝟙_ C ⟶ discWord (Y₁ c) (boundaryWord M' o' base'.1 (fun e => (l e).out) c)) :
    open Classical in
    (eqToHom (congrArg (extendedStateSpace k C M' o' base') e)).hom
        (DirectSum.lof k (E' → SimpleClass C)
          (fun l => extendedLabelledStateSpace k M' o' base' Y₁ fun e => (l e).out) l
          (PiTensorProduct.tprod k ψ)) =
      DirectSum.lof k (E' → SimpleClass C)
        (fun l => extendedLabelledStateSpace k M' o' base' Y₂ fun e => (l e).out) l
        (PiTensorProduct.tprod k fun c =>
          ψ c ≫ eqToHom (congrArg (discWord · _) (congrFun e c))) := by
  subst e
  simp
  rfl

open Classical in
/-- The states of the tube from the states of the two discs with every pair of colours. -/
def tubeSum (r : SimpleClass C → k) :
    (⨁ i : I, extendedStateSpace k C M o base (Y i)) →ₗ[k]
      extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
        (tubeColours f g Y₀) :=
  DirectSum.toModule k I _ fun i =>
    (eqToHom (congrArg (extendedStateSpace k C (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h)) (tubeColours_eq hY i))).hom ∘ₗ
      tubeInsertion k o h (Y i) (hf i) (hg i) (π i) r

open Classical in
/-- The sum on the states of one pair of colours and one labelling. -/
theorem tubeSum_lof_lof_tprod [Fintype (SimpleClass C)] (r : SimpleClass C → k) (i : I)
    (l : E → SimpleClass C)
    (ψ : ∀ c, 𝟙_ C ⟶ discWord (Y i c) (boundaryWord M o base.1 (fun e => (l e).out) c)) :
    tubeSum k o h hf hg hY π r
        (DirectSum.lof k I (fun i => extendedStateSpace k C M o base (Y i)) i
          (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base (Y i) fun e => (l e).out) l
            (PiTensorProduct.tprod k ψ))) =
      ∑ κ : SimpleClass C, r κ •
        DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
          (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
            (tubeBase M base h) (tubeColours f g Y₀) fun e => (l e).out)
          (Sum.elim l fun _ => κ)
          (PiTensorProduct.tprod k fun c => Function.update
              (fun c : {c : F // c ≠ g} => ψ c.1 ≫
                oldWord o h (Y i) (fun e => (Sum.elim l (fun _ => κ) e).out) c) ⟨f, h⟩
              (tubeVertex o h (Y i) (fun e => (Sum.elim l (fun _ => κ) e).out) (hf i) (hg i) (π i)
                (ψ f) (ψ g)) c ≫
            eqToHom (congrArg (discWord · _) (congrFun (tubeColours_eq hY i) c))) := by
  rw [tubeSum]
  let Φ := (eqToHom (congrArg (extendedStateSpace k C (tubeMap M base h)
    (tubeOrientation base o h) (tubeBase M base h)) (tubeColours_eq hY i))).hom
  refine (DirectSum.toModule_lof k i _).trans ((congrArg Φ
    (tubeInsertion_lof (base := base) k o h (Y i) (hf i) (hg i) (π i) r l
      (PiTensorProduct.tprod k ψ))).trans ((map_sum Φ _ _).trans
        (Finset.sum_congr rfl fun κ _ => (map_smul Φ _ _).trans (congrArg _ ?_))))
  exact (congrArg (fun y => Φ (DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
      (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g (Y i)) fun e => (l e).out)
      (Sum.elim l fun _ => κ) y))
    (tubeTensor_tprod (base := base) k o h (Y i) (fun e => (Sum.elim l (fun _ => κ) e).out)
      (hf i) (hg i) (π i) ψ)).trans
    (eqToHom_lof_tprod k (tubeOrientation base o h) (tubeBase M base h)
      (tubeColours_eq hY i) _ _)

/-- The vertices of the tube in the words of its 2-cell. -/
def tubeVertexEquiv (Y' : F → Option (Center C)) (X : E ⊕ PUnit.{t + 1} → C) :
    (𝟙_ C ⟶ boundaryWord M o base.1 (fun e => X (Sum.inl e)) f ⊗ (X (Sum.inr PUnit.unit) ⊗
        (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g ⊗
          ((X (Sum.inr PUnit.unit))ᘁ : C)))) ≃ₗ[k]
      (𝟙_ C ⟶ discWord (tubeColours f g Y' ⟨f, h⟩)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
          ⟨f, h⟩)) :=
  Linear.homCongr k (Iso.refl _)
    (tubeWordIso o h X ≪≫ eqToIso (discWord_tubeColours h Y' _).symm)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The value of `tubeVertexEquiv`. -/
theorem tubeVertexEquiv_apply (Y' : F → Option (Center C)) (X : E ⊕ PUnit.{t + 1} → C)
    (x : 𝟙_ C ⟶ boundaryWord M o base.1 (fun e => X (Sum.inl e)) f ⊗ (X (Sum.inr PUnit.unit) ⊗
      (boundaryWord M o base.1 (fun e => X (Sum.inl e)) g ⊗
        ((X (Sum.inr PUnit.unit))ᘁ : C)))) :
    tubeVertexEquiv k o h Y' X x =
      x ≫ (tubeWordIso o h X).hom ≫ eqToHom (discWord_tubeColours h Y' _).symm := by
  change (𝟙 (𝟙_ C) ≫ x) ≫ _ = _
  rw [Category.id_comp]
  rfl

open Classical in
/-- **Every state of the tube comes from the states of two discs.** -/
theorem range_tubeSum [Fintype (SimpleClass C)] (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (hglue : ∀ A B : C, Function.Surjective
      (tubeGlue k z₁ z₂ (fun i => (π i).f) A B)) :
    LinearMap.range (tubeSum (base := base) k o h hf hg hY π r) = ⊤ := by
  suffices hQ : (LinearMap.range (tubeSum (base := base) k o h hf hg hY π r)).mkQ = 0 from
    eq_top_iff.2 fun x _ => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun hQ x)
  refine DirectSum.linearMap_ext k fun m => PiTensorProduct.ext (MultilinearMap.ext fun φ => ?_)
  obtain ⟨L, j, rfl⟩ : ∃ L j, Sum.elim L (fun _ => j) = m :=
    ⟨fun e => m (Sum.inl e), m (Sum.inr PUnit.unit), funext (by rintro (e | ⟨⟩) <;> rfl)⟩
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  let X : SimpleClass C → E ⊕ PUnit.{t + 1} → C :=
    fun κ e => (Sum.elim L (fun _ => κ) e).out
  let η : (κ : SimpleClass C) → (𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (L e).out) f ⊗
      (κ.out ⊗ (boundaryWord M o base.1 (fun e => (L e).out) g ⊗ (κ.outᘁ : C)))) :=
    Pi.single j ((tubeVertexEquiv k o h Y₀ (X j)).symm (φ ⟨f, h⟩))
  let ψ : ∀ (c : F) (hc : c ≠ f) (hc' : c ≠ g),
      𝟙_ C ⟶ discWord (Y₀ c) (boundaryWord M o base.1 (fun e => (L e).out) c) :=
    fun c hc hc' => φ ⟨c, hc'⟩ ≫
      eqToHom (discWord_tubeMap_of_ne o h Y₀ (X j) ⟨c, hc'⟩ hc).symm
  let T : ∀ (κ : SimpleClass C) (c : {c : F // c ≠ g}), 𝟙_ C ⟶
      discWord (tubeColours f g Y₀ c) (boundaryWord (tubeMap M base h)
        (tubeOrientation base o h) (tubeBase M base h).1 (X κ) c) := fun κ c =>
    if hc : c.1 = f then 0 else ψ c.1 hc c.2 ≫ oldWord o h Y₀ (X κ) c
  let P := fun κ : SimpleClass C => DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
      (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y₀) fun e => (l e).out)
      (Sum.elim L fun _ => κ) ∘ₗ
    (PiTensorProduct.tprod k).toLinearMap (T κ) ⟨f, h⟩ ∘ₗ
    (tubeVertexEquiv k o h Y₀ (X κ)).toLinearMap
  let Θ := ∑ κ, r κ • (P κ ∘ₗ LinearMap.proj (R := k)
    (φ := fun κ : SimpleClass C => (𝟙_ C ⟶ boundaryWord M o base.1 (fun e => (L e).out) f ⊗
      (κ.out ⊗ (boundaryWord M o base.1 (fun e => (L e).out) g ⊗ (κ.outᘁ : C))))) κ)
  have hΘy : ∀ y, Θ y = ∑ κ, r κ • P κ (y κ) := fun y =>
    (LinearMap.sum_apply _ _ _).trans (Finset.sum_congr rfl fun κ _ => rfl)
  have hΘ : ∀ y, Θ y ∈ LinearMap.range (tubeSum k o h hf hg hY π r) := by
    intro y
    obtain ⟨y, rfl⟩ := hglue _ _ y
    induction y using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | of i x =>
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, map_zero]; exact zero_mem _
      | add x y hx hy => rw [map_add, map_add, map_add]; exact add_mem hx hy
      | tmul u v =>
        refine ⟨DirectSum.lof k I (fun i => extendedStateSpace k C M o base (Y i)) i
          (DirectSum.lof k (E → SimpleClass C)
            (fun l => extendedLabelledStateSpace k M o base (Y i) fun e => (l e).out) L
            (PiTensorProduct.tprod k fun c =>
              if hc : c = f then u ≫ eqToHom (by rw [hc, hf i]; rfl)
              else if hc' : c = g then v ≫ eqToHom (by rw [hc', hg i]; rfl)
              else ψ c hc hc' ≫ eqToHom (congrArg (discWord · _) (hY i c hc hc').symm))), ?_⟩
        refine (tubeSum_lof_lof_tprod k o h hf hg hY π r i L _).trans (Eq.trans ?_ (hΘy _).symm)
        refine Finset.sum_congr rfl fun κ _ => congrArg _ (congrArg _ (congrArg _ (funext fun c =>
          ?_)))
        by_cases hc : c = ⟨f, h⟩
        · subst hc
          rw [Function.update_self, Function.update_self]
          erw [tubeGlue_lof_tmul]
          refine Eq.trans ?_ (tubeVertexEquiv_apply k o h Y₀ (X κ) _).symm
          simp [tubeVertex, h.symm]
          erw [eqToHom_trans, eqToHom_refl, Category.comp_id, eqToHom_trans, eqToHom_refl,
            Category.comp_id]
          exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))))
        · have hc' : c.1 ≠ f := fun e => hc (Subtype.ext e)
          rw [Function.update_of_ne hc, Function.update_of_ne hc]
          simp [T, oldWord, hc', c.2]
          erw [eqToHom_trans, eqToHom_trans]
          rfl
  have hφ : Θ η = r j • DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
      (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y₀) fun e => (l e).out)
      (Sum.elim L fun _ => j) (PiTensorProduct.tprod k φ) := by
    refine (hΘy η).trans ((Finset.sum_eq_single j (fun κ _ hκ =>
      (congrArg _ ((congrArg (P κ) (Pi.single_eq_of_ne hκ _)).trans (map_zero _))).trans
        (smul_zero _)) (fun hj => absurd (Finset.mem_univ j) hj)).trans (congrArg _ ?_))
    refine congrArg (DirectSum.lof k (E ⊕ PUnit.{t + 1} → SimpleClass C)
      (fun l => extendedLabelledStateSpace k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y₀) fun e => (l e).out)
      (Sum.elim L fun _ => j)) ?_
    change PiTensorProduct.tprod k
      (Function.update (T j) ⟨f, h⟩ (tubeVertexEquiv k o h Y₀ (X j) (η j))) = _
    refine congrArg _ (funext fun c => ?_)
    by_cases hc : c = ⟨f, h⟩
    · subst hc
      rw [Function.update_self]
      exact (congrArg _ (Pi.single_eq_same j _)).trans (LinearEquiv.apply_symm_apply _ _)
    · have hc' : c.1 ≠ f := fun e => hc (Subtype.ext e)
      rw [Function.update_of_ne hc]
      simp [T, ψ, oldWord, hc']
      exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))
  exact (Submodule.smul_mem_iff _ (hr j)).1 (hφ ▸ hΘ η)

omit [PivotalCategoryB C] in
include hf hg hY in
open Classical in
/-- The dimensions on one labelling of the old edges. -/
theorem sum_prod_finrank_eq [Fintype F] [Fintype I] [Fintype (SimpleClass C)]
    [∀ A B : C, Module.Finite k (A ⟶ B)] (L : E → SimpleClass C)
    (hglue : ∀ A B : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A B)) :
    ∑ i : I, ∏ c : F, Module.finrank k
        (𝟙_ C ⟶ discWord (Y i c) (boundaryWord M o base.1 (fun e => (L e).out) c)) =
      ∑ κ : SimpleClass C, ∏ c : {c : F // c ≠ g}, Module.finrank k
        (𝟙_ C ⟶ discWord (tubeColours f g Y₀ c) (boundaryWord (tubeMap M base h)
          (tubeOrientation base o h) (tubeBase M base h).1
          (fun e => (Sum.elim L (fun _ => κ) e).out) c)) := by
  let A := boundaryWord M o base.1 (fun e => (L e).out) f
  let B := boundaryWord M o base.1 (fun e => (L e).out) g
  have hG : ∑ i, Module.finrank k (𝟙_ C ⟶ (z₁ i).1 ⊗ A) *
        Module.finrank k (𝟙_ C ⟶ (z₂ i).1 ⊗ B) =
      ∑ κ : SimpleClass C, Module.finrank k (𝟙_ C ⟶ A ⊗ (κ.out ⊗ (B ⊗ (κ.outᘁ : C)))) := by
    have e := (LinearEquiv.ofBijective _ (hglue A B)).finrank_eq
    rw [Module.finrank_directSum, Module.finrank_pi_fintype] at e
    simpa only [Module.finrank_tensorProduct] using e
  let rest := ∏ c : {c : {c : F // c ≠ g} // c ≠ ⟨f, h⟩}, Module.finrank k
    (𝟙_ C ⟶ discWord (Y₀ c.1.1) (boundaryWord M o base.1 (fun e => (L e).out) c.1.1))
  have hl : ∀ i, ∏ c : F, Module.finrank k
        (𝟙_ C ⟶ discWord (Y i c) (boundaryWord M o base.1 (fun e => (L e).out) c)) =
      Module.finrank k (𝟙_ C ⟶ (z₁ i).1 ⊗ A) * Module.finrank k (𝟙_ C ⟶ (z₂ i).1 ⊗ B) * rest :=
    fun i => by
    rw [← (Equiv.optionSubtypeNe g).prod_comp, Fintype.prod_option,
      ← (Equiv.optionSubtypeNe (⟨f, h⟩ : {c : F // c ≠ g})).prod_comp, Fintype.prod_option]
    refine ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm).trans ?_
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (congrArg (fun y => Module.finrank k (𝟙_ C ⟶ discWord y A)) (hf i))
      (congrArg (fun y => Module.finrank k (𝟙_ C ⟶ discWord y B)) (hg i)))
      (Finset.prod_congr rfl fun c _ => congrArg (fun y => Module.finrank k (𝟙_ C ⟶ discWord y _))
        (hY i c.1.1 (fun e => c.2 (Subtype.ext e)) c.1.2))
  have hr' : ∀ κ : SimpleClass C, ∏ c : {c : F // c ≠ g}, Module.finrank k
        (𝟙_ C ⟶ discWord (tubeColours f g Y₀ c) (boundaryWord (tubeMap M base h)
          (tubeOrientation base o h) (tubeBase M base h).1
          (fun e => (Sum.elim L (fun _ => κ) e).out) c)) =
      Module.finrank k (𝟙_ C ⟶ A ⊗ (κ.out ⊗ (B ⊗ (κ.outᘁ : C)))) * rest := fun κ => by
    rw [← (Equiv.optionSubtypeNe (⟨f, h⟩ : {c : F // c ≠ g})).prod_comp, Fintype.prod_option]
    refine congrArg₂ (· * ·)
      (tubeVertexEquiv k o h Y₀ fun e => (Sum.elim L (fun _ => κ) e).out).finrank_eq.symm
      (Finset.prod_congr rfl fun c _ => congrArg (fun W => Module.finrank k (𝟙_ C ⟶ W))
        (discWord_tubeMap_of_ne o h Y₀ (fun e => (Sum.elim L (fun _ => κ) e).out) c.1
          (fun e => c.2 (Subtype.ext e))).symm)
  simp only [hl, hr', ← Finset.sum_mul, hG]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The state space is finite dimensional, and its dimension. -/
theorem finite_and_finrank_extendedStateSpace {D' V' E' F' : Type t} [Finite D'] [Fintype E']
    [Fintype F'] [DecidableEq E'] [Fintype (SimpleClass C)]
    [∀ A B : C, Module.Finite k (A ⟶ B)] {M' : CombinatorialMapB D' V' E' F'}
    (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
    (Y' : F' → Option (Center C)) :
    Module.Finite k (extendedStateSpace k C M' o' base' Y') ∧
      Module.finrank k (extendedStateSpace k C M' o' base' Y') =
        ∑ l : E' → SimpleClass C, ∏ c : F', Module.finrank k
          (𝟙_ C ⟶ discWord (Y' c) (boundaryWord M' o' base'.1 (fun e => (l e).out) c)) := by
  change Module.Finite k (⨁ l : E' → SimpleClass C, ⨂[k] c : F',
      (𝟙_ C ⟶ discWord (Y' c) (boundaryWord M' o' base'.1 (fun e => (l e).out) c))) ∧
    Module.finrank k (⨁ l : E' → SimpleClass C, ⨂[k] c : F',
      (𝟙_ C ⟶ discWord (Y' c) (boundaryWord M' o' base'.1 (fun e => (l e).out) c))) = _
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_directSum]
  simp only [PiTensorProduct.finrank_eq_finprod, finprod_eq_prod_of_fintype]

open Classical in
/-- **The states of the tube are those of the two discs with all colours.** -/
theorem bijective_tubeSum [Finite E] [Finite I] [Fintype (SimpleClass C)]
    [∀ A B : C, Module.Finite k (A ⟶ B)] (r : SimpleClass C → k) (hr : ∀ i, r i ≠ 0)
    (hglue : ∀ A B : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A B)) :
    Function.Bijective (tubeSum (base := base) k o h hf hg hY π r) := by
  have hsurj := LinearMap.range_eq_top.1 (range_tubeSum (base := base) k o h hf hg hY π r hr
    fun A B => (hglue A B).2)
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite E
  have : Finite F := Finite.of_surjective _ M.face_surjective
  let _ := Fintype.ofFinite F
  have hM := fun i => finite_and_finrank_extendedStateSpace k o base (Y i)
  have hT := finite_and_finrank_extendedStateSpace k (tubeOrientation base o h) (tubeBase M base h)
    (tubeColours f g Y₀)
  have := fun i => (hM i).1
  have := hT.1
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [Module.finrank_directSum, Finset.sum_congr rfl fun i _ => (hM i).2, hT.2, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun L _ => sum_prod_finrank_eq k o h hf hg hY π L hglue).trans ?_
  refine Eq.trans ?_ (((Equiv.refl (E → SimpleClass C)).prodCongr
    (Equiv.funUnique PUnit.{t + 1} (SimpleClass C)).symm).trans
    (Equiv.sumArrowEquivProdArrow E PUnit.{t + 1} (SimpleClass C)).symm |>.sum_comp _)
  rw [Fintype.sum_prod_type]
  rfl

end Sum

section Ranges

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  {I : Type*} {Y₀ : F → Option (Center C)} {Y : I → F → Option (Center C)}
  {z₁ z₂ : I → Center C} (hf : ∀ i, Y i f = some (z₁ i)) (hg : ∀ i, Y i g = some (z₂ i))
  (hY : ∀ i c, c ≠ f → c ≠ g → Y i c = Y₀ c) (π : ∀ i, z₂ i ⊗ z₁ i ⟶ 𝟙_ (Center C))
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- An identification of the colours commutes with the cylinder operator. -/
theorem cylinderOperator_comp_eqToHom {D' V' E' F' : Type t} [Finite D']
    {M' : CombinatorialMapB D' V' E' F'} (o' : Orientation M')
    (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}) {Y₁ Y₂ : F' → Option (Center C)}
    (e : Y₁ = Y₂) :
    TuraevViro.cylinderOperator k M' o' base' Y₂ r ∘ₗ
        (eqToHom (congrArg (extendedStateSpace k C M' o' base') e)).hom =
      (eqToHom (congrArg (extendedStateSpace k C M' o' base') e)).hom ∘ₗ
        TuraevViro.cylinderOperator k M' o' base' Y₁ r := by
  subst e
  rfl

open Classical in
/-- **The sum commutes with the cylinder operators.** -/
theorem cylinderOperator_comp_tubeSum [Finite E] [Finite V] :
    TuraevViro.cylinderOperator k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y₀) r ∘ₗ tubeSum (base := base) k o h hf hg hY π r.1 =
      tubeSum (base := base) k o h hf hg hY π r.1 ∘ₗ
        DirectSum.lmap fun i => TuraevViro.cylinderOperator k M o base (Y i) r := by
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
  change TuraevViro.cylinderOperator k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y₀) r
        (tubeSum (base := base) k o h hf hg hY π r.1 (DirectSum.lof k I _ i x)) =
      tubeSum (base := base) k o h hf hg hY π r.1
        (DirectSum.lmap (fun i => TuraevViro.cylinderOperator k M o base (Y i) r)
          (DirectSum.lof k I _ i x))
  rw [DirectSum.lmap_lof, tubeSum]
  refine Eq.trans (congrArg (TuraevViro.cylinderOperator k (tubeMap M base h)
      (tubeOrientation base o h) (tubeBase M base h) (tubeColours f g Y₀) r)
      (DirectSum.toModule_lof (M := fun i => extendedStateSpace k C M o base (Y i)) k i x))
    (Eq.trans ?_ (DirectSum.toModule_lof (M := fun i => extendedStateSpace k C M o base (Y i)) k i
      (TuraevViro.cylinderOperator k M o base (Y i) r x)).symm)
  exact (LinearMap.congr_fun (cylinderOperator_comp_eqToHom k r (tubeOrientation base o h)
    (tubeBase M base h) (tubeColours_eq hY i)) _).trans (congrArg _
      (LinearMap.congr_fun
        (cylinderOperator_comp_tubeInsertion (base := base) k o h (Y i) (hf i) (hg i) (π i) r) x))

open Classical in
/-- **The images of the cylinder operators correspond.** -/
theorem bijOn_tubeSum [Finite E] [Finite V] [Finite I]
    (hglue : ∀ A B : C, Function.Bijective (tubeGlue k z₁ z₂ (fun i => (π i).f) A B)) :
    Set.BijOn (tubeSum (base := base) k o h hf hg hY π r.1)
      (LinearMap.range (DirectSum.lmap fun i => TuraevViro.cylinderOperator k M o base (Y i) r) :
        Set (⨁ i : I, extendedStateSpace k C M o base (Y i)))
      (LinearMap.range (TuraevViro.cylinderOperator k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y₀) r)) := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite (SimpleClass C)
  have := fun A B : C => IsLocallyFinite.finite_hom (k := k) A B
  have hb := bijective_tubeSum (base := base) k o h hf hg hY π r.1
    (fun i => ne_zero_of_sq_smul_id_eq_dim k (r.2 i)) hglue
  have hc := fun x => LinearMap.congr_fun (cylinderOperator_comp_tubeSum (base := base) k o h hf hg hY π r) x
  refine ⟨?_, hb.1.injOn, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, hc y⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hb.2 z
    exact ⟨_, ⟨w, rfl⟩, (hc w).symm⟩

end Ranges

end ShortProofs.TuraevViroExtended
