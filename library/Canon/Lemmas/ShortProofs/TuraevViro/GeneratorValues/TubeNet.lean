/-
The insertion of a tube between two discs on coloured graphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandNets
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeCylinder
import Canon.Lemmas.StringNet.EdgeContract

/-!
# A tube between two discs on coloured graphs

The trade of two embedded discs for the tube between them is read on coloured graphs: whatever
the colours of the strands, a graph goes to the sum over the colours of the new edge of the
graphs with the vertex of the tube, weighted by the squares of the roots of the dimensions.  With
simple colours this is the definition; a colour is split into simple ones on both sides by the
same slide, because the vertex of the tube is natural in the legs of the two discs.

## Main definitions

* `tubeNet`: the insertion of a tube on coloured graphs.
* `tubeVertices`: the vertices of a coloured graph with a tube inserted.

## Main results

* `tubeVertices_comp_listMap`: these vertices are natural in the legs.
* `tubeNet_mk`: **the value on a coloured graph with any colours.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)
open scoped TensorProduct

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F}

/-- The word of a tube is natural in the legs. -/
theorem tubeMapWordIso_hom_listMap (h : f ≠ g) {B B' : D ⊕ Bool → C} (G : ∀ z, B z ⟶ B' z) :
    (tubeMapWordIso (M := M) (base := base) h B).hom ≫
        listMap G (walk (tubeMap M base h) (Sum.inl (base.1 f))) =
      (listMap (fun d => G (Sum.inl d)) (walk M (base.1 f)) ⊗ₘ (G (Sum.inr false) ⊗ₘ
          (listMap (fun d => G (Sum.inl d)) (walk M (base.1 g)) ⊗ₘ G (Sum.inr true)))) ≫
        (tubeMapWordIso (M := M) (base := base) h B').hom := by
  have hw : ∀ l : List D,
      eqToHom (listObj_eq_of_map (P := B) (ι := Sum.inl) (fun _ => rfl) rfl) ≫
          listMap G (l.map Sum.inl) =
        listMap (fun d => G (Sum.inl d)) l ≫
          eqToHom (listObj_eq_of_map (P := B') (ι := Sum.inl) (fun _ => rfl) rfl) := fun l => by
    rw [← listMap_comp_eqToHom_map Sum.inl G l _ rfl
      (listObj_eq_of_map (P := B) (ι := Sum.inl) (fun _ => rfl) rfl)
      (listObj_eq_of_map (P := B') (ι := Sum.inl) (fun _ => rfl) rfl).symm]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  simp only [tubeMapWordIso, Iso.trans_hom, tensorIso_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, eqToIso.hom, Category.assoc, tubeListIso_hom_listMap]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, hw, Category.id_comp,
    Category.comp_id]

end Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {f g : F} (o : Orientation M) (h : f ≠ g)
  (Y : F → Option (Center C))

/-- The tube has no leg from a marked point. -/
theorem discSource_tubeColours {a : {a : F // a ≠ g}} (ha : a = ⟨f, h⟩) :
    discSource (leftDualColours (tubeColours f g Y) a) = 𝟙_ C := by
  subst ha
  simp [leftDualColours, tubeColours]
  rfl

/-- A 2-cell away from the tube keeps its leg from a marked point. -/
theorem discSource_tubeColours_of_ne {a : {a : F // a ≠ g}} (ha : a ≠ ⟨f, h⟩) :
    discSource (leftDualColours (tubeColours f g Y) a) = discSource (leftDualColours Y a.1) := by
  have : a.1 ≠ f := fun e => ha (Subtype.ext e)
  simp [leftDualColours, tubeColours, this]

/-- The word of the tube as a word of sides. -/
theorem discWord_tubeColours_boundaryWord {a : {a : F // a ≠ g}} (ha : a = ⟨f, h⟩)
    (X : E ⊕ PUnit.{t + 1} → C) :
    discWord (tubeColours f g Y ⟨f, h⟩)
        (boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X
          ⟨f, h⟩) =
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X a := by
  subst ha
  exact discWord_tubeColours h Y _

/-- The sides of a 2-cell away from the tube. -/
theorem boundaryWord_tubeMap_of_ne {a : {a : F // a ≠ g}} (ha : a ≠ ⟨f, h⟩)
    (X : E ⊕ PUnit.{t + 1} → C) :
    boundaryWord M o base.1 (fun e => X (Sum.inl e)) a.1 =
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X a :=
  (listObj_eq_of_map (ι := Sum.inl) (leg_tubeMap_inl o h X) rfl).trans
    (congrArg (listObj _)
      (walk_tubeMap_of_ne M base h (fun e => ha (Subtype.ext e)) a.2).symm)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C]
  {z₁ z₂ : Center C} (hf : Y f = some z₁) (hg : Y g = some z₂) (π : z₂ ⊗ z₁ ⟶ 𝟙_ (Center C))

open Classical in
/-- **The vertices of a coloured graph with a tube inserted.** -/
def tubeVertices (X : E ⊕ PUnit.{t + 1} → C)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => X (Sum.inl e)) a)
    (a : {a : F // a ≠ g}) :
    discSource (leftDualColours (tubeColours f g Y) a) ⟶
      boundaryWord (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1 X a :=
  if ha : a = ⟨f, h⟩ then
    eqToHom (discSource_tubeColours h Y ha) ≫
      tubeVertex o h Y X hf hg π (stateVertex k (Y f) (φ f)) (stateVertex k (Y g) (φ g)) ≫
        eqToHom (discWord_tubeColours_boundaryWord o h Y ha X)
  else
    eqToHom (discSource_tubeColours_of_ne h Y ha) ≫ φ a.1 ≫
      eqToHom (boundaryWord_tubeMap_of_ne o h ha X)

/-- The vertex of a disc with a morphism applied to its sides, read at the colour. -/
theorem stateVertex_comp_eqToHom {y : Option (DrinfeldCenter C)} {z : Center C}
    (hy : y = some z) {W W' : C}
    (φ : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) ⟶ W) (G : W ⟶ W') :
    stateVertex k y (φ ≫ G) ≫ eqToHom (congrArg (discWord · W') hy) =
      (stateVertex k y φ ≫ eqToHom (congrArg (discWord · W) hy)) ≫ z.1 ◁ G := by
  rw [← stateVertex_comp_discMap]
  subst hy
  simp only [eqToHom_refl, Category.comp_id]
  rfl

open Classical in
/-- **The vertices with a tube are natural in the legs.** -/
theorem tubeVertices_comp_listMap (X X' : E → C) (c : C) (β : ∀ e, X e ⟶ X' e)
    (γ : ∀ e, X' e ⟶ X e)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶ boundaryWord M o base.1 X a)
    (a : {a : F // a ≠ g}) :
    tubeVertices o h Y k hf hg π (Sum.elim X' fun _ => c) (fun a => φ a ≫
        listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))) (walk M (base.1 a))) a =
      tubeVertices o h Y k hf hg π (Sum.elim X fun _ => c) φ a ≫
        listMap (fun z => signedMap ((tubeOrientation base o h).1 z)
            ((fun e => match e with
              | .inl e => β e
              | .inr _ => 𝟙 c : ∀ e, Sum.elim X (fun _ => c) e ⟶ Sum.elim X' (fun _ => c) e)
              ((tubeMap M base h).edge z))
            ((fun e => match e with
              | .inl e => γ e
              | .inr _ => 𝟙 c : ∀ e, Sum.elim X' (fun _ => c) e ⟶ Sum.elim X (fun _ => c) e)
              ((tubeMap M base h).edge z)))
          (walk (tubeMap M base h) ((tubeBase M base h).1 a)) := by
  let G : ∀ z, leg (tubeMap M base h) (tubeOrientation base o h) (Sum.elim X fun _ => c) z ⟶
      leg (tubeMap M base h) (tubeOrientation base o h) (Sum.elim X' fun _ => c) z :=
    fun z => signedMap ((tubeOrientation base o h).1 z)
      ((fun e => match e with
        | .inl e => β e
        | .inr _ => 𝟙 c : ∀ e, Sum.elim X (fun _ => c) e ⟶ Sum.elim X' (fun _ => c) e)
        ((tubeMap M base h).edge z))
      ((fun e => match e with
        | .inl e => γ e
        | .inr _ => 𝟙 c : ∀ e, Sum.elim X' (fun _ => c) e ⟶ Sum.elim X (fun _ => c) e)
        ((tubeMap M base h).edge z))
  change _ = _ ≫ listMap G _
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    simp only [tubeVertices, dif_pos, Category.assoc]
    refine congrArg (eqToHom _ ≫ ·) ?_
    simp only [tubeVertex, Category.assoc]
    refine (congrArg (· ≫ _) (congrArg₂ (fun u v => circleVertex z₂ (contractLeg π.f u) v _)
      (stateVertex_comp_eqToHom k hf (φ f) _) (stateVertex_comp_eqToHom k hg (φ g) _))).trans ?_
    refine (congrArg (fun u => circleVertex z₂ u _ _ ≫ _)
      (contractLeg_comp_whiskerLeft _ _ _)).trans ?_
    refine (congrArg (· ≫ _) (crossCup_natural_legs _ _ _ _ _ _)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    have hG₀ : G (Sum.inr false) = 𝟙 _ := signedMap_id true c
    have hG₁ : G (Sum.inr true) = 𝟙 _ := signedMap_id false c
    have hword : (tubeWordIso o h (Sum.elim X fun _ => c)).hom ≫
        listMap G (walk (tubeMap M base h) (Sum.inl (base.1 f))) =
        (listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d))) (walk M (base.1 f))
            ⊗ₘ (c ◁ (listMap (fun d => signedMap (o.1 d) (β (M.edge d)) (γ (M.edge d)))
              (walk M (base.1 g)) ▷ (cᘁ : C)))) ≫
          (tubeWordIso o h (Sum.elim X' fun _ => c)).hom := by
      refine (tubeMapWordIso_hom_listMap h G).trans (congrArg (· ≫ _) ?_)
      rw [hG₀, hG₁]
      exact congrArg (listMap _ _ ⊗ₘ ·)
        ((congrArg (𝟙 _ ⊗ₘ ·) (tensorHom_id _ _)).trans (id_tensorHom _ _))
    refine congrArg (circleVertex z₂ _ _ _ ≫ ·) ?_
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hword.symm).trans
      (Category.assoc _ _ _))).trans ?_
    refine congrArg (_ ≫ ·) ?_
    refine (congrArg (listMap G _ ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans
      ((Category.comp_id _).trans ?_)
    exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ listMap G _)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans (Category.id_comp _)).symm
  · simp only [tubeVertices, dif_neg ha, Category.assoc]
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (φ a.1 ≫ ·) ?_).trans (Category.assoc _ _ _).symm))
    have hw := (walk_tubeMap_of_ne M base h (fun e => ha (Subtype.ext e)) a.2).symm
    refine (congrArg (· ≫ eqToHom _) (listMap_comp_eqToHom_map Sum.inl G (walk M (base.1 a.1)) _
      hw (boundaryWord_tubeMap_of_ne o h ha (Sum.elim X fun _ => c))
      (boundaryWord_tubeMap_of_ne o h ha (Sum.elim X' fun _ => c)).symm).symm).trans ?_
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- **The insertion of a tube on coloured graphs.** -/
def tubeNet : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
      (leftDualColours (tubeColours f g Y)) :=
  (stateNetEquiv k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
      (tubeColours f g Y) r).toLinearMap ∘ₗ
    tubeInsertion k o h Y hf hg π r.1 ∘ₗ (stateNetEquiv k M o base Y r).symm.toLinearMap

omit [IsSpherical C] in
/-- The vertices with simple colours as graphs. -/
theorem stateNetEquiv_discLabelIncl {D V E F : Type t} [Finite D]
    (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    (l : E → SimpleClass C)
    (ψ : ∀ a, 𝟙_ C ⟶ discWord (Y a) (boundaryWord M o base.1 (fun e => (l e).out) a)) :
    stateNetEquiv k M o base Y r (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      (∏ᶠ e, r.1 (l e)) • extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out)
        fun a => discAdjunct ((show Option (DrinfeldCenter C) from Y a).map
            fun Z => (ᘁZ : DrinfeldCenter C))
          (ψ a ≫ discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual
            (show Option (DrinfeldCenter C) from Y a)).choose _) := by
  simp only [stateNetEquiv, LinearEquiv.trans_apply, TuraevViro.Excision.graphMapEquiv_apply]
  rw [TuraevViro.Excision.dualColourEquiv_tprod, extendedWeightedDualGraphMap_discLabelIncl,
    discGraphClass_tprod]

omit [IsSpherical C] [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex of a 2-cell without marked point as a vertex of a graph. -/
theorem discAdjunct_of_eq_none {y : Option (DrinfeldCenter C)} (hy : y = none) {W : C}
    (x : 𝟙_ C ⟶ discWord y W)
    (p : discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C)) = 𝟙_ C) (e : discWord y W = W) :
    discAdjunct (y.map fun Z => (ᘁZ : DrinfeldCenter C))
        (x ≫ discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual y).choose W) =
      eqToHom p ≫ x ≫ eqToHom e := by
  subst hy
  refine Eq.trans ?_ ((congrArg (eqToHom p ≫ ·) ((congrArg (x ≫ ·) (eqToHom_refl _ e)).trans
    (Category.comp_id x))).trans ((congrArg (· ≫ x) (eqToHom_refl _ p)).trans
    (Category.id_comp x))).symm
  exact Category.comp_id x

omit [IsSpherical C] [Preadditive C] [MonoidalPreadditive C] in
/-- A vertex of a graph is read the same way on equal colours and equal words. -/
theorem discAdjunct_comp_eqToHom {y y' : Option (DrinfeldCenter C)} (hy : y' = y) {W W' : C}
    (hW : W = W') (x : 𝟙_ C ⟶ discWord y W) (e : discWord y W = discWord y' W')
    (p : discSource (y'.map fun Z => (ᘁZ : DrinfeldCenter C)) =
      discSource (y.map fun Z => (ᘁZ : DrinfeldCenter C))) :
    discAdjunct (y'.map fun Z => (ᘁZ : DrinfeldCenter C))
        ((x ≫ eqToHom e) ≫
          discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual y').choose W') =
      eqToHom p ≫ discAdjunct (y.map fun Z => (ᘁZ : DrinfeldCenter C))
          (x ≫ discWordMap (TuraevViro.Excision.exists_discHom_rightDual_leftDual y).choose W) ≫
        eqToHom hW := by
  subst hy hW
  simp only [eqToHom_refl, Category.id_comp]
  exact (congrArg (fun x => discAdjunct _ (x ≫ _)) (Category.comp_id x)).trans
    (Category.comp_id _).symm

open Classical in
omit [IsSpherical C] in
/-- The value with simple colours on all edges. -/
theorem tubeNet_mk_out [Fintype (SimpleClass C)] (l : E → SimpleClass C)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶
      boundaryWord M o base.1 (fun e => (l e).out) a) :
    tubeNet o h Y k hf hg π r
        (extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ) =
      ∑ κ : SimpleClass C, r.1 κ ^ 2 • extendedMk k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h).1 (leftDualColours (tubeColours f g Y))
        (Sum.elim (fun e => (l e).out) fun _ => κ.out)
        (tubeVertices o h Y k hf hg π (Sum.elim (fun e => (l e).out) fun _ => κ.out) φ) := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  let ψ := fun a => stateVertex k (Y a) (φ a)
  have hne : (∏ᶠ e, r.1 (l e)) ≠ 0 := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun e _ => ne_zero_of_sq_smul_id_eq_dim k (r.2 (l e))
  have hx : (stateNetEquiv k M o base Y r).symm
      ((∏ᶠ e, r.1 (l e)) • extendedMk k M o base.1 (leftDualColours Y) (fun e => (l e).out) φ) =
      discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ) := by
    rw [LinearEquiv.symm_apply_eq, stateNetEquiv_discLabelIncl]
    exact congrArg (_ • ·) (congrArg _ (funext fun a =>
      (discAdjunct_stateVertex k (Y a) (φ a)).symm))
  refine smul_right_injective _ hne ?_
  change _ • _ = _ • _
  rw [← map_smul, Finset.smul_sum, tubeNet, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, hx]
  refine (congrArg (stateNetEquiv k _ _ _ _ r)
    (tubeInsertion_lof k o h Y hf hg π r.1 l (PiTensorProduct.tprod k ψ))).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun κ _ => ?_))
  refine (map_smul _ _ _).trans ?_
  have key := (congrArg
    (fun t => stateNetEquiv k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h)
      (tubeColours f g Y) r (discLabelIncl k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h) (tubeColours f g Y) (Sum.elim l fun _ => κ) t))
    (tubeTensor_tprod k o h Y (fun e => ((Sum.elim l fun _ => κ) e).out) hf hg π ψ)).trans
    (stateNetEquiv_discLabelIncl k r (tubeMap M base h) (tubeOrientation base o h)
      (tubeBase M base h) (tubeColours f g Y) (Sum.elim l fun _ => κ) _)
  refine (congrArg (r.1 κ • ·) key).trans ?_
  rw [smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ ?_
  · rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.prod_singleton]
    ring
  have hcongr : ∀ (X₁ : E ⊕ PUnit.{t + 1} → C)
      (hX : Sum.elim (fun e => (l e).out) (fun _ => κ.out) = X₁)
      (φ₁ : ∀ a, discSource (leftDualColours Y a) ⟶
        boundaryWord M o base.1 (fun e => X₁ (Sum.inl e)) a),
      (∀ a, φ₁ a = φ a ≫ eqToHom (by subst hX; rfl)) →
      extendedMk k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) (Sum.elim (fun e => (l e).out) fun _ => κ.out)
          (tubeVertices o h Y k hf hg π (Sum.elim (fun e => (l e).out) fun _ => κ.out) φ) =
        extendedMk k (tubeMap M base h) (tubeOrientation base o h) (tubeBase M base h).1
          (leftDualColours (tubeColours f g Y)) X₁ (tubeVertices o h Y k hf hg π X₁ φ₁) := by
    rintro _ rfl φ₁ hφ
    obtain rfl : φ₁ = φ := funext fun a => (hφ a).trans (Category.comp_id _)
    rfl
  refine Eq.trans ?_ (hcongr (fun e => (Sum.elim l (fun _ => κ) e).out)
    (funext fun e => by rcases e with e | e <;> rfl) φ
    fun a => (Category.comp_id _).symm).symm
  refine congrArg _ (funext fun a => ?_)
  by_cases ha : a = ⟨f, h⟩
  · subst ha
    rw [Function.update_self]
    simp only [tubeVertices, dif_pos]
    exact discAdjunct_of_eq_none (if_pos rfl) _ (discSource_tubeColours h Y rfl)
      (discWord_tubeColours h Y _)
  · rw [Function.update_of_ne ha]
    simp only [tubeVertices, dif_neg ha]
    have hc : a.1 ≠ f := fun e => ha (Subtype.ext e)
    have hold : oldWord (base := base) o h Y (fun e => (Sum.elim l (fun _ => κ) e).out) a =
        eqToHom (discWord_tubeMap_of_ne (base := base) o h Y
          (fun e => (Sum.elim l (fun _ => κ) e).out) a hc) := by rw [oldWord, dif_neg hc]
    refine (congrArg (fun x => discAdjunct _ ((ψ a.1 ≫ x) ≫ _)) hold).trans ?_
    refine (discAdjunct_comp_eqToHom (if_neg hc) (boundaryWord_tubeMap_of_ne o h ha
      (fun e => (Sum.elim l (fun _ => κ) e).out)) _ _
      (discSource_tubeColours_of_ne h Y ha)).trans ?_
    exact congrArg (_ ≫ ·) (congrArg (· ≫ _) (discAdjunct_stateVertex k (Y a.1) (φ a.1)))

open Classical in
omit [IsSpherical C] in
/-- **The insertion of a tube on a coloured graph with any colours.** -/
theorem tubeNet_mk [Fintype (SimpleClass C)] (X : E → C)
    (φ : ∀ a, discSource (leftDualColours Y a) ⟶ boundaryWord M o base.1 X a) :
    tubeNet o h Y k hf hg π r (extendedMk k M o base.1 (leftDualColours Y) X φ) =
      ∑ κ : SimpleClass C, r.1 κ ^ 2 • extendedMk k (tubeMap M base h) (tubeOrientation base o h)
        (tubeBase M base h).1 (leftDualColours (tubeColours f g Y)) (Sum.elim X fun _ => κ.out)
        (tubeVertices o h Y k hf hg π (Sum.elim X fun _ => κ.out) φ) := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  let _ : Fintype E := Fintype.ofFinite E
  suffices H : ∀ (n : ℕ) (X : E → C),
      (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X e = c.out).card = n →
      ∀ φ : ∀ a, discSource (leftDualColours Y a) ⟶ boundaryWord M o base.1 X a,
      tubeNet o h Y k hf hg π r (extendedMk k M o base.1 (leftDualColours Y) X φ) =
        ∑ κ : SimpleClass C, r.1 κ ^ 2 • extendedMk k (tubeMap M base h)
          (tubeOrientation base o h) (tubeBase M base h).1 (leftDualColours (tubeColours f g Y))
          (Sum.elim X fun _ => κ.out)
          (tubeVertices o h Y k hf hg π (Sum.elim X fun _ => κ.out) φ) from H _ X rfl φ
  clear φ X
  intro n
  induction n with
  | zero =>
    intro X hn φ
    have hall : ∀ e, ∃ c : SimpleClass C, X e = c.out := fun e => by_contra fun hc =>
      absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e, hc⟩)
        (by rw [Finset.card_eq_zero.1 hn]; exact Finset.notMem_empty e)
    choose c hc using hall
    obtain rfl : X = fun e => (c e).out := funext hc
    exact tubeNet_mk_out o h Y k hf hg π r c φ
  | succ n ih =>
    intro X hn φ
    obtain ⟨e₀, he⟩ := Finset.card_pos.1 ((Nat.succ_pos n).trans_eq hn.symm)
    obtain ⟨dec⟩ := nonempty_decomposition_out k (X e₀)
    let X' : Fin dec.n → E → C := fun x => Function.update X e₀ (dec.idx x).out
    let β : ∀ x e, X e ⟶ X' x e := fun x e =>
      if he : e = e₀ then eqToHom (congrArg X he) ≫ dec.π x ≫
        eqToHom (by rw [he]; simp [X'])
      else eqToHom (by simp [X', Function.update_of_ne he])
    let γ : ∀ x e, X' x e ⟶ X e := fun x e =>
      if he : e = e₀ then eqToHom (by rw [he]; simp [X']) ≫ dec.ι x ≫
        eqToHom (congrArg X he.symm)
      else eqToHom (by simp [X', Function.update_of_ne he])
    have hne : ∀ x, ∀ e, e ≠ e₀ → β x e ≫ γ x e = 𝟙 (X e) := fun x e he => by
      simp [β, γ, he]
    have hsum : ∑ x, β x e₀ ≫ γ x e₀ = 𝟙 (X e₀) := by
      simp [β, γ, dec.total]
    let φ' := fun x a => φ a ≫
      listMap (fun d => signedMap (o.1 d) (β x (M.edge d)) (γ x (M.edge d))) (walk M (base.1 a))
    have h1 : ∑ x, extendedMk k M o base.1 (leftDualColours Y) (X' x) (φ' x) =
        extendedMk k M o base.1 (leftDualColours Y) X φ :=
      sum_extendedMk_signedMap k o (leftDualColours Y) base.2 Finset.univ e₀ β γ
        (fun x _ => hne x) hsum φ
    have hcard : ∀ x,
        (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X' x e = c.out).card = n := fun x => by
      have e : (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X' x e = c.out) =
          (Finset.univ.filter fun e => ¬∃ c : SimpleClass C, X e = c.out).erase e₀ := by
        ext e
        by_cases h' : e = e₀
        · subst h'
          simp [X']
        · simp [X', h']
      rw [e, Finset.card_erase_of_mem he, hn, Nat.add_sub_cancel]
    rw [← h1, map_sum]
    simp only [fun x => ih (X' x) (hcard x) (φ' x)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [← Finset.smul_sum]
    refine congrArg (_ • ·) ?_
    refine (Finset.sum_congr rfl fun x _ => congrArg _ (funext fun a =>
      tubeVertices_comp_listMap o h Y k hf hg π X (X' x) κ.out (β x) (γ x) φ a)).trans ?_
    exact sum_extendedMk_signedMap (J := Fin dec.n) k (tubeOrientation base o h)
      (leftDualColours (tubeColours f g Y)) (tubeBase M base h).2 Finset.univ (Sum.inl e₀)
      (X := Sum.elim X fun _ => κ.out) (X' := fun x => Sum.elim (X' x) fun _ => κ.out)
      (fun x e => match e with
        | .inl e => β x e
        | .inr _ => 𝟙 κ.out)
      (fun x e => match e with
        | .inl e => γ x e
        | .inr _ => 𝟙 κ.out)
      (by
        rintro x - (e | e) he'
        · exact hne x e fun e' => he' (congrArg Sum.inl e')
        · exact Category.id_comp _)
      hsum (tubeVertices o h Y k hf hg π (Sum.elim X fun _ => κ.out) φ)

end ShortProofs.TuraevViroExtended
