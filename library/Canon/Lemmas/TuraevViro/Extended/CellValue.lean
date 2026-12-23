/-
The value of the graph dual to the boundary of a prism or tube.
-/
import Canon.Lemmas.StringNet.PassThread
import Canon.Lemmas.TuraevViro.Extended.CellGraph

/-!
# The value of the graph of a prism or tube

The graph dual to the boundary of a prism or tube over a 2-cell, without the vertex at the top,
denotes the vector at the bottom with loops around the corners of the 2-cell, which cross the leg of
a disc, followed by a morphism on every strand between two loops.

## Main definitions and results

* `TuraevViro.Cylinder.strandMap`: the morphism that a vertical 2-cell gives.
* `TuraevViro.Cylinder.denote_openDualGraph`: the value of the graph without the vertex at the top.
-/

universe w v u t

namespace TuraevViro.Cylinder

open CategoryTheory MonoidalCategory PivotalCategoryB StringDiagram Autonomous StringNet

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
  (o : StringNet.Orientation M) (X : E → C) (a : V → C) (X' : E → C)

/-- The product of the objects of a list of sides and one more object is the object of a row. -/
def wordEndIso (x : C) : ∀ l : List D,
    listObj (leg M o X) l ⊗ x ≅
      rowObj (endRow (colorObj C) (l.map (sideEnd M o X) ++ [(.inl x, true)]))
  | [] => λ_ x
  | d :: l => α_ _ _ _ ≪≫ (signedIso (X (M.edge d)) (o.1 d) ⊗ᵢ wordEndIso x l) ≪≫
      (rowAppend [signedEnd (colorObj C) (sideEnd M o X d)]
        (endRow (colorObj C) (l.map (sideEnd M o X) ++ [(.inl x, true)]))).symm

omit [RightRigidCategory C] in
private theorem eqToHom_rowAppend {X : C} {l m : List C} (h : l = m)
    (h' : rowObj (X :: l) = rowObj (X :: m)) (h'' : rowObj l = rowObj m) :
    eqToHom h' ≫ (rowAppend [X] m).hom = (rowAppend [X] l).hom ≫ X ◁ eqToHom h'' := by
  subst h
  simp

omit [RightRigidCategory C] in
private theorem cons_aux {S S₁ X B E R T R' : C} (u : S ⟶ S₁) (k : S₁ ⟶ R ⊗ E) (j : R ⟶ X ⊗ B)
    (m : S₁ ⟶ X ⊗ T) (n : T ⟶ B ⊗ E) (m' : S ⟶ X ⊗ R') (u' : R' ⟶ T)
    (hk : k ≫ j ▷ E = m ≫ X ◁ n ≫ (α_ X B E).inv) (hu : u ≫ m = m' ≫ X ◁ u') :
    (u ≫ k) ≫ j ▷ E = m' ≫ X ◁ (u' ≫ n) ≫ (α_ X B E).inv := by
  rw [Category.assoc, hk, reassoc_of% hu]
  simp

omit [RightRigidCategory C] in
private theorem word_nil_aux {x : C} {i : x ≅ 𝟙_ C ⊗ x} (hi : i = (λ_ x).symm) :
    𝟙 (𝟙_ C) ▷ x = (λ_ x).hom ≫ i.hom := by
  subst hi
  simp

omit [RightRigidCategory C] in
private theorem word_cons_aux {A A₁ W x R R' S S' : C} (σ : A ≅ A₁) (w : W ≅ R) (e : W ⊗ x ≅ R')
    (j : S ≅ A₁ ⊗ R) (j' : S' ≅ A₁ ⊗ R') (q : S' ⟶ S ⊗ x) (r : R' ⟶ R ⊗ x)
    (hq : q ≫ j.hom ▷ x = j'.hom ≫ A₁ ◁ r ≫ (α_ A₁ R x).inv) (ih : w.hom ▷ x = e.hom ≫ r) :
    ((σ ⊗ᵢ w) ≪≫ j.symm).hom ▷ x = (α_ A W x ≪≫ (σ ⊗ᵢ e) ≪≫ j'.symm).hom ≫ q := by
  have h := congrArg (fun t => A₁ ◁ t) ih
  simp only [MonoidalCategory.whiskerLeft_comp] at h
  rw [← cancel_mono (j.hom ▷ x)]
  simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Category.assoc, hq, Iso.inv_hom_id_assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, Category.comp_id, MonoidalCategory.tensorHom_def]
  rw [← reassoc_of% h]
  simp

omit [RightRigidCategory C] in
private theorem vertices_zero_aux {P x : C} {i : P ⊗ x ≅ P ⊗ x} (hi : i = Iso.refl _)
    {c e : P ⊗ x ⟶ 𝟙_ C} (hc : c = e) {w : P ⊗ x ⟶ P ⊗ x} (hw : w = 𝟙 _) :
    P ◁ (λ_ x).hom ≫ i.inv ≫ c = (P ◁ (λ_ x).hom ≫ w ≫ e) ≫ 𝟙 (𝟙_ C) := by
  subst hi hc hw
  simp

omit [RightRigidCategory C] in
private theorem vertices_succ_aux {P A A₁ W x RQ AQ B B₁ P' W' R' PQ' S₂ : C} (σ : A ≅ A₁)
    (w : W ⊗ x ≅ RQ) (j : AQ ≅ A₁ ⊗ RQ) (σ' : B ≅ B₁) (w' : W' ≅ R') (j' : PQ' ≅ P' ⊗ RQ)
    (m : S₂ ≅ B₁ ⊗ R') (T' : P ⊗ A₁ ⟶ B₁ ⊗ P') (R : PQ' ⟶ R') (p : P' ⊗ (W ⊗ x) ⟶ W')
    (ih : P' ◁ w.hom ≫ j'.inv ≫ R = p ≫ w'.hom) {i₀ : P ⊗ AQ ≅ P ⊗ AQ} (hi₀ : i₀ = Iso.refl _)
    {r₀ : P ⊗ AQ ≅ (P ⊗ A₁) ⊗ RQ} (hr₀ : r₀ = whiskerLeftIso P j ≪≫ (α_ P A₁ RQ).symm)
    {r₁ : B₁ ⊗ PQ' ≅ (B₁ ⊗ P') ⊗ RQ} (hr₁ : r₁ = whiskerLeftIso B₁ j' ≪≫ (α_ B₁ P' RQ).symm)
    {l₁ : B₁ ⊗ PQ' ≅ B₁ ⊗ PQ'} (hl₁ : l₁ = Iso.refl _) {m' : S₂ ≅ B₁ ⊗ R'} (hm' : m' = m) :
    P ◁ (α_ A W x ≪≫ (σ ⊗ᵢ w) ≪≫ j.symm).hom ≫ i₀.inv ≫
        ((r₀.hom ≫ T' ▷ RQ ≫ r₁.inv) ≫ (l₁.hom ≫ B₁ ◁ R ≫ m'.inv)) =
      (P ◁ (α_ A W x).hom ≫ (α_ P A (W ⊗ x)).inv ≫
        (P ◁ σ.hom ≫ T' ≫ σ'.inv ▷ P') ▷ (W ⊗ x) ≫ (α_ B P' (W ⊗ x)).hom ≫ B ◁ p) ≫
          ((σ' ⊗ᵢ w') ≪≫ m.symm).hom := by
  subst hi₀ hr₀ hr₁ hl₁ hm'
  have h₁ : B ◁ p ≫ (σ'.hom ⊗ₘ w'.hom) =
      σ'.hom ▷ (P' ⊗ (W ⊗ x)) ≫ B₁ ◁ (P' ◁ w.hom ≫ j'.inv ≫ R) := by
    rw [ih, tensorHom_def', ← whisker_exchange]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h₂ : (σ'.inv ▷ P') ▷ (W ⊗ x) ≫ (α_ B P' (W ⊗ x)).hom ≫ σ'.hom ▷ (P' ⊗ (W ⊗ x)) =
      (α_ B₁ P' (W ⊗ x)).hom := by
    rw [← associator_naturality_left, ← comp_whiskerRight_assoc, ← comp_whiskerRight]
    simp
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, tensorIso_hom, Category.id_comp, Category.assoc,
    comp_whiskerRight]
  rw [reassoc_of% h₁, reassoc_of% h₂, MonoidalCategory.tensorHom_def]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [whiskerLeft_inv_hom_assoc]
  have h₃ : T' ▷ (W ⊗ x) ≫ (α_ B₁ P' (W ⊗ x)).hom ≫ B₁ ◁ P' ◁ w.hom =
      (α_ P A₁ (W ⊗ x)).hom ≫ P ◁ A₁ ◁ w.hom ≫ (α_ P A₁ RQ).inv ≫ T' ▷ RQ ≫
        (α_ B₁ P' RQ).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc]
    simp
  rw [reassoc_of% h₃]
  simp

omit [RightRigidCategory C] in
private theorem open_none_aux {P Q W W' RQ R₁ R' S : C} (cl : 𝟙_ C ⟶ P ⊗ Q) (φ : 𝟙_ C ⟶ W)
    (w : W ≅ R₁) (e : W ⊗ Q ≅ RQ) (w' : W' ≅ R') (R : S ⟶ R') (p : P ⊗ (W ⊗ Q) ⟶ W')
    {l₀ : P ⊗ Q ≅ P ⊗ Q} (hl₀ : l₀ = Iso.refl _) {r₀ : Q ≅ 𝟙_ C ⊗ Q} (hr₀ : r₀ = (λ_ Q).symm)
    {r₁ : RQ ≅ R₁ ⊗ Q} (hr₁ : w.hom ▷ Q = e.hom ≫ r₁.hom) {l₁ l : S ≅ P ⊗ RQ} (hl₁ : l₁ = l)
    {n₀ : S ≅ 𝟙_ C ⊗ S} (hn₀ : n₀ = (λ_ S).symm) {n₁ : R' ≅ 𝟙_ C ⊗ R'} (hn₁ : n₁ = (λ_ R').symm)
    (hR : P ◁ e.hom ≫ l.inv ≫ R = p ≫ w'.hom) :
    cl ≫ (l₀.hom ≫ P ◁ (r₀.hom ≫ (φ ≫ w.hom) ▷ Q ≫ r₁.inv) ≫ l₁.inv) ≫ 𝟙 S ≫
        (n₀.hom ≫ 𝟙_ C ◁ R ≫ n₁.inv) =
      (cl ≫ P ◁ ((λ_ Q).inv ≫ φ ▷ Q) ≫ 𝟙 _ ≫ p) ≫ w'.hom := by
  subst hl₀ hr₀ hl₁ hn₀ hn₁
  simp [hr₁, ← hR]

omit [RightRigidCategory C] in
private theorem open_some_aux {P Q y W W' RQ PQ R₁ R' S₁ S₂ S₃ : C} (cl : 𝟙_ C ⟶ P ⊗ Q)
    (φ : 𝟙_ C ⟶ y ⊗ W) (w : W ≅ R₁) (e : W ⊗ Q ≅ RQ) (w' : W' ≅ R') (R : PQ ⟶ R')
    (p : P ⊗ (W ⊗ Q) ⟶ W') (b : P ⊗ y ⟶ y ⊗ P) (j : S₂ ≅ y ⊗ R₁) (k : S₁ ≅ y ⊗ RQ)
    (i : PQ ≅ P ⊗ RQ) (m : S₃ ≅ y ⊗ R') {l₀ : P ⊗ Q ≅ P ⊗ Q} (hl₀ : l₀ = Iso.refl _)
    {r₀ : Q ≅ 𝟙_ C ⊗ Q} (hr₀ : r₀ = (λ_ Q).symm) {r₁ : S₁ ≅ S₂ ⊗ Q} {r : RQ ≅ R₁ ⊗ Q}
    (hr₁ : r₁.hom ≫ j.hom ▷ Q = k.hom ≫ y ◁ r.hom ≫ (α_ y R₁ Q).inv)
    (hr : w.hom ▷ Q = e.hom ≫ r.hom) {l₁ : P ⊗ S₁ ≅ P ⊗ S₁} (hl₁ : l₁ = Iso.refl _)
    {c₀ : P ⊗ S₁ ≅ (P ⊗ y) ⊗ RQ} (hc₀ : c₀ = whiskerLeftIso P k ≪≫ (α_ P y RQ).symm)
    {c₁ : y ⊗ PQ ≅ (y ⊗ P) ⊗ RQ} (hc₁ : c₁ = whiskerLeftIso y i ≪≫ (α_ y P RQ).symm)
    {m₀ : y ⊗ PQ ≅ y ⊗ PQ} (hm₀ : m₀ = Iso.refl _) {m' : S₃ ≅ y ⊗ R'} (hm' : m' = m)
    (hR : P ◁ e.hom ≫ i.inv ≫ R = p ≫ w'.hom) :
    cl ≫ (l₀.hom ≫ P ◁ (r₀.hom ≫ (φ ≫ (whiskerLeftIso y w ≪≫ j.symm).hom) ▷ Q ≫ r₁.inv) ≫
        l₁.inv) ≫ (c₀.hom ≫ b ▷ RQ ≫ c₁.inv) ≫ (m₀.hom ≫ y ◁ R ≫ m'.inv) =
      (cl ≫ P ◁ ((λ_ Q).inv ≫ φ ▷ Q) ≫ (P ◁ (α_ y W Q).hom ≫ (α_ P y (W ⊗ Q)).inv ≫
        b ▷ (W ⊗ Q) ≫ (α_ y P (W ⊗ Q)).hom) ≫ y ◁ p) ≫ (whiskerLeftIso y w' ≪≫ m.symm).hom := by
  subst hl₀ hr₀ hl₁ hc₀ hc₁ hm₀ hm'
  have h₁ : (y ◁ w.hom ≫ j.inv) ▷ Q ≫ r₁.inv = (α_ y W Q).hom ≫ y ◁ e.hom ≫ k.inv := by
    rw [← cancel_mono (r₁.hom ≫ j.hom ▷ Q)]
    conv_rhs => rw [hr₁]
    have h := congrArg (fun t => y ◁ t) hr
    simp only [MonoidalCategory.whiskerLeft_comp] at h
    simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc, ← reassoc_of% h]
    simp
  have h₂ : y ◁ p ≫ y ◁ w'.hom = y ◁ P ◁ e.hom ≫ y ◁ i.inv ≫ y ◁ R := by
    simp only [← MonoidalCategory.whiskerLeft_comp, hR]
  have h₃ : b ▷ (W ⊗ Q) ≫ (α_ y P (W ⊗ Q)).hom ≫ y ◁ P ◁ e.hom =
      (α_ P y (W ⊗ Q)).hom ≫ P ◁ y ◁ e.hom ≫ (α_ P y RQ).inv ≫ b ▷ RQ ≫ (α_ y P RQ).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc]
    simp
  simp only [Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.id_comp, Category.assoc,
    comp_whiskerRight] at h₁ ⊢
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃]
  simp

variable [PivotalCategoryB C]

/-- The first end of a row with one more strand on the right, split off. -/
theorem rightObjIso_cons (z e : End C) (l : List (End C)) :
    (rightObjIso (K := crossingCoupons C) [e] (drawingRow (crossingCoupons C) (z :: l))).hom ≫
        (rowAppend [signedEnd (colorObj C) z] (endRow (colorObj C) l)).hom ▷
          signedEnd (colorObj C) e =
      (rowAppend [signedEnd (colorObj C) z] (endRow (colorObj C) (l ++ [e]))).hom ≫
        signedEnd (colorObj C) z ◁
          (rightObjIso (K := crossingCoupons C) [e] (drawingRow (crossingCoupons C) l)).hom ≫
            (α_ _ _ _).inv := by
  exact cons_aux _ _ _ _ _ _ _
    (rowAppend_cons_hom (signedEnd (colorObj C) z) (endRow (colorObj C) l)
      [signedEnd (colorObj C) e])
    (eqToHom_rowAppend (X := signedEnd (colorObj C) z)
      (List.map_append (f := signedEnd (colorObj C)) (l₁ := l) (l₂ := [e]))
      (congrArg (fun m => rowObj (signedEnd (colorObj C) z :: m)) List.map_append)
      (congrArg rowObj List.map_append))

/-- The product of the objects of the sides in front of one more strand. -/
theorem wordIso_whiskerRight (x : C) : ∀ l : List D,
    (wordIso M o X l).hom ▷ x = (wordEndIso M o X x l).hom ≫
      (rightObjIso (K := crossingCoupons C) [(.inl x, true)]
        (drawingRow (crossingCoupons C) (l.map (sideEnd M o X)))).hom
  | [] => word_nil_aux (Iso.ext (Category.id_comp _))
  | _ :: l => word_cons_aux _ _ _ _ _ _ _ (rightObjIso_cons _ _ _) (wordIso_whiskerRight x l)

/-- The value of the vertex inside the vertical 2-cell over the side `d`. -/
def verticalMap (d : D) (v : VertexSpace (verticalEnds M o X a X' d)) :
    (a (M.vert d))ᘁ ⊗ leg M o X d ⟶
      leg M o X' d ⊗ (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ :=
  (a (M.vert d))ᘁ ◁ (signedIso (X (M.edge d)) (o.1 d)).hom ≫
    (denote (crossingCoupons C)).map (verticalVertex M o X a X' d v) ≫
      (signedIso (X' (M.edge d)) (o.1 d)).inv ▷ (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ

/-- The morphism of the strand across the side `d` between the loops around its two ends that the
vector `v` at the vertex inside the vertical 2-cell gives. -/
def strandMap (d : D) (v : VertexSpace (verticalEnds M o X a X' d)) :
    ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶ leg M o X' d :=
  verticalMap M o X a X' d v ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ (α_ _ _ _).hom ≫
    leg M o X' d ◁ ε_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫ (ρ_ _).hom

/-- The vertices inside the vertical 2-cells denote a strand that passes the sides one after the
other. -/
theorem denote_verticalVertices (v : ∀ d, VertexSpace (verticalEnds M o X a X' d)) {x : C} :
    ∀ (n : ℕ) (d : D) (h : a (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] d)) = x),
      (a (M.vert d))ᘁ ◁ (wordEndIso M o X x (List.iterate (⇑(M.rot⁻¹ * M.flip)) d n)).hom ≫
        (rowAppend [(a (M.vert d))ᘁ] (endRow (colorObj C)
          ((List.iterate (⇑(M.rot⁻¹ * M.flip)) d n).map (sideEnd M o X) ++
            [(.inl x, true)]))).inv ≫
          (denote (crossingCoupons C)).map (verticalVertices M o X a X' v n d h) =
      passThread (P := fun d => (a (M.vert d))ᘁ) (⇑(M.rot⁻¹ * M.flip))
          (fun d => verticalMap M o X a X' d (v d)) n d
          (eqToHom (congrArg (fun z : C => (zᘁ : C) ⊗ x) h) ≫ ε_ x (xᘁ : C)) ≫
        (wordIso M o X' (List.iterate (⇑(M.rot⁻¹ * M.flip)) d n)).hom
  | 0, d, h => by
    subst h
    exact vertices_zero_aux rfl
      (denote_map_turn_false (K := crossingCoupons C) (.inl (a (M.vert d)))).2.2.2 rfl
  | n + 1, d, h => by
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (((denote (crossingCoupons C)).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (denote_map_rightStrands _ (verticalVertex M o X a X' d (v d)))
        (denote_map_leftStrands [sideEnd M o X' d]
          (verticalVertices M o X a X' v n ((M.rot⁻¹ * M.flip) d) h)))))).trans ?_
    exact vertices_succ_aux (signedIso (X (M.edge d)) (o.1 d))
      (wordEndIso M o X x _) _ (signedIso (X' (M.edge d)) (o.1 d)) (wordIso M o X' _) _ _
      ((denote (crossingCoupons C)).map (verticalVertex M o X a X' d (v d)))
      _ _ (denote_verticalVertices v n ((M.rot⁻¹ * M.flip) d) h) rfl
      (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _))

/-- The strand of a side passes its vertical 2-cell, with the strand across the vertical edges. -/
theorem bend_strandMap (d : D) (v : VertexSpace (verticalEnds M o X a X' d)) :
    (ρ_ _).inv ≫ (((a (M.vert d))ᘁ : C) ⊗ leg M o X d) ◁
        η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _ ≫ (α_ _ _ _).inv ≫
          strandMap M o X a X' d v ▷ _ = verticalMap M o X a X' d v :=
  bend_unbend _

/-- **The value of the graph dual to the boundary of a 3-cell**, without the vertex at the top. -/
theorem denote_openDualGraph (d : D) (v : ∀ d, VertexSpace (verticalEnds M o X a X' d)) :
    ∀ (y : Option (Center C)) (φ : 𝟙_ C ⟶ discWord y (listObj (leg M o X) (walk M d))),
    (denote (crossingCoupons C)).map (openDualGraph M o X a X' y d
        (φ ≫ (discWordIso M o X (walk M d) y).hom) v) =
      (discDressWord (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
          (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip))
          (fun d => η_ (a (M.vert ((M.rot⁻¹ * M.flip) d))) _)
          (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d) d
          (pivotalCoevaluation (a (M.vert d)))
          (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert d))
              (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d))) ≫
            ε_ (a (M.vert d)) ((a (M.vert d))ᘁ)) y φ ≫
        discMap y (listMap (fun d => strandMap M o X a X' d (v d)) (walk M d))) ≫
      (discWordIso M o X' (walk M d) y).hom := by
  have hv := denote_verticalVertices M o X a X' v _ d
    (congrArg (fun d => a (M.vert d)) (Function.iterate_minimalPeriod (x := d)))
  have hc := (denote_map_turn_false (K := crossingCoupons C) (.inl (a (M.vert d)))).1
  have hl : ∀ {l : List (End C)} (φ : VertexSpace l),
      (denote (crossingCoupons C)).map ((leftStrands [(.inl (a (M.vert d)), false)]).map
        ((rightStrands [(.inl (a (M.vert d)), true)]).map
          (vertexLayer (crossingCoupons C) l φ))) = _ := fun φ =>
    (denote_map_leftStrands [(.inl (a (M.vert d)), false)] _).trans
      (congrArg (fun t => _ ≫ _ ◁ t ≫ _)
        ((denote_map_rightStrands [(.inl (a (M.vert d)), true)] _).trans
          (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_vertexLayer _ φ))))
  rintro (_ | y) φ
  · refine Eq.trans ?_ (congrArg (· ≫ _) (discDressWord_comp_listMap _ _ _ _
      (fun d => bend_strandMap M o X a X' d (v d)) _ _ _ _ none φ)).symm
    refine (((denote (crossingCoupons C)).map_comp _ _).trans (congrArg₂ (· ≫ ·) hc
      (((denote (crossingCoupons C)).map_comp _ _).trans (congrArg₂ (· ≫ ·) (hl _)
        (((denote (crossingCoupons C)).map_comp _ _).trans (congrArg₂ (· ≫ ·)
          ((denote (crossingCoupons C)).map_id _) (denote_map_leftStrands [] _))))))).trans ?_
    exact open_none_aux _ φ (wordIso M o X _) (wordEndIso M o X _ _) (wordIso M o X' _) _ _
      (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) (wordIso_whiskerRight M o X _ _)
      (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
      hv
  · refine Eq.trans ?_ (congrArg (· ≫ _) (discDressWord_comp_listMap _ _ _ _
      (fun d => bend_strandMap M o X a X' d (v d)) _ _ _ _ (some y) φ)).symm
    have hx := (denote_map_rightStrands (K := crossingCoupons C)
      ((walk M d).map (sideEnd M o X) ++ [(.inl (a (M.vert d)), true)])
        (crossLeft C y (a (M.vert d)) false)).trans
          (congrArg (fun t => _ ≫ t ▷ _ ≫ _) (denote_map_crossLeft y (a (M.vert d)) false))
    have hy := denote_map_leftStrands (K := crossingCoupons C) [(.inr y, true)]
      (verticalVertices M o X a X' v _ d
        (congrArg (fun d => a (M.vert d)) (Function.iterate_minimalPeriod (x := d))))
    refine (((denote (crossingCoupons C)).map_comp _ _).trans (congrArg₂ (· ≫ ·) hc
      (((denote (crossingCoupons C)).map_comp _ _).trans (congrArg₂ (· ≫ ·) (hl _)
        (((denote (crossingCoupons C)).map_comp _ _).trans (congrArg₂ (· ≫ ·) hx hy)))))).trans ?_
    exact open_some_aux _ φ (wordIso M o X _) (wordEndIso M o X _ _) (wordIso M o X' _)
      _ _ _ _ _ _ _
      (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
      (rightObjIso_cons (.inr y, true) (.inl (a (M.vert d)), true) _)
      (wordIso_whiskerRight M o X _ _)
      (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _))
      (Iso.ext (Category.id_comp _)) (Iso.ext (Category.id_comp _)) hv

end Value

end TuraevViro.Cylinder
