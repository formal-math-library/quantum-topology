import Canon.Lemmas.StringNet.VertexMoveCells
import Canon.Lemmas.StringNet.Space
import Canon.Lemmas.CategoryTheory.DualityFunctor

/-!
# Erasing a vertex is compatible with the relations of string nets

The coloured graph dual to a map with a vertex of valency two erased, made from a coloured
graph dual to the old map by taking the two strands at the erased vertex as one strand, depends
on the old graph only through its class in the string-net space. This file proves this: the
new graph is additive and homogeneous in the colour of each vertex, and a family of morphisms
on the strands of the old graph that is moved from one end of the strands to the other gives a
family of morphisms on the strands of the new graph that is moved in the same way.

## Main results

* `StringNet.eraseVertexHom`: the morphisms on the strands of the new graph.
* `StringNet.mk_erasedVertexGraph_slide`: the class of the new graph does not change when a
  family of morphisms is moved along the strands of the old graph.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Hom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One morphism, or the tensor product of two morphisms, between the colours of
`StringNet.mergeColour`. -/
def mergeHom : ∀ (a : Bool) {A A' Z Z' : C}, (A ⟶ A') → (Z ⟶ Z') →
    (mergeColour a A Z ⟶ mergeColour a A' Z')
  | true, _, _, _, _, f, g => f ⊗ₘ g
  | false, _, _, _, _, f, _ => f

variable {E : Type t} {X Y : E → C} (g : ∀ e, X e ⟶ Y e)

/-- A family of morphisms commutes with the identifications of a colour with the colour of
`StringNet.mergeColour` for a single strand. -/
theorem comp_eqToHom_mergeHom_false {a : Bool} (ha : a = false) {e e₁ : E} (he : e₁ = e)
    (e₂ : E) (p : X e = mergeColour a (X e₁) (X e₂)) (q : Y e = mergeColour a (Y e₁) (Y e₂)) :
    g e ≫ eqToHom q = eqToHom p ≫ mergeHom a (g e₁) (g e₂) := by
  subst ha
  subst he
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A family of morphisms commutes with the identifications of a tensor product of two colours
with the colour of `StringNet.mergeColour` for two strands. -/
theorem comp_eqToHom_mergeHom_true {a : Bool} (ha : a = true) {e e₁ e' e₂ : E} (he : e₁ = e)
    (he' : e₂ = e') (p : X e ⊗ X e' = mergeColour a (X e₁) (X e₂))
    (q : Y e ⊗ Y e' = mergeColour a (Y e₁) (Y e₂)) :
    (g e ⊗ₘ g e') ≫ eqToHom q = eqToHom p ≫ mergeHom a (g e₁) (g e₂) := by
  subst ha
  subst he
  subst he'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Hom

section Signed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The morphism on a signed strand towards the source of a morphism commutes with the
identifications of equal signs and equal colours. -/
theorem toSource_comp_eqToHom {s s' : Bool} (hs : s = s') {A A' B B' : C} (f : A ⟶ B)
    (f' : A' ⟶ B') (hA : A = A') (hB : B = B') (hf : f ≫ eqToHom hB = eqToHom hA ≫ f')
    (p : signed s A = signed s' A') (q : mixed s A B = mixed s' A' B') :
    toSource s f ≫ eqToHom p = eqToHom q ≫ toSource s' f' := by
  subst hs
  subst hA
  subst hB
  obtain rfl : f = f' := by simpa using hf
  simp

/-- The morphism on a signed strand towards the target of a morphism commutes with the
identifications of equal signs and equal colours. -/
theorem toTarget_comp_eqToHom {s s' : Bool} (hs : s = s') {A A' B B' : C} (f : A ⟶ B)
    (f' : A' ⟶ B') (hA : A = A') (hB : B = B') (hf : f ≫ eqToHom hB = eqToHom hA ≫ f')
    (p : signed s B = signed s' B') (q : mixed s A B = mixed s' A' B') :
    toTarget s f ≫ eqToHom p = eqToHom q ≫ toTarget s' f' := by
  subst hs
  subst hA
  subst hB
  obtain rfl : f = f' := by simpa using hf
  simp

omit [RightRigidCategory C] in
/-- The regrouping of two legs commutes with a pair of morphisms on them. -/
@[reassoc]
theorem tensorHom_tensorHom_id_comp_whiskerLeft_rightUnitor {A A' B B' : C} (f : A ⟶ A')
    (g : B ⟶ B') :
    (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C))) ≫ A' ◁ (ρ_ B').hom = A ◁ (ρ_ B).hom ≫ (f ⊗ₘ g) := by
  rw [tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, rightUnitor_naturality, Category.comp_id, Category.id_comp]

/-- Two morphisms on positive strands towards their sources, taken as one morphism on the
positive strand of the tensor product of the colours. -/
theorem tensor_toSource_comp_eqToHom {s t : Bool} (hs : s = true) (ht : t = true)
    {A B A₂ B₂ W W' : C} (f : A ⟶ B) (f₂ : A₂ ⟶ B₂) (w : W ⟶ W')
    (p : signed s A ⊗ signed t A₂ = signed true W)
    (q : mixed s A B ⊗ mixed t A₂ B₂ = mixed true W W') :
    (toSource s f ⊗ₘ toSource t f₂) ≫ eqToHom p = eqToHom q ≫ toSource true w := by
  subst hs
  subst ht
  have hW : A ⊗ A₂ = W := p
  subst hW
  change (𝟙 A ⊗ₘ 𝟙 A₂) ≫ 𝟙 (A ⊗ A₂) = 𝟙 (A ⊗ A₂) ≫ 𝟙 (A ⊗ A₂)
  rw [id_tensorHom_id]

/-- Two morphisms on positive strands towards their targets, taken as one morphism on the
positive strand of the tensor product of the colours. -/
theorem tensor_toTarget_comp_eqToHom {s t : Bool} (hs : s = true) (ht : t = true)
    {A B A₂ B₂ W W' : C} (f : A ⟶ B) (f₂ : A₂ ⟶ B₂) (w : W ⟶ W') (hA : A ⊗ A₂ = W)
    (hB : B ⊗ B₂ = W') (hw : (f ⊗ₘ f₂) ≫ eqToHom hB = eqToHom hA ≫ w)
    (p : signed s B ⊗ signed t B₂ = signed true W')
    (q : mixed s A B ⊗ mixed t A₂ B₂ = mixed true W W') :
    (toTarget s f ⊗ₘ toTarget t f₂) ≫ eqToHom p = eqToHom q ≫ toTarget true w := by
  subst hs
  subst ht
  exact hw

/-- The identification of a product of duals with the dual of the product in the other order
is natural in both colours. -/
theorem tensorHom_rightAdjointMate_comp_rightDualTensorIso_inv {A B A₂ B₂ : C} (f : A ⟶ B)
    (f₂ : A₂ ⟶ B₂) :
    (fᘁ ⊗ₘ f₂ᘁ) ≫ (rightDualTensorIso A₂ A).inv =
      (rightDualTensorIso B₂ B).inv ≫ (f₂ ⊗ₘ f)ᘁ := by
  rw [tensorHom_def, Category.assoc, whiskerLeft_rightAdjointMate_comp_rightDualTensorIso_inv,
    reassoc_of% (rightAdjointMate_whiskerRight_comp_rightDualTensorIso_inv f B₂),
    ← comp_rightAdjointMate, ← tensorHom_def]

/-- Two morphisms on negative strands towards their sources, taken as one morphism on the
negative strand of the tensor product of the colours in the other order. -/
theorem tensor_toSource_comp_rightDualTensorIso_inv {s t : Bool} (hs : s = false)
    (ht : t = false) {A B A₂ B₂ W W' : C} (f : A ⟶ B) (f₂ : A₂ ⟶ B₂) (w : W ⟶ W')
    (hA : A₂ ⊗ A = W) (hB : B₂ ⊗ B = W') (hw : (f₂ ⊗ₘ f) ≫ eqToHom hB = eqToHom hA ≫ w)
    (p₁ : signed s A ⊗ signed t A₂ = (Aᘁ : C) ⊗ (A₂ᘁ : C))
    (p₂ : ((A₂ ⊗ A)ᘁ : C) = signed false W)
    (q₁ : mixed s A B ⊗ mixed t A₂ B₂ = (Bᘁ : C) ⊗ (B₂ᘁ : C))
    (q₂ : ((B₂ ⊗ B)ᘁ : C) = mixed false W W') :
    (toSource s f ⊗ₘ toSource t f₂) ≫ eqToHom p₁ ≫ (rightDualTensorIso A₂ A).inv ≫
        eqToHom p₂ =
      eqToHom q₁ ≫ (rightDualTensorIso B₂ B).inv ≫ eqToHom q₂ ≫ toSource false w := by
  subst hs
  subst ht
  subst hA
  subst hB
  obtain rfl : f₂ ⊗ₘ f = w := by simpa using hw
  change (fᘁ ⊗ₘ f₂ᘁ) ≫ 𝟙 _ ≫ (rightDualTensorIso A₂ A).inv ≫ 𝟙 _ =
    𝟙 _ ≫ (rightDualTensorIso B₂ B).inv ≫ 𝟙 _ ≫ (f₂ ⊗ₘ f)ᘁ
  rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.id_comp]
  exact tensorHom_rightAdjointMate_comp_rightDualTensorIso_inv f f₂

/-- Two morphisms on negative strands towards their targets, taken as one morphism on the
negative strand of the tensor product of the colours in the other order. -/
theorem tensor_toTarget_comp_rightDualTensorIso_inv {s t : Bool} (hs : s = false)
    (ht : t = false) {A B A₂ B₂ W W' : C} (f : A ⟶ B) (f₂ : A₂ ⟶ B₂) (w : W ⟶ W')
    (hB : B₂ ⊗ B = W')
    (p₁ : signed s B ⊗ signed t B₂ = (Bᘁ : C) ⊗ (B₂ᘁ : C))
    (p₂ : ((B₂ ⊗ B)ᘁ : C) = signed false W')
    (q₁ : mixed s A B ⊗ mixed t A₂ B₂ = (Bᘁ : C) ⊗ (B₂ᘁ : C))
    (q₂ : ((B₂ ⊗ B)ᘁ : C) = mixed false W W') :
    (toTarget s f ⊗ₘ toTarget t f₂) ≫ eqToHom p₁ ≫ (rightDualTensorIso B₂ B).inv ≫
        eqToHom p₂ =
      eqToHom q₁ ≫ (rightDualTensorIso B₂ B).inv ≫ eqToHom q₂ ≫ toTarget false w := by
  subst hs
  subst ht
  subst hB
  change (𝟙 (Bᘁ : C) ⊗ₘ 𝟙 (B₂ᘁ : C)) ≫ 𝟙 _ ≫ (rightDualTensorIso B₂ B).inv ≫ 𝟙 _ =
    𝟙 _ ≫ (rightDualTensorIso B₂ B).inv ≫ 𝟙 _ ≫ 𝟙 _
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]

end Signed

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}

variable (M ι d) in
/-- The morphisms on the strands of the graph dual to the map with a vertex erased that a
family of morphisms on the strands of a graph dual to the old map gives: on the strand across
the merged edge the tensor product of the two morphisms, on every other strand the morphism
itself. -/
noncomputable def eraseVertexHom (o' : Orientation M') {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (e : E') : eraseVertexColour M ι d o' X e ⟶ eraseVertexColour M ι d o' Y e :=
  mergeHom (isMerged M ι d (posDart M' o' e)) (g (M.edge (ι (posDart M' o' e))))
    (g (M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' e)))))

/-- The positive dart of the edge of a dart away from the merged edge is away from the merged
edge, and its edge in the old map is the edge of the dart. -/
theorem isMerged_posDart_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d) {x : D'}
    (hx : isMerged M ι d x = false) :
    isMerged M ι d (posDart M' o' (M'.edge x)) = false ∧
      M.edge (ι (posDart M' o' (M'.edge x))) = M.edge (ι x) := by
  have hx' : ¬ (ι x = M.flip d ∨ ι x = M.flip (M.rot d)) := fun h1 => by
    rw [(isMerged_eq_true_iff x).2 h1] at hx
    cases hx
  cases hb : o'.1 x with
  | true => rw [posDart_edge_of_pos M' o' hb]; exact ⟨hx, rfl⟩
  | false =>
    rw [posDart_edge_of_neg M' o' hb, isMerged_flip h,
      h.flip_apply x (fun h1 => hx' (Or.inl h1)) (fun h1 => hx' (Or.inr h1)), M.edge_flip_eq]
    exact ⟨hx, rfl⟩

/-- The positive dart of the merged edge, seen from its negative end: its edge in the old map
is the edge of the side after the negative end, and the edge of the side after it is the edge
of the negative end. -/
theorem isMerged_posDart_of_neg (h : M.IsVertexErasure M' ι d) {x : D'}
    (hx : isMerged M ι d x = true) (hb : o'.1 x = false) :
    isMerged M ι d (posDart M' o' (M'.edge x)) = true ∧
      M.edge (ι (posDart M' o' (M'.edge x))) = M.edge ((M.rot⁻¹ * M.flip) (ι x)) ∧
      M.edge ((M.rot⁻¹ * M.flip) (ι (posDart M' o' (M'.edge x)))) = M.edge (ι x) := by
  have hx' := (isMerged_eq_true_iff x).1 hx
  have h1 := h.faceStep_eq_flip x hx'
  have h2 := h.faceStep_eq_flip (M'.flip x) (h.flip_eq_or x hx')
  rw [M'.flip_flip] at h2
  rw [posDart_edge_of_neg M' o' hb, isMerged_flip h, h2, h1, M.edge_flip_eq, M.edge_flip_eq]
  exact ⟨hx, rfl, rfl⟩

variable {X Y : E → C} (g : ∀ e, X e ⟶ Y e)

omit [RightRigidCategory C] in
/-- On a strand away from the merged edge the morphism of the new graph is the morphism of the
old graph. -/
theorem comp_eqToHom_eraseVertexHom_of_isMerged_eq_false (h : M.IsVertexErasure M' ι d) {x : D'}
    (hx : isMerged M ι d x = false)
    (p : X (M.edge (ι x)) = eraseVertexColour M ι d o' X (M'.edge x))
    (q : Y (M.edge (ι x)) = eraseVertexColour M ι d o' Y (M'.edge x)) :
    g (M.edge (ι x)) ≫ eqToHom q = eqToHom p ≫ eraseVertexHom M ι d o' g (M'.edge x) :=
  comp_eqToHom_mergeHom_false g (isMerged_posDart_of_isMerged_eq_false h hx).1
    (isMerged_posDart_of_isMerged_eq_false h hx).2 _ p q

omit [RightRigidCategory C] in
/-- On the merged strand, seen from its positive end, the morphism of the new graph is the
tensor product of the two morphisms of the old graph. -/
theorem comp_eqToHom_eraseVertexHom_of_pos {x : D'} (hx : isMerged M ι d x = true)
    (hb : o'.1 x = true)
    (p : X (M.edge (ι x)) ⊗ X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) =
      eraseVertexColour M ι d o' X (M'.edge x))
    (q : Y (M.edge (ι x)) ⊗ Y (M.edge ((M.rot⁻¹ * M.flip) (ι x))) =
      eraseVertexColour M ι d o' Y (M'.edge x)) :
    (g (M.edge (ι x)) ⊗ₘ g (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) ≫ eqToHom q =
      eqToHom p ≫ eraseVertexHom M ι d o' g (M'.edge x) :=
  comp_eqToHom_mergeHom_true g
    ((congrArg (isMerged M ι d) (posDart_edge_of_pos M' o' hb)).trans hx)
    (congrArg (fun y => M.edge (ι y)) (posDart_edge_of_pos M' o' hb))
    (congrArg (fun y => M.edge ((M.rot⁻¹ * M.flip) (ι y))) (posDart_edge_of_pos M' o' hb)) p q

omit [RightRigidCategory C] in
/-- On the merged strand, seen from its negative end, the morphism of the new graph is the
tensor product of the two morphisms of the old graph in the other order. -/
theorem comp_eqToHom_eraseVertexHom_of_neg (h : M.IsVertexErasure M' ι d) {x : D'}
    (hx : isMerged M ι d x = true) (hb : o'.1 x = false)
    (p : X (M.edge ((M.rot⁻¹ * M.flip) (ι x))) ⊗ X (M.edge (ι x)) =
      eraseVertexColour M ι d o' X (M'.edge x))
    (q : Y (M.edge ((M.rot⁻¹ * M.flip) (ι x))) ⊗ Y (M.edge (ι x)) =
      eraseVertexColour M ι d o' Y (M'.edge x)) :
    (g (M.edge ((M.rot⁻¹ * M.flip) (ι x))) ⊗ₘ g (M.edge (ι x))) ≫ eqToHom q =
      eqToHom p ≫ eraseVertexHom M ι d o' g (M'.edge x) :=
  comp_eqToHom_mergeHom_true g (isMerged_posDart_of_neg h hx hb).1
    (isMerged_posDart_of_neg h hx hb).2.1 (isMerged_posDart_of_neg h hx hb).2.2 p q

variable (X Y) in
/-- The isomorphism of `StringNet.legIsoAux` for legs with the colours `X` at the positive ends
of the strands and the duals of the colours `Y` at the negative ends. -/
noncomputable def mixedLegIsoAux (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (x : D') :
    ∀ a b : Bool, isMerged M ι d x = a → o'.1 x = b →
      (listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (sides M a (ι x)) ≅
        mixed b (eraseVertexColour M ι d o' X (M'.edge x))
          (eraseVertexColour M ι d o' Y (M'.edge x)))
  | false, b, ha, hb =>
      ρ_ (mixed (o.1 (ι x)) (X (M.edge (ι x))) (Y (M.edge (ι x)))) ≪≫ eqToIso (by
        rw [eraseVertexColour_edge_of_isMerged_eq_false h X ha,
          eraseVertexColour_edge_of_isMerged_eq_false h Y ha, ← hb, ho])
  | true, true, ha, hb =>
      whiskerLeftIso (mixed (o.1 (ι x)) (X (M.edge (ι x))) (Y (M.edge (ι x))))
          (ρ_ (mixed (o.1 ((M.rot⁻¹ * M.flip) (ι x))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))
            (Y (M.edge ((M.rot⁻¹ * M.flip) (ι x)))))) ≪≫
        eqToIso (by
          rw [eraseVertexColour_edge_of_pos X ha hb, apply_faceStep_of_isMerged h ho ha,
            ← ho, hb]
          rfl)
  | true, false, ha, hb =>
      whiskerLeftIso (mixed (o.1 (ι x)) (X (M.edge (ι x))) (Y (M.edge (ι x))))
          (ρ_ (mixed (o.1 ((M.rot⁻¹ * M.flip) (ι x))) (X (M.edge ((M.rot⁻¹ * M.flip) (ι x))))
            (Y (M.edge ((M.rot⁻¹ * M.flip) (ι x)))))) ≪≫
        eqToIso (by
          rw [apply_faceStep_of_isMerged h ho ha, ← ho, hb]
          rfl) ≪≫
        (rightDualTensorIso (Y (M.edge ((M.rot⁻¹ * M.flip) (ι x)))) (Y (M.edge (ι x)))).symm ≪≫
        eqToIso (by rw [eraseVertexColour_edge_of_neg h Y ha hb]; rfl)

/-- The legs of the new graph are made of the legs of the old graph compatibly with the
morphisms on the strands towards their sources. -/
theorem listMap_toSource_comp_legIsoAux (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (x : D') (a b : Bool) (ha : isMerged M ι d x = a)
    (hb : o'.1 x = b) :
    listMap (fun y => toSource (o.1 y) (g (M.edge y))) (sides M a (ι x)) ≫
        (legIsoAux h ho X x a b ha hb).hom =
      (mixedLegIsoAux X Y h ho x a b ha hb).hom ≫
        toSource b (eraseVertexHom M ι d o' g (M'.edge x)) := by
  cases a with
  | false =>
    simp only [legIsoAux, mixedLegIsoAux, Iso.trans_hom, eqToIso.hom, sides, listMap_cons,
      listMap_nil]
    rw [tensorHom_id, rightUnitor_naturality_assoc, Category.assoc]
    congr 1
    exact toSource_comp_eqToHom ((ho x).symm.trans hb) _ _
      (eraseVertexColour_edge_of_isMerged_eq_false h X ha).symm
      (eraseVertexColour_edge_of_isMerged_eq_false h Y ha).symm
      (comp_eqToHom_eraseVertexHom_of_isMerged_eq_false g h ha _ _) _ _
  | true =>
    have hs : o.1 (ι x) = b := (ho x).symm.trans hb
    have ht : o.1 ((M.rot⁻¹ * M.flip) (ι x)) = b :=
      (apply_faceStep_of_isMerged h ho ha).trans hb
    cases b with
    | true =>
      simp only [legIsoAux, mixedLegIsoAux, Iso.trans_hom, eqToIso.hom, sides, listMap_cons,
        listMap_nil, whiskerLeftIso_hom]
      rw [tensorHom_tensorHom_id_comp_whiskerLeft_rightUnitor_assoc, Category.assoc]
      congr 1
      exact tensor_toSource_comp_eqToHom hs ht _ _ _ _ _
    | false =>
      simp only [legIsoAux, mixedLegIsoAux, Iso.trans_hom, eqToIso.hom, sides, listMap_cons,
        listMap_nil, whiskerLeftIso_hom, Iso.symm_hom]
      rw [tensorHom_tensorHom_id_comp_whiskerLeft_rightUnitor_assoc, Category.assoc,
        Category.assoc, Category.assoc]
      congr 1
      exact tensor_toSource_comp_rightDualTensorIso_inv hs ht _ _ _
        (eraseVertexColour_edge_of_neg h X ha hb).symm
        (eraseVertexColour_edge_of_neg h Y ha hb).symm
        (comp_eqToHom_eraseVertexHom_of_neg g h ha hb _ _) _ _ _ _

/-- The legs of the new graph are made of the legs of the old graph compatibly with the
morphisms on the strands towards their targets. -/
theorem listMap_toTarget_comp_legIsoAux (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (x : D') (a b : Bool) (ha : isMerged M ι d x = a)
    (hb : o'.1 x = b) :
    listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (sides M a (ι x)) ≫
        (legIsoAux h ho Y x a b ha hb).hom =
      (mixedLegIsoAux X Y h ho x a b ha hb).hom ≫
        toTarget b (eraseVertexHom M ι d o' g (M'.edge x)) := by
  cases a with
  | false =>
    simp only [legIsoAux, mixedLegIsoAux, Iso.trans_hom, eqToIso.hom, sides, listMap_cons,
      listMap_nil]
    rw [tensorHom_id, rightUnitor_naturality_assoc, Category.assoc]
    congr 1
    exact toTarget_comp_eqToHom ((ho x).symm.trans hb) _ _
      (eraseVertexColour_edge_of_isMerged_eq_false h X ha).symm
      (eraseVertexColour_edge_of_isMerged_eq_false h Y ha).symm
      (comp_eqToHom_eraseVertexHom_of_isMerged_eq_false g h ha _ _) _ _
  | true =>
    have hs : o.1 (ι x) = b := (ho x).symm.trans hb
    have ht : o.1 ((M.rot⁻¹ * M.flip) (ι x)) = b :=
      (apply_faceStep_of_isMerged h ho ha).trans hb
    cases b with
    | true =>
      simp only [legIsoAux, mixedLegIsoAux, Iso.trans_hom, eqToIso.hom, sides, listMap_cons,
        listMap_nil, whiskerLeftIso_hom]
      rw [tensorHom_tensorHom_id_comp_whiskerLeft_rightUnitor_assoc, Category.assoc]
      congr 1
      exact tensor_toTarget_comp_eqToHom hs ht _ _ _
        (eraseVertexColour_edge_of_pos X ha hb).symm (eraseVertexColour_edge_of_pos Y ha hb).symm
        (comp_eqToHom_eraseVertexHom_of_pos g ha hb _ _) _ _
    | false =>
      simp only [legIsoAux, mixedLegIsoAux, Iso.trans_hom, eqToIso.hom, sides, listMap_cons,
        listMap_nil, whiskerLeftIso_hom, Iso.symm_hom]
      rw [tensorHom_tensorHom_id_comp_whiskerLeft_rightUnitor_assoc, Category.assoc,
        Category.assoc, Category.assoc]
      congr 1
      exact tensor_toTarget_comp_rightDualTensorIso_inv hs ht _ _ _
        (eraseVertexColour_edge_of_neg h Y ha hb).symm _ _ _ _

variable {base : F → D} {base' : F' → D'}

variable (X Y) in
/-- The isomorphism of `StringNet.wordIso` for legs with the colours `X` at the positive ends of
the strands and the duals of the colours `Y` at the negative ends. -/
noncomputable def mixedWordIso (h : M.IsVertexErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f)) (f : F') :
    listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y)))
        (walk M (base (M.face (ι (base' f))))) ≅
      listObj (fun x => mixed (o'.1 x) (eraseVertexColour M ι d o' X (M'.edge x))
        (eraseVertexColour M ι d o' Y (M'.edge x))) (walk M' (base' f)) :=
  castIso _ ((congrArg (walk M) (hbase f)).trans (walk_eq_flatMap_sides h (base' f))) ≪≫
    blockIso (fun y => sides M (isMerged M ι d y) (ι y))
      (fun x => mixedLegIsoAux X Y h ho x (isMerged M ι d x) (o'.1 x) rfl rfl) (walk M' (base' f))

/-- The vertices of the new graph are made of the vertices of the old graph compatibly with the
morphisms on the strands towards their sources. -/
theorem listMap_toSource_comp_wordIso (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (f : F') :
    listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base (M.face (ι (base' f))))) ≫
        (wordIso h ho hbase X f).hom =
      (mixedWordIso X Y h ho hbase f).hom ≫
        listMap (fun x => toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f)) := by
  rw [wordIso, mixedWordIso, Iso.trans_hom, Iso.trans_hom, ← castIso_hom_listMap_assoc,
    Category.assoc, blockIso_hom, blockIso_hom]
  congr 1
  exact blockMap_naturality _ _ _ _ _
    (fun x => listMap_toSource_comp_legIsoAux g h ho x _ _ rfl rfl) _

/-- The vertices of the new graph are made of the vertices of the old graph compatibly with the
morphisms on the strands towards their targets. -/
theorem listMap_toTarget_comp_wordIso (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (f : F') :
    listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base (M.face (ι (base' f))))) ≫
        (wordIso h ho hbase Y f).hom =
      (mixedWordIso X Y h ho hbase f).hom ≫
        listMap (fun x => toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f)) := by
  rw [wordIso, mixedWordIso, Iso.trans_hom, Iso.trans_hom, ← castIso_hom_listMap_assoc,
    Category.assoc, blockIso_hom, blockIso_hom]
  congr 1
  exact blockMap_naturality _ _ _ _ _
    (fun x => listMap_toTarget_comp_legIsoAux g h ho x _ _ rfl rfl) _

end Slide

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The class of the graph with a vertex erased does not change when a family of morphisms is
moved along the strands of the old graph, from their sources to their targets. -/
theorem mk_erasedVertexGraph_slide (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    {X Y : E → C} (g : ∀ e, X e ⟶ Y e)
    (ψ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f))) :
    mk k M' o' base'
        (erasedVertexGraph C h ho hbase
          ⟨X, fun f => ψ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) _⟩).1
        (erasedVertexGraph C h ho hbase
          ⟨X, fun f => ψ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) _⟩).2 =
      mk k M' o' base'
        (erasedVertexGraph C h ho hbase
          ⟨Y, fun f => ψ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) _⟩).1
        (erasedVertexGraph C h ho hbase
          ⟨Y, fun f => ψ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) _⟩).2 := by
  have key := mk_slide (k := k) (M := M') (o := o') (base := base')
    (eraseVertexHom M ι d o' g)
    (fun f => ψ (M.face (ι (base' f))) ≫ (mixedWordIso X Y h ho hbase f).hom)
  have e1 : (fun f : F' => (ψ (M.face (ι (base' f))) ≫ (mixedWordIso X Y h ho hbase f).hom) ≫
        listMap (fun x => toSource (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f))) =
      fun f : F' => (ψ (M.face (ι (base' f))) ≫
        listMap (fun y => toSource (o.1 y) (g (M.edge y))) _) ≫ (wordIso h ho hbase X f).hom := by
    funext f
    rw [Category.assoc, Category.assoc, listMap_toSource_comp_wordIso]
  have e2 : (fun f : F' => (ψ (M.face (ι (base' f))) ≫ (mixedWordIso X Y h ho hbase f).hom) ≫
        listMap (fun x => toTarget (o'.1 x) (eraseVertexHom M ι d o' g (M'.edge x)))
          (walk M' (base' f))) =
      fun f : F' => (ψ (M.face (ι (base' f))) ≫
        listMap (fun y => toTarget (o.1 y) (g (M.edge y))) _) ≫ (wordIso h ho hbase Y f).hom := by
    funext f
    rw [Category.assoc, Category.assoc, listMap_toTarget_comp_wordIso]
  rw [e1, e2] at key
  exact key

/-- The class of the graph with a vertex erased is additive in the colour of each vertex of the
old graph. -/
theorem mk_erasedVertexGraph_add (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C)
    (ψ ψ₁ ψ₂ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F)
    (hf' : ∀ f', f' ≠ f → ψ₁ f' = ψ f' ∧ ψ₂ f' = ψ f') (hf : ψ f = ψ₁ f + ψ₂ f) :
    mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨X, ψ⟩).1
        (erasedVertexGraph C h ho hbase ⟨X, ψ⟩).2 =
      mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨X, ψ₁⟩).1
          (erasedVertexGraph C h ho hbase ⟨X, ψ₁⟩).2 +
        mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨X, ψ₂⟩).1
          (erasedVertexGraph C h ho hbase ⟨X, ψ₂⟩).2 := by
  obtain ⟨f₀, rfl⟩ := (firstSideFace h hbase').surjective f
  refine mk_add f₀ (fun f' hne => ?_) ?_
  · have hne' : firstSideFace h hbase' f' ≠ firstSideFace h hbase' f₀ :=
      fun hc => hne ((firstSideFace h hbase').injective hc)
    exact ⟨congrArg (· ≫ (wordIso h ho hbase X f').hom) (hf' _ hne').1,
      congrArg (· ≫ (wordIso h ho hbase X f').hom) (hf' _ hne').2⟩
  · exact (congrArg (· ≫ (wordIso h ho hbase X f₀).hom) hf).trans (Preadditive.add_comp ..)

/-- The class of the graph with a vertex erased is homogeneous in the colour of each vertex of
the old graph. -/
theorem mk_erasedVertexGraph_smul (h : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (hbase : ∀ f, base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) (X : E → C)
    (ψ ψ₁ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) (f : F) (c : k)
    (hf' : ∀ f', f' ≠ f → ψ₁ f' = ψ f') (hf : ψ f = c • ψ₁ f) :
    mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨X, ψ⟩).1
        (erasedVertexGraph C h ho hbase ⟨X, ψ⟩).2 =
      c • mk k M' o' base' (erasedVertexGraph C h ho hbase ⟨X, ψ₁⟩).1
          (erasedVertexGraph C h ho hbase ⟨X, ψ₁⟩).2 := by
  obtain ⟨f₀, rfl⟩ := (firstSideFace h hbase').surjective f
  refine mk_smul f₀ c (fun f' hne => ?_) ?_
  · have hne' : firstSideFace h hbase' f' ≠ firstSideFace h hbase' f₀ :=
      fun hc => hne ((firstSideFace h hbase').injective hc)
    exact congrArg (· ≫ (wordIso h ho hbase X f').hom) (hf' _ hne')
  · exact (congrArg (· ≫ (wordIso h ho hbase X f₀).hom) hf).trans (Linear.smul_comp ..)

end Space

end StringNet
