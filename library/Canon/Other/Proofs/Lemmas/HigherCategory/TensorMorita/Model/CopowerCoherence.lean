import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CopowerIso

/-!
# Coherence of the comparisons of copowers

The comparisons of copowers are natural and satisfy the pentagon, the hexagon and the triangle:
both sides of each law agree on the universal families.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

/-- Evaluation of the flipped bifunctor on a pair of morphisms. -/
theorem bimap_flip {C D E : Type*} [Category C] [Category D] [Category E] (Φ : C ⥤ D ⥤ E)
    {X X' : C} (f : X ⟶ X') {Y Y' : D} (g : Y ⟶ Y') : bimap Φ.flip g f = bimap Φ f g :=
  ((Φ.map f).naturality g)

/-- Composites of members of two spanning families span. -/
theorem IsSpanningFamily.comp {C : Type u} [Category.{v} C] [Preadditive C]
    {I J : Type*} {X Y Z : C}
    {j : I → (X ⟶ Y)} (hj : IsSpanningFamily j) {l : J → (Y ⟶ Z)} (hl : IsSpanningFamily l) :
    IsSpanningFamily fun i : I × J ↦ j i.1 ≫ l i.2 := by
  obtain ⟨n, i, p, hp⟩ := hj
  obtain ⟨m, i', q, hq⟩ := hl
  refine ⟨n * m, fun s ↦ (i (finProdFinEquiv.symm s).1, i' (finProdFinEquiv.symm s).2),
    fun s ↦ q (finProdFinEquiv.symm s).2 ≫ p (finProdFinEquiv.symm s).1, ?_⟩
  rw [finProdFinEquiv.symm.sum_comp fun t : Fin n × Fin m ↦
    (q t.2 ≫ p t.1) ≫ j (i t.1) ≫ l (i' t.2), Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hq
  calc ∑ s, (q t ≫ p s) ≫ j (i s) ≫ l (i' t) = q t ≫ (∑ s, p s ≫ j (i s)) ≫ l (i' t) := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = q t ≫ l (i' t) := by rw [hp, Category.id_comp]

namespace UnitVect

open Copower

variable {k : Type w} [Field k]

/-- The tensor product of two morphisms, on products of elements. -/
@[reassoc (attr := simp)]
theorem pair_bimap_curriedTensor {V W V' W' : (code k).Obj} (v : Elem V) (w : Elem W) (f : V ⟶ V')
    (g : W ⟶ W') : pair v w ≫ bimap (curriedTensor (code k).Obj) f g = pair (v ≫ f) (w ≫ g) := by
  change pair v w ≫ f ▷ W ≫ V' ◁ g = _
  rw [← tensorHom_def, pair_tensorHom]

/-- Associativity of the tensor product as copower is the associator. -/
theorem assocIso_tensorCopower (V W X : (code k).Obj) :
    (assocIso tensorCopower tensorCopower tensorCopower V W X).hom = (α_ V W X).hom := by
  refine tensorCopower.hom_ext₂ fun v w ↦ ?_
  rw [ι_assocIso_hom]
  refine hom_ext fun x ↦ ?_
  change x ≫ leftElem W X w ≫ leftElem V (W ⊗ X) v =
    x ≫ leftElem (V ⊗ W) X (pair v w) ≫ (α_ V W X).hom
  rw [comp_leftElem_assoc, comp_leftElem, comp_leftElem_assoc, pair_associator]

/-- The unit comparison of the tensor product as copower is the left unitor. -/
theorem unitIso_tensorCopower (X : (code k).Obj) :
    (tensorCopower.unitIso X).hom = (λ_ X).hom := by
  refine tensorCopower.hom_ext_unit ?_
  rw [ι_unitIso_hom]
  refine hom_ext fun x ↦ ?_
  change x ≫ 𝟙 X = x ≫ leftElem (𝟙_ (code k).Obj) X (𝟙 _) ≫ (λ_ X).hom
  rw [comp_leftElem_assoc, pair_leftUnitor, Category.comp_id]

/-- The element of the tensor square of the unit. -/
theorem tensorCopower_ι_one :
    tensorCopower.ι (𝟙_ (code k).Obj) (𝟙_ _) (𝟙 _) = pair (𝟙 (𝟙_ (code k).Obj)) (𝟙 _) :=
  (Category.id_comp _).symm.trans (comp_leftElem _ _)

namespace Copower

variable {C : Type w} [Category.{w} C] [Abelian C] [Linear k C] (c d e f : Copower k C)

/-- Associativity of copowers is natural. -/
theorem assocIso_naturality {V V' W W' : (code k).Obj} (a : V ⟶ V') (b : W ⟶ W') {X X' : C}
    (g : X ⟶ X') :
    bimap c.act (bimap (curriedTensor (code k).Obj) a b) g ≫ (assocIso c d e V' W' X').hom =
      (assocIso c d e V W X).hom ≫ bimap d.act a (bimap e.act b g) :=
  c.hom_ext₂ fun v w ↦ by
    simp only [ι_bimap_assoc, pair_bimap_curriedTensor, curriedTensor_obj_obj, ι_assocIso_hom,
      ι_assocIso_hom_assoc, ι_bimap]

/-- Reversed associativity of copowers is natural. -/
theorem revAssocIso_naturality {V V' W W' : (code k).Obj} (a : V ⟶ V') (b : W ⟶ W') {X X' : C}
    (g : X ⟶ X') :
    bimap d.act b (bimap e.act a g) ≫ (revAssocIso c d e V' W' X').hom =
      (revAssocIso c d e V W X).hom ≫ bimap c.act (bimap (curriedTensor (code k).Obj) a b) g :=
  d.hom_ext fun w ↦ e.hom_ext fun v ↦ by
    simp only [ι_bimap_assoc, ι_revAssocIso_hom, ι_revAssocIso_hom_assoc, ι_bimap,
      pair_bimap_curriedTensor, curriedTensor_obj_obj]

/-- Commutation of copowers is natural. -/
theorem commIso_naturality {V V' W W' : (code k).Obj} (a : V ⟶ V') (b : W ⟶ W') {X X' : C}
    (g : X ⟶ X') :
    bimap d.act b (bimap e.act a g) ≫ (commIso c d e f V' W' X').hom =
      (commIso c d e f V W X).hom ≫ bimap c.act a (bimap f.act b g) :=
  d.hom_ext fun w ↦ e.hom_ext fun v ↦ by
    simp only [ι_bimap_assoc, ι_commIso_hom, ι_commIso_hom_assoc, ι_bimap]

/-- Comparison of copowers is natural. -/
theorem compareIso_naturality {V V' : (code k).Obj} (a : V ⟶ V') {X X' : C} (g : X ⟶ X') :
    bimap c.act a g ≫ (compareIso c d V' X').hom =
      (compareIso c d V X).hom ≫ bimap d.act a g :=
  c.hom_ext fun v ↦ by
    simp only [ι_bimap_assoc, ι_compareIso_hom, ι_compareIso_hom_assoc, ι_bimap]

/-- The unit comparison is natural. -/
theorem unitIso_naturality {X X' : C} (g : X ⟶ X') :
    bimap c.act (𝟙 (𝟙_ (code k).Obj)) g ≫ (c.unitIso X').hom = (c.unitIso X).hom ≫ g :=
  c.hom_ext_unit (by
    simp only [ι_bimap_assoc, Category.comp_id, ι_unitIso_hom, ι_unitIso_hom_assoc])

/-- Comparisons back and forth cancel. -/
theorem compareIso_hom_compareIso_hom (V : (code k).Obj) (X : C) :
    (compareIso c d V X).hom ≫ (compareIso d c V X).hom = 𝟙 _ :=
  c.hom_ext fun v ↦ by simp

/-- The pentagon for three spaces and an object. -/
theorem pentagon_assoc (T U V : (code k).Obj) (X : C) {a : (T ⊗ U) ⊗ V ⟶ T ⊗ (U ⊗ V)}
    (ha : a = (α_ T U V).hom) :
    bimap c.act a (𝟙 X) ≫
        (assocIso c c c T (U ⊗ V) X).hom ≫ bimap c.act (𝟙 T) (assocIso c c c U V X).hom =
      (assocIso c c c (T ⊗ U) V X).hom ≫ (assocIso c c c T U (c.obj V X)).hom := by
  subst ha
  refine c.hom_ext fun u ↦ ?_
  obtain ⟨t, rfl⟩ := (bijective_pair (T ⊗ U) V).2 u
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, Preadditive.add_comp, ha, hb]
  | tmul s v =>
    obtain ⟨r, rfl⟩ := (bijective_pair T U).2 s
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, Preadditive.add_comp, ha, hb]
    | tmul t u =>
      rw [pair_eq, pair_eq]
      simp

/-- The pentagon for two spaces, an object and a space. -/
theorem pentagon_comm_left (T U O : (code k).Obj) (X : C) :
    bimap d.act.flip (assocIso c c c T U X).hom (𝟙 O) ≫ (commIso c d c d T O (c.obj U X)).hom ≫
        bimap c.act (𝟙 T) (commIso c d c d U O X).hom =
      (commIso c d c d (T ⊗ U) O X).hom ≫ (assocIso c c c T U (d.obj O X)).hom := by
  rw [bimap_flip]
  refine d.hom_ext fun o ↦ c.hom_ext₂ fun t u ↦ ?_
  simp

/-- The pentagon for a space, an object and two spaces. -/
theorem pentagon_comm_right (T V O : (code k).Obj) (X : C) :
    bimap d.act.flip (commIso c d c d T V X).hom (𝟙 O) ≫ (commIso c d c d T O (d.obj V X)).hom ≫
        bimap c.act (𝟙 T) (revAssocIso d d d V O X).hom =
      (revAssocIso d d d V O (c.obj T X)).hom ≫ (commIso c d c d T (V ⊗ O) X).hom := by
  rw [bimap_flip]
  refine d.hom_ext fun o ↦ d.hom_ext fun v ↦ c.hom_ext fun t ↦ ?_
  simp

/-- The pentagon for an object and three spaces. -/
theorem pentagon_rev (U V O : (code k).Obj) (X : C) {a : (U ⊗ V) ⊗ O ⟶ U ⊗ (V ⊗ O)}
    (ha : a = (α_ U V O).hom) :
    bimap d.act.flip (revAssocIso d d d U V X).hom (𝟙 O) ≫ (revAssocIso d d d (U ⊗ V) O X).hom ≫
        bimap d.act.flip (𝟙 X) a =
      (revAssocIso d d d V O (d.obj U X)).hom ≫ (revAssocIso d d d U (V ⊗ O) X).hom := by
  subst ha
  rw [bimap_flip, bimap_flip]
  refine d.hom_ext fun o ↦ d.hom_ext fun v ↦ d.hom_ext fun u ↦ ?_
  simp

/-- The hexagon for two spaces and an object. -/
theorem hexagon_left (T U : (code k).Obj) (X : C) :
    (assocIso c c c T U X).hom ≫ (compareIso c d T (c.obj U X)).hom ≫
        (commIso c d c d U T X).hom =
      bimap c.act (β_ T U).hom (𝟙 X) ≫ (assocIso c c c U T X).hom ≫
        bimap c.act (𝟙 U) (compareIso c d T X).hom := by
  refine c.hom_ext₂ fun t u ↦ ?_
  simp

/-- The hexagon for a space, an object and a space. -/
theorem hexagon_middle (T V : (code k).Obj) (X : C) :
    (commIso c d c d T V X).hom ≫ (compareIso c d T (d.obj V X)).hom ≫
        (revAssocIso d d d V T X).hom =
      bimap d.act.flip (compareIso c d T X).hom (𝟙 V) ≫ (revAssocIso d d d T V X).hom ≫
        bimap d.act.flip (𝟙 X) (β_ T V).hom := by
  rw [bimap_flip, bimap_flip]
  refine d.hom_ext fun v ↦ c.hom_ext fun t ↦ ?_
  simp

/-- The hexagon for an object and two spaces. -/
theorem hexagon_right (U V : (code k).Obj) (X : C) :
    (revAssocIso d d d U V X).hom ≫ (compareIso d c (U ⊗ V) X).hom ≫
        (assocIso c c c U V X).hom =
      bimap d.act.flip (compareIso d c U X).hom (𝟙 V) ≫ (commIso c d c d U V X).hom ≫
        bimap c.act (𝟙 U) (compareIso d c V X).hom := by
  rw [bimap_flip]
  refine d.hom_ext fun v ↦ d.hom_ext fun u ↦ ?_
  simp

/-- The triangle for a space and an object. -/
theorem triangle_assoc (T : (code k).Obj) (X : C) {a : 𝟙_ (code k).Obj ⊗ T ⟶ T}
    (ha : a = (λ_ T).hom) :
    (assocIso c c c (𝟙_ (code k).Obj) T X).hom ≫ (c.unitIso (c.obj T X)).hom =
      bimap c.act a (𝟙 X) := by
  subst ha
  refine c.hom_ext₂ fun r t ↦ ?_
  obtain ⟨a, rfl⟩ := bijective_smul_id.2 r
  simp [Linear.smul_comp]

/-- The triangle for an object and a space. -/
theorem triangle_comm (U : (code k).Obj) (X : C) :
    (commIso c d c d (𝟙_ (code k).Obj) U X).hom ≫ (c.unitIso (d.obj U X)).hom =
      bimap d.act.flip (c.unitIso X).hom (𝟙 U) := by
  rw [bimap_flip]
  refine d.hom_ext fun u ↦ c.hom_ext_unit ?_
  simp

/-- Associativity of copowers on the identity of the unit. -/
theorem unit_assocIso (X : C) {a : 𝟙_ (code k).Obj ⟶ 𝟙_ (code k).Obj ⊗ 𝟙_ (code k).Obj}
    (ha : a = pair (𝟙 _) (𝟙 _)) :
    c.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ bimap c.act a (𝟙 X) ≫ (assocIso c d e _ _ X).hom =
      d.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ bimap d.act (𝟙 _) (e.ι (𝟙_ (code k).Obj) X (𝟙 _)) := by
  subst ha
  simp

/-- Reversed associativity of copowers on the identity of the unit. -/
theorem unit_revAssocIso (X : C) {a : 𝟙_ (code k).Obj ⟶ 𝟙_ (code k).Obj ⊗ 𝟙_ (code k).Obj}
    (ha : a = pair (𝟙 _) (𝟙 _)) :
    d.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ bimap d.act.flip (e.ι (𝟙_ (code k).Obj) X (𝟙 _)) (𝟙 _) ≫
        (revAssocIso c d e _ _ X).hom =
      c.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ bimap c.act.flip (𝟙 X) a := by
  subst ha
  rw [bimap_flip, bimap_flip]
  simp

/-- Commutation of copowers on the identity of the unit. -/
theorem unit_commIso (X : C) :
    d.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ bimap d.act.flip (e.ι (𝟙_ (code k).Obj) X (𝟙 _)) (𝟙 _) ≫
        (commIso c d e f _ _ X).hom =
      c.ι (𝟙_ (code k).Obj) X (𝟙 _) ≫ bimap c.act (𝟙 _) (f.ι (𝟙_ (code k).Obj) X (𝟙 _)) := by
  rw [bimap_flip]
  simp

end Copower

end UnitVect

end Canon

end
