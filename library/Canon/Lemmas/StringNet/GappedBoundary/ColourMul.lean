/-
The operators of two colourings multiply.
-/
import Canon.Lemmas.StringNet.GappedBoundary.ColourVertex

/-!
# The operators of two colourings multiply

* `StringNet.SurfaceLattice.TrivialOutside`: a colouring is trivial at the plaquettes of the
  vertices where nothing is inserted.
* `StringNet.SurfaceLattice.colourOperator_mul`: two operators of colourings are the operator of
  the tensor products of the colours.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open BoundaryLattice (endEdgeOf leavesOf)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- The tensor product of two colours equal to the unit object is a third one. -/
def trivialTensorIso {a b c : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (hc : c = 𝟙_ C) : a ⊗ b ≅ c :=
  eqToIso (by rw [ha, hb]) ≪≫ λ_ (𝟙_ C) ≪≫ eqToIso hc.symm

/-- A boundary label between two pairs of trivial loops loses them in either order. -/
theorem trivial_bdryCompIso {a a' a'' : C} (ha : a = 𝟙_ C) (ha' : a' = 𝟙_ C) (ha'' : a'' = 𝟙_ C)
    (m : M) :
    ((αₗ a a' m).inv ≫ (trivialTensorIso ha ha' ha'').hom ⊵ₗ m) ≫ (bdryUnitAt ha'' m).hom =
      (bdryUnitAt ha (a' ⊙ₗ m)).hom ≫ (bdryUnitAt ha' m).hom := by
  subst ha ha' ha''
  simp [trivialTensorIso, bdryUnitAt, leftUnitor_actionHom]

variable [RightRigidCategory C]

/-- Morphisms of the labels pass through the removal of trivial loops. -/
theorem bulkMap_bulkUnitAt {a b : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) {X Y : C} (f : X ⟶ Y) :
    bulkMap (𝟙 a) (𝟙 b) f ≫ (bulkUnitAt ha hb Y).hom = (bulkUnitAt ha hb X).hom ≫ f := by
  subst ha hb
  simp [bulkUnitAt, bulkUnit, bulkMap, tensorHom_def, ← whisker_exchange_assoc]

variable [PivotalCategoryB C]

omit [PivotalCategoryB C] in
/-- An edge between two pairs of trivial loops loses them in either order. -/
theorem trivial_compIso {a b a' b' a'' b'' : C} (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (ha' : a' = 𝟙_ C)
    (hb' : b' = 𝟙_ C) (ha'' : a'' = 𝟙_ C) (hb'' : b'' = 𝟙_ C) (X : C) :
    (bulkComp a a' b b' X).hom ≫ bulkMap (trivialTensorIso ha ha' ha'').hom
        (trivialTensorIso hb hb' hb'').inv (𝟙 X) ≫ (bulkUnitAt ha'' hb'' X).hom =
      (bulkUnitAt ha hb (bulkEdge a' b' X)).hom ≫ (bulkUnitAt ha' hb' X).hom := by
  subst ha hb ha' hb' ha'' hb''
  simpa [trivialTensorIso, bulkUnitAt] using bulkComp_bulkUnit X

section Scalar

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [IsLocallyFinite k C] {a b a' b' a'' b'' : C}

omit [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- The weights of two ends where an edge between trivial loops comes in multiply. -/
theorem homScalar_unitAt_in (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (ha' : a' = 𝟙_ C) (hb' : b' = 𝟙_ C)
    (ha'' : a'' = 𝟙_ C) (hb'' : b'' = 𝟙_ C) {x y z : SimpleClass C}
    (J : bulkEdge a b (bulkEdge a' b' x.out) ≅ bulkEdge a'' b'' x.out)
    (hJ : J.hom ≫ (bulkUnitAt ha'' hb'' x.out).hom =
      (bulkUnitAt ha hb (bulkEdge a' b' x.out)).hom ≫ (bulkUnitAt ha' hb' x.out).hom)
    (f : y.out ⟶ bulkEdge a b z.out) (g : z.out ⟶ bulkEdge a' b' x.out) :
    homScalar k y z (f ≫ (bulkUnitAt ha hb z.out).hom) *
        homScalar k z x (g ≫ (bulkUnitAt ha' hb' x.out).hom) =
      homScalar k y x ((f ≫ bulkMap (𝟙 a) (𝟙 b) g ≫ J.hom) ≫
        (bulkUnitAt ha'' hb'' x.out).hom) := by
  rw [← homScalar_comp]
  simp only [Category.assoc, hJ, reassoc_of% bulkMap_bulkUnitAt ha hb g]

omit [PivotalCategoryB C] [MonoidalPreadditive C] in
/-- The weights of two ends where an edge between trivial loops leaves multiply. -/
theorem homScalar_unitAt_out (ha : a = 𝟙_ C) (hb : b = 𝟙_ C) (ha' : a' = 𝟙_ C) (hb' : b' = 𝟙_ C)
    (ha'' : a'' = 𝟙_ C) (hb'' : b'' = 𝟙_ C) {x y z : SimpleClass C}
    (J : bulkEdge a b (bulkEdge a' b' x.out) ≅ bulkEdge a'' b'' x.out)
    (hJ : J.hom ≫ (bulkUnitAt ha'' hb'' x.out).hom =
      (bulkUnitAt ha hb (bulkEdge a' b' x.out)).hom ≫ (bulkUnitAt ha' hb' x.out).hom)
    (f : bulkEdge a b z.out ⟶ y.out) (g : bulkEdge a' b' x.out ⟶ z.out) :
    homScalar k z y ((bulkUnitAt ha hb z.out).inv ≫ f) *
        homScalar k x z ((bulkUnitAt ha' hb' x.out).inv ≫ g) =
      homScalar k x y ((bulkUnitAt ha'' hb'' x.out).inv ≫ (J.inv ≫ bulkMap (𝟙 a) (𝟙 b) g) ≫ f) := by
  have h : (bulkUnitAt ha'' hb'' x.out).inv ≫ J.inv =
      (bulkUnitAt ha' hb' x.out).inv ≫ (bulkUnitAt ha hb (bulkEdge a' b' x.out)).inv := by
    have := congrArg Iso.inv (show J ≪≫ bulkUnitAt ha'' hb'' x.out =
      bulkUnitAt ha hb _ ≪≫ bulkUnitAt ha' hb' x.out from Iso.ext hJ)
    simpa using this
  rw [mul_comm, ← homScalar_comp]
  congr 1
  have h2 : (bulkUnitAt ha hb (bulkEdge a' b' x.out)).inv ≫ bulkMap (𝟙 a) (𝟙 b) g =
      g ≫ (bulkUnitAt ha hb z.out).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, bulkMap_bulkUnitAt]
  simp only [Category.assoc, reassoc_of% h, reassoc_of% h2]

variable [Preadditive M] [Linear k M] [ActionLinear k C M] [IsLocallyFinite k M]

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [IsLocallyFinite k C] [ActionLinear k C M] in
/-- The weights of two ends where a boundary edge beside trivial loops comes in multiply. -/
theorem homScalar_bdryUnitAt_in (ha : a = 𝟙_ C) (ha' : a' = 𝟙_ C) (ha'' : a'' = 𝟙_ C)
    {x y z : SimpleClass M} (J : a ⊙ₗ a' ⊙ₗ x.out ≅ a'' ⊙ₗ x.out)
    (hJ : J.hom ≫ (bdryUnitAt ha'' x.out).hom =
      (bdryUnitAt ha (a' ⊙ₗ x.out)).hom ≫ (bdryUnitAt ha' x.out).hom)
    (f : y.out ⟶ a ⊙ₗ z.out) (g : z.out ⟶ a' ⊙ₗ x.out) :
    homScalar k y z (f ≫ (bdryUnitAt ha z.out).hom) *
        homScalar k z x (g ≫ (bdryUnitAt ha' x.out).hom) =
      homScalar k y x ((f ≫ a ⊴ₗ g ≫ J.hom) ≫ (bdryUnitAt ha'' x.out).hom) := by
  rw [← homScalar_comp]
  subst ha
  simp only [Category.assoc, hJ]
  simp [bdryUnitAt]

omit [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [IsLocallyFinite k C] [ActionLinear k C M] in
/-- The weights of two ends where a boundary edge beside trivial loops leaves multiply. -/
theorem homScalar_bdryUnitAt_out (ha : a = 𝟙_ C) (ha' : a' = 𝟙_ C) (ha'' : a'' = 𝟙_ C)
    {x y z : SimpleClass M} (J : a ⊙ₗ a' ⊙ₗ x.out ≅ a'' ⊙ₗ x.out)
    (hJ : J.hom ≫ (bdryUnitAt ha'' x.out).hom =
      (bdryUnitAt ha (a' ⊙ₗ x.out)).hom ≫ (bdryUnitAt ha' x.out).hom)
    (f : a ⊙ₗ z.out ⟶ y.out) (g : a' ⊙ₗ x.out ⟶ z.out) :
    homScalar k z y ((bdryUnitAt ha z.out).inv ≫ f) *
        homScalar k x z ((bdryUnitAt ha' x.out).inv ≫ g) =
      homScalar k x y ((bdryUnitAt ha'' x.out).inv ≫ (J.inv ≫ a ⊴ₗ g) ≫ f) := by
  have h : (bdryUnitAt ha'' x.out).inv ≫ J.inv =
      (bdryUnitAt ha' x.out).inv ≫ (bdryUnitAt ha (a' ⊙ₗ x.out)).inv := by
    have := congrArg Iso.inv (show J ≪≫ bdryUnitAt ha'' x.out =
      bdryUnitAt ha _ ≪≫ bdryUnitAt ha' x.out from Iso.ext hJ)
    simpa using this
  rw [mul_comm, ← homScalar_comp]
  congr 1
  simp only [Category.assoc, reassoc_of% h]
  subst ha
  simp [bdryUnitAt]

variable {X : C} {Y : C}

omit [PivotalCategoryB C] [IsAlgClosed k] [IsLocallyFinite k C] in
/-- Lifting a resolution to the edge between loops gives a resolution. -/
theorem sum_bulkMap_resolution [MonoidalLinear k C] (R : Resolution X) (J : bulkEdge a b X ≅ Y) :
    ∑ t, (J.inv ≫ bulkMap (𝟙 a) (𝟙 b) (R.π t)) ≫ bulkMap (𝟙 a) (𝟙 b) (R.ι t) ≫ J.hom = 𝟙 Y := by
  have : ∑ t, bulkMap (𝟙 a) (𝟙 b) (R.π t ≫ R.ι t) = 𝟙 (bulkEdge a b X) := by
    rw [← bulkMap_id, ← R.total]
    simp [bulkMap, tensorHom_def, whiskerLeft_sum, sum_whiskerRight]
  simp only [Category.assoc, ← Category.assoc (bulkMap _ _ _), bulkMap_comp, Category.comp_id,
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, this, Category.id_comp, Iso.inv_hom_id]

include k in
omit [RightRigidCategory C] [PivotalCategoryB C] [IsAlgClosed k] [MonoidalPreadditive C]
  [IsLocallyFinite k C] [IsLocallyFinite k M] in
/-- Lifting a resolution to the boundary edge beside a loop gives a resolution. -/
theorem sum_actionMap_resolution {Z Z' : M} (R : Resolution Z) (J : a ⊙ₗ Z ≅ Z') :
    ∑ t, (J.inv ≫ a ⊴ₗ R.π t) ≫ a ⊴ₗ R.ι t ≫ J.hom = 𝟙 Z' := by
  have : ∑ t, a ⊴ₗ (R.π t ≫ R.ι t) = 𝟙 (a ⊙ₗ Z) := by
    rw [← actionHomRight_id, ← R.total]
    exact (map_sum (AddMonoidHom.mk' (fun f : Z ⟶ Z => a ⊴ₗ f)
      fun f g => ActionLinear.actionHomRight_add (k := k) a f g) _ _).symm
  simp only [Category.assoc, ← Category.assoc (a ⊴ₗ _), ← actionHomRight_comp,
    ← Preadditive.comp_sum, ← Preadditive.sum_comp, this, Category.id_comp, Iso.inv_hom_id]

end Scalar

namespace SurfaceLattice

variable {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive M] [Linear k M] [ActionLinear k C M]
  [IsLocallyFinite k C] [IsLocallyFinite k M]
  {V W E : Type*} {L : SurfaceLattice V W E}

/-- The plaquettes at a vertex outside the chosen ones. -/
def Outside (L : SurfaceLattice V W E) (act : V → Prop) (actB : W → Prop) (p : L.Plaquette) :
    Prop :=
  (∃ v, ¬ act v ∧ L.OnPlaquette p v) ∨ ∃ w, ¬ actB w ∧ L.BoundaryOnPlaquette p w

/-- A colouring is trivial at the plaquettes of the vertices outside the chosen ones. -/
def TrivialOutside (L : SurfaceLattice V W E) (act : V → Prop) (actB : W → Prop)
    (s : L.Plaquette → C) : Prop :=
  ∀ p, L.Outside act actB p → s p = 𝟙_ C

variable {act : V → Prop} {actB : W → Prop}

omit [Category.{v} C] [MonoidalCategory C] in
/-- The plaquettes beside the edges at an outside bulk vertex are outside. -/
theorem outside_leg {v : V} (h : ¬ act v) (i : Fin 3) :
    L.Outside act actB (L.leftPlaquette (L.leg v i)) ∧
      L.Outside act actB (L.rightPlaquette (L.leg v i)) := by
  have on : ∀ p, L.rightPlaquette (L.leg v 1) = p ∨ L.rightPlaquette (L.leg v 0) = p ∨
      L.leftPlaquette (L.leg v 0) = p → L.Outside act actB p := fun p hp =>
    .inl ⟨v, h, (L.onPlaquette_iff p v).2 hp⟩
  match i with
  | 0 => exact ⟨on _ (.inr (.inr rfl)), on _ (.inr (.inl rfl))⟩
  | 1 => exact ⟨on _ (.inr (.inr (L.leftPlaquette_leg_one v).symm)), on _ (.inl rfl)⟩
  | 2 => exact ⟨on _ (.inl (L.rightPlaquette_leg_one v)),
      on _ (.inr (.inl (L.rightPlaquette_leg_two v).symm))⟩

/-- The plaquettes beside the edges at an outside boundary vertex are outside. -/
theorem outside_boundary {w : W} (h : ¬ actB w) :
    L.Outside act actB (L.leftPlaquette (L.boundaryLeg w)) ∧
      L.Outside act actB (L.rightPlaquette (L.boundaryLeg w)) ∧
        L.Outside act actB (L.sidePlaquette (L.next.symm w)) ∧
          L.Outside act actB (L.sidePlaquette w) := by
  have on : ∀ p, L.leftPlaquette (L.boundaryLeg w) = p ∨ L.rightPlaquette (L.boundaryLeg w) = p →
      L.Outside act actB p := fun p hp => .inr ⟨w, h, (L.boundaryOnPlaquette_iff p w).2 hp⟩
  refine ⟨on _ (.inl rfl), on _ (.inr rfl), on _ ?_, on _ ?_⟩ <;>
    cases hs : L.boundarySplit w <;>
    simp [L.leftPlaquette_boundaryLeg w, L.rightPlaquette_boundaryLeg w, hs]

variable [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
  {s t u : L.Plaquette → C}

/-- **Two operators of colourings are the operator of the tensor products of the colours.** -/
theorem colourOperator_mul (hs : L.TrivialOutside act actB s) (ht : L.TrivialOutside act actB t)
    (hu : L.TrivialOutside act actB u) (hφ : ∀ p, Nonempty (s p ⊗ t p ≅ u p)) :
    (L.colourOperator k C M s act actB : Module.End k (L.Space k C M)) *
        L.colourOperator k C M t act actB = L.colourOperator k C M u act actB := by
  classical
  let φ : ∀ p, s p ⊗ t p ≅ u p := fun p =>
    if h : L.Outside act actB p then trivialTensorIso (hs p h) (ht p h) (hu p h) else (hφ p).some
  have φout : ∀ p (h : L.Outside act actB p),
      φ p = trivialTensorIso (hs p h) (ht p h) (hu p h) := fun p h => dif_pos h
  let J (e : E) (X : C) := compColourIso φ (L.leftPlaquette e) (L.rightPlaquette e) X
  let J' (w : W) (m : M) := compBdryIso φ (L.sidePlaquette w) m
  have hJ : ∀ e (X : C) (h : L.Outside act actB (L.leftPlaquette e))
      (h' : L.Outside act actB (L.rightPlaquette e)),
      (J e X).hom ≫ (bulkUnitAt (hu _ h) (hu _ h') X).hom =
        (bulkUnitAt (hs _ h) (hs _ h') (bulkEdge (t _) (t _) X)).hom ≫
          (bulkUnitAt (ht _ h) (ht _ h') X).hom := fun e X h h' => by
    simp only [J, compColourIso, Iso.trans_hom, colourIso, φout _ h, φout _ h', Category.assoc]
    exact trivial_compIso _ _ _ _ _ _ X
  have hJ' : ∀ w (m : M) (h : L.Outside act actB (L.sidePlaquette w)),
      (J' w m).hom ≫ (bdryUnitAt (hu _ h) m).hom =
        (bdryUnitAt (hs _ h) (t _ ⊙ₗ m)).hom ≫ (bdryUnitAt (ht _ h) m).hom := fun w m h => by
    simp only [J', compBdryIso, Iso.trans_hom, Iso.symm_hom, φout _ h]
    exact trivial_bdryCompIso _ _ _ m
  rw [colourOperator, colourOperator, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine sum_resolved_mul_resolved (L.colourFamily k C M s) _ _
    (fun e y f => bulkMap (𝟙 _) (𝟙 _) f ≫ (J e (l.1 e).out).hom)
    (fun e y f => (J e (l.1 e).out).inv ≫ bulkMap (𝟙 _) (𝟙 _) f)
    (fun w y f => s (L.sidePlaquette w) ⊴ₗ f ≫ (J' w (l.2 w).out).hom)
    (fun w y f => (J' w (l.2 w).out).inv ≫ s (L.sidePlaquette w) ⊴ₗ f) ?_ ?_ ?_
  · exact fun e R => sum_bulkMap_resolution (k := k) R _
  · exact fun w R => sum_actionMap_resolution (k := k) R _
  · intro l' l'' ι π κ ρ ι' π' κ' ρ'
    refine insertionTerm_mul (fun v _ => ?_) (fun w _ => ?_) (fun v hv i => ?_) fun w hw => ?_
    · exact bulkInsert_compose φ (L.split v) (L.leftPlaquette_leg_one v).symm
        (L.rightPlaquette_leg_one v) (L.rightPlaquette_leg_two v) _ _ _ _ _ _
    · exact boundaryInsert_compose φ (L.boundarySplit w)
        (by cases h : L.boundarySplit w <;> simp [L.leftPlaquette_boundaryLeg w, h])
        (by cases h : L.boundarySplit w <;> simp [L.rightPlaquette_boundaryLeg w, h]) _ _ _ _ _ _
    · obtain ⟨h, h'⟩ := outside_leg (actB := actB) hv i
      unfold Insertion.endWeight
      cases leavesOf L.split L.boundarySplit (.inl (v, i))
      · simp only [cond_false, colourFamily, endEdgeOf, Sum.elim_inl]
        rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩, dif_pos ⟨hu _ h, hu _ h'⟩]
        exact homScalar_unitAt_in _ _ _ _ _ _ (J _ _) (hJ _ _ h h') _ _
      · simp only [cond_true, colourFamily, endEdgeOf, Sum.elim_inl]
        rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩, dif_pos ⟨hu _ h, hu _ h'⟩]
        exact homScalar_unitAt_out _ _ _ _ _ _ (J _ _) (hJ _ _ h h') _ _
    · obtain ⟨h, h', hB, hA⟩ := outside_boundary (act := act) hw
      refine ⟨?_, ?_, ?_⟩
      · unfold Insertion.endWeight
        cases leavesOf L.split L.boundarySplit (.inr w : V × Fin 3 ⊕ W)
        · simp only [cond_false, colourFamily, endEdgeOf, Sum.elim_inr]
          rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩, dif_pos ⟨hu _ h, hu _ h'⟩]
          exact homScalar_unitAt_in _ _ _ _ _ _ (J _ _) (hJ _ _ h h') _ _
        · simp only [cond_true, colourFamily, endEdgeOf, Sum.elim_inr]
          rw [dif_pos ⟨hs _ h, hs _ h'⟩, dif_pos ⟨ht _ h, ht _ h'⟩, dif_pos ⟨hu _ h, hu _ h'⟩]
          exact homScalar_unitAt_out _ _ _ _ _ _ (J _ _) (hJ _ _ h h') _ _
      · simp only [colourFamily]
        rw [dif_pos (hs _ hB), dif_pos (ht _ hB), dif_pos (hu _ hB)]
        exact homScalar_bdryUnitAt_in _ _ _ (J' _ _) (hJ' _ _ hB) _ _
      · simp only [colourFamily]
        rw [dif_pos (hs _ hA), dif_pos (ht _ hA), dif_pos (hu _ hA)]
        exact homScalar_bdryUnitAt_out _ _ _ (J' _ _) (hJ' _ _ hA) _ _

end SurfaceLattice

end StringNet
