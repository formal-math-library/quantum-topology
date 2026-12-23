/-
The projections onto spins with the labels of their edges, and their products with loop operators.
-/
import Canon.Lemmas.StringNet.GappedBoundary.ColourUnit
import Canon.Lemmas.StringNet.GappedBoundary.Local

/-!
# Vertex projections and colourings

* `StringNet.SurfaceLattice.matchOperator`: the states whose spins at chosen vertices have the
  labels of their edges.
* `StringNet.SurfaceLattice.colourOperator_one`: the trivial colouring gives that projection.
* `StringNet.SurfaceLattice.colourOperator_mul_matchOperator`,
  `matchOperator_mul_colourOperator`: such a projection enlarges the set of vertices at which
  the loops of a colouring are inserted.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open BoundaryLattice (endEdgeOf leavesOf)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

namespace SurfaceLattice

variable [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [IsLocallyFinite k C] [IsLocallyFinite k M]
  {V W E : Type*} {L : SurfaceLattice V W E} {act : V → Prop} {actB : W → Prop}
  {s : L.Plaquette → C}

variable [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]

variable (k C M L)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [IsLocallyFinite k C] [IsLocallyFinite k M]
  [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
open Classical in
/-- Keeping one labelling and, at chosen vertices, the spins with its labels. -/
def matchTerm (act : V → Prop) (actB : W → Prop) (l : Labels C M (W := W) (E := E)) :
    Module.End k (L.Space k C M) :=
  L.siteMap k C M (fun e => relabel k (l.1 e) (l.1 e)) (fun w => relabel k (l.2 w) (l.2 w))
    (fun v => if act v then
      LinearMap.single k (fun t : Fin 3 → SimpleClass C =>
          bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out) (fun i => l.1 (L.leg v i)) ∘ₗ
        LinearMap.proj fun i => l.1 (L.leg v i) else 1)
    fun w => if actB w then
      LinearMap.single k (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out)
          (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w) ∘ₗ
        LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w) else 1

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [IsLocallyFinite k C] [IsLocallyFinite k M]
  [IsSemisimple C] [IsSemisimple M] in
/-- The states whose spins at chosen vertices have the labels of their edges. -/
def matchOperator (act : V → Prop) (actB : W → Prop) : Module.End k (L.Space k C M) :=
  ∑ l, L.matchTerm k C M act actB l

variable {k C M L}

omit [Field k] [IsAlgClosed k] in
/-- An isomorphism and its inverse cancel in a pair. -/
theorem pairComp_unit {D : Type u₂} [Category.{v₂} D] {X Y : D} (u : X ≅ Y) :
    pairComp (𝟙 Y ≫ u.inv, u.hom ≫ 𝟙 Y) (u.hom, u.inv) = (𝟙 Y, 𝟙 Y) := by
  simp [pairComp]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsLocallyFinite k C] [IsSemisimple C] [Fintype (SimpleClass C)] in
/-- The identity pairs give the identity on a vertex space. -/
theorem bulkSandwich_eq_id (b : Bool) {A B D : C} {p : (A ⟶ A) × (A ⟶ A)} {q : (B ⟶ B) × (B ⟶ B)}
    {r : (D ⟶ D) × (D ⟶ D)} (hp : p = (𝟙 A, 𝟙 A)) (hq : q = (𝟙 B, 𝟙 B)) (hr : r = (𝟙 D, 𝟙 D)) :
    bulkSandwich k b p q r = LinearMap.id := by
  subst hp hq hr
  exact bulkSandwich_id b A B D

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [ActionLinear k C M] [IsLocallyFinite k C] [IsLocallyFinite k M]
  [IsSemisimple C] [IsSemisimple M] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
omit [Preadditive C] [Linear k C] in
/-- The identity pairs give the identity on a boundary vertex space. -/
theorem boundarySandwich_eq_id (b : Bool) {A : C} {B D : M} {p : (A ⟶ A) × (A ⟶ A)}
    {q : (B ⟶ B) × (B ⟶ B)} {r : (D ⟶ D) × (D ⟶ D)} (hp : p = (𝟙 A, 𝟙 A)) (hq : q = (𝟙 B, 𝟙 B))
    (hr : r = (𝟙 D, 𝟙 D)) : boundarySandwich k b p q r = LinearMap.id := by
  subst hp hq hr
  exact boundarySandwich_id b A B D

/-- An isomorphism followed by its inverse has coefficient one. -/
theorem homScalar_leftComp_iso {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [IsLocallyFinite k D] [IsSemisimple D] {y : SimpleClass D} {Y : D} (u : Y ≅ y.out) :
    (homScalar k y y ∘ₗ Linear.leftComp k y.out u.inv) (u.hom ≫ 𝟙 y.out) = 1 := by
  rw [LinearMap.comp_apply, Linear.leftComp_apply, Category.comp_id, Iso.inv_hom_id, homScalar_id]

/-- An isomorphism preceded by its inverse has coefficient one. -/
theorem homScalar_rightComp_iso {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [IsLocallyFinite k D] [IsSemisimple D] {y : SimpleClass D} {Y : D} (u : Y ≅ y.out) :
    (homScalar k y y ∘ₗ Linear.rightComp k y.out u.hom) (𝟙 y.out ≫ u.inv) = 1 := by
  rw [LinearMap.comp_apply, Linear.rightComp_apply, Category.id_comp, Iso.inv_hom_id, homScalar_id]

/-- The resolution of a simple representative by itself. -/
abbrev outResolution {D : Type u₂} [Category.{v₂} D] [Preadditive D] (y : SimpleClass D) :
    Resolution y.out where
  index := Unit
  idx _ := y
  ι _ := 𝟙 _
  π _ := 𝟙 _
  total := by simp

/-- **The trivial colouring gives the projection.** -/
theorem colourOperator_one :
    (L.colourOperator k C M (fun _ => 𝟙_ C) act actB : Module.End k (L.Space k C M)) =
      L.matchOperator k C M act actB := by
  classical
  refine Finset.sum_congr rfl fun l _ => ?_
  have key := sumTerm_eq_resolved act actB ((L.colourFamily k C M fun _ => 𝟙_ C).at l)
    (fun e => outResolution (l.1 e)) (fun w => outResolution (l.2 w))
    (fun e => (bulkUnitAt rfl rfl (l.1 e).out).inv) (fun e => (bulkUnitAt rfl rfl (l.1 e).out).hom)
    (fun w => (bdryUnitAt rfl (l.2 w).out).inv) (fun w => (bdryUnitAt rfl (l.2 w).out).hom)
  have e₁ : (fun e => (bulkUnitAt rfl rfl (l.1 e).out).hom ≫ (bulkUnitAt rfl rfl (l.1 e).out).inv) =
      fun e => 𝟙 (((L.colourFamily k C M fun _ => 𝟙_ C).at l).obj e) :=
    funext fun e => Iso.hom_inv_id _
  have e₂ : (fun w => (bdryUnitAt rfl (l.2 w).out).hom ≫ (bdryUnitAt rfl (l.2 w).out).inv) =
      fun w => 𝟙 (((L.colourFamily k C M fun _ => 𝟙_ C).at l).bdryObj w) :=
    funext fun w => Iso.hom_inv_id _
  replace key := key.trans (congrArg₂ (resolved act actB _) e₁ e₂)
  refine key.symm.trans ?_
  unfold sumTerm
  refine (Fintype.sum_unique (fun i => _)).trans ((Fintype.sum_unique (fun j => _)).trans ?_)
  have hc : ∀ (b : Bool) (p q : k), p = 1 → q = 1 → (bif b then p else q) = 1 := fun b p q hp hq =>
    by cases b <;> assumption
  have hm : ∀ {p q : k}, p = 1 → q = 1 → p * q = 1 := fun hp hq => by rw [hp, hq, one_mul]
  unfold insertionTerm matchTerm
  congr 1
  · funext v
    unfold bulkFactor
    split_ifs with h
    · refine congrArg (LinearMap.single k _ _ ∘ₗ ·) ?_
      rw [← LinearMap.comp_assoc]
      refine (congrArg (· ∘ₗ _) ?_).trans (LinearMap.id_comp _)
      rw [show ((L.colourFamily k C M fun _ => 𝟙_ C).at l).bulk v = _ from
        bulkInsert_unitAt (L.split v) rfl rfl rfl rfl rfl rfl _ _ _ _ _ _]
      exact (bulkSandwich_comp _ _ _ _ _ _ _).trans
        (bulkSandwich_eq_id _ (pairComp_unit _) (pairComp_unit _) (pairComp_unit _))
    · simp only [Insertion.endWeight, colourFamily, and_self, dite_true]
      refine Eq.trans ?_ (one_smul k _)
      congr 1
      refine hm (hm (hc _ _ _ ?_ ?_) (hc _ _ _ ?_ ?_)) (hc _ _ _ ?_ ?_) <;>
        first
        | exact homScalar_leftComp_iso _
        | exact homScalar_rightComp_iso _
  · funext w
    unfold bdryFactor
    split_ifs with h
    · refine congrArg (LinearMap.single k _ _ ∘ₗ ·) ?_
      rw [← LinearMap.comp_assoc]
      refine (congrArg (· ∘ₗ _) ?_).trans (LinearMap.id_comp _)
      rw [show ((L.colourFamily k C M fun _ => 𝟙_ C).at l).bdry w = _ from
        boundaryInsert_unitAt (L.boundarySplit w) rfl rfl rfl rfl _ _ _ _ _]
      exact (boundarySandwich_comp _ _ _ _ _ _ _).trans
        (boundarySandwich_eq_id _ (pairComp_unit _) (pairComp_unit _) (pairComp_unit _))
    · simp only [Insertion.endWeight, colourFamily, and_self, dite_true]
      refine Eq.trans ?_ (one_smul k _)
      congr 1
      refine hm (hm (hc _ _ _ ?_ ?_) ?_) ?_ <;>
        first
        | exact homScalar_leftComp_iso _
        | exact homScalar_rightComp_iso _

section Enlarge

variable {act' : V → Prop} {actB' : W → Prop} {l l' : Labels C M (W := W) (E := E)}
  {ι : ∀ e, (l'.1 e).out ⟶ ((L.colourFamily k C M s).at l).obj e}
  {π : ∀ e, ((L.colourFamily k C M s).at l).obj e ⟶ (l'.1 e).out}
  {κ : ∀ w, (l'.2 w).out ⟶ ((L.colourFamily k C M s).at l).bdryObj w}
  {ρ : ∀ w, ((L.colourFamily k C M s).at l).bdryObj w ⟶ (l'.2 w).out}

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
open Classical in
/-- At a bulk vertex with trivial colours the factor of a term is the weight of the ends times
the identification, and the weight vanishes between different labels. -/
theorem bulkFactor_trivial {v : V} (h : act v)
    (hs : ∀ i, s (L.leftPlaquette (L.leg v i)) = 𝟙_ C ∧ s (L.rightPlaquette (L.leg v i)) = 𝟙_ C) :
    bulkFactor act ((L.colourFamily k C M s).at l) l' ι π v =
      (((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, 0)) *
        ((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, 1)) *
        ((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, 2))) •
      (LinearMap.single k (fun t : Fin 3 → SimpleClass C =>
          bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out) (fun i => l.1 (L.leg v i)) ∘ₗ
        LinearMap.proj fun i => l.1 (L.leg v i)) ∧
    ((fun i => l.1 (L.leg v i)) ≠ (fun i => l'.1 (L.leg v i)) →
      ((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, 0)) *
        ((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, 1)) *
        ((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, 2)) = 0) := by
  classical
  let u i := bulkUnitAt (hs i).1 (hs i).2 (l.1 (L.leg v i)).out
  let f i : (l'.1 (L.leg v i)).out ⟶ (l.1 (L.leg v i)).out := ι (L.leg v i) ≫ (u i).hom
  let g i : (l.1 (L.leg v i)).out ⟶ (l'.1 (L.leg v i)).out := (u i).inv ≫ π (L.leg v i)
  have hw : ∀ i, ((L.colourFamily k C M s).at l).endWeight l' ι π (.inl (v, i)) =
      bif (if i = 0 then !L.split v else L.split v) then homScalar k _ _ (g i)
        else homScalar k _ _ (f i) := fun i => by
    unfold Insertion.endWeight
    simp only [colourFamily, endEdgeOf, leavesOf, Sum.elim_inl]
    rw [dif_pos (hs i), dif_pos (hs i)]
    rfl
  have hb : bulkFactor act ((L.colourFamily k C M s).at l) l' ι π v =
      (LinearMap.single k (fun t : Fin 3 → SimpleClass C =>
          bulkSpin k (L.split v) (t 0).out (t 1).out (t 2).out) (fun i => l'.1 (L.leg v i)) ∘ₗ
        bulkSandwich k (L.split v) (f 0, g 0) (f 1, g 1) (f 2, g 2)) ∘ₗ
      LinearMap.proj fun i => l.1 (L.leg v i) := by
    rw [bulkFactor, if_pos h, show ((L.colourFamily k C M s).at l).bulk v = _ from
      bulkInsert_unitAt (L.split v) (hs 0).1 (hs 1).1 (hs 2).1 (hs 0).2 (hs 1).2 (hs 2).2
        _ _ _ _ _ _]
    simp only [LinearMap.comp_assoc]
    refine congrArg (LinearMap.single k _ _ ∘ₗ ·) ?_
    exact (LinearMap.comp_assoc _ _ _).symm.trans
      (congrArg (· ∘ₗ _) (bulkSandwich_comp _ _ _ _ _ _ _))
  have key := single_comp_bulkSandwich (k := k) (L.split v) (fun i => l.1 (L.leg v i))
    (fun i => l'.1 (L.leg v i)) f g
  rw [hw 0, hw 1, hw 2, hb, key.1]
  have e : ((bif (if (0 : Fin 3) = 0 then !L.split v else L.split v) then homScalar k _ _ (g 0)
        else homScalar k _ _ (f 0)) : k) =
      bif L.split v then homScalar k _ _ (f 0) else homScalar k _ _ (g 0) := by
    cases L.split v <;> rfl
  rw [e]
  exact ⟨LinearMap.smul_comp _ _ _, key.2⟩

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
open Classical in
/-- At a boundary vertex with trivial colours the factor of a term is the weight of the ends
times the identification, and the weight vanishes between different labels. -/
theorem bdryFactor_trivial {w : W} (h : actB w)
    (hl : s (L.leftPlaquette (L.boundaryLeg w)) = 𝟙_ C)
    (hr : s (L.rightPlaquette (L.boundaryLeg w)) = 𝟙_ C)
    (hB : s (L.sidePlaquette (L.next.symm w)) = 𝟙_ C) (hA : s (L.sidePlaquette w) = 𝟙_ C) :
    bdryFactor actB ((L.colourFamily k C M s).at l) l' ι π κ ρ w =
      (((L.colourFamily k C M s).at l).endWeight l' ι π (.inr w) *
        ((L.colourFamily k C M s).at l).bdryEndIn _ _ (κ (L.next.symm w)) *
        ((L.colourFamily k C M s).at l).bdryEndOut _ _ (ρ w)) •
      (LinearMap.single k (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out)
          (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w) ∘ₗ
        LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)) ∧
    ((l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w) ≠
        (l'.1 (L.boundaryLeg w), l'.2 (L.next.symm w), l'.2 w) →
      ((L.colourFamily k C M s).at l).endWeight l' ι π (.inr w) *
        ((L.colourFamily k C M s).at l).bdryEndIn _ _ (κ (L.next.symm w)) *
        ((L.colourFamily k C M s).at l).bdryEndOut _ _ (ρ w) = 0) := by
  classical
  let u := bulkUnitAt hl hr (l.1 (L.boundaryLeg w)).out
  let uB := bdryUnitAt hB (l.2 (L.next.symm w)).out
  let uA := bdryUnitAt hA (l.2 w).out
  have hb : bdryFactor actB ((L.colourFamily k C M s).at l) l' ι π κ ρ w =
      (LinearMap.single k (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin k (L.boundarySplit w) t.1.out t.2.1.out t.2.2.out)
          (l'.1 (L.boundaryLeg w), l'.2 (L.next.symm w), l'.2 w) ∘ₗ
        boundarySandwich k (L.boundarySplit w)
          (ι (L.boundaryLeg w) ≫ u.hom, u.inv ≫ π (L.boundaryLeg w))
          (κ (L.next.symm w) ≫ uB.hom, uB.inv ≫ ρ (L.next.symm w))
          (κ w ≫ uA.hom, uA.inv ≫ ρ w)) ∘ₗ
      LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w) := by
    rw [bdryFactor, if_pos h, show ((L.colourFamily k C M s).at l).bdry w = _ from
      boundaryInsert_unitAt (L.boundarySplit w) hl hr hB hA _ _ _ _ _]
    simp only [LinearMap.comp_assoc]
    refine congrArg (LinearMap.single k _ _ ∘ₗ ·) ?_
    exact (LinearMap.comp_assoc _ _ _).symm.trans
      (congrArg (· ∘ₗ _) (boundarySandwich_comp _ _ _ _ _ _ _))
  have key := single_comp_boundarySandwich (k := k) (L.boundarySplit w)
    (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)
    (l'.1 (L.boundaryLeg w), l'.2 (L.next.symm w), l'.2 w)
    (ι (L.boundaryLeg w) ≫ u.hom) (u.inv ≫ π (L.boundaryLeg w))
    (κ (L.next.symm w) ≫ uB.hom) (uB.inv ≫ ρ (L.next.symm w)) (κ w ≫ uA.hom) (uA.inv ≫ ρ w)
  have hw : ((L.colourFamily k C M s).at l).endWeight l' ι π (.inr w) *
        ((L.colourFamily k C M s).at l).bdryEndIn _ _ (κ (L.next.symm w)) *
        ((L.colourFamily k C M s).at l).bdryEndOut _ _ (ρ w) =
      (bif L.boundarySplit w then homScalar k _ _ (u.inv ≫ π (L.boundaryLeg w))
        else homScalar k _ _ (ι (L.boundaryLeg w) ≫ u.hom)) *
        homScalar k _ _ (κ (L.next.symm w) ≫ uB.hom) * homScalar k _ _ (uA.inv ≫ ρ w) := by
    unfold Insertion.endWeight
    simp only [colourFamily, endEdgeOf, leavesOf, Sum.elim_inr]
    rw [dif_pos ⟨hl, hr⟩, dif_pos ⟨hl, hr⟩, dif_pos hB, dif_pos hA]
    rfl
  rw [hw, hb, key.1]
  exact ⟨LinearMap.smul_comp _ _ _, key.2⟩

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
/-- A labelling projection after a term is the term with more vertices. -/
theorem matchTerm_mul_insertionTerm (hs : L.TrivialOutside act actB s) :
    L.matchTerm k C M act' actB' l' *
        insertionTerm act actB ((L.colourFamily k C M s).at l) l' ι π κ ρ =
      insertionTerm (fun v => act v ∨ act' v) (fun w => actB w ∨ actB' w)
        ((L.colourFamily k C M s).at l) l' ι π κ ρ := by
  classical
  unfold matchTerm insertionTerm
  rw [siteMap_mul]
  congr 1 <;> funext j <;> simp only [Pi.mul_apply, relabel_mul, if_true]
  · by_cases h : act j
    · simp only [bulkFactor, if_pos h, if_pos (Or.inl h : act j ∨ act' j)]
      split_ifs
      · refine LinearMap.ext fun x => ?_
        simp
      · rw [one_mul]
    · by_cases h' : act' j
      · obtain ⟨e, hz⟩ := bulkFactor_trivial (l := l) (l' := l') (ι := ι) (π := π)
          (act := fun v => act v ∨ act' v) (v := j) (Or.inr h') fun i =>
            ⟨hs _ (outside_leg h i).1, hs _ (outside_leg h i).2⟩
        rw [if_pos h', e, bulkFactor, if_neg h, mul_smul_comm, mul_one]
        rcases eq_or_ne (fun i => l.1 (L.leg j i)) (fun i => l'.1 (L.leg j i)) with he | he
        · rw [he]
        · rw [hz he, zero_smul, zero_smul]
      · simp [bulkFactor, h, h']
  · by_cases h : actB j
    · simp only [bdryFactor, if_pos h, if_pos (Or.inl h : actB j ∨ actB' j)]
      split_ifs
      · refine LinearMap.ext fun x => ?_
        simp
      · rw [one_mul]
    · by_cases h' : actB' j
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := outside_boundary (act := act) h
        obtain ⟨e, hz⟩ := bdryFactor_trivial (l := l) (l' := l') (ι := ι) (π := π) (κ := κ) (ρ := ρ)
          (actB := fun w => actB w ∨ actB' w) (w := j) (Or.inr h') (hs _ h₁) (hs _ h₂) (hs _ h₃)
          (hs _ h₄)
        rw [if_pos h', e, bdryFactor, if_neg h, mul_smul_comm, mul_one]
        rcases eq_or_ne (l.1 (L.boundaryLeg j), l.2 (L.next.symm j), l.2 j)
            (l'.1 (L.boundaryLeg j), l'.2 (L.next.symm j), l'.2 j) with he | he
        · rw [he]
        · rw [hz he, zero_smul, zero_smul]
      · simp [bdryFactor, h, h']

omit [IsSemisimple C] [IsSemisimple M] [Fintype E] [Fintype W] [DecidableEq E] [DecidableEq W]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
/-- A term after a labelling projection is the term with more vertices. -/
theorem insertionTerm_mul_matchTerm (hs : L.TrivialOutside act actB s) :
    insertionTerm act actB ((L.colourFamily k C M s).at l) l' ι π κ ρ *
        L.matchTerm k C M act' actB' l =
      insertionTerm (fun v => act v ∨ act' v) (fun w => actB w ∨ actB' w)
        ((L.colourFamily k C M s).at l) l' ι π κ ρ := by
  classical
  unfold matchTerm insertionTerm
  rw [siteMap_mul]
  congr 1 <;> funext j <;> simp only [Pi.mul_apply, relabel_mul, if_true]
  · by_cases h : act j
    · simp only [bulkFactor, if_pos h, if_pos (Or.inl h : act j ∨ act' j)]
      split_ifs
      · refine LinearMap.ext fun x => ?_
        simp
      · rw [mul_one]
    · by_cases h' : act' j
      · rw [if_pos h', (bulkFactor_trivial (act := fun v => act v ∨ act' v) (v := j) (Or.inr h')
          fun i => ⟨hs _ (outside_leg h i).1, hs _ (outside_leg h i).2⟩).1,
          bulkFactor, if_neg h, smul_mul_assoc, one_mul]
      · simp [bulkFactor, h, h']
  · by_cases h : actB j
    · simp only [bdryFactor, if_pos h, if_pos (Or.inl h : actB j ∨ actB' j)]
      split_ifs
      · refine LinearMap.ext fun x => ?_
        simp
      · rw [mul_one]
    · by_cases h' : actB' j
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := outside_boundary (act := act) h
        rw [if_pos h', (bdryFactor_trivial (actB := fun w => actB w ∨ actB' w) (w := j)
          (Or.inr h') (hs _ h₁) (hs _ h₂) (hs _ h₃) (hs _ h₄)).1,
          bdryFactor, if_neg h, smul_mul_assoc, one_mul]
      · simp [bdryFactor, h, h']

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
omit [IsSemisimple C] [IsSemisimple M] [Fintype W] [DecidableEq E] [DecidableEq W] in
/-- A projection at another labelling kills a term. -/
theorem matchTerm_mul_insertionTerm_of_ne {m : Labels C M (W := W) (E := E)} (hm : m ≠ l') :
    L.matchTerm k C M act' actB' m *
        insertionTerm act actB ((L.colourFamily k C M s).at l) l' ι π κ ρ = 0 := by
  unfold matchTerm insertionTerm
  rw [siteMap_mul]
  by_cases h : m.1 = l'.1
  · obtain ⟨w, hw⟩ := Function.ne_iff.1 fun h' : m.2 = l'.2 => hm (Prod.ext h h')
    refine siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := w) ?_
    simp [relabel_mul, Ne.symm hw]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    refine siteMap_eq_zero_of_edge _ _ _ _ (e := e) ?_
    simp [relabel_mul, Ne.symm he]

omit [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] in
omit [IsSemisimple C] [IsSemisimple M] [Fintype W] [DecidableEq E] [DecidableEq W] in
/-- A term kills a projection at another labelling. -/
theorem insertionTerm_mul_matchTerm_of_ne {m : Labels C M (W := W) (E := E)} (hm : m ≠ l) :
    insertionTerm act actB ((L.colourFamily k C M s).at l) l' ι π κ ρ *
        L.matchTerm k C M act' actB' m = 0 := by
  unfold matchTerm insertionTerm
  rw [siteMap_mul]
  by_cases h : m.1 = l.1
  · obtain ⟨w, hw⟩ := Function.ne_iff.1 fun h' : m.2 = l.2 => hm (Prod.ext h h')
    refine siteMap_eq_zero_of_boundaryEdge _ _ _ _ (w := w) ?_
    simp [relabel_mul, hw]
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    refine siteMap_eq_zero_of_edge _ _ _ _ (e := e) ?_
    simp [relabel_mul, he]

end Enlarge

/-- **A vertex projection after the loops of a colouring inserts them at more vertices.** -/
theorem matchOperator_mul_colourOperator {act' : V → Prop} {actB' : W → Prop}
    (hs : L.TrivialOutside act actB s) :
    L.matchOperator k C M act' actB' * L.colourOperator k C M s act actB =
      L.colourOperator k C M s (fun v => act v ∨ act' v) fun w => actB w ∨ actB' w := by
  simp only [colourOperator, resolved, sumTerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [matchOperator, Finset.sum_mul]
  refine (Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) fun m _ hm => ?_).trans
    (matchTerm_mul_insertionTerm hs)
  exact matchTerm_mul_insertionTerm_of_ne hm

/-- **The loops of a colouring after a vertex projection are inserted at more vertices.** -/
theorem colourOperator_mul_matchOperator {act' : V → Prop} {actB' : W → Prop}
    (hs : L.TrivialOutside act actB s) :
    L.colourOperator k C M s act actB * L.matchOperator k C M act' actB' =
      L.colourOperator k C M s (fun v => act v ∨ act' v) fun w => actB w ∨ actB' w := by
  simp only [colourOperator, resolved, sumTerm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [matchOperator, Finset.mul_sum, Finset.sum_eq_single l]
  · exact insertionTerm_mul_matchTerm hs
  · exact fun m _ hm => insertionTerm_mul_matchTerm_of_ne hm
  · exact fun h => absurd (Finset.mem_univ _) h

end SurfaceLattice

end StringNet
