/-
Properties of the change of orientation and of first sides of string nets.
-/
import Canon.Lemmas.StringNet.RebaseTrans
import Canon.StringNet.ReorientRebase

/-!
# The change of orientation and of first sides

The isomorphism `StringNet.reorientRebase` between the string-net spaces for two orientations of
the edges and two choices of first sides of the faces does nothing when the choices are the
same, changes of the orientation commute with changes of the first sides, and a change back
undoes a change.

## Main results

* `StringNet.reorient_self`, `StringNet.reorientRebase_self`.
* `StringNet.rebase_reorient`: the two changes commute.
* `StringNet.reorient_reorient`, `StringNet.reorientRebase_reorientRebase`: changes compose.
* `StringNet.reorientRebase_symm_apply`: the change back is the inverse.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Signs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The colour of a strand whose sign is changed by one step, with flag `t''`, as the colour of
the strand whose sign is changed by two steps, with flags `t` and `t'`: the same colour unless
both steps change the sign, and then the colour against its double dual. -/
def reverseTwiceIso : ∀ (t t' t'' : Bool), t'' = (t == t') → ∀ Z : C,
    (cond t'' Z (Zᘁ : C) ≅ cond t' (cond t Z (Zᘁ : C)) ((cond t Z (Zᘁ : C))ᘁ : C))
  | true, true, true, _, Z => Iso.refl Z
  | true, false, false, _, Z => Iso.refl (Zᘁ : C)
  | false, true, false, _, Z => Iso.refl (Zᘁ : C)
  | false, false, true, _, Z => PivotalCategoryB.pivotalIso Z
  | true, true, false, h, _ => absurd h (by decide)
  | true, false, true, h, _ => absurd h (by decide)
  | false, true, true, h, _ => absurd h (by decide)
  | false, false, false, h, _ => absurd h (by decide)

/-- Changing the sign of a strand in two steps is changing it in one step. -/
theorem reverseLeg_trans : ∀ (b b' b'' t t' t'' : Bool) (h : (b == b') = t)
    (h' : (b' == b'') = t') (h'' : (b == b'') = t'') (ht : t'' = (t == t')) (Z : C),
    (reverseLeg b b' t h Z).hom ≫ (reverseLeg b' b'' t' h' (cond t Z (Zᘁ : C))).hom =
      (reverseLeg b b'' t'' h'' Z).hom ≫ signedHom b'' (reverseTwiceIso t t' t'' ht Z) := by
  intro b b' b'' t t' t'' h h' h'' ht Z
  subst h h' h''
  cases b <;> cases b' <;> cases b''
  · change 𝟙 (Zᘁ : C) ≫ 𝟙 (Zᘁ : C) = 𝟙 (Zᘁ : C) ≫ (𝟙 Z)ᘁ
    rw [rightAdjointMate_id]
  · rfl
  · change 𝟙 (Zᘁ : C) ≫ (PivotalCategoryB.pivotalIso (Zᘁ : C)).hom =
      𝟙 (Zᘁ : C) ≫ ((PivotalCategoryB.pivotalIso Z).inv)ᘁ
    rw [Category.id_comp, Category.id_comp,
      ← Category.comp_id (PivotalCategoryB.pivotalIso (Zᘁ : C)).hom, ← rightAdjointMate_id,
      ← (PivotalCategoryB.pivotalIso Z).inv_hom_id, comp_rightAdjointMate, ← Category.assoc,
      PivotalCategoryB.pivotalIso_rightDual_hom_comp, Category.id_comp]
  · rfl
  · change (PivotalCategoryB.pivotalIso Z).hom ≫ 𝟙 ((Zᘁ : C)ᘁ : C) =
      (PivotalCategoryB.pivotalIso Z).hom ≫ (𝟙 (Zᘁ : C))ᘁ
    rw [rightAdjointMate_id]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change 𝟙 Z ≫ (PivotalCategoryB.pivotalIso Z).hom =
      (PivotalCategoryB.pivotalIso Z).hom ≫ (𝟙 (Zᘁ : C))ᘁ
    rw [rightAdjointMate_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rfl

end Signs

section Orientation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base : F → D}

omit [Preadditive C] in
/-- A leg read again with the same sign. -/
theorem reverseLeg_self : ∀ (b t : Bool) (h : (b == b) = t) (Z : C)
    (e : Z = cond t Z (Zᘁ : C)), signedHom b (eqToIso e) = (reverseLeg b b t h Z).hom
  | true, true, _, _, _ => rfl
  | false, true, _, Z, _ => by
    change (𝟙 Z)ᘁ = 𝟙 (Zᘁ : C)
    rw [rightAdjointMate_id]
  | true, false, h, _, _ => absurd h (by decide)
  | false, false, h, _, _ => absurd h (by decide)

/-- Reading a graph for the same orientation of the edges does not change it. -/
theorem reorient_self (x : space k C M o base) : reorient k M o o base x = x := by
  have key : (reorient k (C := C) M o o base).toLinearMap = LinearMap.id := by
    refine hom_ext fun X ψ => ?_
    rw [LinearEquiv.coe_coe, reorient_mk, LinearMap.id_apply]
    have hX : ∀ e, X e = reverseColour M o o X e := fun e => by
      obtain ⟨d, rfl⟩ := M.edge_surjective e
      rw [reverseColour, ← beq_eq_agree, beq_self_eq_true]
      rfl
    rw [mk_comp_signedHom o base (fun e => eqToIso (hX e)) ψ]
    congr 1
    funext f
    congr 2
    funext d
    exact (reverseLeg_self (o.1 d) (agree M o o (M.edge d)) (beq_eq_agree M o o d)
      (X (M.edge d)) (hX (M.edge d))).symm
  exact LinearMap.congr_fun key x

/-- Reading a graph for a second orientation and then for a third is reading it for the third
directly. -/
theorem reorient_reorient (o' o'' : Orientation M) (x : space k C M o base) :
    reorient k M o' o'' base (reorient k M o o' base x) = reorient k M o o'' base x := by
  have hag : ∀ e, agree M o o'' e = (agree M o o' e == agree M o' o'' e) := fun e => by
    obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [← beq_eq_agree, ← beq_eq_agree, ← beq_eq_agree]
    cases o.1 d <;> cases o'.1 d <;> cases o''.1 d <;> rfl
  refine LinearMap.congr_fun
    (f := (reorient k (C := C) M o' o'' base).toLinearMap ∘ₗ (reorient k M o o' base).toLinearMap)
    (g := (reorient k (C := C) M o o'' base).toLinearMap) (hom_ext fun X ψ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, reorient_mk]
  rw [mk_comp_signedHom (X := reverseColour M o o'' X) o'' base (fun e => reverseTwiceIso
    (agree M o o' e) (agree M o' o'' e) (agree M o o'' e) (hag e) (X e))]
  congr 1
  funext f
  rw [Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
  congr 2
  funext d
  exact reverseLeg_trans (o.1 d) (o'.1 d) (o''.1 d) _ _ _ (beq_eq_agree M o o' d)
    (beq_eq_agree M o' o'' d) (beq_eq_agree M o o'' d) (hag (M.edge d)) (X (M.edge d))

end Orientation

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  {base base' : F → D}

/-- Changing neither the orientation nor the first sides does nothing. -/
theorem reorientRebase_self (h : ∀ f, M.face (base f) = M.face (base f))
    (x : space k C M o base) : reorientRebase k o o h x = x := by
  rw [reorientRebase, LinearEquiv.trans_apply, reorient_self, rebase_self]

/-- Turning the vertices commutes with reading a graph for another orientation. -/
theorem rebase_reorient (h : ∀ f, M.face (base f) = M.face (base' f))
    (x : space k C M o base) :
    rebase k o' h (reorient k M o o' base x) = reorient k M o o' base' (rebase k o h x) := by
  refine LinearMap.congr_fun
    (f := (rebase k o' h).toLinearMap ∘ₗ (reorient k M o o' base).toLinearMap)
    (g := (reorient k M o o' base').toLinearMap ∘ₗ (rebase k o h).toLinearMap)
    (hom_ext fun X ψ => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, reorient_mk, rebase_mk]
  congr 1
  funext f
  exact turnList_comp_listMap _ _ _ _ _ _

/-- Changes of orientation and first sides compose to the change from the first data to the
last. -/
theorem reorientRebase_reorientRebase (o'' : Orientation M) {base'' : F → D}
    (h : ∀ f, M.face (base f) = M.face (base' f))
    (h' : ∀ f, M.face (base' f) = M.face (base'' f)) (x : space k C M o base) :
    reorientRebase k o' o'' h' (reorientRebase k o o' h x) =
      reorientRebase k o o'' (fun f => (h f).trans (h' f)) x := by
  simp only [reorientRebase, LinearEquiv.trans_apply]
  rw [← rebase_reorient, rebase_rebase, reorient_reorient]

/-- The change back is the inverse of a change of orientation and first sides. -/
theorem reorientRebase_symm_apply (h : ∀ f, M.face (base f) = M.face (base' f))
    (x : space k C M o' base') :
    (reorientRebase k o o' h).symm x = reorientRebase k o' o (fun f => (h f).symm) x := by
  have hback : ∀ y : space k C M o' base',
      reorient k M o o' base' (reorient k M o' o base' y) = y :=
    LinearMap.congr_fun (reorientMap_comp_reorientMap k M o' o base')
  rw [LinearEquiv.symm_apply_eq, reorientRebase, reorientRebase, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, rebase_reorient k o o' h, rebase_rebase, rebase_self, hback]

end StringNet
