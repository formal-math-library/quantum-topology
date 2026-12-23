import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.TuraevViro.CombinatorialManifold

/-!
# The links of the vertices of a gluing of cells

The link of a vertex away from the boundary is glued from one polygon for every corner of a 3-cell
at the vertex. It is a connected closed oriented surface, as a combinatorial map whose darts are the
darts that start at the vertex, whose vertices are the oriented edges there and whose faces are the
corners of 3-cells. So the Euler characteristic tells whether it is a sphere.

## Main definitions

* `TuraevViro.CellGluing.linkMap`: the link of a vertex as a combinatorial map.

## Main results

* `TuraevViro.CellGluing.eqvGen_of_vertexOf_eq`: the link of any vertex is connected.
* `TuraevViro.CellGluing.linkMap_hasGenus_zero_iff`: it is a sphere if and only if its Euler
  characteristic is two.
-/

open Equiv Equiv.Perm

namespace TuraevViro.CellGluing

variable (G : CellGluing)

/-- The next dart at the same vertex of the same sphere. -/
def rot : Perm (Σ p, G.Dart p) :=
  Equiv.sigmaCongrRight fun p => (G.sphere p).rot

/-- The corner of a 2-cell that is glued to the corner where a dart starts. -/
def opposite : Perm (Σ p, G.Dart p) :=
  G.step * G.glue

/-- A 2-cell is traversed against the rotation at the far ends of its sides. -/
theorem rot_step (d : Σ p, G.Dart p) : G.rot (G.step d) = G.flip d :=
  congrArg (Sigma.mk d.1) ((G.sphere d.1).rot.apply_symm_apply ((G.sphere d.1).flip d.2))

/-- The vertex of a sphere at which a dart starts. -/
def vert (d : Σ p, G.Dart p) : Σ p, G.Vertex p :=
  ⟨d.1, (G.sphere d.1).vert d.2⟩

/-- The rotation runs through the darts at a vertex of a sphere. -/
theorem vert_eq_iff (d d' : Σ p, G.Dart p) : G.vert d = G.vert d' ↔ G.rot.SameCycle d d' := by
  have hpow (n : ℤ) (p : G.Cell) (x : G.Dart p) :
      (G.rot ^ n) ⟨p, x⟩ = ⟨p, ((G.sphere p).rot ^ n) x⟩ := by
    have h := congrArg (fun σ : Perm (Σ p, G.Dart p) => σ ⟨p, x⟩)
      ((Perm.sigmaCongrRightHom G.Dart).map_zpow (fun p => (G.sphere p).rot) n)
    exact h.symm
  obtain ⟨p, x⟩ := d
  obtain ⟨q, y⟩ := d'
  constructor
  · intro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain ⟨n, hn⟩ := ((G.sphere p).vert_eq_iff x y).1 (eq_of_heq h)
    exact ⟨n, (hpow n p x).trans (congrArg _ hn)⟩
  · rintro ⟨n, hn⟩
    rw [hpow] at hn
    obtain ⟨rfl, h⟩ := Sigma.mk.inj hn
    exact congrArg (Sigma.mk p) (((G.sphere p).vert_eq_iff x y).2 ⟨n, eq_of_heq h⟩)

/-- The rotation stays at a vertex of a sphere. -/
theorem vert_rot (d : Σ p, G.Dart p) : G.vert (G.rot d) = G.vert d :=
  ((G.vert_eq_iff _ _).2 ⟨1, rfl⟩).symm

/-- **The link of a vertex is connected**, on the boundary too: two darts start at one vertex of the
glued space only if a chain of rotations and of glued 2-cells joins them. -/
theorem eqvGen_of_vertexOf_eq {d d' : Σ p, G.Dart p} (h : G.vertexOf d = G.vertexOf d') :
    Relation.EqvGen (fun x y => y = G.rot x ∨ G.IsInterior x ∧ y = G.opposite x) d d' := by
  have hrot (x y : Σ p, G.Dart p) (h : G.vert x = G.vert y) :
      Relation.EqvGen (fun x y => y = G.rot x ∨ G.IsInterior x ∧ y = G.opposite x) x y := by
    have := fun p => G.finiteDart p
    exact Quot.eqvGen_exact (CombinatorialMapB.apply_eq_of_sameCycle
      (fun x => (Quot.sound (.inl rfl)).symm) ((G.vert_eq_iff x y).1 h))
  have key (w w' : Σ p, G.Vertex p) (h : Relation.EqvGen G.SameVertex w w') : ∀ x y, G.vert x = w →
      G.vert y = w' →
        Relation.EqvGen (fun x y => y = G.rot x ∨ G.IsInterior x ∧ y = G.opposite x) x y := by
    induction h with
    | rel w w' h =>
      rintro x y hx hy
      obtain ⟨z, hz, rfl, rfl⟩ := h
      refine (hrot x z hx).trans _ _ _ (.trans _ _ _ (.rel _ _ (.inr ⟨hz, rfl⟩)) (hrot _ _ ?_))
      refine Eq.trans (?_ : G.vert (G.step (G.glue z)) = G.vert (G.flip (G.glue z))) hy.symm
      rw [← G.rot_step, G.vert_rot]
    | refl w => exact fun x y hx hy => hrot x y (hx.trans hy.symm)
    | symm w w' _ ih => exact fun x y hx hy => (ih y x hy hx).symm
    | trans w w' w'' _ _ ih ih' =>
      intro x y hx hy
      obtain ⟨p, w'⟩ := w'
      obtain ⟨z, rfl⟩ := (G.sphere p).vert_surjective w'
      exact (ih x ⟨p, z⟩ hx rfl).trans _ _ _ (ih' ⟨p, z⟩ y rfl hy)
  exact key _ _ (Quot.eqvGen_exact h) d d' rfl rfl

/-- Opposite corners lie at one vertex of the glued space. -/
theorem vertexOf_opposite {d : Σ p, G.Dart p} (hd : G.IsInterior d) :
    G.vertexOf (G.opposite d) = G.vertexOf d := by
  refine (Quot.sound ⟨d, hd, rfl, ?_⟩ : G.vertexOf d = G.vertexOf (G.opposite d)).symm
  change G.vert (G.step (G.glue d)) = G.vert (G.flip (G.glue d))
  rw [← G.rot_step, G.vert_rot]

/-- The corner opposite to the opposite corner is the corner itself. -/
theorem opposite_opposite {d : Σ p, G.Dart p} (hd : G.IsInterior d) :
    G.opposite (G.opposite d) = d := by
  have h : G.glue (G.glue d) ≠ G.glue d := fun h => hd (G.glue.injective h)
  exact (G.next_glue_next (G.glue d) h).trans (G.glue_glue d)

/-- A corner is not opposite to itself. -/
theorem opposite_ne {d : Σ p, G.Dart p} (hd : G.IsInterior d) : G.opposite d ≠ d := by
  intro h
  refine G.face_glue_ne d hd ?_
  have hf : G.faceOf (G.step (G.glue d)) = G.faceOf (G.glue d) :=
    congrArg (Sigma.mk _) (((G.sphere _).face_eq_iff _ _).2 ⟨1, rfl⟩).symm
  exact hf.symm.trans (congrArg G.faceOf h)

/-- The rotation of the link runs through the darts along one edge of the glued space. -/
theorem opposite_mul_rot_inv {d : Σ p, G.Dart p} (hd : G.IsInterior (G.flip d)) :
    (G.opposite * G.rot⁻¹) d = G.glue (G.flip d) := by
  obtain ⟨x, rfl⟩ := G.rot.surjective d
  have hx : G.step (G.flip (G.rot x)) = x := G.rot.injective ((G.rot_step _).trans
    (congrArg (Sigma.mk x.1) ((G.sphere x.1).flip_flip _)))
  have h := G.next_glue_next (G.flip (G.rot x)) hd
  have h0 : (G.opposite * G.rot⁻¹) (G.rot x) = G.step (G.glue x) :=
    congrArg G.opposite (G.rot.symm_apply_apply x)
  exact h0.trans ((congrArg (fun y => G.step (G.glue y)) hx).symm.trans h)

variable {G} {v : G.MVertex} (hv : ¬ G.IsBoundaryVertex v)
include hv

/-- All darts at a vertex away from the boundary are interior. -/
theorem isInterior_of_vertexOf {d : Σ p, G.Dart p} (hd : G.vertexOf d = v) : G.IsInterior d :=
  not_not.1 fun h => hv ⟨d, h, hd⟩

/-- The other 2-cell along an edge at a vertex away from the boundary is interior as well. -/
theorem isInterior_flip {d : Σ p, G.Dart p} (hd : G.vertexOf d = v) : G.IsInterior (G.flip d) := by
  have h : G.vertexOf (G.rot.symm d) = v := by
    refine Eq.trans (congrArg (Quot.mk _) (?_ : G.vert (G.rot.symm d) = G.vert d)) hd
    rw [← G.vert_rot, Equiv.apply_symm_apply]
  have h' : G.step (G.flip d) = G.rot.symm d := G.rot.injective <| by
    rw [G.rot_step, Equiv.apply_symm_apply]
    exact congrArg (Sigma.mk d.1) ((G.sphere d.1).flip_flip d.2)
  exact fun h0 => isInterior_of_vertexOf hv h (h' ▸ (G.glue_next_eq_iff (G.flip d)).2 h0)

/-- The darts at a vertex of the glued space are kept by the rotation and by passing to the opposite
corner. -/
theorem vertexOf_iff (d : Σ p, G.Dart p) :
    (G.vertexOf (G.rot d) = v ↔ G.vertexOf d = v) ∧
      (G.vertexOf (G.opposite d) = v ↔ G.vertexOf d = v) := by
  refine ⟨by rw [show G.vertexOf (G.rot d) = G.vertexOf d from congrArg (Quot.mk _) (G.vert_rot d)],
    fun h => ?_, fun h => (G.vertexOf_opposite (isInterior_of_vertexOf hv h)).trans h⟩
  have h1 := isInterior_of_vertexOf hv h
  have h2 := G.opposite_opposite h1
  rw [← G.opposite.injective h2, G.vertexOf_opposite h1, h]

/-- The rotation of the link keeps the darts at the vertex. -/
theorem vertexOf_linkRot_iff (d : Σ p, G.Dart p) :
    G.vertexOf ((G.opposite * G.rot⁻¹) d) = v ↔ G.vertexOf d = v := by
  have h := (vertexOf_iff hv (G.rot.symm d)).1
  rw [Equiv.apply_symm_apply] at h
  exact (vertexOf_iff hv (G.rot.symm d)).2.trans h.symm

/-- Darts at the vertex run along one oriented edge of the glued space if and only if the rotation
of the link takes one to the other. -/
theorem mk_sameDirection_eq_iff {d d' : Σ p, G.Dart p} (hd : G.vertexOf d = v) :
    Quot.mk G.SameDirection d = Quot.mk G.SameDirection d' ↔
      (G.opposite * G.rot⁻¹).SameCycle d d' := by
  have hflip (x : Σ p, G.Dart p) : G.flip (G.flip x) = x :=
    congrArg (Sigma.mk x.1) ((G.sphere x.1).flip_flip x.2)
  constructor
  · intro h
    have key (x y : Σ p, G.Dart p) (hxy : Relation.EqvGen G.SameDirection x y) :
        (G.vertexOf x = v ↔ G.vertexOf y = v) ∧
          (G.vertexOf x = v → (G.opposite * G.rot⁻¹).SameCycle x y) := by
      induction hxy with
      | rel x y h =>
        obtain ⟨hx, rfl⟩ := h
        have hv' : G.vertexOf x = v ↔ G.vertexOf (G.flip (G.glue x)) = v := by
          rw [← G.rot_step, (vertexOf_iff hv _).1]
          exact (vertexOf_iff hv x).2.symm
        refine ⟨hv', fun h => SameCycle.symm ⟨1, ?_⟩⟩
        rw [zpow_one, G.opposite_mul_rot_inv (isInterior_flip hv (hv'.1 h)), hflip, G.glue_glue]
      | refl x => exact ⟨Iff.rfl, fun _ => SameCycle.refl _ _⟩
      | symm x y _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
      | trans x y z _ _ ih ih' =>
        exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h))⟩
    exact (key d d' (Quot.eqvGen_exact h)).2 hd
  · intro h
    have := fun p => G.finiteDart p
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    have key (n : ℕ) : G.vertexOf (((G.opposite * G.rot⁻¹) ^ n) d) = v ∧
        Quot.mk G.SameDirection d =
          Quot.mk G.SameDirection (((G.opposite * G.rot⁻¹) ^ n) d) := by
      induction n with
      | zero => exact ⟨hd, rfl⟩
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        generalize ((G.opposite * G.rot⁻¹) ^ n) d = x at ih ⊢
        refine ⟨(vertexOf_linkRot_iff hv x).2 ih.1, ih.2.trans (Quot.sound ?_).symm⟩
        have hx := isInterior_flip hv ih.1
        rw [G.opposite_mul_rot_inv hx]
        refine ⟨fun h => hx (G.glue.injective h), ?_⟩
        rw [G.glue_glue, hflip]
    exact (key n).2

/-- **The link of a vertex away from the boundary**, as a combinatorial map: its darts are the darts
of the spheres that start at the vertex, its vertices are the oriented edges there, its edges the
pairs of glued corners of 2-cells, and its faces the corners of 3-cells. -/
def linkMap : CombinatorialMapB {d : Σ p, G.Dart p // G.vertexOf d = v}
    (Quot.mk G.SameDirection '' {d | G.vertexOf d = v})
    (Quotient (SameCycle.setoid (G.opposite.subtypePerm (p := fun d => G.vertexOf d = v)
      fun d => (vertexOf_iff hv d).2)))
    {w : Σ p, G.Vertex p // Quot.mk G.SameVertex w = v} where
  rot := (G.opposite * G.rot⁻¹).subtypePerm (vertexOf_linkRot_iff hv)
  flip := G.opposite.subtypePerm fun d => (vertexOf_iff hv d).2
  vert d := ⟨Quot.mk _ d.1, d.1, d.2, rfl⟩
  edge := Quotient.mk _
  face d := ⟨G.vert d.1, d.2⟩
  flip_flip d := Subtype.ext (G.opposite_opposite (isInterior_of_vertexOf hv d.2))
  flip_ne d h := G.opposite_ne (isInterior_of_vertexOf hv d.2) (congrArg Subtype.val h)
  vert_surjective := by
    rintro ⟨_, d, hd, rfl⟩
    exact ⟨⟨d, hd⟩, rfl⟩
  edge_surjective := Quotient.mk_surjective
  face_surjective := by
    rintro ⟨⟨p, w⟩, hw⟩
    obtain ⟨x, rfl⟩ := (G.sphere p).vert_surjective w
    exact ⟨⟨⟨p, x⟩, hw⟩, rfl⟩
  vert_eq_iff d d' := by
    exact Subtype.ext_iff.trans ((mk_sameDirection_eq_iff hv d.2).trans sameCycle_subtypePerm.symm)
  edge_eq_iff d d' := by
    refine Quotient.eq.trans ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      have h2 : G.opposite.subtypePerm (p := fun d => G.vertexOf d = v)
          (fun d => (vertexOf_iff hv d).2) ^ (2 : ℤ) = 1 := Equiv.ext fun x =>
        Subtype.ext (G.opposite_opposite (isInterior_of_vertexOf hv x.2))
      obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
      · rw [zpow_mul, h2, one_zpow]
        exact .inl rfl
      · rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul]
        exact .inr rfl
    · rintro (rfl | rfl)
      · exact SameCycle.refl _ _
      · exact ⟨1, rfl⟩
  face_eq_iff d d' := by
    have h : ((G.opposite * G.rot⁻¹).subtypePerm (vertexOf_linkRot_iff hv))⁻¹ *
        G.opposite.subtypePerm (fun d => (vertexOf_iff hv d).2) =
          G.rot.subtypePerm (p := fun d => G.vertexOf d = v) fun d => (vertexOf_iff hv d).1 := by
      rw [inv_mul_eq_iff_eq_mul]
      exact Equiv.ext fun x => Subtype.ext (congrArg G.opposite (G.rot.symm_apply_apply x.1)).symm
    rw [h, sameCycle_subtypePerm, ← G.vert_eq_iff]
    exact Subtype.ext_iff

/-- The darts of the link are joined by its rotation and its flip. -/
theorem linkMap_connected (d d' : {d : Σ p, G.Dart p // G.vertexOf d = v}) :
    ∃ s ∈ Subgroup.closure {(linkMap hv).rot, (linkMap hv).flip}, s d = d' := by
  set S := Subgroup.closure {(linkMap hv).rot, (linkMap hv).flip}
  have hφ : (linkMap hv).flip ∈ S := Subgroup.subset_closure (.inr rfl)
  have hρ : (linkMap hv).rot⁻¹ * (linkMap hv).flip ∈ S :=
    mul_mem (inv_mem (Subgroup.subset_closure (.inl rfl))) hφ
  have hface (x : {d : Σ p, G.Dart p // G.vertexOf d = v}) :
      ((linkMap hv).rot⁻¹ * (linkMap hv).flip) x = ⟨G.rot x.1, (vertexOf_iff hv x.1).1.2 x.2⟩ := by
    refine (linkMap hv).rot.symm_apply_eq.2 (Subtype.ext ?_)
    exact congrArg G.opposite (G.rot.symm_apply_apply x.1).symm
  have key (x y : Σ p, G.Dart p) (h : Relation.EqvGen
      (fun x y => y = G.rot x ∨ G.IsInterior x ∧ y = G.opposite x) x y) :
      (G.vertexOf x = v ↔ G.vertexOf y = v) ∧ ∀ (hx : G.vertexOf x = v) (hy : G.vertexOf y = v),
        ∃ s ∈ S, s ⟨x, hx⟩ = ⟨y, hy⟩ := by
    induction h with
    | rel x y h =>
      obtain rfl | ⟨-, rfl⟩ := h
      · exact ⟨(vertexOf_iff hv x).1.symm, fun hx _ => ⟨_, hρ, hface ⟨x, hx⟩⟩⟩
      · exact ⟨(vertexOf_iff hv x).2.symm, fun hx _ => ⟨_, hφ, rfl⟩⟩
    | refl x => exact ⟨Iff.rfl, fun _ _ => ⟨1, one_mem S, rfl⟩⟩
    | symm x y _ ih =>
      refine ⟨ih.1.symm, fun hy hx => ?_⟩
      obtain ⟨s, hs, hs'⟩ := ih.2 hx hy
      exact ⟨s⁻¹, inv_mem hs, s.symm_apply_eq.2 hs'.symm⟩
    | trans x y z _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hx hz => ?_⟩
      obtain ⟨s, hs, hs'⟩ := ih.2 hx (ih.1.1 hx)
      obtain ⟨t, ht, ht'⟩ := ih'.2 (ih.1.1 hx) hz
      exact ⟨t * s, mul_mem ht hs, (congrArg t hs').trans ht'⟩
  exact (key _ _ (G.eqvGen_of_vertexOf_eq (d.2.trans d'.2.symm))).2 d.2 d'.2

/-- **The link of a vertex away from the boundary is a sphere if and only if its Euler
characteristic is two.** -/
theorem linkMap_hasGenus_zero_iff : (linkMap hv).HasGenus 0 ↔ G.twiceLinkEulerChar v = 4 := by
  have := fun p => G.finiteDart p
  have hne : Nonempty {d : Σ p, G.Dart p // G.vertexOf d = v} := by
    obtain ⟨⟨p, w⟩, rfl⟩ := Quot.exists_rep v
    obtain ⟨x, rfl⟩ := (G.sphere p).vert_surjective w
    exact ⟨⟨p, x⟩, rfl⟩
  have hE : 2 * Nat.card (Quotient (SameCycle.setoid
      (G.opposite.subtypePerm (p := fun d => G.vertexOf d = v) fun d => (vertexOf_iff hv d).2))) =
      Nat.card {d : Σ p, G.Dart p // G.vertexOf d = v} := by
    have := Finite.of_surjective _ (linkMap hv).edge_surjective
    have := Fintype.ofFinite (Quotient (SameCycle.setoid
      (G.opposite.subtypePerm (p := fun d => G.vertexOf d = v) fun d => (vertexOf_iff hv d).2)))
    rw [CombinatorialMapB.card_darts_eq_sum (linkMap hv).edge,
      Finset.sum_congr rfl fun e _ => (linkMap hv).card_darts_of_edge e, Finset.sum_const,
      Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  have h1 : {d | G.vertexOf d = v ∧ G.IsInterior d} = {d | G.vertexOf d = v} :=
    Set.ext fun d => and_iff_left_of_imp fun h => isInterior_of_vertexOf hv h
  have h2 : {d | G.vertexOf d = v ∧ ¬ G.IsInterior d} = ∅ :=
    Set.eq_empty_of_forall_notMem fun d h => h.2 (isInterior_of_vertexOf hv h.1)
  have hchar : G.twiceLinkEulerChar v = 2 *
      ((Nat.card (Quot.mk G.SameDirection '' {d | G.vertexOf d = v}) : ℤ) -
        Nat.card (Quotient (SameCycle.setoid (G.opposite.subtypePerm
          (p := fun d => G.vertexOf d = v) fun d => (vertexOf_iff hv d).2))) +
        Nat.card {w : Σ p, G.Vertex p // Quot.mk G.SameVertex w = v}) := by
    rw [twiceLinkEulerChar, h1, h2, Set.ncard_empty]
    have h3 : ({d | G.vertexOf d = v}.ncard : ℤ) = (Nat.card {d // G.vertexOf d = v} : ℤ) := rfl
    rw [h3, ← hE]
    push_cast
    change 2 * (Nat.card (Quot.mk G.SameDirection '' {d | G.vertexOf d = v}) : ℤ) - _ - _ +
      2 * (Nat.card {w : Σ p, G.Vertex p // Quot.mk G.SameVertex w = v} : ℤ) = _
    ring
  rw [hchar]
  refine ⟨fun h => ?_, fun h => ⟨hne, linkMap_connected hv, ?_⟩⟩
  · have := h.2.2
    omega
  · omega

end TuraevViro.CellGluing
