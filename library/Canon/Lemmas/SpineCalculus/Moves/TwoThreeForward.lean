/-
Performing a 2–3 move on a triangulation of a given space.
-/
import Canon.Lemmas.SpineCalculus.Moves.TwoThreeHomeomorph
import Mathlib.Data.Fintype.Sum

/-!
# Performing a 2–3 move

Two distinct tetrahedra with a common face, named as the bipyramid of a 2–3 move, are replaced by
three tetrahedra around a new edge.  The result triangulates the same space, by the homeomorphism
of the two glued spaces.

## Main definitions

* `SpineCalculus.Bipyramid`: two distinct tetrahedra with a common face, named for the move.
* `SpineCalculus.Bipyramid.subdivide`: the triangulation after the move.
* `SpineCalculus.Bipyramid.twoThreeMove`: the move to it.
-/

noncomputable section

open Set Function Equiv
open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- Two distinct tetrahedra of `T` with a common face, their vertices named among the five of a
bipyramid with the poles `0`, `4` as for a 2–3 move. -/
structure Bipyramid (T : GluedTetrahedra M) where
  /-- The tetrahedra missing the vertices `4` and `0`. -/
  tet : Fin 2 → T.Tet
  tet_injective : Injective tet
  /-- The order of their vertices among those of the bipyramid. -/
  order : Fin 2 → Perm (Fin 4)
  sign_order : ∀ j, Perm.sign (order j) = 1
  /-- They are glued along the triangle `123`. -/
  glue : ∀ a, (missedOld 0).succAbove (order 0 a) = 0 →
    (T.neighbourSide (tet 0) a).1 = tet 1 ∧
      ∀ v, v ≠ a → (missedOld 1).succAbove (order 1 (T.gluingPerm (tet 0) a v)) =
        (missedOld 0).succAbove (order 0 v)

namespace Bipyramid

variable {T : GluedTetrahedra M} (B : Bipyramid T)

/-- The name of a vertex of one of the two tetrahedra. -/
def label (j : Fin 2) (a : Fin 4) : Fin 5 :=
  (missedOld j).succAbove (B.order j a)

/-- The vertex with a given name. -/
def vertex (j : Fin 2) (v : Fin 5) : Fin 4 :=
  (B.order j).symm (placeBeside (missedOld j) v)

/-- The vertex with a given name has that name. -/
theorem label_vertex {j : Fin 2} {v : Fin 5} (h : v ≠ missedOld j) :
    B.label j (B.vertex j v) = v := by
  rw [label, vertex, Equiv.apply_symm_apply, succAbove_placeBeside _ _ h]

/-- Different vertices have different names. -/
theorem label_injective (j : Fin 2) : Injective (B.label j) :=
  Fin.succAbove_right_injective.comp (B.order j).injective

/-- The order of the vertices of the three new tetrahedra. -/
def newOrder : Fin 3 → Perm (Fin 4) :=
  ![1, Equiv.swap 0 1, 1]

/-- The orientations of the new tetrahedra in the bipyramid. -/
theorem sign_newOrder : ∀ k, Perm.sign (newOrder k) = if k = 1 then -1 else 1 := by decide

/-- The name of a vertex of a new tetrahedron. -/
def newName (k : Fin 3) (a : Fin 4) : Fin 5 :=
  (missedNew k).succAbove (newOrder k a)

/-- The vertex of a new tetrahedron with a given name. -/
def newPlace (k : Fin 3) (v : Fin 5) : Fin 4 :=
  (newOrder k).symm (placeBeside (missedNew k) v)

/-- The gluing of two new tetrahedra along their common triangle. -/
def innerPerm (k l : Fin 3) : Perm (Fin 4) :=
  (newOrder l)⁻¹ * apexExchange (missedNew k) (missedNew l) * newOrder k

/-- The gluing of two new tetrahedra is odd, mutual, and keeps the names. -/
theorem innerPerm_spec : ∀ k l : Fin 3, k ≠ l →
    Perm.sign (innerPerm k l) = -1 ∧
      innerPerm k l (newPlace k (missedNew l)) = newPlace l (missedNew k) ∧
      (innerPerm k l).symm = innerPerm l k ∧
      ∀ a, newName k a = missedNew l → a = newPlace k (missedNew l) ∧
        ∀ v, v ≠ a → newName l (innerPerm k l v) = newName k v := by
  unfold innerPerm newPlace newName
  decide +kernel

/-- The tetrahedra after the move. -/
abbrev NewTet : Type :=
  {t : T.Tet // t ∉ Set.range B.tet} ⊕ Fin 3

/-- The map of vertices at an outer side of the bipyramid. -/
def outerPerm (j : Fin 2) (k : Fin 3) : Perm (Fin 4) :=
  (newOrder k)⁻¹ * apexExchange (missedOld j) (missedNew k) * B.order j

/-- The number of the equatorial vertex with a given name, with the value `0` at the poles. -/
def equatorIndex (v : Fin 5) : Fin 3 :=
  ![0, 0, 1, 2, 0] v

/-- The number of a missed equatorial name. -/
theorem equatorIndex_missedNew : ∀ k, equatorIndex (missedNew k) = k := by decide

open Classical in
/-- The tetrahedron after the move at a side before it. -/
def sideTet (x : T.Tet × Fin 4) : B.NewTet :=
  if h : x.1 ∈ Set.range B.tet then .inr (equatorIndex (B.label h.choose x.2))
  else .inl ⟨x.1, h⟩

open Classical in
/-- The map of vertices at a side before the move to the side after it. -/
def sideMap (x : T.Tet × Fin 4) : Perm (Fin 4) :=
  if h : x.1 ∈ Set.range B.tet then
    B.outerPerm h.choose (equatorIndex (B.label h.choose x.2))
  else 1

/-- An outer side of the bipyramid becomes a side of the new tetrahedron at its vertices. -/
theorem sideTet_tet {j : Fin 2} {k : Fin 3} {a : Fin 4} (h : B.label j a = missedNew k) :
    B.sideTet (B.tet j, a) = .inr k ∧ B.sideMap (B.tet j, a) = B.outerPerm j k := by
  have hj : (B.tet j, a).1 ∈ Set.range B.tet := ⟨j, rfl⟩
  rw [sideTet, sideMap, dif_pos hj, dif_pos hj, B.tet_injective hj.choose_spec, h,
    equatorIndex_missedNew]
  exact ⟨rfl, rfl⟩

/-- A side of a kept tetrahedron is kept. -/
theorem sideTet_keep {t : T.Tet} (h : t ∉ Set.range B.tet) (a : Fin 4) :
    B.sideTet (t, a) = .inl ⟨t, h⟩ ∧ B.sideMap (t, a) = 1 :=
  ⟨dif_neg h, dif_neg h⟩

/-- The maps of vertices of corresponding sides are even. -/
theorem sign_sideMap (x : T.Tet × Fin 4) : Perm.sign (B.sideMap x) = 1 := by
  unfold sideMap
  split_ifs
  · simp only [outerPerm, Perm.sign_mul, Perm.sign_inv, sign_newOrder, B.sign_order,
      sign_apexExchange, mul_one]
    split_ifs <;> rfl
  · exact map_one _

/-- The face of the common triangle. -/
def innerFace : T.Face :=
  (T.side.symm (B.tet 0, B.vertex 0 0)).1

/-- The inner side of the first tetrahedron is glued to that of the second. -/
theorem neighbourSide_inner :
    T.neighbourSide (B.tet 0) (B.vertex 0 0) = (B.tet 1, B.vertex 1 4) := by
  have ha := B.label_vertex (show (0 : Fin 5) ≠ missedOld 0 by decide)
  obtain ⟨h1, h2⟩ := B.glue _ ha
  refine Prod.ext h1 ?_
  rw [← gluingPerm_apply_self]
  set g := T.gluingPerm (B.tet 0) (B.vertex 0 0)
  refine B.label_injective 1 ?_
  rw [B.label_vertex (by decide)]
  obtain hp | ⟨k, hk⟩ := isPole_or_eq_missedNew (B.label 1 (g (B.vertex 0 0)))
  · obtain hp | hp := hp
    · exact absurd hp (Fin.succAbove_ne _ _)
    · exact hp
  · have hv := B.label_vertex (missedOld_ne_missedNew 0 k).symm
    have hne : B.vertex 0 (missedNew k) ≠ B.vertex 0 0 := fun e => by
      rw [e, ha] at hv
      exact missedOld_ne_missedNew 1 k hv
    exact absurd (g.injective (B.label_injective 1 (((h2 _ hne).trans hv).trans hk.symm))) hne

/-- A side outside the common triangle lies on another face. -/
theorem face_ne_innerFace {x : T.Tet × Fin 4}
    (h : ∀ j, x.1 = B.tet j → ¬IsPole (B.label j x.2)) : (T.side.symm x).1 ≠ B.innerFace := by
  intro e
  set z := T.side.symm (B.tet 0, B.vertex 0 0) with hz
  have hz' : T.side (z.1, !z.2) = (B.tet 1, B.vertex 1 4) := by
    rw [← B.neighbourSide_inner]
    rfl
  obtain hb | hb := Bool.eq_or_eq_not (T.side.symm x).2 z.2
  · have : T.side.symm x = z := Prod.ext e hb
    obtain rfl : x = (B.tet 0, B.vertex 0 0) := T.side.symm.injective (this.trans hz)
    exact h 0 rfl (.inl (B.label_vertex (by decide)))
  · have : T.side.symm x = (z.1, !z.2) := Prod.ext e hb
    obtain rfl : x = (B.tet 1, B.vertex 1 4) := by rw [← hz', ← this, apply_symm_apply]
    exact h 1 rfl (.inr (B.label_vertex (by decide)))

/-- The faces after the move. -/
abbrev NewFace : Type :=
  Fin 3 ⊕ {f : T.Face // f ≠ B.innerFace}

/-- The two sides of each face after the move. -/
def sideFun : B.NewFace × Bool → B.NewTet × Fin 4
  | (.inl i, false) => (.inr i, newPlace i (missedNew (i + 1)))
  | (.inl i, true) => (.inr (i + 1), newPlace (i + 1) (missedNew i))
  | (.inr f, b) => (B.sideTet (T.side (f.1, b)), B.sideMap (T.side (f.1, b)) (T.side (f.1, b)).2)

/-- Every side after the move lies on a face. -/
theorem sideFun_surjective : Surjective B.sideFun := by
  rintro ⟨⟨t, ht⟩ | k, a⟩
  · have hf := B.face_ne_innerFace (x := (t, a)) fun j hj => absurd ⟨j, hj.symm⟩ ht
    refine ⟨(.inr ⟨_, hf⟩, (T.side.symm (t, a)).2), ?_⟩
    simp [sideFun, B.sideTet_keep ht]
  · obtain hp | ⟨l, hl⟩ := isPole_or_eq_missedNew (newName k a)
    · obtain ⟨j, hj⟩ : ∃ j, newName k a = missedOld j :=
        hp.elim (fun hp => ⟨1, hp⟩) fun hp => ⟨0, hp⟩
      set c := B.vertex j (missedNew k)
      have hc : B.label j c = missedNew k := B.label_vertex (missedOld_ne_missedNew j k).symm
      have hf := B.face_ne_innerFace (x := (B.tet j, c)) fun i hi => by
        obtain rfl : j = i := B.tet_injective hi
        rw [hc]
        exact missedNew_not_isPole k
      refine ⟨(.inr ⟨_, hf⟩, (T.side.symm (B.tet j, c)).2), ?_⟩
      obtain ⟨h1, h2⟩ := B.sideTet_tet hc
      simp only [sideFun, Prod.mk.eta, apply_symm_apply, h1, h2, Prod.mk.injEq, true_and]
      refine (newOrder k).injective (Fin.succAbove_right_injective (p := missedNew k) ?_)
      have hc' : (missedOld j).succAbove (B.order j c) = missedNew k := hc
      simp only [outerPerm, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply,
        succAbove_apexExchange, hc',
        Equiv.swap_apply_right]
      exact hj.symm
    · have hkl : k ≠ l := fun e => Fin.succAbove_ne _ _ (hl.trans (congrArg missedNew e.symm))
      obtain rfl := ((innerPerm_spec k l hkl).2.2.2 a hl).1
      obtain rfl | rfl : l = k + 1 ∨ k = l + 1 := by revert hkl; revert k l; decide
      · exact ⟨(.inl k, false), rfl⟩
      · exact ⟨(.inl l, true), rfl⟩

/-- The sides after the move, each once. -/
def newSide : B.NewFace × Bool ≃ B.NewTet × Fin 4 :=
  Equiv.ofBijective B.sideFun <| by
    classical
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨B.sideFun_surjective, ?_⟩
    have h : Nat.card T.Face * 2 = Nat.card T.Tet * 4 := by
      simpa using Nat.card_congr T.side
    have h2 : Nat.card {t : T.Tet // t ∈ Set.range B.tet} +
        Nat.card {t : T.Tet // t ∉ Set.range B.tet} = Nat.card T.Tet := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _)
    have h4 : Nat.card {t : T.Tet // t ∈ Set.range B.tet} = 2 :=
      (Nat.card_congr (Equiv.ofInjective _ B.tet_injective)).symm.trans (Nat.card_fin 2)
    have h6 : Nat.card {f : T.Face // f = B.innerFace} +
        Nat.card {f : T.Face // f ≠ B.innerFace} = Nat.card T.Face := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl _)
    rw [Nat.card_unique] at h6
    simp only [← Nat.card_eq_fintype_card, Nat.card_prod, Nat.card_sum, Nat.card_fin]
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega

/-- The gluing maps after the move. -/
def newPerm : B.NewFace → Perm (Fin 4)
  | .inl i => innerPerm i (i + 1)
  | .inr f => B.sideMap (T.side (f.1, true)) * T.perm f.1 * (B.sideMap (T.side (f.1, false)))⁻¹

/-- Cyclic neighbours among the three new tetrahedra differ. -/
theorem add_one_ne : ∀ i : Fin 3, i ≠ i + 1 := by decide

/-- The gluing pattern after the move, on the space that it glues. -/
def pattern : GluedTetrahedra (GluedSpace B.newSide B.newPerm fun _ _ => True) where
  Tet := B.NewTet
  Face := B.NewFace
  fintypeTet := by classical infer_instance
  fintypeFace := by classical infer_instance
  side := B.newSide
  perm := B.newPerm
  perm_apex := by
    rintro (i | ⟨f, hf⟩)
    · exact (innerPerm_spec i (i + 1) (add_one_ne i)).2.1
    · simp [newSide, sideFun, newPerm, T.perm_apex]
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The gluing after the move, at each side of a face. -/
theorem pattern_neighbourSide (g : B.NewFace) (b : Bool) :
    B.pattern.neighbourSide (B.sideFun (g, b)).1 (B.sideFun (g, b)).2 = B.sideFun (g, !b) ∧
      B.pattern.gluingPerm (B.sideFun (g, b)).1 (B.sideFun (g, b)).2 =
        if b then (B.newPerm g).symm else B.newPerm g := by
  have h : B.pattern.side (g, b) = B.sideFun (g, b) := rfl
  rw [← h]
  cases b
  · exact ⟨neighbourSide_side_false B.pattern g,
      (gluingPerm_side_false B.pattern g).trans (if_neg Bool.false_ne_true).symm⟩
  · exact ⟨neighbourSide_side_true B.pattern g, (gluingPerm_side_true B.pattern g).trans
      (if_pos rfl).symm⟩

/-- The kept tetrahedra are all those that are not new. -/
def keepEquiv :
    {t : T.Tet // t ∉ Set.range B.tet} ≃ {t : B.NewTet // t ∉ Set.range Sum.inr} where
  toFun t := ⟨.inl t, fun ⟨_, hk⟩ => Sum.inr_ne_inl hk⟩
  invFun
    | ⟨.inl t, _⟩ => t
    | ⟨.inr k, h⟩ => absurd ⟨k, rfl⟩ h
  left_inv _ := rfl
  right_inv := by
    rintro ⟨t | k, h⟩
    · rfl
    · exact absurd ⟨k, rfl⟩ h

variable (hT : ∀ t a, T.ideal t a)

/-- The move to the gluing pattern. -/
def patternMove : TwoThreeMove T B.pattern where
  oldTet := B.tet
  oldTet_injective := B.tet_injective
  newTet := Sum.inr
  newTet_injective := Sum.inr_injective
  keep := B.keepEquiv
  oldOrder := B.order
  sign_oldOrder := B.sign_order
  newOrder := newOrder
  sign_newOrder := sign_newOrder
  glue_old := B.glue
  glue_new k l hkl a ha := by
    obtain ⟨rfl, hv⟩ := (innerPerm_spec k l hkl).2.2.2 a ha
    obtain rfl | rfl : l = k + 1 ∨ k = l + 1 := by revert hkl; revert k l; decide
    · obtain ⟨h1, h2⟩ := B.pattern_neighbourSide (.inl k) false
      simp only [sideFun] at h1 h2
      rw [h1, h2]
      exact ⟨rfl, hv⟩
    · obtain ⟨h1, h2⟩ := B.pattern_neighbourSide (.inl l) true
      simp only [sideFun, Bool.not_true, if_true] at h1 h2
      have h3 : Equiv.symm (B.newPerm (.inl l)) = innerPerm (l + 1) l :=
        (innerPerm_spec l (l + 1) hkl.symm).2.2.1
      refine ⟨congrArg Prod.fst h1, fun v hne => ?_⟩
      exact (congrArg (fun g : Perm (Fin 4) => (missedNew l).succAbove (newOrder l (g v)))
        (h2.trans h3)).trans (hv v hne)
  glue_outer := by
    rintro x x' φ hx y' ψ hy
    have hcorr : ∀ {x : T.Tet × Fin 4} {x' : B.NewTet × Fin 4} {φ : Perm (Fin 4)},
        SidesCorrespond (T := T) (T' := B.pattern) B.tet Sum.inr B.keepEquiv
          B.order newOrder x x' φ →
        x' = (B.sideTet x, B.sideMap x x.2) ∧ φ = B.sideMap x ∧
          ∀ j, x.1 = B.tet j → ¬IsPole (B.label j x.2) := by
      rintro ⟨t, a⟩ x' φ (⟨ht, rfl, rfl⟩ | ⟨j, k, h1, hl, h2, hl', hφ, hv⟩)
      · obtain ⟨e1, e2⟩ := B.sideTet_keep ht a
        exact ⟨by rw [e1, e2]; rfl, e2.symm, fun j hj => absurd ⟨j, hj.symm⟩ ht⟩
      · obtain rfl : t = B.tet j := h1
        obtain ⟨e1, e2⟩ := B.sideTet_tet (j := j) hl
        have he : φ = B.outerPerm j k := by
          refine Equiv.ext fun v => (newOrder k).injective
            (Fin.succAbove_right_injective (p := missedNew k) ?_)
          simp only [outerPerm, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply,
            succAbove_apexExchange]
          rcases eq_or_ne v a with rfl | hne
          · rw [hφ, hl', hl, Equiv.swap_apply_right]
          · rw [hv v hne, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne _ _)
              fun e => hne (B.label_injective j (e.trans hl.symm))]
        refine ⟨Prod.ext (h2.trans e1.symm) (by rw [e2, ← he]; exact hφ.symm), he.trans e2.symm,
          fun i hi => ?_⟩
        obtain rfl : j = i := B.tet_injective hi
        rw [show B.label j a = missedNew k from hl]
        exact missedNew_not_isPole k
    obtain ⟨rfl, rfl, hnot⟩ := hcorr hx
    obtain ⟨rfl, rfl, -⟩ := hcorr hy
    obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective x
    have hf : f ≠ B.innerFace := by simpa using B.face_ne_innerFace hnot
    obtain ⟨h1, h2⟩ := B.pattern_neighbourSide (.inr ⟨f, hf⟩) b
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · cases b <;> simp [sideFun, neighbourSide] <;> rfl
    · cases b
      · simp [newPerm, neighbourSide, gluingPerm]
      · simp [newPerm, neighbourSide, gluingPerm, mul_assoc, ← Perm.inv_def]
  ideal_keep t a := iff_of_true trivial (hT _ _)
  ideal_bipyramid _ _ _ _ _ := iff_of_true trivial (hT _ _)

/-- The triangulation of the same space after the 2–3 move on the bipyramid. -/
@[reducible]
def subdivide : GluedTetrahedra M where
  Tet := B.pattern.Tet
  Face := B.pattern.Face
  fintypeTet := B.pattern.fintypeTet
  fintypeFace := B.pattern.fintypeFace
  side := B.pattern.side
  perm := B.pattern.perm
  perm_apex := B.pattern.perm_apex
  ideal := B.pattern.ideal
  ideal_perm := B.pattern.ideal_perm
  homeo := (TwoThree.spaceHomeomorph (B.patternMove hT) hT).symm.trans T.homeo

/-- The 2–3 move from a triangulation to its subdivided one. -/
def twoThreeMove : TwoThreeMove T (B.subdivide hT) :=
  { B.patternMove hT with }

/-- The subdivided triangulation is oriented when the triangulation is. -/
theorem isOrientedIdeal_subdivide (h : T.IsOrientedIdeal) :
    (B.subdivide h.1).IsOrientedIdeal := by
  refine ⟨fun _ _ => trivial, ?_⟩
  rintro (i | ⟨f, hf⟩)
  · exact (innerPerm_spec i (i + 1) (add_one_ne i)).1
  · show Perm.sign (B.sideMap _ * T.perm f * (B.sideMap _)⁻¹) = -1
    simp [sign_sideMap, h.2]

end Bipyramid

end SpineCalculus

end
