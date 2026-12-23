/-
The cell decomposition of a sphere given by a triangulated disc and one further cell.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.DiscOrientation
import Canon.Lemmas.CombinatorialMap.SurfaceMoves
import Canon.Lemmas.StringNet.Walk

/-!
# The sphere of a triangulated disc

A triangulated disc with embedded rim and one cell outside its rim make a cell decomposition of
the sphere.  Its darts are the ordered pairs of neighbours, its faces the triangles and the outer
cell `none`, whose sides are the sides of the rim backwards.

## Main definitions

* `BandDart D`: the ordered pairs of neighbours.
* `Disc.cell`: the cyclic orders of the faces.
* `Disc.bandMap`: the combinatorial map.

## Main results

* `Disc.bandMap_face_eq_iff`, `Disc.map_walk_bandMap`: faces and walks.
* `Disc.exists_walk_some`, `Disc.face_eq_none_iff`: the triangles and the outer cell.
* `Disc.component_bandMap_eq`, `Disc.componentEulerChar_bandMap`: the map is a sphere.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

open StringNet (walk)

variable {U : Type t} [DecidableEq U]

/-- A dart of a set of triangles: two different vertices of one triangle, in order. -/
abbrev BandDart (D : Finset (Finset U)) : Type t :=
  {p : U × U // p.1 ≠ p.2 ∧ ∃ T ∈ D, p.1 ∈ T ∧ p.2 ∈ T}

instance instFiniteBandDart (D : Finset (Finset U)) : Finite (BandDart D) :=
  Finite.of_injective
    (fun p : BandDart D => (⟨p.1, Finset.mem_product.2
      ⟨mem_discVertices.2 (p.2.2.imp fun _ h => ⟨h.1, h.2.1⟩),
        mem_discVertices.2 (p.2.2.imp fun _ h => ⟨h.1, h.2.2⟩)⟩⟩ :
      ↥(discVertices D ×ˢ discVertices D)))
    fun _ _ h => Subtype.ext (congrArg (fun q : ↥(discVertices D ×ˢ discVertices D) => q.1) h)

namespace Disc

variable {w : List U} {D : Finset (Finset U)} (hd : Disc w D)

/-- Cyclic orders of the triangles in the sense of the rim. -/
def order : Finset U → List U :=
  hd.exists_isOriented.choose

theorem isOriented_order : IsOriented w D hd.order :=
  hd.exists_isOriented.choose_spec

/-- The cyclic order of a face: the rim backwards, or the triangle in the sense of the rim. -/
def cell : Option {T // T ∈ D} → List U
  | none => w.reverse
  | some T => hd.order T.1

theorem nodup_cell (f : Option {T // T ∈ D}) : (hd.cell f).Nodup := by
  cases f with
  | none => exact List.nodup_reverse.2 hd.nodup
  | some T =>
    obtain ⟨x, y, z, hn, e, -⟩ := hd.isOriented_order.exists_eq T.1 T.2
    show (hd.order T.1).Nodup
    rw [e]
    exact hn

theorem two_le_length_cell (f : Option {T // T ∈ D}) : 2 ≤ (hd.cell f).length := by
  cases f with
  | none => simpa [cell] using (Nat.le_of_succ_le hd.three_le_length)
  | some T =>
    obtain ⟨x, y, z, -, e, -⟩ := hd.isOriented_order.exists_eq T.1 T.2
    simp [cell, e]

/-- A side of a face is a dart. -/
theorem isDart_of_mem {f : Option {T // T ∈ D}} {p : U × U} (h : p ∈ sides (hd.cell f)) :
    p.1 ≠ p.2 ∧ ∃ T ∈ D, p.1 ∈ T ∧ p.2 ∈ T := by
  refine ⟨ne_of_mem_sides (hd.nodup_cell f) (hd.two_le_length_cell f) h, ?_⟩
  cases f with
  | none =>
    obtain ⟨T, hT, h₁, h₂⟩ := hd.exists_mem_side ((mem_sides_reverse w).1 h)
    exact ⟨T, hT, h₂, h₁⟩
  | some T =>
    obtain ⟨h₁, h₂, -⟩ := hd.isOriented_order.mem_of_mem T.2 h
    exact ⟨T.1, T.2, h₁, h₂⟩

theorem existsUnique_cell (d : BandDart D) : ∃! f, d.1 ∈ sides (hd.cell f) := by
  have hσ := hd.isOriented_order
  obtain ⟨hne, T, hT, h₁, h₂⟩ := d.2
  have hroot : d.1 ∈ sides w.reverse ↔ d.1.swap ∈ sides w := mem_sides_reverse w
  rcases hσ.exists_side T hT _ h₁ _ h₂ hne with e | ⟨S, hS, e⟩
  · refine ⟨none, hroot.2 e, fun f hf => ?_⟩
    cases f with
    | none => rfl
    | some S => exact absurd e (hσ.swap_notMem S.1 S.2 d.1 hf)
  · refine ⟨some ⟨S, hS⟩, e, fun f hf => ?_⟩
    cases f with
    | none => exact absurd (hroot.1 hf) (hσ.swap_notMem S hS d.1 e)
    | some R => exact congrArg some (Subtype.ext (hσ.eq_of_mem R.1 R.2 S hS d.1 hf e))

/-- The face to the left of a dart. -/
def bandFace (d : BandDart D) : Option {T // T ∈ D} :=
  (hd.existsUnique_cell d).choose

theorem bandFace_eq_iff {d : BandDart D} {f : Option {T // T ∈ D}} :
    hd.bandFace d = f ↔ d.1 ∈ sides (hd.cell f) :=
  ⟨fun e => e ▸ (hd.existsUnique_cell d).choose_spec.1,
    fun h => ((hd.existsUnique_cell d).choose_spec.2 f h).symm⟩

theorem existsUnique_next (d : BandDart D) :
    ∃! e : BandDart D, e.1.1 = d.1.2 ∧ hd.bandFace e = hd.bandFace d := by
  have h := hd.bandFace_eq_iff.1 (Eq.refl (hd.bandFace d))
  obtain ⟨j, hj⟩ := (exists_mem_sides (mem_of_mem_sides h).2).1
  refine ⟨⟨(d.1.2, j), hd.isDart_of_mem hj⟩, ⟨rfl, hd.bandFace_eq_iff.2 hj⟩,
    fun e he => Subtype.ext ?_⟩
  exact sides_inj (hd.nodup_cell _) (hd.bandFace_eq_iff.1 he.2) hj (Or.inl he.1)

/-- The next dart along the boundary of a face. -/
def bandNext : Equiv.Perm (BandDart D) :=
  Equiv.ofBijective (fun d => (hd.existsUnique_next d).choose)
    (Finite.injective_iff_bijective.1 fun d d' e => by
      obtain ⟨h₁, h₂⟩ := (hd.existsUnique_next d).choose_spec.1
      obtain ⟨h₁', h₂'⟩ := (hd.existsUnique_next d').choose_spec.1
      have e₁ : hd.bandFace d = hd.bandFace d' :=
        h₂.symm.trans ((congrArg hd.bandFace e).trans h₂')
      have e₂ : d.1.2 = d'.1.2 :=
        h₁.symm.trans ((congrArg (fun x : BandDart D => x.1.1) e).trans h₁')
      exact Subtype.ext (sides_inj (hd.nodup_cell _) (hd.bandFace_eq_iff.1 rfl)
        (hd.bandFace_eq_iff.1 e₁.symm) (Or.inr e₂)))

theorem bandNext_spec (d : BandDart D) :
    (hd.bandNext d).1.1 = d.1.2 ∧ hd.bandFace (hd.bandNext d) = hd.bandFace d :=
  (hd.existsUnique_next d).choose_spec.1

theorem bandNext_eq {d e : BandDart D} (h₁ : e.1.1 = d.1.2)
    (h₂ : hd.bandFace e = hd.bandFace d) : hd.bandNext d = e :=
  ((hd.existsUnique_next d).choose_spec.2 e ⟨h₁, h₂⟩).symm

/-- The other end of an edge. -/
def bandFlip : Equiv.Perm (BandDart D) :=
  Function.Involutive.toPerm
    (fun d => ⟨d.1.swap, d.2.1.symm, d.2.2.imp fun _ h => ⟨h.1, h.2.2, h.2.1⟩⟩)
    fun d => Subtype.ext d.1.swap_swap

theorem inv_rot_apply (d : BandDart D) :
    (bandFlip (D := D) * hd.bandNext⁻¹)⁻¹ d = hd.bandNext (bandFlip d) := by
  rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
  rfl

omit [DecidableEq U] in
theorem apply_eq_of_sameCycle {X α : Type*} [Finite X] {s : Equiv.Perm X} (g : X → α)
    (hg : ∀ x, g (s x) = g x) {x y : X} (h : s.SameCycle x y) : g x = g y := by
  obtain ⟨i, -, rfl⟩ := h.exists_pow_eq'
  clear h
  induction i with
  | zero => rfl
  | succ i ih => exact ih.trans (by rw [pow_succ', Equiv.Perm.mul_apply, hg])

/-- Consecutive darts of one face are in one cycle. -/
theorem sameCycle_of_pairs {f : Option {T // T ∈ D}} : ∀ {L : List U} (d : BandDart D),
    (∀ p ∈ pairs L, p ∈ sides (hd.cell f)) → (pairs L).head? = some d.1 →
    ∀ e : BandDart D, e.1 ∈ pairs L → hd.bandNext.SameCycle d e
  | a :: b :: l, d, hL, hh, e, he => by
    obtain ⟨d, hd'⟩ := d
    simp only [pairs_cons_cons, List.head?_cons, Option.some.injEq] at hh
    subst hh
    rcases List.mem_cons.1 he with h | h
    · exact (show (⟨(a, b), hd'⟩ : BandDart D) = e from Subtype.ext h.symm) ▸
        Equiv.Perm.SameCycle.refl _ _
    · cases l with
      | nil => exact absurd h List.not_mem_nil
      | cons c l =>
        have hbc : (b, c) ∈ sides (hd.cell f) := hL _ (by simp [pairs_cons_cons])
        have hn : hd.bandNext ⟨(a, b), hd'⟩ = ⟨(b, c), hd.isDart_of_mem hbc⟩ :=
          hd.bandNext_eq rfl ((hd.bandFace_eq_iff.2 hbc).trans
            (hd.bandFace_eq_iff.2 (hL (a, b) (by simp [pairs_cons_cons]))).symm)
        refine Equiv.Perm.sameCycle_apply_left.1 ?_
        rw [hn]
        exact sameCycle_of_pairs (L := b :: c :: l) _
          (fun p hp => hL p (List.mem_cons_of_mem _ hp)) (by simp [pairs_cons_cons]) e h
  | [_], _, _, hh, _, _ => by simp [pairs_singleton] at hh
  | [], _, _, hh, _, _ => by simp [pairs_nil] at hh

/-- The darts of one face are one cycle. -/
theorem sameCycle_of_bandFace_eq {d e : BandDart D} (h : hd.bandFace d = hd.bandFace e) :
    hd.bandNext.SameCycle d e := by
  set f := hd.bandFace e
  obtain ⟨a, b, l, hl⟩ : ∃ a b l, hd.cell f = a :: b :: l := by
    have := hd.two_le_length_cell f
    match hd.cell f, this with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hsides : sides (hd.cell f) = pairs (a :: b :: l ++ [a]) := by rw [hl]; rfl
  have h₀ : (a, b) ∈ sides (hd.cell f) := by simp [hsides, pairs_cons_cons]
  have key : ∀ x : BandDart D, x.1 ∈ sides (hd.cell f) →
      hd.bandNext.SameCycle ⟨(a, b), hd.isDart_of_mem h₀⟩ x := fun x hx =>
    hd.sameCycle_of_pairs (f := f) (L := a :: b :: l ++ [a]) _ (fun p hp => hsides ▸ hp)
      (by simp [pairs_cons_cons]) x (hsides ▸ hx)
  exact (key d (hd.bandFace_eq_iff.1 h)).symm.trans (key e (hd.bandFace_eq_iff.1 rfl))

/-- A triangle turns the darts at one of its vertices into one another. -/
theorem sameCycle_of_linked {x y z : U} (h : Linked D x y z) (hy : x ≠ y ∧ ∃ T ∈ D, x ∈ T ∧ y ∈ T)
    (hz : x ≠ z ∧ ∃ T ∈ D, x ∈ T ∧ z ∈ T) :
    (bandFlip * hd.bandNext⁻¹).SameCycle (⟨(x, y), hy⟩ : BandDart D) ⟨(x, z), hz⟩ := by
  obtain ⟨T, hT, hxT, hyT, hzT, hyx, hzx⟩ := h
  by_cases hyz : y = z
  · subst hyz
    exact Equiv.Perm.SameCycle.refl _ _
  have key : ∀ (p q : U) (hp : x ≠ p ∧ ∃ T ∈ D, x ∈ T ∧ p ∈ T)
      (hq : x ≠ q ∧ ∃ T ∈ D, x ∈ T ∧ q ∈ T), (p, x) ∈ sides (hd.order T) →
      (x, q) ∈ sides (hd.order T) →
      (bandFlip * hd.bandNext⁻¹).SameCycle (⟨(x, p), hp⟩ : BandDart D) ⟨(x, q), hq⟩ :=
    fun p q hp hq h₁ h₂ => by
      rw [← Equiv.Perm.sameCycle_inv]
      refine Equiv.Perm.sameCycle_apply_left.1 ?_
      rw [inv_rot_apply, hd.bandNext_eq (d := bandFlip ⟨(x, p), hp⟩) (e := ⟨(x, q), hq⟩) rfl
        ((hd.bandFace_eq_iff (f := some ⟨T, hT⟩).2 h₂).trans
          (hd.bandFace_eq_iff (f := some ⟨T, hT⟩).2 h₁).symm)]
  obtain ⟨a, b, c, hn, e, rfl⟩ := hd.isOriented_order.exists_eq T hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT hzT
  have horient : ((y, x) ∈ sides (hd.order {a, b, c}) ∧ (x, z) ∈ sides (hd.order {a, b, c})) ∨
      ((z, x) ∈ sides (hd.order {a, b, c}) ∧ (x, y) ∈ sides (hd.order {a, b, c})) := by
    simp only [e, sides_triangle, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
    grind
  rcases horient with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [key y z hy hz h₁ h₂, (key z y hz hy h₁ h₂).symm]

/-- The darts at one vertex are one cycle. -/
theorem sameCycle_of_fst_eq {d e : BandDart D} (h : d.1.1 = e.1.1) :
    (bandFlip * hd.bandNext⁻¹).SameCycle d e := by
  obtain ⟨⟨x, y⟩, hy⟩ := d
  obtain ⟨⟨x', z⟩, hz⟩ := e
  obtain rfl : x = x' := h
  let N : U → Prop := fun y => x ≠ y ∧ ∃ T ∈ D, x ∈ T ∧ y ∈ T
  have key : ∀ p q, Relation.EqvGen (Linked D x) p q → (N p ↔ N q) ∧ ∀ hp : N p, ∀ hq : N q,
      (bandFlip * hd.bandNext⁻¹).SameCycle (⟨(x, p), hp⟩ : BandDart D) ⟨(x, q), hq⟩ := by
    intro p q hpq
    induction hpq with
    | rel p q h =>
      refine ⟨?_, fun hp hq => hd.sameCycle_of_linked h hp hq⟩
      obtain ⟨T, hT, hxT, hpT, hqT, hpx, hqx⟩ := h
      exact ⟨fun _ => ⟨hqx.symm, T, hT, hxT, hqT⟩, fun _ => ⟨hpx.symm, T, hT, hxT, hpT⟩⟩
    | refl p => exact ⟨Iff.rfl, fun _ _ => Equiv.Perm.SameCycle.refl _ _⟩
    | symm p q _ ih => exact ⟨ih.1.symm, fun hp hq => (ih.2 hq hp).symm⟩
    | trans p q r _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hp hr => (ih.2 hp (ih.1.1 hp)).trans (ih'.2 (ih.1.1 hp) hr)⟩
  exact (key y z (hd.eqvGen_link hy.2 hz.2 hy.1.symm hz.1.symm)).2 hy hz

/-- The ends and the edge of a dart agree exactly when the darts are equal or opposite. -/
theorem pair_eq_iff {d e : BandDart D} :
    ({d.1.1, d.1.2} : Finset U) = {e.1.1, e.1.2} ↔ e = d ∨ e = bandFlip d := by
  constructor
  · intro h
    have h₁ : e.1.1 ∈ ({d.1.1, d.1.2} : Finset U) := by simp [h]
    have h₂ : e.1.2 ∈ ({d.1.1, d.1.2} : Finset U) := by simp [h]
    simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    have := e.2.1
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) this
    · exact Or.inl (Subtype.ext (Prod.ext h₁ h₂))
    · exact Or.inr (Subtype.ext (Prod.ext h₁ h₂))
    · exact absurd (h₁.trans h₂.symm) this
  · rintro (rfl | rfl)
    · rfl
    · exact Finset.pair_comm _ _

/-- **The cell decomposition of the sphere from a disc and one outer cell.** -/
def bandMap :
    CombinatorialMapB (BandDart D) ↥(discVertices D) ↥(discEdges D) (Option {T // T ∈ D}) where
  rot := bandFlip * hd.bandNext⁻¹
  flip := bandFlip
  vert d := ⟨d.1.1, mem_discVertices.2 (d.2.2.imp fun _ h => ⟨h.1, h.2.1⟩)⟩
  edge d := ⟨{d.1.1, d.1.2}, (pair_mem_discEdges d.2.1).2 d.2.2⟩
  face := hd.bandFace
  flip_flip d := Subtype.ext d.1.swap_swap
  flip_ne d e := d.2.1 (congrArg (fun x : BandDart D => x.1.2) e)
  vert_surjective := fun ⟨x, hx⟩ => by
    obtain ⟨T, hT, hxT⟩ := mem_discVertices.1 hx
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_ne (by rw [hd.card_eq hT]; decide) x
    exact ⟨⟨(x, y), hyx.symm, T, hT, hxT, hy⟩, rfl⟩
  edge_surjective := fun ⟨s, hs⟩ => by
    obtain ⟨T, hT, hs⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.1 hs
    obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 hc
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hsub
    exact ⟨⟨(p, q), hpq, T, hT, hsub⟩, rfl⟩
  face_surjective f := by
    have hl : hd.cell f ≠ [] := fun e => by simpa [e] using hd.two_le_length_cell f
    obtain ⟨⟨j, hj⟩, -⟩ := exists_mem_sides (List.head_mem hl)
    exact ⟨⟨_, hd.isDart_of_mem hj⟩, hd.bandFace_eq_iff.2 hj⟩
  vert_eq_iff d e := by
    refine ⟨fun h => hd.sameCycle_of_fst_eq (congrArg Subtype.val h), fun h => Subtype.ext ?_⟩
    refine apply_eq_of_sameCycle (fun x : BandDart D => x.1.1) (fun x => ?_) h
    have := (hd.bandNext_spec (hd.bandNext⁻¹ x)).1
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this
    exact this.symm
  edge_eq_iff d e := Subtype.ext_iff.trans pair_eq_iff
  face_eq_iff d e := by
    rw [show (bandFlip * hd.bandNext⁻¹)⁻¹ * bandFlip = hd.bandNext by
      rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]]
    exact ⟨hd.sameCycle_of_bandFace_eq,
      apply_eq_of_sameCycle hd.bandFace fun x => (hd.bandNext_spec x).2⟩

@[simp]
theorem bandMap_flip_val (d : BandDart D) : (hd.bandMap.flip d).1 = d.1.swap :=
  rfl

@[simp]
theorem bandMap_vert_val (d : BandDart D) : (hd.bandMap.vert d).1 = d.1.1 :=
  rfl

/-- **The darts of a face are the sides of its cell.** -/
theorem bandMap_face_eq_iff {d : BandDart D} {f : Option {T // T ∈ D}} :
    hd.bandMap.face d = f ↔ d.1 ∈ sides (hd.cell f) :=
  hd.bandFace_eq_iff

/-- **The outer cell lies left of exactly the sides of the rim read backwards.** -/
theorem face_eq_none_iff {d : BandDart D} :
    hd.bandMap.face d = none ↔ d.1.swap ∈ sides w :=
  hd.bandFace_eq_iff.trans (mem_sides_reverse w)

/-- Consecutive pairs in one face are listed by iterating the next dart. -/
theorem map_iterate_bandNext {f : Option {T // T ∈ D}} : ∀ {L : List U} (d : BandDart D),
    (∀ p ∈ pairs L, p ∈ sides (hd.cell f)) → (pairs L).head? = some d.1 →
    (List.iterate hd.bandNext d (pairs L).length).map Subtype.val = pairs L
  | a :: b :: [], d, _, hh => by simpa [pairs_cons_cons, pairs_singleton] using hh.symm
  | a :: b :: c :: l, d, hL, hh => by
    have hbc : (b, c) ∈ sides (hd.cell f) := hL _ (by simp [pairs_cons_cons])
    simp only [pairs_cons_cons, List.head?_cons, Option.some.injEq] at hh
    have hn : hd.bandNext d = ⟨(b, c), hd.isDart_of_mem hbc⟩ :=
      hd.bandNext_eq (by simp [← hh]) ((hd.bandFace_eq_iff.2 hbc).trans
        (hd.bandFace_eq_iff.2 (hh ▸ hL (a, b) (by simp [pairs_cons_cons]))).symm)
    rw [pairs_cons_cons a b (c :: l), List.length_cons, List.iterate, List.map_cons, ← hh, hn,
      map_iterate_bandNext (L := b :: c :: l) _ (fun p hp => hL p (List.mem_cons_of_mem _ hp))
        (by simp [pairs_cons_cons])]
  | [_], _, _, hh => by simp [pairs_singleton] at hh
  | [], _, _, hh => by simp [pairs_nil] at hh

/-- **The walk along a face** from a dart lists the sides of any cyclic list of its vertices that
starts with the dart. -/
theorem map_walk_bandMap {f : Option {T // T ∈ D}} {u v : U} {l : List U}
    (hn : (u :: v :: l).Nodup) (hl : ∀ p ∈ sides (u :: v :: l), p ∈ sides (hd.cell f))
    (d : BandDart D) (hd₀ : d.1 = (u, v)) :
    (walk hd.bandMap d).map Subtype.val = sides (u :: v :: l) := by
  set φ := hd.bandNext
  let L := u :: v :: l
  have hL : pairs (L ++ [u] ++ [v]) = sides L ++ [(u, v)] := by
    rw [show L ++ [u] ++ [v] = L ++ u :: [v] by simp, pairs_append_cons, pairs_cons_cons,
      pairs_singleton]
    rfl
  have hlen : (sides L).length = L.length := by
    rw [← List.length_map (as := sides L) Prod.fst, map_fst_sides]
  have key := hd.map_iterate_bandNext (f := f) (L := L ++ [u] ++ [v]) d
    (fun p hp => by
      rw [hL, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      exacts [hl p hp, hl _ (by simp [sides_cons_cons])])
    (by rw [hL, hd₀]; simp [L, sides_cons_cons])
  rw [hL, List.length_append, List.length_singleton, hlen] at key
  have hget : ∀ i, ∀ hi : i < (sides L).length, ((⇑φ)^[i] d).1 = (sides L)[i] := fun i hi => by
    have := List.getElem_of_eq key (i := i) (by simp; omega)
    rw [List.getElem_map, List.getElem_iterate, List.getElem_append_left hi] at this
    exact this
  have hper : (⇑φ)^[L.length] d = d := Subtype.ext <| by
    have := List.getElem_of_eq key (i := L.length) (by simp)
    rw [List.getElem_map, List.getElem_iterate, List.getElem_append_right (by omega)] at this
    exact this.trans (by simp [hlen, hd₀])
  have hφ : (hd.bandMap.rot⁻¹ * hd.bandMap.flip) = φ := by
    show (bandFlip * φ⁻¹)⁻¹ * bandFlip = φ
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  rw [StringNet.walk_eq_iterate hd.bandMap (n := L.length) (by simp [L]) (by rw [hφ]; exact hper)
    (fun m hm hm0 e => ?_), hφ]
  · refine List.ext_getElem (by simp [hlen, L]) fun i h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_iterate]
    exact hget i h₂
  · rw [hφ] at e
    have hnd : (sides L).Nodup := List.Nodup.of_map Prod.fst (by rw [map_fst_sides]; exact hn)
    have h₁ := hget m (by omega)
    rw [e, ← Function.iterate_zero_apply (⇑φ) d, hget 0 (by omega)] at h₁
    exact hm0.ne ((hnd.getElem_inj_iff).1 h₁)

/-- **The walk round a triangle.** -/
theorem exists_walk_some {T : {T // T ∈ D}} {d : BandDart D}
    (h : hd.bandMap.face d = some T) :
    ∃ z, T.1 = {d.1.1, d.1.2, z} ∧ [d.1.1, d.1.2, z].Nodup ∧
      (walk hd.bandMap d).map Subtype.val = [d.1, (d.1.2, z), (z, d.1.1)] := by
  obtain ⟨a, b, c, hn, e, hT⟩ := hd.isOriented_order.exists_eq T.1 T.2
  have hcell : hd.cell (some T) = [a, b, c] := e
  have hm := hd.bandFace_eq_iff.1 h
  rw [hcell, sides_triangle] at hm
  have main : ∀ x y z, [x, y, z].Nodup → d.1 = (x, y) →
      (∀ p ∈ sides [x, y, z], p ∈ sides (hd.cell (some T))) → T.1 = {x, y, z} →
      ∃ z, T.1 = {d.1.1, d.1.2, z} ∧ [d.1.1, d.1.2, z].Nodup ∧
        (walk hd.bandMap d).map Subtype.val = [d.1, (d.1.2, z), (z, d.1.1)] :=
    fun x y z hn hxy hs hT => by
      refine ⟨z, ?_, ?_, ?_⟩
      · rw [hT, hxy]
      · rwa [hxy]
      · rw [hd.map_walk_bandMap hn hs d hxy, hxy]
        rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  rcases hm with hm | hm | hm
  · exact main a b c (by simp [hn]) hm (fun p hp => hcell ▸ hp) hT
  · exact main b c a (by simp [List.nodup_cons]; grind) hm
      (fun p hp => by simp [hcell, sides_triangle] at hp ⊢; tauto) (hT.trans (by ext; simp; tauto))
  · exact main c a b (by simp [List.nodup_cons]; grind) hm
      (fun p hp => by simp [hcell, sides_triangle] at hp ⊢; tauto) (hT.trans (by ext; simp; tauto))

/-- **The map is connected.** -/
theorem component_bandMap_eq (d e : BandDart D) :
    hd.bandMap.component e = hd.bandMap.component d := by
  let g : U → Prop := fun x => ∃ f : BandDart D, f.1.1 = x ∧
    hd.bandMap.component f = hd.bandMap.component d
  have hg : ∀ T ∈ D, ∀ x ∈ T, ∀ y ∈ T, g x = g y := fun T hT x hx y hy => by
    rcases eq_or_ne x y with rfl | hxy
    · rfl
    have step : ∀ {x y : U}, x ∈ T → y ∈ T → x ≠ y → g x → g y :=
      fun {x y} hx hy hxy ⟨f, hf, hc⟩ => by
        let p : BandDart D := ⟨(x, y), hxy, T, hT, hx, hy⟩
        refine ⟨hd.bandMap.flip p, rfl, ?_⟩
        rw [CombinatorialMapB.component_flip, ← hc]
        exact CombinatorialMapB.component_eq_of_vert_eq (Subtype.ext hf.symm)
    exact propext ⟨step hx hy hxy, step hy hx hxy.symm⟩
  have h := hd.apply_eq_apply g hg (x := d.1.1) (y := e.1.1)
    (d.2.2.imp fun _ h => ⟨h.1, h.2.1⟩) (e.2.2.imp fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨f, hf, hc⟩ := h.mp ⟨d, rfl, rfl⟩
  rw [← hc]
  exact CombinatorialMapB.component_eq_of_vert_eq (Subtype.ext hf.symm)

/-- **The map is a sphere.** -/
theorem componentEulerChar_bandMap (d : BandDart D) :
    hd.bandMap.componentEulerChar (hd.bandMap.component d) = 2 := by
  have huniv : {e | hd.bandMap.component e = hd.bandMap.component d} = Set.univ :=
    Set.eq_univ_of_forall fun e => hd.component_bandMap_eq d e
  have := hd.card_discVertices_add_card
  simp only [CombinatorialMapB.componentEulerChar, huniv, Set.image_univ,
    hd.bandMap.vert_surjective.range_eq, hd.bandMap.edge_surjective.range_eq,
    hd.bandMap.face_surjective.range_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_option]
  omega

end Disc

end ShortProofs.TuraevViroExtended.DiscMoves
