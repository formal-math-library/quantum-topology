/-
The turns of a spine in a part of a closed surface and in the whole.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.RimTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlidTurns

/-!
# Turns in a part of a surface

Let a surface have the vertices of a part among its own, the triangles of the part with their
orientations and no further simplices on them.  Where a turn of a spine in the part starts at a
dart with a triangle to its left, it is a turn in the surface.  A side of a disc of the part all
whose triangles in the surface come from the part is a side of a disc there, and a closed list
of sides of discs is the boundary of one.  At a point with three spine darts one turn gives the
other two.

## Main definitions

* `IsTurnPart S S₁ i`: the part.

## Main results

* `IsTurnPart.isNextIn`, `IsTurnPart.isChain_isNextIn`: **the turns.**
* `IsTurnPart.exists_disc`, `walk_eq_of_discs`: the discs.
* `IsNextIn.of_triple`: three spine darts at a point.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open PreAbstractSimplicialComplex StringNet Function

section Turns

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ : Set E}

/-- A spine dart has a next one. -/
theorem exists_isNextIn {x : D} (hx : M.edge x ∈ Γ) :
    ∃ y, IsNextIn M Γ x y ∧ M.edge y ∈ Γ := by
  classical
  have hex : ∃ n, M.edge (M.rot^[n + 1] x) ∈ Γ := by
    obtain ⟨m, hm⟩ : ∃ m, M.rot^[m + 1] x = x := by
      refine ⟨orderOf M.rot - 1, ?_⟩
      rw [Nat.sub_add_cancel (orderOf_pos M.rot), Equiv.Perm.iterate_eq_pow, pow_orderOf_eq_one]
      rfl
    exact ⟨m, hm.symm ▸ hx⟩
  exact ⟨_, ⟨Nat.find hex, rfl, fun m hm => Nat.find_min hex hm⟩, Nat.find_spec hex⟩

/-- Spine darts that the turns carry into each other are all those at their point. -/
theorem mem_of_closed_turns {Z : Set D} {x z : D} (hx : x ∈ Z)
    (hZ : ∀ a ∈ Z, ∃ b ∈ Z, IsNextIn M Γ a b) (hz : M.vert z = M.vert x)
    (hzΓ : M.edge z ∈ Γ) : z ∈ Z := by
  obtain ⟨m, hm⟩ := ((M.vert_eq_iff _ _).1 hz.symm).exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hm
  clear hz
  induction m using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    rcases m with _ | m
    · exact (show z = x from hm.symm) ▸ hx
    obtain ⟨b, hb, n, hn, hoff⟩ := hZ x hx
    rcases lt_or_ge m n with h | h
    · exact absurd (hm ▸ hzΓ) (hoff m h)
    · refine ih (m - n) (by omega) hb ?_
      rw [← hn, ← Function.iterate_add_apply, show m - n + (n + 1) = m + 1 by omega]
      exact hm

/-- **Three spine darts at a point**: one turn gives the other two. -/
theorem IsNextIn.of_triple {a b c : D} (h : IsNextIn M Γ a b) (hc : M.vert c = M.vert a)
    (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (ha : M.edge a ∈ Γ) (hb : M.edge b ∈ Γ)
    (hcΓ : M.edge c ∈ Γ)
    (honly : ∀ z, M.vert z = M.vert a → M.edge z ∈ Γ → z = a ∨ z = b ∨ z = c) :
    IsNextIn M Γ b c ∧ IsNextIn M Γ c a := by
  have hclosed : ∀ {x}, x ∈ ({a, b} : Set D) → IsNextIn M Γ b x → False := fun {x} hx hbx => by
    have := mem_of_closed_turns (Z := {a, b}) (Set.mem_insert a _)
      (fun y hy => by
        rcases hy with rfl | rfl
        exacts [⟨b, by simp, h⟩, ⟨x, hx, hbx⟩]) hc hcΓ
    rcases this with e | e
    exacts [hca e, hcb e]
  obtain ⟨x, hbx, hxΓ⟩ := exists_isNextIn hb
  have hbc : IsNextIn M Γ b c := by
    rcases honly x (hbx.vert_eq.trans h.vert_eq) hxΓ with rfl | rfl | rfl
    exacts [(hclosed (by simp) hbx).elim, (hclosed (by simp) hbx).elim, hbx]
  obtain ⟨y, hcy, hyΓ⟩ := exists_isNextIn hcΓ
  refine ⟨hbc, ?_⟩
  rcases honly y (hcy.vert_eq.trans hc) hyΓ with rfl | rfl | rfl
  · exact hcy
  · exact absurd (hcy.left_unique h hcΓ ha) hca
  · exact absurd (hcy.left_unique hbc hcΓ hb) hcb

end Turns

variable {n n₁ : ℕ} {ι ι₁ : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K₁ : PreAbstractSimplicialComplex (Fin n₁)}
  {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}

/-- The map `i` of vertices carries the complex of `S₁` increasingly to a full subcomplex of
that of `S`, the positive triangles to positive ones. -/
structure IsTurnPart (S : _root_.TuraevViro.DiscClosure K P v)
    (S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁) (i : Fin n₁ → Fin n) : Prop where
  /-- The map increases. -/
  strictMono : StrictMono i
  /-- Simplices go to simplices. -/
  image_mem : ∀ s ∈ K₁.faces, s.image i ∈ K.faces
  /-- The orientation is kept. -/
  orientation : ∀ t : K₁.OrdTriangle,
    ![i t.1.1, i t.1.2.1, i t.1.2.2] ∈ P ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁
  /-- The subcomplex is full. -/
  full : ∀ s : Finset (Fin n₁), s.image i ∈ K.faces → s ∈ K₁.faces

variable {S : _root_.TuraevViro.DiscClosure K P v}
  {S₁ : _root_.TuraevViro.DiscClosure K₁ P₁ v₁} {i : Fin n₁ → Fin n} (h : IsTurnPart S S₁ i)

namespace IsTurnPart

/-- The dart of the surface at a dart of the part. -/
def dart (d : K₁.Dart) : K.Dart :=
  ⟨(i d.1.1, i d.1.2), fun e => d.2.1 (h.strictMono.injective e),
    by simpa using h.image_mem _ d.2.2⟩

/-- The values of the dart. -/
@[simp] theorem dart_val (d : K₁.Dart) : (h.dart d).1 = (i d.1.1, i d.1.2) := rfl

/-- Different darts of the part stay different. -/
theorem dart_injective : Injective h.dart := fun d d' e => by
  have := congrArg Subtype.val e
  simp only [dart_val, Prod.mk.injEq] at this
  exact Subtype.ext (Prod.ext (h.strictMono.injective this.1) (h.strictMono.injective this.2))

/-- Reversing. -/
theorem flip_dart (d : K₁.Dart) : S.toMap.flip (h.dart d) = h.dart (S₁.toMap.flip d) :=
  Subtype.ext rfl

include h in
open Classical in
/-- The sides of a triangle of the part are those of its image. -/
private theorem dart_side (t : K₁.OrdTriangle) :
    ∃ t' : K.OrdTriangle, t'.1 = (i t.1.1, i t.1.2.1, i t.1.2.2) ∧
      ∀ m, h.dart (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁)) m) =
        t'.side (decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P)) m := by
  let t' : K.OrdTriangle := ⟨(i t.1.1, i t.1.2.1, i t.1.2.2), h.strictMono t.2.1,
    h.strictMono t.2.2.1, by simpa using h.image_mem _ t.2.2.2⟩
  refine ⟨t', rfl, fun m => ?_⟩
  rw [show decide (![t'.1.1, t'.1.2.1, t'.1.2.2] ∈ P) =
    decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁) from decide_eq_decide.2 (h.orientation t)]
  generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P₁) = b
  cases b <;> fin_cases m <;> exact Subtype.ext rfl

/-- Left of the image of a dart left of which is a triangle is a triangle. -/
theorem face_dart {d : K₁.Dart} {t : K₁.OrdTriangle} (hd : S₁.toMap.face d = Sum.inl t) :
    ∃ t', S.toMap.face (h.dart d) = Sum.inl t' := by
  obtain ⟨t, m, rfl⟩ := ShortProofs.TuraevViro.isTriangleSide_of_face S₁ hd
  obtain ⟨t', -, ht'⟩ := h.dart_side t
  exact ⟨t', (congrArg S.toMap.face (ht' m)).trans
    (ShortProofs.TuraevViro.face_triangle_side S t' m)⟩

open Classical in
/-- The turn at a dart left of which is a triangle. -/
theorem rot_dart {d : K₁.Dart} {t : K₁.OrdTriangle} (hd : S₁.toMap.face d = Sum.inl t) :
    S.toMap.rot (h.dart d) = h.dart (S₁.toMap.rot d) := by
  obtain ⟨t, m, rfl⟩ := ShortProofs.TuraevViro.isTriangleSide_of_face S₁ hd
  obtain ⟨t', -, ht'⟩ := h.dart_side t
  have key : ∀ {n' : ℕ} {ι' : Type} {K' : PreAbstractSimplicialComplex (Fin n')}
      {P' : Set (Fin 3 → Fin n')} {v' : ι' → Fin n'}
      (S' : _root_.TuraevViro.DiscClosure K' P' v') (u : K'.OrdTriangle),
      S'.toMap.rot (u.side (decide (![u.1.1, u.1.2.1, u.1.2.2] ∈ P')) m) =
        S'.toMap.flip (u.side (decide (![u.1.1, u.1.2.1, u.1.2.2] ∈ P')) (m - 1)) := by
    intro n' ι' K' P' v' S' u
    have e := S'.next_side u (m - 1)
    rw [sub_add_cancel] at e
    exact (congrArg S'.rot e.symm).trans (Equiv.apply_symm_apply S'.rot _)
  rw [ht' m, key S t', ← ht' (m - 1), key S₁ t, h.flip_dart]

/-- **A turn of the part is a turn of the surface.** -/
theorem isNextIn {Γ : Set K.OrdEdge} {Γ₁ : Set K₁.OrdEdge} {x y : K₁.Dart}
    (hxy : IsNextIn S₁.toMap Γ₁ x y) (hx : ∃ t, S₁.toMap.face x = Sum.inl t)
    (hdisc : ∀ z c, S₁.toMap.face z = Sum.inr c → S₁.toMap.edge z ∈ Γ₁)
    (hΓ : ∀ z, S.toMap.edge (h.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁) :
    IsNextIn S.toMap Γ (h.dart x) (h.dart y) := by
  obtain ⟨k, hk, hoff⟩ := hxy
  have htri : ∀ m ≤ k, ∃ t, S₁.toMap.face (S₁.toMap.rot^[m] x) = Sum.inl t := fun m hm => by
    rcases m with _ | m
    · exact hx
    · rcases hf : S₁.toMap.face (S₁.toMap.rot^[m + 1] x) with t | c
      exacts [⟨t, rfl⟩, absurd (hdisc _ c hf) (hoff m hm)]
  have hiter : ∀ m ≤ k + 1, S.toMap.rot^[m] (h.dart x) = h.dart (S₁.toMap.rot^[m] x) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      obtain ⟨t, ht⟩ := htri m (by omega)
      rw [iterate_succ_apply', iterate_succ_apply', ih (by omega), h.rot_dart ht]
  exact ⟨k, (hiter _ le_rfl).trans (congrArg h.dart hk),
    fun m hm e => hoff m hm (hΓ _ (hiter (m + 1) (by omega) ▸ e))⟩

/-- **The turns along a list of darts of the part.** -/
theorem isChain_isNextIn {Γ : Set K.OrdEdge} {Γ₁ : Set K₁.OrdEdge} {L : List K₁.Dart}
    (hL : L.IsChain fun x y => IsNextIn S₁.toMap Γ₁ y (S₁.toMap.flip x))
    (htri : ∀ x ∈ L, ∃ t, S₁.toMap.face x = Sum.inl t)
    (hdisc : ∀ z c, S₁.toMap.face z = Sum.inr c → S₁.toMap.edge z ∈ Γ₁)
    (hΓ : ∀ z, S.toMap.edge (h.dart z) ∈ Γ → S₁.toMap.edge z ∈ Γ₁) :
    (L.map h.dart).IsChain fun x y => IsNextIn S.toMap Γ y (S.toMap.flip x) := by
  rw [List.isChain_map]
  refine hL.imp_of_mem_imp fun x y _ hy hxy => ?_
  rw [h.flip_dart]
  exact h.isNextIn hxy (htri y hy) hdisc hΓ

/-- **A side of a disc** all whose triangles in the surface come from the part is a side of a disc
of the surface. -/
theorem exists_disc {z : K₁.Dart} {c : ι₁} (hz : S₁.toMap.face z = Sum.inr c)
    (hown : ∀ w, ({i z.1.1, i z.1.2, w} : Finset (Fin n)) ∈ K.faces → w ∈ Set.range i) :
    ∃ c', S.toMap.face (h.dart z) = Sum.inr c' := by
  classical
  rcases hf : S.toMap.face (h.dart z) with t | c'
  swap
  · exact ⟨c', rfl⟩
  obtain ⟨t, m, hm⟩ := ShortProofs.TuraevViro.isTriangleSide_of_face S hf
  set T : Finset (Fin n) := {t.1.1, t.1.2.1, t.1.2.2} with hT
  have hends : i z.1.1 ∈ T ∧ i z.1.2 ∈ T := by
    have e : (i z.1.1, i z.1.2) =
        (t.side (decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P)) m).1 := by rw [hm]; rfl
    generalize decide (![t.1.1, t.1.2.1, t.1.2.2] ∈ P) = b at e
    cases b <;> fin_cases m <;>
      simp [OrdTriangle.side, Dart.swap, Prod.ext_iff] at e <;> simp [hT, e.1, e.2]
  have hrange : ∀ w ∈ T, w ∈ Set.range i := fun w hw => hown w <| by
    refine (K.isRelLowerSet_faces t.2.2.2).2 (fun x hx => ?_) ⟨i z.1.1, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hends.1, hends.2, hw]
  obtain ⟨a, ha⟩ := hrange t.1.1 (by simp [hT])
  obtain ⟨b, hb⟩ := hrange t.1.2.1 (by simp [hT])
  obtain ⟨d, hd⟩ := hrange t.1.2.2 (by simp [hT])
  let t₁ : K₁.OrdTriangle := ⟨(a, b, d), h.strictMono.lt_iff_lt.1 (ha ▸ hb ▸ t.2.1),
    h.strictMono.lt_iff_lt.1 (hb ▸ hd ▸ t.2.2.1),
    h.full _ (by simpa [ha, hb, hd] using t.2.2.2)⟩
  obtain ⟨t', ht'v, ht'⟩ := h.dart_side t₁
  obtain rfl : t' = t := Subtype.ext (ht'v.trans (by simp [t₁, ha, hb, hd]))
  have hzs : z = t₁.side (decide (![t₁.1.1, t₁.1.2.1, t₁.1.2.2] ∈ P₁)) m :=
    h.dart_injective (hm.symm.trans (ht' m).symm)
  rw [hzs] at hz
  exact Sum.inl_ne_inr ((ShortProofs.TuraevViro.face_triangle_side S₁ t₁ m).symm.trans hz) |>.elim

end IsTurnPart

/-- **The boundary of a disc**: sides of discs that follow each other and close up are the walk
of the disc whose marked vertex starts them. -/
theorem walk_eq_of_discs {L : List K.Dart} {x : K.Dart} (hhead : L.head? = some x)
    (hnd : L.Nodup) (hdisc : ∀ d ∈ L, ∃ c, S.toMap.face d = Sum.inr c)
    (hchain : L.IsChain fun d e => e.1.1 = d.1.2)
    (hclose : ∀ d ∈ L.getLast?, x.1.1 = d.1.2) {c : ι} (hv : v c = x.1.1) :
    S.toMap.face x = Sum.inr c ∧ walk S.toMap (S.base.1 (Sum.inr c)) = L := by
  have hbase : S.base.1 (Sum.inr c) = S.discBase c := rfl
  obtain ⟨c', hc'⟩ := hdisc x (List.mem_of_head? hhead)
  obtain rfl : S.discBase c = x := S.disc_vertex_inj _ _ c c' (S.face_discBase c) hc'
    ((S.vert_discBase c).trans hv)
  refine ⟨S.face_discBase c, ?_⟩
  have hstep : ∀ d ∈ L, ∀ e ∈ L, e.1.1 = d.1.2 →
      (S.toMap.rot⁻¹ * S.toMap.flip) d = e := fun d hd e he hde => by
    obtain ⟨a, ha⟩ := hdisc d hd
    obtain ⟨b, hb⟩ := hdisc e he
    refine S.disc_vertex_inj _ _ a b ((face_next S.toMap d).trans ha) hb ?_
    exact (vert_next S.toMap d).trans hde.symm
  rw [hbase, walk]
  refine iterate_minimalPeriod_eq_of_isChain _ hnd ?_ ?_ hhead
  · exact hchain.imp_of_mem_imp fun d e hd he hde => hstep d hd e he hde
  · obtain ⟨d, hd⟩ : ∃ d, L.getLast? = some d :=
      ⟨_, List.getLast?_eq_some_getLast fun e => by simp [e] at hhead⟩
    rw [hd, hhead, Option.map_some]
    exact congrArg some (hstep d (List.mem_of_getLast? hd) _ (List.mem_of_head? hhead)
      (hclose d hd))

end ShortProofs.TuraevViroExtended
