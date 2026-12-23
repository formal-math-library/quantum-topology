/-
Every system of a chord surface extends to a polygonal one; the Euler characteristic is intrinsic.
-/
import Canon.Lemmas.StableMappingClass.Chord.Moves

/-!
# Extension of systems and invariance of the Euler characteristic

If a chord of a system `S` crosses a polygonal system, the first arc that it meets from one of its
ends may be replaced by the two chords from that end to the ends of the arc: this lowers the
number of crossings with `S` and keeps faces minus arcs.  Hence every system lies in a polygonal
one and any two polygonal systems have the same faces minus arcs.

## Main definitions

* `eulerChar`: faces minus arcs.

## Main results

* `IsSystem.exists_polygonal`, `IsPolygonal.eulerChar_eq`.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E E' S : Set (Sym2 P)} {a b q u v x y : P}

/-- Faces minus arcs of a system. -/
noncomputable def eulerChar (H : Subgroup π) (Q : Set P) (E : Set (Sym2 P)) : ℤ :=
  (faceCount H Q E : ℤ) - arcCount H Q E

/-- The number of chords of `S` that cross a chord. -/
noncomputable def crossNumber (S : Set (Sym2 P)) (d : Sym2 P) : ℕ :=
  {c ∈ S | Crosses c d}.ncard

/-- An invariant part of a system is a system. -/
theorem IsSystem.of_subset (hE : IsSystem H Q E) (h : E' ⊆ E)
    (hinv : ∀ g ∈ H, ∀ c ∈ E', translate g c ∈ E') : IsSystem H Q E' where
  mem x y hc := hE.mem x y (h hc)
  ne x y hc := hE.ne x y (h hc)
  not_crosses c hc d hd := hE.not_crosses c (h hc) d (h hd)
  translate_mem := hinv
  finite_orbits := by
    obtain ⟨F, hF⟩ := hE.finite_orbits
    refine ⟨F, fun c hc => hF c (h hc)⟩

/-- The number of crossings is invariant. -/
theorem crossNumber_smul (hA : IsActing H Q) (hS : IsSystem H Q S) {g : π} (hg : g ∈ H)
    (hx : x ∈ Q) (hy : y ∈ Q) :
    crossNumber S (translate g s(x, y)) = crossNumber S s(x, y) := by
  refine Set.ncard_congr (fun c _ => translate g⁻¹ c) ?_ (fun c d _ _ h => ?_) fun c hc => ?_
  · rintro c ⟨hc, hcr⟩
    refine ⟨hS.translate_mem _ (H.inv_mem hg) c hc, ?_⟩
    induction c using Sym2.ind with
    | h u v =>
      have hu := hA.smul_mem _ (H.inv_mem hg) u (hS.mem u v hc)
      have hv := hA.smul_mem _ (H.inv_mem hg) v (hS.mem_right hc)
      rw [translate_mk, ← hA.crosses_translate_iff hg hu hv hx hy]
      simpa using hcr
  · rw [← translate_one (π := π) c, ← mul_inv_cancel g, translate_mul, h, ← translate_mul,
      mul_inv_cancel, translate_one]
  · obtain ⟨hc, hcr⟩ := hc
    refine ⟨translate g c, ⟨hS.translate_mem g hg c hc, ?_⟩, translate_inv_translate g c⟩
    induction c using Sym2.ind with
    | h u v => exact (hA.crosses_translate_iff hg (hS.mem u v hc) (hS.mem_right hc) hx hy).mpr hcr

/-- The first chord of `E` crossed by a chord, seen from one of its ends. -/
theorem exists_first_crossed (hE : IsPolygonal H Q E) (hx : x ∈ Q)
    (h : ∃ d ∈ E, Crosses d s(x, q)) :
    ∃ a b, s(a, b) ∈ E ∧ Between a q b ∧ Between b x a ∧ Unseparated E x a ∧
      Unseparated E x b := by
  obtain ⟨d, hd, hcr⟩ := h
  induction d using Sym2.ind with
  | h u v =>
    obtain ⟨n, hn⟩ : ∃ n, {c ∈ E | Crosses c s(x, u) ∨ Crosses c s(x, v)}.ncard = n := ⟨_, rfl⟩
    induction n using Nat.strong_induction_on generalizing u v with
    | _ n ih =>
      subst hn
      rw [crosses_mk] at hcr
      by_cases hu : Unseparated E x u ∧ Unseparated E x v
      · rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨v, u, Sym2.eq_swap ▸ hd, h2, h1, hu.2, hu.1⟩
        · exact ⟨u, v, hd, h1, h2, hu.1, hu.2⟩
      obtain ⟨c, hc, hxc⟩ : ∃ c ∈ E, Crosses c s(x, u) ∨ Crosses c s(x, v) := by
        simp only [Unseparated, not_and_or, not_forall, not_not] at hu
        rcases hu with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
        exacts [⟨c, hc, Or.inl h⟩, ⟨c, hc, Or.inr h⟩]
      induction c using Sym2.ind with
      | h r s =>
        have hnl := hE.toIsSystem.not_linked hc hd
        simp only [crosses_mk] at hxc
        have hrs : Linked r s x q := by
          rcases hxc with h | h
          · exact linked_of_nested hcr hnl (Or.inl h)
          · exact linked_of_nested hcr hnl (Or.inr h)
        refine ih _ ?_ r s hc (crosses_mk.mpr hrs) rfl
        have hfin : {c ∈ E | Crosses c s(x, u) ∨ Crosses c s(x, v)}.Finite :=
          ((hE.finite_crosses x hx u (hE.mem u v hd)).union
            (hE.finite_crosses x hx v (hE.mem_right hd))).subset
            fun c ⟨hc, h⟩ => h.imp (fun h => ⟨hc, h⟩) fun h => ⟨hc, h⟩
        refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨?_, s(r, s),
          ⟨hc, by simpa [crosses_mk] using hxc⟩, ?_⟩) hfin
        · rintro e ⟨he, her⟩
          refine ⟨he, ?_⟩
          induction e using Sym2.ind with
          | h p t =>
            simp only [crosses_mk] at her ⊢
            have hp := hE.toIsSystem.not_linked he hc
            rcases hxc with h | h
            · exact Or.inl (her.elim (fun k => linked_of_nested h hp (Or.inl k))
                fun k => linked_of_nested h hp (Or.inr k))
            · exact Or.inr (her.elim (fun k => linked_of_nested h hp (Or.inl k))
                fun k => linked_of_nested h hp (Or.inr k))
        · rintro ⟨-, h⟩
          simp only [crosses_mk] at h
          clear * - h
          grind [Linked, Between]

/-- Inserting an unseparated pair keeps faces minus arcs and adds at most its value to a sum. -/
theorem insertChord_bound (hQ : IsSurface H Q) (hE : IsPolygonal H Q E) (hx : x ∈ Q) (hy : y ∈ Q)
    (hne : x ≠ y) (hu : Unseparated E x y) {f : Sym2 P → ℕ}
    (hf : ∀ g ∈ H, ∀ c ∈ insertChord H E s(x, y), f (translate g c) = f c) :
    eulerChar H Q (insertChord H E s(x, y)) = eulerChar H Q E ∧
      arcSum H Q (insertChord H E s(x, y)) f ≤ arcSum H Q E f + f s(x, y) := by
  by_cases h : s(x, y) ∈ E
  · rw [insertChord_eq_self hE.translate_mem h]
    exact ⟨rfl, Nat.le_add_right _ _⟩
  have hE' := hE.isSystem_insertChord hQ.toIsActing hx hy hne hu
  have hes : IsEssential Q s(x, y) :=
    isEssential_of_notMem hE' hE.hasBoundary (mem_insertChord_self _) h
  refine ⟨?_, (arcSum_insertChord hQ.toIsActing hE.toIsSystem hes h hE' hf).le⟩
  obtain ⟨h1, h2⟩ := faceCount_insertChord hQ hE hx hy hne hu h hes
  simp only [eulerChar, h1, h2]
  push_cast
  ring

/-- The turns from a corner of a triangle stay in it. -/
theorem turn_triangle (hE : IsSystem H Q E) (hab : s(a, b) ∈ E) (hxa : s(x, a) ∈ E)
    (hxb : s(x, b) ∈ E) (h : Between b x a) {d : P × P}
    (hd : Relation.ReflTransGen (Turn E) (b, a) d) :
    d = (b, a) ∨ d = (x, b) ∨ d = (a, x) := by
  induction hd with
  | refl => exact Or.inl rfl
  | @tail c e _ ht ih =>
    have key : ∀ p r w, Between p w r → s(p, r) ∈ E → s(p, w) ∈ E → s(w, r) ∈ E →
        ∀ f, Turn E (p, r) f → f = (w, p) := by
      rintro p r w hb hpr hpw hwr f ⟨hf, h1, -, h2, h3⟩
      simp only at hf h1 h2 h3
      have k1 := h3 w hpw
      have k2 := hE.not_linked h1 hwr
      refine Prod.ext ?_ hf
      change f.1 = w
      clear * - k1 k2 h2 hb
      grind [Linked, Between]
    rcases ih with rfl | rfl | rfl
    · exact Or.inr (Or.inl (key b a x h (Sym2.eq_swap ▸ hab) (Sym2.eq_swap ▸ hxb) hxa e ht))
    · exact Or.inr (Or.inr (key x b a h.rotate hxb hxa hab e ht))
    · exact Or.inl (key a x b h.rotate.rotate (Sym2.eq_swap ▸ hxa) hab (Sym2.eq_swap ▸ hxb) e ht)

/-- A crossing of `S` can be traded for fewer, keeping faces minus arcs. -/
theorem exists_fewer_crossings (hQ : IsSurface H Q) (hE : IsPolygonal H Q E)
    (hS : IsSystem H Q S) (h : ∃ c ∈ S, ∃ d ∈ E, Crosses d c) :
    ∃ E', IsPolygonal H Q E' ∧ eulerChar H Q E' = eulerChar H Q E ∧
      arcSum H Q E' (crossNumber S) < arcSum H Q E (crossNumber S) := by
  have hA := hQ.toIsActing
  obtain ⟨c, hc, hcr⟩ := h
  induction c using Sym2.ind with
  | h x q =>
    have hx := hS.mem x q hc
    obtain ⟨a, b, hab, hq, hxab, hua, hub⟩ := exists_first_crossed hE hx hcr
    have ha := hE.mem a b hab
    have hb := hE.mem_right hab
    have hinv : ∀ {F : Set (Sym2 P)}, IsSystem H Q F → ∀ g ∈ H, ∀ d ∈ F,
        crossNumber S (translate g d) = crossNumber S d := fun {F} hF g hg d hd => by
      induction d using Sym2.ind with
      | h u v => exact crossNumber_smul hA hS hg (hF.mem u v hd) (hF.mem_right hd)
    have hE1 := hE.insertChord hQ hx ha hxab.ne_right hua
    obtain ⟨he1, hs1⟩ :=
      insertChord_bound hQ hE hx ha hxab.ne_right hua (hinv hE1.toIsSystem)
    have hub1 : Unseparated (insertChord H E s(x, a)) x b := by
      rintro d (hd | ⟨g, hg, rfl⟩) hdx
      · exact hub d hd hdx
      · have h1 : s(g • x, g • a) ∈ insertChord H E s(x, a) := Or.inr ⟨g, hg, rfl⟩
        have k1 := hE1.toIsSystem.not_linked h1 (subset_insertChord _ hab)
        have k2 := hE1.toIsSystem.not_linked h1 (mem_insertChord_self s(x, a))
        rw [translate_mk, crosses_mk] at hdx
        by_cases hxa : s(x, a) ∈ E
        · have h2 : s(g • x, g • a) ∈ E := hE.translate_mem g hg _ hxa
          exact hub _ h2 (crosses_mk.mpr hdx)
        have hug : Unseparated E (g • x) (g • a) := hua.smul hA hE.toIsSystem hg hx ha
        have h4 : ∀ u ∈ ({x, a} : Set P), ∀ v ∈ ({g • x, g • a} : Set P),
            Unseparated E u v := by
          intro u hu v hv e he hcr
          induction e using Sym2.ind with
          | h r s =>
            have e1 := hua.not_linked he
            have e2 := hub.not_linked he
            have e3 := hug.not_linked he
            have e4 := hE.toIsSystem.not_linked he hab
            rw [crosses_mk] at hcr
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
            clear * - e1 e2 e3 e4 k1 k2 hdx hxab hcr hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
              grind (splits := 30) [Linked, Between]
        have := hE.eq_one_of_unseparated_translate hA hx ha hxab.ne_right hua hxa hg h4
        subst this
        simp only [one_smul] at hdx
        clear * - hdx hxab
        grind [Linked, Between]
    have hE2 := hE1.insertChord hQ hx hb hxab.ne_left.symm hub1
    obtain ⟨he2, hs2⟩ :=
      insertChord_bound hQ hE1 hx hb hxab.ne_left.symm hub1 (hinv hE2.toIsSystem)
    set E1 := insertChord H E s(x, a) with hE1def
    set E2 := insertChord H E1 s(x, b) with hE2def
    -- the crossings with the two new chords are fewer than with the old one
    have hsum : crossNumber S s(x, a) + crossNumber S s(x, b) < crossNumber S s(a, b) := by
      have hdisj : Disjoint {c ∈ S | Crosses c s(x, a)} {c ∈ S | Crosses c s(x, b)} := by
        refine Set.disjoint_left.mpr ?_
        rintro d ⟨hd, h1⟩ ⟨-, h2⟩
        induction d using Sym2.ind with
        | h u v =>
          have k := hS.not_linked hd hc
          rw [crosses_mk] at h1 h2
          clear * - k h1 h2 hq hxab
          grind [Linked, Between]
      have hfin : ∀ {u v : P}, u ∈ Q → v ∈ Q → {c ∈ S | Crosses c s(u, v)}.Finite :=
        fun hu hv => hS.finite_setOf_crosses hQ hu hv
      rw [crossNumber, crossNumber, crossNumber,
        ← Set.ncard_union_eq hdisj (hfin hx ha) (hfin hx hb)]
      refine Set.ncard_lt_ncard (Set.ssubset_iff_exists.mpr ⟨?_, s(x, q), ⟨hc, ?_⟩, ?_⟩)
        (hfin ha hb)
      · rintro d (⟨hd, h1⟩ | ⟨hd, h1⟩) <;> refine ⟨hd, ?_⟩ <;> induction d using Sym2.ind with
        | h u v =>
          have k := hS.not_linked hd hc
          rw [crosses_mk] at h1 ⊢
          clear * - k h1 hq hxab
          grind [Linked, Between]
      · rw [crosses_mk]
        clear * - hq hxab
        grind [Linked, Between]
      · rintro (⟨-, h1⟩ | ⟨-, h1⟩) <;>
        · rw [crosses_mk] at h1
          clear * - h1
          grind [Linked, Between]
    let E3 : Set (Sym2 P) := {d ∈ E2 | ∀ g ∈ H, translate g s(b, a) ≠ d}
    have hE3 : IsSystem H Q E3 := hE2.toIsSystem.of_subset (fun d hd => hd.1) fun g hg d hd => by
      refine ⟨hE2.translate_mem g hg d hd.1, fun k hk e => hd.2 _ (H.mul_mem (H.inv_mem hg) hk) ?_⟩
      rw [translate_mul, e, translate_inv_translate]
    have hba : s(b, a) ∈ E2 := Sym2.eq_swap ▸ subset_insertChord _ (subset_insertChord _ hab)
    have heq : insertChord H E3 s(b, a) = E2 := by
      refine Set.Subset.antisymm (Set.union_subset (fun d hd => hd.1) ?_) fun d hd => ?_
      · rintro _ ⟨g, hg, rfl⟩
        exact hE2.translate_mem g hg _ hba
      · by_cases hd' : ∀ g ∈ H, translate g s(b, a) ≠ d
        · exact Or.inl ⟨hd, hd'⟩
        · push Not at hd'
          exact Or.inr hd'
    have hes : IsEssential Q s(b, a) := by
      intro u v e
      rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, hx, hxab⟩
      · exact ⟨q, hS.mem_right hc, hq⟩
    have hn : crossNumber S s(b, a) = crossNumber S s(a, b) := by rw [Sym2.eq_swap]
    have hE3' : IsPolygonal H Q E3 := by
      refine IsPolygonal.of_insertChord hA hE3 hb ha hes (heq ▸ hE2) fun g hg hr => ?_
      rw [heq] at hr
      rcases turn_triangle hE2.toIsSystem (Sym2.eq_swap ▸ hba)
        (subset_insertChord _ (mem_insertChord_self _)) (mem_insertChord_self _) hxab hr with
        e | e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
      · have h2 := hA.eq_one_of_pow_eq_one g hg 2 two_ne_zero
          (hA.eq_one_of_smul_eq _ (H.pow_mem hg 2) b hb (by rw [pow_two, mul_smul, e2, e1]))
        rw [h2, one_smul] at e1
        exact hxab.ne_outer e1.symm
      · have := crossNumber_smul hA hS hg ha hb
        rw [translate_mk, e1, e2] at this
        omega
      · have := crossNumber_smul hA hS hg ha hb
        rw [translate_mk, e1, e2, Sym2.eq_swap (a := a)] at this
        omega
    have hnot : s(b, a) ∉ E3 := fun h => h.2 1 H.one_mem (translate_one _)
    have hu3 : Unseparated E3 b a := fun d hd => hE2.not_crosses d hd.1 _ hba
    have hsame := arcSum_insertChord hA hE3 hes hnot (heq ▸ hE2.toIsSystem)
      (f := crossNumber S) (hinv (heq ▸ hE2.toIsSystem))
    rw [heq] at hsame
    obtain ⟨k1, k2⟩ := faceCount_insertChord hQ hE3' hb ha hxab.ne_outer hu3 hnot hes
    rw [heq] at k1 k2
    refine ⟨E3, hE3', ?_, by omega⟩
    rw [← he1, ← he2, eulerChar, eulerChar, k1, k2]
    push_cast
    ring

/-- A larger system has at least as many arcs. -/
theorem arcCount_mono (hA : IsActing H Q) (hE' : IsSystem H Q E') (h : E ⊆ E') :
    arcCount H Q E ≤ arcCount H Q E' := by
  have := finite_arcOrbit hA hE'
  let ι : ArcOrbit H Q E → ArcOrbit H Q E' :=
    Quot.map (fun c => ⟨c.1, h c.2.1, c.2.2⟩) fun _ _ hr => hr
  refine Nat.card_le_card_of_injective ι ?_
  rintro ⟨c⟩ ⟨d⟩ hcd
  exact Quot.sound ((arcOrbit_mk_eq_iff (c := ⟨c.1, h c.2.1, c.2.2⟩)
    (d := ⟨d.1, h d.2.1, d.2.2⟩)).mp hcd)

/-- A larger polygonal system has the same faces minus arcs. -/
theorem IsPolygonal.eulerChar_of_subset (hQ : IsSurface H Q) (hE : IsPolygonal H Q E)
    (hE' : IsSystem H Q E') (h : E ⊆ E') : eulerChar H Q E' = eulerChar H Q E := by
  obtain ⟨n, hn⟩ : ∃ n, arcCount H Q E' - arcCount H Q E = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    by_cases heq : E' ⊆ E
    · rw [Set.Subset.antisymm h heq]
    obtain ⟨c, hc, hnot⟩ := Set.not_subset.mp heq
    induction c using Sym2.ind with
    | h u v =>
      have hu := hE'.mem u v hc
      have hv := hE'.mem_right hc
      have hne := hE'.ne u v hc
      have hun : Unseparated E u v := fun d hd => hE'.not_crosses d (h hd) _ hc
      have hes := isEssential_of_notMem hE' hE.hasBoundary hc hnot
      have h1 := hE.insertChord hQ hu hv hne hun
      obtain ⟨k1, k2⟩ := faceCount_insertChord hQ hE hu hv hne hun hnot hes
      have hsub : Chord.insertChord H E s(u, v) ⊆ E' := Set.union_subset h fun d ⟨g, hg, e⟩ =>
        e ▸ hE'.translate_mem g hg _ hc
      have := arcCount_mono hQ.toIsActing hE' hsub
      rw [ih _ (by omega) h1 hsub rfl, eulerChar, eulerChar, k1, k2]
      push_cast
      ring

/-- **Every system extends to a polygonal one**, with the faces minus arcs of any given one. -/
theorem IsSystem.exists_polygonal (hQ : IsSurface H Q) (hE : IsPolygonal H Q E)
    (hS : IsSystem H Q S) :
    ∃ E', IsPolygonal H Q E' ∧ S ⊆ E' ∧ eulerChar H Q E' = eulerChar H Q E := by
  obtain ⟨n, hn⟩ : ∃ n, arcSum H Q E (crossNumber S) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing E with
  | _ n ih =>
    subst hn
    by_cases h : ∃ c ∈ S, ∃ d ∈ E, Crosses d c
    · obtain ⟨E', hE', he, hlt⟩ := exists_fewer_crossings hQ hE hS h
      obtain ⟨E'', h1, h2, h3⟩ := ih _ hlt hE' rfl
      exact ⟨E'', h1, h2, h3.trans he⟩
    · have hU : IsSystem H Q (E ∪ S) :=
        hE.toIsSystem.union hS fun d hd c hc hcr => h ⟨c, hc, d, hd, hcr⟩
      exact ⟨E ∪ S, hE.mono hQ hU Set.subset_union_left, Set.subset_union_right,
        hE.eulerChar_of_subset hQ hU Set.subset_union_left⟩

/-- **Faces minus arcs is intrinsic.** -/
theorem IsPolygonal.eulerChar_eq (hQ : IsSurface H Q) (hE : IsPolygonal H Q E)
    (hE' : IsPolygonal H Q E') : eulerChar H Q E = eulerChar H Q E' := by
  obtain ⟨E'', h1, h2, h3⟩ := hE'.toIsSystem.exists_polygonal hQ hE
  rw [← h3, hE'.eulerChar_of_subset hQ h1.toIsSystem h2]

end StableMappingClass.Chord
