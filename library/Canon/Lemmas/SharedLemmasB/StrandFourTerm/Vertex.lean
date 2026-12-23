import Canon.Lemmas.SharedLemmasB.StrandFourTerm.Chords
import Canon.Lemmas.SharedLemmasB.StrandFourTerm.Resolution

/-!
# Resolutions of a trivalent vertex with three feet

The STU relation resolves a trivalent vertex of a Jacobi diagram at one of its feet: the two other
edges end there, one just above the other, in two orders. For a diagram on lines with one trivalent
vertex and feet `a`, `b`, `c` these are the resolutions of three places, and the resolutions at two
of the feet are the four diagrams of a four-term relation of Jacobi diagrams.

## Main results

* `SharedLemmasB.StrandFourTerm.exists_of_isSTU`: the resolutions of an STU relation.
* `SharedLemmasB.StrandFourTerm.IsTripod.isSTU`, `SharedLemmasB.StrandFourTerm.IsTripod.isFourTerm`:
  every resolution at a foot comes from an STU relation, and the resolutions at two of three feet
  form a four-term relation.
-/

namespace SharedLemmasB.StrandFourTerm

open JacobiDiagram (HalfEdge)
open StrandChord StrandChord.Diagram TangleSkeleton

variable {n : ℕ}

/-- The places of the feet `a`, `b`, `c` joined to the half-edges of the vertex `v`, the only
trivalent vertex of `S`. -/
structure HasFeet (S : JacobiDiagram (linesCircles n 0) Empty) (v : ℕ) (a b c : Fin n × ℕ) :
    Prop where
  /-- There is no other trivalent vertex. -/
  eq_of_mem : ∀ w k, HalfEdge.inner w k ∈ S.ends → w = v
  /-- The first half-edge ends at `a`. -/
  pair_zero : S.pair (.inner v 0) = foot a
  /-- The second half-edge ends at `b`. -/
  pair_one : S.pair (.inner v 1) = foot b
  /-- The third half-edge ends at `c`. -/
  pair_two : S.pair (.inner v 2) = foot c

namespace HasFeet

variable {S : JacobiDiagram (linesCircles n 0) Empty} {v : ℕ} {a b c : Fin n × ℕ}

/-- The three feet are in use. -/
theorem mem_ends (h : HasFeet S v a b c) :
    foot a ∈ S.ends ∧ foot b ∈ S.ends ∧ foot c ∈ S.ends := by
  have key : ∀ {x k}, S.pair (.inner v k) = foot x → foot x ∈ S.ends := fun {x k} h =>
    mem_ends_of_pair_eq (f := .inner v k) (by rw [← h, S.pair_pair]) (by simp [foot])
  exact ⟨key h.pair_zero, key h.pair_one, key h.pair_two⟩

/-- The three feet are different, and no chord ends there. -/
theorem isTripod (h : HasFeet S v a b c) : IsTripod (chords S) a b c := by
  have hp : ∀ {x y}, S.pair x = S.pair y → x = y := fun {x y} h => by
    rw [← S.pair_pair x, h, S.pair_pair]
  have key : ∀ {x k}, S.pair (.inner v k) = foot x → x ∉ Raw.points (chords S) := by
    intro x k hx hm
    obtain ⟨c, hc, y, rfl⟩ := Raw.mem_points.1 hm
    have := (mem_chords.1 hc).2
    rw [← hx, S.pair_pair] at this
    cases this
  refine ⟨isValid_chords S, ?_, ?_, ?_, key h.pair_zero, key h.pair_one, key h.pair_two⟩
  · rintro rfl
    exact absurd (hp (h.pair_zero.trans h.pair_one.symm)) (by simp)
  · rintro rfl
    exact absurd (hp (h.pair_one.trans h.pair_two.symm)) (by simp)
  · rintro rfl
    exact absurd (hp (h.pair_two.trans h.pair_zero.symm)) (by simp)

/-- Every half-edge of the vertex ends on a line. -/
theorem exists_pair_eq (h : HasFeet S v a b c) (k : Fin 3) :
    ∃ x, S.pair (.inner v k) = foot x := by
  fin_cases k
  exacts [⟨a, h.pair_zero⟩, ⟨b, h.pair_one⟩, ⟨c, h.pair_two⟩]

end HasFeet

open Classical in
/-- The three diagrams of an STU relation on lines, in terms of the points of the lines. -/
theorem isSTU_iff {S T U : JacobiDiagram (linesCircles n 0) Empty} :
    S.IsSTU T U ↔ ∃ (v : ℕ) (a a' : Fin n × ℕ), a.1 = a'.1 ∧ a.2 < a'.2 ∧
      S.pair (.inner v 0) = foot a ∧ (∀ x, x.1 = a.1 → a.2 < x.2 → x.2 ≤ a'.2 → foot x ∉ S.ends) ∧
      JacobiDiagram.IsRelabel (Equiv.swap (foot a) (foot a')) T U ∧
      ∀ e, T.pair e = if e = foot a then
          (if S.pair (.inner v 1) = .inner v 2 then foot a' else S.pair (.inner v 2))
        else if e = foot a' then
          (if S.pair (.inner v 1) = .inner v 2 then foot a else S.pair (.inner v 1))
        else if ∃ k, e = .inner v k then e else if e = S.pair (.inner v 1) then foot a' else
        if e = S.pair (.inner v 2) then foot a else S.pair e := by
  constructor
  · rintro ⟨v, c | i, t, t', htt, hS, hfree, hTU, hpair⟩
    · exact absurd c.isLt (Nat.not_lt_zero _)
    · exact ⟨v, (i, t), (i, t'), rfl, htt, hS, by
        rintro ⟨j, s⟩ rfl h1 h2
        exact hfree s h1 h2, by convert hTU <;> rfl, by convert hpair <;> rfl⟩
  · rintro ⟨v, ⟨i, t⟩, ⟨j, t'⟩, h, htt, hS, hfree, hTU, hpair⟩
    obtain rfl : i = j := h
    exact ⟨v, .inr i, t, t', htt, hS, fun s h1 h2 => hfree (i, s) rfl h1 h2,
      by convert hTU <;> rfl, by convert hpair <;> rfl⟩

/-- **The two resolutions of an STU relation.** If the first resolution is a chord diagram, then
either both have the same chords, or the vertex has three feet, and they are the two resolutions at
the first of them. -/
theorem exists_of_isSTU {S T U : JacobiDiagram (linesCircles n 0) Empty} (h : S.IsSTU T U)
    (hT : T.IsChordDiagram) : ∃ v,
      (∀ w k, HalfEdge.inner w k ∈ S.ends → w = v) ∧ (∃ a, S.pair (.inner v 0) = foot a) ∧
      (S.pair (.inner v 1) = .inner v 2 ∧ chords U = chords T ∨ ∃ a b c, HasFeet S v a b c ∧
        ofRaw (chords T) = resolve (chords S) a b c ∧
        ofRaw (chords U) = resolve (chords S) a c b) := by
  obtain ⟨v, a, a', haa, htt, hS, hfree, hTU, hpair⟩ := isSTU_iff.1 h
  have hne : ∀ {D : JacobiDiagram (linesCircles n 0) Empty} {e}, e ∈ D.ends → D.pair e ≠ e :=
    fun {D} e he h => (D.pair_eq_self e).1 h he
  have hv : ∀ w k, HalfEdge.inner w k ∈ S.ends → w = v := by
    intro w k hw
    by_contra hwv
    have h1 := hpair (.inner w k)
    rw [if_neg (by simp [foot]), if_neg (by simp [foot]), if_neg (by simpa using hwv)] at h1
    have : HalfEdge.inner w k ∈ T.ends := by
      split_ifs at h1 with h2 h3
      · exact mem_ends_of_pair_eq h1 (by simp [foot])
      · exact mem_ends_of_pair_eq h1 (by simp [foot])
      · exact mem_ends_of_pair_eq h1 (hne hw)
    obtain ⟨j, s, hj⟩ := hT _ this
    cases hj
  have hin : ∀ k, HalfEdge.inner v k ∈ S.ends :=
    fun k => S.inner_mem v 0 k (mem_ends_of_pair_eq hS (by simp [foot]))
  have hpm : ∀ {e}, e ∈ S.ends → S.pair e ∈ S.ends := fun {e} he =>
    mem_ends_of_pair_eq (S.pair_pair e) (hne he).symm
  have hU : chords U = (chords T).image (Sym2.map (Equiv.swap a a')) :=
    chords_eq_of_isRelabel hTU (fun x => by convert (foot_injective.map_swap a a' x).symm)
      (Equiv.surjective _)
  refine ⟨v, hv, ⟨a, hS⟩, ?_⟩
  by_cases htad : S.pair (.inner v 1) = .inner v 2
  · refine .inl ⟨htad, ?_⟩
    have h1 : T.pair (foot a) = foot a' := by
      have := hpair (foot a)
      rwa [if_pos rfl, if_pos htad] at this
    have h2 : T.pair (foot a') = foot a := by rw [← h1, T.pair_pair]
    rw [hU]
    refine (Finset.image_congr fun c hc => ?_).trans Finset.image_id
    induction c using Sym2.ind with
    | _ x y =>
      obtain ⟨-, hxy⟩ := mem_chords.1 hc
      rw [Sym2.map_mk, id]
      by_cases hx : x = a
      · obtain rfl : a' = y := foot_injective (h1.symm.trans (hx ▸ hxy))
        rw [hx, Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]
      by_cases hx' : x = a'
      · obtain rfl : a = y := foot_injective (h2.symm.trans (hx' ▸ hxy))
        rw [hx', Equiv.swap_apply_left, Equiv.swap_apply_right, Sym2.eq_swap]
      have hyx : T.pair (foot y) = foot x := by rw [← hxy, T.pair_pair]
      rw [Equiv.swap_apply_of_ne_of_ne hx hx', Equiv.swap_apply_of_ne_of_ne]
      · rintro rfl
        exact hx' (foot_injective (hyx.symm.trans h1))
      · rintro rfl
        exact hx (foot_injective (hyx.symm.trans h2))
  · refine .inr ?_
    have hfoot : ∀ k, k ≠ 0 → ∃ x, S.pair (.inner v k) = foot x := by
      intro k hk
      have hm := hpm (hin k)
      have hk' := hne (hin k)
      have hsymm := S.pair_pair (.inner v k)
      generalize he : S.pair (.inner v k) = e at hm hk' hsymm
      rcases e with ⟨w, l⟩ | ⟨y, -⟩ | ⟨j, s⟩
      · obtain rfl := hv w l hm
        obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
        · exact absurd (hS.symm.trans hsymm) (by simp [foot])
        · obtain rfl | rfl : k = 1 ∨ k = 2 := by revert hk; fin_cases k <;> simp
          · exact absurd rfl hk'
          · exact absurd hsymm htad
        · obtain rfl | rfl : k = 1 ∨ k = 2 := by revert hk; fin_cases k <;> simp
          · exact absurd he htad
          · exact absurd rfl hk'
      · exact y.elim
      · exact exists_foot_eq j s
    obtain ⟨b, hb⟩ := hfoot 1 (by decide)
    obtain ⟨c, hc⟩ := hfoot 2 (by decide)
    have hF : HasFeet S v a b c := ⟨hv, hS, hb, hc⟩
    have hTr := hF.isTripod
    have ha' : foot a' ∉ S.ends := hfree a' haa.symm htt le_rfl
    have hS' : ∀ {x k}, S.pair (.inner v k) = foot x → foot x ∈ S.ends := fun h => h ▸ hpm (hin _)
    have hTa : T.pair (foot a) = foot c := by
      have := hpair (foot a)
      rwa [if_pos rfl, if_neg htad, hc] at this
    have hTa' : T.pair (foot a') = foot b := by
      have h1 : foot a' ≠ foot a := fun e => ha' (e ▸ hS' hS)
      have := hpair (foot a')
      rwa [if_neg h1, if_pos rfl, if_neg htad, hb] at this
    have hTb : T.pair (foot b) = foot a' := by rw [← hTa', T.pair_pair]
    have hTc : T.pair (foot c) = foot a := by rw [← hTa, T.pair_pair]
    have hTx : ∀ x, x ≠ a → x ≠ a' → x ≠ b → x ≠ c → T.pair (foot x) = S.pair (foot x) := by
      intro x h1 h2 h3 h4
      have := hpair (foot x)
      rwa [if_neg (foot_injective.ne h1), if_neg (foot_injective.ne h2), if_neg (by simp [foot]),
        hb, if_neg (foot_injective.ne h3), hc, if_neg (foot_injective.ne h4)] at this
    have hT' : chords T = insert s(c, a) (insert s(b, a') (chords S)) := by
      ext z
      induction z using Sym2.ind with
      | _ x y =>
        rw [Finset.mem_insert, Finset.mem_insert, mem_chords, Sym2.eq_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hxy, h⟩
          by_cases h1 : x = a
          · exact .inl (.inr ⟨h1, foot_injective (h.symm.trans (h1 ▸ hTa))⟩)
          by_cases h2 : x = a'
          · exact .inr (.inl (.inr ⟨h2, foot_injective (h.symm.trans (h2 ▸ hTa'))⟩))
          by_cases h3 : x = b
          · exact .inr (.inl (.inl ⟨h3, foot_injective (h.symm.trans (h3 ▸ hTb))⟩))
          by_cases h4 : x = c
          · exact .inl (.inl ⟨h4, foot_injective (h.symm.trans (h4 ▸ hTc))⟩)
          exact .inr (.inr (mem_chords.2 ⟨hxy, (hTx x h1 h2 h3 h4).symm.trans h⟩))
        · have hne' : ∀ {x}, foot x ∈ S.ends → x ≠ a' := fun hx e => ha' (e ▸ hx)
          rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h)
          · exact ⟨hTr.ca, hTc⟩
          · exact ⟨hTr.ca.symm, hTa⟩
          · exact ⟨hne' (hS' hb), hTb⟩
          · exact ⟨(hne' (hS' hb)).symm, hTa'⟩
          · have hx := Raw.mem_points.2 ⟨_, h, Sym2.mem_mk_left x y⟩
            obtain ⟨hxy, h⟩ := mem_chords.1 h
            refine ⟨hxy, (hTx x ?_ ?_ ?_ ?_).trans h⟩
            · rintro rfl
              exact hTr.not_mem_a hx
            · exact hne' (mem_ends_of_pair_eq h (foot_injective.ne hxy.symm))
            · rintro rfl
              exact hTr.not_mem_b hx
            · rintro rfl
              exact hTr.not_mem_c hx
    have key : ∀ {b c}, foot b ∈ S.ends → foot c ∈ S.ends → IsTripod (chords S) a b c →
        ofRaw (insert s(c, a) (insert s(b, a') (chords S))) = resolve (chords S) a b c := by
      intro b c hb hc h
      have h3 : ∀ z, z = b ∨ z = c ∨ z ∈ Raw.points (chords S) → z.1 = a.1 →
          (z.2 < a.2 → z.2 < a.2) ∧ (a.2 < z.2 → a'.2 < z.2) := by
        refine fun z hz hza => ⟨id, fun h => ?_⟩
        have hz' : foot z ∈ S.ends := by
          rcases hz with rfl | rfl | hz
          exacts [hb, hc, mem_ends_of_mem_points hz]
        by_contra h'
        exact hfree z hza h (not_lt.1 h') hz'
      have := h.ofRaw_eq_resolve (p := id) htt (fun _ _ => rfl) (fun _ _ _ _ _ h => h) h3
      have e : (a.1, a'.2) = a' := Prod.ext haa rfl
      rw [Sym2.map_id, Finset.image_id, e] at this
      exact this
    refine ⟨a, b, c, hF, ?_, ?_⟩
    · rw [hT']
      exact key (hS' hb) (hS' hc) hTr
    · have hne' : ∀ {x}, foot x ∈ S.ends → x ≠ a' := fun hx e => ha' (e ▸ hx)
      have hfix : (chords S).image (Sym2.map (Equiv.swap a a')) = chords S := by
        refine Raw.image_map_eq_self fun x hx =>
          Equiv.swap_apply_of_ne_of_ne ?_ (hne' (mem_ends_of_mem_points hx))
        rintro rfl
        exact hTr.not_mem_a hx
      rw [hU, hT', Finset.image_insert, Finset.image_insert, Sym2.map_mk, Sym2.map_mk,
        Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hTr.ca (hne' (hS' hc)),
        Equiv.swap_apply_of_ne_of_ne hTr.ab.symm (hne' (hS' hb)), Finset.insert_comm, hfix]
      exact key (hS' hc) (hS' hb) hTr.swap

/-! ### Diagrams with one trivalent vertex -/

/-- The edges of the diagram with the chords `C` and a trivalent vertex with feet at `a`, `b`,
`c`. -/
def vertexPairs (C : Finset (Sym2 (Fin n × ℕ))) (a b c : Fin n × ℕ) :
    Finset (Sym2 (HalfEdge (linesCircles n 0) Empty)) :=
  insert s(.inner 0 0, foot a) (insert s(.inner 0 1, foot b) (insert s(.inner 0 2, foot c)
    (C.image (Sym2.map foot))))

namespace IsTripod

variable {C : Finset (Sym2 (Fin n × ℕ))} {a b c : Fin n × ℕ}

/-- The edges of the diagram have different ends and no common end. -/
theorem isPairing (h : IsTripod C a b c) : IsPairing (vertexPairs C a b c) := by
  have h1 : ∀ {k g}, s(HalfEdge.inner 0 k, g) ∉ C.image (Sym2.map (foot (n := n))) := by
    intro k g hg
    obtain ⟨x, hx⟩ := exists_eq_of_mem_image hg
    cases hx
  have h2 : ∀ {x g}, x ∉ Raw.points C → s(foot x, g) ∉ C.image (Sym2.map foot) := by
    intro x g hx hg
    obtain ⟨y, -, h⟩ := (mem_image_map foot_injective).1 hg
    exact hx (Raw.mem_points.2 ⟨_, h, Sym2.mem_mk_left x y⟩)
  have h3 : ∀ {e e' f' g : HalfEdge (linesCircles n 0) Empty} {C : Finset (Sym2 _)}, e ≠ e' →
      e ≠ f' → s(e, g) ∉ C → s(e, g) ∉ insert s(e', f') C := by
    intro e e' f' g C h1 h2 h hg
    rcases Finset.mem_insert.1 hg with hg | hg
    · rcases Sym2.eq_iff.1 hg with ⟨h3, -⟩ | ⟨h3, -⟩
      exacts [h1 h3, h2 h3]
    · exact h hg
  have h4 : ∀ {k x}, HalfEdge.inner 0 k ≠ foot (n := n) x := by simp [foot]
  exact ((((isValid_iff.1 h.isValid).image foot_injective).insert h4 (fun g => h1)
    fun g => h2 h.not_mem_c).insert h4 (fun g => h3 (by simp) h4 h1) fun g =>
      h3 h4.symm (foot_injective.ne h.bc) (h2 h.not_mem_b)).insert h4
        (fun g => h3 (by simp) h4 (h3 (by simp) h4 h1)) fun g => h3 h4.symm
          (foot_injective.ne h.ab) (h3 h4.symm (foot_injective.ne h.ca.symm) (h2 h.not_mem_a))

/-- The trivalent vertex is in use with all its half-edges. -/
theorem exists_mem_vertexPairs (v : ℕ) (k k' : Fin 3) (f : HalfEdge (linesCircles n 0) Empty)
    (hf : s(.inner v k, f) ∈ vertexPairs C a b c) :
    ∃ g, s(.inner v k', g) ∈ vertexPairs C a b c := by
  have hv : v = 0 := by
    simp only [vertexPairs, Finset.mem_insert, Sym2.eq_iff, HalfEdge.inner.injEq, foot,
      reduceCtorEq, false_and, or_false] at hf
    rcases hf with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ | hf
    · exact h
    · exact h
    · exact h
    · obtain ⟨x, hx⟩ := exists_eq_of_mem_image hf
      cases hx
  subst hv
  fin_cases k'
  exacts [⟨foot a, by simp [vertexPairs]⟩, ⟨foot b, by simp [vertexPairs]⟩,
    ⟨foot c, by simp [vertexPairs]⟩]

/-- The diagram with the chords `C` and a trivalent vertex with feet at `a`, `b`, `c`, all heights
doubled. -/
noncomputable def vertexDiagram (h : IsTripod C a b c) : JacobiDiagram (linesCircles n 0) Empty :=
  ofPairs _ h.scale.isPairing exists_mem_vertexPairs

/-- Exchanging the two places next to `a` exchanges the two resolutions at `a`. -/
theorem image_swap_resolveChords (h : IsTripod C a b c) :
    (resolveChords C a b c).image (Sym2.map (Equiv.swap (double a) (a.1, 2 * a.2 + 1))) =
      resolveChords C a c b := by
  have hodd : ∀ {x}, double (n := n) x ≠ (a.1, 2 * a.2 + 1) := fun h => by
    have := (Prod.mk.inj h).2
    omega
  rw [resolveChords, Finset.image_insert, Finset.image_insert, Sym2.map_mk, Sym2.map_mk,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h.scale.ca hodd,
    Equiv.swap_apply_of_ne_of_ne h.scale.ab.symm hodd, Finset.insert_comm,
    Raw.image_map_eq_self fun x hx => ?_]
  · rfl
  · rw [Raw.points_image, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine Equiv.swap_apply_of_ne_of_ne (double_injective.ne ?_) hodd
    rintro rfl
    exact h.not_mem_a hy

/-- The two resolutions at `a` are those of an STU relation. -/
theorem isSTU (h : IsTripod C a b c) : h.vertexDiagram.IsSTU
    (ofChords _ h.isValid_resolveChords) (ofChords _ h.swap.isValid_resolveChords) := by
  have hodd : ∀ {i t x}, (i, 2 * t + 1) ≠ double (n := n) x := fun h => by
    have := (Prod.mk.inj h).2
    omega
  have h0 : h.vertexDiagram.pair (.inner 0 0) = foot (double a) :=
    partner_of_mem h.scale.isPairing (by simp [vertexPairs])
  have h1 : h.vertexDiagram.pair (.inner 0 1) = foot (double b) :=
    partner_of_mem h.scale.isPairing (by simp [vertexPairs])
  have h2 : h.vertexDiagram.pair (.inner 0 2) = foot (double c) :=
    partner_of_mem h.scale.isPairing (by simp [vertexPairs])
  have hb : foot (double b) ≠ .inner 0 2 := by simp [foot]
  have hin : ∀ {C : Finset (Sym2 (Fin n × ℕ))} {k f},
      s(HalfEdge.inner 0 k, f) ∉ C.image (Sym2.map foot) := by
    intro C k f hf
    obtain ⟨x, hx⟩ := exists_eq_of_mem_image hf
    cases hx
  have hT := (isValid_iff.1 h.isValid_resolveChords).image foot_injective
  have hTm : ∀ {x y}, s(x, y) ∈ resolveChords C a b c →
      (ofChords _ h.isValid_resolveChords).pair (foot x) = foot y := fun {x y} hxy =>
    partner_of_mem hT (Finset.mem_image_of_mem (Sym2.map foot) hxy)
  refine isSTU_iff.2 ⟨0, double a, (a.1, 2 * a.2 + 1), rfl, by simp [double], h0,
    fun x hx h3 h4 hm => ?_, isRelabel_ofPairs _ ?_, fun e => ?_⟩
  · have hxa : x = (a.1, 2 * a.2 + 1) := Prod.ext hx (le_antisymm h4 h3)
    obtain ⟨c', hc', he⟩ := Finset.mem_biUnion.1 hm
    obtain ⟨f, rfl⟩ := Sym2.mem_toFinset.1 he
    subst hxa
    simp only [vertexPairs, Finset.mem_insert, Sym2.eq_iff, foot_injective.eq_iff, hodd,
      false_and, or_false] at hc'
    rcases hc' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | hc'
    · cases h
    · cases h
    · cases h
    · obtain ⟨y, -, hy⟩ := (mem_image_map foot_injective).1 hc'
      have := Raw.mem_points.2 ⟨_, hy, Sym2.mem_mk_left _ y⟩
      rw [Raw.points_image, Finset.mem_image] at this
      obtain ⟨z, -, hz⟩ := this
      exact hodd hz.symm
  · rw [← h.image_swap_resolveChords, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun c _ => ?_
    simp only [Function.comp_apply, Sym2.map_map]
    congr 2
    funext x
    exact foot_injective.map_swap _ _ x
  · simp only [h1, h2, if_neg hb]
    split_ifs with h3 h4 h5 h6 h7
    · subst h3
      exact hTm (by simp [resolveChords, Sym2.eq_swap])
    · subst h4
      exact hTm (by simp [resolveChords, Sym2.eq_swap])
    · obtain ⟨k, rfl⟩ := h5
      exact partner_of_forall fun f => hin
    · subst h6
      exact hTm (by simp [resolveChords])
    · subst h7
      exact hTm (by simp [resolveChords])
    · refine partner_congr hT h.scale.isPairing fun f => ?_
      have hk : ∀ k, e ≠ .inner 0 k := fun k hk => h5 ⟨k, hk⟩
      simp [resolveChords, vertexPairs, Finset.image_insert, h3, h4, h6, h7, hk]

/-- Turning a trivalent vertex gives an isomorphic diagram. -/
theorem isIso_rotate (h : IsTripod C a b c) : h.vertexDiagram.IsIso h.rotate.vertexDiagram := by
  let σ : Equiv.Perm (HalfEdge (linesCircles n 0) Empty) :=
    { toFun := fun e => match e with
        | .inner v k => .inner v (k + 2)
        | .leg y t => .leg y t
        | .foot j t => .foot j t
      invFun := fun e => match e with
        | .inner v k => .inner v (k + 1)
        | .leg y t => .leg y t
        | .foot j t => .foot j t
      left_inv := by rintro (⟨v, k⟩ | _ | _) <;> simp [add_assoc]
      right_inv := by rintro (⟨v, k⟩ | _ | _) <;> simp [add_assoc] }
  have hσ : ∀ x, σ (foot x) = foot x := fun _ => rfl
  have h0 : σ (.inner 0 0) = .inner 0 2 := rfl
  have h1 : σ (.inner 0 1) = .inner 0 0 := rfl
  have h2 : σ (.inner 0 2) = .inner 0 1 := rfl
  refine ⟨σ, isRelabel_ofPairs σ ?_, fun v => ⟨v, 2, fun k => rfl⟩, fun y => y.elim, fun _ t => t,
    fun _ _ => rfl, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h h' => .inl ⟨h, h'⟩⟩
  have hC : ((C.image (Sym2.map double)).image (Sym2.map foot)).image (Sym2.map σ) =
      (C.image (Sym2.map double)).image (Sym2.map foot) := by
    rw [Finset.image_image, ← Sym2.map_comp]
    rfl
  rw [vertexPairs, vertexPairs, Finset.image_insert, Finset.image_insert, Finset.image_insert, hC,
    Sym2.map_mk, Sym2.map_mk, Sym2.map_mk, hσ, hσ, hσ, h0, h1, h2,
    Finset.insert_comm s(HalfEdge.inner 0 2, foot (double a)) s(HalfEdge.inner 0 0, _),
    Finset.insert_comm s(HalfEdge.inner 0 2, foot (double a)) s(HalfEdge.inner 0 1, _)]

/-- **The four-term relations of the algebra of chord diagrams.** The resolutions of a vertex at two
of its feet are the four diagrams of a four-term relation of Jacobi diagrams. -/
theorem isFourTerm (h : IsTripod C a b c) : (ofChords _ h.isValid_resolveChords).IsFourTerm
    (ofChords _ h.swap.isValid_resolveChords) (ofChords _ h.rotate.isValid_resolveChords)
    (ofChords _ h.rotate.swap.isValid_resolveChords) :=
  ⟨isChordDiagram_ofChords _, isChordDiagram_ofChords _, isChordDiagram_ofChords _,
    isChordDiagram_ofChords _, _, _, h.isIso_rotate, h.isSTU, h.rotate.isSTU⟩

end IsTripod

end SharedLemmasB.StrandFourTerm
