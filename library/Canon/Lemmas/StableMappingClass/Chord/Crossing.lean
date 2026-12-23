/-
Finiteness of crossings on a chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.Basic

/-!
# Finiteness of crossings

On a chord surface only finitely many translates of one chord cross another.  The proof attaches to
a chord the finite set of points that no chord of a polygonal system hides from it; crossing chords
share such a point.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E : Set (Sym2 P)}

/-- The points of `Q` that no chord of `E` hides from the chord `ab`. -/
def seen (Q : Set P) (E : Set (Sym2 P)) (a b : P) : Set P :=
  {z | z ∈ Q ∧ ∀ u v, s(u, v) ∈ E → Between u z v → Between u a v ∨ Between u b v}

/-- The closed interval of `Q` from `u` to `v`. -/
def interval (Q : Set P) (u v : P) : Set P :=
  {z | z ∈ Q ∧ (z = u ∨ z = v ∨ Between u z v)}

/-- Seen points are mapped to seen points. -/
theorem smul_mem_seen (hA : IsActing H Q) (hE : IsSystem H Q E) {g : π} (hg : g ∈ H) {a b z : P}
    (ha : a ∈ Q) (hb : b ∈ Q) (hz : z ∈ seen Q E a b) : g • z ∈ seen Q E (g • a) (g • b) := by
  refine ⟨hA.smul_mem g hg z hz.1, fun u v huv h => ?_⟩
  have hu : g⁻¹ • u ∈ Q := hA.smul_mem _ (H.inv_mem hg) u (hE.mem u v huv)
  have hv : g⁻¹ • v ∈ Q := hA.smul_mem _ (H.inv_mem hg) v (hE.mem_right huv)
  have huv' := hE.translate_mem _ (H.inv_mem hg) _ huv
  rw [translate_mk] at huv'
  rw [← smul_inv_smul g u, ← smul_inv_smul g v] at h ⊢
  exact (hz.2 _ _ huv' ((hA.between_smul_iff hg hu hz.1 hv).mp h)).imp
    (hA.between_smul g hg _ hu _ ha _ hv) (hA.between_smul g hg _ hu _ hb _ hv)

/-- The chords of a polygonal system through an end of a chord or crossing it. -/
def nearChords (E : Set (Sym2 P)) (a b : P) : Set (P × P) :=
  {uv | s(uv.1, uv.2) ∈ E ∧ (uv.1 = a ∨ uv.2 = a ∨ Linked uv.1 uv.2 a b)}

/-- Finitely many oriented chords are near a given chord. -/
theorem finite_nearChords (hA : IsActing H Q) (hE : IsPolygonal H Q E) {a b : P} (ha : a ∈ Q)
    (hb : b ∈ Q) : (nearChords E a b).Finite := by
  refine ((((hE.finite_setOf_mem hA a).image (Prod.mk a)).union
    ((hE.finite_setOf_mem hA a).image fun y => (y, a))).union
    (Set.Finite.biUnion (hE.finite_crosses a ha b hb) fun c _ =>
      (c.toFinset ×ˢ c.toFinset).finite_toSet)).subset ?_
  rintro ⟨u, v⟩ ⟨huv, rfl | rfl | h⟩
  · exact Or.inl (Or.inl ⟨v, huv, rfl⟩)
  · exact Or.inl (Or.inr ⟨u, by rw [Set.mem_ofPred_eq, Sym2.eq_swap]; exact huv, rfl⟩)
  · exact Or.inr (Set.mem_biUnion (x := s(u, v)) ⟨huv, crosses_mk.mpr h⟩ (by simp))

/-- The points seen from a chord form a finite set. -/
theorem finite_seen (hA : IsActing H Q) (hE : IsPolygonal H Q E) {a b : P} (ha : a ∈ Q)
    (hb : b ∈ Q) : (seen Q E a b).Finite := by
  by_cases hsub : ∀ z ∈ Q, z = a
  · exact (Set.finite_singleton a).subset fun z hz => hsub z hz.1
  push Not at hsub
  obtain ⟨z₀, hz₀, hz₀'⟩ := hsub
  have hN := finite_nearChords hA hE ha hb
  refine (hN.biUnion fun uv huv =>
      ((hE.finite_face uv.1 uv.2 huv.1).insert uv.2).insert uv.1).subset
    fun z hz => ?_
  obtain ⟨a', hna, ha'⟩ := hE.exists_next a ha z₀ hz₀ hz₀'
  have hall : z ∈ interval Q a' a := by
    refine ⟨hz.1, ?_⟩
    have := hna.2.2.2 z hz.1
    have := hna.2.2.1
    grind [Between]
  obtain ⟨⟨u, v⟩, ⟨huv, hzuv⟩, hmin⟩ := Set.Finite.exists_minimalFor
    (fun uv : P × P => interval Q uv.1 uv.2)
    {uv | uv ∈ nearChords E a b ∧ z ∈ interval Q uv.1 uv.2} (hN.subset fun _ h => h.1)
    ⟨(a', a), ⟨Sym2.eq_swap ▸ ha', Or.inr (Or.inl rfl)⟩, hall⟩
  refine Set.mem_biUnion huv ?_
  rcases hzuv.2 with rfl | rfl | hb'
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨hz.1, hb', fun p q hpq hzpq => ?_⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨hu, hv, hne⟩ := hcon
  have hunl := hE.toIsSystem.not_linked huv.1 hpq
  have hnear : (p, q) ∈ nearChords E a b := by
    refine ⟨hpq, ?_⟩
    have := hz.2 p q hpq hzpq
    rcases huv.2 with h | h | h <;> grind [Between, Linked]
  have hsub : interval Q p q ⊆ interval Q u v := by
    intro w hw
    refine ⟨hw.1, ?_⟩
    have := hw.2
    grind [Between, Linked]
  have hsup := hmin ⟨hnear, ⟨hz.1, Or.inr (Or.inr hzpq)⟩⟩ hsub
  have h1 := (hsup ⟨hE.mem u v huv.1, Or.inl rfl⟩).2
  have h2 := (hsup ⟨hE.mem_right huv.1, Or.inr (Or.inl rfl)⟩).2
  grind [Between, Linked]

/-- An end of a system chord that crosses a chord is seen from it. -/
theorem left_mem_seen_of_linked (hE : IsSystem H Q E) {a b u v : P} (huv : s(u, v) ∈ E)
    (h : Linked u v a b) : u ∈ seen Q E a b := by
  refine ⟨hE.mem u v huv, fun p q hpq hu => ?_⟩
  have := hE.not_linked huv hpq
  grind [Between, Linked]

/-- If a chord crossing `ab` hides from `cd` an end of a chord crossing `ab` but not `cd`, it is
nearer to `cd`. -/
theorem linked_of_hidden {a b c d u v p q : P} (h : Linked a b c d) (hl : Linked u v a b)
    (hne : p ≠ q) (hunl : ¬Linked u v p q) (hu : Between p u q)
    (hc : c = u ∨ c = v ∨ Between u c v) (hd : d = u ∨ d = v ∨ Between u d v)
    (hc' : ¬Between p c q) (hd' : ¬Between p d q) :
    (∀ w, (w = q ∨ w = p ∨ Between q w p) → (w = u ∨ w = v ∨ Between u w v) ∧ w ≠ u) ∧
      Linked q p a b ∧ (c = q ∨ c = p ∨ Between q c p) ∧ (d = q ∨ d = p ∨ Between q d p) := by
  refine ⟨fun w hw => ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> grind (splits := 40) [Between, Linked]

/-- Two crossing chords see a common point. -/
theorem exists_mem_seen_of_linked (hA : IsActing H Q) (hE : IsPolygonal H Q E) {a b c d : P}
    (ha : a ∈ Q) (hb : b ∈ Q) (h : Linked a b c d) : ∃ z ∈ seen Q E a b, z ∈ seen Q E c d := by
  by_cases hnone : ∀ u v, s(u, v) ∈ E → ¬Linked u v a b
  · refine ⟨a, ⟨ha, fun u v _ hu => Or.inl hu⟩, ha, fun u v huv hu => ?_⟩
    have := hnone u v huv
    grind [Between, Linked]
  by_cases hboth : ∃ u v, s(u, v) ∈ E ∧ Linked u v a b ∧ Linked u v c d
  · obtain ⟨u, v, huv, h1, h2⟩ := hboth
    exact ⟨u, left_mem_seen_of_linked hE.toIsSystem huv h1,
      left_mem_seen_of_linked hE.toIsSystem huv h2⟩
  push Not at hnone hboth
  obtain ⟨u₀, v₀, huv₀, hl₀⟩ := hnone
  let S : Set (P × P) :=
    {uv | s(uv.1, uv.2) ∈ E ∧ Linked uv.1 uv.2 a b ∧
      (c = uv.1 ∨ c = uv.2 ∨ Between uv.1 c uv.2) ∧ (d = uv.1 ∨ d = uv.2 ∨ Between uv.1 d uv.2)}
  have hSne : S.Nonempty := by
    have hn := hboth u₀ v₀ huv₀ hl₀
    by_cases hk : (c = u₀ ∨ c = v₀ ∨ Between u₀ c v₀) ∧ (d = u₀ ∨ d = v₀ ∨ Between u₀ d v₀)
    · exact ⟨(u₀, v₀), huv₀, hl₀, hk⟩
    · refine ⟨(v₀, u₀), Sym2.eq_swap ▸ huv₀, linked_swap_left.mpr hl₀, ?_⟩
      grind [Between, Linked]
  have hSfin : S.Finite := (finite_nearChords hA hE ha hb).subset
    fun uv h => ⟨h.1, Or.inr (Or.inr h.2.1)⟩
  obtain ⟨⟨u, v⟩, ⟨huv, hl, hc, hd⟩, hmin⟩ :=
    Set.Finite.exists_minimalFor (fun uv : P × P => interval Q uv.1 uv.2) S hSfin hSne
  refine ⟨u, left_mem_seen_of_linked hE.toIsSystem huv hl, hE.mem u v huv, fun p q hpq hu => ?_⟩
  by_contra hcon
  push Not at hcon
  have hunl := hE.toIsSystem.not_linked huv hpq
  obtain ⟨hq, hl', hc', hd'⟩ :=
    linked_of_hidden h hl (hE.ne p q hpq) hunl hu hc hd hcon.1 hcon.2
  have hmem : (q, p) ∈ S := ⟨Sym2.eq_swap ▸ hpq, hl', hc', hd'⟩
  have hsub : interval Q q p ⊆ interval Q u v := fun w hw => ⟨hw.1, (hq w hw.2).1⟩
  exact (hq u (hmin hmem hsub ⟨hE.mem u v huv, Or.inl rfl⟩).2).2 rfl

/-- Only finitely many translates of one chord of a surface cross another. -/
theorem finite_setOf_linked_smul (hA : IsActing H Q) (hE : IsPolygonal H Q E) {a b c d : P}
    (ha : a ∈ Q) (hb : b ∈ Q) (hc : c ∈ Q) (hd : d ∈ Q) :
    {g : π | g ∈ H ∧ Linked (g • c) (g • d) a b}.Finite := by
  have hW := finite_seen hA hE ha hb
  refine ((finite_seen hA hE hc hd).biUnion fun z hz =>
    hA.finite_setOf_smul_mem hz.1 hW).subset ?_
  rintro g ⟨hg, hl⟩
  obtain ⟨z, hz, hz'⟩ := exists_mem_seen_of_linked hA hE ha hb (linked_comm.mp hl)
  have hcd : g⁻¹ • z ∈ seen Q E c d := by
    simpa using smul_mem_seen hA hE.toIsSystem (H.inv_mem hg) (hA.smul_mem g hg c hc)
      (hA.smul_mem g hg d hd) hz'
  exact Set.mem_biUnion hcd ⟨hg, by rwa [smul_inv_smul]⟩

/-- Finitely many chords of any system of a surface cross a given chord. -/
theorem IsSystem.finite_setOf_crosses (hQ : IsSurface H Q) {S : Set (Sym2 P)}
    (hS : IsSystem H Q S) {a b : P} (ha : a ∈ Q) (hb : b ∈ Q) :
    {c ∈ S | Crosses c s(a, b)}.Finite := by
  classical
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨F, hF⟩ := hS.finite_orbits
  let G : Sym2 P → Set π :=
      fun d => {g | g ∈ H ∧ translate g d ∈ S ∧ Crosses (translate g d) s(a, b)}
  have hG : ∀ d ∈ F, (G d).Finite := fun d _ => by
    induction d using Sym2.ind with
    | h p q =>
      by_cases hpq : p ∈ Q ∧ q ∈ Q
      · exact (finite_setOf_linked_smul hQ.toIsActing hE ha hb hpq.1 hpq.2).subset
          fun g ⟨hg, _, hc⟩ => ⟨hg, crosses_mk.mp hc⟩
      · refine Set.finite_empty.subset fun g ⟨hg, hm, _⟩ => hpq ?_
        have hm' : s(g • p, g • q) ∈ S := hm
        refine ⟨?_, ?_⟩
        · simpa using hQ.smul_mem g⁻¹ (H.inv_mem hg) _ (hS.mem _ _ hm')
        · simpa using hQ.smul_mem g⁻¹ (H.inv_mem hg) _ (hS.mem_right hm')
  refine (F.finite_toSet.biUnion fun d hd => (hG d hd).image (translate · d)).subset ?_
  rintro e ⟨he, hcr⟩
  obtain ⟨g, hg, d, hd, rfl⟩ := hF e he
  exact Set.mem_biUnion hd ⟨g, ⟨hg, he, hcr⟩, rfl⟩

end StableMappingClass.Chord
