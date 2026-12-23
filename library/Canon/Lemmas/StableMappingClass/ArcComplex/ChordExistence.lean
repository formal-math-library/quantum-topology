/-
Simple chords join any two marked points of a chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.Walk
import Canon.Lemmas.StableMappingClass.ArcComplex.Loops

/-!
# A simple chord between two marked points

The chords of a polygonal system connect all points.  Along a shortest path from one orbit to
another the orbits met are all different, so the chord from its start to each of its points
crosses neither its translates nor those of the later edges.

## Main results

* `reflTransGen_of_isPolygonal`: the chords of a polygonal system connect the points.
* `IsSurface.exists_isSimple`: a simple chord joins any two different orbits.
-/

namespace StableMappingClass.Chord

variable {π P : Type*} [Group π] [MulAction π P] [LinearOrder P]
variable {H : Subgroup π} {Q : Set P} {E : Set (Sym2 P)}

/-- Two chords with a common end that cross neither of two others with a common end cannot have
the outer ends of the pairs linked, if all six points that could meet differ. -/
private theorem not_linked_paths {a c b A C B : P} (hac : a ≠ c) (hcb : c ≠ b)
    (h₁ : ¬Linked a c A C) (h₂ : ¬Linked a c C B) (h₃ : ¬Linked c b A C)
    (h₄ : ¬Linked c b C B) (k₁ : C ≠ a) (k₂ : C ≠ b) (k₃ : C ≠ c) (k₄ : A ≠ c) (k₅ : B ≠ c) :
    ¬Linked a b A B := by
  grind (splits := 100) [Between, Linked]

/-- A chord crossing neither of two chords with a common end, and not ending there, does not
cross the chord between their outer ends. -/
private theorem not_linked_shortcut {a c b p q : P} (h₁ : ¬Linked a c p q) (h₂ : ¬Linked c b p q)
    (hp : p ≠ c) (hq : q ≠ c) : ¬Linked a b p q := by
  grind [Between, Linked]

/-- Unseparated points of a polygonal system are joined by its chords. -/
theorem reflTransGen_edge_of_unseparated (hA : IsActing H Q) (hE : IsPolygonal H Q E) {x z : P}
    (hx : x ∈ Q) (hz : z ∈ Q) (hu : Unseparated E x z) :
    Relation.ReflTransGen (fun u v => s(u, v) ∈ E) x z := by
  rcases eq_or_ne z x with rfl | hne
  · exact .refl
  by_cases hxz : s(x, z) ∈ E
  · exact .single hxz
  obtain ⟨y, hc, hgap⟩ := exists_inGap hA hE.toIsSystem hE.hasBoundary hx hz hne hxz
  obtain ⟨d, hd, hdz, -⟩ :=
    exists_walk hA hE.toIsSystem hE.hasBoundary hc (hE.finite_cycle hc) hgap hu hz
  subst hdz
  clear hu hne hxz hgap hc hz
  induction hd with
  | refl => exact .refl
  | tail _ ht ih => exact ih.tail ht.2.1

/-- The chords of a polygonal system connect all points. -/
theorem reflTransGen_of_isPolygonal (hA : IsActing H Q) (hE : IsPolygonal H Q E) {x z : P}
    (hx : x ∈ Q) (hz : z ∈ Q) : Relation.ReflTransGen (fun u v => s(u, v) ∈ E) x z := by
  obtain ⟨n, hn⟩ : ∃ n, {c ∈ E | Crosses c s(x, z)}.ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing x z with
  | _ n ih =>
    subst hn
    by_cases hu : Unseparated E x z
    · exact reflTransGen_edge_of_unseparated hA hE hx hz hu
    simp only [Unseparated, not_forall, not_not, exists_prop] at hu
    obtain ⟨c, hc, hcr⟩ := hu
    induction c using Sym2.ind with
    | h p q =>
      have hp := hE.mem p q hc
      have hfin := hE.finite_crosses x hx z hz
      have key : ∀ u v, (u = x ∧ v = p ∨ u = p ∧ v = z) →
          {d ∈ E | Crosses d s(u, v)} ⊂ {d ∈ E | Crosses d s(x, z)} := fun u v huv => by
        refine (Set.ssubset_iff_of_subset ?_).mpr ⟨s(p, q), ⟨hc, hcr⟩, fun k => ?_⟩
        · rintro d ⟨hd, hdc⟩
          induction d using Sym2.ind with
          | h r t =>
            refine ⟨hd, ?_⟩
            have := hE.not_linked hc hd
            rw [crosses_mk] at hdc hcr ⊢
            have hne := hE.ne r t hd
            clear * - this hdc hcr huv hne
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind [Between, Linked]
        · have := crosses_mk.mp k.2
          clear * - this huv
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> grind [Between, Linked]
      exact (ih _ (Set.ncard_lt_ncard (key x p (.inl ⟨rfl, rfl⟩)) hfin) hx hp rfl).trans
        (ih _ (Set.ncard_lt_ncard (key p z (.inr ⟨rfl, rfl⟩)) hfin) hp hz rfl)

/-- The points joined to the orbit of `o` by at most `n` chords of `E`. -/
private def reach (H : Subgroup π) (E : Set (Sym2 P)) (o : P) : ℕ → Set P
  | 0 => {y | ∃ g ∈ H, g • o = y}
  | n + 1 => {y | y ∈ reach H E o n ∨ ∃ z ∈ reach H E o n, s(z, y) ∈ E}

/-- The sets of points within given numbers of chords of an orbit are invariant. -/
private theorem smul_mem_reach (hE : IsSystem H Q E) {o y : P} {g : π} (hg : g ∈ H) :
    ∀ {n}, y ∈ reach H E o n → g • y ∈ reach H E o n
  | 0, ⟨k, hk, hy⟩ => ⟨g * k, H.mul_mem hg hk, by rw [mul_smul, hy]⟩
  | _ + 1, .inl h => .inl (smul_mem_reach hE hg h)
  | _ + 1, .inr ⟨z, hz, hzy⟩ =>
    .inr ⟨g • z, smul_mem_reach hE hg hz, hE.translate_mem g hg _ hzy⟩

omit [LinearOrder P] in
/-- The sets of points within given numbers of chords of an orbit grow with the number. -/
private theorem reach_mono {o : P} {n m : ℕ} (h : n ≤ m) : reach H E o n ⊆ reach H E o m := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact fun y hy => .inl (ih hy)

/-- Along a shortest path from an orbit the chord from its start is simple and crosses no chord
of the system with both ends farther from the orbit. -/
private theorem exists_chord_of_reach (hA : IsActing H Q) (hE : IsSystem H Q E) {o : P}
    (ho : o ∈ Q) : ∀ n y, y ∈ reach H E o (n + 1) → y ∉ reach H E o n →
    ∃ g ∈ H, y ∈ Q ∧ IsSimple H s(g • o, y) ∧ ∀ p q, s(p, q) ∈ E →
      p ∉ reach H E o n → q ∉ reach H E o n → ¬Linked (g • o) y p q := by
  intro n
  induction n with
  | zero =>
    rintro y (hy | ⟨_, ⟨g, hg, rfl⟩, hzy⟩) hny
    · exact absurd hy hny
    exact ⟨g, hg, hE.mem_right hzy,
      fun h hh => hE.not_crosses _ hzy _ (hE.translate_mem h hh _ hzy),
      fun p q hpq _ _ => hE.not_linked hzy hpq⟩
  | succ n ih =>
    rintro y (hy | ⟨z, hz, hzy⟩) hny
    · exact absurd hy hny
    have hnz : z ∉ reach H E o n := fun h => hny (.inr ⟨z, h, hzy⟩)
    obtain ⟨g, hg, hzQ, hsimple, hfar⟩ := ih z hz hnz
    have hga := hA.smul_mem g hg o ho
    have hyQ := hE.mem_right hzy
    have hny' : y ∉ reach H E o n := fun h => hny (.inl h)
    have h0 : g • o ∈ reach H E o n := reach_mono n.zero_le ⟨g, hg, rfl⟩
    refine ⟨g, hg, hyQ, fun h hh hcr => ?_, fun p q hpq hp hq => ?_⟩
    · rw [translate_mk, crosses_mk] at hcr
      rcases eq_or_ne h 1 with rfl | h1
      · simp only [one_smul] at hcr
        grind [Between, Linked]
      have hzy' : s(h • z, h • y) ∈ E := hE.translate_mem h hh _ hzy
      have hinv : ∀ {w}, w ∉ reach H E o n → h • w ∉ reach H E o n := fun hw k =>
        hw (by simpa using smul_mem_reach hE (H.inv_mem hh) k)
      have hh' := H.inv_mem hh
      refine not_linked_paths (c := z) (C := h • z) (fun e => hnz (e ▸ h0)) (hE.ne z y hzy) ?_
        (hfar _ _ hzy' (hinv hnz) (hinv hny')) ?_ (hE.not_linked hzy hzy')
        (fun e => hinv hnz (e ▸ h0)) (fun e => hny (e ▸ smul_mem_reach hE hh hz))
        (fun e => h1 (hA.eq_one_of_smul_eq h hh z hzQ e))
        (fun e => hnz (e ▸ smul_mem_reach hE hh h0)) (fun e => ?_) hcr
      · exact fun k => hsimple h hh (crosses_mk.mpr k)
      · intro k
        have hwit : ¬Linked (g • o) z (h⁻¹ • z) (h⁻¹ • y) :=
          hfar _ _ (hE.translate_mem h⁻¹ hh' _ hzy)
            (fun w => hnz (by simpa using smul_mem_reach hE hh w))
            (fun w => hny' (by simpa using smul_mem_reach hE hh w))
        rw [← hA.linked_smul_iff hh hga hzQ (hA.smul_mem _ hh' z hzQ) (hA.smul_mem _ hh' y hyQ),
          smul_inv_smul, smul_inv_smul] at hwit
        exact hwit (linked_comm.mp k)
      · have := smul_mem_reach hE hh' hz
        rw [← e, inv_smul_smul] at this
        exact hny this
    · have hpz : p ≠ z := fun e => hp (e ▸ hz)
      have hqz : q ≠ z := fun e => hq (e ▸ hz)
      exact not_linked_shortcut (hfar p q hpq (fun k => hp (.inl k)) (fun k => hq (.inl k)))
        (hE.not_linked hzy hpq) hpz hqz

/-- On a chord surface a simple chord joins any two different orbits of points. -/
theorem IsSurface.exists_isSimple (hQ : IsSurface H Q) {o₀ o₁ : P} (h₀ : o₀ ∈ Q) (h₁ : o₁ ∈ Q)
    (horb : ∀ g ∈ H, g • o₀ ≠ o₁) : ∃ g ∈ H, IsSimple H s(g • o₀, o₁) := by
  obtain ⟨E, hE⟩ := hQ.exists_polygonal
  obtain ⟨n, hn⟩ : ∃ n, o₁ ∈ reach H E o₀ n := by
    have := reflTransGen_of_isPolygonal hQ.toIsActing hE h₀ h₁
    clear h₁ horb
    induction this with
    | refl => exact ⟨0, 1, H.one_mem, one_smul _ _⟩
    | tail _ he ih => exact ⟨ih.choose + 1, .inr ⟨_, ih.choose_spec, he⟩⟩
  classical
  have hex : ∃ n, o₁ ∈ reach H E o₀ n := ⟨n, hn⟩
  have hpos : Nat.find hex ≠ 0 := fun e => by
    obtain ⟨g, hg, hgo⟩ : o₁ ∈ reach H E o₀ 0 := e ▸ Nat.find_spec hex
    exact horb g hg hgo
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hspec := Nat.find_spec hex
  rw [hm] at hspec
  obtain ⟨g, hg, -, hs, -⟩ := exists_chord_of_reach hQ.toIsActing hE.toIsSystem h₀ m o₁
    hspec (Nat.find_min hex (by omega))
  exact ⟨g, hg, hs⟩

end StableMappingClass.Chord
