/-
Loop-free vertices inside the sides of loops.
-/
import Canon.Lemmas.Topology.TriangleGluing.Loop
import Canon.Lemmas.Topology.TriangleGluing.Star

/-!
# Inside a loop

The ends of a loop are one vertex.  In a sphere a loop bounds a set of triangles on either side,
and inside it some vertex is free of loops.
-/

open Equiv

namespace ClosedTriangleGluing

variable {α : Type} {L : ClosedTriangleGluing α}

/-- The two ends of the side are one vertex. -/
def IsLoop (L : ClosedTriangleGluing α) (s : α × Fin 3) : Prop :=
  ∀ v v', L.IsEnd v s → L.IsEnd v' s → v = v'

/-- A glued side is a loop when the side is. -/
theorem isLoop_partner {s : α × Fin 3} : L.IsLoop (L.partner s) ↔ L.IsLoop s := by
  simp [IsLoop, isEnd_partner]

/-- A side with two distinct corners at its ends is a loop when they are one vertex. -/
theorem isLoop_iff {t : α} {a b b' : Fin 3} (hb : a ≠ b) (hb' : a ≠ b') (hne : b ≠ b') :
    L.IsLoop (t, a) ↔ L.vertexAt (t, b) = L.vertexAt (t, b') := by
  refine ⟨fun h => h _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩, fun h => ?_⟩
  have k : ∀ a b b' c : Fin 3, a ≠ b → a ≠ b' → b ≠ b' → a ≠ c → c = b ∨ c = b' := by decide
  rintro v v' ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
  rcases k a b b' c hb hb' hne hc with rfl | rfl <;>
    rcases k a _ _ c' hb hb' hne hc' with rfl | rfl <;> first | rfl | exact h | exact h.symm

/-- A loop bounds a set of triangles that misses the triangle of the given side of it. -/
theorem IsSphere.exists_side_set [Finite α] (hL : L.IsSphere) {f : α × Fin 3} (hf : L.IsLoop f) :
    ∃ S : Set α, f.1 ∉ S ∧ (L.partner f).1 ∈ S ∧
      ∀ g, ¬(g.1 ∈ S ↔ (L.partner g).1 ∈ S) ↔ L.OnEdge f g := by
  classical
  have k : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide
  obtain ⟨k1, k2, k3⟩ := k f.2
  obtain ⟨S, hS⟩ := IsSphere.exists_bounded_set L hL ((isLoop_iff k1 k2 k3).1 hf)
  have hfS := (hS f).2 (Or.inl rfl)
  by_cases h : f.1 ∈ S
  · refine ⟨Sᶜ, by simpa using h, fun h' => hfS (iff_of_true h h'), fun g => ?_⟩
    rw [Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
    exact hS g
  · exact ⟨S, h, by_contra fun h' => hfS (iff_of_false h h'), hS⟩

/-- The triangles on the two sides of a loop differ. -/
theorem IsSphere.loop_ne_self [Finite α] (hL : L.IsSphere) {f : α × Fin 3} (hf : L.IsLoop f) :
    (L.partner f).1 ≠ f.1 := fun he => by
  obtain ⟨S, h1, h2, -⟩ := hL.exists_side_set hf
  exact h1 (he ▸ h2)

/-- Inside a loop there is a vertex without loops, all of whose corners lie inside. -/
theorem IsSphere.exists_inner [Finite α] (hL : L.IsSphere) (S : Set α) :
    ∀ {f : α × Fin 3}, L.IsLoop f → f.1 ∉ S →
      (∀ g, ¬(g.1 ∈ S ↔ (L.partner g).1 ∈ S) ↔ L.OnEdge f g) →
      ∃ w, L.IsLoopFree w ∧ ∀ c, L.vertexAt c = w → c.1 ∈ S := by
  induction hS : S.ncard using Nat.strong_induction_on generalizing S with
  | _ N ih =>
    intro f hf hfS hb
    by_cases hex : ∃ g, g.1 ∈ S ∧ L.IsLoop g ∧ ¬L.OnEdge f g
    · obtain ⟨g, hgS, hg, hfg⟩ := hex
      have hgS' : (L.partner g).1 ∈ S := by
        have := mt (hb g).1 hfg
        rw [not_not] at this
        exact this.1 hgS
      obtain ⟨S', hout, g', hg', hg'S, hb'⟩ : ∃ S' : Set α, f.1 ∉ S' ∧ ∃ g', L.OnEdge g g' ∧
          g'.1 ∉ S' ∧ ∀ h, ¬(h.1 ∈ S' ↔ (L.partner h).1 ∈ S') ↔ L.OnEdge g h := by
        obtain ⟨S', h1, h2, hb'⟩ := hL.exists_side_set hg
        by_cases hfS' : f.1 ∈ S'
        · refine ⟨S'ᶜ, by simpa using hfS', L.partner g, Or.inr rfl, by simpa using h2, fun h => ?_⟩
          rw [Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not]
          exact hb' h
        · exact ⟨S', hfS', g, Or.inl rfl, h1, hb'⟩
      have hsub : S' ⊆ S := by
        intro x hx
        by_contra hxS
        have hall := hL.eq_univ_of_closed (S := {y | y ∈ S' ∧ y ∉ S}) ⟨hx, hxS⟩ fun h hh => by
          obtain ⟨hh', hhS⟩ := hh
          refine ⟨by_contra fun hn => ?_, fun hn => ?_⟩
          · rcases (hb' h).1 (fun i => hn (i.1 hh')) with rfl | rfl
            exacts [hhS hgS, hhS hgS']
          · rcases (hb h).1 (fun i => hhS (i.2 hn)) with rfl | rfl
            · exact hout hh'
            · exact hfS (by rwa [L.partner_partner] at hn)
        exact hout (hall f.1).1
      have hlt : S'.ncard < N := by
        rw [← hS]
        refine Set.ncard_lt_ncard ⟨hsub, fun hsup => hg'S (hsup ?_)⟩ S.toFinite
        rcases hg' with rfl | rfl
        exacts [hgS, hgS']
      have hlg' : L.IsLoop g' := by
        rcases hg' with rfl | rfl
        exacts [hg, isLoop_partner.2 hg]
      obtain ⟨w, hw, hwS⟩ := ih _ hlt S' rfl hlg' hg'S fun h => by
        rw [hb' h]
        rcases hg' with rfl | rfl
        · exact Iff.rfl
        · simp [OnEdge, L.partner_partner, or_comm]
      exact ⟨w, hw, fun c hc => hsub (hwS c hc)⟩
    · push Not at hex
      have hpf : (L.partner f).1 ∈ S := by
        have := (hb f).2 (Or.inl rfl)
        by_contra h'
        exact this (iff_of_false hfS h')
      obtain ⟨a, ha⟩ : ∃ a : Fin 3, ¬L.OnEdge f ((L.partner f).1, a) := by
        obtain ⟨a, ha⟩ : ∃ a, a ≠ (L.partner f).2 :=
          ⟨(L.partner f).2 + 1, by generalize (L.partner f).2 = x; revert x; decide⟩
        refine ⟨a, fun h => ?_⟩
        rcases h with h | h
        · exact hfS (by rw [← congrArg Prod.fst h]; exact hpf)
        · exact ha (congrArg Prod.snd h)
      have hnl : ¬L.IsLoop ((L.partner f).1, a) := fun h => ha (hex _ hpf h)
      obtain ⟨b, hbne⟩ : ∃ b, ¬L.IsEnd (L.vertexAt ((L.partner f).1, b)) f := by
        by_contra h
        push Not at h
        refine hnl ?_
        rintro _ _ ⟨b, -, rfl⟩ ⟨b', -, rfl⟩
        exact hf _ _ (h b) (h b')
      have hcl : ∀ c, L.vertexAt c = L.vertexAt ((L.partner f).1, b) → c.1 ∈ S := by
        intro c hc
        refine (mem_of_vertexAt_eq (P := fun d => L.IsEnd (L.vertexAt d) f ∨ d.1 ∈ S) ?_
          hc).2 (Or.inr hpf) |>.resolve_left (by rw [hc]; exact hbne)
        intro d x hx
        rw [L.vertexAt_map hx]
        by_cases he : L.IsEnd (L.vertexAt d) f
        · simp [he]
        · have hd : d.1 ∈ S ↔ (L.partner (d.1, x)).1 ∈ S := by
            by_contra hcon
            exact he (((hb (d.1, x)).1 hcon).isEnd_iff.1 ⟨d.2, hx, rfl⟩)
          simp [he, hd]
      refine ⟨L.vertexAt ((L.partner f).1, b), ?_, hcl⟩
      intro t c c' hc hc'
      by_contra hne
      obtain ⟨x, hx, hx'⟩ : ∃ x : Fin 3, x ≠ c ∧ x ≠ c' := by
        have k : ∀ c c' : Fin 3, ∃ x : Fin 3, x ≠ c ∧ x ≠ c' := by decide
        exact k c c'
      refine hbne ((hex (t, x) (hcl (t, c) hc :)
        ((isLoop_iff hx hx' hne).2 (hc.trans hc'.symm))).isEnd_iff.1
        ⟨c, hx, hc⟩)

end ClosedTriangleGluing
