/-
Connected multigraphs with as many edges are related by sliding edges.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.MapFold
import Mathlib.Logic.Relation

/-!
# Slides of edges

A finite multigraph is a multiset of pairs of vertices.  An edge may be reversed, and it may be
slid: each of its ends moves within its class of the graph without that edge.  If the vertices
are coloured, each edge has one colour and each vertex is joined to the hub of its colour, the
multigraph slides to the forest of stars at the hubs, with loops there, and the number of edges
of each colour stays.  This is how the discs between pieces may be moved.

## Main definitions

* `LowDimensionalTopology.EdgeSlides.Linked`, `LowDimensionalTopology.EdgeSlides.Step`.

## Main results

* `LowDimensionalTopology.EdgeSlides.exists_reflTransGen_stars`: slides to stars at the hubs.
* `LowDimensionalTopology.EdgeSlides.eq_loops_of_countP_eq`: the loops at the hubs are counted by colour.
-/

namespace LowDimensionalTopology.EdgeSlides

variable {V : Type*}

/-- Joined by edges. -/
def Linked (G : Multiset (V × V)) : V → V → Prop :=
  Relation.EqvGen fun a b => (a, b) ∈ G

/-- One reversal or slide of an edge. -/
inductive Step : Multiset (V × V) → Multiset (V × V) → Prop
  | reverse (u v : V) (G : Multiset (V × V)) : Step ((u, v) ::ₘ G) ((v, u) ::ₘ G)
  | slide (u v u' v' : V) (G : Multiset (V × V)) (hu : Linked G u u') (hv : Linked G v v') :
      Step ((u, v) ::ₘ G) ((u', v') ::ₘ G)

/-- Linked is symmetric. -/
theorem Linked.symm {G : Multiset (V × V)} {a b : V} (h : Linked G a b) : Linked G b a :=
  Relation.EqvGen.symm _ _ h

/-- Linked is transitive. -/
theorem Linked.trans {G : Multiset (V × V)} {a b c : V} (h : Linked G a b) (h' : Linked G b c) :
    Linked G a c :=
  Relation.EqvGen.trans _ _ _ h h'

/-- Without an edge a vertex is linked to one of its ends or linked as before. -/
theorem linked_erase {G : Multiset (V × V)} {u v a b : V} (h : Linked ((u, v) ::ₘ G) a b) :
    Linked G a b ∨ (Linked G a u ∨ Linked G a v) ∧ (Linked G b u ∨ Linked G b v) := by
  induction h with
  | rel x y hxy =>
    rcases Multiset.mem_cons.1 hxy with e | e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Or.inr ⟨Or.inl (.refl _), Or.inr (.refl _)⟩
    · exact Or.inl (.rel _ _ e)
  | refl x => exact Or.inl (.refl x)
  | symm x y _ ih =>
    rcases ih with ih | ⟨h1, h2⟩
    · exact Or.inl ih.symm
    · exact Or.inr ⟨h2, h1⟩
  | trans x y z _ _ ih ih' =>
    rcases ih with ih | ⟨h1, h2⟩
    · rcases ih' with ih' | ⟨h1', h2'⟩
      · exact Or.inl (ih.trans ih')
      · exact Or.inr ⟨h1'.imp ih.trans ih.trans, h2'⟩
    · rcases ih' with ih' | ⟨-, h2'⟩
      · exact Or.inr ⟨h1, h2.imp ih'.symm.trans ih'.symm.trans⟩
      · exact Or.inr ⟨h1, h2'⟩

/-- A step keeps vertices linked. -/
theorem Step.linked_mono {G G' : Multiset (V × V)} (h : Step G G') {a b : V}
    (hab : Linked G a b) : Linked G' a b := by
  have mono : ∀ (K : Multiset (V × V)) (e : V × V) {p q : V}, Linked K p q →
      Linked (e ::ₘ K) p q := fun K e p q hpq =>
    Relation.EqvGen.mono (r := fun a b => (a, b) ∈ K)
      (fun _ _ hh => Multiset.mem_cons_of_mem hh) p q hpq
  induction hab with
  | rel x y hxy =>
    rcases h with ⟨u, v, K⟩ | ⟨u, v, u', v', K, hu, hv⟩
    · rcases Multiset.mem_cons.1 hxy with e | e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Linked.symm (.rel _ _ (Multiset.mem_cons_self _ _))
      · exact .rel _ _ (Multiset.mem_cons_of_mem e)
    · rcases Multiset.mem_cons.1 hxy with e | e
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact Linked.trans (mono K _ hu) (Linked.trans
          (Relation.EqvGen.rel u' v' (Multiset.mem_cons_self (u', v') K)) (mono K _ hv).symm)
      · exact .rel _ _ (Multiset.mem_cons_of_mem e)
  | refl x => exact .refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

variable {ι : Type*} {c : V → ι}

/-- Each edge has one colour. -/
def IsColoured (c : V → ι) (G : Multiset (V × V)) : Prop :=
  ∀ e ∈ G, c e.1 = c e.2

/-- Linked vertices have one colour. -/
theorem IsColoured.eq_of_linked {G : Multiset (V × V)} (hG : IsColoured c G) {a b : V}
    (h : Linked G a b) : c a = c b := by
  induction h with
  | rel x y hxy => exact hG _ hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- A step keeps the colours of edges. -/
theorem Step.isColoured {G G' : Multiset (V × V)} (h : Step G G') (hG : IsColoured c G) :
    IsColoured c G' := by
  rcases h with ⟨u, v, K⟩ | ⟨u, v, u', v', K, hu, hv⟩
  all_goals
    intro e he
    rcases Multiset.mem_cons.1 he with rfl | he
  · exact (hG _ (Multiset.mem_cons_self _ _)).symm
  · exact hG _ (Multiset.mem_cons_of_mem he)
  · have hK : IsColoured c K := fun e he => hG e (Multiset.mem_cons_of_mem he)
    exact (hK.eq_of_linked hu).symm.trans
      ((hG _ (Multiset.mem_cons_self _ _)).trans (hK.eq_of_linked hv))
  · exact hG _ (Multiset.mem_cons_of_mem he)

/-- A step keeps the number of edges of each colour. -/
theorem Step.countP_eq [DecidableEq ι] {G G' : Multiset (V × V)} (h : Step G G')
    (hG : IsColoured c G) (j : ι) :
    G'.countP (fun e => c e.1 = j) = G.countP fun e => c e.1 = j := by
  rcases h with ⟨u, v, K⟩ | ⟨u, v, u', v', K, hu, -⟩
  · rw [Multiset.countP_cons, Multiset.countP_cons,
      show c u = c v from hG _ (Multiset.mem_cons_self _ _)]
  · have hK : IsColoured c K := fun e he => hG e (Multiset.mem_cons_of_mem he)
    rw [Multiset.countP_cons, Multiset.countP_cons, show c u = c u' from hK.eq_of_linked hu]

variable [Fintype V] [DecidableEq V]

/-- The edges from the hubs to the other vertices, one each. -/
def stars (c : V → ι) (hub : ι → V) : Multiset (V × V) :=
  (Finset.univ.filter fun v => v ≠ hub (c v)).val.map fun v => (hub (c v), v)

/-- The edges that do not start at a hub, and those that do not end there. -/
def disorder (c : V → ι) (hub : ι → V) (G : Multiset (V × V)) : ℕ :=
  2 * (G.filter fun e => e.1 ≠ hub (c e.1)).card + (G.filter fun e => e.2 ≠ hub (c e.2)).card

/-- **A coloured multigraph with linked colours slides to stars at the hubs, with loops there.** -/
theorem exists_reflTransGen_stars (hub : ι → V) (G : Multiset (V × V)) (hcol : IsColoured c G)
    (hG : ∀ a, Linked G a (hub (c a))) :
    ∃ L : Multiset V, (∀ v ∈ L, v = hub (c v)) ∧
      Relation.ReflTransGen Step G (stars c hub + L.map fun v => (v, v)) := by
  induction hn : disorder c hub G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  have next_step : ∀ G', Step G G' → disorder c hub G' < n →
      ∃ L : Multiset V, (∀ v ∈ L, v = hub (c v)) ∧
        Relation.ReflTransGen Step G (stars c hub + L.map fun v => (v, v)) := fun G' hs hlt => by
    obtain ⟨L, hL, h⟩ :=
      ih _ hlt G' (hs.isColoured hcol) (fun a => hs.linked_mono (hG a)) rfl
    exact ⟨L, hL, h.head hs⟩
  have hhub : ∀ a, c (hub (c a)) = c a := fun a => (hcol.eq_of_linked (hG a)).symm
  by_cases hfst : ∃ e ∈ G, e.1 ≠ hub (c e.1)
  · obtain ⟨⟨u, v⟩, he, hu⟩ := hfst
    obtain ⟨K, rfl⟩ := Multiset.exists_cons_of_mem he
    have hu' : u ≠ hub (c u) := hu
    have huv : c u = c v := hcol _ (Multiset.mem_cons_self _ _)
    have hh : hub (c (hub (c u))) = hub (c u) := by rw [hhub]
    by_cases hv : v = hub (c u)
    · subst hv
      exact next_step _ (.reverse u _ K) (by simp [← hn, disorder, hh, hu']; omega)
    · have hv' : v ≠ hub (c v) := huv ▸ hv
      have key : Linked K u (hub (c u)) ∨ Linked K v (hub (c u)) := by
        rcases linked_erase (hG u) with h1 | ⟨-, h2 | h2⟩
        exacts [Or.inl h1, Or.inl h2.symm, Or.inr h2.symm]
      rcases key with h1 | h1
      · exact next_step _ (.slide u v (hub (c u)) v K h1 (.refl v))
          (by simp [← hn, disorder, hv', hu', hh])
      · exact next_step _ (.slide u v u (hub (c u)) K (.refl u) h1)
          (by simp [← hn, disorder, hv', hu', hh])
  push Not at hfst
  by_cases hrep : ∃ v K, v ≠ hub (c v) ∧ G = (hub (c v), v) ::ₘ (hub (c v), v) ::ₘ K
  · obtain ⟨v, K, hv, rfl⟩ := hrep
    have hh : hub (c (hub (c v))) = hub (c v) := by rw [hhub]
    exact next_step _ (.slide (hub (c v)) v (hub (c v)) (hub (c v)) ((hub (c v), v) ::ₘ K)
      (.refl _) (Linked.symm (.rel _ _ (Multiset.mem_cons_self _ _))))
      (by simp [← hn, disorder, hv, hh])
  push Not at hrep
  have hcount : ∀ v, v ≠ hub (c v) → G.count (hub (c v), v) = 1 := fun v hv => by
    have hmem : (hub (c v), v) ∈ G := by
      by_contra hno
      have hiso : ∀ {a b}, Linked G a b → (a = v ↔ b = v) := by
        intro a b hab
        induction hab with
        | rel x y hxy =>
          have hx : x = hub (c x) := hfst _ hxy
          refine iff_of_false (fun e => hv (e ▸ hx)) fun e => ?_
          subst e
          rw [show c x = c y from hcol _ hxy] at hx
          exact hno (hx ▸ hxy)
        | refl x => rfl
        | symm x y _ ih => exact ih.symm
        | trans x y z _ _ ih ih' => exact ih.trans ih'
      exact hv ((hiso (hG v)).1 rfl).symm
    refine le_antisymm ?_ (Multiset.count_pos.2 hmem)
    by_contra! h2
    obtain ⟨K, rfl⟩ := Multiset.exists_cons_of_mem hmem
    rw [Multiset.count_cons_self] at h2
    obtain ⟨K', rfl⟩ := Multiset.exists_cons_of_mem
      (Multiset.count_pos.1 (by omega) : (hub (c v), v) ∈ K)
    exact hrep v K' hv rfl
  have hother : G.filter (fun e => e.2 ≠ hub (c e.2)) = stars c hub := by
    refine Multiset.ext.2 fun e => ?_
    obtain ⟨x, v⟩ := e
    have hinj : Function.Injective fun v : V => (hub (c v), v) :=
      fun _ _ e => (Prod.mk.inj e).2
    rw [Multiset.count_filter]
    by_cases hv : v = hub (c v)
    · rw [if_neg (not_not.2 hv), stars, eq_comm, Multiset.count_eq_zero]
      rintro hm
      obtain ⟨w, hw, e⟩ := Multiset.mem_map.1 hm
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      exact (Finset.mem_filter.1 hw).2 hv
    rw [if_pos hv]
    by_cases hx : x = hub (c v)
    · subst hx
      rw [hcount v hv, stars, Multiset.count_map_eq_count' _ _ hinj,
        Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)]
    · rw [stars, Multiset.count_eq_zero.2, eq_comm, Multiset.count_eq_zero]
      · rintro hm
        obtain ⟨w, -, e⟩ := Multiset.mem_map.1 hm
        obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        exact hx e1.symm
      · intro hm
        exact hx ((hfst _ hm).trans (congrArg hub (hcol _ hm)))
  refine ⟨(G.filter fun e => ¬ e.2 ≠ hub (c e.2)).map Prod.snd, fun v hv => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hv
    exact not_not.1 (Multiset.mem_filter.1 he).2
  · suffices G = stars c hub + ((G.filter fun e => ¬ e.2 ≠ hub (c e.2)).map Prod.snd).map
        fun v => (v, v) from this ▸ .refl
    conv_lhs => rw [← Multiset.filter_add_not (fun e : V × V => e.2 ≠ hub (c e.2)) G, hother]
    congr 1
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun e he => ?_).trans (Multiset.map_id _) |>.symm
    obtain ⟨hm, h2⟩ := Multiset.mem_filter.1 he
    refine Prod.ext ?_ rfl
    show e.2 = e.1
    exact (not_not.1 h2).trans ((congrArg hub (hcol e hm).symm).trans (hfst e hm).symm)

omit [Fintype V] in
/-- **The loops at the hubs are determined by their numbers in each colour.** -/
theorem eq_loops_of_countP_eq [DecidableEq ι] {hub : ι → V} {L L' : Multiset V}
    (hL : ∀ v ∈ L, v = hub (c v)) (hL' : ∀ v ∈ L', v = hub (c v))
    (h : ∀ j, L.countP (fun v => c v = j) = L'.countP fun v => c v = j) : L = L' := by
  refine Multiset.ext.2 fun v => ?_
  have key : ∀ M : Multiset V, (∀ w ∈ M, w = hub (c w)) →
      M.count v = if v = hub (c v) then M.countP (fun w => c w = c v) else 0 := fun M hM => by
    split_ifs with hv
    · rw [Multiset.count]
      refine Multiset.countP_congr rfl fun w hw => propext ⟨fun e => e ▸ rfl, fun e => ?_⟩
      rw [hM w hw, e, ← hv]
    · exact Multiset.count_eq_zero.2 fun hm => hv (hM v hm)
  rw [key L hL, key L' hL', h]

end LowDimensionalTopology.EdgeSlides
