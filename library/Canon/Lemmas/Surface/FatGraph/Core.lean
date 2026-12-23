/-
The core of a subgraph of a fat graph.
-/
import Canon.Lemmas.Surface.FatGraph.Moves
import Canon.Lemmas.Surface.FatGraph.PathEquiv

/-!
# Cores of subgraphs

* `Surface.FatGraph.subBlowUp`: a subgraph with the circles at the marked vertices which it meets.
* `Surface.FatGraph.core`: the darts of the cyclically reduced closed paths in a set.
* `Surface.FatGraph.IsCircleDart`: the boundary cycle of a dart lies in a set with two darts at
  each of its vertices.
* `Surface.FatGraph.isCircleDart_or_of_sides`: in a connected graph a proper set all boundary
  cycles of which are boundary cycles of the graph consists of circles.
-/

noncomputable section

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- The darts of the blown up graph over a subgraph: its own darts and the circles at the marked
vertices which it meets. -/
def subBlowUp (G : FatGraph) (A : Set G.Dart) : Set G.blowUp.Dart :=
  {x | Sum.elim (fun d => d ∈ A) (fun p => ∃ a ∈ A, G.SameVertex p.1.1 a) x}

@[simp] theorem inl_mem_subBlowUp {A : Set G.Dart} {d : G.Dart} :
    (.inl d : G.blowUp.Dart) ∈ G.subBlowUp A ↔ d ∈ A := Iff.rfl

@[simp] theorem inr_mem_subBlowUp {A : Set G.Dart} {p : {d // d ∈ G.marked} × Bool} :
    (.inr p : G.blowUp.Dart) ∈ G.subBlowUp A ↔ ∃ a ∈ A, G.SameVertex p.1.1 a := Iff.rfl

/-- The darts on the cyclically reduced closed paths in a set of darts. -/
def core (G : FatGraph) (A : Set G.Dart) : Set G.Dart :=
  {e | ∃ (u : G.Dart) (l : List G.Dart),
    G.IsWalk u l u ∧ G.IsReduced (l ++ l) ∧ (∀ x ∈ l, x ∈ A) ∧ e ∈ l}

/-- The boundary cycle of `c` stays in `B`, and at each of its vertices `B` has only the two
darts of the cycle. -/
def IsCircleDart (G : FatGraph) (B : Set G.Dart) (c : G.Dart) : Prop :=
  ∀ n : ℕ, G.next^[n] c ∈ B ∧
    ∀ z ∈ B, G.SameVertex z (G.next^[n + 1] c) →
      z = G.next^[n + 1] c ∨ z = G.τ (G.next^[n] c)

theorem core_subset (A : Set G.Dart) : G.core A ⊆ A := by
  rintro e ⟨u, l, -, -, hA, he⟩
  exact hA e he

/-- **Sets of circles.**  In a connected graph without vertices of valence one let a proper set of
edges be such that the boundary cycle of each of its darts stays in it or runs back along a
circle of it.  Then every edge of it lies on a circle which is a boundary cycle on one side only. -/
theorem isCircleDart_or_of_sides {B : Set G.Dart}
    (hconn : ∀ Q : Set G.Dart, (∀ d ∈ Q, G.σ d ∈ Q ∧ G.τ d ∈ Q) → Q.Nonempty → Q = Set.univ)
    (hleaf : ∀ d, G.σ d ≠ d) (hτ : ∀ d ∈ B, G.τ d ∈ B) (hB : B ≠ Set.univ)
    (h : ∀ e ∈ B, (∀ n, G.next^[n] e ∈ B) ∨ G.IsCircleDart B (G.τ e)) {e : G.Dart} (he : e ∈ B) :
    (G.IsCircleDart B e ∨ G.IsCircleDart B (G.τ e)) ∧
      ¬ ((∀ n, G.next^[n] e ∈ B) ∧ ∀ n, G.next^[n] (G.τ e) ∈ B) := by
  set Q : Set G.Dart := {d | (∀ n, G.next^[n] d ∈ B) ∧ ∀ n, G.next^[n] (G.τ d) ∈ B} with hQ
  have hQτ : ∀ d ∈ Q, G.τ d ∈ Q := fun d hd => ⟨hd.2, by simpa [G.τ_τ] using hd.1⟩
  have hQnext : ∀ d ∈ Q, G.next d ∈ Q := by
    intro d hd
    refine ⟨fun n => Function.iterate_succ_apply G.next n d ▸ hd.1 (n + 1), ?_⟩
    rcases h _ (hτ _ (show G.next d ∈ B from hd.1 1)) with h' | h'
    · exact h'
    -- the cycle of `d` is a circle, so the cycle of its reverse passes the reverse of its image
    have hinj : Function.Injective G.next :=
      G.σ.injective.comp (Function.Involutive.injective G.τ_τ)
    obtain ⟨p, hp, hper⟩ := hinj.mem_periodicPts (G.τ d)
    obtain ⟨q, hq, hqer⟩ := hinj.mem_periodicPts d
    rw [G.τ_τ] at h'
    set y := G.next^[p - 1] (G.τ d) with hy
    have hyd : G.next y = G.τ d := by
      rw [hy, ← Function.iterate_succ_apply' G.next, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
      exact hper
    have hyv : G.SameVertex (G.τ y) (G.next d) := by
      refine ((sameVertex_σ (G.τ y)).trans ?_).trans (sameVertex_σ (G.τ d))
      rw [show G.σ (G.τ y) = G.τ d from hyd]
    obtain ⟨-, h2⟩ := h' (q - 1)
    have hd' : G.next^[q - 1] (G.next d) = d := by
      rw [← Function.iterate_succ_apply G.next, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
      exact hqer
    rw [Function.iterate_succ_apply' G.next, hd'] at h2
    have hyB : G.τ y ∈ B := hτ _ (hd.2 (p - 1))
    rcases h2 _ hyB hyv with hh | hh
    · intro n
      rw [show G.τ (G.next d) = y by rw [← hh, G.τ_τ], hy, ← Function.iterate_add_apply]
      exact hd.2 _
    · exact absurd ((congrArg G.σ hh).symm.trans hyd) (hleaf _)
  have hQσ : ∀ d ∈ Q, G.σ d ∈ Q := fun d hd => by
    simpa [next, G.τ_τ] using hQnext _ (hQτ d hd)
  have hno : ∀ d, d ∉ Q := fun d hd => hB (Set.eq_univ_of_forall fun x => by
    have := hconn Q (fun z hz => ⟨hQσ z hz, hQτ z hz⟩) ⟨d, hd⟩
    exact ((this ▸ Set.mem_univ x : x ∈ Q)).1 0)
  refine ⟨?_, hno e⟩
  rcases h e he with h' | h'
  · rcases h _ (hτ e he) with h'' | h''
    · exact absurd ⟨h', h''⟩ (hno e)
    · exact Or.inl (by rwa [G.τ_τ] at h'')
  · exact Or.inr h'

/-! ### Closed paths in cores -/

section Core

variable {A : Set G.Dart} {e u v : G.Dart} {l : List G.Dart}

theorem exists_eq_append_of_mem_double {a : G.Dart} (h : G.IsReduced (l ++ l)) (ha : a ∈ l) :
    ∃ p q, l = p ++ a :: q ∧ G.IsReduced ((a :: (q ++ p)) ++ (a :: (q ++ p))) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
  refine ⟨p, q, rfl, ?_⟩
  have h3 : G.IsReduced ((p ++ a :: q) ++ (p ++ a :: q) ++ (p ++ a :: q)) :=
    List.IsChain.append_overlap h h (by simp)
  rw [show (p ++ a :: q) ++ (p ++ a :: q) ++ (p ++ a :: q) =
    p ++ ((a :: (q ++ p)) ++ (a :: (q ++ p))) ++ (a :: q) by simp] at h3
  exact (List.isChain_append.1 (List.isChain_append.1 h3).1).2.1

/-- A boundary cycle which never turns back is in the core. -/
theorem iterate_next_mem_core {c : G.Dart} (hA : ∀ n, G.next^[n] c ∈ A)
    (hne : ∀ n, G.next (G.next^[n] c) ≠ G.τ (G.next^[n] c)) (n : ℕ) :
    G.next^[n] c ∈ G.core A := by
  have hinj : Function.Injective G.next :=
    G.σ.injective.comp (Function.Involutive.injective G.τ_τ)
  obtain ⟨q, hq, hqer⟩ := hinj.mem_periodicPts c
  have hwalk : ∀ k, G.IsWalk c ((List.range k).map (G.next^[·] c)) (G.next^[k] c) := fun k => by
    induction k with
    | zero => exact isWalk_refl _
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton]
      refine ih.append ((isWalk_singleton _).congr_end ?_)
      rw [Function.iterate_succ_apply']
      exact sameVertex_σ _
  refine ⟨c, (List.range q).map (G.next^[·] c), by simpa [hqer.eq] using hwalk q, ?_,
    fun x hx => ?_,
    List.mem_map.2 ⟨n % q, List.mem_range.2 (Nat.mod_lt _ hq), hqer.iterate_mod_apply n⟩⟩
  · have e : (List.range q).map (G.next^[·] c) ++ (List.range q).map (G.next^[·] c) =
        (List.range (q + q)).map (G.next^[·] c) := by
      rw [List.range_add, List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      show _ = G.next^[q + i] _
      rw [add_comm q i, Function.iterate_add_apply, hqer.eq]
    rw [e, IsReduced, List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_map, List.getElem_range, Function.iterate_succ_apply']
    exact hne i
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hA i

/-- A dart of the core starts a cyclically reduced closed path of the core. -/
theorem exists_loop_of_mem_core (he : e ∈ G.core A) :
    ∃ l, G.IsWalk e (e :: l) e ∧ G.IsReduced ((e :: l) ++ (e :: l)) ∧
      ∀ x ∈ e :: l, x ∈ G.core A := by
  obtain ⟨u, m, hw, hr, hA, hm⟩ := he
  obtain ⟨p, q, rfl, hr'⟩ := exists_eq_append_of_mem_double hr hm
  obtain ⟨w, hp, h1, h2⟩ := isWalk_append.1 hw
  refine ⟨q ++ p, ⟨SameVertex.refl G e, h2.append (hp.congr_end h1)⟩, hr',
    fun x hx => ⟨u, _, hw, hr, hA, ?_⟩⟩
  simp only [List.mem_cons, List.mem_append] at hx ⊢
  tauto

theorem τ_mem_core (hA : G.IsSubgraph A) (he : e ∈ G.core A) : G.τ e ∈ G.core A := by
  obtain ⟨u, m, hw, hr, hm, he'⟩ := he
  refine ⟨u, G.revWalk m, hw.revWalk, ?_, ?_, ?_⟩
  · rw [← revWalk_append]
    exact List.isChain_map_of_isChain G.τ (fun x y hxy hyx => hxy (by
      rw [G.τ_τ] at hyx
      exact hyx.symm)) (List.isChain_reverse.2 hr)
  · rintro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hA _ (hm y (List.mem_reverse.1 hy))
  · exact List.mem_map.2 ⟨e, List.mem_reverse.2 he', rfl⟩

/-- At the head of a dart of the core the core has another dart. -/
theorem exists_mem_core_head (he : e ∈ G.core A) :
    ∃ y ∈ G.core A, G.SameVertex (G.τ e) y ∧ y ≠ G.τ e := by
  obtain ⟨l, hw, hr, hc⟩ := exists_loop_of_mem_core he
  cases l with
  | nil =>
    refine ⟨e, he, hw.2, ?_⟩
    simpa [FatGraph.IsReduced] using hr
  | cons y l =>
    exact ⟨y, hc y (by simp), hw.2.1, (List.isChain_cons_cons.1 hr).1⟩

/-- **Paths between vertices of the core.**  A reduced path of the set between vertices of its
core runs in the core. -/
theorem mem_core_of_isWalk (hA : G.IsSubgraph A) :
    ∀ {l : List G.Dart} {u v a b : G.Dart}, G.IsWalk u l v → G.IsReduced l → (∀ x ∈ l, x ∈ A) →
      a ∈ G.core A → G.SameVertex a u → b ∈ G.core A → G.SameVertex b v →
      ∀ x ∈ l, x ∈ G.core A := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  intro u v a b hw hr hlA ha hau hb hbv
  rcases l with _ | ⟨h, t⟩
  · simp
  by_cases hh : h ∈ G.core A
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hh
    · exact ih t.length (by simp) rfl hw.2 hr.tail (fun y hy => hlA y (List.mem_cons_of_mem h hy))
        (τ_mem_core hA hh) (SameVertex.refl G _) hb hbv x hx
  obtain ⟨m, z, hmz⟩ : ∃ m z, h :: t = m ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil h t)).symm⟩
  by_cases hz : z ∈ G.core A
  · rw [hmz] at hw hr hlA ⊢
    obtain ⟨w, hm, hzw⟩ := isWalk_append.1 hw
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact ih m.length (by rw [hmz]; simp) rfl hm (List.isChain_append.1 hr).1
        (fun y hy => hlA y (List.mem_append_left _ hy)) ha hau hz hzw.1.symm x hx
    · rwa [List.mem_singleton.1 hx]
  exfalso
  obtain ⟨la, hla, hlar, hlac⟩ := exists_loop_of_mem_core ha
  obtain ⟨lb, hlb, hlbr, hlbc⟩ := exists_loop_of_mem_core hb
  refine hh ⟨a, (a :: la) ++ (h :: t) ++ ((b :: lb) ++ G.revWalk (h :: t)), ?_, ?_, ?_, by simp⟩
  · exact (hla.append (hw.congr_start hau)).append
      (((hlb.congr_start hbv.symm).congr_end hbv).append (hw.revWalk.congr_end hau.symm))
  · have hrev : G.IsReduced (G.revWalk (h :: t)) :=
      List.isChain_map_of_isChain G.τ (fun x y hxy hyx => hxy (by
        rw [G.τ_τ] at hyx
        exact hyx.symm)) (List.isChain_reverse.2 hr)
    -- a dart of the core never cancels with one outside
    have hjoin : ∀ x y, (x ∈ G.core A ∧ y ∉ G.core A) ∨ (x ∉ G.core A ∧ y ∈ G.core A) →
        y ≠ G.τ x := by
      rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩) rfl
      · exact hy (τ_mem_core hA hx)
      · exact hx (G.τ_τ x ▸ τ_mem_core hA hy)
    have hτh : G.τ h ∉ G.core A := fun hc => hh (G.τ_τ h ▸ τ_mem_core hA hc)
    have hτz : G.τ z ∉ G.core A := fun hc => hz (G.τ_τ z ▸ τ_mem_core hA hc)
    have hlast : ∀ y ∈ (h :: t).getLast?, y = z := fun y hy => by
      rw [hmz] at hy
      simpa using hy.symm
    have hrhead : ∀ y ∈ (G.revWalk (h :: t)).head?, y = G.τ z := fun y hy => by
      rw [hmz, revWalk_append] at hy
      simpa using hy.symm
    have hrlast : ∀ y ∈ (G.revWalk (h :: t)).getLast?, y = G.τ h := fun y hy => by
      rw [revWalk_cons, List.getLast?_concat] at hy
      simpa using hy.symm
    have hra : G.IsReduced (a :: la) := (List.isChain_append.1 hlar).1
    have hrb : G.IsReduced (b :: lb) := (List.isChain_append.1 hlbr).1
    have h1 : G.IsReduced ((a :: la) ++ (h :: t)) := List.isChain_append.2 ⟨hra, hr,
      fun x hx y hy => hjoin x y (Or.inl ⟨hlac x (List.mem_of_getLast? hx), by
        obtain rfl : h = y := by simpa using hy
        exact hh⟩)⟩
    have h2 : G.IsReduced ((b :: lb) ++ G.revWalk (h :: t)) := List.isChain_append.2 ⟨hrb, hrev,
      fun x hx y hy => hjoin x y (Or.inl ⟨hlbc x (List.mem_of_getLast? hx), hrhead y hy ▸ hτz⟩)⟩
    have h3 : G.IsReduced ((a :: la) ++ (h :: t) ++ ((b :: lb) ++ G.revWalk (h :: t))) :=
      List.isChain_append.2 ⟨h1, h2, fun x hx y hy => hjoin x y (Or.inr ⟨by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil h t)] at hx
        exact hlast x hx ▸ hz, by
        obtain rfl : b = y := by simpa using hy
        exact hb⟩)⟩
    refine List.isChain_append.2 ⟨h3, h3, fun x hx y hy => hjoin x y (Or.inr ⟨?_, ?_⟩)⟩
    · have hne : G.revWalk (h :: t) ≠ [] := by simp
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ hne] at hx
      exact hrlast x hx ▸ hτh
    · obtain rfl : a = y := by simpa using hy
      exact ha
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx | hx
    · exact core_subset A (hlac x hx)
    · exact hlA x hx
    · exact core_subset A (hlbc x hx)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hA _ (hlA y (List.mem_reverse.1 hy))

/-- Where the edges of the core lie on circles, it has two darts at every vertex. -/
theorem eq_or_eq_of_circles
    (h : ∀ e ∈ G.core A, G.IsCircleDart (G.core A) e ∨ G.IsCircleDart (G.core A) (G.τ e))
    {x y z : G.Dart} (hx : x ∈ G.core A) (hy : y ∈ G.core A) (hz : z ∈ G.core A)
    (hxy : G.SameVertex x y) (hxz : G.SameVertex x z) (hne : x ≠ y) : z = x ∨ z = y := by
  obtain ⟨a, b, hab⟩ : ∃ a b, ∀ w ∈ G.core A, G.SameVertex w x → w = a ∨ w = b := by
    rcases h x hx with hc | hc
    · have hinj : Function.Injective G.next :=
        G.σ.injective.comp (Function.Involutive.injective G.τ_τ)
      obtain ⟨q, hq, hqer⟩ := hinj.mem_periodicPts x
      obtain ⟨-, h2⟩ := hc (q - 1)
      rw [Nat.sub_add_cancel hq, hqer.eq] at h2
      exact ⟨_, _, h2⟩
    · obtain ⟨-, h2⟩ := hc 0
      refine ⟨_, _, fun w hw hwx => h2 w hw ?_⟩
      simpa [next, G.τ_τ] using hwx.trans (sameVertex_σ x)
  rcases hab x hx (SameVertex.refl G x) with rfl | rfl <;>
    rcases hab y hy hxy.symm with rfl | rfl <;> rcases hab z hz hxz.symm with rfl | rfl <;>
      simp_all

end Core

/-! ### The blown up subgraph -/

section Lift

variable {A : Set G.Dart}

theorem isSubgraph_subBlowUp (hA : G.IsSubgraph A) : G.blowUp.IsSubgraph (G.subBlowUp A) := by
  rintro (d | ⟨d, b⟩) h
  · exact hA d h
  · exact h

theorem sameVertex_blowUp_of_notMem {a b : G.Dart} (ha : a ∉ G.marked) (h : G.SameVertex a b) :
    G.blowUp.SameVertex (.inl a) (.inl b) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact SameVertex.refl _ _
  | succ n ih =>
    refine ih.trans ?_
    have hn : (G.σ ^ n) a ∉ G.marked := fun hm => ha ((sameVertex_σ_pow a n).mem_marked.2 hm)
    have hs : G.blowUp.σ (.inl ((G.σ ^ n) a)) = .inl ((G.σ ^ (n + 1)) a) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact dif_neg hn
    exact hs ▸ sameVertex_σ _

/-- At a marked vertex the dart and the circle dart from it leave one vertex. -/
theorem sameVertex_blowUp_inr {a : G.Dart} (ha : a ∈ G.marked) :
    G.blowUp.SameVertex (.inl a) (.inr (⟨a, ha⟩, true)) := by
  have hs : G.blowUp.σ (.inl a) = .inr (⟨a, ha⟩, true) := dif_pos ha
  exact hs ▸ sameVertex_σ _

/-- The circle at a marked vertex, between two of its darts. -/
theorem exists_arc {a : G.Dart} (ha : a ∈ G.marked) :
    ∀ n : ℕ, ∃ L : List G.blowUp.Dart, L.length = n ∧
      G.blowUp.IsWalk (.inl a) L (.inl ((G.σ ^ n) a)) ∧
      (∀ x ∈ L, ∃ p, x = .inr (p, true) ∧ G.SameVertex a p.1) ∧
      (0 < n → (.inr (⟨a, ha⟩, true) : G.blowUp.Dart) ∈ L) := by
  intro n
  induction n with
  | zero => exact ⟨[], rfl, SameVertex.refl _ _, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨L, hl, hw, hL, hfirst⟩ := ih
    have hn : (G.σ ^ n) a ∈ G.marked := (sameVertex_σ_pow a n).mem_marked.1 ha
    refine ⟨L ++ [.inr (⟨_, hn⟩, true)], List.length_append.trans (by rw [hl]; rfl),
      hw.append ⟨sameVertex_blowUp_inr hn, ?_⟩, ?_, fun _ => ?_⟩
    · have hs : G.blowUp.σ (.inr (⟨_, hn⟩, false)) = .inl ((G.σ ^ (n + 1)) a) := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
      exact hs ▸ sameVertex_σ _
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hL x hx
      · exact ⟨_, List.mem_singleton.1 hx, sameVertex_σ_pow a n⟩
    · rcases n with _ | n
      · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · exact List.mem_append_left _ (hfirst n.succ_pos)

/-- The circle at a marked vertex of the subgraph is in the core. -/
theorem exists_mem_core_of_marked {a : G.Dart} (ha : a ∈ G.marked)
    (hA : ∃ x ∈ A, G.SameVertex a x) :
    (.inr (⟨a, ha⟩, true) : G.blowUp.Dart) ∈ G.blowUp.core (G.subBlowUp A) := by
  obtain ⟨n, hn, hper⟩ := G.σ.injective.mem_periodicPts a
  obtain ⟨L, hl, hw, hL, hfirst⟩ := exists_arc ha n
  have hn' : (G.σ ^ n) a = a := by rw [Equiv.Perm.coe_pow]; exact hper
  rw [hn'] at hw
  refine ⟨.inl a, L, hw, isReduced_of_forall_inr (b := true) fun y hy => ?_, fun y hy => ?_,
    hfirst hn⟩
  · obtain ⟨q, rfl, -⟩ := hL y ((List.mem_append.1 hy).elim id id)
    exact ⟨q, rfl⟩
  · obtain ⟨q, rfl, hq⟩ := hL y hy
    obtain ⟨x, hx, hax⟩ := hA
    exact ⟨x, hx, hq.symm.trans hax⟩

end Lift

/-! ### Collapsible subgraphs -/

section Collapsible

variable {A : Set G.Dart}

/-- Two darts at a vertex of the subgraph are joined along the circle at it. -/
theorem exists_junction {a b : G.Dart} (h : G.SameVertex a b) (hb : b ∈ A) :
    ∃ M : List G.blowUp.Dart, G.blowUp.IsWalk (.inl a) M (.inl b) ∧
      ∀ y ∈ M, y ∈ G.subBlowUp A ∧ ∃ p, y = .inr (p, true) := by
  by_cases hm : a ∈ G.marked
  · obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
    obtain ⟨M, -, hMw, hM, -⟩ := exists_arc hm i
    refine ⟨M, hi ▸ hMw, fun y hy => ?_⟩
    obtain ⟨p, rfl, hp⟩ := hM y hy
    exact ⟨⟨b, hb, hp.symm.trans h⟩, p, rfl⟩
  · exact ⟨[], sameVertex_blowUp_of_notMem hm h, by simp⟩

/-- An edge path of the subgraph lifted to the blown up subgraph. -/
theorem exists_lift_of_isWalk :
    ∀ (t : List G.Dart) (a : G.Dart) {u v : G.Dart}, G.IsWalk u (a :: t) v →
      G.IsReduced (a :: t) → (∀ x ∈ a :: t, x ∈ A) →
      ∃ L : List G.blowUp.Dart,
        G.blowUp.IsWalk (.inl a) (.inl a :: L)
          (.inl (G.τ ((a :: t).getLast (List.cons_ne_nil a t)))) ∧
        G.blowUp.IsReduced (.inl a :: L) ∧
        (∀ y ∈ (.inl a :: L : List G.blowUp.Dart), y ∈ G.subBlowUp A) ∧
        ((.inl a :: L : List G.blowUp.Dart).getLast (List.cons_ne_nil _ _) =
          .inl ((a :: t).getLast (List.cons_ne_nil a t))) ∧
        ∀ x ∈ a :: t, (.inl x : G.blowUp.Dart) ∈ (.inl a :: L : List G.blowUp.Dart) := by
  intro t
  induction t with
  | nil =>
    intro a u v _ _ hA
    refine ⟨[], isWalk_singleton (G := G.blowUp) (.inl a), List.isChain_singleton _, ?_, rfl, ?_⟩
    · intro y hy
      rw [List.mem_singleton.1 hy]
      exact hA a (by simp)
    · intro x hx
      rw [List.mem_singleton.1 hx]
      exact List.mem_singleton.2 rfl
  | cons b t ih =>
    intro a u v hw hr hA
    obtain ⟨hr1, hr2⟩ := List.isChain_cons_cons.1 hr
    obtain ⟨L, hLw, hLr, hLA, hLlast, hLmem⟩ := ih b hw.2 hr2
      fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hsv : G.SameVertex (G.τ a) b := hw.2.1
    obtain ⟨M, hMw, hMA⟩ := exists_junction hsv (hA b (by simp))
    refine ⟨M ++ .inl b :: L, ⟨SameVertex.refl _ _, hMw.append ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [List.getLast_cons (List.cons_ne_nil b t)]
      exact hLw
    · refine List.isChain_cons.2 ⟨fun y hy => ?_, List.isChain_append.2
        ⟨isReduced_of_forall_inr fun y hy => (hMA y hy).2, hLr, fun x hx y hy => ?_⟩⟩
      · rcases M with _ | ⟨z, M⟩
        · obtain rfl : (.inl b : G.blowUp.Dart) = y := Option.some.inj hy
          exact fun e => hr1 (Sum.inl.inj e)
        · obtain rfl : z = y := by simpa using hy
          obtain ⟨-, p, rfl⟩ := hMA z (by simp)
          exact fun e => Sum.inr_ne_inl e
      · obtain ⟨-, p, rfl⟩ := hMA x (List.mem_of_getLast? hx)
        obtain rfl : (.inl b : G.blowUp.Dart) = y := Option.some.inj hy
        exact fun e => Sum.inl_ne_inr e
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hA a (by simp)
      · rcases List.mem_append.1 hy with hy | hy
        exacts [(hMA y hy).1, hLA y hy]
    · refine ((List.getLast_cons (List.append_ne_nil_of_right_ne_nil M
        (List.cons_ne_nil _ L))).trans
        (List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ L))).trans (hLlast.trans ?_)
      rw [List.getLast_cons (List.cons_ne_nil b t)]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hLmem x hx))

/-- The vertex of an end of a path of the subgraph which is special is a vertex of the core. -/
theorem exists_mem_core_of_isSpecial (hA : G.IsSubgraph A)
    (hleaf : ∀ d ∉ G.marked, G.σ d ≠ d) {u a : G.Dart} (ha : a ∈ A) (hua : G.SameVertex u a)
    (hu : G.IsSpecial A u) :
    ∃ z ∈ G.blowUp.core (G.subBlowUp A), G.blowUp.SameVertex z (.inl a) := by
  rcases hu with hu | ⟨C, hCA, hC, c, hc, huc⟩
  · have ham : a ∈ G.marked := hua.mem_marked.1 hu
    exact ⟨_, exists_mem_core_of_marked ham ⟨a, ha, SameVertex.refl G a⟩,
      (sameVertex_blowUp_inr ham).symm⟩
  obtain ⟨c₀, hC₀, hCm, -⟩ := hC
  refine ⟨.inl c, ?_, sameVertex_blowUp_of_notMem (hCm c hc) (huc.symm.trans hua)⟩
  have hmem : ∀ n, G.next^[n] c₀ ∈ C := fun n => (hC₀ _).2 ⟨n, Or.inl rfl⟩
  have hmem' : ∀ n, G.τ (G.next^[n] c₀) ∉ G.marked := fun n =>
    hCm _ ((hC₀ _).2 ⟨n, Or.inr rfl⟩)
  have hnext : ∀ n, G.blowUp.next^[n] (.inl c₀) = .inl (G.next^[n] c₀) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      refine (Function.iterate_succ_apply' _ _ _).trans ((congrArg G.blowUp.next ih).trans ?_)
      rw [Function.iterate_succ_apply']
      exact dif_neg (hmem' n)
  have hall : ∀ n, (.inl (G.next^[n] c₀) : G.blowUp.Dart) ∈ G.blowUp.core (G.subBlowUp A) :=
    fun n => hnext n ▸ iterate_next_mem_core (G := G.blowUp) (c := .inl c₀)
      (fun m => (hnext m).symm ▸ hCA (hmem m))
      (fun m e => hleaf _ (hmem' m) (Sum.inl.inj
        ((dif_neg (hmem' m) : G.blowUp.σ (.inl (G.τ (G.next^[m] c₀))) =
          .inl (G.next (G.next^[m] c₀))).symm.trans
          (((congrArg G.blowUp.next (hnext m)).symm.trans e).trans
            (congrArg G.blowUp.τ (hnext m)))))) n
  rcases (hC₀ c).1 hc with ⟨n, rfl | rfl⟩
  · exact hall n
  · exact τ_mem_core (isSubgraph_subBlowUp hA) (hall n)

/-- **Circles only.**  If every edge of the core of the blown up subgraph lies on a circle which
is a boundary cycle on one side only, the subgraph is collapsible. -/
theorem isCollapsible_of_circles (hA : G.IsSubgraph A) (hleaf : ∀ d ∉ G.marked, G.σ d ≠ d)
    (h : ∀ e ∈ G.blowUp.core (G.subBlowUp A),
      (G.blowUp.IsCircleDart (G.blowUp.core (G.subBlowUp A)) e ∨
        G.blowUp.IsCircleDart (G.blowUp.core (G.subBlowUp A)) (G.blowUp.τ e)) ∧
      ¬ ((∀ n, G.blowUp.next^[n] e ∈ G.blowUp.core (G.subBlowUp A)) ∧
        ∀ n, G.blowUp.next^[n] (G.blowUp.τ e) ∈ G.blowUp.core (G.subBlowUp A))) :
    G.IsCollapsible A := by
  set B := G.blowUp.core (G.subBlowUp A) with hB
  have hA' := isSubgraph_subBlowUp hA
  have hτB : ∀ {y : G.blowUp.Dart}, y ∈ B → G.blowUp.τ y ∈ B := fun hy => τ_mem_core hA' hy
  have htwo := fun {x y z : G.blowUp.Dart} (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) =>
    eq_or_eq_of_circles (fun e he => (h e he).1) hx hy hz
  -- the core passes no marked vertex outside its circle
  have hun : ∀ {a : G.Dart}, (.inl a : G.blowUp.Dart) ∈ B → a ∉ G.marked := by
    intro a ha hm
    have haA : a ∈ A := core_subset (G := G.blowUp) _ ha
    have hm' : G.σ⁻¹ a ∈ G.marked := by
      rw [← G.σ_mem_marked (G.σ⁻¹ a)]
      simpa using hm
    have hsame : G.SameVertex (G.σ⁻¹ a) a := by simpa using sameVertex_σ (G.σ⁻¹ a)
    have h1 := exists_mem_core_of_marked hm ⟨a, haA, SameVertex.refl G a⟩
    have h2 := hτB (exists_mem_core_of_marked hm' ⟨a, haA, hsame⟩)
    have h2' : G.blowUp.σ (.inr (⟨G.σ⁻¹ a, hm'⟩, false)) = .inl a := by
      show (Sum.inl (G.σ (G.σ⁻¹ a)) : G.blowUp.Dart) = _
      simp
    rcases htwo ha h1 h2 (sameVertex_blowUp_inr hm) (h2' ▸ (sameVertex_σ _).symm)
        (fun e => Sum.inl_ne_inr e) with e | e
    · exact Sum.inr_ne_inl e
    · exact Bool.noConfusion (congrArg Prod.snd (Sum.inr.inj e) : false = true)
  refine ⟨hA, fun u v l hl hlA hw hr hcase => ?_⟩
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨L, hLw, hLr, hLA, hLlast, hLmem⟩ := exists_lift_of_isWalk t a hw hr hlA
  set z := (a :: t).getLast (List.cons_ne_nil a t) with hz
  have hua : G.SameVertex u a := hw.1
  have hzv : G.SameVertex (G.τ z) v := by
    have hsplit := List.dropLast_append_getLast (List.cons_ne_nil a t)
    rw [← hz] at hsplit
    rw [← hsplit, isWalk_append] at hw
    obtain ⟨w, -, hzw⟩ := hw
    exact hzw.2
  have hcore : ∀ x ∈ a :: t, (.inl x : G.blowUp.Dart) ∈ B := by
    intro x hx
    rcases hcase with ⟨huv, hcyc⟩ | ⟨hu, hv⟩
    · have hsv : G.SameVertex (G.τ z) a := hzv.trans (huv.symm.trans hua)
      obtain ⟨M, hMw, hMA⟩ := exists_junction hsv (hlA a (by simp))
      refine ⟨.inl a, (.inl a :: L) ++ M, hLw.append hMw, ?_, fun y hy => ?_,
        List.mem_append_left _ (hLmem x hx)⟩
      · have hLM : G.blowUp.IsReduced ((.inl a :: L) ++ M) := List.isChain_append.2
          ⟨hLr, isReduced_of_forall_inr fun y hy => (hMA y hy).2, fun y hy y' hy' => by
            obtain ⟨-, p, rfl⟩ := hMA y' (List.mem_of_head? hy')
            obtain rfl : (.inl z : G.blowUp.Dart) = y := Option.some.inj
              ((((List.getLast?_eq_some_getLast (List.cons_ne_nil _ L)).trans
                (congrArg some hLlast))).symm.trans hy)
            exact fun e => Sum.inr_ne_inl e⟩
        refine List.isChain_append.2 ⟨hLM, hLM, fun y hy y' hy' => ?_⟩
        obtain rfl : (.inl a : G.blowUp.Dart) = y' := Option.some.inj hy'
        rcases List.eq_nil_or_concat M with rfl | ⟨M', p', rfl⟩
        · obtain rfl : (.inl z : G.blowUp.Dart) = y := Option.some.inj
            ((((congrArg List.getLast? (List.append_nil (.inl a :: L : List G.blowUp.Dart))).trans
              (List.getLast?_eq_some_getLast (List.cons_ne_nil _ L))).trans
              (congrArg some hLlast)).symm.trans hy)
          exact fun e => hcyc (Sum.inl.inj e)
        · obtain rfl : p' = y := by simpa using hy
          obtain ⟨-, p, rfl⟩ := hMA p' (by simp)
          exact fun e => Sum.inl_ne_inr e
      · rcases List.mem_append.1 hy with hy | hy
        exacts [hLA y hy, (hMA y hy).1]
    · have hzA : G.τ z ∈ A := hA _ (hlA z (List.getLast_mem _))
      obtain ⟨cu, hcu, hcu'⟩ := exists_mem_core_of_isSpecial hA hleaf (hlA a (by simp)) hua hu
      obtain ⟨cv, hcv, hcv'⟩ := exists_mem_core_of_isSpecial hA hleaf hzA hzv.symm hv
      exact mem_core_of_isWalk hA' hLw hLr hLA hcu hcu' hcv hcv' _ (hLmem x hx)
  -- the circle
  obtain ⟨c, hcB, hcirc, hce⟩ : ∃ c : G.Dart, (.inl c : G.blowUp.Dart) ∈ B ∧
      G.blowUp.IsCircleDart B (.inl c) ∧ (c = a ∨ c = G.τ a) := by
    rcases (h _ (hcore a (by simp))).1 with hc | hc
    · exact ⟨a, hcore a (by simp), hc, Or.inl rfl⟩
    · exact ⟨G.τ a, hτB (hcore a (by simp)), hc, Or.inr rfl⟩
  have hnext : ∀ n, G.blowUp.next^[n] (.inl c) = .inl (G.next^[n] c) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      refine (Function.iterate_succ_apply' _ _ _).trans ((congrArg G.blowUp.next ih).trans ?_)
      rw [Function.iterate_succ_apply']
      exact dif_neg
        (hun (a := G.τ (G.next^[n] c)) (hτB (y := .inl (G.next^[n] c)) (ih ▸ (hcirc n).1)))
  have horb : ∀ n, (.inl (G.next^[n] c) : G.blowUp.Dart) ∈ B := fun n => hnext n ▸ (hcirc n).1
  set C : Set G.Dart := {d | ∃ n : ℕ, d = G.next^[n] c ∨ d = G.τ (G.next^[n] c)} with hC
  have hCB : ∀ d ∈ C, (.inl d : G.blowUp.Dart) ∈ B := by
    rintro d ⟨n, rfl | rfl⟩
    exacts [horb n, hτB (horb n)]
  refine ⟨C, fun d hd => core_subset (G := G.blowUp) _ (hCB d hd),
    ⟨c, fun d => Iff.rfl, fun d hd => hun (hCB d hd), fun m n hmn => ?_⟩, ?_⟩
  · have hinj : Function.Injective G.next :=
      G.σ.injective.comp (Function.Involutive.injective G.τ_τ)
    obtain ⟨q, hq, hqer⟩ := hinj.mem_periodicPts c
    have hqn : G.next^[n + q - 1 + 1] c = G.next^[n] c := by
      exact (Nat.sub_add_cancel (show 1 ≤ n + q by omega)).symm ▸
        (Function.iterate_add_apply G.next n q c).trans (congrArg _ hqer)
    obtain ⟨-, h2⟩ := hcirc (n + q - 1)
    rw [hnext, hnext, hqn] at h2
    rcases h2 _ (horb m) (sameVertex_blowUp_of_notMem (hun (horb m)) hmn) with e | e
    · exact Sum.inl.inj e
    · -- the cycle would be a boundary cycle on both sides
      exfalso
      refine (h _ (horb (n + q - 1))).2 ⟨fun k => ?_, fun k => ?_⟩
      · exact (congrArg (G.blowUp.next^[k]) (hnext (n + q - 1))) ▸
          (Function.iterate_add_apply G.blowUp.next k (n + q - 1) (.inl c)) ▸ (hcirc _).1
      · exact (congrArg (G.blowUp.next^[k]) ((hnext m).trans e)) ▸
          (Function.iterate_add_apply G.blowUp.next k m (.inl c)) ▸ (hcirc _).1
  · -- consecutive darts of the path follow the circle
    have hstep : ∀ {x y : G.Dart}, x ∈ C → (.inl x : G.blowUp.Dart) ∈ B →
        (.inl y : G.blowUp.Dart) ∈ B → G.SameVertex (G.τ x) y → y ≠ G.τ x → y ∈ C := by
      intro x y hx hxB hyB hxy hne
      obtain ⟨w, hwC, hwv, hwne⟩ : ∃ w ∈ C, G.SameVertex (G.τ x) w ∧ w ≠ G.τ x := by
        rcases hx with ⟨n, rfl | rfl⟩
        · exact ⟨_, ⟨n + 1, Or.inl rfl⟩, by
            rw [Function.iterate_succ_apply']
            exact sameVertex_σ _, by
            rw [Function.iterate_succ_apply']
            exact hleaf _ (hun (hτB (horb n)))⟩
        · obtain ⟨q, hq, hqer⟩ := (G.σ.injective.comp (Function.Involutive.injective G.τ_τ) :
            Function.Injective G.next).mem_periodicPts c
          have hqn : G.next^[n + q - 1 + 1] c = G.next^[n] c := by
            exact (Nat.sub_add_cancel (show 1 ≤ n + q by omega)).symm ▸
        (Function.iterate_add_apply G.next n q c).trans (congrArg _ hqer)
          rw [Function.iterate_succ_apply'] at hqn
          refine ⟨_, ⟨n + q - 1, Or.inr rfl⟩, ?_, ?_⟩
          · rw [G.τ_τ, ← hqn]
            exact (sameVertex_σ _).symm
          · rw [G.τ_τ, ← hqn]
            exact fun e => hleaf _ (hun (hτB (horb _))) e.symm
      have hτx : (.inl (G.τ x) : G.blowUp.Dart) ∈ B := hτB hxB
      rcases htwo hτx (hCB w hwC) hyB (sameVertex_blowUp_of_notMem (hun hτx) hwv)
          (sameVertex_blowUp_of_notMem (hun hτx) hxy)
          (fun e => hwne (Sum.inl.inj e).symm) with e | e
      · exact absurd (Sum.inl.inj e) hne
      · exact Sum.inl.inj e ▸ hwC
    have haC : a ∈ C := by
      rcases hce with e | e
      · exact ⟨0, Or.inl e.symm⟩
      · exact ⟨0, Or.inr (by rw [Function.iterate_zero_apply, e, G.τ_τ])⟩
    have hall : ∀ (m : List G.Dart) (x : G.Dart) (p : G.Dart), G.IsWalk p (x :: m) v →
        G.IsReduced (x :: m) → (∀ y ∈ x :: m, (.inl y : G.blowUp.Dart) ∈ B) → x ∈ C →
        ∀ y ∈ x :: m, y ∈ C := by
      intro m
      induction m with
      | nil =>
        intro x p _ _ _ hx y hy
        rwa [List.mem_singleton.1 hy]
      | cons y m ih =>
        intro x p hw hr hB hx w hw'
        rcases List.mem_cons.1 hw' with rfl | hw'
        · exact hx
        · exact ih y _ hw.2 hr.tail (fun k hk => hB k (List.mem_cons_of_mem x hk))
            (hstep hx (hB x (by simp)) (hB y (by simp)) hw.2.1 (List.isChain_cons_cons.1 hr).1)
            w hw'
    exact hall t a u hw hr hcore haC

end Collapsible

end FatGraph

end Surface
