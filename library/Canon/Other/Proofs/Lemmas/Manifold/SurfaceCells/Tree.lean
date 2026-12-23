import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.Closure
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# A tree of cells of a closed surface

When the core is the whole connected surface, the cells form a connected graph. Leaving out the
sides of a tree in it, the words of the corners satisfy the conditions of the classification of
closed surface words: each generator occurs twice, no proper set of words is closed, and there is
one vertex.
-/

noncomputable section

open Set Filter Topology

namespace Canon.SurfaceCells

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace SiteNet

variable {N : SiteNet V}

section Whole

variable (hK : N.S ⊆ N.K)
include hK

lemma deep_of_subset (a : Fin N.n) : N.Deep a :=
  near_of_mem (hK (N.site_mem a)) (by norm_num)

lemma mem_core_of_isCorner {p : V} (hp : N.IsCorner p) : p ∈ N.K := by
  obtain ⟨a, -, -, -, -, -, ha, -, -⟩ := hp
  exact hK ha.1

/-- The cells of a connected surface with core everything are connected through sides. -/
lemma eq_univ_of_closed (hS : IsPreconnected N.S) {A : Set (Fin N.n)} (hne : A.Nonempty)
    (h : ∀ a ∈ A, ∀ b, N.Adj a b → b ∈ A) : A = univ := by
  by_contra hA
  obtain ⟨b, hb⟩ := (ne_univ_iff_exists_notMem A).1 hA
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.1 hS (⋃ a ∈ A, N.cell a)
    (⋃ a ∈ Aᶜ, N.cell a) ((toFinite A).isClosed_biUnion fun a _ => isClosed_cell a)
    ((toFinite Aᶜ).isClosed_biUnion fun a _ => isClosed_cell a)
    (fun x hx => by
      obtain ⟨c, hc⟩ := exists_mem_cell hx (near_of_mem (hK hx) (by norm_num))
      exact (em (c ∈ A)).imp (fun h => mem_biUnion h hc) (fun h => mem_biUnion (x := c) h hc))
    ⟨N.site a, N.site_mem a, mem_biUnion ha (site_mem_cell a)⟩
    ⟨N.site b, N.site_mem b, mem_biUnion (x := b) hb (site_mem_cell b)⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hxA
  obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.1 hxB
  by_cases hcor : N.IsCorner x
  · obtain ⟨u, v, hu, hv, -, -, huv⟩ :=
      exists_adj_across hcor (near_of_mem (hK hx) (by norm_num)) hc hxc hd hxd
    exact hv (h u hu v huv)
  · have hdc : d ≠ c := fun e => hd (e ▸ hc)
    exact hd (h c hc d ((deep_of_subset hK c).adj_of_not_isCorner hdc ⟨hxc, hxd⟩ hcor))

end Whole

variable (N) in
/-- The graph of sides. -/
def sideGraph : SimpleGraph (Fin N.n) where
  Adj := N.Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma sideGraph_connected (hK : N.S ⊆ N.K) (hS : IsPreconnected N.S) (root : Fin N.n) :
    N.sideGraph.Connected := by
  have := eq_univ_of_closed hK hS (A := {a | N.sideGraph.Reachable root a}) ⟨root, .rfl⟩
    fun a (ha : N.sideGraph.Reachable root a) b hab =>
      ha.trans (SimpleGraph.Adj.reachable (G := N.sideGraph) hab)
  have hr : ∀ a, N.sideGraph.Reachable root a := eq_univ_iff_forall.1 this
  exact (SimpleGraph.connected_iff _).2 ⟨fun a b => (hr a).symm.trans (hr b), ⟨root⟩⟩

variable (N) in
/-- A rooted tree of sides, by a parent and a depth for each cell. -/
structure CellTree where
  /-- The root. -/
  root : Fin N.n
  /-- The parent. -/
  par : Fin N.n → Fin N.n
  /-- The number of steps to the root. -/
  depth : Fin N.n → ℕ
  adj : ∀ a, a ≠ root → N.Adj a (par a)
  depth_par : ∀ a, a ≠ root → depth (par a) + 1 = depth a

lemma exists_cellTree (hK : N.S ⊆ N.K) (hS : IsPreconnected N.S) (root : Fin N.n) :
    ∃ t : N.CellTree, t.root = root := by
  have hc := sideGraph_connected hK hS root
  have : ∀ a, ∃ b, a ≠ root → N.Adj a b ∧ N.sideGraph.dist b root + 1 =
      N.sideGraph.dist a root := by
    intro a
    by_cases ha : a = root
    · exact ⟨a, fun h => absurd ha h⟩
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist a root
    cases w with
    | nil => exact absurd rfl ha
    | @cons _ b _ hab w' =>
      refine ⟨b, fun _ => ⟨hab, ?_⟩⟩
      have h1 := SimpleGraph.dist_le (G := N.sideGraph) w'
      have h2 := hc.dist_triangle (u := a) (v := b) (w := root)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hab] at h2
      rw [SimpleGraph.Walk.length_cons] at hw
      omega
  choose par hpar using this
  exact ⟨⟨root, par, fun a => N.sideGraph.dist a root, fun a ha => (hpar a ha).1,
    fun a ha => (hpar a ha).2⟩, rfl⟩

variable (t : N.CellTree)

/-- The sides of a tree. -/
def CellTree.sides : N.SideSet where
  rel a b := (a ≠ t.root ∧ b = t.par a) ∨ (b ≠ t.root ∧ a = t.par b)
  symm _ _ h := h.symm

variable {t}

lemma CellTree.sides_of_ne {a : Fin N.n} (ha : a ≠ t.root) : t.sides.rel a (t.par a) :=
  Or.inl ⟨ha, rfl⟩

/-- A property that each cell inherits from its children holds for all cells. -/
lemma CellTree.induction_leaves {P : Fin N.n → Prop}
    (h : ∀ a, (∀ c, c ≠ t.root → t.par c = a → P c) → P a) (a : Fin N.n) : P a := by
  classical
  by_contra hP
  obtain ⟨c, hc, hmax⟩ := (Finset.univ.filter fun a => ¬ P a).exists_max_image t.depth
    ⟨a, by simpa using hP⟩
  refine (Finset.mem_filter.1 hc).2 (h c fun d hd hdc => by_contra fun hPd => ?_)
  have := hmax d (by simpa using hPd)
  have := t.depth_par d hd
  rw [hdc] at this
  omega

/-- A property that passes from parent to child holds for all cells if it holds at the root. -/
lemma CellTree.induction_root {P : Fin N.n → Prop} (h0 : P t.root)
    (h : ∀ a, a ≠ t.root → P (t.par a) → P a) (a : Fin N.n) : P a := by
  induction hd : t.depth a using Nat.strong_induction_on generalizing a with
  | _ m ih =>
    rcases eq_or_ne a t.root with rfl | ha
    · exact h0
    · exact h a ha (ih _ (by have := t.depth_par a ha; omega) _ rfl)

open scoped Classical in
/-- A set of corners that has a side with one end in it has one outside the tree, as the sides
of a cell with one end in it are even in number. -/
lemma CellTree.endsIn_ne_one (hK : N.S ⊆ N.K) (S : Finset N.CoreCorner)
    (h : ∀ a b, N.Adj a b → ¬ t.sides.rel a b → (endsIn S a b).card ≠ 1) :
    ∀ a, a ≠ t.root → (endsIn S a (t.par a)).card ≠ 1 := by
  refine t.induction_leaves (P := fun a => a ≠ t.root → (endsIn S a (t.par a)).card ≠ 1)
    fun a hchild ha h1 => ?_
  let P : Finset V := (S.filter fun p : N.CoreCorner => (p : V) ∈ N.cell a).map
      (Function.Embedding.subtype _)
  have hP : ∀ x ∈ P, x ∈ N.cell a ∧ N.IsCorner x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨(Finset.mem_filter.1 hp).2, p.2.1⟩
  have hcard : ∀ b, (P.filter fun x => x ∈ N.cell b).card = (endsIn S a b).card := by
    intro b
    simp only [P, Finset.filter_map, Finset.card_map, Finset.filter_filter, endsIn]
    congr
  have hone : (Finset.univ.filter fun b => N.Adj a b ∧
      (P.filter fun x => x ∈ N.cell b).card = 1) = {t.par a} := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hcard]
    refine ⟨fun ⟨hab, hb⟩ => ?_, fun e => e ▸ ⟨t.adj a ha, h1⟩⟩
    by_contra hne
    by_cases ht : t.sides.rel a b
    · rcases ht with ⟨-, e⟩ | ⟨hbr, e⟩
      · exact hne e
      · exact hchild b hbr e.symm hbr (by rw [← e, endsIn_comm]; exact hb)
    · exact h a b hab ht hb
  have := even_card_once (deep_of_subset hK a) P hP
  rw [hone, Finset.card_singleton] at this
  exact Nat.not_even_one this

/-- A proper nonempty set of words of corners has a generator that occurs once. -/
theorem CellTree.exists_letterCount_eq_one (hK : N.S ⊆ N.K) (hS : IsPreconnected N.S)
    [Fintype N.CoreCorner] (S : Finset N.CoreCorner) (hne : S.Nonempty) (hSu : S ≠ Finset.univ) :
    ∃ e, SurfaceWord.letterCount (word t.sides) S e = 1 := by
  classical
  by_contra! hno
  have hfree : ∀ a b, N.Adj a b → ¬ t.sides.rel a b → (endsIn S a b).card ≠ 1 := by
    intro a b hab ht h1
    have hda := deep_of_subset hK a
    have hdb := deep_of_subset hK b
    rcases hab.1.lt_or_gt with h | h
    · exact hno ⟨(a, b), h, hab, hda, hdb, ht⟩ ((letterCount_word _ S _).trans h1)
    · rw [endsIn_comm] at h1
      exact hno ⟨(b, a), h, hab.symm, hdb, hda, fun h => ht (t.sides.symm _ _ h)⟩
        ((letterCount_word _ S _).trans h1)
  have hall : ∀ a b, N.Deep a → N.Deep b → N.Adj a b → (endsIn S a b).card ≠ 1 := by
    intro a b _ _ hab
    by_cases ht : t.sides.rel a b
    · rcases ht with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact t.endsIn_ne_one hK S hfree a ha
      · rw [endsIn_comm]; exact t.endsIn_ne_one hK S hfree b hb
    · exact hfree a b hab ht
  refine hSu (Finset.eq_univ_iff_forall.2 fun p => ?_)
  obtain ⟨a, -, hpa, hall'⟩ := exists_cell_of_forall_ne_one hS hne hall p (by
    obtain ⟨i, -, -, -, -, -, hi, -, -⟩ := id p.2.1
    exact hi.1)
  obtain ⟨q, hq, e⟩ := hall' p hpa p.2.1
  rwa [Subtype.ext e] at hq

/-- Each generator occurs twice. -/
theorem letterCount_univ (hK : N.S ⊆ N.K) [Fintype N.CoreCorner] (T : N.SideSet) (e : Arc T)
    [DecidableEq (Arc T)] : SurfaceWord.letterCount (word T) Finset.univ e = 2 := by
  classical
  obtain ⟨u, v, huv, h⟩ := (deep_of_subset hK e.1.1).exists_two_corners e.2.2.1
  have hu : u ∈ N.cell e.1.1 ∩ N.cell e.1.2 ∧ N.IsCorner u := h.ge (Or.inl rfl)
  have hv : v ∈ N.cell e.1.1 ∩ N.cell e.1.2 ∧ N.IsCorner v := h.ge (Or.inr rfl)
  let u' : N.CoreCorner := ⟨u, hu.2, mem_core_of_isCorner hK hu.2⟩
  let v' : N.CoreCorner := ⟨v, hv.2, mem_core_of_isCorner hK hv.2⟩
  convert (letterCount_word T Finset.univ e).trans ?_ using 1
  · congr
  refine Finset.card_eq_two.2 ⟨u', v', fun e => huv (congrArg Subtype.val e), ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun hp => ?_, ?_⟩
  · exact (h.le ⟨hp, p.2.1⟩).imp (fun e => Subtype.ext e) fun e => Subtype.ext e
  · rintro (rfl | rfl)
    exacts [hu.1, hv.1]

section Vertex

variable {T : N.SideSet} {W : Type*} {φ : Arc T × Bool → W}

lemma exists_labels {p : N.CoreCorner} {m : ℕ} {o q : W}
    (h : SurfaceWord.IsWalk φ o (initialWord T p m) q) :
    ∃ r : ℕ → W, r 0 = o ∧ r m = q ∧
      ∀ i < m, SurfaceWord.IsWalk φ (r i) (letter T (ring p i) (ring p (i + 1))) (r (i + 1)) := by
  induction m generalizing q with
  | zero => exact ⟨fun _ => o, rfl, by simpa [initialWord] using h, fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨s, h1, h2⟩ := SurfaceWord.isWalk_append.1 h
    obtain ⟨r, hr0, hrm, hr⟩ := ih h1
    refine ⟨fun i => if i ≤ m then r i else q, by simpa using hr0, by simp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · simp only [if_pos h.le, if_pos (Nat.succ_le_of_lt h)]
      exact hr i h
    · simpa [hrm] using h2

/-- Closed paths give each corner and cell at it a vertex, compatible with the generators and
equal along a side left out. -/
lemma exists_vertexLabel (hφ : ∀ p, SurfaceWord.IsClosedWalk φ (word T p)) :
    ∃ L : N.CoreCorner → Fin N.n → W,
      (∀ (p : N.CoreCorner) (e : Arc T), (p : V) ∈ N.cell e.1.1 → (p : V) ∈ N.cell e.1.2 →
        L p e.1.1 = φ (e, false) ∧ L p e.1.2 = φ (e, true)) ∧
      ∀ (p : N.CoreCorner) a b, (p : V) ∈ N.cell a → (p : V) ∈ N.cell b → N.Adj a b → T.rel a b →
        L p a = L p b := by
  have : ∀ p, ∃ L : Fin N.n → W, ∀ i < ringLength p,
      SurfaceWord.IsWalk φ (L (ring p i)) (letter T (ring p i) (ring p (i + 1)))
        (L (ring p (i + 1))) := by
    intro p
    obtain ⟨o, ho⟩ := hφ p
    obtain ⟨r, hr0, hrk, hr⟩ := exists_labels ho
    have hk := (isRing p).three_le
    classical
    let L : Fin N.n → W := fun a =>
      if h : ∃ i < ringLength p, ring p i = a then r h.choose else o
    have hL : ∀ i ≤ ringLength p, L (ring p i) = r i := by
      intro i hi
      rcases hi.eq_or_lt with rfl | hi
      · have h : ∃ j < ringLength p, ring p j = ring p (ringLength p) :=
          ⟨0, by omega, by simpa using ((isRing p).periodic 0).symm⟩
        have h0 : h.choose = 0 := (isRing p).injOn h.choose_spec.1
          (show 0 < ringLength p by omega)
          (h.choose_spec.2.trans (by simpa using (isRing p).periodic 0))
        simp only [L, dif_pos h, h0, hr0, hrk]
      · have h : ∃ j < ringLength p, ring p j = ring p i := ⟨i, hi, rfl⟩
        simp only [L, dif_pos h, (isRing p).injOn h.choose_spec.1 hi h.choose_spec.2]
    exact ⟨L, fun i hi => by rw [hL i hi.le, hL (i + 1) hi]; exact hr i hi⟩
  choose L hL using this
  refine ⟨L, fun p e ha hb => ?_, fun p a b ha hb hab ht => ?_⟩
  · obtain ⟨⟨a, b⟩, hlt, hab, hda, hdb, ht⟩ := e
    obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (isRing p).exists_step a b ha hb hab
    · have := hL p i hi
      unfold letter at this
      rw [dif_pos ⟨hlt, hab, hda, hdb, ht⟩] at this
      exact ⟨this.1.symm, this.2.symm⟩
    · have := hL p i hi
      rw [letter_swap] at this
      unfold letter at this
      rw [dif_pos ⟨hlt, hab, hda, hdb, ht⟩, SurfaceWord.isWalk_invRev] at this
      exact ⟨this.1.symm, this.2.symm⟩
  · have hnil : ∀ {x y}, T.rel x y → letter T x y = [] := fun {x y} hxy => by
      unfold letter
      rw [dif_neg fun h => h.2.2.2.2 hxy, dif_neg fun h => h.2.2.2.2 (T.symm _ _ hxy)]
    obtain ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (isRing p).exists_step a b ha hb hab
    · simpa [hnil ht] using hL p i hi
    · exact Eq.symm (by simpa [hnil (T.symm _ _ ht)] using hL p i hi)

end Vertex

/-- The words have one vertex. -/
theorem CellTree.oneVertex (hK : N.S ⊆ N.K) : SurfaceWord.OneVertex (word t.sides) := by
  classical
  intro φ hφ
  have : Fintype N.CoreCorner := Fintype.ofFinite _
  obtain ⟨L, hL, hLT⟩ := exists_vertexLabel hφ
  have hcc : ∀ q, N.IsCorner q → q ∈ N.K := fun q hq => mem_core_of_isCorner hK hq
  have hconst : ∀ a (p q : N.CoreCorner), (p : V) ∈ N.cell a → (q : V) ∈ N.cell a →
      L p a = L q a := by
    refine t.induction_leaves (P := fun a => ∀ (p q : N.CoreCorner),
      (p : V) ∈ N.cell a → (q : V) ∈ N.cell a → L p a = L q a) fun a hchild p q hp hq => ?_
    let P : Finset V := (Finset.univ.filter fun r : N.CoreCorner =>
      (r : V) ∈ N.cell a ∧ L r a = L p a).map (Function.Embedding.subtype _)
    have hmemP : ∀ r : N.CoreCorner, (r : V) ∈ P ↔ (r : V) ∈ N.cell a ∧ L r a = L p a := by
      intro r
      simp only [P, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r', h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨r, h, rfl⟩⟩
    have hP : ∀ x ∈ P, x ∈ N.cell a ∧ N.IsCorner x := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hx
      exact ⟨(Finset.mem_filter.1 hr).2.1, r.2.1⟩
    have hside : ∀ b, N.Adj a b → ¬ (a ≠ t.root ∧ b = t.par a) →
        ∀ r r' : N.CoreCorner, (r : V) ∈ N.cell a ∩ N.cell b →
          (r' : V) ∈ N.cell a ∩ N.cell b → L r a = L r' a := by
      intro b hab hnp r r' hr hr'
      by_cases ht : t.sides.rel a b
      · obtain ⟨hbr, e⟩ := ht.resolve_left hnp
        rw [hLT r a b hr.1 hr.2 hab ht, hLT r' a b hr'.1 hr'.2 hab ht]
        exact hchild b hbr e.symm r r' hr.2 hr'.2
      · rcases hab.1.lt_or_gt with h | h
        · let e : Arc t.sides :=
            ⟨(a, b), h, hab, deep_of_subset hK a, deep_of_subset hK b, ht⟩
          exact ((hL r e hr.1 hr.2).1).trans (hL r' e hr'.1 hr'.2).1.symm
        · let e : Arc t.sides := ⟨(b, a), h, hab.symm, deep_of_subset hK b,
            deep_of_subset hK a, fun h => ht (t.sides.symm _ _ h)⟩
          exact ((hL r e hr.2 hr.1).2).trans (hL r' e hr'.2 hr'.1).2.symm
    have hd := deep_of_subset hK a
    have hone : ∀ b, N.Adj a b → (P.filter fun x => x ∈ N.cell b).card = 1 →
        a ≠ t.root ∧ b = t.par a := by
      intro b hab h1
      by_contra hnp
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 h1
      obtain ⟨u, v, huv, hset⟩ := hd.exists_two_corners hab
      have hu : u ∈ N.cell a ∩ N.cell b ∧ N.IsCorner u := hset.ge (Or.inl rfl)
      have hv : v ∈ N.cell a ∩ N.cell b ∧ N.IsCorner v := hset.ge (Or.inr rfl)
      let u' : N.CoreCorner := ⟨u, hu.2, hcc u hu.2⟩
      let v' : N.CoreCorner := ⟨v, hv.2, hcc v hv.2⟩
      have hxm : x ∈ P.filter fun x => x ∈ N.cell b := hx ▸ Finset.mem_singleton_self x
      rw [Finset.mem_filter] at hxm
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.1 hxm.1
      have hr' := (Finset.mem_filter.1 hr).2
      have hboth : ∀ w : N.CoreCorner, (w : V) ∈ N.cell a ∩ N.cell b → (w : V) = r := by
        intro w hw
        have : (w : V) ∈ P.filter fun x => x ∈ N.cell b := Finset.mem_filter.2
          ⟨(hmemP w).2 ⟨hw.1, (hside b hab hnp w r hw ⟨hr'.1, hxm.2⟩).trans hr'.2⟩, hw.2⟩
        rw [hx, Finset.mem_singleton] at this
        exact this
      exact huv ((hboth u' hu.1).trans (hboth v' hv.1).symm)
    have hnone : ∀ b, N.Adj a b → (P.filter fun x => x ∈ N.cell b).card ≠ 1 := by
      intro b hab h1
      have heven := even_card_once hd P hP
      rw [show (Finset.univ.filter fun b => N.Adj a b ∧
          (P.filter fun x => x ∈ N.cell b).card = 1) = {b} from ?_, Finset.card_singleton] at heven
      · exact Nat.not_even_one heven
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hc => (hone c hc.1 hc.2).2.trans (hone b hab h1).2.symm,
        fun e => e ▸ ⟨hab, h1⟩⟩
    have hqP : (q : V) ∈ (P : Set V) := by
      refine hd.corners_subset_of_closed hp p.2.1 ((hmemP p).2 ⟨hp, rfl⟩)
        (fun r hr b hab hrb hrc s hs hsc => ?_) q hq q.2.1
      have hrm : r ∈ P.filter fun x => x ∈ N.cell b := Finset.mem_filter.2 ⟨hr, hrb.2⟩
      obtain ⟨r', hr', hne⟩ := Finset.exists_mem_ne
        (lt_of_le_of_ne (Finset.card_pos.2 ⟨r, hrm⟩) (hnone b hab).symm) r
      rw [Finset.mem_filter] at hr'
      obtain ⟨u, v, -, hset⟩ := hd.exists_two_corners hab
      have h1 : r = u ∨ r = v := hset.le ⟨hrb, hrc⟩
      have h2 : r' = u ∨ r' = v := hset.le ⟨⟨(hP r' hr'.1).1, hr'.2⟩, (hP r' hr'.1).2⟩
      have h3 : s = u ∨ s = v := hset.le ⟨hs, hsc⟩
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        first
        | exact (h3.trans h1.symm) ▸ hr
        | exact (h3.trans h2.symm) ▸ hr'.1
        | exact absurd (h2.trans h1.symm) hne
    exact ((hmemP q).1 hqP).2.symm
  have hcorner : ∀ a, ∃ p : N.CoreCorner, (p : V) ∈ N.cell a := fun a => by
    obtain ⟨p, hp, hpc⟩ := (deep_of_subset hK a).exists_corner
    exact ⟨⟨p, hpc, hcc p hpc⟩, hp⟩
  choose c hc using hcorner
  have hval : ∀ a, L (c a) a = L (c t.root) t.root := by
    refine t.induction_root rfl fun a ha ih => ?_
    obtain ⟨u, v, -, hset⟩ := (deep_of_subset hK a).exists_two_corners (t.adj a ha)
    have hu : u ∈ N.cell a ∩ N.cell (t.par a) ∧ N.IsCorner u := hset.ge (Or.inl rfl)
    let p : N.CoreCorner := ⟨u, hu.2, hcc u hu.2⟩
    rw [hconst a (c a) p (hc a) hu.1.1, hLT p a _ hu.1.1 hu.1.2 (t.adj a ha) (t.sides_of_ne ha),
      hconst _ p (c (t.par a)) hu.1.2 (hc _), ih]
  suffices ∀ x, φ x = L (c t.root) t.root from fun x y => (this x).trans (this y).symm
  rintro ⟨e, s⟩
  obtain ⟨u, v, -, hset⟩ := (deep_of_subset hK e.1.1).exists_two_corners e.2.2.1
  have hu : u ∈ N.cell e.1.1 ∩ N.cell e.1.2 ∧ N.IsCorner u := hset.ge (Or.inl rfl)
  let p : N.CoreCorner := ⟨u, hu.2, hcc u hu.2⟩
  cases s
  · rw [← (hL p e hu.1.1 hu.1.2).1, hconst _ p (c _) hu.1.1 (hc _), hval]
  · rw [← (hL p e hu.1.1 hu.1.2).2, hconst _ p (c _) hu.1.2 (hc _), hval]

end SiteNet

end Canon.SurfaceCells
