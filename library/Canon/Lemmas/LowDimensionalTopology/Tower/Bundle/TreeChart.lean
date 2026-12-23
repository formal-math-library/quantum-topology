/-
Charts glued along a tree.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.OrbitBlocks

/-!
# Charts glued along a tree

Charted families of triangles stand at the nodes of a forest, a node and its parent meeting in a
side of both, perhaps through a named middle, and two nodes meeting nowhere else.  The families
of a tree are then charted by a list whose sides are those of the nodes without the common ones.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.ChordTree`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.ChordTree.exists_chart`.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

variable {V N : Type*}

theorem mem_cyclicSides {l : List V} {z : Sym2 V} :
    z ∈ cyclicSides l ↔ ∃ p ∈ sidesFrom (l ++ l.take 1), z = s(p.1, p.2) :=
  Iff.rfl

/-- The closed sides of a list from one end of a side to the other. -/
theorem cyclicSides_arranged (a b : V) (m : List V) :
    cyclicSides (a :: (m ++ [b])) =
      {z | (∃ p ∈ sidesFrom (a :: (m ++ [b])), z = s(p.1, p.2)) ∨ z = s(b, a)} := by
  ext z
  rw [mem_cyclicSides, show (a :: (m ++ [b])) ++ (a :: (m ++ [b])).take 1 =
    (a :: m) ++ b :: [a] by simp, sidesFrom_append_cons]
  simp [sidesFrom, or_and_right, exists_or]

/-- The closed sides do not see the first member. -/
theorem cyclicSides_rotate : ∀ (l₁ l₂ : List V), cyclicSides (l₂ ++ l₁) = cyclicSides (l₁ ++ l₂)
  | [], l₂ => by simp
  | a :: l₁, l₂ => by
    have key : cyclicSides ((l₁ ++ l₂) ++ [a]) = cyclicSides (a :: (l₁ ++ l₂)) := by
      rcases l₁ ++ l₂ with _ | ⟨c, l⟩
      · rfl
      ext z
      simp only [mem_cyclicSides, List.cons_append, List.take]
      rw [show c :: ((l ++ [a]) ++ [c]) = (c :: l) ++ a :: [c] by simp,
        show a :: c :: (l ++ [a]) = [a] ++ c :: (l ++ [a]) from rfl,
        sidesFrom_append_cons, sidesFrom_append_cons [a]]
      simp [sidesFrom, or_and_right, exists_or, or_comm]
    rw [show l₂ ++ a :: l₁ = (l₂ ++ [a]) ++ l₁ by simp, cyclicSides_rotate l₁ (l₂ ++ [a]),
      show l₁ ++ (l₂ ++ [a]) = (l₁ ++ l₂) ++ [a] by simp, key]
    simp

/-- The sides of the list read backwards. -/
theorem mem_sidesFrom_reverse : ∀ {l : List V} {x y : V},
    (x, y) ∈ sidesFrom l.reverse ↔ (y, x) ∈ sidesFrom l
  | [], _, _ => by simp [sidesFrom]
  | [_], _, _ => by simp [sidesFrom]
  | a :: b :: l, x, y => by
    have ih := mem_sidesFrom_reverse (l := b :: l) (x := x) (y := y)
    rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      sidesFrom_append_cons, sidesFrom_cons, List.mem_append, List.mem_cons,
      ← List.reverse_cons, ih]
    simp [sidesFrom, or_comm, and_comm]

/-- The closed sides do not see the direction. -/
theorem cyclicSides_reverse (l : List V) : cyclicSides l.reverse = cyclicSides l := by
  rcases l with _ | ⟨a, l⟩
  · rfl
  rw [List.reverse_cons, cyclicSides_rotate [a] l.reverse, List.singleton_append]
  ext z
  simp only [mem_cyclicSides, List.take, List.cons_append]
  rw [show a :: (l.reverse ++ [a]) = (a :: (l ++ [a])).reverse by simp]
  constructor
  · rintro ⟨⟨x, y⟩, hp, rfl⟩
    exact ⟨(y, x), mem_sidesFrom_reverse.1 hp, Sym2.eq_swap⟩
  · rintro ⟨⟨x, y⟩, hp, rfl⟩
    exact ⟨(y, x), mem_sidesFrom_reverse.2 hp, Sym2.eq_swap⟩

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A chart with a side may start at one end of it and stop at the other. -/
theorem IsPolygonChart.exists_arranged {K : Set (Finset V)} {l : List V} {M : Set (V × V × V)}
    {a b : V} (h : IsPolygonChart K l M) (hnd : l.Nodup) (hlen : 3 ≤ l.length)
    (hab : s(a, b) ∈ cyclicSides l) :
    ∃ m, IsPolygonChart K (a :: (m ++ [b])) M ∧ (a :: (m ++ [b])).Nodup ∧
      (∀ u, u ∈ a :: (m ++ [b]) ↔ u ∈ l) ∧ cyclicSides (a :: (m ++ [b])) = cyclicSides l := by
  have key : ∀ {l : List V}, IsPolygonChart K l M → l.Nodup →
      (b, a) ∈ sidesFrom (l ++ l.take 1) → 3 ≤ l.length →
      ∃ m, IsPolygonChart K (a :: (m ++ [b])) M ∧ (a :: (m ++ [b])).Nodup ∧
        (∀ u, u ∈ a :: (m ++ [b]) ↔ u ∈ l) ∧ cyclicSides (a :: (m ++ [b])) = cyclicSides l := by
    intro l h hnd hp hlen
    obtain ⟨P, S, hS⟩ := sidesFrom_split hp
    rcases S.eq_nil_or_concat with rfl | ⟨S', c, rfl⟩
    · -- the closing side
      rcases l with _ | ⟨x, l⟩
      · simp at hS
      obtain ⟨hl, hx⟩ := List.append_inj' (s₁ := x :: l) (t₁ := [x]) (s₂ := P ++ [b]) (t₂ := [a])
        (by simpa using hS) rfl
      obtain rfl : x = a := by simpa using hx
      rcases P with _ | ⟨y, m⟩
      · simp [hl] at hlen
      obtain ⟨rfl, rfl⟩ : x = y ∧ l = m ++ [b] := by simpa using hl
      exact ⟨m, h, hnd, fun _ => Iff.rfl, rfl⟩
    · obtain ⟨x, l', rfl⟩ : ∃ x l', l = x :: l' := by
        rcases l with _ | ⟨x, l'⟩
        · simp at hS
        · exact ⟨x, l', rfl⟩
      obtain ⟨hl, -⟩ := List.append_inj' (s₁ := x :: l') (t₁ := [x])
        (s₂ := P ++ b :: a :: S') (t₂ := [c]) (by simpa using hS) rfl
      rw [hl] at h hnd ⊢
      have e : a :: ((S' ++ P) ++ [b]) = (a :: S') ++ (P ++ [b]) := by simp
      have e' : P ++ b :: a :: S' = (P ++ [b]) ++ (a :: S') := by simp
      rw [e'] at h hnd ⊢
      refine ⟨S' ++ P, e ▸ h.rotate, e ▸ (List.perm_append_comm.nodup_iff.1 hnd), fun u => ?_,
        e ▸ cyclicSides_rotate _ _⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto
  obtain ⟨⟨x, y⟩, hp, hxy⟩ := hab
  rcases Sym2.eq_iff.1 hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- read backwards
    obtain ⟨t, z, hz⟩ : ∃ t z, l = t ++ [z] :=
      ⟨_, _, (List.dropLast_append_getLast (l := l) (by rintro rfl; simp at hlen)).symm⟩
    have hrev : (b, a) ∈ sidesFrom (l.reverse ++ l.reverse.take 1) := by
      rw [show l.reverse ++ l.reverse.take 1 = (z :: l).reverse by simp [hz],
        mem_sidesFrom_reverse, ← mem_sidesFrom_closed ⟨t, hz⟩]
      exact hp
    obtain ⟨m, h1, h2, h3, h4⟩ :=
      key h.reverse (List.nodup_reverse.2 hnd) hrev (by simpa using hlen)
    exact ⟨m, h1, h2, fun u => (h3 u).trans List.mem_reverse, h4.trans (cyclicSides_reverse l)⟩
  · exact key h hnd hp hlen

/-- The sides with which nodes of a set are linked to parents in it. -/
def linkChords (link : N → Option (N × V × Option V × V)) (S : Finset N) : Set (Sym2 V) :=
  {z | ∃ n ∈ S, ∃ p a e b, link n = some (p, a, e, b) ∧ p ∈ S ∧ z = s(a, b)}

/-- Charts at the nodes, and for each node but the roots its side with the parent: one end, the
middle if there is one, the other end. -/
structure ChordTree (V N : Type*) where
  /-- The triangles. -/
  tri : N → Set (Finset V)
  /-- The list. -/
  list : N → List V
  /-- The named middles. -/
  mids : N → Set (V × V × V)
  /-- The height. -/
  rank : N → ℕ
  /-- The parent and the side with it. -/
  link : N → Option (N × V × Option V × V)

namespace ChordTree

variable (D : ChordTree V N)

/-- A common point of two nodes is on their common side. -/
def IsOnLink (n p : N) (u : V) : Prop :=
  ∃ a e b, D.link n = some (p, a, e, b) ∧ (u = a ∨ u = b ∨ some u = e)

/-- The laws of the tree. -/
structure IsValid : Prop where
  chart : ∀ n, IsPolygonChart (D.tri n) (D.list n) (D.mids n)
  nodup : ∀ n, (D.list n).Nodup
  three_le : ∀ n, 3 ≤ (D.list n).length
  list_verts : ∀ n, ∀ u ∈ D.list n, u ∈ vertsOf (D.tri n)
  mids_verts : ∀ n, ∀ m ∈ D.mids n,
    m.1 ∈ vertsOf (D.tri n) ∧ m.2.1 ∈ vertsOf (D.tri n) ∧ m.2.2 ∈ vertsOf (D.tri n)
  mids_notMem : ∀ n, ∀ m ∈ D.mids n, m.2.1 ∉ D.list n
  mids_symm : ∀ n, ∀ m ∈ D.mids n, (m.2.2, m.2.1, m.1) ∈ D.mids n
  rank_lt : ∀ n p a e b, D.link n = some (p, a, e, b) → D.rank p < D.rank n
  side : ∀ n p a e b, D.link n = some (p, a, e, b) →
    s(a, b) ∈ cyclicSides (D.list n) ∧ s(a, b) ∈ cyclicSides (D.list p)
  middle : ∀ n p a e b, D.link n = some (p, a, some e, b) → ∀ k, k = n ∨ k = p →
    (a, e, b) ∈ D.mids k ∧ (∃ σ ∈ D.tri k, a ∈ σ ∧ e ∈ σ) ∧ ∃ σ ∈ D.tri k, b ∈ σ ∧ e ∈ σ
  edge : ∀ n p a b, D.link n = some (p, a, none, b) → ∀ k, k = n ∨ k = p →
    ∃ σ ∈ D.tri k, a ∈ σ ∧ b ∈ σ
  overlap : ∀ n m, n ≠ m → ∀ u ∈ vertsOf (D.tri n), u ∈ vertsOf (D.tri m) →
    D.IsOnLink n m u ∨ D.IsOnLink m n u

variable {D}

/-- **The nodes of a tree are charted.** -/
theorem exists_chart [DecidableEq N] (hD : D.IsValid) : ∀ (S : Finset N) (r : N), r ∈ S →
    (∀ n ∈ S, n ≠ r → ∃ p a e b, D.link n = some (p, a, e, b) ∧ p ∈ S) →
    (∀ p a e b, D.link r = some (p, a, e, b) → p ∉ S) →
    ∃ l : List V, l.Nodup ∧ 3 ≤ l.length ∧
      cyclicSides l = (⋃ n ∈ S, cyclicSides (D.list n)) \ linkChords D.link S ∧
      (∀ u, u ∈ l ↔ ∃ n ∈ S, u ∈ D.list n) ∧
      IsPolygonChart (⋃ n ∈ S, D.tri n) l (⋃ n ∈ S, D.mids n) := by
  intro S
  induction hk : S.card using Nat.strong_induction_on generalizing S with | _ k ih => ?_
  intro r hr hpar hroot
  by_cases hone : S = {r}
  · subst hone
    refine ⟨D.list r, hD.nodup r, hD.three_le r, ?_, by simp, by simpa using hD.chart r⟩
    rw [show linkChords D.link {r} = ∅ from
      eq_empty_of_forall_notMem fun z ⟨n, hn, p, a, e, b, hl, hp, _⟩ =>
        hroot p a e b (Finset.mem_singleton.1 hn ▸ hl) hp]
    simp
  -- a highest node is a leaf
  have hne : (S.erase r).Nonempty := by
    obtain ⟨n, hn, hnr⟩ : ∃ n ∈ S, n ≠ r := by
      by_contra h
      push Not at h
      exact hone (Finset.eq_singleton_iff_unique_mem.2 ⟨hr, h⟩)
    exact ⟨n, Finset.mem_erase.2 ⟨hnr, hn⟩⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S.erase r) D.rank hne
  obtain ⟨hxr, hxS⟩ := Finset.mem_erase.1 hx
  obtain ⟨p, a, e, b, hlink, hpS⟩ := hpar x hxS hxr
  have hpx : p ≠ x := fun h => (hD.rank_lt x p a e b hlink).ne (by rw [h])
  have hleaf : ∀ n ∈ S, ∀ p' a' e' b', D.link n = some (p', a', e', b') → p' ≠ x := by
    intro n hn p' a' e' b' hl h
    by_cases hnr : n = r
    · exact hroot p' a' e' b' (hnr ▸ hl) (h ▸ hxS)
    · have := hmax n (Finset.mem_erase.2 ⟨hnr, hn⟩)
      have := hD.rank_lt n p' a' e' b' hl
      rw [h] at this
      omega
  set S' := S.erase x with hS'
  have hpS' : p ∈ S' := Finset.mem_erase.2 ⟨hpx, hpS⟩
  obtain ⟨l', hnd', hlen', hsides', hmem', hchart'⟩ := ih S'.card
    (hk ▸ Finset.card_erase_lt_of_mem hxS) S' rfl r (Finset.mem_erase.2 ⟨hxr.symm, hr⟩)
    (fun n hn hnr => by
      obtain ⟨hnx, hnS⟩ := Finset.mem_erase.1 hn
      obtain ⟨p', a', e', b', hl, hp'⟩ := hpar n hnS hnr
      exact ⟨p', a', e', b', hl, Finset.mem_erase.2 ⟨hleaf n hnS p' a' e' b' hl, hp'⟩⟩)
    fun p' a' e' b' hl hp' => hroot p' a' e' b' hl (Finset.mem_of_mem_erase hp')
  -- the common points
  have hcommon : ∀ u ∈ vertsOf (D.tri x), ∀ n ∈ S', u ∈ vertsOf (D.tri n) →
      n = p ∧ (u = a ∨ u = b ∨ some u = e) := by
    intro u hu n hn hu'
    obtain ⟨hnx, hnS⟩ := Finset.mem_erase.1 hn
    rcases hD.overlap x n hnx.symm u hu hu' with ⟨a', e', b', hl, h⟩ | ⟨a', e', b', hl, h⟩
    · rw [hlink] at hl
      obtain ⟨rfl, rfl, rfl, rfl⟩ : p = n ∧ a = a' ∧ e = e' ∧ b = b' := by simpa using hl
      exact ⟨rfl, h⟩
    · exact absurd rfl (hleaf n hnS x a' e' b' hl)
  obtain ⟨hsx, hsp⟩ := hD.side x p a e b hlink
  have hab : a ≠ b := by
    intro h
    subst h
    obtain ⟨⟨u, w⟩, hp', hs⟩ := hsx
    obtain ⟨h1, h2⟩ : u = a ∧ w = a := by
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [⟨h1.symm, h2.symm⟩, ⟨h2.symm, h1.symm⟩]
    rw [h1, h2] at hp'
    exact (hasSimpleSides_closed (hD.nodup x) (hD.three_le x)).2 a a hp' hp'
  have hnotlist : ∀ u, some u = e → u ∉ D.list x := fun u hu => by
    subst hu
    exact hD.mids_notMem x _ (hD.middle x p a u b hlink x (.inl rfl)).1
  have hxlist : ∀ u ∈ D.list x, ∀ n ∈ S', u ∈ D.list n → u = a ∨ u = b := fun u hu n hn hu' => by
    rcases (hcommon u (hD.list_verts x u hu) n hn (hD.list_verts n u hu')).2 with h | h | h
    exacts [.inl h, .inr h, absurd hu (hnotlist u h)]
  have hside' : s(a, b) ∈ cyclicSides l' := by
    rw [hsides']
    refine ⟨mem_iUnion₂.2 ⟨p, hpS', hsp⟩, ?_⟩
    rintro ⟨n, hn, p', a', e', b', hl, hp', hs⟩
    obtain ⟨hnx, hnS⟩ := Finset.mem_erase.1 hn
    obtain ⟨hsn, -⟩ := hD.side n p' a' e' b' hl
    rw [← hs] at hsn
    obtain ⟨g, hg, hgs⟩ := hsn
    obtain ⟨g1, g2⟩ := fst_mem_of_mem_sidesFrom hg
    have han : a ∈ D.list n := by
      have hm : ∀ {u}, u ∈ D.list n ++ (D.list n).take 1 → u ∈ D.list n := fun hu =>
        (List.mem_append.1 hu).elim id List.mem_of_mem_take
      rcases Sym2.eq_iff.1 hgs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [hm g1, hm g2]
    obtain ⟨g, hg, hgs⟩ := hsx
    obtain ⟨g1, g2⟩ := fst_mem_of_mem_sidesFrom hg
    have hax : a ∈ D.list x := by
      rcases Sym2.eq_iff.1 hgs with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [(List.mem_append.1 g1).elim id List.mem_of_mem_take,
        (List.mem_append.1 g2).elim id List.mem_of_mem_take]
    have hnp : n = p := (hcommon a (hD.list_verts x a hax) n hn (hD.list_verts n a han)).1
    subst hnp
    rcases hD.overlap x n hnx.symm a (hD.list_verts x a hax) (hD.list_verts n a han) with h | h
    · -- the side of `n` with its parent has an end at `a` and at `b`, as has `x`
      obtain ⟨g, hg, hgs⟩ := (hD.side n p' a' e' b' hl).2
      obtain ⟨g1, g2⟩ := fst_mem_of_mem_sidesFrom hg
      have hap' : a ∈ D.list p' := by
        rw [← hs] at hgs
        rcases Sym2.eq_iff.1 hgs with ⟨rfl, -⟩ | ⟨rfl, -⟩
        exacts [(List.mem_append.1 g1).elim id List.mem_of_mem_take,
          (List.mem_append.1 g2).elim id List.mem_of_mem_take]
      have := (hcommon a (hD.list_verts x a hax) p' hp' (hD.list_verts p' a hap')).1
      exact (hD.rank_lt n p' a' e' b' hl).ne (by rw [this])
    · obtain ⟨a'', e'', b'', hl', -⟩ := h
      exact hleaf n hnS x a'' e'' b'' hl' rfl
  obtain ⟨m₁, h₁, hnd₁, hmem₁, hs₁⟩ := hchart'.exists_arranged hnd' hlen' hside'
  obtain ⟨m₂, h₂, hnd₂, hmem₂, hs₂⟩ := (hD.chart x).exists_arranged (hD.nodup x) (hD.three_le x)
    (show s(b, a) ∈ cyclicSides (D.list x) by rwa [Sym2.eq_swap])
  have hm₂ : m₂ ≠ [] := by
    rintro rfl
    have hsub : (D.list x).toFinset ⊆ {b, a} := fun u hu => by
      simpa using (hmem₂ u).2 (List.mem_toFinset.1 hu)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    rw [List.toFinset_card_of_nodup (hD.nodup x)] at this
    have := hD.three_le x
    omega
  have hU : (⋃ n ∈ S, D.tri n) = (⋃ n ∈ S', D.tri n) ∪ D.tri x := by
    conv_lhs => rw [← Finset.insert_erase hxS]
    rw [Finset.set_biUnion_insert, union_comm]
  have hM : (⋃ n ∈ S, D.mids n) = (⋃ n ∈ S', D.mids n) ∪ D.mids x := by
    conv_lhs => rw [← Finset.insert_erase hxS]
    rw [Finset.set_biUnion_insert, union_comm]
  have hv₁ : ∀ u ∈ a :: (m₁ ++ [b]), u ∈ vertsOf (⋃ n ∈ S', D.tri n) := fun u hu => by
    obtain ⟨n, hn, hu'⟩ := (hmem' u).1 ((hmem₁ u).1 hu)
    obtain ⟨σ, hσ, huσ⟩ := hD.list_verts n u hu'
    exact ⟨σ, mem_iUnion₂.2 ⟨n, hn, hσ⟩, huσ⟩
  have hv₂ : ∀ u ∈ b :: (m₂ ++ [a]), u ∈ vertsOf (D.tri x) := fun u hu =>
    hD.list_verts x u ((hmem₂ u).1 hu)
  have hMv : ∀ m ∈ ⋃ n ∈ S', D.mids n, m.1 ∈ vertsOf (⋃ n ∈ S', D.tri n) ∧
      m.2.1 ∈ vertsOf (⋃ n ∈ S', D.tri n) ∧ m.2.2 ∈ vertsOf (⋃ n ∈ S', D.tri n) := fun m hm => by
    obtain ⟨n, hn, hm⟩ := mem_iUnion₂.1 hm
    obtain ⟨⟨σ₁, g1, k1⟩, ⟨σ₂, g2, k2⟩, ⟨σ₃, g3, k3⟩⟩ := hD.mids_verts n m hm
    exact ⟨⟨σ₁, mem_iUnion₂.2 ⟨n, hn, g1⟩, k1⟩, ⟨σ₂, mem_iUnion₂.2 ⟨n, hn, g2⟩, k2⟩,
      ⟨σ₃, mem_iUnion₂.2 ⟨n, hn, g3⟩, k3⟩⟩
  have hcom : ∀ u ∈ vertsOf (⋃ n ∈ S', D.tri n), u ∈ vertsOf (D.tri x) →
      u = a ∨ u = b ∨ some u = e := fun u hu hu' => by
    obtain ⟨σ, hσ, huσ⟩ := hu
    obtain ⟨n, hn, hσ'⟩ := mem_iUnion₂.1 hσ
    exact (hcommon u hu' n hn ⟨σ, hσ', huσ⟩).2
  refine ⟨a :: (m₁ ++ b :: m₂), ?_, ?_, ?_, fun u => ?_, ?_⟩
  · rw [List.nodup_cons, List.mem_append, List.nodup_append]
    simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_append, List.nodup_nil, not_or] at hnd₁ hnd₂
    refine ⟨?_, hnd₁.2.1, List.nodup_cons.2 ⟨hnd₂.1.1, hnd₂.2.1⟩, ?_⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hnd₁.1.1, hab, fun h => hnd₂.2.2.2 a h a rfl rfl⟩
    · intro u hu w hw huw
      subst huw
      have hu₁ : ∃ n ∈ S', u ∈ D.list n := (hmem' u).1 ((hmem₁ u).1 (by simp [hu]))
      rcases List.mem_cons.1 hw with e' | hw'
      · exact hnd₁.2.2.2 u hu b rfl e'
      · obtain ⟨n, hn, hun⟩ := hu₁
        rcases hxlist u ((hmem₂ u).1 (by simp [hw'])) n hn hun with e' | e'
        · exact hnd₁.1.1 (e' ▸ hu)
        · exact hnd₂.1.1 (e' ▸ hw')
  · have := List.length_pos_iff.2 hm₂
    simp; omega
  · have hpath₁ : ∀ {z}, z ∈ cyclicSides (a :: (m₁ ++ [b])) → z ≠ s(a, b) →
        ∃ g ∈ sidesFrom (a :: (m₁ ++ [b])), z = s(g.1, g.2) := fun {z} hz hne => by
      rw [cyclicSides_arranged] at hz
      exact hz.resolve_right fun h => hne (h.trans Sym2.eq_swap)
    have hpath₂ : ∀ {z}, z ∈ cyclicSides (b :: (m₂ ++ [a])) → z ≠ s(a, b) →
        ∃ g ∈ sidesFrom (b :: (m₂ ++ [a])), z = s(g.1, g.2) := fun {z} hz hne => by
      rw [cyclicSides_arranged] at hz
      exact hz.resolve_right hne
    have hnot₁ : ∀ g ∈ sidesFrom (a :: (m₁ ++ [b])), s(g.1, g.2) ≠ s(a, b) := fun g hg h => by
      have hlen₁ : 3 ≤ (a :: (m₁ ++ [b])).length := by
        rcases m₁ with _ | ⟨c, m₁⟩
        · exfalso
          have hsub : l'.toFinset ⊆ {a, b} := fun u hu => by
            simpa using (hmem₁ u).2 (List.mem_toFinset.1 hu)
          have := (Finset.card_le_card hsub).trans Finset.card_le_two
          rw [List.toFinset_card_of_nodup hnd'] at this
          omega
        · simp
      obtain ⟨hn1, hn2⟩ := hasSimpleSides_closed hnd₁ hlen₁
      rw [show (a :: (m₁ ++ [b])) ++ (a :: (m₁ ++ [b])).take 1 = (a :: m₁) ++ b :: [a] by simp,
        sidesFrom_append_cons, List.cons_append] at hn1 hn2
      rcases Sym2.eq_iff.1 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · exact hn2 b a (by simp [sidesFrom]) (List.mem_append_left _
          (by rwa [← Prod.ext (x := g) (y := (a, b)) g1 g2]))
      · rw [List.nodup_append] at hn1
        exact hn1.2.2 g hg (b, a) (by simp [sidesFrom]) (Prod.ext g1 g2)
    have hnot₂ : ∀ g ∈ sidesFrom (b :: (m₂ ++ [a])), s(g.1, g.2) ≠ s(a, b) := fun g hg h => by
      have hlen₂ : 3 ≤ (b :: (m₂ ++ [a])).length := by
        have := List.length_pos_iff.2 hm₂
        simp; omega
      obtain ⟨hn1, hn2⟩ := hasSimpleSides_closed hnd₂ hlen₂
      rw [show (b :: (m₂ ++ [a])) ++ (b :: (m₂ ++ [a])).take 1 = (b :: m₂) ++ a :: [b] by simp,
        sidesFrom_append_cons, List.cons_append] at hn1 hn2
      rcases Sym2.eq_iff.1 h with ⟨g1, g2⟩ | ⟨g1, g2⟩
      · rw [List.nodup_append] at hn1
        exact hn1.2.2 g hg (a, b) (by simp [sidesFrom]) (Prod.ext g1 g2)
      · exact hn2 a b (by simp [sidesFrom]) (List.mem_append_left _
          (by rwa [← Prod.ext (x := g) (y := (b, a)) g1 g2]))
    have hall : ∀ z, z ∈ cyclicSides (a :: (m₁ ++ b :: m₂)) ↔
        (∃ g ∈ sidesFrom (a :: (m₁ ++ [b])), z = s(g.1, g.2)) ∨
          ∃ g ∈ sidesFrom (b :: (m₂ ++ [a])), z = s(g.1, g.2) := fun z => by
      rw [mem_cyclicSides, show (a :: (m₁ ++ b :: m₂)) ++ (a :: (m₁ ++ b :: m₂)).take 1 =
        (a :: m₁) ++ b :: (m₂ ++ [a]) by simp, sidesFrom_append_cons, List.cons_append]
      simp only [List.mem_append, or_and_right, exists_or]
    ext z
    rw [hall]
    constructor
    · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
      · have hz : s(g.1, g.2) ∈ cyclicSides l' := by
          rw [← hs₁, cyclicSides_arranged]; exact .inl ⟨g, hg, rfl⟩
        rw [hsides'] at hz
        obtain ⟨hz1, hz2⟩ := hz
        obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 hz1
        refine ⟨mem_iUnion₂.2 ⟨n, Finset.mem_of_mem_erase hn, hzn⟩, ?_⟩
        rintro ⟨n', hn', p', a', e', b', hl', hp', hs⟩
        by_cases hnx : n' = x
        · subst hnx
          rw [hlink] at hl'
          obtain ⟨rfl, rfl, rfl, rfl⟩ : p = p' ∧ a = a' ∧ e = e' ∧ b = b' := by simpa using hl'
          exact hnot₁ g hg hs
        · exact hz2 ⟨n', Finset.mem_erase.2 ⟨hnx, hn'⟩, p', a', e', b', hl',
            Finset.mem_erase.2 ⟨hleaf n' hn' p' a' e' b' hl', hp'⟩, hs⟩
      · have hz : s(g.1, g.2) ∈ cyclicSides (D.list x) := by
          rw [← hs₂, cyclicSides_arranged]; exact .inl ⟨g, hg, rfl⟩
        refine ⟨mem_iUnion₂.2 ⟨x, hxS, hz⟩, ?_⟩
        rintro ⟨n', hn', p', a', e', b', hl', hp', hs⟩
        by_cases hnx : n' = x
        · subst hnx
          rw [hlink] at hl'
          obtain ⟨rfl, rfl, rfl, rfl⟩ : p = p' ∧ a = a' ∧ e = e' ∧ b = b' := by simpa using hl'
          exact hnot₂ g hg hs
        · -- the ends of the other side would be common to `x` and two nodes
          have hmemx : ∀ {u}, u ∈ s(g.1, g.2) → u ∈ D.list x := fun hu => by
            obtain ⟨g1, g2⟩ := fst_mem_of_mem_sidesFrom hg
            rcases Sym2.mem_iff.1 hu with rfl | rfl
            exacts [(hmem₂ _).1 g1, (hmem₂ _).1 g2]
          have hcm : ∀ k, (k = n' ∨ k = p') → k ∈ S' := fun k hk => by
            rcases hk with hk | hk <;> rw [hk]
            exacts [Finset.mem_erase.2 ⟨hnx, hn'⟩,
              Finset.mem_erase.2 ⟨hleaf n' hn' p' a' e' b' hl', hp'⟩]
          obtain ⟨hq, hq'⟩ := hD.side n' p' a' e' b' hl'
          have hmemk : ∀ {k}, s(a', b') ∈ cyclicSides (D.list k) → a' ∈ D.list k := fun {k} hk => by
            obtain ⟨q, hq, hqs⟩ := hk
            obtain ⟨q1, q2⟩ := fst_mem_of_mem_sidesFrom hq
            rcases Sym2.eq_iff.1 hqs with ⟨rfl, -⟩ | ⟨rfl, -⟩
            exacts [(List.mem_append.1 q1).elim id List.mem_of_mem_take,
              (List.mem_append.1 q2).elim id List.mem_of_mem_take]
          have hax : a' ∈ D.list x := hmemx (by rw [hs]; exact Sym2.mem_mk_left _ _)
          have e₁ := (hcommon a' (hD.list_verts x a' hax) n' (hcm n' (.inl rfl))
            (hD.list_verts n' a' (hmemk hq))).1
          have e₂ := (hcommon a' (hD.list_verts x a' hax) p' (hcm p' (.inr rfl))
            (hD.list_verts p' a' (hmemk hq'))).1
          exact (hD.rank_lt n' p' a' e' b' hl').ne (by rw [e₁, e₂])
    · rintro ⟨hz, hzc⟩
      have hzab : z ≠ s(a, b) := fun h => hzc ⟨x, hxS, p, a, e, b, hlink, hpS, h⟩
      obtain ⟨n, hn, hzn⟩ := mem_iUnion₂.1 hz
      by_cases hnx : n = x
      · subst hnx
        exact .inr (hpath₂ (hs₂ ▸ hzn) hzab)
      · refine .inl (hpath₁ ?_ hzab)
        rw [hs₁, hsides']
        refine ⟨mem_iUnion₂.2 ⟨n, Finset.mem_erase.2 ⟨hnx, hn⟩, hzn⟩, ?_⟩
        rintro ⟨n', hn', p', a', e', b', hl', hp', hs⟩
        exact hzc ⟨n', Finset.mem_of_mem_erase hn', p', a', e', b', hl',
          Finset.mem_of_mem_erase hp', hs⟩
  · have : u ∈ a :: (m₁ ++ b :: m₂) ↔ u ∈ a :: (m₁ ++ [b]) ∨ u ∈ b :: (m₂ ++ [a]) := by
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      tauto
    rw [this, hmem₁, hmem₂, hmem']
    constructor
    · rintro (⟨n, hn, h⟩ | h)
      exacts [⟨n, Finset.mem_of_mem_erase hn, h⟩, ⟨x, hxS, h⟩]
    · rintro ⟨n, hn, h⟩
      by_cases hnx : n = x
      · exact .inr (hnx ▸ h)
      · exact .inl ⟨n, Finset.mem_erase.2 ⟨hnx, hn⟩, h⟩
  · rw [hU, hM]
    rcases e with _ | e
    · obtain ⟨σ, hσ, g1, g2⟩ := hD.edge x p a b hlink p (.inr rfl)
      exact h₁.glue_edge h₂ hm₂ hv₁ hv₂ hMv (hD.mids_verts x)
        (fun u hu hu' => (hcom u hu hu').imp_right fun h => h.resolve_right (by simp))
        ⟨σ, mem_iUnion₂.2 ⟨p, hpS', hσ⟩, g1, g2⟩ (hD.edge x p a b hlink x (.inl rfl))
    · obtain ⟨hm, ⟨σ, hσ, g1, g2⟩, ⟨τ, hτ, k1, k2⟩⟩ := hD.middle x p a e b hlink p (.inr rfl)
      obtain ⟨hmx, hax, hbx⟩ := hD.middle x p a e b hlink x (.inl rfl)
      exact h₁.glue h₂ hm₂ hv₁ hv₂ hMv (hD.mids_verts x)
        (mem_iUnion₂.2 ⟨p, hpS', hm⟩) (hD.mids_symm x _ hmx)
        (fun u hu hu' => (hcom u hu hu').imp_right fun h =>
          h.imp_right fun h => Option.some_inj.1 h)
        ⟨σ, mem_iUnion₂.2 ⟨p, hpS', hσ⟩, g1, g2⟩ ⟨τ, mem_iUnion₂.2 ⟨p, hpS', hτ⟩, k1, k2⟩ hax hbx

end ChordTree

end LowDimensionalTopology.Tower.Bundle
