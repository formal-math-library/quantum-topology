import Canon.Other.Proofs.CharacterVariety.Splitting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Splittings from actions on trees

If a group acts on a tree without inverting an edge and some element fixes no vertex, then the
group is an amalgam with proper inclusions or an HNN extension over the stabiliser of an edge.
The proof chooses an edge `ab` that some element translates coherently, cuts the tree along the
orbit of that edge and plays ping-pong with the two sides of each translate of the edge.
-/

open Monoid

namespace Canon.TreeSplitting

universe u v

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}

/-- The side of `u` when the edge `uv` is removed from the graph. -/
def half (T : SimpleGraph V) (u v : V) : Set V :=
  {x | (T.deleteEdges {s(u, v)}).Reachable u x}

theorem self_mem_half (u v : V) : u ∈ half T u v := SimpleGraph.Reachable.refl u

theorem half_step {u v x y : V} (hx : x ∈ half T u v) (h : T.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) : y ∈ half T u v :=
  hx.trans (SimpleGraph.Adj.reachable (by simp [SimpleGraph.deleteEdges_adj, h, hne]))

theorem right_notMem_half (hT : T.IsTree) {u v : V} (h : T.Adj u v) : v ∉ half T u v :=
  SimpleGraph.isBridge_iff.1 (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.2 h)

theorem notMem_half_symm (hT : T.IsTree) {u v x : V} (h : T.Adj u v) (hx : x ∈ half T u v) :
    x ∉ half T v u := fun hx' => by
  refine right_notMem_half hT h (hx.trans ?_)
  simpa [half, Sym2.eq_swap] using hx'.symm

/-- A walk from the near side of an edge that misses the far end stays on the near side. -/
theorem walk_mem_half {u v x y : V} (p : T.Walk x y) (hp : v ∉ p.support)
    (hx : x ∈ half T u v) : y ∈ half T u v := by
  induction p with
  | nil => exact hx
  | @cons x y z h p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
    refine ih hp.2 (half_step hx h fun he => ?_)
    rcases Sym2.eq_iff.1 he with ⟨-, hy⟩ | ⟨hxv, -⟩
    · exact hp.2 (hy ▸ p.start_mem_support)
    · exact hp.1 hxv.symm

/-- The action respects adjacency. -/
def PreservesAdj (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) : Prop :=
  ∀ (g : G) ⦃x y : V⦄, T.Adj x y → T.Adj (g • x) (g • y)

/-- No element exchanges the ends of an edge. -/
def NoInversion (G : Type u) [Group G] [MulAction G V] (T : SimpleGraph V) : Prop :=
  ∀ (g : G) ⦃x y : V⦄, T.Adj x y → g • x = y → g • y ≠ x

theorem smul_mem_half (hadj : PreservesAdj G T) (g : G) {u v x : V} (hx : x ∈ half T u v) :
    g • x ∈ half T (g • u) (g • v) := by
  refine hx.map ⟨(g • ·), fun {y z} h => ?_⟩
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at h ⊢
  refine ⟨hadj g h.1, fun he => h.2 ?_⟩
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [(MulAction.injective g) h1, (MulAction.injective g) h2]
  · rw [(MulAction.injective g) h1, (MulAction.injective g) h2, Sym2.eq_swap]

/-! ### Cutting along the orbit of one edge -/

variable (G T) in
/-- The graph that is left when all translates of the edge `ab` are removed. -/
def cut (a b : V) : SimpleGraph V :=
  T.deleteEdges (Set.range fun g : G => s(g • a, g • b))

section Cut

variable {a b : V}

theorem cut_reachable_smul (hadj : PreservesAdj G T) (g : G) {x y : V}
    (h : (cut G T a b).Reachable x y) : (cut G T a b).Reachable (g • x) (g • y) := by
  refine h.map ⟨(g • ·), fun {y z} h => ?_⟩
  simp only [cut, SimpleGraph.deleteEdges_adj, Set.mem_range, not_exists] at h ⊢
  refine ⟨hadj g h.1, fun k hk => h.2 (g⁻¹ * k) ?_⟩
  rw [mul_smul, mul_smul]
  rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [h1, h2, Sym2.eq_swap]

theorem mem_half_of_cut {n f x y : V} (he : ∃ g : G, s(g • a, g • b) = s(n, f))
    (h : (cut G T a b).Reachable x y) (hx : x ∈ half T n f) : y ∈ half T n f := by
  refine hx.trans (h.mono ?_)
  exact SimpleGraph.deleteEdges_anti (Set.singleton_subset_iff.2 he)

theorem not_cut_reachable_of_mem_half (hT : T.IsTree) {n f x y : V}
    (he : ∃ g : G, s(g • a, g • b) = s(n, f)) (hnf : T.Adj n f) (hx : x ∈ half T n f)
    (hy : y ∈ half T f n) : ¬ (cut G T a b).Reachable x y := fun h =>
  notMem_half_symm hT hnf (mem_half_of_cut he h hx) hy

/-- Nesting: of two translates of the edge with near ends in one piece, the far side of the second
lies on the near side of the first, away from that piece. -/
theorem nested (hT : T.IsTree) {n₁ f₁ n₂ f₂ x : V}
    (he₁ : ∃ g : G, s(g • a, g • b) = s(n₁, f₁)) (he₂ : ∃ g : G, s(g • a, g • b) = s(n₂, f₂))
    (h₁ : T.Adj n₁ f₁) (h₂ : T.Adj n₂ f₂) (hn : (cut G T a b).Reachable n₁ n₂)
    (hne : s(n₁, f₁) ≠ s(n₂, f₂)) (hx : x ∈ half T f₂ n₂) :
    x ∈ half T n₁ f₁ ∧ ¬ (cut G T a b).Reachable n₁ x := by
  have hn₁ : n₁ ∈ half T n₂ f₂ := mem_half_of_cut he₂ hn.symm (self_mem_half _ _)
  have hf₁ : f₁ ∈ half T n₂ f₂ := half_step hn₁ h₁ hne
  have start : f₂ ∈ half T n₁ f₁ :=
    half_step (mem_half_of_cut he₁ hn (self_mem_half _ _)) h₂ hne.symm
  refine ⟨?_, fun h => not_cut_reachable_of_mem_half hT he₂ h₂ hn₁ hx h⟩
  have hx' : Relation.ReflTransGen (T.deleteEdges {s(f₂, n₂)}).Adj f₂ x :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).1 hx
  clear hx
  induction hx' with
  | refl => exact start
  | @tail y z hy hyz ih =>
    have hy' : y ∈ half T f₂ n₂ := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hy
    refine half_step ih hyz.1 fun he => ?_
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact notMem_half_symm hT h₂ hn₁ hy'
    · exact notMem_half_symm hT h₂ hf₁ hy'

/-- An element that maps an edge to itself fixes both of its ends. -/
theorem fixes_of_edge_eq (hinv : NoInversion G T) (hab : T.Adj a b) {g : G}
    (h : s(g • a, g • b) = s(a, b)) : g • a = a ∧ g • b = b :=
  (Sym2.eq_iff.1 h).resolve_right fun h' => hinv g hab h'.1 h'.2

theorem not_cut_reachable_ends (hT : T.IsTree) (hab : T.Adj a b) :
    ¬ (cut G T a b).Reachable a b :=
  not_cut_reachable_of_mem_half hT ⟨(1 : G), by simp⟩ hab (self_mem_half _ _) (self_mem_half _ _)

/-- The elements that keep the piece of `c` in the cut tree. -/
def pieceStab (hadj : PreservesAdj G T) (a b c : V) : Subgroup G where
  carrier := {g | (cut G T a b).Reachable c (g • c)}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    show (cut G T a b).Reachable c ((g * h) • c)
    rw [mul_smul]
    exact SimpleGraph.Reachable.trans hg (cut_reachable_smul hadj g hh)
  inv_mem' {g} hg := by
    show (cut G T a b).Reachable c (g⁻¹ • c)
    simpa using (cut_reachable_smul hadj g⁻¹ hg).symm

theorem mem_pieceStab {hadj : PreservesAdj G T} {c : V} {g : G} :
    g ∈ pieceStab hadj a b c ↔ (cut G T a b).Reachable c (g • c) := Iff.rfl

theorem fixes_of_mem_both (hT : T.IsTree) (hadj : PreservesAdj G T) (hinv : NoInversion G T)
    (hab : T.Adj a b) {g : G} (ha : g ∈ pieceStab hadj a b a) (hb : g ∈ pieceStab hadj a b b) :
    g • a = a ∧ g • b = b := by
  by_contra hne
  have h := (nested (G := G) hT ⟨1, by simp⟩ ⟨g, rfl⟩ hab (hadj g hab) ha
    (fun he => hne (fixes_of_edge_eq hinv hab he.symm)) (self_mem_half _ _)).1
  exact not_cut_reachable_of_mem_half hT ⟨(1 : G), by simp [Sym2.eq_swap]⟩ hab.symm
    (self_mem_half _ _) h hb

/-- The two piece stabilisers meet in the stabiliser of the edge. -/
theorem stabilizer_inf_eq (hT : T.IsTree) (hadj : PreservesAdj G T) (hinv : NoInversion G T)
    (hab : T.Adj a b) :
    pieceStab hadj a b a ⊓ pieceStab hadj a b b =
      MulAction.stabilizer G a ⊓ MulAction.stabilizer G b := by
  ext g
  refine ⟨fun h => fixes_of_mem_both hT hadj hinv hab h.1 h.2, fun h => ?_⟩
  have ha : g • a = a := h.1
  have hb : g • b = b := h.2
  exact ⟨by simp [mem_pieceStab, ha], by simp [mem_pieceStab, hb]⟩

/-- A subgroup that contains both piece stabilisers and every element carrying the piece of `a`
to that of `b` is the whole group. -/
theorem eq_top_of_pieces (hT : T.IsTree) (hadj : PreservesAdj G T) (H : Subgroup G)
    (hA : pieceStab hadj a b a ≤ H) (hB : pieceStab hadj a b b ≤ H)
    (hswap : ∀ g : G, (cut G T a b).Reachable b (g • a) → g ∈ H) : H = ⊤ := by
  let S : Set V := {x | ∃ h ∈ H,
    (cut G T a b).Reachable (h • a) x ∨ (cut G T a b).Reachable (h • b) x}
  have move : ∀ {h g : G} {c d : V}, (cut G T a b).Reachable (h • c) (g • d) →
      (cut G T a b).Reachable c ((h⁻¹ * g) • d) := fun {h g c d} hr => by
    simpa [mul_smul] using cut_reachable_smul hadj h⁻¹ hr
  have back : ∀ {h g : G}, h ∈ H → h⁻¹ * g ∈ H → g ∈ H := fun {h g} hh hk => by
    simpa using H.mul_mem hh hk
  have step : ∀ {x y : V}, x ∈ S → T.Adj x y → y ∈ S := by
    rintro x y ⟨h, hh, hx⟩ hxy
    by_cases he : ∃ g : G, s(g • a, g • b) = s(x, y)
    · obtain ⟨g, hg⟩ := he
      rcases Sym2.eq_iff.1 hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨g, back hh ?_, Or.inr (SimpleGraph.Reachable.refl _)⟩
        exact hx.elim (fun hr => hA (move hr)) (fun hr => hswap _ (move hr))
      · refine ⟨g, back hh ?_, Or.inl (SimpleGraph.Reachable.refl _)⟩
        rcases hx with hr | hr
        · rw [← inv_inv (h⁻¹ * g)]
          refine H.inv_mem (hswap _ ?_)
          simpa [smul_smul] using (cut_reachable_smul hadj (h⁻¹ * g)⁻¹ (move hr)).symm
        · exact hB (move hr)
    · have h' : (cut G T a b).Adj x y := by
        simp only [cut, SimpleGraph.deleteEdges_adj, Set.mem_range]
        exact ⟨hxy, he⟩
      exact ⟨h, hh, hx.imp (·.trans h'.reachable) (·.trans h'.reachable)⟩
  refine eq_top_iff.2 fun g _ => ?_
  have hS : ∀ {x y : V}, T.Walk x y → x ∈ S → y ∈ S := by
    intro x y p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (step hx h)
  obtain ⟨h, hh, hx⟩ := hS (hT.1.preconnected a (g • a)).some
    ⟨1, H.one_mem, Or.inl (by simp)⟩
  exact back hh (hx.elim (fun hr => hA (move hr)) (fun hr => hswap _ (move hr)))

/-! ### The amalgam and the HNN extension -/

/-- Without an element carrying the piece of `a` to that of `b`, the group is the amalgam of the
two piece stabilisers over the stabiliser of the edge. -/
theorem isNontrivialAmalgam_of_pieces (hT : T.IsTree) (hadj : PreservesAdj G T)
    (hinv : NoInversion G T) (hab : T.Adj a b)
    (hA : ∃ g : G, g ∉ pieceStab hadj a b a) (hB : ∃ g : G, g ∉ pieceStab hadj a b b)
    (hswap : ∀ g : G, ¬ (cut G T a b).Reachable b (g • a)) :
    CharacterVariety.IsNontrivialAmalgamOver G
      (MulAction.stabilizer G a ⊓ MulAction.stabilizer G b) := by
  rw [← stabilizer_inf_eq hT hadj hinv hab]
  let A := pieceStab hadj a b a
  let B := pieceStab hadj a b b
  let S : Bool → Subgroup G := fun i => cond i A B
  have hle : ∀ i, A ⊓ B ≤ S i := fun i => by
    cases i
    · exact inf_le_right
    · exact inf_le_left
  let φ : ∀ i, ↥(A ⊓ B) →* S i := fun i => Subgroup.inclusion (hle i)
  have hproper : ∀ i, ¬ Function.Surjective (φ i) := by
    intro i hs
    have h : ∀ g ∈ S i, g ∈ A ⊓ B := fun g hg => by
      obtain ⟨c, hc⟩ := hs ⟨g, hg⟩
      obtain rfl : (c : G) = g := congrArg Subtype.val hc
      exact c.2
    cases i
    · obtain ⟨g, hg⟩ := hA
      have htop : A = ⊤ := eq_top_of_pieces hT hadj A le_rfl (fun x hx => (h x hx).1)
        (fun x hx => absurd hx (hswap x))
      exact hg (htop.symm ▸ Subgroup.mem_top g : g ∈ A)
    · obtain ⟨g, hg⟩ := hB
      have htop : B = ⊤ := eq_top_of_pieces hT hadj B (fun x hx => (h x hx).2) le_rfl
        (fun x hx => absurd hx (hswap x))
      exact hg (htop.symm ▸ Subgroup.mem_top g : g ∈ B)
  let p : PushoutI φ →* G :=
    PushoutI.lift (fun i => (S i).subtype) (A ⊓ B).subtype (fun _ => rfl)
  have hpof : ∀ (i : Bool) (g : S i), p (PushoutI.of i g) = g := fun i g =>
    PushoutI.lift_of (fun i => (S i).subtype) (A ⊓ B).subtype (fun _ => rfl) g
  have hpbase : ∀ c : ↥(A ⊓ B), p (PushoutI.base φ c) = c := fun c =>
    PushoutI.lift_base (fun i => (S i).subtype) (A ⊓ B).subtype (fun _ => rfl) c
  have hsurj : Function.Surjective p := by
    refine MonoidHom.range_eq_top.1 (eq_top_of_pieces hT hadj p.range ?_ ?_
      fun x hx => absurd hx (hswap x))
    · exact fun g hg => ⟨PushoutI.of true ⟨g, hg⟩, hpof true ⟨g, hg⟩⟩
    · exact fun g hg => ⟨PushoutI.of false ⟨g, hg⟩, hpof false ⟨g, hg⟩⟩
  -- ping-pong
  let far : Bool → Set V := fun i => cond i
    {x | x ∈ half T a b ∧ ¬ (cut G T a b).Reachable a x}
    {x | x ∈ half T b a ∧ ¬ (cut G T a b).Reachable b x}
  have eA : ∃ g : G, s(g • a, g • b) = s(a, b) := ⟨1, by simp⟩
  have eB : ∃ g : G, s(g • a, g • b) = s(b, a) := ⟨1, by simp [Sym2.eq_swap]⟩
  have letter : ∀ (i : Bool) (g : S i), (g : G) ∉ A ⊓ B → ∀ x,
      x ∈ (cond i (half T b a) (half T a b)) → (g : G) • x ∈ far i := by
    intro i g hg x hx
    have hne : ¬ ((g : G) • a = a ∧ (g : G) • b = b) := fun h => hg
      ⟨by simp [A, mem_pieceStab, h.1], by simp [B, mem_pieceStab, h.2]⟩
    cases i
    · exact nested hT eB ⟨g, Sym2.eq_swap⟩ hab.symm (hadj _ hab.symm) g.2
        (fun he => hne (fixes_of_edge_eq hinv hab (by rw [Sym2.eq_swap, ← he, Sym2.eq_swap])))
        (smul_mem_half hadj _ hx)
    · exact nested hT eA ⟨g, rfl⟩ hab (hadj _ hab) g.2
        (fun he => hne (fixes_of_edge_eq hinv hab he.symm)) (smul_mem_half hadj _ hx)
  have word : ∀ (l : List (Σ i, S i)) (x : Σ i, S i),
      List.IsChain (fun y z : Σ i, S i => y.1 ≠ z.1) (x :: l) →
      (∀ y ∈ x :: l, (y.2 : G) ∉ A ⊓ B) →
      ∃ c, (c = a ∨ c = b) ∧ ((x :: l).map fun y => (y.2 : G)).prod • c ∈ far x.1 := by
    intro l
    induction l with
    | nil =>
      intro x _ hx
      refine ⟨cond x.1 b a, by cases x.1 <;> simp, ?_⟩
      simpa using letter x.1 x.2 (hx x (by simp)) (cond x.1 b a)
        (by cases x.1 <;> exact self_mem_half _ _)
    | cons y l ih =>
      intro x hc hx
      rw [List.isChain_cons_cons] at hc
      obtain ⟨c, hc', hm⟩ := ih y hc.2 fun z hz => hx z (List.mem_cons_of_mem _ hz)
      refine ⟨c, hc', ?_⟩
      rw [List.map_cons, List.prod_cons, mul_smul]
      refine letter x.1 x.2 (hx x (by simp)) _ ?_
      have hne := hc.1
      revert hm hne
      cases x.1 <;> cases y.1 <;> intro hm hne <;> first | exact absurd rfl hne | exact hm.1
  have hinj : Function.Injective p := by
    refine (injective_iff_map_eq_one p).2 fun z hz => ?_
    have hφ : ∀ i : Bool, Function.Injective (φ i) := fun i => Subgroup.inclusion_injective (hle i)
    obtain ⟨d⟩ := PushoutI.NormalWord.transversal_nonempty φ hφ
    classical
    let w : PushoutI.NormalWord d := z • (PushoutI.NormalWord.empty : PushoutI.NormalWord d)
    have hw : PushoutI.base φ w.head * PushoutI.ofCoprodI w.toWord.prod = z := by
      show w.prod = z
      rw [PushoutI.NormalWord.prod_smul, PushoutI.NormalWord.prod_empty, mul_one]
    have hpw : (w.head : G) * (w.toList.map fun y => (y.2 : G)).prod = 1 := by
      rw [← hz, ← hw, map_mul]
      simp [CoprodI.Word.prod, map_list_prod, Function.comp_def, hpof, hpbase]
    rcases hl : w.toList with _ | ⟨x, l⟩
    · have hh : w.head = 1 := Subtype.ext (by simpa [hl] using hpw)
      rw [← hw, hh, map_one, one_mul, show w.toWord.prod = 1 by simp [CoprodI.Word.prod, hl],
        map_one]
    · exfalso
      have hred : ∀ y ∈ w.toList, (y.2 : G) ∉ A ⊓ B := by
        rintro ⟨i, y⟩ hy hmem
        refine w.toWord.ne_one _ hy ?_
        have h := (d.compl i).existsUnique y
        have h1 := h.unique (y₁ := (⟨⟨y, ⟨⟨y, hmem⟩, Subtype.ext rfl⟩⟩, ⟨1, d.one_mem i⟩⟩))
          (y₂ := (⟨1, (1 : (φ i).range).2⟩, ⟨y, w.normalized i y hy⟩)) (mul_one _) (one_mul _)
        exact (congrArg (fun q => (q.2 : S i)) h1).symm
      obtain ⟨c, hc, hm⟩ := word l x (hl ▸ w.toWord.chain_ne) (hl ▸ hred)
      have hfix : (w.head : G)⁻¹ • c = ((x :: l).map fun y => (y.2 : G)).prod • c := by
        rw [← hl, ← inv_eq_of_mul_eq_one_right hpw]
      rw [← hfix] at hm
      obtain ⟨ha, hb⟩ := fixes_of_mem_both hT hadj hinv hab w.head.2.1 w.head.2.2
      revert hm
      rcases hc with rfl | rfl
      · rw [inv_smul_eq_iff.2 ha.symm]
        cases x.1 <;> intro hm
        · exact notMem_half_symm hT hab (self_mem_half _ _) hm.1
        · exact hm.2 (SimpleGraph.Reachable.refl _)
      · rw [inv_smul_eq_iff.2 hb.symm]
        cases x.1 <;> intro hm
        · exact hm.2 (SimpleGraph.Reachable.refl _)
        · exact notMem_half_symm hT hab hm.1 (self_mem_half _ _)
  refine ⟨fun i => S i, fun _ => inferInstance, ↥(A ⊓ B), inferInstance, φ,
    fun i => ⟨Subgroup.inclusion_injective (hle i), hproper i⟩,
    (MulEquiv.ofBijective p ⟨hinj, hsurj⟩).symm, ?_⟩
  refine Subgroup.ext fun g => ⟨fun hg => ⟨⟨g, hg⟩,
    (MulEquiv.eq_symm_apply _).2 (hpbase ⟨g, hg⟩)⟩, ?_⟩
  rintro ⟨c, hc⟩
  obtain rfl : (c : G) = g := (hpbase c).symm.trans ((MulEquiv.eq_symm_apply _).1 hc)
  exact c.2

/-- With an element `t` carrying the piece of `a` to that of `b`, the group is an HNN extension of
the stabiliser of the piece of `b`, with stable letter `t`. -/
theorem isHNNExtension_of_pieces (hT : T.IsTree) (hadj : PreservesAdj G T)
    (hinv : NoInversion G T) (hab : T.Adj a b) {t : G}
    (ht : (cut G T a b).Reachable b (t • a)) : CharacterVariety.IsHNNExtensionOver G
      (MulAction.stabilizer G a ⊓ MulAction.stabilizer G b) := by
  rw [← stabilizer_inf_eq hT hadj hinv hab]
  let A := pieceStab hadj a b a
  let B := pieceStab hadj a b b
  have conjB : ∀ c ∈ A, t * c * t⁻¹ ∈ B := fun c hc => by
    show (cut G T a b).Reachable b ((t * c * t⁻¹) • b)
    refine ht.trans (SimpleGraph.Reachable.trans ?_ (cut_reachable_smul hadj _ ht.symm))
    simpa [mul_smul] using cut_reachable_smul hadj t hc
  let C₁ : Subgroup B := (A ⊓ B).subgroupOf B
  let C₂ : Subgroup B := ((A ⊓ B).comap (MulAut.conj t⁻¹).toMonoidHom).subgroupOf B
  have mem₂ : ∀ g : B, g ∈ C₂ ↔ t⁻¹ * g * t ∈ A ⊓ B := fun g => by
    simp [C₂, Subgroup.mem_subgroupOf]
  let φ : C₁ ≃* C₂ :=
    { toFun := fun c => ⟨⟨t * (c.1 : G) * t⁻¹, conjB _ (Subgroup.mem_subgroupOf.1 c.2).1⟩,
        (mem₂ _).2 (by simpa [mul_assoc] using Subgroup.mem_subgroupOf.1 c.2)⟩
      invFun := fun c => ⟨⟨t⁻¹ * (c.1 : G) * t, ((mem₂ _).1 c.2).2⟩,
        Subgroup.mem_subgroupOf.2 ((mem₂ _).1 c.2)⟩
      left_inv := fun c => by ext; simp [mul_assoc]
      right_inv := fun c => by ext; simp [mul_assoc]
      map_mul' := fun c d => by ext; simp [mul_assoc] }
  let p : HNNExtension B C₁ C₂ φ →* G :=
    HNNExtension.lift B.subtype t (fun c => by simp [φ])
  have hpof : ∀ g : B, p (HNNExtension.of g) = g := fun g =>
    HNNExtension.lift_of B.subtype t _ g
  have hpt : p HNNExtension.t = t := HNNExtension.lift_t _ _ _
  have hBp : B ≤ p.range := fun g hg => ⟨HNNExtension.of ⟨g, hg⟩, hpof _⟩
  have htp : t ∈ p.range := ⟨HNNExtension.t, hpt⟩
  have hsurj : Function.Surjective p := by
    refine MonoidHom.range_eq_top.1 (eq_top_of_pieces hT hadj p.range ?_ hBp ?_)
    · intro g hg
      have h := p.range.mul_mem (p.range.mul_mem (p.range.inv_mem htp) (hBp (conjB g hg))) htp
      simpa [mul_assoc] using h
    · intro g hg
      have hA : t⁻¹ * g ∈ A := by
        show (cut G T a b).Reachable a ((t⁻¹ * g) • a)
        simpa [mul_smul] using cut_reachable_smul hadj t⁻¹ (ht.symm.trans hg)
      have h := p.range.mul_mem (hBp (conjB _ hA)) htp
      simpa [mul_assoc] using h
  -- ping-pong
  let X : ℤˣ → Set V := fun u => if u = 1 then half T (t • b) (t • a) else half T a b
  let N : ℤˣ → V × V := fun u => if u = 1 then (b, a) else (t • a, t • b)
  have eN : ∀ u, ∃ k : G, s(k • a, k • b) = s((N u).1, (N u).2) := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, by simp [N, Sym2.eq_swap]⟩
    · exact ⟨t, by simp [N]⟩
  have aN : ∀ u, T.Adj (N u).1 (N u).2 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa [N] using hab.symm
    · simpa [N] using hadj t hab
  have rN : ∀ u, (cut G T a b).Reachable b (N u).1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [N]
    · simpa [N] using ht
  -- the edges at the piece of `b` through which a letter enters
  have enter : ∀ u u' : ℤˣ, ∀ g : B, (g ∈ HNNExtension.toSubgroup C₁ C₂ u → u = u') →
      ∀ z ∈ X u', (g : G) • z ∈ half T (N u).1 (N u).2 ∧
        ¬ (cut G T a b).Reachable b ((g : G) • z) := by
    intro u u' g hg z hz
    have hgb : (cut G T a b).Reachable b ((g : G) • b) := g.2
    have hga : ¬ (cut G T a b).Reachable b ((g : G) • a) := fun h => by
      have h' := cut_reachable_smul hadj (g : G)⁻¹ h
      rw [inv_smul_smul] at h'
      exact not_cut_reachable_ends hT hab
        (h'.symm.trans (show (cut G T a b).Reachable b _ from B.inv_mem g.2).symm)
    have key : ∃ n f : V, (∃ k : G, s(k • a, k • b) = s(n, f)) ∧ T.Adj n f ∧
        (cut G T a b).Reachable b n ∧ s((N u).1, (N u).2) ≠ s(n, f) ∧
        (g : G) • z ∈ half T f n := by
      rcases Int.units_eq_one_or u' with rfl | rfl
      · refine ⟨((g : G) * t) • a, ((g : G) * t) • b, ⟨_, rfl⟩, hadj _ hab, ?_, ?_, ?_⟩
        · rw [mul_smul]
          exact hgb.trans (cut_reachable_smul hadj _ ht)
        · rcases Int.units_eq_one_or u with rfl | rfl <;> intro he
          · have hfix := fixes_of_edge_eq hinv hab
              (show s(((g : G) * t) • a, ((g : G) * t) • b) = s(a, b) by
                rw [← he]; simp [N, Sym2.eq_swap])
            refine not_cut_reachable_ends (G := G) hT hab ?_
            have h1 := hgb.trans (cut_reachable_smul hadj (g : G) ht)
            rw [← mul_smul, hfix.1] at h1
            exact h1.symm
          · have hmem : g ∈ C₂ := by
              have hfix := fixes_of_edge_eq hinv hab (g := t⁻¹ * (g : G) * t) (by
                have h := congrArg (Sym2.map (t⁻¹ • ·)) he.symm
                simpa [N, mul_smul] using h)
              exact (mem₂ g).2 ⟨by simp [A, mem_pieceStab, hfix.1],
                by simp [B, mem_pieceStab, hfix.2]⟩
            exact absurd (hg hmem) (by decide)
        · simpa [mul_smul] using smul_mem_half hadj (g : G) (by simpa [X] using hz)
      · refine ⟨(g : G) • b, (g : G) • a, ⟨g, Sym2.eq_swap⟩, hadj _ hab.symm, hgb, ?_, ?_⟩
        · rcases Int.units_eq_one_or u with rfl | rfl <;> intro he
          · have hfix := fixes_of_edge_eq hinv hab (g := (g : G))
              (by rw [Sym2.eq_swap, ← he]; simp [N, Sym2.eq_swap])
            have hmem : g ∈ C₁ := Subgroup.mem_subgroupOf.2
              ⟨by simp [A, mem_pieceStab, hfix.1], g.2⟩
            exact absurd (hg hmem) (by decide)
          · have hfix := fixes_of_edge_eq hinv hab (g := t⁻¹ * (g : G)) (by
              have h := congrArg (Sym2.map (t⁻¹ • ·)) he.symm
              simpa [N, mul_smul, Sym2.eq_swap] using h)
            refine hga ?_
            have h := congrArg (t • ·) hfix.1
            simp only [mul_smul, smul_inv_smul] at h
            rw [h]
            exact ht
        · exact smul_mem_half hadj _ (by simpa [X] using hz)
    obtain ⟨n, f, he, hnf, hbn, hne, hmem⟩ := key
    obtain ⟨h1, h2⟩ := nested hT (eN u) he (aN u) hnf ((rN u).symm.trans hbn) hne hmem
    exact ⟨h1, fun h => h2 ((rN u).symm.trans h)⟩
  have push : ∀ (u : ℤˣ) (z : V), z ∈ half T (N u).1 (N u).2 → (t ^ (u : ℤ)) • z ∈ X u := by
    intro u z hz
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa [X, N] using smul_mem_half hadj t (by simpa [N] using hz)
    · simpa [X, N, inv_smul_smul] using smul_mem_half hadj t⁻¹ hz
  have word : ∀ (l : List (ℤˣ × B)) (x : ℤˣ × B),
      List.IsChain (fun y z => y.2 ∈ HNNExtension.toSubgroup C₁ C₂ y.1 → y.1 = z.1) (x :: l) →
      ((x :: l).map fun y => t ^ (y.1 : ℤ) * (y.2 : G)).prod • b ∈ X x.1 := by
    intro l
    induction l with
    | nil =>
      intro x _
      simpa [mul_smul] using push x.1 _
        (mem_half_of_cut (eN x.1) ((rN x.1).symm.trans x.2.2) (self_mem_half _ _))
    | cons y l ih =>
      intro x hc
      rw [List.isChain_cons_cons] at hc
      rw [List.map_cons, List.prod_cons, mul_smul, mul_smul]
      exact push x.1 _ (enter x.1 y.1 x.2 hc.1 _ (ih y hc.2)).1
  have hinj : Function.Injective p := by
    refine (injective_iff_map_eq_one p).2 fun z hz => ?_
    obtain ⟨d⟩ : Nonempty (HNNExtension.NormalWord.TransversalPair B C₁ C₂) := inferInstance
    let w : HNNExtension.NormalWord d :=
      z • (HNNExtension.NormalWord.empty : HNNExtension.NormalWord d)
    have hw : w.toReducedWord.prod φ = z := by
      show w.prod φ = z
      rw [HNNExtension.NormalWord.prod_smul, HNNExtension.NormalWord.prod_empty, mul_one]
    have hpw : (w.head : G) * (w.toList.map fun y => t ^ (y.1 : ℤ) * (y.2 : G)).prod = 1 := by
      rw [← hz, ← hw]
      simp [HNNExtension.NormalWord.ReducedWord.prod, map_list_prod, Function.comp_def, hpof, hpt]
    rcases hl : w.toList with _ | ⟨x, l⟩
    · have hh : w.head = 1 := Subtype.ext (by simpa [hl] using hpw)
      rw [← hw]
      simp [HNNExtension.NormalWord.ReducedWord.prod, hl, hh]
    · exfalso
      have hm := word l x (hl ▸ w.chain)
      refine (enter x.1 x.1 w.head (fun _ => rfl) _ hm).2 ?_
      rw [← hl, smul_smul, hpw, one_smul]
  refine ⟨B, inferInstance, C₁, C₂, φ, (MulEquiv.ofBijective p ⟨hinj, hsurj⟩).symm, ?_⟩
  refine Subgroup.ext fun g => ⟨fun hg => ⟨⟨g, hg.2⟩, Subgroup.mem_subgroupOf.2 hg,
    (MulEquiv.eq_symm_apply _).2 (hpof ⟨g, hg.2⟩)⟩, ?_⟩
  rintro ⟨c, hc, hcg⟩
  obtain rfl : (c : G) = g := (hpof c).symm.trans ((MulEquiv.eq_symm_apply _).1 hcg)
  exact Subgroup.mem_subgroupOf.1 hc

end Cut

/-- A group acting on a tree without inversions, with an element that fixes no vertex, splits
nontrivially over the stabiliser of an edge. -/
theorem hasNontrivialSplitting (hT : T.IsTree) (hadj : PreservesAdj G T)
    (hinv : NoInversion G T) {g : G} (hg : ∀ x : V, g • x ≠ x) :
    ∃ a b : V, T.Adj a b ∧ CharacterVariety.HasNontrivialSplittingOver G
      (MulAction.stabilizer G a ⊓ MulAction.stabilizer G b) := by
  have := hT.1.nonempty
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, T.dist c (g • c) ≤ T.dist x (g • x) :=
    ⟨_, fun x => Function.argmin_le (fun x => T.dist x (g • x)) x⟩
  obtain ⟨p, hp, hlen⟩ := hT.1.exists_path_of_dist c (g • c)
  obtain ⟨d, hcd, q, rfl⟩ := SimpleGraph.Walk.not_nil_iff.1
    (SimpleGraph.Walk.not_nil_of_ne (p := p) (hg c).symm)
  rw [SimpleGraph.Walk.cons_isPath_iff] at hp
  -- the path does not fold back on the translated edge
  have hgd : g • d ∉ q.support := fun hmem => by
    classical
    have h1 := SimpleGraph.dist_le (q.takeUntil _ hmem)
    have h2 := q.length_takeUntil_le_length hmem
    have h3 := hc d
    simp only [SimpleGraph.Walk.length_cons] at hlen
    omega
  have hne : s(g • c, g • d) ≠ s(c, d) := fun he => (Sym2.eq_iff.1 he).elim
    (fun h => hg c h.1) (fun h => hinv g hcd h.1 h.2)
  have h1 : g • c ∈ half T d c := walk_mem_half q hp.2 (self_mem_half _ _)
  have h2 : d ∈ half T (g • c) (g • d) :=
    walk_mem_half q.reverse (by simpa using hgd) (self_mem_half _ _)
  have h1' : g • d ∈ half T d c :=
    half_step h1 (hadj g hcd) (by rwa [Sym2.eq_swap (a := d)])
  have h2' : c ∈ half T (g • c) (g • d) :=
    half_step h2 hcd.symm (by rw [Sym2.eq_swap]; exact hne.symm)
  have hA : g ∉ pieceStab hadj c d c :=
    not_cut_reachable_of_mem_half hT ⟨1, by simp⟩ hcd (self_mem_half _ _) h1
  have hB : g ∉ pieceStab hadj c d d :=
    not_cut_reachable_of_mem_half hT ⟨g, rfl⟩ (hadj g hcd) h2 (self_mem_half _ _)
  by_cases hswap : ∃ t : G, (cut G T c d).Reachable d (t • c)
  · exact ⟨c, d, hcd, Or.inr (isHNNExtension_of_pieces hT hadj hinv hcd hswap.choose_spec)⟩
  · exact ⟨c, d, hcd, Or.inl (isNontrivialAmalgam_of_pieces hT hadj hinv hcd ⟨g, hA⟩ ⟨g, hB⟩
      (not_exists.1 hswap))⟩

end Canon.TreeSplitting
