/-
The size of connected fat graphs which can be contracted.
-/
import Canon.Lemmas.Surface.FatGraph.BoundaryCycle
import Canon.Lemmas.Surface.FatGraph.EulerCount
import Canon.Lemmas.Surface.FatGraph.Faithful
import Canon.Lemmas.Surface.FatGraph.Moves
import Canon.Lemmas.Surface.FatGraph.PathEquiv
import Canon.Lemmas.Surface.FatGraph.UnitWords

/-!
# The size of a collapsible fat graph

A fat graph with connected thickening is connected.  A connected fat graph all of which is
contractible has at most twice as many darts as unmarked vertices; once blown up it has at most
twice as many darts as vertices, so its Euler characteristic is not negative.

* `Surface.FatGraph.exists_isWalk_of_preconnectedSpace`: connectedness.
* `Surface.FatGraph.IsPeripheralCircle.not_mem_τ`: no reduced path in a circle runs over an edge
  in both directions.
* `Surface.FatGraph.card_dart_blowUp_le_of_isContractible`: the bound.
-/

noncomputable section

open Set

namespace Surface

namespace FatGraph

variable {G : FatGraph} {u v : G.Dart} {l : List G.Dart}

/-! ### Connectedness -/

/-- In a fat graph with connected thickening any two vertices are joined by an edge path. -/
theorem exists_isWalk_of_preconnectedSpace [PreconnectedSpace G.Thickening] (a b : G.Dart) :
    ∃ l, G.IsWalk a l b := by
  let C : Set G.Dart := {x | ∃ l, G.IsWalk a l x}
  have hσ : ∀ x, G.σ x ∈ C ↔ x ∈ C := fun x =>
    ⟨fun ⟨l, hl⟩ => ⟨l, hl.congr_end (sameVertex_σ x).symm⟩,
      fun ⟨l, hl⟩ => ⟨l, hl.congr_end (sameVertex_σ x)⟩⟩
  have hτ : ∀ x, G.τ x ∈ C ↔ x ∈ C := by
    have h : ∀ x, x ∈ C → G.τ x ∈ C := fun x ⟨l, hl⟩ => ⟨_, hl.append (isWalk_singleton x)⟩
    exact fun x => ⟨fun hx => G.τ_τ x ▸ h _ hx, h x⟩
  have hp : ∀ p q, G.StripGlue p q → (p.1 ∈ C ↔ q.1 ∈ C) := by
    rintro _ _ (⟨d, t⟩ | ⟨d, y⟩)
    · exact (hτ d).symm
    · exact ((hσ _).trans (hτ d)).symm
  have ho : IsClopen (region (fun p => p.1 ∈ C) hp) := by
    refine ⟨⟨?_⟩, isOpen_region hp ((isOpen_discrete C).preimage continuous_fst)⟩
    exact isQuotientMap_quot_mk.isOpen_preimage.1 ((isOpen_discrete Cᶜ).preimage continuous_fst)
  have ha : Thickening.mk a 0 0 ∈ region (fun p => p.1 ∈ C) hp :=
    show a ∈ C from ⟨[], isWalk_refl a⟩
  exact ((isClopen_iff.1 ho).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨_, ha⟩)).symm.subset
    (mem_univ (Thickening.mk b 0 0))

/-- The dart of a dart of the blown up graph: circles shrink to their vertex. -/
def shrink (G : FatGraph) : G.blowUp.Dart → G.Dart
  | .inl d => d
  | .inr (d, true) => d
  | .inr (d, false) => G.σ d

theorem sameVertex_shrink {x y : G.blowUp.Dart} (h : G.blowUp.SameVertex x y) :
    G.SameVertex (G.shrink x) (G.shrink y) := by
  have hstep : ∀ x, G.SameVertex (G.shrink x) (G.shrink (G.blowUp.σ x)) := by
    rintro (d | ⟨d, b⟩)
    · by_cases hd : d ∈ G.marked
      · rw [blowUp_σ_inl_of_mem hd]
        exact SameVertex.refl G d
      · rw [blowUp_σ_inl_of_notMem hd]
        exact sameVertex_σ d
    · cases b
      · exact SameVertex.refl G (G.σ d.1)
      · change G.SameVertex d.1 (G.σ (G.σ⁻¹ d.1))
        simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
        exact SameVertex.refl G d.1
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact SameVertex.refl G _
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (hstep _)

/-- Connectedness of the blown up graph is connectedness of the graph. -/
theorem exists_isWalk_of_blowUp (h : ∀ a b, ∃ l, G.blowUp.IsWalk a l b) (a b : G.Dart) :
    ∃ l, G.IsWalk a l b := by
  obtain ⟨l, hl⟩ := h (.inl a) (.inl b)
  suffices ∀ (l : List G.blowUp.Dart) u v, G.blowUp.IsWalk u l v →
      ∃ m, G.IsWalk (G.shrink u) m (G.shrink v) from this l _ _ hl
  intro l
  induction l with
  | nil => exact fun u v h => ⟨[], sameVertex_shrink h⟩
  | cons x l ih =>
    intro u v h
    obtain ⟨m, hm⟩ := ih _ _ h.2
    have hu := sameVertex_shrink h.1
    rcases x with d | ⟨d, b⟩
    · exact ⟨d :: m, hu, hm⟩
    · refine ⟨m, hm.congr_start (hu.trans ?_)⟩
      cases b
      · exact (sameVertex_σ d.1).symm
      · exact sameVertex_σ d.1

/-! ### Paths -/

theorem IsWalk.sameVertex_head (h : G.IsWalk u l v) (hl : l ≠ []) : G.SameVertex u (l.head hl) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => exact h.1

/-- A closed path without backtracks contains one whose ends do not backtrack either. -/
theorem exists_cyclicallyReduced (hl : l ≠ []) (hw : G.IsWalk u l v) (huv : G.SameVertex u v)
    (hr : G.IsReduced l) :
    ∃ (w : G.Dart) (m : List G.Dart) (hm : m ≠ []), G.IsWalk w m w ∧ G.IsReduced m ∧
      m.head hm ≠ G.τ (m.getLast hm) ∧ ∀ x ∈ m, x ∈ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l u v with
  | _ n ih => ?_
  by_cases he : l.head hl = G.τ (l.getLast hl)
  swap
  · exact ⟨u, l, hl, hw.congr_end huv.symm, hr, he, fun _ hx => hx⟩
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have hl' : l' ≠ [] := by
    rintro rfl
    exact G.τ_ne a he.symm
  rw [List.head_cons, List.getLast_cons hl'] at he
  rw [← List.dropLast_append_getLast hl'] at hw hr
  set m := l'.dropLast
  set z := l'.getLast hl'
  obtain ⟨-, hw'⟩ := hw
  obtain ⟨w, hm, hz⟩ := isWalk_append.1 hw'
  have hm0 : m ≠ [] := by
    intro h0
    rw [h0, List.nil_append] at hr
    exact (List.isChain_cons_cons.1 hr).1 (by rw [he, G.τ_τ])
  have hr' : G.IsReduced m := (List.isChain_append.1 hr.tail).1
  have hclosed : G.SameVertex (G.τ a) w := by
    rw [he, G.τ_τ]
    exact hz.1.symm
  have hlt : m.length < n := by
    simp only [List.length_cons, List.length_dropLast, m] at hn ⊢
    omega
  obtain ⟨w', m', hm', h₁, h₂, h₃, h₄⟩ := ih m.length hlt hm0 hm hclosed hr' rfl
  exact ⟨w', m', hm', h₁, h₂, h₃, fun x hx =>
    List.mem_cons_of_mem a (List.mem_of_mem_dropLast (h₄ x hx))⟩

/-! ### Counting -/

instance instFiniteVertex (G : FatGraph) : Finite G.Vertex :=
  Quotient.finite _

theorem sameVertex_out (d : G.Dart) : G.SameVertex (G.tail d).out d :=
  tail_eq_iff.1 (Quotient.out_eq _)

/-- A connected graph in which every reduced path between vertices of `K` runs over `F` has, off
`F`, one edge for each vertex outside `K` at most. -/
theorem card_dart_le_of_forall_path (hconn : ∀ a b, ∃ l, G.IsWalk a l b) {K F : Set G.Dart}
    (hne : K.Nonempty) (hK : ∀ {a b}, G.SameVertex a b → a ∈ K → b ∈ K)
    (hFτ : ∀ d ∈ F, G.τ d ∈ F) (hFK : F ⊆ K)
    (hpath : ∀ u ∈ K, ∀ v ∈ K, ∀ l, l ≠ [] → G.IsWalk u l v → G.IsReduced l →
      ∃ e ∈ l, e ∈ F) :
    Nat.card G.Dart ≤ Nat.card F + 2 * Nat.card {w : G.Vertex // w.out ∉ K} := by
  classical
  obtain ⟨k₀, hk₀⟩ := hne
  let Q : G.Vertex → ℕ → Prop := fun w n =>
    ∃ k ∈ K, ∃ l, G.IsWalk w.out l k ∧ G.IsReduced l ∧ l.length = n
  have hex : ∀ w, ∃ n, Q w n := fun w => by
    obtain ⟨l, hl⟩ := hconn w.out k₀
    exact ⟨_, k₀, hk₀, _, hl.reduce, isReduced_reduce l, rfl⟩
  choose k hk P hP hPr hPn using fun w => Nat.find_spec (hex w)
  have hPK : ∀ w, ∀ x ∈ P w, x ∉ K := fun w x hx hxK => by
    obtain ⟨p, q, he⟩ := List.append_of_mem hx
    have h1 := hP w
    have h2 := hPr w
    rw [he] at h1 h2
    obtain ⟨z, hz, hz'⟩ := isWalk_append.1 h1
    have hmin := Nat.find_min' (hex w) (m := p.length)
      ⟨x, hxK, p, hz.congr_end hz'.1, (List.isChain_append.1 h2).1, rfl⟩
    rw [← hPn w, he] at hmin
    simp at hmin
  have hPF : ∀ w, ∀ x ∈ P w, x ∉ F := fun w x hx h => hPK w x hx (hFK h)
  have hPne : ∀ w : G.Vertex, w.out ∉ K → P w ≠ [] := fun w hw h0 => by
    have := hP w
    rw [h0] at this
    exact hw (hK this.symm (hk w))
  let f : {w : G.Vertex // w.out ∉ K} → G.Dart := fun w => (P w).head (hPne w w.2)
  let Φ : F ⊕ ({w : G.Vertex // w.out ∉ K} × Bool) → G.Dart :=
    Sum.elim Subtype.val fun p => bif p.2 then f p.1 else G.τ (f p.1)
  have hsurj : Function.Surjective Φ := by
    intro e
    by_contra hne'
    push Not at hne'
    have heF : e ∉ F := fun h => hne' (.inl ⟨e, h⟩) rfl
    set a := G.tail e
    set b := G.tail (G.τ e)
    have hhead : ∀ w x, x ∈ (P w).head? → ∃ h : w.out ∉ K, f ⟨w, h⟩ = x := fun w x hx => by
      obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 hx
      have hw : w.out ∉ K := fun h => by
        have h1 := hP w
        rw [hr] at h1
        exact hPK w x (hr ▸ List.mem_cons_self) (hK h1.1 h)
      exact ⟨hw, by simp [f, hr]⟩
    have hwalk : G.IsWalk (k a) (G.revWalk (P a) ++ e :: P b) (k b) :=
      ((hP a).congr_start (sameVertex_out e).symm).revWalk.append
        ⟨SameVertex.refl G e, (hP b).congr_start (sameVertex_out _).symm⟩
    have hred : G.IsReduced (G.revWalk (P a) ++ e :: P b) := by
      refine List.isChain_append.2 ⟨(hPr a).revWalk, List.isChain_cons.2 ⟨?_, hPr b⟩, ?_⟩
      · intro y hy h
        obtain ⟨hb, hf⟩ := hhead b y hy
        exact hne' (.inr (⟨b, hb⟩, false)) (by simp [Φ, hf, h, G.τ_τ])
      · intro x hx y hy h
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hy
        simp only [revWalk, List.getLast?_map, List.getLast?_reverse, Option.mem_map] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        rw [G.τ_τ] at h
        obtain ⟨ha, hf⟩ := hhead a z hz
        exact hne' (.inr (⟨a, ha⟩, true)) (by simp [Φ, hf, h])
    obtain ⟨x, hx, hxF⟩ := hpath _ (hk a) _ (hk b) _ (by simp) hwalk hred
    simp only [revWalk, List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons] at hx
    rcases hx with ⟨z, hz, rfl⟩ | rfl | hx
    · exact hPF a z hz (G.τ_τ z ▸ hFτ _ hxF)
    · exact heF hxF
    · exact hPF b x hx hxF
  refine (Nat.card_le_card_of_surjective Φ hsurj).trans ?_
  simp [mul_comm]

/-- A connected graph without reduced paths between marked vertices, if it has one. -/
theorem card_dart_le_of_marked (hconn : ∀ a b, ∃ l, G.IsWalk a l b) (hm : G.marked.Nonempty)
    (h : ∀ u ∈ G.marked, ∀ v ∈ G.marked, ∀ l, l ≠ [] → G.IsWalk u l v → ¬ G.IsReduced l) :
    Nat.card G.Dart ≤ 2 * Nat.card {w : G.Vertex // w.out ∉ G.marked} := by
  have := card_dart_le_of_forall_path hconn hm (F := ∅) (fun hab => hab.mem_marked.1)
    (fun d hd => hd.elim) (empty_subset _) fun u hu v hv l hl hw hr => (h u hu v hv l hl hw hr).elim
  simpa using this

/-- A connected graph without marked vertices and without closed reduced paths. -/
theorem card_dart_le_of_forest (hconn : ∀ a b, ∃ l, G.IsWalk a l b) (hm : G.marked = ∅)
    (h : ∀ u v l, l ≠ [] → G.IsWalk u l v → G.SameVertex u v → ¬ G.IsReduced l) :
    Nat.card G.Dart ≤ 2 * Nat.card {w : G.Vertex // w.out ∉ G.marked} := by
  rcases isEmpty_or_nonempty G.Dart with _ | ⟨⟨r⟩⟩
  · simp
  · have := card_dart_le_of_forall_path hconn (K := {x | G.SameVertex r x}) (F := ∅)
      ⟨r, SameVertex.refl G r⟩ (fun hab (ha : G.SameVertex r _) => ha.trans hab)
      (fun d hd => hd.elim) (empty_subset _) fun u (hu : G.SameVertex r u) v hv l hl hw hr =>
        (h u v l hl hw (hu.symm.trans hv) hr).elim
    have hle : Nat.card {w : G.Vertex // w.out ∉ {x | G.SameVertex r x}} ≤
        Nat.card {w : G.Vertex // w.out ∉ G.marked} :=
      Nat.card_le_card_of_injective (fun w => ⟨w.1, by simp [hm]⟩)
        fun w w' e => Subtype.ext (Subtype.ext_iff.1 e :)
    simp only [Nat.card_of_isEmpty, zero_add] at this
    exact this.trans (Nat.mul_le_mul_left 2 hle)

/-! ### Peripheral circles -/

variable {C : Set G.Dart}

/-- A reduced path inside a peripheral circle does not run over an edge in both directions. -/
theorem IsPeripheralCircle.not_mem_τ (hC : G.IsPeripheralCircle C) (hw : G.IsWalk u l v)
    (hr : G.IsReduced l) (hl : ∀ x ∈ l, x ∈ C) {e : G.Dart} (he : e ∈ l) : G.τ e ∉ l := by
  obtain ⟨c, hmem, -, hinj⟩ := hC
  let Fwd : G.Dart → Prop := fun x => ∃ n : ℕ, x = G.next^[n] c
  have hnext : ∀ {a b}, Fwd a → Fwd b → G.SameVertex (G.τ a) b → b = G.next a := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩ h
    have h' := (sameVertex_τ_next (G.next^[m] c)).symm.trans h
    rw [← Function.iterate_succ_apply' G.next m c] at h' ⊢
    exact hinj n (m + 1) h'.symm
  -- the direction is constant along the path
  have hstep : ∀ {a b}, a ∈ C → b ∈ C → G.SameVertex (G.τ a) b → b ≠ G.τ a →
      (Fwd a ↔ Fwd b) := by
    intro a b ha hb hab hne
    constructor
    · intro hfa
      obtain ⟨n, h | h⟩ := (hmem b).1 hb
      · exact ⟨n, h⟩
      · obtain ⟨m, rfl⟩ := hfa
        have h' := ((sameVertex_τ_next (G.next^[m] c)).symm.trans hab).trans
          (h ▸ sameVertex_τ_next (G.next^[n] c) : G.SameVertex b (G.next (G.next^[n] c)))
        rw [← Function.iterate_succ_apply' G.next m c,
          ← Function.iterate_succ_apply' G.next n c] at h'
        have h'' := hinj _ _ h'
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h''
        exact absurd (h.trans (congrArg G.τ (next_injective G h'').symm)) hne
    · intro hfb
      obtain ⟨n, h | h⟩ := (hmem a).1 ha
      · exact ⟨n, h⟩
      · obtain ⟨m, rfl⟩ := hfb
        rw [h, G.τ_τ] at hab hne
        exact absurd (hinj _ _ hab).symm hne
  have hconst : ∀ (l : List G.Dart) u, G.IsWalk u l v → G.IsReduced l → (∀ x ∈ l, x ∈ C) →
      ∀ x ∈ l, ∀ y ∈ l, Fwd x → Fwd y := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro u hw hr hl
      have hrest := ih _ hw.2 hr.tail fun x hx => hl x (List.mem_cons_of_mem a hx)
      have hiff : ∀ x ∈ l, Fwd a ↔ Fwd x := by
        intro x hx
        obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hx)
        refine (hstep (hl a List.mem_cons_self) (hl b (by simp)) hw.2.1
          (List.isChain_cons_cons.1 hr).1).trans ⟨hrest b List.mem_cons_self x hx,
            hrest x hx b List.mem_cons_self⟩
      intro x hx y hy hfx
      rcases List.mem_cons.1 hx with hxa | hx' <;> rcases List.mem_cons.1 hy with hya | hy'
      · rwa [hya, ← hxa]
      · exact (hiff y hy').1 (hxa ▸ hfx)
      · exact hya ▸ (hiff x hx').2 hfx
      · exact hrest x hx' y hy' hfx
  intro hτe
  have hfwd : ∀ x ∈ l, Fwd x := by
    obtain ⟨n, h | h⟩ := (hmem e).1 (hl e he)
    · exact fun x hx => hconst l u hw hr hl e he x hx ⟨n, h⟩
    · exact fun x hx => hconst l u hw hr hl _ hτe x hx ⟨n, by rw [h, G.τ_τ]⟩
  -- both darts are last
  have hlast : ∀ x ∈ l, G.τ x ∈ l → ∀ hl' : l ≠ [], l.getLast hl' = x := by
    intro x hx hτx hl'
    obtain ⟨p, q, hpq⟩ := List.append_of_mem hx
    cases q with
    | nil => simp [hpq]
    | cons b q =>
      exfalso
      have hw' := hw
      have hr' := hr
      rw [hpq] at hw' hr'
      obtain ⟨z, -, hz⟩ := isWalk_append.1 hw'
      have hb : b ∈ l := hpq ▸ by simp
      refine (List.isChain_cons_cons.1 (List.isChain_append.1 hr').2.1).1 ?_
      rw [hnext (hfwd x hx) (hfwd b hb) hz.2.1,
        hnext (hfwd x hx) (hfwd _ hτx) (SameVertex.refl G _)]
  have hne : l ≠ [] := List.ne_nil_of_mem he
  exact G.τ_ne e ((hlast _ hτe (by rwa [G.τ_τ]) hne).symm.trans (hlast e he hτe hne))

/-! ### The bounds -/

/-- All of a connected graph can be contracted: at most two darts for each unmarked vertex. -/
theorem card_dart_le_of_isContractible (hconn : ∀ a b, ∃ l, G.IsWalk a l b)
    (hG : G.IsContractible univ) :
    Nat.card G.Dart ≤ 2 * Nat.card {w : G.Vertex // w.out ∉ G.marked} := by
  rcases G.marked.eq_empty_or_nonempty with hm | hm
  · exact card_dart_le_of_forest hconn hm fun u v l hl hw huv hr =>
      (hG.2 u v l hl (fun e _ => mem_univ e) hw hr).1 huv
  · exact card_dart_le_of_marked hconn hm fun u hu v hv l hl hw hr =>
      (hG.2 u v l hl (fun e _ => mem_univ e) hw hr).2 ⟨hu, hv⟩

/-! ### Blowing up -/

/-- Two darts for each unmarked vertex at most give a blown up graph with at most two darts for
each vertex. -/
theorem card_dart_blowUp_le (h : Nat.card G.Dart ≤
      2 * Nat.card {w : G.Vertex // w.out ∉ G.marked}) :
    Nat.card G.blowUp.Dart ≤ 2 * Nat.card G.blowUp.Vertex := by
  classical
  have hmem : ∀ d, d ∈ G.marked ↔ (G.tail d).out ∈ G.marked := fun d =>
    (sameVertex_out d).mem_marked.symm
  let key : G.blowUp.Dart → G.marked ⊕ {w : G.Vertex // w.out ∉ G.marked} := fun
    | .inl d => if h : d ∈ G.marked then .inl ⟨d, h⟩
        else .inr ⟨G.tail d, fun h' => h ((hmem d).2 h')⟩
    | .inr (d, true) => .inl d
    | .inr (d, false) => .inl ⟨G.σ d.1, (G.σ_mem_marked _).2 d.2⟩
  have hσ : ∀ x, key (G.blowUp.σ x) = key x := by
    rintro (d | ⟨d, b⟩)
    · by_cases hd : d ∈ G.marked
      · rw [blowUp_σ_inl_of_mem hd]
        simp [key, hd]
      · have hd' : G.σ d ∉ G.marked := fun h' => hd ((G.σ_mem_marked d).1 h')
        rw [blowUp_σ_inl_of_notMem hd]
        simp [key, hd, hd', tail_σ]
    · cases b
      · show key (.inl (G.σ d.1)) = key (.inr (d, false))
        simp [key, G.σ_mem_marked, d.2]
      · show key (.inr (⟨G.σ⁻¹ d.1, _⟩, false)) = key (.inr (d, true))
        simp [key]
  have hkey : ∀ x y, G.blowUp.SameVertex x y → key x = key y := by
    intro x y hxy
    obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
  let key' : G.blowUp.Vertex → G.marked ⊕ {w : G.Vertex // w.out ∉ G.marked} :=
    Quotient.lift key hkey
  have hsurj : Function.Surjective key' := by
    rintro (⟨d, hd⟩ | ⟨z, hz⟩)
    · exact ⟨G.blowUp.tail (.inl d), show key (.inl d) = _ by simp [key, hd]⟩
    · exact ⟨G.blowUp.tail (.inl z.out), show key (.inl z.out) = _ by
        simp [key, hz, tail, Quotient.out_eq]⟩
  have hV := Nat.card_le_card_of_surjective key' hsurj
  rw [Nat.card_sum] at hV
  have hD : Nat.card G.blowUp.Dart = Nat.card G.Dart + Nat.card G.marked * 2 := by
    show Nat.card (G.Dart ⊕ ({d // d ∈ G.marked} × Bool)) = _
    simp
  omega

/-- A connected contractible graph has, blown up, at most two darts for each vertex. -/
theorem card_dart_blowUp_le_of_isContractible (hconn : ∀ a b, ∃ l, G.IsWalk a l b)
    (hG : G.IsContractible univ) : Nat.card G.blowUp.Dart ≤ 2 * Nat.card G.blowUp.Vertex :=
  card_dart_blowUp_le (card_dart_le_of_isContractible hconn hG)

end FatGraph

end Surface

end
