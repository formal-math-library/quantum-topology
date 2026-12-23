/-
The edges which an absorption of an unmarked vertex of valence one or two takes with it.
-/
import Canon.Lemmas.Surface.FatGraph.Contract.Insert
import Canon.Lemmas.Surface.FatGraph.CycleClass
import Canon.Lemmas.Surface.FatGraph.CollapsibleCount
import Canon.Lemmas.Surface.FatGraph.Growth
import Canon.Lemmas.Surface.FatGraph.Moves

/-!
# Absorbing a vertex of valence at most two

When the dart `a` at such a vertex is absorbed, a dart `x` reaching the vertex gets the detour
along `a`.  The absorbed edges are those of which the detours are mapped, in finitely many steps,
into the edge of `a`.  They form a forest, and the widths show that the detours cost no growth.

* `Surface.FatGraph.eq_univ_of_connectedSpace_blowUp`: a connected surface has a connected graph.
* `Surface.FatGraph.Represents.isContractible_absorbed`: the absorbed edges form a forest.
* `Surface.FatGraph.FatMap.exists_absorbing`: the end to absorb, by the widths.
* `Surface.FatGraph.FatMap.sum_insertWord_le`: the detours cost no growth.
-/

noncomputable section

open scoped Classical

namespace Surface

namespace FatGraph

variable {G : FatGraph}

/-- If the surface is connected, darts closed under rotation and reversal are all darts. -/
theorem eq_univ_of_connectedSpace_blowUp {S : Type} [TopologicalSpace S] [ConnectedSpace S]
    (θ : G.blowUp.Thickening ≃ₜ S) {P : Set G.Dart} (hP : P.Nonempty)
    (hσ : ∀ d ∈ P, G.σ d ∈ P) (hτ : ∀ d ∈ P, G.τ d ∈ P) : P = Set.univ := by
  have : ConnectedSpace G.blowUp.Thickening := θ.symm.surjective.connectedSpace θ.symm.continuous
  have hclosed : ∀ {x y}, G.SameVertex x y → x ∈ P → y ∈ P := fun {x y} h hx => by
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => exact hx
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ _ ih
  obtain ⟨p, hp⟩ := hP
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨l, hl⟩ := exists_isWalk_of_blowUp exists_isWalk_of_preconnectedSpace p q
  clear this
  induction l generalizing p with
  | nil => exact hclosed hl hp
  | cons x l ih => exact ih _ (hτ x (hclosed hl.1 hp)) hl.2

/-! ### Detours -/

/-- Potentials of the vertices telescope along an edge path. -/
theorem IsWalk.sum_sub {π : G.Dart → ℝ} (hπ : ∀ x y, G.SameVertex x y → π x = π y) :
    ∀ {u v : G.Dart} {l : List G.Dart}, G.IsWalk u l v →
      (l.map fun x => π x - π (G.τ x)).sum = π u - π v
  | u, v, [], h => by simp [hπ u v h]
  | u, v, x :: l, h => by
    rw [List.map_cons, List.sum_cons, IsWalk.sum_sub hπ h.2, hπ u x h.1]
    ring

namespace FatMap

variable (g : FatMap G G) (a : G.Dart)

/-- The darts whose detours come down to the edge of `a` in the given number of steps. -/
def absorbedBy : ℕ → Set G.Dart
  | 0 => {x | x = a ∨ x = G.τ a}
  | n + 1 => absorbedBy n ∪ {x | ∀ e ∈ g.toWalkMap.wordImage (G.insertWord a x), e ∈ absorbedBy n}

/-- The absorbed darts. -/
def absorbed : Set G.Dart :=
  ⋃ n, g.absorbedBy a n

theorem absorbedBy_mono {m n : ℕ} (h : m ≤ n) : g.absorbedBy a m ⊆ g.absorbedBy a n := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans Set.subset_union_left

theorem absorbedBy_τ : ∀ {n : ℕ} {x : G.Dart}, x ∈ g.absorbedBy a n → G.τ x ∈ g.absorbedBy a n
  | 0, x, h => h.symm.imp (fun h => by rw [h, G.τ_τ]) fun h => by rw [h]
  | n + 1, x, h => h.imp absorbedBy_τ fun h e he => by
    rw [insertWord_τ, WalkMap.wordImage_revWalk, revWalk, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact absorbedBy_τ (h e' (List.mem_reverse.1 he'))

theorem mem_absorbed_self : a ∈ g.absorbed a :=
  Set.mem_iUnion.2 ⟨0, Or.inl rfl⟩

theorem isSubgraph_absorbed : G.IsSubgraph (g.absorbed a) := fun x hx => by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2 ⟨n, g.absorbedBy_τ a hn⟩

/-- Finitely many absorbed darts are absorbed in a common number of steps. -/
theorem exists_absorbedBy : ∀ {l : List G.Dart}, (∀ x ∈ l, x ∈ g.absorbed a) →
    ∃ n, ∀ x ∈ l, x ∈ g.absorbedBy a n
  | [], _ => ⟨0, by simp⟩
  | x :: l, h => by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 (h x (List.mem_cons_self ..))
    obtain ⟨n, hn⟩ := exists_absorbedBy fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨max m n, List.forall_mem_cons.2 ⟨g.absorbedBy_mono a (le_max_left m n) hm,
      fun y hy => g.absorbedBy_mono a (le_max_right m n) (hn y hy)⟩⟩

/-- A dart which is not absorbed has a detour leaving the absorbed darts. -/
theorem exists_mem_insertWord_notMem {x : G.Dart} (hx : x ∉ g.absorbed a) :
    ∃ e ∈ g.toWalkMap.wordImage (G.insertWord a x), e ∉ g.absorbed a := by
  by_contra! h
  obtain ⟨n, hn⟩ := g.exists_absorbedBy a h
  exact hx (Set.mem_iUnion.2 ⟨n + 1, Or.inr hn⟩)

/-- The detours of absorbed darts off the edge stay among the absorbed darts. -/
theorem insertWord_mem_absorbedBy : ∀ {n : ℕ} {x : G.Dart}, x ∈ g.absorbedBy a (n + 1) →
    x ≠ a → x ≠ G.τ a → ∀ e ∈ g.toWalkMap.wordImage (G.insertWord a x), e ∈ g.absorbedBy a n
  | 0, _, h, h1, h2 => h.elim (fun h => (h.elim h1 h2).elim) id
  | n + 1, _, h, h1, h2 => h.elim
      (fun h e he => g.absorbedBy_mono a n.le_succ (insertWord_mem_absorbedBy h h1 h2 e he)) id

/-- The same, for all steps at once. -/
theorem insertWord_mem_absorbed {x : G.Dart} (hx : x ∈ g.absorbed a) (h1 : x ≠ a) (h2 : x ≠ G.τ a) :
    ∀ e ∈ g.toWalkMap.wordImage (G.insertWord a x), e ∈ g.absorbed a := fun e he => by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
  exact Set.mem_iUnion.2
    ⟨n, g.insertWord_mem_absorbedBy a (g.absorbedBy_mono a n.le_succ hn) h1 h2 e he⟩

end FatMap

/-! ### The absorbed edges form a forest -/

/-- A subgraph on which every closed path, or path between marked vertices, is balanced and
closed is a forest with at most one marked vertex in each tree. -/
theorem isContractible_of_isBalanced {A : Set G.Dart} (hA : G.IsSubgraph A)
    (h : ∀ (u v : G.Dart) (l : List G.Dart), (∀ e ∈ l, e ∈ A) → G.IsWalk u l v →
      (G.SameVertex u v ∨ (u ∈ G.marked ∧ v ∈ G.marked)) →
        G.SameVertex u v ∧ G.IsBalanced l) : G.IsContractible A := by
  suffices ∀ (n : ℕ) (u v : G.Dart) (l : List G.Dart), l.length = n → l ≠ [] →
      (∀ e ∈ l, e ∈ A) → G.IsWalk u l v → G.IsReduced l → ¬ G.SameVertex u v by
    refine ⟨hA, fun u v l hne hlA hw hr => ?_⟩
    have hnot := this _ u v l rfl hne hlA hw hr
    exact ⟨hnot, fun hm => hnot (h u v l hlA hw (Or.inr hm)).1⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro u v l rfl hne hlA hw hr huv
    -- no vertex is passed twice
    have htail : ∀ (p m q : List G.Dart) (x y : G.Dart), l = p ++ x :: (m ++ y :: q) →
        ¬ G.SameVertex x y := by
      intro p m q x y hl hxy
      subst hl
      obtain ⟨w, -, hw2⟩ := isWalk_append.1 hw
      obtain ⟨w', hm, hrest⟩ := isWalk_append.1 hw2.2
      have hsub : G.IsWalk x (x :: m) y :=
        ⟨SameVertex.refl G x, hm.congr_end hrest.1⟩
      exact ih (x :: m).length (by simp; omega) x y (x :: m) rfl (List.cons_ne_nil _ _)
        (fun e he => hlA e (by simp at he ⊢; tauto)) hsub
        (List.IsChain.left_of_append (l₂ := y :: q) (List.IsChain.right_of_append hr)) hxy
    obtain ⟨-, hbal⟩ := h u v l hlA hw (Or.inl huv)
    obtain ⟨x, m, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hback : G.τ x ∈ x :: m := by
      have := hbal x
      rw [List.count_cons_self] at this
      exact List.count_pos_iff.1 (by omega)
    rcases List.mem_cons.1 hback with h' | h'
    · exact G.τ_ne x h'
    · obtain ⟨p, q, rfl⟩ := List.append_of_mem h'
      cases p with
      | nil => exact (List.isChain_cons_cons.1 hr).1 rfl
      | cons y p =>
        exact htail [x] p q y (G.τ x) rfl ((hw.2.1).symm)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) 1 S]
  {o : Manifold.Orientation (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) S}
  {f : HomeoMod o (∅ : Set S)}

/-- **The absorbed edges form a forest.**  The vertex of `a` is unmarked, of valence at most two,
and the other end of `a` is another vertex. -/
theorem Represents.isContractible_absorbed {g : FatMap G G} (hg : Represents g f) {a : G.Dart}
    (ha : a ∉ G.marked) (hloop : ¬ G.SameVertex a (G.τ a)) :
    G.IsContractible (g.absorbed a) := by
  refine isContractible_of_isBalanced (g.isSubgraph_absorbed a) fun u v l hlA hw hends => ?_
  obtain ⟨n, hn⟩ := g.exists_absorbedBy a hlA
  suffices ∀ (n : ℕ) (u v : G.Dart) (l : List G.Dart),
      (∀ x, x ∉ g.absorbedBy a n → l.count x = l.count (G.τ x)) → G.IsWalk u l v →
      (G.SameVertex u v ∨ (u ∈ G.marked ∧ v ∈ G.marked)) → G.SameVertex u v ∧ G.IsBalanced l by
    refine this n u v l (fun x hx => ?_) hw hends
    rw [List.count_eq_zero.2 fun h => hx (hn x h), List.count_eq_zero.2 fun h => hx ?_]
    simpa [G.τ_τ] using g.absorbedBy_τ a (hn _ h)
  clear hn hw hends hlA u v l n
  intro n u v l hsupp hw hends
  -- potentials agree at the two ends
  have hπ : ∀ c : ℝ,
      (fun x => if G.SameVertex a x then c else 0) u =
        (fun x => if G.SameVertex a x then c else 0) v := fun c => by
    rcases hends with h | ⟨hu, hv⟩
    · simp only [show G.SameVertex a u ↔ G.SameVertex a v from
        ⟨fun k => k.trans h, fun k => k.trans h.symm⟩]
    · simp only [if_neg fun k : G.SameVertex a u => ha (k.mem_marked.2 hu),
        if_neg fun k : G.SameVertex a v => ha (k.mem_marked.2 hv)]
  have hpot : ∀ c : ℝ, (l.map fun x => (if G.SameVertex a x then c else 0) -
      (if G.SameVertex a (G.τ x) then c else 0)).sum = 0 := fun c => by
    rw [hw.sum_sub (π := fun x => if G.SameVertex a x then c else 0) (fun x y h => by
      simp only [show G.SameVertex a x ↔ G.SameVertex a y from
        ⟨fun k => k.trans h, fun k => k.trans h.symm⟩])]
    exact sub_eq_zero.2 (hπ c)
  have haa : G.SameVertex a a := SameVertex.refl G a
  induction n generalizing u v l with
  | zero =>
    have hbal : G.IsBalanced l := fun e => by
      by_cases he : e ∈ g.absorbedBy a 0
      · have key : l.count a = l.count (G.τ a) := by
          have h0 : (l.map fun x => ((if G.SameVertex a x then (1 : ℝ) else 0) -
              (if G.SameVertex a (G.τ x) then (1 : ℝ) else 0)) -
              ((if x = a then (1 : ℝ) else 0) - if x = G.τ a then 1 else 0)).sum = 0 := by
            refine sum_map_eq_zero (fun d => ?_) fun d => ?_
            · have e1 : G.τ d = a ↔ d = G.τ a :=
                ⟨fun h => by rw [← h, G.τ_τ], fun h => by rw [h, G.τ_τ]⟩
              have e2 : G.τ d = G.τ a ↔ d = a :=
                (Function.Involutive.injective G.τ_τ).eq_iff
              simp only [G.τ_τ, e1, e2]
              ring
            · by_cases hd : d = a ∨ d = G.τ a
              · right
                rcases hd with rfl | rfl
                · simp [haa, hloop, (G.τ_ne d).symm]
                · simp [haa, hloop, G.τ_ne a, G.τ_τ]
              · exact Or.inl (hsupp d hd)
          have h1 : ∀ m : List G.Dart,
              (m.map fun x => ((if G.SameVertex a x then (1 : ℝ) else 0) -
                (if G.SameVertex a (G.τ x) then (1 : ℝ) else 0)) -
                ((if x = a then (1 : ℝ) else 0) - if x = G.τ a then 1 else 0)).sum =
              (m.map fun x => (if G.SameVertex a x then (1 : ℝ) else 0) -
                (if G.SameVertex a (G.τ x) then (1 : ℝ) else 0)).sum -
              ((m.count a : ℝ) - m.count (G.τ a)) := by
            intro m
            induction m with
            | nil => simp
            | cons x m ih =>
              simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
              split_ifs <;> push_cast <;> ring
          rw [h1, hpot 1] at h0
          exact_mod_cast (by linarith : (l.count a : ℝ) = l.count (G.τ a))
        rcases he with rfl | rfl
        · exact key
        · rw [G.τ_τ]
          exact key.symm
      · exact hsupp e he
    refine ⟨?_, hbal⟩
    by_contra huv
    have h0 := hw.sum_sub (π := fun x => if G.SameVertex u x then (1 : ℝ) else 0) fun x y h => by
      simp only [show G.SameVertex u x ↔ G.SameVertex u y from
        ⟨fun k => k.trans h, fun k => k.trans h.symm⟩]
    rw [hbal.sum_eq_zero fun d => by rw [G.τ_τ]; ring, if_neg huv,
      if_pos (SameVertex.refl G u)] at h0
    norm_num at h0
  | succ n ih =>
    have hsupp' : ∀ e, e ∉ g.absorbedBy a n →
        (g.toWalkMap.wordImage l).count e = (g.toWalkMap.wordImage l).count (G.τ e) := by
      intro e he
      let w : List G.Dart → ℝ := fun m => (m.count e : ℝ) - m.count (G.τ e)
      let κ : G.Dart → ℝ := fun x => w (g.word x)
      have hcount : ∀ m : List G.Dart, w (G.revWalk m) = -w m := fun m => by
        simp only [w]
        have h1 := count_revWalk G m (G.τ e)
        have h2 := count_revWalk G m e
        rw [G.τ_τ] at h1
        rw [h1, h2]
        ring
      have hκ : ∀ x, κ (G.τ x) = -κ x := fun x => by simp only [κ, g.word_τ, hcount]
      have himg : ∀ m : List G.Dart, w (g.toWalkMap.wordImage m) = (m.map κ).sum := by
        intro m
        induction m with
        | nil => simp [w]
        | cons x m ih =>
          rw [List.map_cons, List.sum_cons, ← ih]
          simp only [w, κ, WalkMap.wordImage_cons, List.count_append, Nat.cast_add]
          ring
      have h0 : (l.map fun x => κ x + ((if G.SameVertex a x then -κ a else 0) -
          (if G.SameVertex a (G.τ x) then -κ a else 0))).sum = 0 := by
        refine sum_map_eq_zero (fun d => by rw [hκ, G.τ_τ]; ring) fun d => ?_
        by_cases hd : d ∈ g.absorbedBy a (n + 1)
        · refine Or.inr ?_
          by_cases h1 : d = a
          · subst h1
            simp [haa, hloop]
          by_cases h2 : d = G.τ a
          · subst h2
            simp [hloop, G.τ_τ, haa, hκ]
          have hzero : w (g.toWalkMap.wordImage (G.insertWord a d)) = 0 := by
            simp only [w]
            rw [List.count_eq_zero.2 fun h => he (g.insertWord_mem_absorbedBy a hd h1 h2 e h),
              List.count_eq_zero.2 fun h => he (by
                simpa [G.τ_τ] using
                  g.absorbedBy_τ a (g.insertWord_mem_absorbedBy a hd h1 h2 _ h))]
            simp
          rw [himg] at hzero
          have h3 : G.τ d ≠ a := fun h => h2 (by rw [← h, G.τ_τ])
          refine Eq.trans ?_ hzero
          simp only [insertWord, insertPre]
          split_ifs <;> (simp [hκ]; try abel)
        · exact Or.inl (hsupp d hd)
      have hsplit : ∀ (m : List G.Dart) (μ : G.Dart → ℝ),
          (m.map fun x => κ x + μ x).sum = (m.map κ).sum + (m.map μ).sum := by
        intro m μ
        induction m with
        | nil => simp
        | cons x m ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hsplit, hpot, add_zero, ← himg] at h0
      exact_mod_cast sub_eq_zero.1 h0
    have hends' : G.SameVertex (g.base u) (g.base v) ∨
        (g.base u ∈ G.marked ∧ g.base v ∈ G.marked) :=
      hends.imp g.toWalkMap.sameVertex_base fun h =>
        ⟨g.base_mem_marked u h.1, g.base_mem_marked v h.2⟩
    have hπ' : ∀ c : ℝ, (if G.SameVertex a (g.base u) then c else 0) =
        if G.SameVertex a (g.base v) then c else 0 := fun c => by
      rcases hends' with h | ⟨hu, hv⟩
      · simp only [show G.SameVertex a (g.base u) ↔ G.SameVertex a (g.base v) from
          ⟨fun k => k.trans h, fun k => k.trans h.symm⟩]
      · rw [if_neg fun k : G.SameVertex a (g.base u) => ha (k.mem_marked.2 hu),
          if_neg fun k : G.SameVertex a (g.base v) => ha (k.mem_marked.2 hv)]
    have hw' := g.toWalkMap.isWalk_wordImage hw
    obtain ⟨hsame, hbal⟩ := ih (g.base u) (g.base v) _ hsupp' hw' hends' hπ' fun c => by
      rw [hw'.sum_sub (π := fun x => if G.SameVertex a x then c else 0) (fun x y h => by
        simp only [show G.SameVertex a x ↔ G.SameVertex a y from
          ⟨fun k => k.trans h, fun k => k.trans h.symm⟩])]
      exact sub_eq_zero.2 (hπ' c)
    have huv : G.SameVertex u v := hends.elim id fun h => g.marked_injective u h.1 v h.2 hsame
    exact ⟨huv, hg.isBalanced_of_wordImage (hw.congr_end huv.symm) hbal⟩

/-! ### Widths -/

namespace FatMap

/-- At a vertex of valence at most two some dart is, by widths of arbitrarily good factor, at
least as wide as the other one. -/
theorem exists_absorbing (g : FatMap G G) {d : G.Dart} (hd : G.σ (G.σ d) = d) :
    ∃ a, G.SameVertex d a ∧ ∀ r, g.growth < r → ∃ w, G.IsLength w ∧
      (∀ e, ∑ x, w x * g.matrix x e ≤ r * w e) ∧ ∀ x, G.SameVertex a x → w x ≤ w a := by
  have hv : ∀ x, G.SameVertex d x → x = d ∨ x = G.σ d := by
    intro x hx
    obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
    clear hx
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl hd
  by_contra h
  push Not at h
  obtain ⟨r₁, hr₁, h1⟩ := h d (SameVertex.refl G d)
  obtain ⟨r₂, hr₂, h2⟩ := h (G.σ d) (sameVertex_σ d)
  obtain ⟨w, hw, hle⟩ := exists_superWidths (lt_min hr₁ hr₂)
  obtain ⟨x, hx, hx'⟩ := h1 w hw fun e =>
    (hle e).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hw.1 e).le)
  obtain ⟨y, hy, hy'⟩ := h2 w hw fun e =>
    (hle e).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hw.1 e).le)
  rcases hv x hx with rfl | rfl
  · exact _root_.lt_irrefl _ hx'
  rcases hv y ((sameVertex_σ d).trans hy) with rfl | rfl
  · exact _root_.lt_irrefl _ (hx'.trans hy')
  · exact _root_.lt_irrefl _ hy'

/-- The detours cost no more than the darts absorbed: the widths of the darts off the edge of `a`,
weighted by the images of their detours, are within those of all darts. -/
theorem sum_insertWord_le (g : FatMap G G) {a : G.Dart} {w : G.Dart → ℝ} (hw : G.IsLength w)
    (htwo : ∀ x, G.SameVertex a x → x = a ∨ x = G.σ a)
    (hwide : ∀ x, G.SameVertex a x → w x ≤ w a) (e : G.Dart) :
    ∑ x ∈ Finset.univ.filter (fun x => x ≠ a ∧ x ≠ G.τ a),
        w x * ((g.toWalkMap.wordImage (G.insertWord a x)).count e : ℝ) ≤
      ∑ x, w x * g.matrix x e := by
  set F := Finset.univ.filter (fun x : G.Dart => x ≠ a ∧ x ≠ G.τ a) with hF
  set P : G.Dart → ℝ := fun x => if G.SameVertex a x ∧ x ≠ a then 1 else 0 with hP
  have hcount : ∀ x ∈ F, ((g.toWalkMap.wordImage (G.insertWord a x)).count e : ℝ) =
      g.matrix x e + P x * g.matrix (G.τ a) e + P (G.τ x) * g.matrix a e := fun x hx => by
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h3 : G.τ x ≠ a := fun h => hx.2 (by rw [← h, G.τ_τ])
    simp only [insertWord, insertPre, hP, hx.1, h3, ne_eq, not_false_eq_true, and_true]
    split_ifs <;> simp [FatMap.matrix, revWalk, WalkMap.wordImage, G.τ_τ] <;> ring
  have hbound : ∀ s : Finset G.Dart, ∑ x ∈ s, w x * P x ≤ w a := by
    intro s
    have hterm : ∀ x, w x * P x ≤ if x = G.σ a then w a else 0 := fun x => by
      simp only [hP]
      split_ifs with h1 h2 h2
      · rw [mul_one]; exact hwide x h1.1
      · exact absurd ((htwo x h1.1).resolve_left h1.2) h2
      · rw [mul_zero]; exact (hw.1 a).le
      · rw [mul_zero]
    refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs
    exacts [le_rfl, (hw.1 a).le]
  have hpost : ∑ x ∈ F, w x * P (G.τ x) ≤ w a := by
    refine le_trans (le_of_eq ?_) (hbound (F.image G.τ))
    rw [Finset.sum_image fun x _ y _ h => Function.Involutive.injective G.τ_τ h]
    exact Finset.sum_congr rfl fun x _ => by rw [hw.2]
  have hsplit : ∑ x, w x * g.matrix x e =
      ∑ x ∈ F, w x * g.matrix x e + w a * g.matrix a e + w a * g.matrix (G.τ a) e := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : G.Dart => x ≠ a ∧ x ≠ G.τ a),
      show Finset.univ.filter (fun x : G.Dart => ¬(x ≠ a ∧ x ≠ G.τ a)) = {a, G.τ a} by
        ext x; simp [imp_iff_not_or],
      Finset.sum_pair (G.τ_ne a).symm, hw.2]
    ring
  rw [hsplit, Finset.sum_congr rfl fun x hx => by rw [hcount x hx]]
  have e1 : ∑ x ∈ F, w x * (g.matrix x e + P x * g.matrix (G.τ a) e + P (G.τ x) * g.matrix a e) =
      ∑ x ∈ F, w x * g.matrix x e + (∑ x ∈ F, w x * P x) * g.matrix (G.τ a) e +
        (∑ x ∈ F, w x * P (G.τ x)) * g.matrix a e := by
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e1]
  nlinarith [mul_le_mul_of_nonneg_right (hbound F) (g.matrix_nonneg (G.τ a) e),
    mul_le_mul_of_nonneg_right hpost (g.matrix_nonneg a e)]

end FatMap

end FatGraph

end Surface

end
