import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TreePotential

/-!
# Maps of trees without folds

An equivariant map of graphs on which a group acts, with values in the vertices of a tree, takes
every edge to a geodesic. When it collapses no edge and at no vertex do two of these geodesics
overlap, it is injective, and when the group has a single orbit of edges in the tree it is a map of
graphs. A fold at a vertex, along which all edges there agree and which the stabiliser respects,
shortens the geodesics.

## Main results

* `Canon.TreeSplitting.exists_adj_of_dist_ne`: the step of a fold.
* `Canon.TreeSplitting.injective_and_adj_of_no_fold`
* `Canon.TreeSplitting.exists_smul_sym2_eq_of_no_fold`
* `Canon.TreeSplitting.exists_equivariant_sum_dist_lt_of_fold`
-/

open SimpleGraph

namespace Canon.TreeSplitting

variable {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}

/-- A path in a tree is a geodesic. -/
theorem length_eq_dist_of_isPath (hT : T.IsTree) {u v : V} {p : T.Walk u v} (hp : p.IsPath) :
    p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  rw [(hT.existsUnique_path u v).unique hp (q.isPath_of_length_eq_dist hq), hq]

/-- Two geodesic triples with a common segment of positive length give a geodesic quadruple. -/
theorem dist_eq_add_of_overlap (hT : T.IsTree) {a b c e : V} (hbc : b ≠ c)
    (h₁ : T.dist a c = T.dist a b + T.dist b c) (h₂ : T.dist b e = T.dist b c + T.dist c e) :
    T.dist a e = T.dist a b + T.dist b e := by
  obtain ⟨p₁, hp₁⟩ := hT.connected.exists_walk_length_eq_dist a b
  obtain ⟨p₂, hp₂⟩ := hT.connected.exists_walk_length_eq_dist b c
  obtain ⟨p₃, hp₃⟩ := hT.connected.exists_walk_length_eq_dist c e
  have h12 := (hT.isAcyclic.isPath_iff_isChain _).1 <|
    (p₁.append p₂).isPath_of_length_eq_dist (by rw [Walk.length_append, hp₁, hp₂, h₁])
  have h23 := (hT.isAcyclic.isPath_iff_isChain _).1 <|
    (p₂.append p₃).isPath_of_length_eq_dist (by rw [Walk.length_append, hp₂, hp₃, h₂])
  rw [Walk.edges_append] at h12 h23
  have hne : p₂.edges ≠ [] := fun h => hbc <| Walk.eq_of_length_eq_zero (p := p₂) <| by
    rw [← p₂.length_edges, h, List.length_nil]
  have h := (hT.isAcyclic.isPath_iff_isChain ((p₁.append p₂).append p₃)).2 <| by
    simp only [Walk.edges_append]
    exact h12.append_overlap h23 hne
  rw [← length_eq_dist_of_isPath hT h, Walk.length_append, Walk.length_append, hp₁, hp₂, hp₃,
    h₂, add_assoc]

/-- Distinct vertices are joined by a geodesic, which has a first step. -/
theorem exists_adj_dist_add_one {W : Type*} {H : SimpleGraph W} (hH : H.Connected) {r s : W}
    (hrs : r ≠ s) : ∃ a, H.Adj r a ∧ H.dist a s + 1 = H.dist r s := by
  obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist r s
  cases p with
  | nil => exact absurd rfl hrs
  | @cons _ a _ ha p =>
    simp only [Walk.length_cons] at hp
    have := dist_le p
    have := hH.dist_triangle (u := r) (v := a) (w := s)
    have := dist_eq_one_iff_adj.2 ha
    exact ⟨a, ha, by omega⟩

/-- A geodesic in a tree has one first step. -/
theorem eq_of_adj_of_dist_add_one (hT : T.IsTree) {r s a b : V} (ha : T.Adj r a) (hb : T.Adj r b)
    (has : T.dist a s + 1 = T.dist r s) (hbs : T.dist b s + 1 = T.dist r s) : a = b := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a s
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist b s
  have h := (hT.existsUnique_path r s).unique
    ((Walk.cons ha p).isPath_of_length_eq_dist (by rw [Walk.length_cons, hp, has]))
    ((Walk.cons hb q).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, hbs]))
  simpa using congrArg Walk.snd h

/-- Two geodesics from one vertex that do not make one geodesic begin with the same step. -/
theorem exists_adj_of_dist_ne (hT : T.IsTree) {r s t : V}
    (h : T.dist s t ≠ T.dist r s + T.dist r t) :
    ∃ a, T.Adj r a ∧ T.dist a s + 1 = T.dist r s ∧ T.dist a t + 1 = T.dist r t := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r s
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r t
  cases p with
  | nil => simp at h
  | @cons _ a _ ha p =>
    cases q with
    | nil => simp [dist_comm] at h
    | @cons _ b _ hb q =>
      by_contra hno
      have hab : a ≠ b := by
        rintro rfl
        simp only [Walk.length_cons] at hp hq
        refine hno ⟨a, ha, ?_, ?_⟩
        · have := dist_le p
          have := hT.connected.dist_triangle (u := r) (v := a) (w := s)
          have := dist_eq_one_iff_adj.2 ha
          omega
        · have := dist_le q
          have := hT.connected.dist_triangle (u := r) (v := a) (w := t)
          have := dist_eq_one_iff_adj.2 ha
          omega
      have hP := (hT.isAcyclic.isPath_iff_isChain _).1
        ((Walk.cons ha p).reverse.isPath_of_length_eq_dist (by
          rw [Walk.length_reverse, hp, dist_comm]))
      have hQ := (hT.isAcyclic.isPath_iff_isChain _).1
        ((Walk.cons hb q).isPath_of_length_eq_dist hq)
      have hpath := (hT.isAcyclic.isPath_iff_isChain ((Walk.cons ha p).reverse.append
          (Walk.cons hb q))).2 <| by
        rw [Walk.edges_append]
        refine hP.append hQ fun x hx y hy => ?_
        simp only [Walk.edges_reverse, List.getLast?_reverse, Walk.edges_cons, List.head?_cons,
          Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy
        exact fun e => hab (Sym2.congr_right.1 e)
      exact h (by rw [← length_eq_dist_of_isPath hT hpath, Walk.length_append, Walk.length_reverse,
        hp, hq])

section NoFold

variable {f : V' → V} (hT : T.IsTree) (hne : ∀ ⦃u v⦄, T'.Adj u v → f u ≠ f v)
  (hfold : ∀ ⦃r s t⦄, T'.Adj r s → T'.Adj r t → s ≠ t →
    T.dist (f s) (f t) = T.dist (f r) (f s) + T.dist (f r) (f t))

include hT hne hfold

/-- Without folds, the geodesics over the edges of a path make one geodesic. -/
theorem dist_eq_add_of_isPath_of_no_fold {s t : V'} (q : T'.Walk s t) (hq : q.IsPath) {r : V'}
    (h : T'.Adj r s) (hr : r ∉ q.support) :
    T.dist (f r) (f t) = T.dist (f r) (f s) + T.dist (f s) (f t) := by
  induction q generalizing r with
  | nil => simp
  | @cons s u t hsu q ih =>
    rw [Walk.cons_isPath_iff] at hq
    rw [Walk.support_cons, List.mem_cons, not_or] at hr
    refine dist_eq_add_of_overlap hT (hne hsu) ?_ (ih hq.1 hsu hq.2)
    rw [hfold h.symm hsu fun e => hr.2 (e ▸ q.start_mem_support), dist_comm (u := f s) (v := f r)]

/-- A map without folds is injective. -/
theorem injective_of_no_fold (hT' : T'.Connected) : Function.Injective f := fun a b hab => by
  obtain ⟨p, hp⟩ := hT'.exists_isPath a b
  cases p with
  | nil => rfl
  | @cons _ s _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    have := dist_eq_add_of_isPath_of_no_fold hT hne hfold q hp.1 h hp.2
    rw [hab, dist_self, eq_comm, Nat.add_eq_zero_iff, hT.connected.dist_eq_zero_iff] at this
    exact absurd (this.1.symm.trans hab.symm) (hne h).symm

/-- A vertex inside the geodesic over an edge is not a value. -/
theorem ne_of_dist_add_dist (hT' : T'.Connected) {u v : V'} (huv : T'.Adj u v) {x : V}
    (hx : T.dist (f u) x + T.dist x (f v) = T.dist (f u) (f v)) (hxu : x ≠ f u) (hxv : x ≠ f v)
    (w : V') : f w ≠ x := by
  rintro rfl
  classical
  obtain ⟨q, hq⟩ := hT'.exists_isPath v w
  by_cases hu : u ∈ q.support
  · have hv : v ∉ (q.dropUntil u hu).support := fun hv => by
      have hnd := q.isPath_def.1 hq
      rw [← q.take_spec hu, Walk.support_append, List.nodup_append] at hnd
      refine hnd.2.2 v (Walk.start_mem_support _) v ?_ rfl
      exact ((Walk.mem_support_iff _).1 hv).resolve_left huv.ne'
    have := dist_eq_add_of_isPath_of_no_fold hT hne hfold _ (hq.dropUntil hu) huv.symm hv
    rw [dist_comm (u := f v) (v := f w), dist_comm (u := f v) (v := f u)] at this
    have := hT.connected.pos_dist_of_ne hxu
    rw [dist_comm (u := f w) (v := f u)] at this
    omega
  · have := dist_eq_add_of_isPath_of_no_fold hT hne hfold q hq huv hu
    have := hT.connected.pos_dist_of_ne hxv
    rw [dist_comm (u := f w) (v := f v)] at this hx
    omega

variable {G : Type*} [Group G] [MulAction G V] [MulAction G V']

/-- An equivariant map without folds into a tree with one orbit of edges is injective and takes
edges to edges. -/
theorem injective_and_adj_of_no_fold (hT' : T'.Connected) (hadj : PreservesAdj G T)
    (hadj' : PreservesAdj G T') (hinv' : NoInversion G T')
    (horb : ∀ a b c d, T.Adj a b → T.Adj c d → ∃ g : G, s(g • a, g • b) = s(c, d))
    (hf : ∀ (g : G) v, f (g • v) = g • f v) :
    Function.Injective f ∧ ∀ ⦃u v⦄, T'.Adj u v → T.Adj (f u) (f v) := by
  have hinj := injective_of_no_fold hT hne hfold hT'
  refine ⟨hinj, fun u v huv => by_contra fun hnadj => ?_⟩
  have key : ∀ {a b : V} (p : T.Walk a b), a ≠ b → ¬ T.Adj a b → ∃ x₁ x₂, T.Adj a x₁ ∧
      T.Adj x₁ x₂ ∧ T.dist x₁ b + 1 ≤ p.length ∧ T.dist x₂ b + 2 ≤ p.length := by
    intro a b p hab hn
    match p with
    | .nil => exact absurd rfl hab
    | .cons h₁ .nil => exact absurd h₁ hn
    | .cons h₁ (.cons h₂ p₂) =>
      exact ⟨_, _, h₁, h₂, Nat.succ_le_succ (dist_le (Walk.cons h₂ p₂)),
        Nat.succ_le_succ (Nat.succ_le_succ (dist_le p₂))⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist (f u) (f v)
  obtain ⟨x₁, x₂, h₁, h₂, h1v, h2v⟩ := key p (hne huv) hnadj
  have hd : ∀ x y z, T.dist x z ≤ T.dist x y + T.dist y z := fun x y z =>
    hT.connected.dist_triangle
  have e1 := dist_eq_one_iff_adj.2 h₁
  have e12 := dist_eq_one_iff_adj.2 h₂
  have e1v : T.dist (f u) x₁ + T.dist x₁ (f v) = T.dist (f u) (f v) := by
    have := hd (f u) x₁ (f v); omega
  have e2v : T.dist (f u) x₂ + T.dist x₂ (f v) = T.dist (f u) (f v) := by
    have := hd (f u) x₂ (f v); have := hd (f u) x₁ x₂; omega
  have hi := fun x hx hxu hxv =>
    ne_of_dist_add_dist hT hne hfold hT' huv (x := x) hx hxu hxv
  have hn₁ : ∀ w, f w ≠ x₁ := hi x₁ e1v h₁.ne' fun e => hnadj (e ▸ h₁)
  obtain ⟨g, hg⟩ := horb _ _ _ _ h₁ h₂
  rcases Sym2.eq_iff.1 hg with ⟨hgu, -⟩ | ⟨hgu, hgx⟩
  · exact hn₁ _ ((hf g u).trans hgu)
  have hx₂ : x₂ = f v := by_contra fun hne₂ =>
    hi x₂ e2v (fun e => by
      have : T.dist x₂ (f v) = T.dist (f u) (f v) := by rw [e]
      omega) hne₂ _ ((hf g u).trans hgu)
  subst hx₂
  have hgv : g • u = v := hinj ((hf g u).trans hgu)
  have hv : T'.Adj v (g • v) := by simpa only [hgv] using hadj' g huv
  rcases eq_or_ne u (g • v) with e | e
  · exact hinv' g huv hgv e.symm
  have hsum := hfold huv.symm hv e
  have hpos := hT.connected.pos_dist_of_ne (hne hv)
  have h1g : T.dist x₁ (f (g • v)) = 1 :=
    dist_eq_one_iff_adj.2 (by rw [hf, ← hgx]; simpa [hgx] using hadj g h₂)
  have := hd (f u) x₁ (f (g • v))
  have := hT.connected.one_lt_dist_of_ne_of_not_adj (hne huv) hnadj
  rw [dist_comm (u := f v) (v := f u)] at hsum
  omega

/-- An equivariant map without folds into a tree with one orbit of edges makes all edges
translates of one another. -/
theorem exists_smul_sym2_eq_of_no_fold (hT' : T'.Connected) (hadj : PreservesAdj G T)
    (hadj' : PreservesAdj G T') (hinv' : NoInversion G T')
    (horb : ∀ a b c d, T.Adj a b → T.Adj c d → ∃ g : G, s(g • a, g • b) = s(c, d))
    (hf : ∀ (g : G) v, f (g • v) = g • f v) {u v u' v' : V'} (h : T'.Adj u v)
    (h' : T'.Adj u' v') : ∃ g : G, s(g • u, g • v) = s(u', v') := by
  obtain ⟨hinj, hmap⟩ := injective_and_adj_of_no_fold hT hne hfold hT' hadj hadj' hinv' horb hf
  obtain ⟨g, hg⟩ := horb _ _ _ _ (hmap h) (hmap h')
  exact ⟨g, Sym2.map.injective hinj (by rw [Sym2.map_mk, Sym2.map_mk, hf, hf, hg])⟩

end NoFold

variable {G : Type*} [Group G] [MulAction G V] [MulAction G V']

/-- A step towards its translate from a vertex and the translated step make the distance between
them smaller. -/
theorem dist_smul_lt (hT : T.IsTree) (hinv : NoInversion G T) (hadj : PreservesAdj G T) (m : G)
    {x a : V} (hxa : T.Adj x a) (h₁ : T.dist a (m • x) + 1 = T.dist x (m • x))
    (h₂ : T.dist (m • a) x + 1 = T.dist x (m • x)) :
    T.dist a (m • a) < T.dist x (m • x) := by
  classical
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist a (m • x)
  obtain ⟨q', hq'⟩ := hT.connected.exists_walk_length_eq_dist x (m • a)
  have hA := (Walk.cons hxa q).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, h₁])
  have hB := (q'.concat (hadj m hxa).symm).isPath_of_length_eq_dist (by
    rw [Walk.length_concat, hq', dist_comm, h₂])
  have hmem : m • a ∈ (Walk.cons hxa q).support := by
    rw [(hT.existsUnique_path _ _).unique hA hB]
    simp
  rw [Walk.support_cons, List.mem_cons] at hmem
  rcases hmem with h | h
  · rw [h, dist_self, zero_add] at h₂
    have ha : a = m • x := (hT.connected.dist_eq_zero_iff).1 (by omega)
    exact absurd h (hinv m hxa ha.symm)
  · have := (dist_le (q.takeUntil _ h)).trans (q.length_takeUntil_le_length h)
    omega

/-- When all geodesics over the edges at a vertex begin with one step, which the stabiliser of the
vertex keeps, moving the translates of the vertex by the translated step shortens the edges. -/
theorem exists_equivariant_sum_dist_lt_of_fold {ι : Type*} (hT : T.IsTree)
    (hinv : NoInversion G T) (hadj : PreservesAdj G T) (hadj' : PreservesAdj G T')
    {f : V' → V} (hf : ∀ (g : G) v, f (g • v) = g • f v) (ends : ι → V' × V') (R : Finset ι)
    (hends : ∀ i, T'.Adj (ends i).1 (ends i).2)
    (hR : ∀ u v, T'.Adj u v → ∃ i ∈ R, ∃ g : G, s(g • (ends i).1, g • (ends i).2) = s(u, v))
    {r s : V'} (hrs : T'.Adj r s) {a : V} (hra : T.Adj (f r) a)
    (ha : ∀ u, T'.Adj r u → T.dist a (f u) + 1 = T.dist (f r) (f u))
    (hfix : ∀ g : G, g • r = r → g • a = a) :
    ∃ f' : V' → V, (∀ (g : G) v, f' (g • v) = g • f' v) ∧
      ∑ i ∈ R, T.dist (f' (ends i).1) (f' (ends i).2) <
        ∑ i ∈ R, T.dist (f (ends i).1) (f (ends i).2) := by
  classical
  let f' : V' → V := fun v => if h : ∃ g : G, g • r = v then h.choose • a else f v
  have hf'r : ∀ g : G, f' (g • r) = g • a := fun g => by
    have h : ∃ k : G, k • r = g • r := ⟨g, rfl⟩
    have hk : (g⁻¹ * h.choose) • r = r := by rw [mul_smul, h.choose_spec, inv_smul_smul]
    simp only [f', dif_pos h]
    exact inv_smul_eq_iff.1 ((mul_smul _ _ _).symm.trans (hfix _ hk))
  have hf' : ∀ (g : G) v, f' (g • v) = g • f' v := fun g v => by
    by_cases h : ∃ k : G, k • r = v
    · obtain ⟨k, rfl⟩ := h
      rw [smul_smul, hf'r, hf'r, mul_smul]
    · have h' : ¬ ∃ k : G, k • r = g • v := fun ⟨k, hk⟩ =>
        h ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
      simp only [f', dif_neg h, dif_neg h', hf]
  have hdist := TreePotential.dist_smul hT hadj
  have hr : f' r = a := by simpa using hf'r 1
  have hlt : ∀ u, T'.Adj r u → T.dist (f' r) (f' u) < T.dist (f r) (f u) := fun u hu => by
    by_cases h : ∃ k : G, k • r = u
    · obtain ⟨k, rfl⟩ := h
      rw [hr, hf'r, hf]
      refine dist_smul_lt hT hinv hadj k hra (by rw [← hf]; exact ha _ hu) ?_
      have := ha (k⁻¹ • r) (by simpa using (hadj' k⁻¹ hu).symm)
      rw [hf, ← hdist k a, smul_inv_smul, ← hdist k (f r), smul_inv_smul] at this
      rw [this, dist_comm]
    · have hu' : f' u = f u := dif_neg h
      have := ha u hu
      rw [hr, hu']
      omega
  have hlt' : ∀ (g : G) u v, T'.Adj u v → g • r = u →
      T.dist (f' u) (f' v) < T.dist (f u) (f v) := by
    rintro g u v huv rfl
    obtain ⟨w, rfl⟩ : ∃ w, g • w = v := ⟨g⁻¹ • v, smul_inv_smul g v⟩
    rw [hf', hf', hf, hf, hdist, hdist]
    exact hlt w (by simpa using hadj' g⁻¹ huv)
  refine ⟨f', hf', Finset.sum_lt_sum (fun i _ => ?_) ?_⟩
  · by_cases h₁ : ∃ g : G, g • r = (ends i).1
    · exact (hlt' _ _ _ (hends i) h₁.choose_spec).le
    by_cases h₂ : ∃ g : G, g • r = (ends i).2
    · rw [dist_comm, dist_comm (u := f _)]
      exact (hlt' _ _ _ (hends i).symm h₂.choose_spec).le
    simp only [f', dif_neg h₁, dif_neg h₂, le_refl]
  · obtain ⟨i, hi, g, hg⟩ := hR r s hrs
    refine ⟨i, hi, ?_⟩
    rcases Sym2.eq_iff.1 hg with ⟨h, -⟩ | ⟨-, h⟩
    · exact hlt' g⁻¹ _ _ (hends i) (by rw [← h, inv_smul_smul])
    · rw [dist_comm, dist_comm (u := f _)]
      exact hlt' g⁻¹ _ _ (hends i).symm (by rw [← h, inv_smul_smul])

end Canon.TreeSplitting
