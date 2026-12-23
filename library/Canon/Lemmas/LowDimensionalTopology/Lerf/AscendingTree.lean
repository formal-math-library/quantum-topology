/-
A finitely generated group that a translation conjugates into itself, acting on a tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.Finiteness

/-!
# Finitely generated subgroups conjugated into themselves, on trees

Let a group act on a tree with a height that a homomorphism `φ` to the integers translates.  A
finitely generated subgroup `W` of the kernel keeps a band of bounded height, and if `t` has
nonzero value and conjugates `W` into itself, a conjugate of `W` keeps both the band and a far
translate of it.  So it fixes the end of the path between them, and `W` fixes an edge.

## Main results

* `LowDimensionalTopology.exists_fixed_of_disjoint`: a group keeping two disjoint connected sets of
  vertices fixes a vertex.
* `LowDimensionalTopology.exists_adj_fixed_of_conj_le`: the fixed edge.
-/

namespace LowDimensionalTopology

open SimpleGraph

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- An element that preserves adjacency, as a homomorphism of the graph. -/
private abbrev smulHom (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b)) (g : G) :
    T →g T :=
  ⟨(g • ·), fun h => hadj g h⟩

/-- Two paths that meet only in the end of the first make a path. -/
private theorem isPath_append {a b c : V} {p : T.Walk a b} {q : T.Walk b c} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ z ∈ p.support, z ∉ q.support.tail) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  exact ⟨hp.support_nodup, hq.support_nodup.tail, fun z hz w hw e => h z hz (e ▸ hw)⟩

/-- A path does not come back to its start. -/
private theorem start_notMem_tail {a b : V} {p : T.Walk a b} (hp : p.IsPath) :
    a ∉ p.support.tail := by
  have := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at this
  exact this.1

/-- The second vertex of an appended walk is that of the first, if it moves. -/
private theorem snd_append {a b c : V} {p : T.Walk a b} (q : T.Walk b c) (hp : ¬ p.Nil) :
    (p.append q).snd = p.snd := by
  cases p with
  | nil => exact absurd Walk.nil_nil hp
  | cons h p => simp

/-- A subgroup that keeps two disjoint nonempty connected sets of vertices of a tree fixes a
vertex of the first, the end of the path that joins them. -/
theorem exists_fixed_of_disjoint (hT : T.IsTree)
    (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b)) {W : Subgroup G} {A A' : Set V}
    (hA : A.Nonempty) (hA' : A'.Nonempty) (hd : Disjoint A A')
    (hcA : ∀ a ∈ A, ∀ b ∈ A, ∃ q : T.Walk a b, ∀ z ∈ q.support, z ∈ A)
    (hcA' : ∀ a ∈ A', ∀ b ∈ A', ∃ q : T.Walk a b, ∀ z ∈ q.support, z ∈ A')
    (hWA : ∀ g ∈ W, ∀ a ∈ A, g • a ∈ A) (hWA' : ∀ g ∈ W, ∀ a ∈ A', g • a ∈ A') :
    ∃ x ∈ A, ∀ g ∈ W, g • x = x := by
  classical
  have hex : ∃ d, ∃ x ∈ A, ∃ y ∈ A', T.dist x y = d :=
    ⟨_, _, hA.some_mem, _, hA'.some_mem, rfl⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Nat.find_spec hex
  have hmin : ∀ a ∈ A, ∀ b ∈ A', T.dist x y ≤ T.dist a b := fun a ha b hb =>
    hxy ▸ Nat.find_min' hex ⟨a, ha, b, hb, rfl⟩
  obtain ⟨P, hP, hPl⟩ := hT.connected.exists_path_of_dist x y
  have hne : x ≠ y := fun h => Set.disjoint_left.1 hd hx (h ▸ hy)
  -- the path meets each set only in its end
  have hPA : ∀ z ∈ P.support, z ∈ A → z = x := fun z hz hzA => by
    have h := congrArg Walk.length (P.take_spec hz)
    rw [Walk.length_append, hPl] at h
    have := (hmin z hzA y hy).trans (dist_le (P.dropUntil z hz))
    exact (Walk.eq_of_length_eq_zero (p := P.takeUntil z hz) (by omega)).symm
  have hPA' : ∀ z ∈ P.support, z ∈ A' → z = y := fun z hz hzA => by
    have h := congrArg Walk.length (P.take_spec hz)
    rw [Walk.length_append, hPl] at h
    have := (hmin x hx z hzA).trans (dist_le (P.takeUntil z hz))
    exact Walk.eq_of_length_eq_zero (p := P.dropUntil z hz) (by omega)
  refine ⟨x, hx, fun g hg => by_contra fun hgx => ?_⟩
  obtain ⟨q, hq⟩ := hcA x hx _ (hWA g hg x hx)
  obtain ⟨q', hq'⟩ := hcA' y hy _ (hWA' g hg y hy)
  have hsame := (hT.existsUnique_path x (g • y)).unique
    (y₁ := q.bypass.append (P.map (smulHom hadj g))) (y₂ := P.append q'.bypass) ?_ ?_
  · -- the second vertices of the two paths
    have hq0 : ¬ q.bypass.Nil := Walk.not_nil_of_ne (Ne.symm hgx)
    have hP0 : ¬ P.Nil := Walk.not_nil_of_ne hne
    have h1 := congrArg Walk.snd hsame
    rw [snd_append _ hq0, snd_append _ hP0] at h1
    refine (P.adj_snd hP0).ne (hPA _ (Walk.getVert_mem_support _ _) ?_).symm
    show P.snd ∈ A
    rw [← h1]
    exact hq _ (q.support_bypass_subset_support (Walk.getVert_mem_support _ _))
  · refine isPath_append q.bypass_isPath (hP.map (MulAction.injective g)) ?_
    intro z hz hz'
    rw [Walk.support_map, ← List.map_tail, List.mem_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hwA : w ∈ A := by
      simpa using hWA g⁻¹ (inv_mem hg) _ (hq _ (q.support_bypass_subset_support hz))
    exact start_notMem_tail hP (hPA w (List.mem_of_mem_tail hw) hwA ▸ hw)
  · refine isPath_append hP q'.bypass_isPath ?_
    intro z hz hz'
    obtain rfl := hPA' z hz (hq' _ (q'.support_bypass_subset_support (List.mem_of_mem_tail hz')))
    exact start_notMem_tail q'.bypass_isPath hz'

/-- **The fixed edge.**  A finitely generated subgroup of the kernel which an element of nonzero
value conjugates into itself fixes two adjacent vertices. -/
theorem exists_adj_fixed_of_conj_le (hT : T.IsTree)
    (hadj : ∀ (g : G) {a b}, T.Adj a b → T.Adj (g • a) (g • b)) {φ : G →* Multiplicative ℤ}
    (h : V → ℤ) (hh : ∀ g v, h (g • v) = (φ g).toAdd + h v) {W : Subgroup G} (hW : W.FG)
    (hWK : W ≤ φ.ker) {t : G} (ht : φ t ≠ 1) (hconj : ∀ w ∈ W, t * w * t⁻¹ ∈ W) :
    ∃ a b, T.Adj a b ∧ ∀ w ∈ W, w • a = a ∧ w • b = b := by
  classical
  obtain ⟨S, hS⟩ := hW
  obtain ⟨v⟩ := hT.connected.nonempty
  let p : ∀ s : G, T.Walk v (s • v) := fun s => (hT.connected.preconnected v (s • v)).some
  let B : ℕ := S.sup fun s => ((p s).support.map fun z => (h z - h v).natAbs).sum
  let band : Set V := {z | (h z - h v).natAbs ≤ B}
  have hker : ∀ {w}, w ∈ W → ∀ z, h (w • z) = h z := fun hw z => by
    rw [hh, show φ _ = 1 from hWK hw]; simp
  have hmove : ∀ {w}, w ∈ W → ∀ {a b : V} (q : T.Walk a b), (∀ z ∈ q.support, z ∈ band) →
      ∀ z ∈ (q.map (smulHom hadj w)).support, z ∈ band := fun {w} hw a b q hq z hz => by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    show (h (w • y) - _).natAbs ≤ B
    rw [hker hw]
    exact hq y hy
  have hjoin : ∀ w ∈ W, ∃ q : T.Walk v (w • v), ∀ z ∈ q.support, z ∈ band := by
    intro w hw
    rw [← hS] at hw
    induction hw using Subgroup.closure_induction with
    | mem s hs =>
      exact ⟨p s, fun z hz => (List.single_le_sum (fun _ _ => Nat.zero_le _) _
        (List.mem_map_of_mem hz)).trans
          (Finset.le_sup (f := fun s => ((p s).support.map fun z => (h z - h v).natAbs).sum) hs)⟩
    | one => exact ⟨Walk.nil.copy rfl (one_smul G v).symm, by simp [band]⟩
    | mul a b ha _ iha ihb =>
      obtain ⟨qa, hqa⟩ := iha
      obtain ⟨qb, hqb⟩ := ihb
      refine ⟨(qa.append (qb.map (smulHom hadj a))).copy rfl (mul_smul a b v).symm, fun z hz => ?_⟩
      rw [Walk.support_copy, Walk.mem_support_append_iff] at hz
      exact hz.elim (hqa z) (hmove (hS ▸ ha) qb hqb z)
    | inv a ha iha =>
      obtain ⟨qa, hqa⟩ := iha
      refine ⟨((qa.map (smulHom hadj a⁻¹)).copy rfl (inv_smul_smul a v)).reverse, fun z hz => ?_⟩
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      exact hmove (inv_mem (hS ▸ ha)) qa hqa z hz
  -- the part of the band joined to the vertex, and its translates
  let A : Set V := {z | ∃ q : T.Walk v z, ∀ y ∈ q.support, y ∈ band}
  have hvA : v ∈ A := ⟨.nil, by simp [band]⟩
  have hcA : ∀ a ∈ A, ∀ b ∈ A, ∃ q : T.Walk a b, ∀ z ∈ q.support, z ∈ A := by
    rintro a ⟨qa, hqa⟩ b ⟨qb, hqb⟩
    refine ⟨qa.reverse.append qb, fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact ⟨qa.takeUntil z hz, fun y hy => hqa y (qa.support_takeUntil_subset_support hz hy)⟩
    · exact ⟨qb.takeUntil z hz, fun y hy => hqb y (qb.support_takeUntil_subset_support hz hy)⟩
  have hWA : ∀ w ∈ W, ∀ a ∈ A, w • a ∈ A := by
    rintro w hw a ⟨q, hq⟩
    obtain ⟨qw, hqw⟩ := hjoin w hw
    refine ⟨qw.append (q.map (smulHom hadj w)), fun z hz => ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    exact hz.elim (hqw z) (hmove hw q hq z)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (φ t).toAdd := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := fun e => ht (Multiplicative.toAdd.injective (by simpa [hc] using e))
  set n : ℕ := 2 * B + 1
  have htn : (φ (t ^ n)).toAdd = n * c := by simp [hc]
  let A' : Set V := {z | (t ^ n)⁻¹ • z ∈ A}
  have hcA' : ∀ a ∈ A', ∀ b ∈ A', ∃ q : T.Walk a b, ∀ z ∈ q.support, z ∈ A' := by
    intro a ha b hb
    obtain ⟨q, hq⟩ := hcA _ ha _ hb
    refine ⟨(q.map (smulHom hadj (t ^ n))).copy (smul_inv_smul _ a) (smul_inv_smul _ b),
      fun z hz => ?_⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    show (t ^ n)⁻¹ • t ^ n • y ∈ A
    rw [inv_smul_smul]
    exact hq y hy
  have hd : Disjoint A A' := Set.disjoint_left.2 fun z ⟨q, hq⟩ ⟨q', hq'⟩ => by
    have h1 : (h z - h v).natAbs ≤ B := hq z q.end_mem_support
    have h2 : (h ((t ^ n)⁻¹ • z) - h v).natAbs ≤ B := hq' _ q'.end_mem_support
    rw [hh, map_inv, toAdd_inv, htn] at h2
    have : (n : ℤ) ≤ (n * c : ℤ).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact_mod_cast Nat.le_mul_of_pos_right n (Int.natAbs_pos.2 hc0)
    omega
  have hpow : ∀ k : ℕ, ∀ w ∈ W, t ^ k * w * (t ^ k)⁻¹ ∈ W := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro w hw
      simpa [pow_succ', mul_assoc] using hconj _ (ih w hw)
  -- a conjugate fixes the end of the bridge
  let W' : Subgroup G := W.map (MulAut.conj (t ^ n)).toMonoidHom
  have hW' : W' ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    exact hpow n w hw
  obtain ⟨x, -, hx⟩ := exists_fixed_of_disjoint hT hadj (W := W') ⟨v, hvA⟩
    ⟨t ^ n • v, show (t ^ n)⁻¹ • t ^ n • v ∈ A by rwa [inv_smul_smul]⟩ hd hcA hcA'
    (fun g hg => hWA g (hW' hg)) fun g hg a ha => by
      obtain ⟨w, hw, rfl⟩ := hg
      show (t ^ n)⁻¹ • (t ^ n * w * (t ^ n)⁻¹) • a ∈ A
      rw [mul_smul, mul_smul, inv_smul_smul]
      exact hWA w hw _ ha
  set a := (t ^ n)⁻¹ • x
  have ha : ∀ w ∈ W, w • a = a := fun w hw => by
    have h1 : (t ^ n * w * (t ^ n)⁻¹) • x = x := hx _ ⟨w, hw, rfl⟩
    rw [mul_smul, mul_smul] at h1
    exact eq_inv_smul_iff.2 h1
  -- so does the conjugate of the next level
  set b := t⁻¹ • a
  have hb : ∀ w ∈ W, w • b = b := fun w hw => by
    have h1 := ha _ (hconj w hw)
    rw [mul_smul, mul_smul] at h1
    exact eq_inv_smul_iff.2 h1
  have hab : a ≠ b := fun e => hc0 (by
    have := congrArg h e
    rw [show h b = _ from hh t⁻¹ a, map_inv, toAdd_inv, ← hc] at this
    omega)
  obtain ⟨P, hP⟩ := (hT.existsUnique_path a b).exists
  refine ⟨a, P.snd, P.adj_snd (Walk.not_nil_of_ne hab), fun w hw => ⟨ha w hw, ?_⟩⟩
  have := (hT.existsUnique_path a b).unique
    ((Walk.isPath_copy _ (ha w hw) (hb w hw)).2
      (hP.map (f := smulHom hadj w) (MulAction.injective w))) hP
  conv_rhs => rw [← this]
  simp [Walk.getVert_map]

end LowDimensionalTopology
