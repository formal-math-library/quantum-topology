/-
The axis of a group with finitely generated kernel acting on a tree with a height.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.IntegerLine
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map
import Mathlib.GroupTheory.Finiteness

/-!
# The axis over a finitely generated kernel

Let a group act on a tree with a height that a homomorphism `φ` to the integers translates, and
let the kernel of `φ` be finitely generated.  The translates of a vertex by the kernel are joined
inside a band of bounded height, so the kernel fixes the edge which leads out of that band
towards a far translate of the vertex.  An element `t` with `φ t = 1` that moves a fixed vertex by
the least distance therefore translates a line fixed pointwise by the kernel.

## Main results

* `SimpleGraph.IsTree.injective_of_adj_succ`: a walk without backtracking in a tree is injective.
* `SimpleGraph.IsTree.exists_fixed_axis`: the axis.
* `SimpleGraph.IsTree.exists_eq_zpow_smul`: a tree whose edges are one orbit along an axis fixed
  by the kernel is that axis.
-/

open Canon.TreeSplitting

namespace SimpleGraph

variable {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}

/-- A walk without backtracking in a tree, indexed by the integers, is injective. -/
theorem IsTree.injective_of_adj_succ (hT : T.IsTree) (γ : ℤ → V)
    (hadj : ∀ i, T.Adj (γ i) (γ (i + 1))) (hturn : ∀ i, γ (i + 2) ≠ γ i) :
    Function.Injective γ := by
  let f : hasse ℤ →g T :=
    { toFun := γ
      map_rel' := fun {a b} h => by
        rcases Canon.intLine_adj_iff.1 h with rfl | rfl
        exacts [hadj a, (hadj b).symm] }
  refine Canon.injective_hom_of_injOn_neighbours Canon.isTree_intLine.connected hT.isAcyclic f
    fun u v w hu hw h => ?_
  change γ u = γ w at h
  rcases Canon.intLine_adj_iff.1 hu with rfl | rfl <;>
    rcases Canon.intLine_adj_iff.1 hw with rfl | e
  · rfl
  · subst e
    rw [show w + 1 + 1 = w + 2 by ring] at h
    exact absurd h (hturn w)
  · rw [show u + 1 + 1 = u + 2 by ring] at h
    exact absurd h.symm (hturn u)
  · omega

/-- An element that preserves adjacency, as a homomorphism of the graph. -/
private abbrev smulHom (hadj : PreservesAdj G T) (g : G) : T →g T :=
  ⟨(g • ·), fun h => hadj g h⟩

/-- The last step of a walk into a set before which the walk stays outside. -/
private theorem exists_entrance {A : Set V} {u w : V} (p : T.Walk u w) (hu : u ∉ A) (hw : w ∈ A) :
    ∃ y x, T.Adj y x ∧ x ∈ A ∧ ∃ q : T.Walk u y, ∀ z ∈ q.support, z ∉ A := by
  induction p with
  | nil => exact absurd hw hu
  | @cons a b c h p ih =>
    by_cases hb : b ∈ A
    · exact ⟨a, b, h, hb, .nil, fun z hz => by rw [Walk.support_nil, List.mem_singleton] at hz
                                               exact hz ▸ hu⟩
    · obtain ⟨y, x, hyx, hx, q, hq⟩ := ih hb hw
      refine ⟨y, x, hyx, hx, .cons h q, fun z hz => ?_⟩
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      exacts [hu, hq z hz]

variable {φ : G →* Multiplicative ℤ}

/-- A finitely generated kernel fixes a vertex, if a height is translated by the homomorphism. -/
theorem IsTree.exists_fixed_of_ker_fg (hT : T.IsTree) (hadj : PreservesAdj G T) (h : V → ℤ)
    (hh : ∀ g v, h (g • v) = (φ g).toAdd + h v) {t : G} (ht : (φ t).toAdd = 1) (hK : φ.ker.FG) :
    ∃ x : V, ∀ k ∈ φ.ker, k • x = x := by
  classical
  obtain ⟨S, hS⟩ := hK
  obtain ⟨v⟩ := hT.connected.nonempty
  let p : ∀ s : G, T.Walk v (s • v) := fun s => (hT.connected.preconnected v (s • v)).some
  let B : ℕ := S.sup fun s => ((p s).support.map fun z => (h z - h v).natAbs).sum
  let band : ℤ → Set V := fun c => {z | (h z - c).natAbs ≤ B}
  have hmove : ∀ (g : G) {a b : V} (c : ℤ) (q : T.Walk a b), (∀ z ∈ q.support, z ∈ band c) →
      ∀ z ∈ (q.map (smulHom hadj g)).support, z ∈ band ((φ g).toAdd + c) := fun g a b c q hq z hz => by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    show (h (g • w) - _).natAbs ≤ B
    rw [hh, add_sub_add_left_eq_sub]
    exact hq w hw
  have hB : ∀ s ∈ S, ∀ z ∈ (p s).support, z ∈ band (h v) := fun s hs z hz =>
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hz)).trans
      (Finset.le_sup (f := fun s => ((p s).support.map fun z => (h z - h v).natAbs).sum) hs)
  have hjoin : ∀ k ∈ φ.ker, ∃ q : T.Walk v (k • v), ∀ z ∈ q.support, z ∈ band (h v) := by
    intro k hk
    rw [← hS] at hk
    induction hk using Subgroup.closure_induction with
    | mem s hs => exact ⟨p s, hB s hs⟩
    | one => exact ⟨Walk.nil.copy rfl (one_smul G v).symm, by simp [band]⟩
    | mul a b ha _ iha ihb =>
      obtain ⟨qa, hqa⟩ := iha
      obtain ⟨qb, hqb⟩ := ihb
      have ha0 : (φ a).toAdd = 0 := by
        rw [show φ a = 1 from (hS ▸ ha : a ∈ φ.ker)]
        rfl
      refine ⟨(qa.append (qb.map (smulHom hadj a))).copy rfl (mul_smul a b v).symm, fun z hz => ?_⟩
      rw [Walk.support_copy, Walk.mem_support_append_iff] at hz
      refine hz.elim (hqa z) fun hz => ?_
      simpa [ha0] using hmove a (h v) qb hqb z hz
    | inv a ha iha =>
      obtain ⟨qa, hqa⟩ := iha
      have ha0 : (φ a⁻¹).toAdd = 0 := by
        rw [map_inv, show φ a = 1 from (hS ▸ ha : a ∈ φ.ker)]
        rfl
      refine ⟨((qa.map (smulHom hadj a⁻¹)).copy rfl (inv_smul_smul a v)).reverse, fun z hz => ?_⟩
      rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
      simpa only [ha0, zero_add] using hmove a⁻¹ (h v) qa hqa z hz
  -- the band of the vertex and a far translate
  let A : Set V := {z | ∃ q : T.Walk v z, ∀ w ∈ q.support, w ∈ band (h v)}
  have hAband : ∀ z ∈ A, z ∈ band (h v) := fun z ⟨q, hq⟩ => hq z q.end_mem_support
  have hA : ∀ k ∈ φ.ker, ∀ z ∈ A, k • z ∈ A := by
    rintro k hk z ⟨q, hq⟩
    obtain ⟨qk, hqk⟩ := hjoin k hk
    refine ⟨qk.append (q.map (smulHom hadj k)), fun w hw => ?_⟩
    rw [Walk.mem_support_append_iff] at hw
    refine hw.elim (hqk w) fun hw => ?_
    simpa [show φ k = 1 from hk] using hmove k (h v) q hq w hw
  let n : ℕ := 2 * B + 1
  have htn : (φ (t ^ n)).toAdd = n := by simp [ht]
  have hout : ∀ z ∈ band (n + h v), z ∉ A := fun z hz hzA => by
    have h1 : (h z - h v).natAbs ≤ B := hAband z hzA
    have h2 : (h z - (n + h v)).natAbs ≤ B := hz
    omega
  have hu : t ^ n • v ∉ A := hout _ (by
    show (h (t ^ n • v) - _).natAbs ≤ B
    rw [hh, htn, sub_self]
    simp)
  obtain ⟨y, x, hyx, hx, q, hq⟩ := exists_entrance
    (hT.connected.preconnected (t ^ n • v) v).some hu ⟨.nil, by simp [band]⟩
  refine ⟨x, fun k hk => ?_⟩
  -- the half of `x` holds the band, that of `y` the translate and its images
  by_contra hne
  have hxA : ∀ z ∈ A, z ∈ half T x y := by
    rintro z ⟨qz, hqz⟩
    obtain ⟨qx, hqx⟩ := hx
    refine walk_mem_half (qx.reverse.append qz) (fun hy => ?_) (self_mem_half _ _)
    have hyA : y ∈ A := by
      rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
      rcases hy with hy | hy
      · exact ⟨qx.takeUntil y hy, fun w hw => hqx w (qx.support_takeUntil_subset_support hy hw)⟩
      · exact ⟨qz.takeUntil y hy, fun w hw => hqz w (qz.support_takeUntil_subset_support hy hw)⟩
    exact hq y q.end_mem_support hyA
  obtain ⟨qu, hqu⟩ := hjoin ((t ^ n)⁻¹ * k * t ^ n)
    (by simpa using φ.normal_ker.conj_mem k hk (t ^ n)⁻¹)
  let qk : T.Walk (t ^ n • v) (k • t ^ n • v) :=
    (qu.map (smulHom hadj (t ^ n))).copy rfl (by simp [smulHom, smul_smul, mul_assoc])
  have hqk : ∀ z ∈ qk.support, z ∉ A := fun z hz => by
    rw [Walk.support_copy] at hz
    refine hout z ?_
    simpa only [htn] using hmove (t ^ n) (h v) qu hqu z hz
  have hqmap : ∀ z ∈ (q.map (smulHom hadj k)).support, z ∉ A := fun z hz hzA => by
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact hq w hw (by simpa [smulHom] using hA k⁻¹ (inv_mem hk) _ hzA)
  have hy2 : k • y ∈ half T y x := by
    refine walk_mem_half ((q.reverse.append qk).append (q.map (smulHom hadj k))) (fun hm => ?_)
      (self_mem_half _ _)
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hm
    rcases hm with (hm | hm) | hm
    exacts [hq x hm hx, hqk x hm hx, hqmap x hm hx]
  have hkx : k • x ∈ A := hA k hk x hx
  refine notMem_half_symm hT hyx.symm (half_step (hxA _ hkx) (hadj k hyx.symm) fun he => ?_) hy2
  rcases Sym2.eq_iff.1 he with ⟨e, -⟩ | ⟨e, -⟩
  · exact hne e
  · exact hq y q.end_mem_support (e ▸ hkx)

/-- **The axis.**  With a finitely generated kernel and a translated height, an element of value
one translates an injective line of the tree that the kernel fixes. -/
theorem IsTree.exists_fixed_axis (hT : T.IsTree) (hadj : PreservesAdj G T) (h : V → ℤ)
    (hh : ∀ g v, h (g • v) = (φ g).toAdd + h v) {t : G} (ht : (φ t).toAdd = 1) (hK : φ.ker.FG) :
    ∃ (γ : ℤ → V) (d : ℕ), 0 < d ∧ Function.Injective γ ∧ (∀ i, T.Adj (γ i) (γ (i + 1))) ∧
      (∀ i, t • γ i = γ (i + d)) ∧ ∀ i, ∀ k ∈ φ.ker, k • γ i = γ i := by
  classical
  have hex : ∃ d x, (∀ k ∈ φ.ker, k • x = x) ∧ T.dist x (t • x) = d :=
    let ⟨x, hx⟩ := hT.exists_fixed_of_ker_fg hadj h hh ht hK
    ⟨_, x, hx, rfl⟩
  obtain ⟨x, hx, hxd⟩ := Nat.find_spec hex
  set d := Nat.find hex
  obtain ⟨P, hP, hPl⟩ := hT.connected.exists_path_of_dist x (t • x)
  rw [hxd] at hPl
  have hd : 0 < d := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have := congrArg h (Walk.eq_of_length_eq_zero (hPl.trans h0))
    rw [hh, ht] at this
    omega
  have hconj : ∀ (g : G), ∀ k ∈ φ.ker, g⁻¹ * k * g ∈ φ.ker := fun g k hk => by
    simpa using φ.normal_ker.conj_mem k hk g⁻¹
  have htx : ∀ k ∈ φ.ker, k • t • x = t • x := fun k hk => by
    rw [show k • t • x = t • (t⁻¹ * k * t) • x by simp [smul_smul, mul_assoc],
      hx _ (hconj t k hk)]
  -- the path from a vertex to its translate is fixed
  have hfix : ∀ r, ∀ k ∈ φ.ker, k • P.getVert r = P.getVert r := fun r k hk => by
    let Q : T.Walk x (t • x) := (P.map (smulHom hadj k)).copy (hx k hk) (htx k hk)
    have hQ : Q.IsPath := (Walk.isPath_copy _ _ _).2
      (hP.map (MulAction.injective k))
    have := (hT.existsUnique_path x (t • x)).unique hQ hP
    conv_rhs => rw [← this]
    simp [Q, smulHom, Walk.getVert_map]
  let γ : ℤ → V := fun i => t ^ (i / d) • P.getVert (i % d).toNat
  have hγ : ∀ (q : ℤ) (r : ℕ), r ≤ d → γ (q * d + r) = t ^ q • P.getVert r := fun q r hr => by
    rcases hr.lt_or_eq with hr | rfl
    · simp only [γ]
      rw [show (q * (d : ℤ) + r) / d = q by
          rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega)
            (by exact_mod_cast hr), zero_add],
        show (q * (d : ℤ) + r) % d = r by
          rw [add_comm, Int.add_mul_emod_self_right]
          exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
      simp
    · simp only [γ]
      rw [show q * (d : ℤ) + d = (q + 1) * d by ring, Int.mul_ediv_cancel _ (by omega),
        Int.mul_emod_left]
      simp [zpow_add, mul_smul, ← hPl]
  have hsplit : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), r < d ∧ i = q * d + r := fun i =>
    ⟨i / d, (i % d).toNat, by
      have := Int.emod_lt_of_pos i (show (0 : ℤ) < d by omega)
      omega, by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      exact (Int.ediv_mul_add_emod i d).symm⟩
  have hstep : ∀ i, T.Adj (γ i) (γ (i + 1)) := fun i => by
    obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [hγ q r hr.le, show q * (d : ℤ) + r + 1 = q * d + (r + 1 : ℕ) by push_cast; ring,
      hγ q (r + 1) hr]
    exact hadj _ (P.adj_getVert_succ (by omega))
  have hshift : ∀ i, t • γ i = γ (i + d) := fun i => by
    obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rw [show q * (d : ℤ) + r + d = (q + 1) * d + r by ring, hγ q r hr.le, hγ (q + 1) r hr.le,
      smul_smul, ← zpow_one_add, add_comm]
  refine ⟨γ, d, hd, hT.injective_of_adj_succ γ hstep fun i => ?_, hstep, hshift, fun i k hk => ?_⟩
  · obtain ⟨q, r, hr, rfl⟩ := hsplit i
    rcases (show r + 2 ≤ d ∨ r + 1 = d by omega) with hr2 | hr2
    · rw [hγ q r hr.le, show q * (d : ℤ) + r + 2 = q * d + (r + 2 : ℕ) by push_cast; ring,
        hγ q (r + 2) hr2]
      intro e
      have := hP.getVert_injOn (show r + 2 ≤ P.length by omega) (show r ≤ P.length by omega)
        (MulAction.injective _ e)
      omega
    · rw [hγ q r hr.le, show q * (d : ℤ) + r + 2 = (q + 1) * d + (1 : ℕ) by
          rw [show (d : ℤ) = r + 1 by omega]; push_cast; ring, hγ (q + 1) 1 hd,
        zpow_add, zpow_one, mul_smul]
      intro e
      replace e : t • P.getVert 1 = P.getVert r := MulAction.injective (t ^ q) e
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · have := congrArg h e
        rw [P.getVert_of_length_le (show P.length ≤ 1 by omega), hh, hh, P.getVert_zero, ht] at this
        omega
      · have hle : T.dist (P.getVert 1) (t • P.getVert 1) ≤ d - 2 := by
          rw [e]
          refine (T.dist_le (((P.take r).drop 1).copy ?_ rfl)).trans ?_
          · rw [Walk.take_getVert, Nat.min_eq_right hr0]
          · simp only [Walk.length_copy, Walk.drop_length, Walk.take_length]
            omega
        have := Nat.find_min' hex ⟨P.getVert 1, hfix 1, rfl⟩
        omega
  · show k • t ^ (i / (d : ℤ)) • P.getVert _ = _
    rw [show k • t ^ (i / (d : ℤ)) • P.getVert (i % d).toNat = t ^ (i / (d : ℤ)) •
        ((t ^ (i / (d : ℤ)))⁻¹ * k * t ^ (i / (d : ℤ))) • P.getVert (i % d).toNat by
      simp [smul_smul, mul_assoc], hfix _ _ (hconj _ k hk)]

/-- A tree whose edges are the translates of an edge from `a` to `t • a`, where `t` has value one
and the kernel fixes `a`, is the line of the powers of `t`, and `a` has the kernel as
stabiliser. -/
theorem IsTree.exists_eq_zpow_smul (hT : T.IsTree) (hadj : PreservesAdj G T) {t : G}
    (ht : (φ t).toAdd = 1) {a : V} (ha : T.Adj a (t • a)) (hturn : t • t • a ≠ a)
    (hfix : ∀ k ∈ φ.ker, k • a = a)
    (horbit : ∀ u v, T.Adj u v → ∃ g : G, s(g • a, g • t • a) = s(u, v)) :
    (∀ v, ∃ j : ℤ, v = t ^ j • a) ∧ MulAction.stabilizer G a = φ.ker := by
  have hγ : Function.Injective fun j : ℤ => t ^ j • a := by
    refine hT.injective_of_adj_succ _ (fun i => ?_) fun i e => hturn ?_
    · show T.Adj (t ^ i • a) (t ^ (i + 1) • a)
      rw [zpow_add, zpow_one, mul_smul]
      exact hadj _ ha
    · simp only [zpow_add, mul_smul, smul_left_cancel_iff] at e
      simpa [zpow_ofNat, pow_two, mul_smul] using e
  have hg : ∀ g : G, g • a = t ^ (φ g).toAdd • a := fun g => by
    have hk : (t ^ (φ g).toAdd)⁻¹ * g ∈ φ.ker := Multiplicative.toAdd.injective (by simp [ht])
    conv_lhs => rw [← mul_inv_cancel_left (t ^ (φ g).toAdd) g, mul_smul, hfix _ hk]
  refine ⟨fun v => ?_, Subgroup.ext fun g => ⟨fun h => ?_, fun h => hfix g h⟩⟩
  · have hedge : ∀ {u w}, T.Adj u w → ∀ z ∈ s(u, w), ∃ j : ℤ, z = t ^ j • a := by
      intro u w h z hz
      obtain ⟨g, e⟩ := horbit u w h
      rw [← e, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨_, hg g⟩
      · exact ⟨_, (mul_smul g t a).symm.trans (hg (g * t))⟩
    obtain ⟨p⟩ := hT.connected.preconnected a v
    cases p.reverse with
    | nil => exact ⟨0, by simp⟩
    | cons h _ => exact hedge h _ (by simp)
  · have : t ^ (φ g).toAdd • a = t ^ (0 : ℤ) • a := by simpa [← hg] using h
    exact Multiplicative.toAdd.injective (hγ this)

end SimpleGraph
