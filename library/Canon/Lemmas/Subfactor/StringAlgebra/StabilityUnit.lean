/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Subfactor.StringAlgebra.Vertex

/-!
# Stability for the centres of the levels of a string algebra

Let `K` be a connected `Subfactor.StringGraph`.  A central element `ξ` of the level `n` of its
string algebra is a function `f` on the end points of the paths of length `n`, the vertices of one
class of the bipartition.  If `ξ` is close, in the two-norm of the trace, to a central element
`ζ` of the level `n + 2`, a function `g` on the same class, then `f (v)` is close to `g (w)`
whenever `v` and `w` are joined by a path of length two, so `f` is close to `g` and, the class
being connected by such paths, to a constant.  The number of the paths of length `n` to a vertex
`v` is `β ^ n μ (v)` up to factors bounded in `n`, which makes the constant of the estimate
independent of `n`.

## Main results

* `Subfactor.StringGraph.exists_stability_unit`: a central element of the level `n` is as close
  to the scalars as it is to the centre of the level `n + 2`, up to a constant that does not
  depend on `n`.
* `Subfactor.StringGraph.exists_apply_eq_of_forall_mul_comm`: the central elements of a level.
* `Subfactor.StringGraph.IsConnected.reflTransGen_twoStep`: in a connected graph the vertices of
  one class are joined by chains of paths of length two.
-/

open Matrix

namespace Subfactor

namespace StringGraph

variable (K : StringGraph)

/-- Two vertices joined by a path of length two. -/
def TwoStep (a b : K.V) : Prop := ∃ u, K.adj a u ∧ K.adj u b

variable {K} in
/-- Two vertices joined by a path of length two lie in the same class of the bipartition. -/
theorem TwoStep.start_iff {a b : K.V} (h : K.TwoStep a b) : K.start a ↔ K.start b := by
  obtain ⟨u, h1, h2⟩ := h
  rw [K.start_iff_not h1, K.start_iff_not (K.adj_symm h2)]

variable {K} in
/-- The end point of a path of length two is joined to itself by a path of length two. -/
theorem TwoStep.self_right {a b : K.V} (h : K.TwoStep a b) : K.TwoStep b b := by
  obtain ⟨u, -, h2⟩ := h
  exact ⟨u, K.adj_symm h2, h2⟩

/-- Every vertex is joined to itself by a path of length two, through any of its neighbours. -/
theorem twoStep_self (a : K.V) : K.TwoStep a a := by
  obtain ⟨u, hu⟩ := K.exists_adj a
  exact ⟨u, hu, K.adj_symm hu⟩

/-- In a connected graph two vertices of the same class are joined by a chain of paths of length
two. -/
theorem IsConnected.reflTransGen_twoStep (hK : K.IsConnected) {a b : K.V}
    (h : K.start a ↔ K.start b) : Relation.ReflTransGen K.TwoStep a b := by
  have key : ∀ c, Relation.ReflTransGen K.adj a c →
      ((K.start a ↔ K.start c) → Relation.ReflTransGen K.TwoStep a c) ∧
        (¬ (K.start a ↔ K.start c) → ∀ w, K.adj c w → Relation.ReflTransGen K.TwoStep a w) := by
    intro c hc
    induction hc with
    | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd Iff.rfl h⟩
    | @tail b c _ hbc ih =>
      have hb := K.start_iff_not hbc
      refine ⟨fun hac => ih.2 (fun hab => ?_) _ hbc, fun hac w hw => ?_⟩
      · have := hab.symm.trans hac
        tauto
      · have hab : K.start a ↔ K.start b := by tauto
        exact (ih.1 hab).tail ⟨_, hbc, hw⟩
  exact (key b (hK a b)).1 h

/-- The values of a function on the vertices of one class differ from its value at a vertex of
the class by a bounded multiple of its distance to a second function along the paths of length
two. -/
theorem IsConnected.exists_norm_sub_le (hK : K.IsConnected) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ v₀ v : K.V, (K.start v₀ ↔ K.start v) → ∀ (f g : K.V → ℂ) (T : ℝ),
      (∀ a b, (K.start v₀ ↔ K.start a) → K.TwoStep a b → ‖f a - g b‖ ≤ T) →
        ‖f v - f v₀‖ ≤ κ * T := by
  have key : ∀ v₀ v : K.V, Relation.ReflTransGen K.TwoStep v₀ v →
      (K.start v₀ ↔ K.start v) ∧ ∃ k : ℝ, 0 ≤ k ∧ ∀ (f g : K.V → ℂ) (T : ℝ),
        (∀ a b, (K.start v₀ ↔ K.start a) → K.TwoStep a b → ‖f a - g b‖ ≤ T) →
          ‖f v - f v₀‖ ≤ k * T := by
    intro v₀ v hv
    induction hv with
    | refl => exact ⟨Iff.rfl, 0, le_rfl, fun f g T _ => by rw [sub_self, norm_zero, zero_mul]⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, k, hk, hkT⟩ := ih
      refine ⟨hb.trans hbc.start_iff, k + 2, by positivity, fun f g T hT => ?_⟩
      have h1 := hkT f g T hT
      have h2 := hT b c hb hbc
      have h3 := hT c c (hb.trans hbc.start_iff) hbc.self_right
      calc ‖f c - f v₀‖ = ‖(f c - g c) - (f b - g c) + (f b - f v₀)‖ := by
            congr 1
            ring
        _ ≤ ‖f c - g c‖ + ‖f b - g c‖ + ‖f b - f v₀‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ T + T + k * T := add_le_add (add_le_add h3 h2) h1
        _ = (k + 2) * T := by ring
  have key' : ∀ p : K.V × K.V, ∃ k : ℝ, 0 ≤ k ∧ ((K.start p.1 ↔ K.start p.2) →
      ∀ (f g : K.V → ℂ) (T : ℝ),
        (∀ a b, (K.start p.1 ↔ K.start a) → K.TwoStep a b → ‖f a - g b‖ ≤ T) →
          ‖f p.2 - f p.1‖ ≤ k * T) := by
    intro p
    by_cases hp : K.start p.1 ↔ K.start p.2
    · obtain ⟨-, k, hk, hkT⟩ := key p.1 p.2 (hK.reflTransGen_twoStep K hp)
      exact ⟨k, hk, fun _ => hkT⟩
    · exact ⟨0, le_rfl, fun h => absurd h hp⟩
  choose k hk hkT using key'
  refine ⟨∑ p, k p, Finset.sum_nonneg fun p _ => hk p, fun v₀ v hv f g T hT => ?_⟩
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT v₀ v₀ Iff.rfl (K.twoStep_self v₀))
  exact (hkT (v₀, v) hv f g T hT).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun p _ => hk p) (Finset.mem_univ (v₀, v))) hT0)

/-- A central element of a level is diagonal, with entries that depend only on the end point of
the path. -/
theorem exists_apply_eq_of_forall_mul_comm {n : ℕ} (x : K.Level n)
    (hx : ∀ b : K.Level n, b * x = x * b) :
    ∃ f : K.V → ℂ, ∀ p q : K.Path n, x.1 p q = if p = q then f p.last else 0 := by
  have h1 : ∀ (p q : K.Path n) (h : p.last = q.last) (a r : K.Path n),
      (Matrix.single p q (1 : ℂ) * x.1) a r = (x.1 * Matrix.single p q (1 : ℂ)) a r :=
    fun p q h a r => congrFun (congrFun (congrArg Subtype.val (hx (levelUnit p q h))) a) r
  have hdiag : ∀ p r : K.Path n, r ≠ p → x.1 p r = 0 := by
    intro p r hr
    have h2 := h1 p p rfl p r
    rwa [Matrix.single_mul_apply_same, one_mul, Matrix.mul_single_apply_of_ne _ _ _ _ _ hr] at h2
  have hsame : ∀ p q : K.Path n, p.last = q.last → x.1 q q = x.1 p p := by
    intro p q h
    have h2 := h1 p q h p q
    rwa [Matrix.single_mul_apply_same, one_mul, Matrix.mul_single_apply_same, mul_one] at h2
  classical
  refine ⟨fun v => if h : ∃ p : K.Path n, p.last = v then x.1 h.choose h.choose else 0,
    fun p q => ?_⟩
  by_cases hpq : p = q
  · subst hpq
    have hex : ∃ r : K.Path n, r.last = p.last := ⟨p, rfl⟩
    rw [if_pos rfl]
    change x.1 p p = if h : ∃ r : K.Path n, r.last = p.last then x.1 h.choose h.choose else 0
    rw [dif_pos hex]
    exact hsame _ _ hex.choose_spec
  · rw [if_neg hpq]
    exact hdiag p q (Ne.symm hpq)

/-- The squared two-norm of an element of a level. -/
theorem tr_star_mul_self_ofLevel (n : ℕ) (a : K.Level n) :
    (K.tr (star (K.ofLevel n a) * K.ofLevel n a)).re =
      (K.β ^ n * K.mass)⁻¹ * ∑ p, ∑ q, K.μ p.last * Complex.normSq (a.1 q p) := by
  rw [← map_star, ← map_mul]
  change (K.levelTr n (star a * a)).re = _
  rw [levelTr_star_mul_self, Complex.ofReal_re]

/-- The levels of the string algebra are not empty. -/
theorem nonempty_path [Nonempty {v // K.start v}] (n : ℕ) : Nonempty (K.Path n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 := K.sum_μ_last n
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
  exact (mul_pos (pow_pos K.β_pos n) K.mass_pos).ne h1

/-- A sum over the paths of length `n + 2` of a function of the vertex at the step `n` and of the
end point is at least the number of the paths of length `n` to a vertex `v` times its term at a
path of length two from `v` to `w`. -/
theorem card_mul_le_sum_path_add_two (n : ℕ) (F : K.V → K.V → ℝ) (hF : ∀ a b, 0 ≤ F a b)
    {v u w : K.V} (hvu : K.adj v u) (huw : K.adj u w) :
    (Fintype.card {p : K.Path n // p.last = v} : ℝ) * F v w ≤
      ∑ r : K.Path (n + 2), F r.init.init.last r.last := by
  have h1 : ∑ r : K.Path (n + 2), F r.init.init.last r.last =
      ∑ s : K.Path n, ∑ u', if K.adj s.last u' then
        ∑ w', (if K.adj u' w' then F s.last w' else 0) else 0 := by
    rw [Path.sum_init_last (n := n + 1) fun s' w' => F s'.init.last w']
    exact Path.sum_init_last (n := n) fun s u' => ∑ w', if K.adj u' w' then F s.last w' else 0
  have h2 : ∀ s : K.Path n, (if s.last = v then F v w else 0) ≤
      ∑ u', if K.adj s.last u' then ∑ w', (if K.adj u' w' then F s.last w' else 0) else 0 := by
    intro s
    have hnn : ∀ u', 0 ≤ ∑ w', (if K.adj u' w' then F s.last w' else 0) := fun u' =>
      Finset.sum_nonneg fun w' _ => by
        split_ifs
        · exact hF _ _
        · exact le_rfl
    have hnn' : ∀ u' ∈ Finset.univ, 0 ≤ if K.adj s.last u' then
        ∑ w', (if K.adj u' w' then F s.last w' else 0) else 0 := fun u' _ => by
      split_ifs
      · exact hnn u'
      · exact le_rfl
    by_cases hs : s.last = v
    · rw [if_pos hs]
      refine le_trans ?_ (Finset.single_le_sum hnn' (Finset.mem_univ u))
      rw [if_pos (hs ▸ hvu)]
      refine le_trans ?_ (Finset.single_le_sum (f := fun w' => if K.adj u w' then F s.last w'
        else 0) (fun w' _ => by
          change 0 ≤ if K.adj u w' then F s.last w' else 0
          split_ifs
          · exact hF _ _
          · exact le_rfl) (Finset.mem_univ w))
      change F v w ≤ if K.adj u w then F s.last w else 0
      rw [if_pos huw, hs]
    · rw [if_neg hs]
      exact Finset.sum_nonneg hnn'
  rw [h1, card_path_eq_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => le_trans (le_of_eq ?_) (h2 s)
  rw [ite_mul, one_mul, zero_mul]

/-- **Stability for the centres of the levels.** For a connected graph there is a constant `C`
such that, for every `n`, a central element `ξ` of the level `n` and a central element `ζ` of the
level `n + 2`, the squared two-norm distance of `ξ` to some scalar is at most `C` times the
squared two-norm distance of `ξ` to `ζ`. -/
theorem exists_stability_unit (hK : K.IsConnected) [Nonempty {v // K.start v}] :
    ∃ C : ℝ, ∀ n, ∀ ξ ∈ K.level n, (∀ b ∈ K.level n, b * ξ = ξ * b) →
      ∀ ζ ∈ K.level (n + 2), (∀ b ∈ K.level (n + 2), b * ζ = ζ * b) →
      ∃ z : ℂ, (K.tr (star (ξ - z • 1) * (ξ - z • 1))).re ≤
        C * (K.tr (star (ξ - ζ) * (ξ - ζ))).re := by
  obtain ⟨κ, hκ, hchain⟩ := hK.exists_norm_sub_le K
  have hV : Nonempty K.V := ⟨(Classical.arbitrary {v // K.start v}).1⟩
  obtain ⟨a₀, ha₀⟩ := exists_eq_ciInf_of_finite (f := K.μ)
  have hm : 0 < ⨅ a, K.μ a := ha₀ ▸ K.μ_pos a₀
  have hmle : ∀ a, ⨅ a, K.μ a ≤ K.μ a := fun a => ciInf_le (Finite.bddBelow_range _) a
  have hleM : ∀ a, K.μ a ≤ ⨆ a, K.μ a := fun a => le_ciSup (Finite.bddAbove_range _) a
  have hM : 0 < ⨆ a, K.μ a := (K.μ_pos a₀).trans_le (hleM a₀)
  have hmass : 0 < K.mass := K.mass_pos
  refine ⟨κ ^ 2 * ((⨆ a, K.μ a) * K.β ^ 2 * K.mass / (⨅ a, K.μ a) ^ 2),
    fun n ξ hξ hξc ζ hζ hζc => ?_⟩
  obtain ⟨x, rfl⟩ := mem_level_iff.mp hξ
  obtain ⟨y, rfl⟩ := mem_level_iff.mp hζ
  have hx : ∀ b : K.Level n, b * x = x * b := fun b => K.ofLevel_injective n (by
    rw [map_mul, map_mul]
    exact hξc _ (K.ofLevel_mem_level n b))
  have hy : ∀ b : K.Level (n + 2), b * y = y * b := fun b => K.ofLevel_injective (n + 2) (by
    rw [map_mul, map_mul]
    exact hζc _ (K.ofLevel_mem_level (n + 2) b))
  obtain ⟨f, hf⟩ := K.exists_apply_eq_of_forall_mul_comm x hx
  obtain ⟨g, hg⟩ := K.exists_apply_eq_of_forall_mul_comm y hy
  obtain ⟨p₀⟩ := K.nonempty_path n
  refine ⟨f p₀.last, ?_⟩
  have hβn : 0 < K.β ^ n * K.mass := mul_pos (pow_pos K.β_pos n) hmass
  have hβn2 : 0 < K.β ^ (n + 2) * K.mass := mul_pos (pow_pos K.β_pos (n + 2)) hmass
  -- the left-hand side
  have hL : (K.tr (star (K.ofLevel n x - f p₀.last • 1) *
        (K.ofLevel n x - f p₀.last • 1))).re =
      (K.β ^ n * K.mass)⁻¹ * ∑ p : K.Path n, K.μ p.last * ‖f p.last - f p₀.last‖ ^ 2 := by
    have h1 : K.ofLevel n x - f p₀.last • 1 = K.ofLevel n (x - f p₀.last • 1) := by
      rw [map_sub, map_smul, map_one]
    rw [h1, tr_star_mul_self_ofLevel]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single p]
    · change K.μ p.last * Complex.normSq (x.1 p p - f p₀.last * (1 : Matrix _ _ ℂ) p p) = _
      rw [hf, if_pos rfl, Matrix.one_apply_eq, mul_one, Complex.normSq_eq_norm_sq]
    · intro q _ hq
      change K.μ p.last * Complex.normSq (x.1 q p - f p₀.last * (1 : Matrix _ _ ℂ) q p) = _
      rw [hf, if_neg hq, Matrix.one_apply_ne hq, mul_zero, sub_zero, map_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- the right-hand side
  have hR : (K.β ^ (n + 2) * K.mass)⁻¹ *
        ∑ r : K.Path (n + 2), K.μ r.last * ‖f r.init.init.last - g r.last‖ ^ 2 ≤
      (K.tr (star (K.ofLevel n x - K.ofLevel (n + 2) y) *
        (K.ofLevel n x - K.ofLevel (n + 2) y))).re := by
    have h1 : K.ofLevel n x - K.ofLevel (n + 2) y =
        K.ofLevel (n + 2) (K.inclSucc (n + 1) (K.inclSucc n x) - y) := by
      rw [map_sub, ofLevel_inclSucc, ofLevel_inclSucc]
    rw [h1, tr_star_mul_self_ofLevel]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (inv_pos.mpr hβn2).le
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun q => K.μ r.last *
      Complex.normSq ((K.inclSucc (n + 1) (K.inclSucc n x) - y).1 q r))
      (fun q _ => mul_nonneg (K.μ_pos _).le (Complex.normSq_nonneg _)) (Finset.mem_univ r))
    change _ = K.μ r.last * Complex.normSq
      ((K.inclSucc (n + 1) (K.inclSucc n x)).1 r r - y.1 r r)
    rw [inclSucc_apply, if_pos rfl, inclSucc_apply, if_pos rfl, hf, if_pos rfl, hg, if_pos rfl,
      Complex.normSq_eq_norm_sq]
  rw [hL]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hR (mul_nonneg (sq_nonneg κ)
    (div_nonneg (mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) hmass.le) (sq_nonneg _))))
  -- the inequality between the two sums
  set S : ℝ := ∑ r : K.Path (n + 2), K.μ r.last * ‖f r.init.init.last - g r.last‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun r _ =>
    mul_nonneg (K.μ_pos _).le (sq_nonneg _)
  set T : ℝ := Real.sqrt ((⨆ a, K.μ a) * K.β ^ 2 * K.mass / (⨅ a, K.μ a) ^ 2 *
    ((K.β ^ (n + 2) * K.mass)⁻¹ * S)) with hT
  have hT2 : T ^ 2 = (⨆ a, K.μ a) * K.β ^ 2 * K.mass / (⨅ a, K.μ a) ^ 2 *
      ((K.β ^ (n + 2) * K.mass)⁻¹ * S) :=
    Real.sq_sqrt (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) hmass.le)
      (sq_nonneg _)) (mul_nonneg (inv_pos.mpr hβn2).le hS0))
  have hstep : ∀ a b, (K.start p₀.last ↔ K.start a) → K.TwoStep a b → ‖f a - g b‖ ≤ T := by
    rintro a b ha ⟨u, hau, hub⟩
    have h1 := K.card_mul_le_sum_path_add_two n (fun a b => K.μ b * ‖f a - g b‖ ^ 2)
      (fun a b => mul_nonneg (K.μ_pos _).le (sq_nonneg _)) hau hub
    have h2 := K.le_card_path n a (ha.symm.trans p₀.start_last_iff)
    have h3 : K.β ^ n * K.μ a * (K.μ b * ‖f a - g b‖ ^ 2) ≤ (⨆ a, K.μ a) * S := by
      calc K.β ^ n * K.μ a * (K.μ b * ‖f a - g b‖ ^ 2)
          ≤ (Fintype.card {p : K.Path n // p.last = a} : ℝ) * (⨆ a, K.μ a) *
              (K.μ b * ‖f a - g b‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg (K.μ_pos _).le (sq_nonneg _))
        _ = (⨆ a, K.μ a) * ((Fintype.card {p : K.Path n // p.last = a} : ℝ) *
              (K.μ b * ‖f a - g b‖ ^ 2)) := by ring
        _ ≤ (⨆ a, K.μ a) * S := mul_le_mul_of_nonneg_left h1 hM.le
    have h4 : K.β ^ n * (⨅ a, K.μ a) ^ 2 * ‖f a - g b‖ ^ 2 ≤ (⨆ a, K.μ a) * S := by
      refine le_trans ?_ h3
      have h5 : (⨅ a, K.μ a) ^ 2 ≤ K.μ a * K.μ b := by
        rw [sq]
        exact mul_le_mul (hmle a) (hmle b) hm.le (K.μ_pos a).le
      calc K.β ^ n * (⨅ a, K.μ a) ^ 2 * ‖f a - g b‖ ^ 2
          ≤ K.β ^ n * (K.μ a * K.μ b) * ‖f a - g b‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (pow_pos K.β_pos n).le)
              (sq_nonneg _)
        _ = K.β ^ n * K.μ a * (K.μ b * ‖f a - g b‖ ^ 2) := by ring
    rw [hT]
    refine Real.le_sqrt_of_sq_le ?_
    have h6 : ‖f a - g b‖ ^ 2 ≤ (⨆ a, K.μ a) * S / (K.β ^ n * (⨅ a, K.μ a) ^ 2) := by
      rw [le_div_iff₀ (mul_pos (pow_pos K.β_pos n) (pow_pos hm 2))]
      calc ‖f a - g b‖ ^ 2 * (K.β ^ n * (⨅ a, K.μ a) ^ 2)
          = K.β ^ n * (⨅ a, K.μ a) ^ 2 * ‖f a - g b‖ ^ 2 := by ring
        _ ≤ _ := h4
    refine h6.trans (le_of_eq ?_)
    have hβ0 : K.β ≠ 0 := K.β_pos.ne'
    have hmass0 : K.mass ≠ 0 := hmass.ne'
    have hm0 : (⨅ a, K.μ a) ≠ 0 := hm.ne'
    field_simp
    ring
  have hall : ∀ p : K.Path n, ‖f p.last - f p₀.last‖ ≤ κ * T := fun p =>
    hchain p₀.last p.last (p₀.start_last_iff.trans p.start_last_iff.symm) f g T hstep
  calc (K.β ^ n * K.mass)⁻¹ * ∑ p : K.Path n, K.μ p.last * ‖f p.last - f p₀.last‖ ^ 2
      ≤ (K.β ^ n * K.mass)⁻¹ * ∑ p : K.Path n, K.μ p.last * (κ * T) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hall p) 2)
            (K.μ_pos _).le) (inv_pos.mpr hβn).le
    _ = (κ * T) ^ 2 := by
        rw [← Finset.sum_mul, K.sum_μ_last, ← mul_assoc, inv_mul_cancel₀ hβn.ne', one_mul]
    _ = _ := by rw [mul_pow, hT2, mul_assoc (κ ^ 2)]

end StringGraph

end Subfactor
