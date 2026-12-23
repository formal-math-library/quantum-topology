/-
Tubes along the edges off the maximal subtree of a fundamental shadow link.
-/
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Lemmas.Topology.FundamentalShadowLink.Slab
import Canon.Lemmas.Topology.FundamentalShadowLink.TreeWay

/-!
# Tubes along the edges off the tree

A tube along an edge off the maximal subtree follows a way through the tree. In each block it runs
on straight lines from one corner to another. It fills the triangles at both ends of the edge, and
is thin in between, around a line that no other tube uses; so the tubes are disjoint.

## Main results

* `FundamentalShadowLink.TreeFilling.nonempty_tubes`
-/

noncomputable section

open Set Topology

open scoped unitInterval

namespace FundamentalShadowLink

/-- Points of the triangle whose coordinates differ from those of all the others. -/
theorem exists_labels (ι : Type*) [Finite ι] : ∃ (A : ι → stdSimplex ℝ (Fin 3)) (ε : I),
    0 < (ε : ℝ) ∧ (ε : ℝ) < 1 ∧ (∀ i l, 0 < (A i).1 l ∧ (A i).1 l + ε < 3 / 4) ∧
      ∀ i j k l, |(A i).1 k - (A j).1 l| ≤ 2 * ε → i = j := by
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  have hK : (0 : ℝ) < 30 * (n + 1) := by positivity
  let z : ι → Fin 3 → ℤ := fun i => ![(f i : ℕ) + 1, (f i : ℕ) + 1, -2 * ((f i : ℕ) + 1)]
  have hz : ∀ i l, -2 * (n : ℤ) ≤ z i l ∧ z i l ≤ n := fun i l => by
    have := (f i).2
    fin_cases l <;> simp [z] <;> omega
  have hz' : ∀ i j k l, z i k = z j l → i = j := fun i j k l h => by
    refine f.injective (Fin.ext ?_)
    fin_cases k <;> fin_cases l <;> simp [z] at h <;> omega
  have hb : ∀ i l, -(1 / 5) ≤ 3 * (z i l : ℝ) / (30 * (n + 1)) ∧
      3 * (z i l : ℝ) / (30 * (n + 1)) ≤ 1 / 10 := fun i l => by
    have h₁ : -2 * (n : ℝ) ≤ z i l := by exact_mod_cast (hz i l).1
    have h₂ : (z i l : ℝ) ≤ n := by exact_mod_cast (hz i l).2
    rw [le_div_iff₀ hK, div_le_iff₀ hK]
    constructor <;> linarith
  have hε : 1 / (30 * ((n : ℝ) + 1)) ≤ 1 / 30 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  refine ⟨fun i => ⟨fun l => 1 / 3 + 3 * z i l / (30 * (n + 1)), fun l => by linarith [hb i l], ?_⟩,
    ⟨1 / (30 * (n + 1)), (one_div_pos.2 hK).le, by linarith⟩, one_div_pos.2 hK,
    hε.trans_lt (by norm_num), fun i l => ?_, fun i j k l h => hz' i j k l ?_⟩
  · rw [Fin.sum_univ_three]
    simp [z]
    field_simp
    ring
  · show 0 < 1 / 3 + 3 * (z i l : ℝ) / (30 * (n + 1)) ∧
      1 / 3 + 3 * (z i l : ℝ) / (30 * (n + 1)) + 1 / (30 * (n + 1)) < 3 / 4
    constructor <;> linarith [hb i l]
  · replace h : |(1 / 3 + 3 * (z i k : ℝ) / (30 * (n + 1))) -
      (1 / 3 + 3 * (z j l : ℝ) / (30 * (n + 1)))| ≤ 2 * (1 / (30 * (n + 1))) := h
    rw [add_sub_add_left_eq_sub, ← sub_div, abs_div, abs_of_pos hK, ← div_eq_mul_one_div,
      div_le_div_iff_of_pos_right hK] at h
    have h₁ : |3 * z i k - 3 * z j l| ≤ 2 := by exact_mod_cast h
    rw [abs_le] at h₁
    omega

/-- The triangle drawn together towards the point `A`. -/
def squash (s : I) (A w : stdSimplex ℝ (Fin 3)) : stdSimplex ℝ (Fin 3) :=
  ⟨fun l => (1 - s) * A.1 l + s * w.1 l, fun l => add_nonneg
    (mul_nonneg (by linarith [s.2.2]) (A.2.1 l)) (mul_nonneg s.2.1 (w.2.1 l)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, A.2.2, w.2.2]
    ring⟩

/-- The thickness of a tube along a way of length `n`: it is `ε` but for the first quarter of the
first block and the last quarter of the last one. -/
def thickness (n : ℕ) (ε t : I) : I :=
  ⟨max ε (1 - 4 * (n + 1) * min (t : ℝ) (1 - t)), le_max_of_le_left ε.2.1, max_le ε.2.2 (by
    have := le_min t.2.1 (sub_nonneg.2 t.2.2)
    have : 0 ≤ 4 * ((n : ℝ) + 1) * min (t : ℝ) (1 - t) := by positivity
    linarith)⟩

/-- The thickness is positive. -/
theorem thickness_pos {n : ℕ} {ε t : I} (hε : 0 < (ε : ℝ)) : 0 < (thickness n ε t : ℝ) :=
  lt_max_of_lt_left hε

/-- The tube is wide at the first end. -/
theorem thickness_zero (n : ℕ) (ε : I) : thickness n ε 0 = 1 :=
  Subtype.ext (by simp [thickness, ε.2.2])

/-- The tube is wide at the second end. -/
theorem thickness_one (n : ℕ) (ε : I) : thickness n ε 1 = 1 :=
  Subtype.ext (by simp [thickness, ε.2.2])

/-- The tube is not wide between its ends. -/
theorem thickness_lt_one {n : ℕ} {ε t : I} (hε : (ε : ℝ) < 1) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (thickness n ε t : ℝ) < 1 := by
  have h : 0 < min (t : ℝ) (1 - t) := lt_min (unitInterval.pos_iff_ne_zero.2 h₀)
    (sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 h₁))
  refine max_lt hε ?_
  have : 0 < 4 * ((n : ℝ) + 1) * min (t : ℝ) (1 - t) := by positivity
  linarith

/-- The wide triangle is the whole triangle. -/
theorem squash_one (A w : stdSimplex ℝ (Fin 3)) : squash 1 A w = w :=
  Subtype.ext (funext fun l => by simp [squash])

/-- Drawing the triangle together is injective. -/
theorem squash_injective {s : I} (hs : 0 < (s : ℝ)) {A w w' : stdSimplex ℝ (Fin 3)}
    (h : squash s A w = squash s A w') : w = w' := by
  refine Subtype.ext (funext fun l => ?_)
  have h₁ := congrArg (fun x : stdSimplex ℝ (Fin 3) => x.1 l) h
  exact mul_left_cancel₀ hs.ne' (add_left_cancel h₁)

/-- The points that are reached by drawing the triangle together. -/
theorem exists_squash_eq {s : I} (hs : 0 < (s : ℝ)) {A y : stdSimplex ℝ (Fin 3)}
    (h : ∀ l, (1 - s) * A.1 l < y.1 l) : ∃ w, (∀ l, 0 < w.1 l) ∧ squash s A w = y := by
  have h₁ : ∀ l, 0 < (y.1 l - (1 - s) * A.1 l) / s := fun l => div_pos (sub_pos.2 (h l)) hs
  refine ⟨⟨fun l => (y.1 l - (1 - s) * A.1 l) / s, fun l => (h₁ l).le, ?_⟩, h₁,
    Subtype.ext (funext fun l => ?_)⟩
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, y.2.2, A.2.2,
      div_eq_one_iff_eq hs.ne']
    ring
  · show (1 - s) * A.1 l + s * ((y.1 l - (1 - s) * A.1 l) / s) = y.1 l
    rw [mul_div_cancel₀ _ hs.ne']
    ring

/-- The time on a way of length `n` when the time in the block `m` is `r`. -/
def clock {n : ℕ} (m : Fin (n + 1)) (r : I) : I :=
  ⟨((m : ℕ) + r) / (n + 1), by
    have h : ((m : ℕ) : ℝ) + 1 ≤ n + 1 := by exact_mod_cast m.2
    have hn : (0 : ℝ) < n + 1 := by positivity
    exact ⟨div_nonneg (add_nonneg (Nat.cast_nonneg _) r.2.1) hn.le,
      (div_le_one hn).2 (by linarith [r.2.2])⟩⟩

/-- The time on the way in terms of that in the block. -/
theorem clock_eq_iff {n : ℕ} {m : Fin (n + 1)} {r t : I} :
    clock m r = t ↔ ((m : ℕ) + r : ℝ) = (n + 1) * t := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [← Subtype.coe_inj, clock, div_eq_iff hn, mul_comm]

/-- The time on the way depends continuously on that in the block. -/
theorem continuous_clock {n : ℕ} : Continuous fun x : Fin (n + 1) × I => clock x.1 x.2 := by
  refine Continuous.subtype_mk (Continuous.div_const (Continuous.add ?_ (by fun_prop)) _) _
  exact (continuous_of_discreteTopology (f := fun m : Fin (n + 1) => ((m : ℕ) : ℝ))).comp
    continuous_fst

/-- The thickness is continuous in time. -/
theorem continuous_thickness (n : ℕ) (ε : I) : Continuous (thickness n ε) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- Drawing the triangle together is continuous. -/
theorem continuous_squash (A : stdSimplex ℝ (Fin 3)) :
    Continuous fun x : I × stdSimplex ℝ (Fin 3) => squash x.1 A x.2 := by
  refine Continuous.subtype_mk (continuous_pi fun l => ?_) _
  have h : Continuous fun x : I × stdSimplex ℝ (Fin 3) => x.2.1 l :=
    (continuous_apply l).comp (continuous_subtype_val.comp continuous_snd)
  fun_prop

namespace TreeFilling

variable {g : ℕ} {D : FundamentalShadowLink g} {F : D.TreeFilling} {e : F.Edge} (W : F.Way e)

namespace Way

/-- The corner where the way leaves a vertex. -/
def exit (m : ℕ) : Fin g × Fin 4 := (W.vertex m, W.perm m (W.side m).succ)

/-- The point of the way in the block at the vertex `m`. -/
def point (m : ℕ) (r : I) (y : stdSimplex ℝ (Fin 3)) : Block :=
  permBlock (W.perm m) (cross (W.side m) r y)

/-- The point is continuous in time and place. -/
theorem continuous_point (m : ℕ) :
    Continuous fun x : I × stdSimplex ℝ (Fin 3) => W.point m x.1 x.2 :=
  (continuous_permBlock _).comp (continuous_cross _)

variable {W} {m : ℕ} {r : I} {y : stdSimplex ℝ (Fin 3)}

/-- Where the way enters the next vertex. -/
theorem enter_succ (hm : m < W.length) :
    (W.vertex (m + 1), W.perm (m + 1) 0) = D.partner (W.exit m) := by
  refine Prod.ext (W.vertex_succ m hm) ?_
  rw [W.perm_succ m hm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  exact D.gluing_apply (W.exit m)

/-- The point at the end of a block is glued to the point at the beginning of the next. -/
theorem permBlock_point_one (hm : m < W.length) :
    permBlock (D.gluing (W.exit m)) (W.point m 1 y) = W.point (m + 1) 0 y := by
  rw [point, point, cross_stop, cross_start, W.perm_succ m hm]
  rfl

/-- The corners that the way touches. -/
theorem point_eq_two_thirds {k : Fin 4} (h : (W.point m r y).1 k = 2 / 3) :
    k = W.perm m 0 ∧ r = 0 ∨ k = (W.exit m).2 ∧ r = 1 := by
  obtain ⟨k, rfl⟩ := (W.perm m).surjective k
  rw [point, permBlock_apply] at h
  exact (cross_eq_two_thirds h).imp (And.imp_left (congrArg _)) (And.imp_left (congrArg _))

/-- The way leaves a block through a triangle. -/
theorem point_one_exit : (W.point m 1 y).1 (W.exit m).2 = 2 / 3 := by
  rw [point, exit, permBlock_apply, cross_same, shift]
  simp

/-- It enters a block through a triangle. -/
theorem point_zero_enter : (W.point m 0 y).1 (W.perm m 0) = 2 / 3 := by
  rw [point, permBlock_apply, cross_zero, shift]
  simp

/-- The way ends off the tree. -/
theorem exit_notMem : W.exit W.length ∉ F.tree := fun h => by
  have h₁ := F.partner_mem _ h
  rw [exit, W.last, D.partner_partner] at h₁
  exact e.2.1 h₁

/-- The way goes on from block to block. -/
theorem map_point_one (hm : m < W.length) :
    F.map (W.vertex m) (W.point m 1 y) = F.map (W.vertex (m + 1)) (W.point (m + 1) 0 y) :=
  (F.map_eq_map_iff _ _ _ _).2 (Or.inr ⟨(W.exit m).2, W.mem_tree m hm, point_one_exit,
    W.vertex_succ m hm, (permBlock_point_one hm).symm⟩)

/-- **The points of the blocks over a point of the way** lie on the way, at the same time. -/
theorem exists_point_eq (hm : m ≤ W.length) {u : Fin g} {p : Block}
    (h : F.map (W.vertex m) (W.point m r y) = F.map u p) :
    ∃ m' ≤ W.length, ∃ r' : I, (m' + r' : ℝ) = m + r ∧ u = W.vertex m' ∧ p = W.point m' r' y := by
  rcases (F.map_eq_map_iff _ _ _ _).1 h with ⟨rfl, rfl⟩ | ⟨i, hi, h₁, rfl, rfl⟩
  · exact ⟨m, hm, r, rfl, rfl, rfl⟩
  · rcases point_eq_two_thirds h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases m with _ | m
      · exact absurd (W.first ▸ hi) e.2.1
      · refine ⟨m, by omega, 1, by push_cast; ring, ?_, ?_⟩
        · rw [enter_succ hm, D.partner_partner]
          rfl
        · rw [enter_succ hm, D.gluing_partner, ← permBlock_point_one hm, ← permBlock_mul,
            inv_mul_cancel]
          rfl
    · have h₂ : m < W.length := hm.lt_of_ne fun h => exit_notMem (W := W) (h ▸ hi)
      exact ⟨m + 1, h₂, 0, by push_cast; ring, (W.vertex_succ m h₂).symm, permBlock_point_one h₂⟩

variable (W) in
/-- Every time on the whole way is a time in one of its blocks. -/
theorem exists_time (t : I) : ∃ m ≤ W.length, ∃ r : I, (m + r : ℝ) = (W.length + 1) * t := by
  have h₀ : 0 ≤ (W.length + 1) * (t : ℝ) := mul_nonneg (by positivity) t.2.1
  have h₁ : (W.length + 1) * (t : ℝ) ≤ W.length + 1 :=
    mul_le_of_le_one_right (by positivity) t.2.2
  rcases le_total ((W.length : ℝ)) ((W.length + 1) * t) with h | h
  · exact ⟨W.length, le_rfl, ⟨(W.length + 1) * t - W.length, by linarith, by linarith⟩, by simp⟩
  · refine ⟨⌊(W.length + 1) * (t : ℝ)⌋₊, Nat.floor_le_of_le h,
      ⟨(W.length + 1) * t - ⌊(W.length + 1) * (t : ℝ)⌋₊, sub_nonneg.2 (Nat.floor_le h₀), ?_⟩,
      by simp⟩
    linarith [Nat.lt_floor_add_one ((W.length + 1) * (t : ℝ))]

/-- At the passage from block to block both places agree. -/
theorem map_point_eq {m' : ℕ} {r' : I} (hm : m ≤ W.length) (hm' : m' ≤ W.length)
    (h : (m + r : ℝ) = m' + r') :
    F.map (W.vertex m) (W.point m r y) = F.map (W.vertex m') (W.point m' r' y) := by
  wlog hmm : m ≤ m' generalizing m m' r r'
  · exact (this hm' hm h.symm (le_of_not_ge hmm)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmm
  push_cast at h
  have hk : (k : ℝ) ≤ 1 := by linarith [r.2.2, r'.2.1]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    have : k ≤ 1 := by exact_mod_cast hk
    omega
  · obtain rfl : r = r' := Subtype.ext (by push_cast at h; linarith)
    rfl
  · push_cast at h
    obtain rfl : r = 1 := Subtype.ext (by
      have := r.2.2
      have := r'.2.1
      show (r : ℝ) = 1
      linarith)
    obtain rfl : r' = 0 := Subtype.ext (by
      show (r' : ℝ) = 0
      have : ((1 : I) : ℝ) = 1 := rfl
      linarith)
    exact map_point_one hm'

variable (W) in
/-- **The triangles along the way**, one for each time. -/
theorem exists_sweep : ∃ X : C(I × stdSimplex ℝ (Fin 3), Block), ∀ m ≤ W.length, ∀ (r t : I) (y),
    (m + r : ℝ) = (W.length + 1) * t → X (t, y) = F.map (W.vertex m) (W.point m r y) := by
  let q : C(Fin (W.length + 1) × I × stdSimplex ℝ (Fin 3), I × stdSimplex ℝ (Fin 3)) :=
    { toFun := fun x => (clock x.1 x.2.1, x.2.2)
      continuous_toFun := (continuous_clock.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (by fun_prop) }
  let b : C(Fin (W.length + 1) × I × stdSimplex ℝ (Fin 3), Block) :=
    { toFun := fun x => F.map (W.vertex x.1) (W.point x.1 x.2.1 x.2.2)
      continuous_toFun := continuous_prod_of_discrete_left.2 fun m =>
        (F.map (W.vertex m)).continuous.comp (W.continuous_point m) }
  have hq : IsQuotientMap q := .of_compact_t2 q.continuous fun x => by
    obtain ⟨m, hm, r, h⟩ := W.exists_time x.1
    exact ⟨(⟨m, Nat.lt_succ_of_le hm⟩, r, x.2), Prod.ext (clock_eq_iff.2 h) rfl⟩
  have hb : Function.FactorsThrough b q := fun x x' h => by
    obtain ⟨m, r, y⟩ := x
    obtain ⟨m', r', y'⟩ := x'
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    refine map_point_eq (Nat.le_of_lt_succ m.2) (Nat.le_of_lt_succ m'.2) ?_
    rw [clock_eq_iff.1 h, clock_eq_iff.1 (rfl : clock m' r' = _)]
  refine ⟨hq.lift b hb, fun m hm r t y h => ?_⟩
  have h₁ : q (⟨m, Nat.lt_succ_of_le hm⟩, r, y) = (t, y) := Prod.ext (clock_eq_iff.2 h) rfl
  rw [← h₁]
  exact congrArg (fun f => f (⟨m, Nat.lt_succ_of_le hm⟩, r, y)) (hq.lift_comp b hb)

/-- The order of the corners changes its parity with the layer. -/
theorem sign_perm_eq_iff (hm : m ≤ W.length) : Equiv.Perm.sign (W.perm m) =
    Equiv.Perm.sign (W.perm 0) ↔ F.layer (W.vertex m) = F.layer (W.vertex 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ : F.layer (W.vertex (m + 1)) = D.flipLayer (W.exit m) (F.layer (W.vertex m)) :=
      W.vertex_succ m hm ▸ F.layer_partner _ (W.mem_tree m hm)
    have h₂ : Equiv.Perm.sign (W.perm (m + 1)) =
        -(Equiv.Perm.sign (D.gluing (W.exit m)) * Equiv.Perm.sign (W.perm m)) := by
      rw [W.perm_succ m hm, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (Fin.succ_ne_zero _).symm, mul_neg_one]
      rfl
    have h₃ : ∀ (a b c : ℤˣ) (x y : Bool), (b = c ↔ x = y) →
        (-(a * b) = c ↔ (if a = 1 then !x else x) = y) := by decide
    rw [h₁, h₂]
    exact h₃ _ _ _ _ _ (ih (by omega))

/-- The corners that the way does not join keep their coordinates. -/
theorem exists_point_apply_eq {c : Fin 4} (h : c ≠ W.perm m 0) (h' : c ≠ (W.exit m).2) :
    ∃ l, (W.point m r y).1 c = y.1 l / 3 := by
  obtain ⟨k, rfl⟩ := (W.perm m).surjective c
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 ((W.perm m).injective.ne_iff.1 h)
  refine ⟨l, ?_⟩
  rw [point, permBlock_apply, cross_of_ne]
  rintro rfl
  exact h' rfl

/-- The way along one edge does not touch the ends of another. -/
theorem exists_point_apply_eq_of_ne {e' : F.Edge} (he : e ≠ e') (hm : m ≤ W.length) {c : Fin 4}
    (hc : (W.vertex m, c) = e'.1 ∨ (W.vertex m, c) = D.partner e'.1) :
    ∃ l, (W.point m r y).1 c = y.1 l / 3 := by
  have h₀ : (W.vertex m, c) ∉ F.tree := fun h => by
    rcases hc with hc | hc
    · exact e'.2.1 (hc ▸ h)
    · exact e'.2.1 (D.partner_partner e'.1 ▸ F.partner_mem _ (hc ▸ h))
  have h₁ : e.1 ≠ D.partner e'.1 := fun h => by
    have h₂ := e.2.2
    rw [h, D.partner_partner] at h₂
    exact lt_asymm h₂ e'.2.2
  have h₂ : (W.vertex m, c) ≠ e.1 := fun h => by
    rcases hc with hc | hc
    · exact he (Subtype.ext (h.symm.trans hc))
    · exact h₁ (h.symm.trans hc)
  have h₃ : (W.vertex m, c) ≠ D.partner e.1 := fun h => by
    rcases hc with hc | hc
    · exact h₁ (by rw [← hc, h, D.partner_partner])
    · have h₄ := congrArg D.partner (h.symm.trans hc)
      rw [D.partner_partner, D.partner_partner] at h₄
      exact he (Subtype.ext h₄)
  refine exists_point_apply_eq ?_ ?_
  · rintro rfl
    rcases m with _ | m
    · exact h₂ W.first
    · exact h₀ (enter_succ hm ▸ F.partner_mem _ (W.mem_tree m hm))
  · rintro rfl
    rcases hm.lt_or_eq with h | rfl
    · exact h₀ (W.mem_tree m h)
    · exact h₃ W.last

variable (W) in
/-- A point of the way that lies near the line of `A`, or in a block at an end of the edge near this
end. -/
def IsSlim (A : stdSimplex ℝ (Fin 3)) (ε : ℝ) (m : ℕ) (r : I) (y : stdSimplex ℝ (Fin 3)) : Prop :=
  (∀ l, |y.1 l - A.1 l| ≤ ε) ∨ ∃ c, ((W.vertex m, c) = e.1 ∨ (W.vertex m, c) = D.partner e.1) ∧
    1 / 2 ≤ (W.point m r y).1 c

/-- **Slim tubes on different lines are disjoint.** -/
theorem eq_of_point_eq {e' : F.Edge} {W' : F.Way e'} {m' : ℕ} {r' : I}
    {y' A A' : stdSimplex ℝ (Fin 3)} {ε : ℝ} (hA : ∀ l, A.1 l + ε < 3 / 4)
    (hA' : ∀ l, A'.1 l + ε < 3 / 4) (hAA : ∀ k l, |A.1 k - A'.1 l| ≤ 2 * ε → e = e')
    (hm : m ≤ W.length) (hm' : m' ≤ W'.length) (h : W.IsSlim A ε m r y)
    (h' : W'.IsSlim A' ε m' r' y') (hv : W.vertex m = W'.vertex m')
    (hp : W.point m r y = W'.point m' r' y') : e = e' := by
  by_contra he
  rcases h with h | ⟨c, hc, hc'⟩
  · rcases h' with h' | ⟨c, hc, hc'⟩
    · have key : ∀ a b a' b' : Fin 4, (∃ c, (c ≠ a ∧ c ≠ b) ∧ c ≠ a' ∧ c ≠ b') ∨
          ∀ c, (c ≠ a ∧ c ≠ b) ∨ c ≠ a' ∧ c ≠ b' := by decide
      rcases key (W.perm m 0) (W.exit m).2 (W'.perm m' 0) (W'.exit m').2 with
        ⟨c, h₁, h₂⟩ | h₁
      · obtain ⟨k, hk⟩ := exists_point_apply_eq (W := W) (r := r) (y := y) h₁.1 h₁.2
        obtain ⟨l, hl⟩ := exists_point_apply_eq (W := W') (r := r') (y := y') h₂.1 h₂.2
        rw [← hp, hk] at hl
        refine he (hAA k l ?_)
        have h₃ := abs_le.1 (h k)
        have h₄ := abs_le.1 (h' l)
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · have h₂ : ∀ c, (W.point m r y).1 c < 1 / 4 := fun c => by
          rcases h₁ c with h₁ | h₁
          · obtain ⟨k, hk⟩ := exists_point_apply_eq (W := W) (r := r) (y := y) h₁.1 h₁.2
            linarith [abs_le.1 (h k), hA k]
          · obtain ⟨k, hk⟩ := exists_point_apply_eq (W := W') (r := r') (y := y') h₁.1 h₁.2
            rw [hp]
            linarith [abs_le.1 (h' k), hA' k]
        have h₃ := (W.point m r y).2.2
        rw [Fin.sum_univ_four] at h₃
        linarith [h₂ 0, h₂ 1, h₂ 2, h₂ 3]
    · obtain ⟨l, hl⟩ := exists_point_apply_eq_of_ne (W := W) (r := r) (y := y) he hm (hv ▸ hc)
      have : y.1 l ≤ 1 := stdSimplex.le_one y l
      rw [← hp, hl] at hc'
      linarith
  · obtain ⟨l, hl⟩ := exists_point_apply_eq_of_ne (W := W') (r := r') (y := y') (Ne.symm he) hm'
      (hv ▸ hc)
    have : y'.1 l ≤ 1 := stdSimplex.le_one y' l
    rw [hp, hl] at hc'
    linarith

/-- The thin part of the tube is slim, and so are its ends. -/
theorem isSlim_squash (hm : m ≤ W.length) {t : I} (h : (m + r : ℝ) = (W.length + 1) * t) (ε : I)
    (A w : stdSimplex ℝ (Fin 3)) :
    W.IsSlim A ε m r (squash (thickness W.length ε t) A w) := by
  set y := squash (thickness W.length ε t) A w
  have hy := y.2.1 (W.side m)
  have hn : (m : ℝ) ≤ W.length := by exact_mod_cast hm
  rcases max_choice (ε : ℝ) (1 - 4 * (W.length + 1) * min (t : ℝ) (1 - t)) with h₁ | h₁
  · refine Or.inl fun l => ?_
    have h₂ : y.1 l - A.1 l = ε * (w.1 l - A.1 l) := by
      show (1 - max (ε : ℝ) _) * A.1 l + max (ε : ℝ) _ * w.1 l - A.1 l = _
      rw [h₁]
      ring
    rw [h₂, abs_mul, abs_of_nonneg ε.2.1]
    refine mul_le_of_le_one_right ε.2.1 (abs_le.2 ?_)
    have h₃ : w.1 l ≤ 1 := stdSimplex.le_one w l
    have h₄ : A.1 l ≤ 1 := stdSimplex.le_one A l
    constructor <;> linarith [w.2.1 l, A.2.1 l]
  · have h₂ := h₁ ▸ le_max_left (ε : ℝ) (1 - 4 * (W.length + 1) * min (t : ℝ) (1 - t))
    have hε := ε.2.1
    refine Or.inr ?_
    rcases min_choice (t : ℝ) (1 - t) with h₃ | h₃ <;> rw [h₃] at h₂
    · obtain rfl : m = 0 := by
        by_contra h₄
        have : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h₄
        linarith [r.2.1]
      refine ⟨W.perm 0 0, Or.inl W.first, ?_⟩
      rw [point, permBlock_apply, cross_zero, shift]
      push_cast at h
      have : (r : ℝ) * (2 / 3 - y.1 (W.side 0) / 3) ≤ r * (2 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) r.2.1
      linarith
    · obtain rfl : m = W.length := by
        by_contra h₄
        have : (m : ℝ) + 1 ≤ W.length := by exact_mod_cast lt_of_le_of_ne hm h₄
        linarith [r.2.2]
      refine ⟨(W.exit W.length).2, Or.inr W.last, ?_⟩
      show _ ≤ (permBlock _ _).1 (W.perm _ _)
      rw [permBlock_apply, cross_same, shift]
      have : 0 ≤ (1 - (r : ℝ)) * (y.1 (W.side W.length) / 3) :=
        mul_nonneg (by linarith [r.2.2]) (by linarith)
      linarith

/-- The point of the way and the time are determined by the point of the block. -/
theorem point_injective {r' : I} {y' : stdSimplex ℝ (Fin 3)} (h : W.point m r y = W.point m r' y') :
    r = r' ∧ y = y' := by
  have h₁ : cross (W.side m) r y = cross (W.side m) r' y' := Subtype.ext (funext fun k => by
    have := congrArg (fun q : Block => q.1 (W.perm m k)) h
    simpa only [point, permBlock_apply] using this)
  have h₂ := congrArg (progress (W.side m)) h₁
  have h₃ := congrArg (lane (W.side m)) h₁
  rw [progress_cross, progress_cross] at h₂
  rw [lane_cross, lane_cross] at h₃
  exact ⟨h₂, Subtype.ext h₃⟩

/-- On the lines inside the triangle no coordinate vanishes. -/
theorem point_pos (hy : ∀ l, 0 < y.1 l) (k : Fin 4) : 0 < (W.point m r y).1 k := by
  obtain ⟨k, rfl⟩ := (W.perm m).surjective k
  rw [point, permBlock_apply]
  have h := shift_mem (a := W.side m) (r := r) (y := y)
  refine Fin.cases ?_ (fun l => ?_) k
  · rw [cross_zero]
    linarith [hy (W.side m)]
  · rw [cross_succ]
    split_ifs <;> linarith [hy l]

end Way

/-- **There are tubes along the edges off the tree.** -/
theorem nonempty_tubes (F : D.TreeFilling) : Nonempty F.Tubes := by
  obtain ⟨W⟩ : Nonempty (∀ e : F.Edge, F.Way e) := ⟨fun e => Classical.choice (F.nonempty_way e)⟩
  choose X hX using fun e => (W e).exists_sweep
  obtain ⟨A, ε, hε, hε', hA, hAA⟩ := exists_labels F.Edge
  obtain ⟨y, hy⟩ : ∃ y : F.Edge → stdSimplex ℝ (Fin 3) → I → stdSimplex ℝ (Fin 3),
      ∀ e w t, y e w t = squash (thickness (W e).length ε t) (A e) w := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨tube, ht⟩ : ∃ tube : C(F.Edge × stdSimplex ℝ (Fin 3) × I, Block),
      ∀ e w t, tube (e, w, t) = X e (t, y e w t) :=
    ⟨{ toFun := fun x => X x.1 (x.2.2, y x.1 x.2.1 x.2.2)
       continuous_toFun := continuous_prod_of_discrete_left.2 fun e => by
        simp only [hy]
        exact (X e).continuous.comp (continuous_snd.prodMk ((continuous_squash (A e)).comp
          (((continuous_thickness _ ε).comp continuous_snd).prodMk continuous_fst))) },
      fun _ _ _ => rfl⟩
  -- the tube in the blocks
  have h₁ : ∀ e w (t : I), ∃ m ≤ (W e).length, ∃ r : I, (m + r : ℝ) = ((W e).length + 1) * t ∧
      tube (e, w, t) = F.map ((W e).vertex m) ((W e).point m r (y e w t)) := fun e w t => by
    obtain ⟨m, hm, r, h⟩ := (W e).exists_time t
    exact ⟨m, hm, r, h, (ht _ _ _).trans (hX e m hm r t _ h)⟩
  have h₂ : ∀ e w (t : I) u p, tube (e, w, t) = F.map u p → ∃ m ≤ (W e).length, ∃ r : I,
      (m + r : ℝ) = ((W e).length + 1) * t ∧ u = (W e).vertex m ∧
        p = (W e).point m r (y e w t) := fun e w t u p h => by
    obtain ⟨m, hm, r, h₃, h₄⟩ := h₁ e w t
    obtain ⟨m', hm', r', h₅, h₆⟩ := Way.exists_point_eq hm (h₄ ▸ h)
    exact ⟨m', hm', r', h₅.trans h₃, h₆⟩
  refine ⟨{
    start := fun e => (W e).perm 0
    stop := fun e => (W e).perm (W e).length * Equiv.swap 0 ((W e).side (W e).length).succ
    start_zero := fun e => congrArg Prod.snd (W e).first
    stop_zero := fun e => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact congrArg Prod.snd (W e).last
    sign_eq_iff := fun e => by
      have h₃ : ∀ (a b : ℤˣ) (x y : Bool), (b = a ↔ y = x) → (a = -b ↔ x ≠ y) := by decide
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Fin.succ_ne_zero _).symm, mul_neg_one,
        ← congrArg Prod.fst (W e).first, ← congrArg Prod.fst (W e).last]
      exact h₃ _ _ _ _ (Way.sign_perm_eq_iff le_rfl)
    tube := tube
    injective_tube := ?_
    tube_zero := fun e w => ?_
    tube_one := fun e w => ?_
    tube_mem_boundary_iff := fun e w t => ?_
    isOpen_image := ?_ }⟩
  · rintro ⟨e, w, t⟩ ⟨e', w', t'⟩ h
    obtain ⟨m, hm, r, hr, h₃⟩ := h₁ e w t
    obtain ⟨m', hm', r', hr', hv, hp⟩ := h₂ e' w' t' _ _ (h.symm.trans h₃)
    obtain rfl : e = e' := Way.eq_of_point_eq (fun l => (hA e l).2) (fun l => (hA e' l).2)
      (hAA e e') hm hm' (hy e w t ▸ Way.isSlim_squash hm hr ε _ _)
      (hy e' w' t' ▸ Way.isSlim_squash hm' hr' ε _ _) hv hp
    obtain rfl := (W e).vertex_inj m hm m' hm' hv
    obtain ⟨rfl, h₄⟩ := Way.point_injective hp
    obtain rfl : t = t' := Subtype.ext (mul_left_cancel₀ (by positivity) (hr.symm.trans hr'))
    rw [hy, hy] at h₄
    rw [squash_injective (thickness_pos hε) h₄]
  · rw [ht, hX e 0 (Nat.zero_le _) 0 0 _ (by simp), hy, thickness_zero, squash_one, Way.point,
      cross_start, ← congrArg Prod.fst (W e).first]
  · rw [ht, hX e _ le_rfl 1 1 _ (by simp), hy, thickness_one, squash_one, Way.point,
      cross_stop, ← congrArg Prod.fst (W e).last]
    rfl
  · constructor
    · intro h
      obtain ⟨m, hm, r, hr, h₃⟩ := h₁ e w t
      rw [h₃, F.map_mem_boundary_iff] at h
      rcases h with ⟨k, hk⟩ | ⟨i, hi, hi'⟩
      · by_contra! h
        refine (Way.point_pos (fun l => ?_) k).ne' hk
        rw [hy]
        exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 (thickness_lt_one hε' h.1 h.2))
          (hA e l).1) (mul_nonneg (thickness _ ε t).2.1 (w.2.1 l))
      · have hn : ((W e).length : ℝ) + 1 ≠ 0 := by positivity
        rcases Way.point_eq_two_thirds hi' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases m with _ | m
          · exact Or.inl (Subtype.ext (mul_left_cancel₀ hn (hr.symm.trans (by simp))))
          · exact absurd (Way.enter_succ hm ▸ F.partner_mem _ ((W e).mem_tree m hm)) hi
        · rcases hm.lt_or_eq with h | rfl
          · exact absurd ((W e).mem_tree m h) hi
          · exact Or.inr (Subtype.ext (mul_left_cancel₀ hn (hr.symm.trans (by simp))))
    · rintro (rfl | rfl)
      · rw [ht, hX e 0 (Nat.zero_le _) 0 0 _ (by simp), F.map_mem_boundary_iff]
        exact Or.inr ⟨_, (W e).first ▸ e.2.1, Way.point_zero_enter⟩
      · rw [ht, hX e _ le_rfl 1 1 _ (by simp), F.map_mem_boundary_iff]
        exact Or.inr ⟨_, Way.exit_notMem, Way.point_one_exit⟩
  · have hQ : IsQuotientMap fun x : Fin g × Block => F.map x.1 x.2 :=
      .of_compact_t2 (continuous_prod_of_discrete_left.2 fun v => (F.map v).continuous) fun q => by
        obtain ⟨v, p, h⟩ := F.exists_map_eq q
        exact ⟨(v, p), h⟩
    rw [← hQ.isOpen_preimage]
    let x : F.Edge → ℕ → Fin g × Block → Block := fun e m q => permBlock ((W e).perm m)⁻¹ q.2
    have hU : (fun x : Fin g × Block => F.map x.1 x.2) ⁻¹' (tube '' {x | ∀ k, 0 < x.2.1.1 k}) =
        ⋃ (e : F.Edge) (m : Fin ((W e).length + 1)), {q | q.1 = (W e).vertex m ∧ ∀ l,
          (1 - thickness (W e).length ε (clock m (progress ((W e).side m) (x e m q)))) * (A e).1 l <
            lane ((W e).side m) (x e m q) l} := by
      ext ⟨u, p⟩
      simp only [mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨⟨e, w, t⟩, hw, h⟩
        obtain ⟨m, hm, r, hr, rfl, rfl⟩ := h₂ e w t u p h
        refine ⟨e, ⟨m, Nat.lt_succ_of_le hm⟩, rfl, fun l => ?_⟩
        have hx : x e m ((W e).vertex m, (W e).point m r (y e w t)) =
            cross ((W e).side m) r (y e w t) := by
          show permBlock _ (permBlock _ _) = _
          rw [← permBlock_mul, inv_mul_cancel]
          rfl
        rw [hx, progress_cross, lane_cross, clock_eq_iff.2 hr, hy]
        exact lt_add_of_pos_right _ (mul_pos (thickness_pos hε) (hw l))
      · rintro ⟨e, m, hu, hl⟩
        obtain ⟨r, y', hy'⟩ := exists_cross_eq fun l =>
          (mul_nonneg (sub_nonneg.2 (thickness _ ε _).2.2) ((A e).2.1 l)).trans (hl l).le
        rw [← hy', progress_cross, lane_cross] at hl
        obtain ⟨w, hw, hw'⟩ := exists_squash_eq (thickness_pos hε) hl
        refine ⟨(e, w, clock m r), hw, ?_⟩
        rw [ht, hX e m (Nat.le_of_lt_succ m.2) r _ _ (clock_eq_iff.1 rfl), hy, hw', Way.point, hy']
        show F.map _ (permBlock _ (permBlock _ p)) = F.map u p
        rw [← permBlock_mul, mul_inv_cancel, ← show u = _ from hu]
        rfl
    rw [hU]
    refine isOpen_iUnion fun e => isOpen_iUnion fun m => ?_
    have hx : Continuous (x e m) := (continuous_permBlock _).comp continuous_snd
    have hc : Continuous fun q => clock m (progress ((W e).side m) (x e m q)) :=
      continuous_clock.comp (continuous_const.prodMk ((continuous_progress _).comp hx))
    rw [ofPred_and, ofPred_forall]
    refine ((isOpen_discrete {(W e).vertex m}).preimage continuous_fst).inter ?_
    exact isOpen_iInter_of_finite fun l => isOpen_lt ((continuous_const.sub
      (continuous_subtype_val.comp ((continuous_thickness _ ε).comp hc))).mul continuous_const)
      ((continuous_lane _ l).comp hx)

end TreeFilling

end FundamentalShadowLink
