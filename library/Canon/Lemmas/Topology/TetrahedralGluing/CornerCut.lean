/-
The space of a gluing cut off at roots.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.RootedMoves
import Canon.Lemmas.Topology.TetrahedralGluing.Iso
import Mathlib.Topology.Algebra.Order.Group

/-!
# Cutting off root vertices

The height of a point over the roots is its greatest coordinate at a corner at a root.  A height
that is conical near the roots has its level `7/8` on every segment from a root once, so radial
maps take the space cut at height `2/3` to the space cut at that level.
-/

open Equiv Set

noncomputable section

namespace TetrahedralGluing

variable {τ : Type}

/-- The point a factor `q` as far from the vertex `a` as `x`. -/
def coneScale (a : Fin 4) (q : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  x + (q - 1) • (x - Pi.single a 1)

/-- The coordinates of a scaled point. -/
theorem coneScale_apply (a : Fin 4) (q : ℝ) (x : Fin 4 → ℝ) (c : Fin 4) :
    coneScale a q x c = q * x c + (1 - q) * (Pi.single a 1 : Fin 4 → ℝ) c := by
  simp only [coneScale, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The distance from the vertex is multiplied by the factor. -/
theorem one_sub_coneScale (a : Fin 4) (q : ℝ) (x : Fin 4 → ℝ) :
    1 - coneScale a q x a = q * (1 - x a) := by
  rw [coneScale_apply, Pi.single_eq_same]
  ring

/-- Scaling twice multiplies the factors. -/
theorem coneScale_coneScale (a : Fin 4) (q q' : ℝ) (x : Fin 4 → ℝ) :
    coneScale a q (coneScale a q' x) = coneScale a (q * q') x := by
  funext c
  simp only [coneScale_apply]
  ring

/-- The factor one moves nothing. -/
theorem coneScale_one (a : Fin 4) (x : Fin 4 → ℝ) : coneScale a 1 x = x := by
  funext c
  simp [coneScale_apply]

/-- A scaled point that does not pass the opposite face lies in the tetrahedron. -/
theorem coneScale_mem {a : Fin 4} {q : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (hq : 0 ≤ q) (h : q * (1 - x a) ≤ 1) : coneScale a q x ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun c => ?_, ?_⟩
  · rw [coneScale_apply]
    rcases eq_or_ne c a with rfl | hc
    · rw [Pi.single_eq_same]
      linarith
    · rw [Pi.single_eq_of_ne hc, mul_zero, add_zero]
      exact mul_nonneg hq (hx.1 c)
  · simp only [coneScale_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2,
      Finset.univ.sum_pi_single' a (1 : ℝ), Finset.mem_univ, if_true]
    ring

/-- At most one coordinate exceeds one half. -/
theorem coord_le_half (x : stdSimplex ℝ (Fin 4)) {a b : Fin 4} (hab : a ≠ b) (h : 1 / 2 ≤ x a) :
    x b ≤ 1 / 2 := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
    fun i _ _ => x.2.1 i
  rw [Finset.sum_pair hab, x.2.2] at this
  change x a + x b ≤ 1 at this
  linarith

variable (g : TetrahedralGluing τ) (S : Set g.EndPair)

/-- The corner is at a root. -/
def AtRoot (t : τ) (a : Fin 4) : Prop :=
  g.cornerClass (t, a) ∈ S

/-- A glued corner is at a root if the corner is. -/
theorem atRoot_map {t : τ} {i a : Fin 4} (h : i ≠ a) :
    g.AtRoot S (g.partner (t, i)).1 (g.vertexMap (t, i) a) ↔ g.AtRoot S t a :=
  iff_of_eq (congrArg (· ∈ S) (g.endPair_map h h))

open Classical in
/-- The greatest coordinate at a corner at a root. -/
def pieceHeight (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun a => if g.AtRoot S p.1 a then p.2 a else 0

/-- The height is at most a bound that holds at the corners at roots. -/
theorem pieceHeight_le_iff (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) {c : ℝ} (hc : 0 ≤ c) :
    g.pieceHeight S p ≤ c ↔ ∀ a, g.AtRoot S p.1 a → p.2 a ≤ c := by
  classical
  simp only [pieceHeight, Finset.sup'_le_iff, Finset.mem_univ, true_implies]
  refine forall_congr' fun a => ?_
  split_ifs with h <;> simp [h, hc]

/-- A coordinate of one half or more at a root is the height. -/
theorem pieceHeight_eq (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) {a : Fin 4} (ha : g.AtRoot S p.1 a)
    (h : 1 / 2 ≤ p.2 a) : g.pieceHeight S p = p.2 a := by
  classical
  refine le_antisymm ((g.pieceHeight_le_iff S p (p.2.2.1 a)).2 fun b _ => ?_) ?_
  · rcases eq_or_ne b a with rfl | hb
    · exact le_rfl
    · exact (coord_le_half p.2 hb.symm h).trans h
  · exact (if_pos ha).symm.le.trans (Finset.le_sup' (fun b => if g.AtRoot S p.1 b then p.2 b else 0)
      (Finset.mem_univ a))

/-- The height is the same at glued points. -/
theorem pieceHeight_eq_of_glued {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued p q) :
    g.pieceHeight S p = g.pieceHeight S q := by
  classical
  obtain ⟨i, hi, hq, hc⟩ := h
  have hterm : ∀ b, (if g.AtRoot S q.1 (g.vertexMap (p.1, i) b) then
      q.2 (g.vertexMap (p.1, i) b) else 0) = if g.AtRoot S p.1 b then p.2 b else 0 := by
    intro b
    rcases eq_or_ne i b with rfl | hb
    · simp only [hc, hi, ite_self]
    · simp only [hc, ← hq, atRoot_map g S hb]
  simp only [pieceHeight]
  refine le_antisymm (Finset.sup'_le _ _ fun b _ => ?_) (Finset.sup'_le _ _ fun b _ => ?_)
  · rw [← hterm b]
    exact Finset.le_sup' (fun b => if g.AtRoot S q.1 b then q.2 b else 0) (Finset.mem_univ _)
  · obtain ⟨b, rfl⟩ := (g.vertexMap (p.1, i)).surjective b
    rw [hterm b]
    exact Finset.le_sup' (fun b => if g.AtRoot S p.1 b then p.2 b else 0) (Finset.mem_univ _)

/-- The height over the roots on the glued space. -/
def rootHeight : g.space → ℝ :=
  Quot.lift (g.pieceHeight S) fun _ _ h => g.pieceHeight_eq_of_glued S h

/-- The height is continuous. -/
theorem continuous_rootHeight : Continuous (g.rootHeight S) := by
  classical
  refine continuous_quot_lift _ (continuous_sigma fun t => ?_)
  refine Continuous.finset_sup'_apply _ fun a _ => ?_
  dsimp only
  split_ifs
  · exact (continuous_apply a).comp continuous_subtype_val
  · exact continuous_const

/-- A function on the glued space is conical near the roots: within distance `1/4` of a root the
difference to one is linear along the segments from it and between `2/3` and twice the distance,
and it exceeds `7/8` only there. -/
structure IsConicalHeight (N : g.space → ℝ) : Prop where
  /-- It is continuous. -/
  continuous : Continuous N
  /-- Near a root the difference to one is linear along segments from it. -/
  linear : ∀ (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)), g.AtRoot S t a → 3 / 4 ≤ x a →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∀ h : coneScale a r x ∈ stdSimplex ℝ (Fin 4),
      1 - N (Quot.mk _ ⟨t, coneScale a r x, h⟩) = r * (1 - N (Quot.mk _ ⟨t, x⟩))
  /-- It is comparable to the distance. -/
  bounds : ∀ (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)), g.AtRoot S t a → 3 / 4 ≤ x a →
    2 / 3 * (1 - x a) ≤ 1 - N (Quot.mk _ ⟨t, x⟩) ∧ 1 - N (Quot.mk _ ⟨t, x⟩) ≤ 2 * (1 - x a)
  /-- It is great only near roots. -/
  exists_atRoot : ∀ (t : τ) (x : stdSimplex ℝ (Fin 4)), 7 / 8 < N (Quot.mk _ ⟨t, x⟩) →
    ∃ a, g.AtRoot S t a ∧ 3 / 4 ≤ x a

/-- The height over the roots is conical. -/
theorem isConicalHeight_rootHeight : g.IsConicalHeight S (g.rootHeight S) where
  continuous := g.continuous_rootHeight S
  linear t a x ha hx r hr hr1 h := by
    have h1 := one_sub_coneScale a r x
    have h2 : (1 : ℝ) / 2 ≤ coneScale a r x a := by
      have : r * (1 - x a) ≤ 1 * (1 - x a) :=
        mul_le_mul_of_nonneg_right hr1 (by linarith [stdSimplex.le_one x a])
      linarith
    show 1 - g.pieceHeight S _ = r * (1 - g.pieceHeight S _)
    rw [g.pieceHeight_eq S _ (a := a) ha h2,
      g.pieceHeight_eq S _ (a := a) ha (by linarith : (1 : ℝ) / 2 ≤ x a)]
    exact h1
  bounds t a x ha hx := by
    show _ ≤ 1 - g.pieceHeight S _ ∧ 1 - g.pieceHeight S _ ≤ _
    rw [g.pieceHeight_eq S _ (a := a) ha (by linarith : (1 : ℝ) / 2 ≤ x a)]
    have := stdSimplex.le_one x a
    constructor <;> linarith
  exists_atRoot t x h := by
    by_contra hno
    push Not at hno
    exact absurd h (not_lt.2 ((g.pieceHeight_le_iff S _ (by norm_num)).2 fun a ha =>
      ((hno a ha).trans_le (by norm_num)).le))

variable {g S} {N : g.space → ℝ}

/-- The point at distance `1/4` from a vertex on the segment through a point. -/
def quarterPoint (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨coneScale a (1 / (4 * max (1 - x a) (1 / 32))) x, by
    have hm : (0 : ℝ) < max (1 - x a) (1 / 32) := lt_max_of_lt_right (by norm_num)
    refine coneScale_mem x.2 (by positivity) ?_
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith [le_max_left (1 - x a) (1 / 32 : ℝ)]⟩

variable (N) in
/-- The distance from a root at which the height is `7/8`. -/
def cutDistance (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : ℝ :=
  max (1 / 16) (min (3 / 16) (1 / (32 * max (1 / 6) (1 - N (Quot.mk _ ⟨t, quarterPoint a x⟩)))))

/-- Where the level lies. -/
theorem cutDistance_mem (t : τ) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    cutDistance N t a x ∈ Icc (1 / 16 : ℝ) (3 / 16) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Away from the vertex the level is the same along a segment. -/
theorem cutDistance_eq_of_coneScale (t : τ) {a : Fin 4} {q : ℝ} {x y : stdSimplex ℝ (Fin 4)}
    (hy : (y : Fin 4 → ℝ) = coneScale a q x) (hx : 1 / 32 ≤ 1 - x a) (hy' : 1 / 32 ≤ 1 - y a) :
    cutDistance N t a y = cutDistance N t a x := by
  have hq : quarterPoint a y = quarterPoint a x := by
    refine Subtype.ext ?_
    have h : 1 - y a = q * (1 - x a) := by
      show 1 - (y : Fin 4 → ℝ) a = _
      rw [hy, one_sub_coneScale]
    show coneScale a _ (y : Fin 4 → ℝ) = coneScale a _ _
    rw [max_eq_left hx, max_eq_left hy', h, hy, coneScale_coneScale]
    congr 1
    have hq0 : q ≠ 0 := fun e => by rw [h, e, zero_mul] at hy'; norm_num at hy'
    have hx0 : (1 - x a) ≠ 0 := (lt_of_lt_of_le (by norm_num) hx).ne'
    field_simp
  simp only [cutDistance, hq]

variable (hN : g.IsConicalHeight S N)
include hN

/-- Within distance one half of a root the height is at most `7/8` beyond the level only. -/
theorem IsConicalHeight.le_iff {t : τ} {a : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (ha : g.AtRoot S t a) (hx : 1 / 2 ≤ x a) (hx' : x a ≤ 31 / 32) :
    N (Quot.mk _ ⟨t, x⟩) ≤ 7 / 8 ↔ cutDistance N t a x ≤ 1 - x a := by
  rcases le_total (x a) (3 / 4) with h34 | h34
  · have hx1 : cutDistance N t a x ≤ 1 - x a := (cutDistance_mem t a x).2.trans (by linarith)
    refine iff_of_true ?_ hx1
    by_contra hlt
    obtain ⟨b, hb, hb'⟩ := hN.exists_atRoot t x (not_le.1 hlt)
    rcases eq_or_ne a b with rfl | hab
    · -- at distance one quarter the bounds give the level
      have := (hN.bounds t a x hb hb').1
      linarith
    · linarith [coord_le_half x hab hx]
  · set s : ℝ := 1 - x a with hs
    set z := quarterPoint a x with hz
    have hs0 : 0 < s := by linarith
    have hmax : max s (1 / 32) = s := max_eq_left (by linarith)
    have hza : 1 - z a = 1 / 4 := by
      show 1 - coneScale a _ _ a = _
      rw [one_sub_coneScale, ← hs, hmax]
      field_simp
    have hxz : coneScale a (4 * s) (z : Fin 4 → ℝ) = x := by
      show coneScale a _ (coneScale a _ _) = _
      rw [coneScale_coneScale, ← hs, hmax]
      convert coneScale_one a (x : Fin 4 → ℝ)
      field_simp
    have hlin := hN.linear t a z ha (by linarith) (4 * s) (by linarith) (by linarith)
      (hxz.symm ▸ x.2)
    have hx_eq : (⟨coneScale a (4 * s) z, hxz.symm ▸ x.2⟩ : stdSimplex ℝ (Fin 4)) = x :=
      Subtype.ext hxz
    rw [hx_eq] at hlin
    obtain ⟨hb1, hb2⟩ := hN.bounds t a z ha (by linarith)
    rw [hza] at hb1 hb2
    set β : ℝ := 1 - N (Quot.mk _ ⟨t, z⟩) with hβ
    have hcut : cutDistance N t a x = 1 / (32 * β) := by
      simp only [cutDistance, ← hz, ← hβ]
      rw [max_eq_right (by linarith : (1 : ℝ) / 6 ≤ β)]
      have h1 : 1 / (32 * β) ≤ 3 / 16 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h2 : (1 : ℝ) / 16 ≤ 1 / (32 * β) := by rw [le_div_iff₀ (by linarith)]; linarith
      rw [min_eq_right h1, max_eq_right h2]
    rw [hcut, div_le_iff₀ (by linarith : (0 : ℝ) < 32 * β)]
    constructor <;> intro h <;> nlinarith

/-- The level depends continuously on the point. -/
theorem IsConicalHeight.continuous_cutDistance (t : τ) (a : Fin 4) :
    Continuous (cutDistance N t a) := by
  have hz : Continuous (quarterPoint a) := by
    refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
    simp only [coneScale_apply]
    have hc : ∀ b : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x b := fun b =>
      (continuous_apply b).comp continuous_subtype_val
    have hq : Continuous fun x : stdSimplex ℝ (Fin 4) => 1 / (4 * max (1 - x a) (1 / 32)) :=
      continuous_const.div (continuous_const.mul ((continuous_const.sub (hc a)).max
        continuous_const)) fun x => (mul_pos (by norm_num : (0 : ℝ) < 4)
          (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 32))).ne'
    exact (hq.mul (hc c)).add ((continuous_const.sub hq).mul continuous_const)
  refine continuous_const.max (continuous_const.min (continuous_const.div ?_ fun x => ?_))
  · exact continuous_const.mul (continuous_const.max (continuous_const.sub
      (hN.continuous.comp (continuous_quot_mk.comp
        ((continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t)).comp hz)))))
  · exact (mul_pos (by norm_num : (0 : ℝ) < 32)
      (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1 / 6))).ne'

omit hN in
/-- The factor taking distance `1/3` to the level and keeping distance `1/2`. -/
def outFactor (θ s : ℝ) : ℝ :=
  1 + 6 * (θ - 1 / 3) * max 0 (min (1 - s) (2 / 3) - 1 / 2) / max s (1 / 3)

omit hN in
/-- The factor taking the level to distance `1/3` and keeping distance `1/2`. -/
def backFactor (θ s : ℝ) : ℝ :=
  1 + (1 / 3 - θ) / (1 / 2 - θ) * max 0 (min (1 - s) (1 - θ) - 1 / 2) / max s θ

omit hN in
/-- Both factors are nonnegative and keep the tetrahedron, and are one beyond distance one
half. -/
theorem factor_spec {θ s : ℝ} (hθ : θ ∈ Icc (1 / 16 : ℝ) (3 / 16)) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (0 ≤ outFactor θ s ∧ outFactor θ s * s ≤ 1) ∧ (0 ≤ backFactor θ s ∧ backFactor θ s * s ≤ 1) ∧
      (1 / 2 ≤ s → outFactor θ s = 1 ∧ backFactor θ s = 1) := by
  obtain ⟨h1, h2⟩ := hθ
  refine ⟨?_, ?_, fun h => ?_⟩
  · rcases le_total s (1 / 3) with h | h
    · simp only [outFactor, max_eq_right h, min_eq_right (show (2 / 3 : ℝ) ≤ 1 - s by linarith)]
      norm_num
      constructor <;> nlinarith
    · simp only [outFactor, max_eq_left h, min_eq_left (show 1 - s ≤ (2 / 3 : ℝ) by linarith)]
      have hs0 : 0 < s := by linarith
      rcases le_total (1 / 2) s with h' | h'
      · rw [max_eq_left (by linarith : 1 - s - 1 / 2 ≤ (0 : ℝ))]
        simp only [mul_zero, zero_div, add_zero, one_mul]
        exact ⟨zero_le_one, hs1⟩
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s - 1 / 2),
          show 1 + 6 * (θ - 1 / 3) * (1 - s - 1 / 2) / s =
            (s + 6 * (θ - 1 / 3) * (1 / 2 - s)) / s by field_simp; ring]
        refine ⟨div_nonneg (by nlinarith) hs0.le, ?_⟩
        rw [div_mul_cancel₀ _ hs0.ne']
        nlinarith
  · have hθ2 : (0 : ℝ) < 1 / 2 - θ := by linarith
    have hk : 0 ≤ (1 / 3 - θ) / (1 / 2 - θ) := div_nonneg (by linarith) hθ2.le
    have hk1 : (1 / 3 - θ) / (1 / 2 - θ) * (1 / 2 - θ) = 1 / 3 - θ := div_mul_cancel₀ _ hθ2.ne'
    have hm : 0 < max s θ := lt_max_of_lt_right (by linarith)
    refine ⟨add_nonneg zero_le_one (div_nonneg (mul_nonneg hk (le_max_left _ _)) hm.le), ?_⟩
    rcases le_total s θ with h | h
    · simp only [backFactor, max_eq_right h, min_eq_right (show 1 - θ ≤ 1 - s by linarith),
        max_eq_right (show (0 : ℝ) ≤ 1 - θ - 1 / 2 by linarith)]
      rw [show (1 : ℝ) - θ - 1 / 2 = 1 / 2 - θ by ring, hk1, add_mul, one_mul, div_mul_eq_mul_div]
      have hθ0 : (0 : ℝ) < θ := by linarith
      have : (1 / 3 - θ) * s / θ ≤ 1 / 3 - θ := by
        rw [div_le_iff₀ hθ0]
        exact mul_le_mul_of_nonneg_left h (by linarith)
      linarith
    · simp only [backFactor, max_eq_left h, min_eq_left (show 1 - s ≤ 1 - θ by linarith)]
      rw [add_mul, one_mul, div_mul_cancel₀ _ (by linarith : s ≠ 0)]
      rcases le_total (1 / 2) s with h' | h'
      · rw [max_eq_left (by linarith : 1 - s - 1 / 2 ≤ (0 : ℝ)), mul_zero, add_zero]
        exact hs1
      · rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s - 1 / 2)]
        nlinarith
  · simp only [outFactor, backFactor,
      max_eq_left (show min (1 - s) (2 / 3 : ℝ) - 1 / 2 ≤ 0 by
        linarith [min_le_left (1 - s) (2 / 3 : ℝ)]),
      max_eq_left (show min (1 - s) (1 - θ) - 1 / 2 ≤ 0 by
        linarith [min_le_left (1 - s) (1 - θ)]),
      mul_zero, zero_div, add_zero, and_self]

omit hN in
/-- Between distance `1/3` and one half the factors are inverse and move the distance onto the
interval from the level. -/
theorem outFactor_mul {θ s : ℝ} (hθ : θ ∈ Icc (1 / 16 : ℝ) (3 / 16)) (hs : 1 / 3 ≤ s)
    (hs1 : s ≤ 1 / 2) :
    θ ≤ outFactor θ s * s ∧ outFactor θ s * s ≤ 1 / 2 ∧ (s < 1 / 2 → outFactor θ s * s < 1 / 2) ∧
      backFactor θ (outFactor θ s * s) * outFactor θ s = 1 := by
  obtain ⟨h1, h2⟩ := hθ
  have hs0 : (0 : ℝ) < s := by linarith
  have he : outFactor θ s * s = s + 6 * (θ - 1 / 3) * (1 / 2 - s) := by
    simp only [outFactor, max_eq_left hs, min_eq_left (show 1 - s ≤ (2 / 3 : ℝ) by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 - s - 1 / 2 by linarith)]
    field_simp
    ring
  have hle : θ ≤ outFactor θ s * s := by rw [he]; nlinarith
  refine ⟨hle, by rw [he]; nlinarith, fun h => by rw [he]; nlinarith, ?_⟩
  refine mul_right_cancel₀ hs0.ne' ?_
  rw [mul_assoc, one_mul]
  set u := outFactor θ s * s
  have hu : u ≤ 1 / 2 := by rw [he]; nlinarith
  simp only [backFactor, max_eq_left hle, min_eq_left (show 1 - u ≤ 1 - θ by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - u - 1 / 2 by linarith)]
  have hu0 : u ≠ 0 := by linarith
  have hθ2 : (1 : ℝ) / 2 - θ ≠ 0 := by linarith
  rw [add_mul, one_mul, div_mul_cancel₀ _ hu0, he]
  linear_combination (6 * (1 / 2 - s)) * div_mul_cancel₀ (1 / 3 - θ) hθ2

omit hN in
/-- Between the level and one half the factors are inverse and move the distance onto the
interval from `1/3`. -/
theorem backFactor_mul {θ s : ℝ} (hθ : θ ∈ Icc (1 / 16 : ℝ) (3 / 16)) (hs : θ ≤ s)
    (hs1 : s ≤ 1 / 2) :
    1 / 3 ≤ backFactor θ s * s ∧ backFactor θ s * s ≤ 1 / 2 ∧
      (s < 1 / 2 → backFactor θ s * s < 1 / 2) ∧
      outFactor θ (backFactor θ s * s) * backFactor θ s = 1 := by
  obtain ⟨h1, h2⟩ := hθ
  have hs0 : (0 : ℝ) < s := by linarith
  have hθ2 : (0 : ℝ) < 1 / 2 - θ := by linarith
  have hk : (1 / 3 - θ) / (1 / 2 - θ) * (1 / 2 - θ) = 1 / 3 - θ := div_mul_cancel₀ _ hθ2.ne'
  have hk0 : 0 ≤ (1 / 3 - θ) / (1 / 2 - θ) := div_nonneg (by linarith) hθ2.le
  have hk1 : (1 / 3 - θ) / (1 / 2 - θ) < 1 := (div_lt_one hθ2).2 (by linarith)
  have he : backFactor θ s * s = s + (1 / 3 - θ) / (1 / 2 - θ) * (1 / 2 - s) := by
    simp only [backFactor, max_eq_left hs, min_eq_left (show 1 - s ≤ 1 - θ by linarith),
      max_eq_right (show (0 : ℝ) ≤ 1 - s - 1 / 2 by linarith)]
    rw [add_mul, one_mul, div_mul_cancel₀ _ hs0.ne', show (1 : ℝ) - s - 1 / 2 = 1 / 2 - s by ring]
  have h13 : 1 / 3 ≤ backFactor θ s * s := by rw [he]; nlinarith
  refine ⟨h13, by rw [he]; nlinarith, fun h => by rw [he]; nlinarith, ?_⟩
  refine mul_right_cancel₀ hs0.ne' ?_
  rw [mul_assoc, one_mul]
  set u := backFactor θ s * s
  have hu : u ≤ 1 / 2 := by rw [he]; nlinarith
  simp only [outFactor, max_eq_left h13, min_eq_left (show 1 - u ≤ (2 / 3 : ℝ) by linarith),
    max_eq_right (show (0 : ℝ) ≤ 1 - u - 1 / 2 by linarith)]
  have hu0 : u ≠ 0 := by linarith
  rw [add_mul, one_mul, div_mul_cancel₀ _ hu0, he]
  linear_combination (6 * (1 / 2 - s)) * hk

omit hN in
open Classical in
variable (g S N) in
/-- A point moved along the segment from the root near it by a factor. -/
def radialPoint (k : ℝ → ℝ → ℝ) (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ :=
  (p.2 : Fin 4 → ℝ) + ∑ a, if g.AtRoot S p.1 a then
    (k (cutDistance N p.1 a p.2) (1 - p.2 a) - 1) • ((p.2 : Fin 4 → ℝ) - Pi.single a 1) else 0

omit hN in
/-- Where at most one coordinate at a root is past one half only the segment to it matters. -/
theorem radialPoint_eq {k : ℝ → ℝ → ℝ}
    (hk : ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 1 / 2 ≤ s → s ≤ 1 → k θ s = 1)
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
    (∀ a, g.AtRoot S p.1 a → 1 / 2 ≤ p.2 a →
      radialPoint g S N k p = coneScale a (k (cutDistance N p.1 a p.2) (1 - p.2 a)) p.2) ∧
    ((∀ a, g.AtRoot S p.1 a → p.2 a ≤ 1 / 2) → radialPoint g S N k p = p.2) := by
  classical
  have hzero : ∀ b, p.2 b ≤ 1 / 2 → (if g.AtRoot S p.1 b then
      (k (cutDistance N p.1 b p.2) (1 - p.2 b) - 1) •
        ((p.2 : Fin 4 → ℝ) - Pi.single b 1) else 0) = 0 := fun b hb => by
    split_ifs
    · rw [hk _ _ (cutDistance_mem _ _ _) (by linarith) (by linarith [stdSimplex.zero_le p.2 b]), sub_self,
        zero_smul]
    · rfl
  refine ⟨fun a ha h => ?_, fun h => ?_⟩
  · rw [radialPoint, Finset.sum_eq_single a (fun b _ hb => hzero b (coord_le_half _ hb.symm h))
      (by simp), if_pos ha]
    rfl
  · rw [radialPoint, Finset.sum_eq_zero fun b _ => ?_, add_zero]
    by_cases hb : g.AtRoot S p.1 b
    · exact hzero b (h b hb)
    · exact if_neg hb

omit hN in
/-- A moved point lies in the tetrahedron. -/
theorem radialPoint_mem {k : ℝ → ℝ → ℝ}
    (hk : ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ k θ s ∧ k θ s * s ≤ 1) ∧ (1 / 2 ≤ s → k θ s = 1))
    (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : radialPoint g S N k p ∈ stdSimplex ℝ (Fin 4) := by
  obtain ⟨h1, h2⟩ := radialPoint_eq (g := g) (S := S) (N := N)
    (fun θ s hθ hs hs' => (hk θ s hθ (by linarith) hs').2 hs) p
  by_cases h : ∃ a, g.AtRoot S p.1 a ∧ 1 / 2 ≤ p.2 a
  · obtain ⟨a, ha, h'⟩ := h
    obtain ⟨⟨hq, hq'⟩, -⟩ := hk _ _ (cutDistance_mem (N := N) p.1 a p.2)
      (sub_nonneg.2 (stdSimplex.le_one p.2 a)) (by linarith [stdSimplex.zero_le p.2 a])
    rw [h1 a ha h']
    exact coneScale_mem p.2.2 hq hq'
  · push Not at h
    rw [h2 fun a ha => (h a ha).le]
    exact p.2.2

omit hN in
/-- Moved points of glued points correspond as those do. -/
theorem radialPoint_glued {k : ℝ → ℝ → ℝ}
    (hk : ∀ θ, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → k θ 1 = 1)
    {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)} {i : Fin 4} (hi : p.2 i = 0)
    (hq : (g.partner (p.1, i)).1 = q.1)
    (hc : ∀ c, (q.2 : Fin 4 → ℝ) (g.vertexMap (p.1, i) c) = (p.2 : Fin 4 → ℝ) c) :
    radialPoint g S N k p i = 0 ∧
      ∀ c, radialPoint g S N k q (g.vertexMap (p.1, i) c) = radialPoint g S N k p c := by
  classical
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  dsimp only at hi hq hc ⊢
  subst hq
  set π := g.vertexMap (t, i)
  have hterm : ∀ a c, ((if g.AtRoot S (g.partner (t, i)).1 (π a) then
        (k (cutDistance N (g.partner (t, i)).1 (π a) y) (1 - y (π a)) - 1) •
          ((y : Fin 4 → ℝ) - Pi.single (π a) 1) else 0 : Fin 4 → ℝ)) (π c) =
      ((if g.AtRoot S t a then (k (cutDistance N t a x) (1 - x a) - 1) •
          ((x : Fin 4 → ℝ) - Pi.single a 1) else 0 : Fin 4 → ℝ)) c := by
    intro a c
    rcases eq_or_ne i a with rfl | ha
    · split_ifs <;> simp [hc, hi, hk _ (cutDistance_mem _ _ _)]
    · rw [g.atRoot_map S ha]
      have hcut : cutDistance N (g.partner (t, i)).1 (π a) y = cutDistance N t a x := by
        have hglue : g.Glued ⟨t, quarterPoint a x⟩
            ⟨(g.partner (t, i)).1, quarterPoint (π a) y⟩ := by
          refine ⟨i, ?_, rfl, fun c => ?_⟩
          · show coneScale a _ _ i = 0
            rw [coneScale_apply, hi, Pi.single_eq_of_ne ha]
            ring
          · show coneScale (π a) _ _ (π c) = coneScale a _ _ c
            rw [coneScale_apply, coneScale_apply, hc, hc]
            congr 2
            simp [Pi.single_apply]
        simp only [cutDistance, Quot.sound hglue]
      rw [hcut, hc]
      split_ifs
      · simp only [Pi.smul_apply, Pi.sub_apply, hc, smul_eq_mul]
        congr 2
        simp [Pi.single_apply]
      · rfl
  refine ⟨?_, fun c => ?_⟩
  · simp only [radialPoint, Pi.add_apply, Finset.sum_apply, hi, zero_add]
    refine Finset.sum_eq_zero fun a _ => ?_
    rcases eq_or_ne i a with rfl | ha
    · split_ifs
      · simp [hi, hk _ (cutDistance_mem _ _ _)]
      · rfl
    · split_ifs
      · simp [hi, Pi.single_eq_of_ne ha]
      · rfl
  · simp only [radialPoint, Pi.add_apply, Finset.sum_apply, hc]
    congr 1
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun a _ => hterm a c

/-- The space cut at height `2/3` over the roots is that cut at the level of a conical height. -/
theorem IsConicalHeight.nonempty_homeomorph :
    Nonempty ({z : g.space // g.rootHeight S z ≤ 2 / 3} ≃ₜ {z : g.space // N z ≤ 7 / 8}) := by
  classical
  have hout : ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ outFactor θ s ∧ outFactor θ s * s ≤ 1) ∧ (1 / 2 ≤ s → outFactor θ s = 1) :=
    fun θ s hθ hs hs' => ⟨(factor_spec hθ hs hs').1, fun h => ((factor_spec hθ hs hs').2.2 h).1⟩
  have hback : ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ backFactor θ s ∧ backFactor θ s * s ≤ 1) ∧ (1 / 2 ≤ s → backFactor θ s = 1) :=
    fun θ s hθ hs hs' => ⟨(factor_spec hθ hs hs').2.1, fun h => ((factor_spec hθ hs hs').2.2 h).2⟩
  have hone : ∀ {k : ℝ → ℝ → ℝ}, (∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ k θ s ∧ k θ s * s ≤ 1) ∧ (1 / 2 ≤ s → k θ s = 1)) →
      ∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 1 / 2 ≤ s → s ≤ 1 → k θ s = 1 :=
    fun hk θ s hθ hs hs' => (hk θ s hθ (by linarith) hs').2 hs
  let move : (k : ℝ → ℝ → ℝ) → (∀ θ s, θ ∈ Icc (1 / 16 : ℝ) (3 / 16) → 0 ≤ s → s ≤ 1 →
      (0 ≤ k θ s ∧ k θ s * s ≤ 1) ∧ (1 / 2 ≤ s → k θ s = 1)) → g.space → g.space := fun k hk =>
    Quot.lift (fun p => Quot.mk _ ⟨p.1, radialPoint g S N k p, radialPoint_mem hk p⟩)
      fun p q h => by
        obtain ⟨i, hi, hq, hc⟩ := h
        obtain ⟨h1, h2⟩ := radialPoint_glued (g := g) (S := S) (N := N)
          (fun θ hθ => hone hk θ 1 hθ (by norm_num) le_rfl) hi hq hc
        exact Quot.sound ⟨i, h1, hq, h2⟩
  have hcoord : ∀ b : Fin 4, Continuous fun x : stdSimplex ℝ (Fin 4) => x b := fun b =>
    (continuous_apply b).comp continuous_subtype_val
  have hmove : ∀ k hk, (∀ t a, Continuous fun x : stdSimplex ℝ (Fin 4) =>
      k (cutDistance N t a x) (1 - x a)) → Continuous (move k hk) := by
    intro k hk hkc
    refine continuous_quot_lift _ (continuous_sigma fun t => ?_)
    refine continuous_quot_mk.comp ((continuous_sigmaMk
      (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := t)).comp (Continuous.subtype_mk ?_ _))
    refine continuous_subtype_val.add (continuous_finsetSum _ fun a _ => ?_)
    by_cases ha : g.AtRoot S t a
    · simp only [if_pos ha]
      exact ((hkc t a).sub continuous_const).smul (continuous_subtype_val.sub continuous_const)
    · simp only [if_neg ha]
      exact continuous_const
  have houtc : ∀ t a, Continuous fun x : stdSimplex ℝ (Fin 4) =>
      outFactor (cutDistance N t a x) (1 - x a) := fun t a =>
    continuous_const.add (((continuous_const.mul ((hN.continuous_cutDistance t a).sub
      continuous_const)).mul (continuous_const.max (((continuous_const.sub (continuous_const.sub
        (hcoord a))).min continuous_const).sub continuous_const))).div
      ((continuous_const.sub (hcoord a)).max continuous_const)
      fun x => (lt_max_of_lt_right (by norm_num : (0 : ℝ) < 1 / 3)).ne')
  have hbackc : ∀ t a, Continuous fun x : stdSimplex ℝ (Fin 4) =>
      backFactor (cutDistance N t a x) (1 - x a) := by
    intro t a
    have hθ := hN.continuous_cutDistance t a
    refine continuous_const.add ((((continuous_const.sub hθ).div (continuous_const.sub hθ)
      fun x => ?_).mul (continuous_const.max (((continuous_const.sub (continuous_const.sub
        (hcoord a))).min (continuous_const.sub hθ)).sub continuous_const))).div
      ((continuous_const.sub (hcoord a)).max hθ) fun x => ?_)
    · have := (cutDistance_mem (N := N) t a x).2
      simp only [Pi.sub_apply]
      linarith
    · exact (lt_max_of_lt_right ((show (0 : ℝ) < 1 / 16 by norm_num).trans_le
        (cutDistance_mem t a x).1)).ne'
  let F := move outFactor hout
  let G := move backFactor hback
  -- what the maps do to a point
  have hF : ∀ z, g.rootHeight S z ≤ 2 / 3 → N (F z) ≤ 7 / 8 ∧ G (F z) = z := by
    refine Quot.ind fun ⟨t, x⟩ hz => ?_
    have hle := (g.pieceHeight_le_iff S ⟨t, x⟩ (by norm_num)).1 hz
    set y : stdSimplex ℝ (Fin 4) := ⟨_, radialPoint_mem (g := g) (S := S) (N := N) hout ⟨t, x⟩⟩
      with hy
    show N (Quot.mk _ ⟨t, y⟩) ≤ 7 / 8 ∧ (Quot.mk _ ⟨t, _, _⟩ : g.space) = Quot.mk _ ⟨t, x⟩
    by_cases h : ∃ a, g.AtRoot S t a ∧ 1 / 2 ≤ x a
    · obtain ⟨a, ha, hax⟩ := h
      have hθ := cutDistance_mem (N := N) t a x
      have hxa := hle a ha
      obtain ⟨e1, e2, -, e4⟩ := outFactor_mul hθ (s := 1 - x a) (by linarith) (by linarith)
      set q := outFactor (cutDistance N t a x) (1 - x a)
      have hyx : (y : Fin 4 → ℝ) = coneScale a q x :=
        (radialPoint_eq (hone hout) ⟨t, x⟩).1 a ha hax
      have hya : 1 - y a = q * (1 - x a) := by
        show 1 - (y : Fin 4 → ℝ) a = _
        rw [hyx, one_sub_coneScale]
      have hcut : cutDistance N t a y = cutDistance N t a x :=
        cutDistance_eq_of_coneScale t hyx (by linarith) (by linarith [hθ.1])
      refine ⟨(hN.le_iff ha (by linarith) (by linarith [hθ.1])).2 (by linarith), ?_⟩
      refine congrArg (fun z => Quot.mk _ (Sigma.mk t z)) (Subtype.ext ?_)
      show radialPoint g S N backFactor ⟨t, y⟩ = x
      rw [(radialPoint_eq (hone hback) ⟨t, y⟩).1 a ha (show 1 / 2 ≤ y a by linarith)]
      rw [hcut, hya, hyx, coneScale_coneScale, e4, coneScale_one]
    · push Not at h
      have hyx : y = x := Subtype.ext
        ((radialPoint_eq (hone hout) ⟨t, x⟩).2 fun a ha => (h a ha).le)
      refine ⟨?_, congrArg (fun z => Quot.mk _ (Sigma.mk t z)) (Subtype.ext ?_)⟩
      · rw [hyx]
        by_contra hlt
        obtain ⟨a, ha, hax⟩ := hN.exists_atRoot t x (not_le.1 hlt)
        linarith [h a ha]
      · show radialPoint g S N backFactor ⟨t, y⟩ = x
        rw [hyx]
        exact (radialPoint_eq (hone hback) ⟨t, x⟩).2 fun a ha => (h a ha).le
  have hG : ∀ z, N z ≤ 7 / 8 → g.rootHeight S (G z) ≤ 2 / 3 ∧ F (G z) = z := by
    refine Quot.ind fun ⟨t, x⟩ hz => ?_
    set y : stdSimplex ℝ (Fin 4) := ⟨_, radialPoint_mem (g := g) (S := S) (N := N) hback ⟨t, x⟩⟩
      with hy
    show g.pieceHeight S ⟨t, y⟩ ≤ 2 / 3 ∧ (Quot.mk _ ⟨t, _, _⟩ : g.space) = Quot.mk _ ⟨t, x⟩
    by_cases h : ∃ a, g.AtRoot S t a ∧ 1 / 2 ≤ x a
    · obtain ⟨a, ha, hax⟩ := h
      have hθ := cutDistance_mem (N := N) t a x
      have hxa : x a ≤ 31 / 32 := by
        by_contra hlt
        have := (hN.bounds t a x ha (by linarith)).2
        linarith
      have hs := (hN.le_iff ha hax hxa).1 hz
      obtain ⟨e1, e2, -, e4⟩ := backFactor_mul hθ (s := 1 - x a) hs (by linarith)
      set q := backFactor (cutDistance N t a x) (1 - x a)
      have hyx : (y : Fin 4 → ℝ) = coneScale a q x :=
        (radialPoint_eq (hone hback) ⟨t, x⟩).1 a ha hax
      have hya : 1 - y a = q * (1 - x a) := by
        show 1 - (y : Fin 4 → ℝ) a = _
        rw [hyx, one_sub_coneScale]
      have hcut : cutDistance N t a y = cutDistance N t a x :=
        cutDistance_eq_of_coneScale t hyx (by linarith) (by linarith)
      refine ⟨?_, ?_⟩
      · rw [g.pieceHeight_eq S ⟨t, y⟩ ha (show 1 / 2 ≤ y a by linarith)]
        show y a ≤ 2 / 3
        linarith
      refine congrArg (fun z => Quot.mk _ (Sigma.mk t z)) (Subtype.ext ?_)
      show radialPoint g S N outFactor ⟨t, y⟩ = x
      rw [(radialPoint_eq (hone hout) ⟨t, y⟩).1 a ha (show 1 / 2 ≤ y a by linarith)]
      rw [hcut, hya, hyx, coneScale_coneScale, e4, coneScale_one]
    · push Not at h
      have hyx : y = x := Subtype.ext
        ((radialPoint_eq (hone hback) ⟨t, x⟩).2 fun a ha => (h a ha).le)
      refine ⟨?_, congrArg (fun z => Quot.mk _ (Sigma.mk t z)) (Subtype.ext ?_)⟩
      · rw [hyx]
        exact (g.pieceHeight_le_iff S _ (by norm_num)).2 fun a ha =>
          ((h a ha).trans_le (by norm_num : (1 : ℝ) / 2 ≤ 2 / 3)).le
      · show radialPoint g S N outFactor ⟨t, y⟩ = x
        rw [hyx]
        exact (radialPoint_eq (hone hout) ⟨t, x⟩).2 fun a ha => (h a ha).le
  exact ⟨{ toFun := fun z => ⟨F z.1, (hF z.1 z.2).1⟩
           invFun := fun z => ⟨G z.1, (hG z.1 z.2).1⟩
           left_inv := fun z => Subtype.ext (hF z.1 z.2).2
           right_inv := fun z => Subtype.ext (hG z.1 z.2).2
           continuous_toFun := ((hmove _ hout houtc).comp continuous_subtype_val).subtype_mk _
           continuous_invFun := ((hmove _ hback hbackc).comp continuous_subtype_val).subtype_mk _ }⟩

end TetrahedralGluing
