/-
The quarters of a standard level under the absorption of a collar.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageAbsorb
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StripChange

/-!
# Absorbed collars on the quarters

The absorption of the collar `q` fixes a standard level but for the wall of `q`, where it turns
the half of the fibre over while the circle turns. So it keeps the corners, and on the
coefficients of the quarters it multiplies those at the wall of `q` on the far half of the fibre
by a power of the loop of the wall.

## Main definitions

* `Manifold3.SeifertBlocks.IsWallTurn`: the values of the absorption on a standard level.

## Main results

* `Manifold3.SeifertBlocks.exists_stage_absorb_level`
* `Manifold3.SeifertBlocks.IsWallTurn.map_corner`,
  `Manifold3.SeifertBlocks.IsWallTurn.mapHom_coef`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- A path in a quarter between named corners has the class given by the coefficients. -/
theorem Quarters.classOf_eq_coef_named (Q : Quarters X) {x y : X} {c d : Fin 6}
    (hx : x = Q.corner c) (hy : y = Q.corner d) (hxb : x ∈ Q.base) (hyb : y ∈ Q.base) {s t : Bool}
    {p : Path x y} (hp : ∀ r, p r ∈ Q.quarter s t) :
    Q.classOf hxb hyb p = (Q.coef s t c)⁻¹ * Q.coef s t d := by
  subst hx hy
  exact Q.classOf_eq_coef hp hxb hyb

/-- A way of no length has the trivial class. -/
theorem Quarters.classOf_segPath_self (Q : Quarters X) {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (f : C(E, X)) {a : E}
    {x : X} (hx : f a = x) (hxb : x ∈ Q.base) :
    Q.classOf hxb hxb (segPath f a a hx hx) = 1 :=
  Q.classOf_base _ _ fun r => by
    rw [segPath_apply, AffineMap.lineMap_same_apply, hx]
    exact hxb

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {q : Fin 3} {u : ℝ} {S S' : Set (Fin 3)}

/-- The values on the standard level `S` of the absorption at the end `q`. -/
structure IsWallTurn (q : Fin 3) (u : ℝ) (S : Set (Fin 3)) (g : M → M) : Prop where
  /-- The middle of the pants over the two angles with `cos φ = 0` is fixed. -/
  middle : ∀ φ, ∀ z ∈ middleRegion u, Real.cos φ = 0 → g (B.pants (φ, z)) = B.pants (φ, z)
  /-- The walls of the other ends are fixed. -/
  others : ∀ j φ χ, j ≠ q → g (B.pants (φ, ring j u χ)) = B.pants (φ, ring j u χ)
  /-- The wall of `q` turns over. -/
  wall : ∀ φ χ, 0 ≤ Real.cos (wallPhase S q) * Real.cos φ → g (B.pants (φ, ring q u χ)) =
    B.pants (π - φ, ring q u (χ + (α q * β q : ℤ) * (π - 2 * φ)))

/-- The offset from the middle of a wall to its end with `sin φ` of the sign `s`. -/
def armEnd (S : Set (Fin 3)) (j : Fin 3) (s : Bool) : ℝ :=
  Real.cos (wallPhase S j) * (boolSign s * (π / 2))

theorem cos_wallPhase_eq (S : Set (Fin 3)) (j : Fin 3) :
    Real.cos (wallPhase S j) = 1 ∧ wallPhase S j = 0 ∧ j ∈ S ∨
      Real.cos (wallPhase S j) = -1 ∧ wallPhase S j = π ∧ j ∉ S := by
  by_cases h : j ∈ S
  · simp [wallPhase, h]
  · simp [wallPhase, h]

theorem abs_armEnd (S : Set (Fin 3)) (j : Fin 3) (s : Bool) : |armEnd S j s| = π / 2 := by
  rw [armEnd, abs_mul, abs_mul, abs_boolSign, abs_of_pos (by positivity : 0 < π / 2)]
  rcases cos_wallPhase_eq S j with h | h <;> simp [h.1]

/-- Along the arm the sine keeps its sign. -/
theorem sin_arm_nonneg (S : Set (Fin 3)) (j : Fin 3) (s : Bool) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    0 ≤ boolSign s * Real.sin (wallPhase S j + r * armEnd S j s) := by
  have h0 : 0 ≤ Real.sin (r * (π / 2)) :=
    Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [hr.1, Real.pi_pos], by nlinarith [hr.2, Real.pi_pos]⟩
  have key : Real.sin (wallPhase S j + r * armEnd S j s) = boolSign s * Real.sin (r * (π / 2)) := by
    rw [← sin_boolSign_mul, armEnd]
    rcases cos_wallPhase_eq S j with ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> rw [h, h']
    · rw [zero_add, one_mul, show r * (boolSign s * (π / 2)) = boolSign s * (r * (π / 2)) by ring]
    · rw [add_comm, Real.sin_add_pi,
        show r * (-1 * (boolSign s * (π / 2))) = -(boolSign s * (r * (π / 2))) by ring,
        Real.sin_neg, neg_neg]
  rw [key, ← mul_assoc, boolSign_mul_self, one_mul]
  exact h0

/-- At the end of an arm the fibre coordinate is `± π/2`. -/
theorem arm_end_eq (S : Set (Fin 3)) (j : Fin 3) (s : Bool) :
    ∃ m : ℤ, wallPhase S j + armEnd S j s = boolSign s * (π / 2) + m * (2 * π) := by
  rw [armEnd]
  rcases cos_wallPhase_eq S j with ⟨h, h', -⟩ | ⟨h, h', -⟩ <;> rw [h, h']
  · exact ⟨0, by simp⟩
  · cases s
    · exact ⟨1, by simp [boolSign]; ring⟩
    · exact ⟨0, by simp [boolSign]; ring⟩

variable (hu : u ≤ -2)
include hu

/-- The half cylinder of a wall. -/
def wallMap (j : Fin 3) (S : Set (Fin 3)) : C(ℝ × ℝ, B.stdLevel u S) :=
  ⟨fun p => ⟨B.pants (wallPhase S j + max (-(π / 2)) (min (π / 2) p.1), ring j u p.2),
    (B.pants_mem_stdLevel hu S (ring_mem_domain _ _ _)).2 ⟨
      (ring_mem_middleRegion_iff hu hu _ _).2 le_rfl, Or.inr (by
        have hc := (collarEnd_ring_iff hu hu j j p.2).2 ⟨rfl, le_rfl⟩
        have hpos : 0 ≤ Real.cos (max (-(π / 2)) (min (π / 2) p.1)) :=
          Real.cos_nonneg_of_mem_Icc ⟨le_max_left _ _,
            max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
        rcases cos_wallPhase_eq S j with ⟨h, h', hj⟩ | ⟨h, h', hj⟩
        · exact Or.inr ⟨by rw [h', zero_add]; exact hpos, j, hj, hc⟩
        · exact Or.inl ⟨by rw [h', add_comm, Real.cos_add_pi]; linarith, j, hj, hc⟩)⟩⟩,
    Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => by
      have hc : Continuous fun p : ℝ × ℝ =>
          (wallPhase S j + max (-(π / 2)) (min (π / 2) p.1), ring j u p.2) :=
        (by fun_prop : Continuous fun p : ℝ × ℝ =>
            wallPhase S j + max (-(π / 2)) (min (π / 2) p.1)).prodMk
          ((contDiff_ring j).continuous.comp (f := fun p : ℝ × ℝ => (u, p.2)) (by fun_prop))
      exact ContinuousAt.comp (g := B.pants)
        (f := fun p : ℝ × ℝ => (wallPhase S j + max (-(π / 2)) (min (π / 2) p.1), ring j u p.2))
        (B.continuousAt_pants (ring_mem_domain _ _ _)) hc.continuousAt) _⟩

theorem coe_wallMap (j : Fin 3) (S : Set (Fin 3)) {x : ℝ} (hx : |x| ≤ π / 2) (χ : ℝ) :
    (B.wallMap hu j S (x, χ) : M) = B.pants (wallPhase S j + x, ring j u χ) := by
  rw [abs_le] at hx
  simp [wallMap, min_eq_right hx.2, max_eq_right hx.1]

theorem wallMap_corner {Q : Quarters (B.stdLevel u S)}
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c)) (c : Fin 6) :
    B.wallMap hu (cornerWall c) S (0, cornerAngle c) = Q.corner c :=
  Subtype.ext (by
    rw [coe_wallMap B hu _ _ (by rw [abs_zero]; positivity), hQc, add_zero]
    rfl)

/-- A segment along an arm lies in both quarters of its half of the fibre. -/
theorem segPath_arm_mem {Q : Quarters (B.stdLevel u S)}
    (hQ : ∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t) (j : Fin 3) (m : ℤ)
    {s : Bool} (t : Bool) {x y : B.stdLevel u S}
    (hx : B.wallMap hu j S (armEnd S j s, m * π) = x)
    (hy : B.wallMap hu j S (0, m * π) = y) (r : unitInterval) :
    segPath (B.wallMap hu j S) _ _ hx hy r ∈ Q.quarter s t := by
  have e : AffineMap.lineMap ((armEnd S j s, (m : ℝ) * π) : ℝ × ℝ) ((0 : ℝ), (m : ℝ) * π) (r : ℝ) =
      ((1 - (r : ℝ)) * armEnd S j s, (m : ℝ) * π) := by
    simp [AffineMap.lineMap_apply_module]
    ring
  have hr : (1 - (r : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [r.2.2], by linarith [r.2.1]⟩
  rw [segPath_apply, e, hQ]
  refine ⟨(wallPhase S j + (1 - (r : ℝ)) * armEnd S j s, ring j u (m * π)),
    ⟨ring_mem_domain _ _ _, sin_arm_nonneg S j s hr, by simp [ring_im]⟩, ?_⟩
  refine (coe_wallMap B hu _ _ ?_ _).symm
  rw [abs_mul, abs_armEnd, abs_of_nonneg hr.1]
  nlinarith [hr.2, Real.pi_pos]

omit hu in
/-- The wall of an inner end: its angles, and its two corners. -/
theorem wallStart_spec {k : Fin 3} (hk : cornerWall (wallStart k) = q) (hq : q ≠ 0) :
    cornerWall (wallEnd k) = q ∧ cornerAngle (wallStart k) = 0 ∧ cornerAngle (wallEnd k) = π ∧
      ∀ c, cornerWall c = q → c = wallStart k ∨ c = wallEnd k := by
  subst hk
  fin_cases k <;> simp [cornerWall, wallStart, wallEnd, cornerAngle] at hq ⊢ <;>
    intro c <;> fin_cases c <;> simp

/-- **A turn about a wall** has the class of the power of the loop of the wall. -/
theorem classOf_wall {Q : Quarters (B.stdLevel u S)}
    (hQ : ∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t)
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c)) (hq : q ≠ 0) {k : Fin 3}
    (hk : cornerWall (wallStart k) = q) (m n : ℤ) {x : B.stdLevel u S} (hxb : x ∈ Q.base)
    (hx : B.wallMap hu q S (0, m * π) = x)
    (hy : B.wallMap hu q S (0, ((m + 2 * n : ℤ) : ℝ) * π) = x) :
    Q.classOf hxb hxb (segPath (B.wallMap hu q S) _ _ hx hy) =
      ((Q.coef true false (wallStart k))⁻¹ * Q.coef true false (wallEnd k)) ^ n := by
  obtain ⟨hk', hA, hA', -⟩ := wallStart_spec hk hq
  set w := (Q.coef true false (wallStart k))⁻¹ * Q.coef true false (wallEnd k) with hw
  set Φ := B.wallMap hu q S
  let cc : ℤ → Fin 6 := fun l => if Even l then wallStart k else wallEnd k
  have hcc : ∀ l : ℤ, Φ (0, (l : ℝ) * π) = Q.corner (cc l) := fun l => by
    obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' l
    · have h := B.wallMap_corner hu hQc (wallStart k)
      rw [hk, hA] at h
      simp only [cc, if_pos (even_two_mul i)]
      refine Eq.trans (Subtype.ext ?_) h
      rw [coe_wallMap B hu _ _ (by rw [abs_zero]; positivity), coe_wallMap B hu _ _ (by rw [abs_zero]; positivity),
        show ((2 * i : ℤ) : ℝ) * π = 0 + i * (2 * π) by push_cast; ring, ring_add_int]
    · have h := B.wallMap_corner hu hQc (wallEnd k)
      rw [hk', hA'] at h
      simp only [cc, if_neg (Int.not_even_two_mul_add_one i)]
      refine Eq.trans (Subtype.ext ?_) h
      rw [coe_wallMap B hu _ _ (by rw [abs_zero]; positivity), coe_wallMap B hu _ _ (by rw [abs_zero]; positivity),
        show ((2 * i + 1 : ℤ) : ℝ) * π = π + i * (2 * π) by push_cast; ring, ring_add_int]
  have hb : ∀ l : ℤ, Φ (0, (l : ℝ) * π) ∈ Q.base := fun l => hcc l ▸ Q.corner_mem _ _ _
  let γ : ∀ i l : ℤ, Path (Φ (0, (i : ℝ) * π)) (Φ (0, (l : ℝ) * π)) := fun i l =>
    segPath Φ _ _ rfl rfl
  -- half a turn
  have hhalf : ∀ l : ℤ, Q.classOf (hb l) (hb (l + 1)) (γ l (l + 1)) =
      if Even l then w else 1 := fun l => by
    have hmem : ∀ r, γ l (l + 1) r ∈ Q.quarter true (!decide (Even l)) := fun r => by
      have e : AffineMap.lineMap ((0, (l : ℝ) * π) : ℝ × ℝ) ((0 : ℝ), ((l + 1 : ℤ) : ℝ) * π)
          (r : ℝ) = (0, (r : ℝ) * π + l * π) := by
        simp [AffineMap.lineMap_apply_module]
        ring
      rw [segPath_apply, e, hQ]
      refine ⟨(wallPhase S q + 0, ring q u ((r : ℝ) * π + l * π)), ⟨ring_mem_domain _ _ _,
        by simp [sin_wallPhase], ?_⟩, (coe_wallMap B hu _ _ (by rw [abs_zero]; positivity) _).symm⟩
      have hs : 0 ≤ Real.sin ((r : ℝ) * π) := Real.sin_nonneg_of_mem_Icc
        ⟨by nlinarith [r.2.1, Real.pi_pos], by nlinarith [r.2.2, Real.pi_pos]⟩
      have hρ := (innerRadius_mem u).1
      simp only [ring_im, Real.sin_add_int_mul_pi]
      obtain rfl | rfl : q = 1 ∨ q = 2 := by
        obtain h | h | h : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
        exacts [absurd h hq, Or.inl h, Or.inr h]
      all_goals
        rcases Int.even_or_odd l with he | he
        · simp [he, he.neg_one_zpow, boolSign]
          positivity
        · simp [Int.not_even_iff_odd.2 he, he.neg_one_zpow, boolSign]
          positivity
    rw [Q.classOf_eq_coef_named (hcc l) (hcc (l + 1)) _ _ hmem]
    by_cases he : Even l
    · simp only [cc, if_pos he, if_neg (show ¬Even (l + 1) by simp [he]),
        decide_eq_true he, Bool.not_true]
      exact hw.symm
    · simp only [cc, if_neg he, if_pos (Int.even_add_one.2 he), decide_eq_false he, Bool.not_false,
        Quarters.coef_base, inv_one, one_mul]
  have htr : ∀ i l p : ℤ, Q.classOf (hb i) (hb p) (γ i p) =
      Q.classOf (hb i) (hb l) (γ i l) * Q.classOf (hb l) (hb p) (γ l p) := fun i l p => by
    rw [← Q.classOf_trans]
    exact Q.classOf_congr (by rw [Path.Homotopic.Quotient.mk_trans, segPath_trans])
  have hturn : ∀ l : ℤ, Q.classOf (hb l) (hb (l + 2)) (γ l (l + 2)) = w := fun l => by
    rw [htr l (l + 1) (l + 2), hhalf]
    have h' := hhalf (l + 1)
    rw [show l + 1 + 1 = l + 2 by ring] at h'
    rw [h']
    by_cases he : Even l <;> simp [he]
  have hpow : ∀ n : ℤ, Q.classOf (hb m) (hb (m + 2 * n)) (γ m (m + 2 * n)) = w ^ n := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      rw [mul_zero, add_zero, zpow_zero]
      exact Q.classOf_segPath_self Φ rfl _
    | succ n ih =>
      rw [htr m (m + 2 * n), ih, show m + 2 * ((n : ℤ) + 1) = m + 2 * n + 2 by ring, hturn,
        zpow_add_one]
    | pred n ih =>
      have h := htr m (m + 2 * (-(n : ℤ) - 1)) (m + 2 * -(n : ℤ))
      have e : m + 2 * -(n : ℤ) = m + 2 * (-(n : ℤ) - 1) + 2 := by ring
      rw [ih] at h
      rw [zpow_sub_one, eq_mul_inv_iff_mul_eq, h]
      congr 1
      rw [e, hturn]
  subst hx
  rw [← hpow n, ← Q.classOf_cast (hb m) (hb (m + 2 * n)) hxb hxb rfl hy.symm]
  exact Q.classOf_congr (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun r => rfl)))

variable {g : M → M}

omit hu in
/-- **Corners are kept** by the absorption. -/
theorem IsWallTurn.map_corner (hg : B.IsWallTurn q u S g) (hβ : Even (β q))
    (hS : ∀ l, l ≠ q → (l ∈ S' ↔ l ∈ S)) (hSq : q ∈ S' ↔ q ∉ S) {Q : Quarters (B.stdLevel u S)}
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c))
    {Q' : Quarters (B.stdLevel u S')}
    (hQc' : ∀ c, (Q'.corner c : M) = B.pants (cornerPoint u S' c))
    (f : C(B.stdLevel u S, B.stdLevel u S')) (hf : ∀ x, (f x : M) = g x) (c : Fin 6) :
    f (Q.corner c) = Q'.corner c := by
  refine Subtype.ext ?_
  rw [hf, hQc, hQc', cornerPoint, cornerPoint]
  by_cases hc : cornerWall c = q
  · rw [hc, hg.wall _ _ (mul_self_nonneg _)]
    obtain ⟨i, hi⟩ := hβ
    refine (B.pants_eq_iff _ _ _ _ (ring_mem_domain _ _ _) (ring_mem_domain _ _ _)).2 ⟨?_, 0, ?_⟩
    · rcases cos_wallPhase_eq S q with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h, hi]
      · rw [show cornerAngle c + ((α q * (i + i) : ℤ) : ℝ) * (π - 2 * 0) =
          cornerAngle c + ((α q * i : ℤ) : ℝ) * (2 * π) by push_cast; ring, ring_add_int]
      · rw [show cornerAngle c + ((α q * (i + i) : ℤ) : ℝ) * (π - 2 * π) =
          cornerAngle c + ((-(α q * i) : ℤ) : ℝ) * (2 * π) by push_cast; ring, ring_add_int]
    · by_cases h : q ∈ S <;> simp [wallPhase, h, hSq]
  · rw [hg.others _ _ _ hc, show wallPhase S' (cornerWall c) = wallPhase S (cornerWall c) by
      simp only [wallPhase]
      split_ifs with h1 h2 h2
      exacts [rfl, absurd ((hS _ hc).1 h1) h2, absurd ((hS _ hc).2 h2) h1, rfl]]

/-- A point of the middle is joined to the top or the bottom of the outer circle. -/
theorem joinedIn_middle (S : Set (Fin 3)) {s t : Bool} {z : ℂ} (hz : z ∈ middleRegion u)
    (ht : 0 ≤ boolSign t * z.im) {P : Set (B.stdLevel u S)}
    (hP : ∀ w ∈ middleRegion u, 0 ≤ boolSign t * w.im → ∀ x : B.stdLevel u S,
      (x : M) = B.pants (boolSign s * (π / 2), w) → x ∈ P)
    {x y : B.stdLevel u S} (hx : (x : M) = B.pants (boolSign s * (π / 2), z))
    (hy : (y : M) = B.pants (boolSign s * (π / 2), arcPoint u t 0)) : JoinedIn P x y := by
  set φ := boolSign s * (π / 2)
  set R := outerRadius u
  have hcos : Real.cos φ = 0 := by rw [cos_boolSign_mul, Real.cos_pi_div_two]
  let γ₁ : ℝ → ℝ × ℂ := fun r => (φ, (⟨z.re, (1 - r) * z.im +
    r * (boolSign t * √(R ^ 2 - z.re ^ 2))⟩ : ℂ))
  let γ₂ : ℝ → ℝ × ℂ := fun r => (φ, arcPoint u t ((1 - r) * z.re))
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, (γ₁ r).2 ∈ middleRegion u ∧ 0 ≤ boolSign t * (γ₁ r).2.im :=
    fun r hr => ⟨(middle_lift hu hz ht hr).1, (middle_lift hu hz ht hr).2.1⟩
  have h2 : ∀ r ∈ Icc (0 : ℝ) 1, (γ₂ r).2 ∈ middleRegion u ∧ 0 ≤ boolSign t * (γ₂ r).2.im :=
    fun r hr => ⟨(middle_lift hu hz ht hr).2.2, by
      simp only [γ₂, arcPoint, ← mul_assoc, boolSign_mul_self, one_mul]
      positivity⟩
  have hd := middleRegion_subset_domain u
  have hm : B.pants (γ₁ 1) ∈ B.stdLevel u S :=
    (B.pants_mem_stdLevel hu S (hd (h1 1 ⟨zero_le_one, le_rfl⟩).1)).2
      ⟨(h1 1 ⟨zero_le_one, le_rfl⟩).1, Or.inl hcos⟩
  refine (B.joinedIn_signQuarter hu (γ := γ₁) ?_ (fun r hr => hd (h1 r hr).1)
    (fun r hr => ⟨(h1 r hr).1, Or.inl hcos⟩) (fun r hr w hw => hP _ (h1 r hr).1 (h1 r hr).2 w hw)
    (x := x) (y := ⟨_, hm⟩) (by simp [γ₁, hx]) rfl).trans
    (B.joinedIn_signQuarter hu (γ := γ₂) ?_ (fun r hr => hd (h2 r hr).1)
      (fun r hr => ⟨(h2 r hr).1, Or.inl hcos⟩) (fun r hr w hw => hP _ (h2 r hr).1 (h2 r hr).2 w hw)
      ?_ ?_)
  · exact continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun r : ℝ => (z.re, (1 - r) * z.im + r * (boolSign t * √(R ^ 2 - z.re ^ 2))))
      (by fun_prop))
  · exact continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun r : ℝ => ((1 - r) * z.re, boolSign t * √(R ^ 2 - ((1 - r) * z.re) ^ 2)))
      (by fun_prop))
  · simp [γ₁, γ₂, arcPoint, R]
  · simp [γ₂, hy]

open Classical in
/-- **The absorption on the coefficients**: those at the wall of `q` on the far half of the fibre
are multiplied by a power of the loop of the wall. -/
theorem IsWallTurn.mapHom_coef (hg : B.IsWallTurn q u S g) (hq : q ≠ 0) (hβ : β q = 2)
    (hS : ∀ l, l ≠ q → (l ∈ S' ↔ l ∈ S)) (hSq : q ∈ S' ↔ q ∉ S) {Q : Quarters (B.stdLevel u S)}
    (hQ : ∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t)
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c))
    {Q' : Quarters (B.stdLevel u S')}
    (hQ' : ∀ s t, Q'.quarter s t = B.signQuarter (B.stdLevel u S') s t)
    (hQc' : ∀ c, (Q'.corner c : M) = B.pants (cornerPoint u S' c))
    (f : C(B.stdLevel u S, B.stdLevel u S')) (hf : ∀ x, (f x : M) = g x)
    (h0 : f (Q.corner 0) ∈ Q'.base) {k : Fin 3} (hk : cornerWall (wallStart k) = q)
    (s t : Bool) (c : Fin 6) :
    Q.mapHom Q' f h0 (Q.coef s t c) = Q'.coef s t c *
      (if s = false ∧ cornerWall c = q then
        ((Q'.coef true false (wallStart k))⁻¹ * Q'.coef true false (wallEnd k)) ^
          (if q ∈ S then -(2 * α q) else 2 * α q) else 1) := by
  have hcorner := hg.map_corner B (hβ ▸ even_two) hS hSq hQc hQc' f hf
  have hd := middleRegion_subset_domain u
  have hcos : ∀ s : Bool, Real.cos (boolSign s * (π / 2)) = 0 := fun s => by
    rw [cos_boolSign_mul, Real.cos_pi_div_two]
  -- the points that are kept
  let P : Bool → Bool → Set (B.stdLevel u S) := fun s t =>
    Q.quarter s t ∩ {x | f x ∈ Q'.quarter s t}
  have hPmem : ∀ (s t : Bool) (p : ℝ × ℂ), p ∈ signPoints s t → g (B.pants p) = B.pants p →
      ∀ x : B.stdLevel u S, (x : M) = B.pants p → x ∈ P s t := fun s t p hp hfix x hx =>
    ⟨by rw [hQ]; exact ⟨p, hp, hx.symm⟩, by
      show f x ∈ Q'.quarter s t
      rw [hQ']
      exact ⟨p, hp, by rw [hf, hx, hfix]⟩⟩
  -- the ends of the arms
  have harm : ∀ (c : Fin 6) (s : Bool), (B.wallMap hu (cornerWall c) S
      (armEnd S (cornerWall c) s, cornerAngle c) : M) =
        B.pants (boolSign s * (π / 2), ring (cornerWall c) u (cornerAngle c)) := fun c s => by
    obtain ⟨m, hm⟩ := arm_end_eq S (cornerWall c) s
    rw [coe_wallMap B hu _ _ (abs_armEnd _ _ _).le, hm, B.pants_add_two_pi (ring_mem_domain _ _ _)]
  have hangle : ∀ c : Fin 6, ∃ m : ℤ, cornerAngle c = m * π := fun c => by
    obtain h | h : cornerAngle c = 0 ∨ cornerAngle c = π := by
      fin_cases c <;> simp [cornerAngle]
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  have hjoin : ∀ (s t : Bool) (c : Fin 6), JoinedIn (P s t) (Q.corner 0)
      (B.wallMap hu (cornerWall c) S (armEnd S (cornerWall c) s, cornerAngle c)) := by
    intro s t c
    have htop : ((boolSign s * (π / 2), arcPoint u t 0) : ℝ × ℂ).2 ∈ middleRegion u := by
      have hmid := (onStdLevel_cornerPoint hu S 0).2.1
      simpa using (middle_lift hu hmid (t := t) (by simp [cornerPoint_im]) (r := 1)
        ⟨zero_le_one, le_rfl⟩).2.2
    let top : B.stdLevel u S := ⟨B.pants (boolSign s * (π / 2), arcPoint u t 0),
      (B.pants_mem_stdLevel hu S (hd htop)).2 ⟨htop, Or.inl (hcos s)⟩⟩
    have hto : ∀ c, JoinedIn (P s t) (B.wallMap hu (cornerWall c) S
        (armEnd S (cornerWall c) s, cornerAngle c)) top := fun c => by
      refine B.joinedIn_middle hu S (z := ring (cornerWall c) u (cornerAngle c))
        ((ring_mem_middleRegion_iff hu hu _ _).2 le_rfl)
        (le_of_eq (by rw [show (ring (cornerWall c) u (cornerAngle c)).im = 0 from
          cornerPoint_im u S c, mul_zero]))
        (fun w hw hw' x hx => hPmem s t _ ⟨hd hw, ?_, hw'⟩ (hg.middle _ w hw (hcos s)) x hx)
        (harm c s) rfl
      rw [sin_boolSign_mul, Real.sin_pi_div_two, mul_one, boolSign_mul_self]
      exact zero_le_one
    refine JoinedIn.trans ?_ ((hto 0).trans (hto c).symm)
    obtain ⟨m, hm⟩ := hangle 0
    let γ : ℝ → ℝ × ℝ := fun r => (r * armEnd S (cornerWall 0) s, cornerAngle 0)
    refine JoinedIn.ofLine (f := fun r => B.wallMap hu (cornerWall 0) S (γ r))
      ((B.wallMap hu (cornerWall 0) S).continuous.comp (f := γ) (by fun_prop)).continuousOn
      (by simp [γ, B.wallMap_corner hu hQc 0]) (by simp [γ]) ?_
    rintro _ ⟨r, hr, rfl⟩
    refine hPmem s t (wallPhase S (cornerWall 0) + r * armEnd S (cornerWall 0) s,
      ring (cornerWall 0) u (cornerAngle 0)) ⟨ring_mem_domain _ _ _, sin_arm_nonneg S _ s hr,
      le_of_eq (by rw [show (ring (cornerWall 0) u (cornerAngle 0)).im = 0 from
        cornerPoint_im u S 0, mul_zero])⟩
      (hg.others _ _ _ (Ne.symm hq)) _ (coe_wallMap B hu _ _ ?_ _)
    rw [abs_mul, abs_armEnd, abs_of_nonneg hr.1]
    nlinarith [hr.2, Real.pi_pos]
  have hcb : f (Q.corner c) ∈ Q'.base := hcorner c ▸ Q'.corner_mem _ _ _
  -- off the wall everything is kept
  by_cases hc : cornerWall c = q
  swap
  · rw [if_neg (fun h => hc h.2), mul_one]
    have hway : ∀ s t, ∃ p : Path (Q.corner 0) (Q.corner c), ∀ r, p r ∈ P s t := fun s t => by
      obtain ⟨m, hm⟩ := hangle c
      refine ⟨((hjoin s t c).trans ?_).somePath, JoinedIn.somePath_mem _⟩
      let γ : ℝ → ℝ × ℝ := fun r => ((1 - r) * armEnd S (cornerWall c) s, cornerAngle c)
      refine JoinedIn.ofLine (f := fun r => B.wallMap hu (cornerWall c) S (γ r))
        ((B.wallMap hu (cornerWall c) S).continuous.comp (f := γ) (by fun_prop)).continuousOn
        (by simp [γ]) (by simp [γ, B.wallMap_corner hu hQc c]) ?_
      rintro _ ⟨r, hr, rfl⟩
      have hr' : 1 - r ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      refine hPmem s t (wallPhase S (cornerWall c) + (1 - r) * armEnd S (cornerWall c) s,
        ring (cornerWall c) u (cornerAngle c)) ⟨ring_mem_domain _ _ _, sin_arm_nonneg S _ s hr',
        le_of_eq (by rw [show (ring (cornerWall c) u (cornerAngle c)).im = 0 from
          cornerPoint_im u S c, mul_zero])⟩
        (hg.others _ _ _ hc) _ (coe_wallMap B hu _ _ ?_ _)
      rw [abs_mul, abs_armEnd, abs_of_nonneg hr'.1]
      nlinarith [hr'.2, Real.pi_pos]
    obtain ⟨p, hp⟩ := hway s t
    obtain ⟨p₀, hp₀⟩ := hway true true
    rw [Q.mapHom_coef Q' f h0 hcb (fun r => (hp r).1) (fun r => (hp₀ r).1),
      Q'.classOf_eq_coef_named (hcorner 0) (hcorner c) h0 hcb (fun r => (hp r).2),
      Q'.classOf_eq_coef_named (hcorner 0) (hcorner c) h0 hcb (fun r => (hp₀ r).2),
      Q'.coef_base, Q'.coef_base, Q'.coef_corner_zero]
    simp only [inv_one, one_mul, mul_one]
  -- at the wall
  set w := (Q'.coef true false (wallStart k))⁻¹ * Q'.coef true false (wallEnd k)
  obtain ⟨m, hm⟩ := hangle c
  obtain ⟨σ, hσ, hσS⟩ : ∃ σ : ℤ, (σ : ℝ) = Real.cos (wallPhase S q) ∧
      σ = if q ∈ S then 1 else -1 :=
    ⟨_, by by_cases h : q ∈ S <;> simp [wallPhase, h], rfl⟩
  have hcS' : Real.cos (wallPhase S' q) = -Real.cos (wallPhase S q) := by
    by_cases h : q ∈ S <;> simp [wallPhase, h, hSq]
  let G : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (-max (-(π / 2)) (min (π / 2) p.1),
    p.2 + (α q * β q : ℤ) * (Real.cos (wallPhase S q) * π) -
      2 * (α q * β q : ℤ) * max (-(π / 2)) (min (π / 2) p.1)), by fun_prop⟩
  have hG : f.comp (B.wallMap hu q S) = (B.wallMap hu q S').comp G := ContinuousMap.ext fun p => by
    set x := max (-(π / 2)) (min (π / 2) p.1) with hx
    have hxm : |x| ≤ π / 2 := abs_le.2
      ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
    refine Subtype.ext ?_
    show (f (B.wallMap hu q S p) : M) = B.wallMap hu q S' (G p)
    rw [hf, show G p = (-x, p.2 + (α q * β q : ℤ) * (Real.cos (wallPhase S q) * π) -
      2 * (α q * β q : ℤ) * x) from rfl, coe_wallMap B hu q S' (x := -x) (by rwa [abs_neg])]
    show g (B.pants (wallPhase S q + x, ring q u p.2)) = _
    rw [hg.wall _ _ (by
      rw [Real.cos_add, sin_wallPhase, zero_mul, sub_zero, ← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (Real.cos_nonneg_of_mem_Icc (abs_le.1 hxm)))]
    congr 2
    · rcases cos_wallPhase_eq S q with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ <;>
        simp [wallPhase, h', hSq] <;> ring
    · congr 1
      rcases cos_wallPhase_eq S q with ⟨h1, h, -⟩ | ⟨h1, h, -⟩ <;> rw [h1, h] <;> push_cast <;> ring
  -- the class of a way that ends on the wall
  have hval : ∀ s t, ∃ p : Path (Q.corner 0) (Q.corner c), (∀ r, p r ∈ Q.quarter s t) ∧
      Q'.classOf h0 hcb (p.map f.continuous) =
        Q'.coef s t c * w ^ (α q * σ * if s then 1 else -1) := by
    intro s t
    set n : ℤ := α q * σ * if s then 1 else -1 with hn
    have hend : B.wallMap hu q S (0, (m : ℝ) * π) = Q.corner c := by
      rw [← hm, ← hc]
      exact B.wallMap_corner hu hQc c
    have harm' := hjoin s t c
    rw [hc, hm] at harm'
    refine ⟨harm'.somePath.trans (segPath (B.wallMap hu q S) _ _ rfl hend), fun r => ?_, ?_⟩
    · have := (Path.trans_range harm'.somePath
        (segPath (B.wallMap hu q S) (armEnd S q s, (m : ℝ) * π) _ rfl hend)).le (mem_range_self r)
      rcases this with ⟨r', hr'⟩ | ⟨r', hr'⟩ <;> rw [← hr']
      exacts [(harm'.somePath_mem r').1, B.segPath_arm_mem hu hQ q m t rfl hend r']
    set y := B.wallMap hu q S (armEnd S q s, (m : ℝ) * π)
    set m' : ℤ := m + 2 * α q * σ - 2 * n with hm'
    have hG0 : G (0, (m : ℝ) * π) = (0, ((m' + 2 * n : ℤ) : ℝ) * π) := by
      refine Prod.ext ?_ ?_
      · show -max _ _ = _
        rw [min_eq_right (by positivity), max_eq_right (neg_nonpos.2 (by positivity)), neg_zero]
      · show (m : ℝ) * π + _ - _ = _
        rw [show max (-(π / 2)) (min (π / 2) (0 : ℝ)) = 0 by
          rw [min_eq_right (by positivity), max_eq_right (neg_nonpos.2 (by positivity))], hβ, ← hσ,
          hm']
        push_cast
        ring
    have hneg : armEnd S' q s = -armEnd S q s := by rw [armEnd, armEnd, hcS']; ring
    have hGe : G (armEnd S q s, (m : ℝ) * π) = (armEnd S' q s, (m' : ℝ) * π) := by
      have he := abs_le.1 (abs_armEnd S q s).le
      refine Prod.ext ?_ ?_
      · show -max _ _ = _
        rw [min_eq_right he.2, max_eq_right he.1, hneg]
      · show (m : ℝ) * π + _ - _ = _
        rw [min_eq_right he.2, max_eq_right he.1, hβ, hm', hn, armEnd, ← hσ]
        cases s <;> simp [boolSign] <;> ring
    have hy' : B.wallMap hu q S' (armEnd S' q s, (m' : ℝ) * π) = f y := by
      rw [← hGe]
      exact (DFunLike.congr_fun hG _).symm
    have hend' : B.wallMap hu q S' (0, ((m' + 2 * n : ℤ) : ℝ) * π) = f (Q.corner c) := by
      rw [← hG0, ← hend]
      exact (DFunLike.congr_fun hG _).symm
    have hmid : B.wallMap hu q S' (0, (m' : ℝ) * π) = f (Q.corner c) := by
      refine Eq.trans (Subtype.ext ?_) hend'
      rw [coe_wallMap B hu _ _ (by rw [abs_zero]; positivity), coe_wallMap B hu _ _ (by rw [abs_zero]; positivity),
        show ((m' + 2 * n : ℤ) : ℝ) * π = m' * π + n * (2 * π) by push_cast; ring, ring_add_int]
    rw [Q'.classOf_congr (q := ((harm'.somePath.map f.continuous).trans
      (segPath (B.wallMap hu q S') _ _ hy' hmid)).trans (segPath (B.wallMap hu q S') _ _ hmid hend'))
      ?_, Q'.classOf_trans h0 hcb hcb,
      Q'.classOf_eq_coef_named (s := s) (t := t) (hcorner 0) (hcorner c) h0 hcb ?_,
      Q'.coef_corner_zero, inv_one, one_mul, B.classOf_wall hu hQ' hQc' hq hk m' n hcb hmid hend']
    · refine forall_mem_range.1 ?_
      rw [Path.trans_range]
      rintro v (⟨r', rfl⟩ | ⟨r', rfl⟩)
      exacts [(harm'.somePath_mem r').2, B.segPath_arm_mem hu hQ' q m' t hy' hmid r']
    · rw [Path.map_trans, segPath_map, segPath_congr (g := (B.wallMap hu q S').comp G)
        (ha' := (DFunLike.congr_fun hG _).symm)
        (hb' := (DFunLike.congr_fun hG _).symm.trans (congrArg f hend))
        fun r _ => DFunLike.congr_fun hG _]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
        segPath_comp]
      congr 1
      rw [segPath_trans]
      congr 1
      exact segPath_congr fun r _ => by rw [hGe, hG0]
  obtain ⟨p, hp, hpv⟩ := hval s t
  obtain ⟨p₀, hp₀, hp₀v⟩ := hval true true
  rw [Q.mapHom_coef Q' f h0 hcb hp hp₀, hpv, hp₀v, Q'.coef_base, one_mul, mul_assoc,
    ← zpow_neg, ← zpow_add, hσS]
  cases s
  · rw [if_pos (show false = false ∧ cornerWall c = q from ⟨rfl, hc⟩)]
    simp only [Bool.false_eq_true, if_false, if_true]
    congr 2
    split_ifs <;> ring
  · rw [if_neg (show ¬(true = false ∧ cornerWall c = q) from fun h => Bool.noConfusion h.1)]
    simp only [if_true]
    rw [add_neg_cancel, zpow_zero, mul_one]

omit hu in
/-- **The absorption between standard levels**, both ways. -/
theorem exists_stage_absorb_level [T2Space M] (hα : α q = 1 ∨ α q = -1) (hu4 : u ≤ -4)
    (hqS : q ∉ S) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      k '' B.stdSide u S 1 = B.stdSide u (insert q S) 1 ∧
      k '' B.stdSide u Sᶜ (-1) = B.stdSide u (insert q S)ᶜ (-1) ∧
      k '' B.stdLevel u S = B.stdLevel u (insert q S) ∧
      B.IsWallTurn q u S k ∧ B.IsWallTurn q u (insert q S) k.symm := by
  obtain ⟨k, hk, hsides, hfix, hwall⟩ := B.exists_stage_absorb hα hu4 (h := -1) (Or.inr rfl)
  have h1 : k '' B.stdSide u S 1 = B.stdSide u (insert q S) 1 := by
    simpa using (hsides S hqS).2
  have h2 : k '' B.stdSide u Sᶜ (-1) = B.stdSide u (insert q S)ᶜ (-1) := by
    have hins : insert q (insert q S)ᶜ = Sᶜ := by
      ext l
      by_cases h : l = q
      · simp [h, hqS]
      · simp [h]
    rw [← hins]
    exact (hsides _ (by simp)).1
  have hu' : u ≤ -2 := by linarith
  have hmid : ∀ φ, ∀ z ∈ middleRegion u, Real.cos φ = 0 → k (B.pants (φ, z)) = B.pants (φ, z) :=
    fun φ z hz hc => hfix φ z (middleRegion_subset_domain u hz) (Or.inr ⟨hz, hc⟩)
  have hoth : ∀ j φ χ, j ≠ q → k (B.pants (φ, ring j u χ)) = B.pants (φ, ring j u χ) :=
    fun j φ χ hj => hfix φ _ (ring_mem_domain _ _ _)
      (Or.inl fun h => hj ((collarEnd_ring_iff le_rfl hu' q j χ).1 h).1.symm)
  refine ⟨k, hk, h1, h2, by rw [stdLevel, image_inter k.injective, h1, h2]; rfl,
    ⟨hmid, hoth, fun φ χ hφ => hwall φ χ ?_⟩, ⟨fun φ z hz hc => ?_, fun j φ χ hj => ?_,
    fun φ χ hφ => ?_⟩⟩
  · rw [wallPhase, if_neg hqS, Real.cos_pi] at hφ
    linarith
  · rw [k.symm_apply_eq, hmid φ z hz hc]
  · rw [k.symm_apply_eq, hoth j φ χ hj]
  · rw [wallPhase, if_pos (mem_insert q S), Real.cos_zero, one_mul] at hφ
    rw [k.symm_apply_eq, hwall (π - φ) _ (by rw [Real.cos_pi_sub]; linarith)]
    congr 2
    · ring
    · congr 1
      ring

end Manifold3.SeifertBlocks

end
