/-
The quarters of a standard level under the absorption of any collar.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.AbsorbTurn

/-!
# Absorbed collars of any multiplicity

The absorption of the collar `q`, the outer one or an inner one, turns the wall of `q` over by
`N = ± α q * β q` half turns. So it multiplies the coefficients of the quarters on the negative half
of the fibre by the `N`th power of the loop of that wall, at the first corner on the left and at
the corner on the right, up to one conjugation.

## Main results

* `Manifold3.SeifertBlocks.classOf_wall_any`: a turn about any wall.
* `Manifold3.SeifertBlocks.IsWallTurn.map_corner_mem_base`: the corners go to the first quarter.
* `Manifold3.SeifertBlocks.IsWallTurn.exists_mapHom_coef`: the map on the coefficients.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {q : Fin 3} {u : ℝ} {S S' : Set (Fin 3)} (hu : u ≤ -2)
include hu

/-- Whole multiples of half a turn on a wall are corners. -/
theorem wallMap_int_eq_corner {Q : Quarters (B.stdLevel u S)}
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c)) (q : Fin 3) (l : ℤ) :
    ∃ c, cornerWall c = q ∧ B.wallMap hu q S (0, (l : ℝ) * π) = Q.corner c := by
  have key : ∀ c, cornerWall c = q → ∀ n : ℤ, (l : ℝ) * π = cornerAngle c + n * (2 * π) →
      B.wallMap hu q S (0, (l : ℝ) * π) = Q.corner c := fun c hc n hn => by
    rw [← B.wallMap_corner hu hQc c, hc]
    refine Subtype.ext ?_
    rw [coe_wallMap B hu _ _ (by rw [abs_zero]; positivity),
      coe_wallMap B hu _ _ (by rw [abs_zero]; positivity), hn, ring_add_int]
  obtain ⟨c₀, c₁, h₀, h₁, a₀, a₁⟩ : ∃ c₀ c₁, cornerWall c₀ = q ∧ cornerWall c₁ = q ∧
      cornerAngle c₀ = 0 ∧ cornerAngle c₁ = π := by
    obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> simp
    exacts [⟨1, 0, rfl, rfl, rfl, rfl⟩, ⟨4, 5, rfl, rfl, rfl, rfl⟩, ⟨2, 3, rfl, rfl, rfl, rfl⟩]
  obtain ⟨i, rfl | rfl⟩ := Int.even_or_odd' l
  · exact ⟨c₀, h₀, key c₀ h₀ i (by rw [a₀]; push_cast; ring)⟩
  · exact ⟨c₁, h₁, key c₁ h₁ i (by rw [a₁]; push_cast; ring)⟩

/-- **A turn about any wall** has the class of the power of the loop of the wall. -/
theorem classOf_wall_any {Q : Quarters (B.stdLevel u S)}
    (hQ : ∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t)
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c)) {k : Fin 3}
    (hk : cornerWall (wallStart k) = q) (m n : ℤ) {x : B.stdLevel u S} (hxb : x ∈ Q.base)
    (hx : B.wallMap hu q S (0, m * π) = x)
    (hy : B.wallMap hu q S (0, ((m + 2 * n : ℤ) : ℝ) * π) = x) :
    Q.classOf hxb hxb (segPath (B.wallMap hu q S) _ _ hx hy) =
      ((Q.coef true false (wallStart k))⁻¹ * Q.coef true false (wallEnd k)) ^ n := by
  by_cases hq : q ≠ 0
  · exact B.classOf_wall hu hQ hQc hq hk m n hxb hx hy
  push Not at hq
  subst hq
  obtain rfl : k = 0 := by fin_cases k <;> simp [cornerWall, wallStart] at hk ⊢
  set w := (Q.coef true false (wallStart 0))⁻¹ * Q.coef true false (wallEnd 0) with hw
  set Φ := B.wallMap hu 0 S
  let cc : ℤ → Fin 6 := fun l => if Even l then 1 else 0
  have hcc : ∀ l : ℤ, Φ (0, (l : ℝ) * π) = Q.corner (cc l) := fun l => by
    obtain ⟨c, hc, he⟩ := B.wallMap_int_eq_corner hu hQc 0 l
    refine he.trans (Subtype.ext ?_)
    have h1 : (Φ (0, (l : ℝ) * π) : M) = Q.corner c := congrArg Subtype.val he
    rw [← h1, hQc, cornerPoint, show Φ = B.wallMap hu 0 S from rfl,
      coe_wallMap B hu _ _ (by rw [abs_zero]; positivity), add_zero]
    by_cases hl : Even l
    · obtain ⟨i, rfl⟩ := hl
      simp only [cc, if_pos (Even.add_self i), cornerWall, cornerAngle, Matrix.cons_val]
      rw [show ((i + i : ℤ) : ℝ) * π = 0 + i * (2 * π) by push_cast; ring, ring_add_int]
    · obtain ⟨i, rfl⟩ := Int.not_even_iff_odd.1 hl
      simp only [cc, if_neg (Int.not_even_two_mul_add_one i), cornerWall, cornerAngle,
        Matrix.cons_val]
      rw [show ((2 * i + 1 : ℤ) : ℝ) * π = π + i * (2 * π) by push_cast; ring, ring_add_int]
  have hb : ∀ l : ℤ, Φ (0, (l : ℝ) * π) ∈ Q.base := fun l => hcc l ▸ Q.corner_mem _ _ _
  let γ : ∀ i l : ℤ, Path (Φ (0, (i : ℝ) * π)) (Φ (0, (l : ℝ) * π)) := fun i l =>
    segPath Φ _ _ rfl rfl
  have hhalf : ∀ l : ℤ, Q.classOf (hb l) (hb (l + 1)) (γ l (l + 1)) =
      if Even l then 1 else w := fun l => by
    have hmem : ∀ r, γ l (l + 1) r ∈ Q.quarter true (decide (Even l)) := fun r => by
      have e : AffineMap.lineMap ((0, (l : ℝ) * π) : ℝ × ℝ) ((0 : ℝ), ((l + 1 : ℤ) : ℝ) * π)
          (r : ℝ) = (0, (r : ℝ) * π + l * π) := by
        simp [AffineMap.lineMap_apply_module]
        ring
      rw [segPath_apply, e, hQ]
      refine ⟨(wallPhase S 0 + 0, ring 0 u ((r : ℝ) * π + l * π)), ⟨ring_mem_domain _ _ _,
        by simp [sin_wallPhase], ?_⟩, (coe_wallMap B hu _ _ (by rw [abs_zero]; positivity) _).symm⟩
      have hs : 0 ≤ Real.sin ((r : ℝ) * π) := Real.sin_nonneg_of_mem_Icc
        ⟨by nlinarith [r.2.1, Real.pi_pos], by nlinarith [r.2.2, Real.pi_pos]⟩
      have hR : 0 ≤ outerRadius u := by linarith [(radii_of_le hu).2]
      simp only [ring_im, Real.sin_add_int_mul_pi, Matrix.cons_val_zero]
      rcases Int.even_or_odd l with he | he
      · simp [he, he.neg_one_zpow, boolSign]
        positivity
      · simp [Int.not_even_iff_odd.2 he, he.neg_one_zpow, boolSign]
        positivity
    rw [Q.classOf_eq_coef_named (hcc l) (hcc (l + 1)) _ _ hmem]
    by_cases he : Even l
    · simp only [if_pos he, decide_eq_true he, Quarters.coef_base, inv_one, one_mul]
    · simp only [cc, if_neg he, if_pos (Int.even_add_one.2 he), decide_eq_false he]
      exact hw.symm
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

/-- The image of a point of a wall under an absorption. -/
theorem IsWallTurn.map_wallMap (hg : B.IsWallTurn q u S g)
    (hS : ∀ l, l ≠ q → (l ∈ S' ↔ l ∈ S)) (hSq : q ∈ S' ↔ q ∉ S)
    (f : C(B.stdLevel u S, B.stdLevel u S')) (hf : ∀ x, (f x : M) = g x) (j : Fin 3) {x : ℝ}
    (hx : |x| ≤ π / 2) (χ : ℝ) :
    f (B.wallMap hu j S (x, χ)) = if j = q then B.wallMap hu j S'
        (-x, χ + (α j * β j : ℤ) * (Real.cos (wallPhase S j) * π - 2 * x))
      else B.wallMap hu j S' (x, χ) := by
  refine Subtype.ext ?_
  rw [hf, coe_wallMap B hu _ _ hx]
  split_ifs with hj
  · subst hj
    rw [coe_wallMap B hu j S' (x := -x) (by rwa [abs_neg]), hg.wall _ _ (by
      rw [Real.cos_add, sin_wallPhase, zero_mul, sub_zero, ← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (Real.cos_nonneg_of_mem_Icc (abs_le.1 hx)))]
    congr 2
    · rcases cos_wallPhase_eq S j with ⟨-, h, h'⟩ | ⟨-, h, h'⟩
      · simp [wallPhase, h', hSq]; ring
      · simp [wallPhase, h', hSq]
    · congr 1
      rcases cos_wallPhase_eq S j with ⟨h1, h, -⟩ | ⟨h1, h, -⟩ <;> (rw [h1, h]; push_cast; ring)
  · rw [coe_wallMap B hu j S' hx, hg.others _ _ _ hj,
      show wallPhase S' j = wallPhase S j by
        simp only [wallPhase]
        split_ifs with h1 h2 h2
        exacts [rfl, absurd ((hS _ hj).1 h1) h2, absurd ((hS _ hj).2 h2) h1, rfl]]

/-- The corners go to the first quarter. -/
theorem IsWallTurn.map_corner_mem_base (hg : B.IsWallTurn q u S g)
    (hS : ∀ l, l ≠ q → (l ∈ S' ↔ l ∈ S)) (hSq : q ∈ S' ↔ q ∉ S)
    {Q : Quarters (B.stdLevel u S)}
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c))
    {Q' : Quarters (B.stdLevel u S')}
    (hQc' : ∀ c, (Q'.corner c : M) = B.pants (cornerPoint u S' c))
    (f : C(B.stdLevel u S, B.stdLevel u S')) (hf : ∀ x, (f x : M) = g x) (c : Fin 6) :
    f (Q.corner c) ∈ Q'.base := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, cornerAngle c = m * π := by
    obtain h | h : cornerAngle c = 0 ∨ cornerAngle c = π := by
      fin_cases c <;> simp [cornerAngle]
    exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
  obtain ⟨l, hl⟩ : ∃ l : ℤ, f (Q.corner c) =
      B.wallMap hu (cornerWall c) S' (0, (l : ℝ) * π) := by
    rw [← B.wallMap_corner hu hQc c, hg.map_wallMap B hu hS hSq f hf (cornerWall c)
      (by rw [abs_zero]; positivity), hm]
    split_ifs with h
    · rcases cos_wallPhase_eq S (cornerWall c) with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> rw [h1]
      · exact ⟨m + α (cornerWall c) * β (cornerWall c), by
          congr 1; exact Prod.ext (by norm_num) (by push_cast; ring)⟩
      · exact ⟨m - α (cornerWall c) * β (cornerWall c), by
          congr 1; exact Prod.ext (by norm_num) (by push_cast; ring)⟩
    · exact ⟨m, rfl⟩
  obtain ⟨d, -, hd⟩ := B.wallMap_int_eq_corner hu hQc' (cornerWall c) l
  rw [hl, hd]
  exact Q'.corner_mem _ _ _

open Classical in
/-- **The absorption on the coefficients**: on the negative half of the fibre they are multiplied
by powers of the loop of the wall, up to one conjugation. -/
theorem IsWallTurn.exists_mapHom_coef (hg : B.IsWallTurn q u S g)
    (hS : ∀ l, l ≠ q → (l ∈ S' ↔ l ∈ S)) (hSq : q ∈ S' ↔ q ∉ S)
    {Q : Quarters (B.stdLevel u S)}
    (hQ : ∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t)
    (hQc : ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c))
    {Q' : Quarters (B.stdLevel u S')}
    (hQ' : ∀ s t, Q'.quarter s t = B.signQuarter (B.stdLevel u S') s t)
    (hQc' : ∀ c, (Q'.corner c : M) = B.pants (cornerPoint u S' c))
    (f : C(B.stdLevel u S, B.stdLevel u S')) (hf : ∀ x, (f x : M) = g x)
    (h0 : f (Q.corner 0) ∈ Q'.base) {k : Fin 3} (hk : cornerWall (wallStart k) = q) :
    ∃ K, ∀ (s t : Bool) (c : Fin 6), Q.mapHom Q' f h0 (Q.coef s t c) = K *
      ((if s = false ∧ q = 0 then ((Q'.coef true false (wallStart k))⁻¹ *
          Q'.coef true false (wallEnd k)) ^ (if q ∈ S then α q * β q else -(α q * β q)) else 1) *
        Q'.coef s t c *
        (if s = false ∧ cornerWall c = q then ((Q'.coef true false (wallStart k))⁻¹ *
          Q'.coef true false (wallEnd k)) ^ (if q ∈ S then -(α q * β q) else α q * β q)
          else 1)) * K⁻¹ := by
  set w := (Q'.coef true false (wallStart k))⁻¹ * Q'.coef true false (wallEnd k)
  set N : ℤ := if q ∈ S then α q * β q else -(α q * β q) with hN
  have hNr : (N : ℝ) = (α q * β q : ℤ) * Real.cos (wallPhase S q) := by
    by_cases h : q ∈ S <;> simp [hN, wallPhase, h]
  have hNneg : (if q ∈ S then -(α q * β q) else α q * β q) = -N := by
    rw [hN]
    split_ifs <;> simp
  rw [hNneg]
  have hd := middleRegion_subset_domain u
  have hcos : ∀ s : Bool, Real.cos (boolSign s * (π / 2)) = 0 := fun s => by
    rw [cos_boolSign_mul, Real.cos_pi_div_two]
  let P : Bool → Bool → Set (B.stdLevel u S) := fun s t =>
    Q.quarter s t ∩ {x | f x ∈ Q'.quarter s t}
  have hPmem : ∀ (s t : Bool) (p : ℝ × ℂ), p ∈ signPoints s t → g (B.pants p) = B.pants p →
      ∀ x : B.stdLevel u S, (x : M) = B.pants p → x ∈ P s t := fun s t p hp hfix x hx =>
    ⟨by rw [hQ]; exact ⟨p, hp, hx.symm⟩, by
      show f x ∈ Q'.quarter s t
      rw [hQ']
      exact ⟨p, hp, by rw [hf, hx, hfix]⟩⟩
  let y : Bool → Fin 6 → B.stdLevel u S := fun s c =>
    B.wallMap hu (cornerWall c) S (armEnd S (cornerWall c) s, cornerAngle c)
  have harm : ∀ (c : Fin 6) (s : Bool), (y s c : M) =
      B.pants (boolSign s * (π / 2), ring (cornerWall c) u (cornerAngle c)) := fun c s => by
    obtain ⟨m, hm⟩ := arm_end_eq S (cornerWall c) s
    simp only [y]
    rw [coe_wallMap B hu _ _ (abs_armEnd _ _ _).le, hm, B.pants_add_two_pi (ring_mem_domain _ _ _)]
  -- between the ends of two arms
  have hjoin : ∀ (s t : Bool) (c : Fin 6), JoinedIn (P s t) (y s 0) (y s c) := by
    intro s t c
    have htop : ((boolSign s * (π / 2), arcPoint u t 0) : ℝ × ℂ).2 ∈ middleRegion u := by
      have hmid := (onStdLevel_cornerPoint hu S 0).2.1
      simpa using (middle_lift hu hmid (t := t) (by simp [cornerPoint_im]) (r := 1)
        ⟨zero_le_one, le_rfl⟩).2.2
    let top : B.stdLevel u S := ⟨B.pants (boolSign s * (π / 2), arcPoint u t 0),
      (B.pants_mem_stdLevel hu S (hd htop)).2 ⟨htop, Or.inl (hcos s)⟩⟩
    have hto : ∀ c, JoinedIn (P s t) (y s c) top := fun c => by
      refine B.joinedIn_middle hu S (z := ring (cornerWall c) u (cornerAngle c))
        ((ring_mem_middleRegion_iff hu hu _ _).2 le_rfl)
        (le_of_eq (by rw [show (ring (cornerWall c) u (cornerAngle c)).im = 0 from
          cornerPoint_im u S c, mul_zero]))
        (fun w hw hw' x hx => hPmem s t _ ⟨hd hw, ?_, hw'⟩ (hg.middle _ w hw (hcos s)) x hx)
        (harm c s) rfl
      rw [sin_boolSign_mul, Real.sin_pi_div_two, mul_one, boolSign_mul_self]
      exact zero_le_one
    exact (hto 0).trans (hto c).symm
  have hcb : ∀ c, f (Q.corner c) ∈ Q'.base := fun c =>
    hg.map_corner_mem_base B hu hS hSq hQc hQc' f hf c
  -- an arm goes to an arm and a turn about its wall
  have hsplit : ∀ c, ∃ X, ∀ s t, ∃ (a : Path (y s c) (Q.corner c))
      (a' : Path (f (y s c)) (Q'.corner c)) (W : Path (Q'.corner c) (f (Q.corner c))),
      (∀ r, a r ∈ Q.quarter s t) ∧ (∀ r, a' r ∈ Q'.quarter s t) ∧
      Path.Homotopic.Quotient.mk (a.map f.continuous) = Path.Homotopic.Quotient.mk (a'.trans W) ∧
      Q'.classOf (Q'.corner_mem _ _ _) (hcb c) W =
        (if s = false ∧ cornerWall c = q then w ^ (-N) else 1) * X := by
    intro c
    set j := cornerWall c with hj
    obtain ⟨m, hm⟩ : ∃ m : ℤ, cornerAngle c = m * π := by
      obtain h | h : cornerAngle c = 0 ∨ cornerAngle c = π := by
        fin_cases c <;> simp [cornerAngle]
      exacts [⟨0, by simp [h]⟩, ⟨1, by simp [h]⟩]
    have hcen : B.wallMap hu j S (0, (m : ℝ) * π) = Q.corner c := by
      rw [← hm]
      exact B.wallMap_corner hu hQc c
    have hcen' : ∀ n : ℤ, B.wallMap hu j S' (0, ((m + 2 * n : ℤ) : ℝ) * π) = Q'.corner c :=
        fun n => by
      rw [← B.wallMap_corner hu hQc' c, ← hj, hm]
      refine Subtype.ext ?_
      rw [coe_wallMap B hu _ _ (by rw [abs_zero]; positivity),
        coe_wallMap B hu _ _ (by rw [abs_zero]; positivity),
        show ((m + 2 * n : ℤ) : ℝ) * π = m * π + n * (2 * π) by push_cast; ring, ring_add_int]
    have hy : ∀ s, B.wallMap hu j S (armEnd S j s, (m : ℝ) * π) = y s c := fun s => by
      simp only [y, ← hj, hm]
    have hclamp : ∀ {s : Bool} (r : unitInterval),
        |(1 - (r : ℝ)) * armEnd S j s| ≤ π / 2 := fun {s} r => by
      rw [abs_mul, abs_armEnd, abs_of_nonneg (by linarith [r.2.2])]
      nlinarith [r.2.1, Real.pi_pos]
    have harm_at : ∀ (s : Bool) (r : unitInterval),
        segPath (B.wallMap hu j S) _ _ (hy s) hcen r =
          B.wallMap hu j S ((1 - (r : ℝ)) * armEnd S j s, (m : ℝ) * π) := fun s r => by
      rw [segPath_apply]
      congr 1
      simp [AffineMap.lineMap_apply_module]
      ring
    by_cases hc : j = q
    swap
    · -- an arm that is kept
      have harmS : ∀ s, armEnd S' j s = armEnd S j s := fun s => by
        simp only [armEnd, wallPhase]
        split_ifs with h1 h2 h2
        exacts [rfl, absurd ((hS _ hc).1 h1) h2, absurd ((hS _ hc).2 h2) h1, rfl]
      have hfc : Q'.corner c = f (Q.corner c) := by
        rw [← hcen, hg.map_wallMap B hu hS hSq f hf j (by rw [abs_zero]; positivity), if_neg hc,
          ← hcen' 0]
        simp
      refine ⟨1, fun s t => ⟨segPath (B.wallMap hu j S) _ _ (hy s) hcen,
        ((segPath (B.wallMap hu j S) _ _ (hy s) hcen).map f.continuous).cast rfl hfc,
        (Path.refl (Q'.corner c)).cast rfl hfc.symm,
        B.segPath_arm_mem hu hQ j m t (hy s) hcen, fun r => ?_, ?_, ?_⟩⟩
      · have hend : B.wallMap hu j S' (0, (m : ℝ) * π) = Q'.corner c := by
          simpa using hcen' 0
        have hend0 : B.wallMap hu j S' (armEnd S' j s, (m : ℝ) * π) = f (y s c) := by
          rw [← hy s, hg.map_wallMap B hu hS hSq f hf j (abs_armEnd _ _ _).le, if_neg hc, harmS]
        convert B.segPath_arm_mem hu hQ' j m t hend0 hend r using 1
        rw [Path.cast_coe, Path.map_coe, comp_apply, harm_at, segPath_apply,
          hg.map_wallMap B hu hS hSq f hf j (hclamp r), if_neg hc, harmS]
        congr 1
        simp [AffineMap.lineMap_apply_module]
        ring
      · refine Path.Homotopic.Quotient.eq.2 (Nonempty.intro ?_)
        set x := (segPath (B.wallMap hu j S) _ _ (hy s) hcen).map f.continuous
        have e : (x.cast rfl hfc).trans ((Path.refl (Q'.corner c)).cast rfl hfc.symm) =
            x.trans (Path.refl _) := Path.ext (funext fun r => by
          simp only [Path.trans_apply, Path.cast_coe]
          split_ifs <;> simp [hfc])
        exact e ▸ (Path.Homotopy.transRefl x).symm
      · rw [if_neg fun h => hc h.2, one_mul]
        exact Q'.classOf_base _ _ fun _ => Q'.corner_mem _ _ _
    -- the wall
    subst hc
    let G : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (-max (-(π / 2)) (min (π / 2) p.1),
      p.2 + (α j * β j : ℤ) * (Real.cos (wallPhase S j) * π) -
        2 * (α j * β j : ℤ) * max (-(π / 2)) (min (π / 2) p.1)), by fun_prop⟩
    have hG : f.comp (B.wallMap hu j S) = (B.wallMap hu j S').comp G :=
      ContinuousMap.ext fun p => by
        have hxm : |max (-(π / 2)) (min (π / 2) p.1)| ≤ π / 2 := abs_le.2
          ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
        have h := hg.map_wallMap B hu hS hSq f hf j hxm p.2
        rw [if_pos rfl] at h
        refine Eq.trans ?_ (h.trans ?_)
        · show f (B.wallMap hu j S p) = f _
          congr 1
          refine Subtype.ext ?_
          rw [coe_wallMap B hu _ _ hxm]
          rfl
        · show B.wallMap hu j S' _ = B.wallMap hu j S' _
          congr 1
          exact Prod.ext rfl (by simp [G]; ring)
    have hG0 : G (0, (m : ℝ) * π) = (0, ((m + N : ℤ) : ℝ) * π) := by
      have h : max (-(π / 2)) (min (π / 2) (0 : ℝ)) = 0 := by
        rw [min_eq_right (by positivity), max_eq_right (neg_nonpos.2 (by positivity))]
      simp only [G, ContinuousMap.coe_mk, h, neg_zero, mul_zero, sub_zero, Prod.mk.injEq, true_and]
      push_cast
      rw [show (N : ℝ) = _ from hNr]
      push_cast
      ring
    have hneg : ∀ s, armEnd S' j s = -armEnd S j s := fun s => by
      by_cases h : j ∈ S <;> simp [armEnd, wallPhase, h, hSq]
    have hGe : ∀ s, G (armEnd S j s, (m : ℝ) * π) =
        (armEnd S' j s, ((m + 2 * (if s then 0 else N) : ℤ) : ℝ) * π) := fun s => by
      have he := abs_le.1 (abs_armEnd S j s).le
      have h : max (-(π / 2)) (min (π / 2) (armEnd S j s)) = armEnd S j s := by
        rw [min_eq_right he.2, max_eq_right he.1]
      simp only [G, ContinuousMap.coe_mk, h, hneg, Prod.mk.injEq, true_and]
      cases s <;> simp only [armEnd, boolSign, Bool.false_eq_true, if_false, if_true] <;>
        push_cast [hNr] <;> ring
    have hmid : B.wallMap hu j S' (0, ((m + N : ℤ) : ℝ) * π) = f (Q.corner c) := by
      rw [← hG0, ← hcen]
      exact (DFunLike.congr_fun hG _).symm
    let W : ∀ n : ℤ, Path (Q'.corner c) (f (Q.corner c)) := fun n =>
      segPath (B.wallMap hu j S') _ _ (hcen' n) hmid
    refine ⟨Q'.classOf (Q'.corner_mem _ _ _) (hcb c) (W 0), fun s t => ?_⟩
    have hend : B.wallMap hu j S'
        (armEnd S' j s, ((m + 2 * (if s then 0 else N) : ℤ) : ℝ) * π) = f (y s c) := by
      rw [← hGe, ← hy s]
      exact (DFunLike.congr_fun hG _).symm
    refine ⟨segPath (B.wallMap hu j S) _ _ (hy s) hcen,
      segPath (B.wallMap hu j S') _ _ hend (hcen' (if s then 0 else N)),
      W (if s then 0 else N), B.segPath_arm_mem hu hQ j m t (hy s) hcen,
      B.segPath_arm_mem hu hQ' j _ t hend (hcen' _), ?_, ?_⟩
    · rw [segPath_map, segPath_congr (g := (B.wallMap hu j S').comp G)
        (ha' := (DFunLike.congr_fun hG _).symm.trans (congrArg f (hy s)))
        (hb' := (DFunLike.congr_fun hG _).symm.trans (congrArg f hcen))
        fun r _ => DFunLike.congr_fun hG _]
      simp only [segPath_comp, W, Path.Homotopic.Quotient.mk_trans]
      rw [segPath_trans]
      congr 1
      exact segPath_congr fun r _ => by rw [hGe, hG0]
    cases s
    · simp only [Bool.false_eq_true, if_false, true_and, if_true]
      have hx0 : B.wallMap hu j S' (0, (((m + 2 * N) + 2 * -N : ℤ) : ℝ) * π) = Q'.corner c := by
        rw [show m + 2 * N + 2 * -N = m + 2 * 0 by ring]
        exact hcen' 0
      have hwall := B.classOf_wall_any hu hQ' hQc' hk (m + 2 * N) (-N)
        (Q'.corner_mem true true c) (hcen' N) hx0
      rw [← hwall, ← Q'.classOf_trans]
      refine Q'.classOf_congr ?_
      simp only [W, Path.Homotopic.Quotient.mk_trans]
      have e : segPath (B.wallMap hu j S') _ _ (hcen' 0) hmid =
          segPath (B.wallMap hu j S') _ _ hx0 hmid :=
        segPath_congr fun r _ => by congr 2; push_cast; ring_nf
      rw [e, segPath_trans]
    · simp [W]
  -- the value
  choose X hX using hsplit
  refine ⟨(X 0)⁻¹, fun s t c => ?_⟩
  have hval : ∀ s t, ∃ p : Path (Q.corner 0) (Q.corner c), (∀ r, p r ∈ Q.quarter s t) ∧
      Q'.classOf h0 (hcb c) (p.map f.continuous) =
        (X 0)⁻¹ * (if s = false ∧ q = 0 then w ^ N else 1) * Q'.coef s t c *
          ((if s = false ∧ cornerWall c = q then w ^ (-N) else 1) * X c) := by
    intro s t
    obtain ⟨a₀, a₀', W₀, ha₀, ha₀', he₀, hW₀⟩ := hX 0 s t
    obtain ⟨a, a', W, ha, ha', he, hW⟩ := hX c s t
    set mid := (hjoin s t c).somePath
    refine ⟨(a₀.symm.trans mid).trans a, fun r => ?_, ?_⟩
    · have := (Path.trans_range (a₀.symm.trans mid) a).le (mem_range_self r)
      rw [Path.trans_range, Path.symm_range] at this
      rcases this with (⟨r', hr'⟩ | ⟨r', hr'⟩) | ⟨r', hr'⟩ <;> rw [← hr']
      exacts [ha₀ r', ((hjoin s t c).somePath_mem r').1, ha r']
    rw [Q'.classOf_congr (q := ((W₀.symm.trans ((a₀'.symm.trans
      (mid.map f.continuous)).trans a')).trans W)) ?_, Q'.classOf_trans h0 (Q'.corner_mem _ _ c)
      (hcb c), Q'.classOf_trans h0 (Q'.corner_mem _ _ 0) (Q'.corner_mem _ _ c), hW,
      Q'.classOf_eq_coef (s := s) (t := t) ?_, Q'.coef_corner_zero, inv_one, one_mul]
    · congr 2
      have h := (Q'.classOf_trans h0 (Q'.corner_mem _ _ 0) (hcb 0) W₀.symm W₀).symm
      rw [Q'.classOf_congr (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm_trans W₀)),
        Q'.classOf_base h0 h0 fun _ => h0, mul_eq_one_iff_eq_inv, hW₀, mul_inv_rev,
        show cornerWall 0 = 0 from rfl] at h
      rw [h]
      by_cases hs : s = false ∧ q = 0
      · rw [if_pos hs, if_pos ⟨hs.1, hs.2.symm⟩, zpow_neg, inv_inv]
      · rw [if_neg hs, if_neg fun g => hs ⟨g.1, g.2.symm⟩, inv_one]
    · refine forall_mem_range.1 ?_
      rw [Path.trans_range, Path.trans_range, Path.symm_range]
      rintro v ((⟨r', rfl⟩ | ⟨r', rfl⟩) | ⟨r', rfl⟩)
      exacts [ha₀' r', ((hjoin s t c).somePath_mem r').2, ha' r']
    · have hsym : Path.Homotopic.Quotient.mk (a₀.symm.map f.continuous) =
          (Path.Homotopic.Quotient.mk (a₀'.trans W₀)).symm := by
        rw [← he₀, ← Path.Homotopic.Quotient.mk_symm]
        exact congrArg _ (Path.ext rfl)
      have hrev : (Path.Homotopic.Quotient.mk (a₀'.trans W₀)).symm = Path.Homotopic.Quotient.trans
          (Path.Homotopic.Quotient.mk W₀).symm (Path.Homotopic.Quotient.mk a₀').symm := by
        rw [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm]
      rw [Path.Homotopic.Quotient.mk_trans] at hrev
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans, hsym, hrev, he,
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨p, hp, hpv⟩ := hval s t
  obtain ⟨p₀, hp₀, hp₀v⟩ := hval true true
  rw [Q.mapHom_coef Q' f h0 (hcb c) hp hp₀, hpv, hp₀v, Q'.coef_base]
  simp only [Bool.true_eq_false, false_and, if_false, mul_one, one_mul, inv_inv]
  group

end Manifold3.SeifertBlocks

end
