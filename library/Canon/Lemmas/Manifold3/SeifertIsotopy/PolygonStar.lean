/-
The disc about a vertex of a glued polygon.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.PolygonGluing
import Canon.Lemmas.Surface.ClosedTypes.Gluing

/-!
# Stars of vertices

The corners of a class of vertices, each half a square in its coordinates, are glued in their
cyclic order into a disc.

## Main results

* `Manifold3.SeifertIsotopy.PolygonGluing.cellPoint_eq_iff`: the gluing at corners.
* `Manifold3.SeifertIsotopy.PolygonGluing.exists_starChart`: the chart of the star.
-/

open Set Function Topology Metric Real

noncomputable section

namespace Manifold3.SeifertIsotopy.PolygonGluing

variable {n : ℕ} {B : Type*} [TopologicalSpace B] {F : ℂ → B} (P : PolygonGluing n F)

/-- The corner and end of the half side glued to a half side at a corner. -/
def otherHalf (k : ℕ) (e : Bool) : ℕ × Bool :=
  (sideCorner n (P.partner (cornerSide n k e)) (e ^^ P.rev (cornerSide n k e)),
    e ^^ P.rev (cornerSide n k e))

/-- The place of a half side in the cyclic order of its corners. -/
def ray (k : ℕ) (out : Bool) : ℕ :=
  (P.place k + (out ^^ P.mirror k).toNat) % P.deg (P.cls k)

/-- The closed cell of a class of corners. -/
def cell (c : ℕ) (ρ : ℝ) : Set B :=
  {x | ∃ k < n, P.cls k = c ∧ ∃ u d, |u| ≤ ρ ∧ d ∈ Icc 0 ρ ∧ x = P.cellPoint k u d}

/-- The open cell of a class of corners. -/
def openCell (c : ℕ) (ρ : ℝ) : Set B :=
  {x | ∃ k < n, P.cls k = c ∧ ∃ u d, |u| < ρ ∧ d ∈ Ico 0 ρ ∧ x = P.cellPoint k u d}

/-- A point off the spoke of its corner lies at the height `|u| / 4` from that end of a side. -/
theorem cellPoint_eq_polar {k : ℕ} (hk : k < n) (u d : ℝ) :
    P.cellPoint k u d = F (((1 - d / 3 : ℝ) : ℂ) *
      rim n (cornerSide n k (decide (u < 0)) + flipParam (decide (u < 0)) (|u| / 4))) := by
  rw [cellPoint, ← rim_corner hk]
  congr 4
  by_cases h : u < 0
  · simp [h, abs_of_neg h]
    ring
  · simp [h, abs_of_nonneg (not_lt.1 h)]

/-- Parameters near the ends of a side determine the ends. -/
theorem eq_of_flipParam_eq {e e' : Bool} {a a' : ℝ} (ha : a < 1 / 2) (ha' : a' < 1 / 2)
    (h : flipParam e a = flipParam e' a') : e = e' ∧ a = a' := by
  cases e <;> cases e' <;> simp [flipParam] at h ⊢ <;> linarith

/-- **The gluing at corners.** -/
theorem cellPoint_eq_iff {k k' : ℕ} (hk : k < n) (hk' : k' < n) {u u' d d' : ℝ} (hu : |u| < 2)
    (hu' : |u'| < 2) (hd : d ∈ Ico (0 : ℝ) 3) (hd' : d' ∈ Ico (0 : ℝ) 3) :
    P.cellPoint k u d = P.cellPoint k' u' d' ↔
      d = d' ∧ |u| = |u'| ∧ ((k = k' ∧ u = u') ∨ (d = 0 ∧ u = 0 ∧ P.cls k = P.cls k') ∨
        (d = 0 ∧ u ≠ 0 ∧ P.otherHalf k (decide (u < 0)) = (k', decide (u' < 0)))) := by
  have hr : ∀ {d : ℝ}, d ∈ Ico (0 : ℝ) 3 → 1 - d / 3 ∈ Ioc (0 : ℝ) 1 := fun hd =>
    ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hmem : ∀ {v : ℝ}, v ≠ 0 → |v| < 2 →
      flipParam (decide (v < 0)) (|v| / 4) ∈ Ioo (0 : ℝ) 1 := fun hv hv2 =>
    flipParam_mem ⟨by have := abs_pos.2 hv; linarith, by linarith⟩ _
  have hspoke : ∀ k d, P.cellPoint k 0 d = F (((1 - d / 3 : ℝ) : ℂ) * rim n k) := fun k d => by
    rw [cellPoint, zero_div, add_zero]
  rcases eq_or_ne u 0 with rfl | hu0 <;> rcases eq_or_ne u' 0 with rfl | hu0'
  · rw [hspoke, hspoke]
    constructor
    · intro h
      by_cases h1 : d = 0 ∧ d' = 0
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [zero_div, sub_zero, Complex.ofReal_one, one_mul] at h
        exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl, (P.vertex_eq_iff k hk k' hk').1 h⟩)⟩
      have hn : ∀ {d : ℝ} (z : Circle), d ∈ Ico (0 : ℝ) 3 →
          ‖((1 - d / 3 : ℝ) : ℂ) * z‖ = 1 - d / 3 := fun z hd => by
        rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
          Real.norm_of_nonneg (hr hd).1.le]
      have he : ((1 - d / 3 : ℝ) : ℂ) * rim n k = ((1 - d' / 3 : ℝ) : ℂ) * rim n k' := by
        rcases (hd.1).lt_or_eq with h2 | h2
        · exact P.apply_eq_of_norm_lt _ _ (by rw [hn _ hd]; linarith)
            (by rw [hn _ hd']; exact (hr hd').2) h
        · exact (P.apply_eq_of_norm_lt _ _ (by
            rw [hn _ hd']
            have := lt_of_le_of_ne hd'.1 fun h3 => h1 ⟨h2.symm, h3.symm⟩
            linarith) (by rw [hn _ hd]; exact (hr hd).2) h.symm).symm
      have hdd : 1 - d / 3 = 1 - d' / 3 := by rw [← hn (rim n k) hd, he, hn _ hd']
      rw [hdd] at he
      obtain ⟨rfl, -⟩ := eq_of_rim_eq hk hk' (s := 0) (u := 0) ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩
        (by
          rw [add_zero, add_zero]
          exact Subtype.coe_injective
            (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr hd').1.ne') he))
      exact ⟨by linarith, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨rfl, -, ⟨rfl, -⟩ | ⟨rfl, -, h⟩ | ⟨-, h, -⟩⟩
      · rfl
      · simpa using (P.vertex_eq_iff k hk k' hk').2 h
      · exact absurd rfl h
  · rw [hspoke, P.cellPoint_eq_polar hk']
    refine iff_of_false (fun h => P.apply_polar_ne_spoke (cornerSide_lt hk' _) hk (hmem hu0' hu')
      (hr hd') (hr hd) h.symm) ?_
    rintro ⟨-, h, -⟩
    exact hu0' (by simpa using h.symm)
  · rw [hspoke, P.cellPoint_eq_polar hk]
    refine iff_of_false (P.apply_polar_ne_spoke (cornerSide_lt hk _) hk' (hmem hu0 hu)
      (hr hd) (hr hd')) ?_
    rintro ⟨-, h, -⟩
    exact hu0 (by simpa using h)
  rw [P.cellPoint_eq_polar hk, P.cellPoint_eq_polar hk',
    P.apply_polar_eq_iff (cornerSide_lt hk _) (cornerSide_lt hk' _) (hmem hu0 hu)
      (hmem hu0' hu') (hr hd) (hr hd')]
  have hflip : ∀ (b e : Bool) (a : ℝ), flipParam b (flipParam e a) = flipParam (e ^^ b) a := by
    intro b e a
    cases b <;> cases e <;> simp [flipParam]
  constructor
  · rintro ⟨hdd, hcase⟩
    obtain rfl : d = d' := by linarith
    rcases hcase with ⟨hl, hp⟩ | ⟨h1, hl, hp⟩
    · obtain ⟨he, ha⟩ := eq_of_flipParam_eq (by linarith) (by linarith) hp
      have hkk : k' = k := by
        rw [← sideCorner_cornerSide hk' (decide (u' < 0)), hl, he,
          sideCorner_cornerSide hk]
      refine ⟨rfl, by linarith, Or.inl ⟨hkk.symm, ?_⟩⟩
      have hiff : (u' < 0) ↔ (u < 0) := decide_eq_decide.1 he
      by_cases h : u < 0
      · rw [abs_of_neg h, abs_of_neg (hiff.2 h)] at ha; linarith
      · rw [abs_of_nonneg (not_lt.1 h), abs_of_nonneg (not_lt.1 (mt hiff.1 h))] at ha; linarith
    · rw [hflip] at hp
      obtain ⟨he, ha⟩ := eq_of_flipParam_eq (by linarith) (by linarith) hp
      refine ⟨rfl, by linarith, Or.inr (Or.inr ⟨by linarith, hu0, ?_⟩)⟩
      rw [otherHalf, Prod.mk.injEq, ← he, ← hl, sideCorner_cornerSide hk']
      exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, ha, ⟨rfl, rfl⟩ | ⟨-, h, -⟩ | ⟨rfl, -, ho⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd h hu0
    · rw [otherHalf, Prod.mk.injEq] at ho
      refine ⟨rfl, Or.inr ⟨by simp, ?_, ?_⟩⟩
      · rw [← ho.2, ← ho.1, cornerSide_sideCorner (P.partner_lt _ (cornerSide_lt hk _))]
      · rw [hflip, ← ho.2, ha]

/-- A glued half side is at the same class and on the same ray, and it is another one. -/
theorem otherHalf_spec {k : ℕ} (hk : k < n) (e : Bool) :
    (P.otherHalf k e).1 < n ∧ P.otherHalf k e ≠ (k, e) ∧
      P.cls (P.otherHalf k e).1 = P.cls k ∧
      P.ray (P.otherHalf k e).1 (!(P.otherHalf k e).2) = P.ray k (!e) := by
  have hl := cornerSide_lt hk e
  obtain ⟨h1, h2⟩ := P.ray_eq _ hl e
  rw [sideCorner_cornerSide hk] at h1 h2
  refine ⟨sideCorner_lt (P.partner_lt _ hl) _, fun h => ?_, h1.symm, h2.symm⟩
  rw [otherHalf, Prod.mk.injEq] at h
  rw [h.2] at h
  exact P.partner_ne _ hl (by
    rw [← cornerSide_sideCorner (P.partner_lt _ hl) e, h.1])

/-- **Two half sides lie on each ray**: a half side and the one glued to it. -/
theorem ray_eq_ray_iff {k k' : ℕ} (hk : k < n) (hk' : k' < n) (hc : P.cls k = P.cls k')
    (o o' : Bool) :
    P.ray k o = P.ray k' o' ↔ (k' = k ∧ o' = o) ∨ P.otherHalf k (!o) = (k', !o') := by
  obtain ⟨hlt, hne, hcls, hray⟩ := P.otherHalf_spec hk (!o)
  rw [Bool.not_not] at hray
  have key : ∀ {a b : ℕ} {p q : Bool}, a < n → b < n → P.cls a = P.cls b → P.ray a p = P.ray b q →
      (p ^^ P.mirror a) = (q ^^ P.mirror b) → a = b ∧ p = q := by
    intro a b p q ha hb hab h hδ
    rw [ray, ray, hab, hδ] at h
    have hpl : P.place a = P.place b := by
      have := Nat.ModEq.add_right_cancel' _ h
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (hab ▸ P.place_lt a ha),
        Nat.mod_eq_of_lt (P.place_lt b hb)] at this
    obtain rfl := P.place_injective a ha b hb hab hpl
    exact ⟨rfl, by cases p <;> cases q <;> cases hm : P.mirror a <;> simp [hm] at hδ ⊢⟩
  constructor
  · intro h
    by_cases h1 : (o ^^ P.mirror k) = (o' ^^ P.mirror k')
    · obtain ⟨rfl, rfl⟩ := key hk hk' hc h h1
      exact Or.inl ⟨rfl, rfl⟩
    refine Or.inr ?_
    by_cases h2 : ((!(P.otherHalf k (!o)).2) ^^ P.mirror (P.otherHalf k (!o)).1) =
        (o ^^ P.mirror k)
    · obtain ⟨e1, e2⟩ := key hlt hk hcls hray h2
      exact absurd (Prod.ext e1 ((Bool.not_not _).symm.trans (congrArg (!·) e2))) hne
    · obtain ⟨e1, e2⟩ := key hlt hk' (hcls.trans hc) (hray.trans h) (by
        revert h1 h2
        cases (o ^^ P.mirror k) <;> cases (o' ^^ P.mirror k') <;>
          cases ((!(P.otherHalf k (!o)).2) ^^ P.mirror (P.otherHalf k (!o)).1) <;> simp)
      exact Prod.ext e1 ((Bool.not_not _).symm.trans (congrArg (!·) e2))
  · rintro (⟨rfl, rfl⟩ | h)
    · rfl
    · rw [h, Bool.not_not] at hray
      exact hray.symm

/-- The height of the half square at the parameter. -/
def squareHeight (τ : ℝ) : ℝ := max |τ| (1 - |τ|)

/-- The height is positive. -/
theorem squareHeight_pos (τ : ℝ) : 0 < squareHeight τ := by
  rcases le_or_gt |τ| (1 / 2) with h | h
  · exact lt_max_of_lt_right (by linarith)
  · exact lt_max_of_lt_left (by linarith)

/-- The coordinates of a point of the half square. -/
theorem squareCoord_spec {ρ τ : ℝ} (hρ : 0 ≤ ρ) (hτ : τ ∈ Icc (-1 : ℝ) 1) :
    |ρ * (τ / squareHeight τ)| ≤ ρ ∧ ρ * ((1 - |τ|) / squareHeight τ) ∈ Icc 0 ρ ∧
      max |ρ * (τ / squareHeight τ)| (ρ * ((1 - |τ|) / squareHeight τ)) = ρ ∧
      (0 < ρ → τ = ρ * (τ / squareHeight τ) /
        (|ρ * (τ / squareHeight τ)| + ρ * ((1 - |τ|) / squareHeight τ))) := by
  have hM := squareHeight_pos τ
  have h1 : |τ| ≤ 1 := abs_le.2 hτ
  have hu : |ρ * (τ / squareHeight τ)| = ρ * (|τ| / squareHeight τ) := by
    rw [abs_mul, abs_div, abs_of_nonneg hρ, abs_of_pos hM]
  have hmax : max (ρ * (|τ| / squareHeight τ)) (ρ * ((1 - |τ|) / squareHeight τ)) = ρ := by
    rw [← mul_max_of_nonneg _ _ hρ, max_div_div_right hM.le, ← squareHeight, div_self hM.ne',
      mul_one]
  refine ⟨?_, ⟨by have := div_nonneg (sub_nonneg.2 h1) hM.le; positivity, ?_⟩,
    by rw [hu, hmax], fun hρ0 => ?_⟩
  · rw [hu]
    exact (le_max_left _ _).trans hmax.le
  · exact (le_max_right _ _).trans hmax.le
  · rw [hu]
    field_simp
    ring

/-- Every point of the half square has coordinates. -/
theorem exists_squareCoord (u : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∃ τ ∈ Icc (-1 : ℝ) 1, max |u| d * (τ / squareHeight τ) = u ∧
      max |u| d * ((1 - |τ|) / squareHeight τ) = d := by
  rcases eq_or_lt_of_le (add_nonneg (abs_nonneg u) hd) with h | h
  · have hu : |u| = 0 := by linarith [abs_nonneg u]
    obtain rfl : d = 0 := by linarith
    rw [abs_eq_zero.1 hu]
    exact ⟨0, by simp, by simp, by simp⟩
  refine ⟨u / (|u| + d), ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ h]
    linarith [neg_abs_le u]
  · rw [div_le_one h]
    linarith [le_abs_self u]
  have ha : |u / (|u| + d)| = |u| / (|u| + d) := by rw [abs_div, abs_of_pos h]
  have hb : 1 - |u| / (|u| + d) = d / (|u| + d) := by
    field_simp
    ring
  have hm : 0 < max |u| d := by
    rcases hd.eq_or_lt with rfl | hd'
    · exact lt_max_of_lt_left (by linarith)
    · exact lt_max_of_lt_right hd'
  rw [squareHeight, ha, hb, max_div_div_right h.le, div_div_div_cancel_right₀ h.ne',
    div_div_div_cancel_right₀ h.ne']
  exact ⟨mul_div_cancel₀ _ hm.ne', mul_div_cancel₀ _ hm.ne'⟩

/-- **The chart of a star.** -/
theorem exists_starChart [T2Space B] (hB : ∀ x : B, Surface.IsPlanarAt x) {η : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) {k₀ : ℕ} (hk₀ : k₀ < n) :
    ∃ D : ℂ → B, IsOpenEmbedding D ∧ range D ⊆ P.cell (P.cls k₀) (1 + η) ∧
      D '' closedBall 0 1 = P.cell (P.cls k₀) 1 ∧ D '' ball 0 1 = P.openCell (P.cls k₀) 1 := by
  set c := P.cls k₀ with hc
  set m := P.deg c with hm
  have hm0 : 0 < m := Nat.zero_lt_of_lt (P.place_lt k₀ hk₀)
  let K : Set ℕ := {k | k < n ∧ P.cls k = c}
  have : Finite K := ((finite_lt_nat n).subset fun k hk => hk.1).to_subtype
  let turn : Bool → ℝ → ℝ := fun b τ => if b then (1 - τ) / 2 else (1 + τ) / 2
  have hturn : ∀ b, Continuous (turn b) := fun b => by
    cases b
    exacts [(continuous_const.add continuous_id).div_const 2,
      (continuous_const.sub continuous_id).div_const 2]
  let Dom := K × Icc (0 : ℝ) (1 + η) × Icc (-1 : ℝ) 1
  let Ψ : Dom → closedBall (0 : ℂ) (1 + η) := fun p =>
    ⟨((p.2.1 : ℝ) : ℂ) * rim m (P.place p.1 + turn (P.mirror p.1) p.2.2), by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg p.2.1.2.1]
      exact p.2.1.2.2⟩
  let χ : Dom → B := fun p => P.cellPoint p.1 ((p.2.1 : ℝ) * ((p.2.2 : ℝ) / squareHeight p.2.2))
    ((p.2.1 : ℝ) * ((1 - |(p.2.2 : ℝ)|) / squareHeight p.2.2))
  have hΨn : ∀ p : Dom, ‖(Ψ p : ℂ)‖ = p.2.1 := fun p => by
    simp [Ψ, Circle.norm_coe, abs_of_nonneg p.2.1.2.1]
  have hΨc : Continuous Ψ := by
    refine continuous_prod_of_discrete_left.2 fun k => Continuous.subtype_mk ?_ _
    have := hturn (P.mirror k)
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_rim m).comp (g := rim m)
        (f := fun x : Icc (0 : ℝ) (1 + η) × Icc (-1 : ℝ) 1 =>
          (P.place k : ℝ) + turn (P.mirror k) x.2)
        (continuous_const.add (this.comp (continuous_subtype_val.comp continuous_snd)))))
  have hχc : Continuous χ := by
    refine continuous_prod_of_discrete_left.2 fun k => ?_
    refine P.continuous.comp ((Complex.continuous_ofReal.comp ?_).mul
      (continuous_subtype_val.comp ((continuous_rim n).comp ?_)))
    all_goals
      simp only [squareHeight]
      fun_prop (disch := intros; exact (squareHeight_pos _).ne')
  have hrimnat : ∀ a : ℕ, rim m a = rim m ((a % m : ℕ) + (0 : ℝ)) := fun a => by
    rw [rim_eq_rim_iff hm0]
    refine ⟨((a / m : ℕ) : ℤ), ?_⟩
    have := congrArg (Nat.cast (R := ℝ)) (Nat.mod_add_div a m)
    simp only [Nat.cast_add, Nat.cast_mul] at this
    simp only [Int.cast_natCast, add_zero]
    linarith
  have hmem : ∀ (b : Bool) {τ : ℝ}, τ ∈ Icc (-1 : ℝ) 1 → turn b τ ∈ Icc (0 : ℝ) 1 := by
    intro b τ hτ
    cases b <;> exact ⟨by simp [turn]; linarith [hτ.1, hτ.2],
      by simp [turn]; linarith [hτ.1, hτ.2]⟩
  have hend : ∀ (k : ℕ) (o : Bool), turn (P.mirror k) (if o then 1 else -1) =
      ((o ^^ P.mirror k).toNat : ℝ) := fun k o => by
    cases o <;> cases hb : P.mirror k <;> simp [turn]
  -- the angles agree exactly when the corners are glued
  have hangle : ∀ (k k' : K) (τ τ' : ℝ), τ ∈ Icc (-1 : ℝ) 1 → τ' ∈ Icc (-1 : ℝ) 1 →
      (rim m (P.place k + turn (P.mirror k) τ) = rim m (P.place k' + turn (P.mirror k') τ') ↔
        ((k : ℕ) = k' ∧ τ = τ') ∨ ∃ o o' : Bool, τ = (if o then 1 else -1) ∧
          τ' = (if o' then 1 else -1) ∧ P.otherHalf k (!o) = ((k' : ℕ), !o')) := by
    intro k k' τ τ' hτ hτ'
    have hray : ∀ (j : K) (o : Bool),
        rim m (P.place j + turn (P.mirror j) (if o then 1 else -1)) =
          rim m (P.ray j o + (0 : ℝ)) := fun j o => by
      rw [hend, ← Nat.cast_add, hrimnat, ray, j.2.2]
    have hlt : ∀ (j : K) o, P.ray j o < m := fun j o => by
      rw [ray, j.2.2]; exact Nat.mod_lt _ hm0
    have hint : ∀ (j : K) {σ : ℝ}, σ ∈ Icc (-1 : ℝ) 1 →
        (turn (P.mirror j) σ ∈ Ioo (0 : ℝ) 1) ∨ ∃ o : Bool, σ = if o then 1 else -1 := by
      intro j σ hσ
      rcases hσ.1.eq_or_lt with h | h
      · exact Or.inr ⟨false, by simp [h.symm]⟩
      rcases hσ.2.eq_or_lt with h' | h'
      · exact Or.inr ⟨true, by simp [h']⟩
      left
      cases hb : P.mirror j <;> simp only [turn] <;> constructor <;> simp <;> linarith
    have hpl : ∀ j : K, P.place j < m := fun j => by
      have := P.place_lt j j.2.1; rwa [j.2.2] at this
    constructor
    · intro h
      rcases hint k hτ with h1 | ⟨o, rfl⟩ <;> rcases hint k' hτ' with h2 | ⟨o', rfl⟩
      · obtain ⟨e1, e2⟩ := eq_of_rim_eq (hpl k) (hpl k') (Ioo_subset_Ico_self h1)
          (Ioo_subset_Ico_self h2) h
        have hk := P.place_injective k k.2.1 k' k'.2.1 (k.2.2.trans k'.2.2.symm) e1
        refine Or.inl ⟨hk, ?_⟩
        rw [hk] at e2
        cases hb : P.mirror (k' : ℕ) <;> simp [turn, hb] at e2 <;> linarith
      · rw [hray] at h
        exact absurd (eq_of_rim_eq (hpl k) (hlt k' o') (Ioo_subset_Ico_self h1) ⟨le_rfl, one_pos⟩
          h).2 h1.1.ne'
      · rw [hray] at h
        exact absurd (eq_of_rim_eq (hlt k o) (hpl k') ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self h2)
          h).2.symm h2.1.ne'
      · rw [hray, hray] at h
        have := (eq_of_rim_eq (hlt k o) (hlt k' o') ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩ h).1
        rcases (P.ray_eq_ray_iff k.2.1 k'.2.1 (k.2.2.trans k'.2.2.symm) o o').1 this with
          ⟨e1, rfl⟩ | e
        · exact Or.inl ⟨e1.symm, rfl⟩
        · exact Or.inr ⟨o, o', rfl, rfl, e⟩
    · rintro (⟨e, rfl⟩ | ⟨o, o', rfl, rfl, e⟩)
      · rw [Subtype.coe_injective e]
      · rw [hray, hray,
          (P.ray_eq_ray_iff k.2.1 k'.2.1 (k.2.2.trans k'.2.2.symm) o o').2 (Or.inr e)]
  have hfib : ∀ p q : Dom, Ψ p = Ψ q ↔ χ p = χ q := by
    rintro ⟨k, ⟨ρ, hρ⟩, ⟨τ, hτ⟩⟩ ⟨k', ⟨ρ', hρ'⟩, ⟨τ', hτ'⟩⟩
    obtain ⟨hu, hd, hmax, hinv⟩ := squareCoord_spec hρ.1 hτ
    obtain ⟨hu', hd', hmax', hinv'⟩ := squareCoord_spec hρ'.1 hτ'
    show _ ↔ P.cellPoint k _ _ = P.cellPoint k' _ _
    rw [P.cellPoint_eq_iff k.2.1 k'.2.1 (hu.trans_lt (by linarith [hρ.2]))
      (hu'.trans_lt (by linarith [hρ'.2])) ⟨hd.1, hd.2.trans_lt (by linarith [hρ.2])⟩
      ⟨hd'.1, hd'.2.trans_lt (by linarith [hρ'.2])⟩]
    constructor
    · intro h
      have hρρ : ρ = ρ' := by
        have := congrArg (fun v : closedBall (0 : ℂ) (1 + η) => ‖(v : ℂ)‖) h
        simpa [hΨn] using this
      subst hρρ
      rcases hρ.1.eq_or_lt with rfl | hpos
      · exact ⟨by simp, by simp,
          Or.inr (Or.inl ⟨by simp, by simp, k.2.2.trans k'.2.2.symm⟩)⟩
      have ha : rim m (P.place k + turn (P.mirror k) τ) =
          rim m (P.place k' + turn (P.mirror k') τ') :=
        Subtype.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne')
          (congrArg Subtype.val h))
      rcases (hangle k k' τ τ' hτ hτ').1 ha with ⟨e, rfl⟩ | ⟨o, o', rfl, rfl, e⟩
      · exact ⟨rfl, rfl, Or.inl ⟨e, rfl⟩⟩
      · have hsq : ∀ b : Bool,
            ρ * ((if b then (1 : ℝ) else -1) / squareHeight (if b then 1 else -1)) =
              ρ * (if b then 1 else -1) ∧
            ρ * ((1 - |if b then (1 : ℝ) else -1|) / squareHeight (if b then 1 else -1)) = 0 :=
          fun b => by cases b <;> simp [squareHeight]
        have habs : ∀ b : Bool, |ρ * (if b then (1 : ℝ) else -1)| = ρ := fun b => by
          cases b <;> simp [abs_of_pos hpos]
        have hdec : ∀ b : Bool, decide (ρ * (if b then (1 : ℝ) else -1) < 0) = !b := fun b => by
          cases b <;> simp <;> linarith
        simp only [(hsq o).1, (hsq o).2, (hsq o').1, (hsq o').2, habs]
        refine ⟨trivial, trivial, Or.inr (Or.inr ⟨trivial, ?_, ?_⟩)⟩
        · exact mul_ne_zero hpos.ne' (by cases o <;> norm_num)
        · rw [hdec, hdec]
          exact e
    · rintro ⟨hdd, huu, hcase⟩
      have hρρ : ρ = ρ' := by rw [← hmax, ← hmax', hdd, huu]
      subst hρρ
      refine Subtype.ext ?_
      show (ρ : ℂ) * _ = (ρ : ℂ) * _
      rcases hρ.1.eq_or_lt with rfl | hpos
      · simp
      rw [(hangle k k' τ τ' hτ hτ').2]
      rcases hcase with ⟨e, he⟩ | ⟨he, he', -⟩ | ⟨he, -, e⟩
      · exact Or.inl ⟨e, by rw [hinv hpos, hinv' hpos, he, hdd]⟩
      · rw [he, he', abs_zero, max_self] at hmax
        exact absurd hmax hpos.ne
      · have hτ1 : ∀ {σ : ℝ}, σ ∈ Icc (-1 : ℝ) 1 → ρ * ((1 - |σ|) / squareHeight σ) = 0 →
            ρ * (σ / squareHeight σ) = ρ * σ ∧ (σ = 1 ∨ σ = -1) := by
          intro σ hσ h
          have h' : |σ| = 1 := by
            have := squareHeight_pos σ
            simp [hpos.ne', this.ne'] at h
            linarith
          refine ⟨by rw [squareHeight, h']; simp, ?_⟩
          rcases abs_choice σ with h'' | h'' <;> rw [h''] at h'
          exacts [Or.inl h', Or.inr (by linarith)]
        obtain ⟨e1, hcτ⟩ := hτ1 hτ he
        obtain ⟨e2, hcτ'⟩ := hτ1 hτ' (hdd ▸ he)
        rw [e1, e2] at e
        rcases hcτ with rfl | rfl <;> rcases hcτ' with rfl | rfl <;>
          simp [not_lt.2 hpos.le, hpos] at e
        exacts [Or.inr ⟨true, true, rfl, rfl, e⟩, Or.inr ⟨true, false, rfl, rfl, e⟩,
          Or.inr ⟨false, true, rfl, rfl, e⟩, Or.inr ⟨false, false, rfl, rfl, e⟩]
  have hΨs : ∀ v : ℂ, ‖v‖ ≤ 1 + η → ∃ p : Dom, (p.2.1 : ℝ) = ‖v‖ ∧ (Ψ p : ℂ) = v := by
    intro v hv
    obtain ⟨l, hl, s, hs, hls⟩ :=
      exists_rim_eq hm0 (Circle.exp (Complex.arg v))
    obtain ⟨k, hk, hkc, hkp⟩ := P.exists_place k₀ hk₀ l hl
    let τ : ℝ := if P.mirror k then 1 - 2 * s else 2 * s - 1
    have hτ : τ ∈ Icc (-1 : ℝ) 1 := by
      simp only [τ]; split_ifs <;> constructor <;> linarith [hs.1, hs.2]
    refine ⟨(⟨k, hk, hkc⟩, ⟨‖v‖, norm_nonneg v, hv⟩, ⟨τ, hτ⟩), rfl, ?_⟩
    show ((‖v‖ : ℝ) : ℂ) * (rim m (P.place k + turn (P.mirror k) τ) : ℂ) = v
    rw [hkp, show turn (P.mirror k) τ = s by cases h : P.mirror k <;> simp [turn, τ, h], hls,
      Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨H, hH⟩ := Surface.exists_homeomorph_of_fibres_eq (q := Ψ)
    (r := fun p => (⟨χ p, mem_range_self p⟩ : range χ)) hΨc
    (fun v => by
      obtain ⟨p, -, hp⟩ := hΨs v (mem_closedBall_zero_iff.1 v.2)
      exact ⟨p, Subtype.ext hp⟩)
    (hχc.subtype_mk _) (fun x => by obtain ⟨_, p, rfl⟩ := x; exact ⟨p, rfl⟩)
    (fun p q => by rw [hfib, Subtype.mk.injEq])
  obtain ⟨μ, hμ, hμb, hμfix⟩ := exists_planeShrink (a := 1) (b := 1 + η) one_pos (by linarith)
  let D : ℂ → B := fun v => (H ⟨μ v, mem_closedBall_zero_iff.2 (hμb v).le⟩ : range χ)
  have hDc : Continuous D :=
    continuous_subtype_val.comp (H.continuous.comp (hμ.continuous.subtype_mk _))
  have hDval : ∀ v, ∃ p : Dom, (p.2.1 : ℝ) = ‖μ v‖ ∧ (Ψ p : ℂ) = μ v ∧ D v = χ p := fun v => by
    obtain ⟨p, h1, h2⟩ := hΨs (μ v) (hμb v).le
    refine ⟨p, h1, h2, ?_⟩
    have : (⟨μ v, mem_closedBall_zero_iff.2 (hμb v).le⟩ : closedBall (0 : ℂ) (1 + η)) = Ψ p :=
      Subtype.ext h2.symm
    simp only [D, this, hH]
  have hDin : ∀ (k : ℕ) (hk : k < n ∧ P.cls k = c) (u d : ℝ) (_ : |u| ≤ 1) (_ : d ∈ Icc (0 : ℝ) 1),
      ∃ v, ‖v‖ = max |u| d ∧ D v = P.cellPoint k u d := by
    intro k hk u d hu hd
    obtain ⟨τ, hτ, e1, e2⟩ := exists_squareCoord u hd.1
    let p : Dom := (⟨k, hk⟩, ⟨max |u| d, le_trans (abs_nonneg u) (le_max_left _ _),
      (max_le hu hd.2).trans (by linarith)⟩, ⟨τ, hτ⟩)
    refine ⟨(Ψ p : ℂ), hΨn p, ?_⟩
    have : μ (Ψ p : ℂ) = Ψ p := hμfix _ ((hΨn p).trans_le (max_le hu hd.2))
    simp only [D, this, Subtype.coe_eta, hH]
    simp only [χ, p, e1, e2]
  refine ⟨D, Surface.isOpenEmbedding_of_injective_of_isPlanarAt hB hDc
    (fun v w h => hμ.injective (congrArg Subtype.val (H.injective (Subtype.ext h)))), ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    obtain ⟨⟨k, ⟨ρ, hρ⟩, ⟨τ, hτ⟩⟩, -, -, e⟩ := hDval v
    obtain ⟨hu, hd, -, -⟩ := squareCoord_spec hρ.1 hτ
    exact ⟨k, k.2.1, k.2.2, _, _, hu.trans hρ.2, ⟨hd.1, hd.2.trans hρ.2⟩, e⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨⟨k, ⟨ρ, hρ⟩, ⟨τ, hτ⟩⟩, h1, -, e⟩ := hDval v
      obtain ⟨hu, hd, -, -⟩ := squareCoord_spec hρ.1 hτ
      have hv' := mem_closedBall_zero_iff.1 hv
      have hρ1 : ρ ≤ 1 := by
        rw [hμfix v hv'] at h1
        exact h1.trans_le hv'
      exact ⟨k, k.2.1, k.2.2, _, _, hu.trans hρ1, ⟨hd.1, hd.2.trans hρ1⟩, e⟩
    · rintro x ⟨k, hk, hkc, u, d, hu, hd, rfl⟩
      obtain ⟨v, hv, e⟩ := hDin k ⟨hk, hkc⟩ u d hu hd
      exact ⟨v, mem_closedBall_zero_iff.2 (hv.trans_le (max_le hu hd.2)), e⟩
  · refine subset_antisymm ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨⟨k, ⟨ρ, hρ⟩, ⟨τ, hτ⟩⟩, h1, -, e⟩ := hDval v
      obtain ⟨hu, hd, -, -⟩ := squareCoord_spec hρ.1 hτ
      have hv' := mem_ball_zero_iff.1 hv
      have hρ1 : ρ < 1 := by
        rw [hμfix v hv'.le] at h1
        exact h1.trans_lt hv'
      exact ⟨k, k.2.1, k.2.2, _, _, hu.trans_lt hρ1, ⟨hd.1, hd.2.trans_lt hρ1⟩, e⟩
    · rintro x ⟨k, hk, hkc, u, d, hu, hd, rfl⟩
      obtain ⟨v, hv, e⟩ := hDin k ⟨hk, hkc⟩ u d hu.le ⟨hd.1, hd.2.le⟩
      exact ⟨v, mem_ball_zero_iff.2 (hv.trans_lt (max_lt hu hd.2)), e⟩

end Manifold3.SeifertIsotopy.PolygonGluing

end
