import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The cell of a face in the model of a tetrahedron's block

A face of a tetrahedron is mapped to the cell of its hole in the model block. Both triangles are
written in the two coordinates (right, up) of the leg of the hole: the face centred at its centre,
the cell at the point on the axis of the leg. Up to the gauge `9/10` the face becomes a round disc
about the axis, growing faster between `67/100` and `4/5`, and between the gauges `81/100` and
`89/100` its angles are turned from those of the disc, where the middles of the three sides lie on
the lower half, to those of the cell; from `9/10` on it is stretched out to the scaled cell, so
that from the gauge `19/20` on each side goes linearly
onto a side.

## Main definitions

* `Canon.ChainMail.faceGauge`, `Canon.ChainMail.planeGauge`: the gauges of the two triangles;
* `Canon.ChainMail.cellDirection`, `Canon.ChainMail.cellRadius`, `Canon.ChainMail.cellPoint`: the
  map.

## Main results

* `Canon.ChainMail.cellPoint_injOn`, `Canon.ChainMail.continuousOn_cellPoint`;
* `Canon.ChainMail.cellPoint_rim`: the map is linear on each side near the rim.
-/

open Set Real
open scoped Topology

noncomputable section

namespace Canon.ChainMail

/-- The Euclidean length in the plane of a leg. -/
def planeLength (p : ℝ × ℝ) : ℝ := √(p.1 ^ 2 + p.2 ^ 2)

/-- Which way up the cell of a hole is: the holes in the middle of the row (`σ = 0`) have their
apex on top, those at the sides (`σ = ±1`) below. -/
def apexSign (σ : ℝ) : ℝ := 1 - 2 * σ ^ 2

/-- The gauge of the face about its centre. -/
def faceGauge (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  max (-(3 / 2 * (apexSign σ * p.2))) (3 / 4 * (apexSign σ * p.2) + 3 / 2 * |p.1|)

/-- The gauge of the cell about the point on the axis. -/
def planeGauge (σ : ℝ) (e : ℝ × ℝ) : ℝ :=
  max (-(apexSign σ * e.2)) (apexSign σ * e.2 + 2 * |e.1|)

/-- The linear part of the turn from the disc to the cell, with the share `t` of the disc. -/
def cellTurn (σ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - t * σ ^ 2 / 2) * p.1 + 3 / 4 * (t * σ) * p.2, -(t * σ) * p.1 + (1 - t * σ ^ 2 / 2) * p.2)

/-- The angles at the share `t` of the disc: the turned and moved face, pushed down. -/
def cellArm (σ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let u := cellTurn σ t (p + ((1 - t) * faceGauge σ p) • ((0 : ℝ), -(apexSign σ / 3)))
  (u.1, u.2 - 3 / 4 * t * planeLength u)

/-- The share of the disc at the gauge `g`. -/
def discShare (g : ℝ) : ℝ := 1 - smoothTransition ((g - 81 / 100) / (2 / 25))

/-- The share of the cell in the radius at the gauge `g`. -/
def rimShare (g : ℝ) : ℝ := smoothTransition ((g - 9 / 10) / (1 / 20))

/-- The unit direction of the image of a point at the gauge `g`. -/
def cellDirection (σ g : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (planeLength (cellArm σ (discShare g) p))⁻¹ • cellArm σ (discShare g) p

/-- What is added to the gauge in the radius of the disc. -/
def capShift (g : ℝ) : ℝ := smoothTransition ((g - 67 / 100) / (13 / 100)) / 2

/-- Sixteen times the radius of the disc at the gauge `g`. -/
def capGauge (g : ℝ) : ℝ := g + capShift g

/-- The distance from the axis point at which the gauge `g` becomes the round disc of radius
`capGauge g / 16`, seen from the centre of the block. -/
def capRadius (σ g : ℝ) (v : ℝ × ℝ) : ℝ :=
  capGauge g / 32 / (1 - capGauge g / 32 * (apexSign σ * v.2))

/-- The radius in the direction `v` at the gauge `g`. -/
def cellRadius (σ g : ℝ) (v : ℝ × ℝ) : ℝ :=
  capRadius σ g v + rimShare g * (g * (planeGauge σ v)⁻¹ - capRadius σ g v)

/-- The image of the point `p` of the face. -/
def cellPoint (σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  cellRadius σ (faceGauge σ p) (cellDirection σ (faceGauge σ p) p) •
    cellDirection σ (faceGauge σ p) p

/-! ### Lengths and gauges -/

lemma planeLength_nonneg (p : ℝ × ℝ) : 0 ≤ planeLength p := sqrt_nonneg _

lemma planeLength_sq (p : ℝ × ℝ) : planeLength p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  sq_sqrt (by positivity)

lemma planeLength_pos {p : ℝ × ℝ} (h : p ≠ 0) : 0 < planeLength p := by
  refine sqrt_pos.2 ?_
  by_contra! hle
  exact h (Prod.ext (by nlinarith [sq_nonneg p.2] : p.1 = 0)
    (by nlinarith [sq_nonneg p.1] : p.2 = 0))

lemma planeLength_smul {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ) :
    planeLength (c • p) = c * planeLength p := by
  rw [planeLength, planeLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    show (c * p.1) ^ 2 + (c * p.2) ^ 2 = c ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring,
    sqrt_mul (sq_nonneg c), sqrt_sq hc]

lemma abs_fst_le_planeLength (p : ℝ × ℝ) : |p.1| ≤ planeLength p :=
  abs_le_sqrt (by nlinarith [sq_nonneg p.2])

lemma abs_snd_le_planeLength (p : ℝ × ℝ) : |p.2| ≤ planeLength p :=
  abs_le_sqrt (by nlinarith [sq_nonneg p.1])

lemma continuous_planeLength : Continuous planeLength := by
  unfold planeLength; fun_prop

variable {σ : ℝ}

lemma apexSign_sq (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) : apexSign σ ^ 2 = 1 := by
  rcases hσ with rfl | rfl | rfl <;> norm_num [apexSign]

lemma faceGauge_nonneg (σ : ℝ) (p : ℝ × ℝ) : 0 ≤ faceGauge σ p := by
  rw [faceGauge]
  rcases le_total (apexSign σ * p.2) 0 with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by positivity)

lemma faceGauge_smul {c : ℝ} (hc : 0 ≤ c) (p : ℝ × ℝ) :
    faceGauge σ (c • p) = c * faceGauge σ p := by
  simp only [faceGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]
  ring_nf

lemma faceGauge_add_le (σ : ℝ) (p q : ℝ × ℝ) :
    faceGauge σ (p + q) ≤ faceGauge σ p + faceGauge σ q := by
  simp only [faceGauge, Prod.fst_add, Prod.snd_add]
  have := abs_add_le p.1 q.1
  refine max_le ?_ ?_
  · refine le_trans (le_of_eq ?_) (add_le_add (le_max_left _ _) (le_max_left _ _)); ring
  · refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _)); linarith

lemma faceGauge_pos (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {p : ℝ × ℝ} (h : p ≠ 0) :
    0 < faceGauge σ p := by
  by_contra! hle
  have h1 := (le_max_left _ _).trans hle
  have h2 := (le_max_right _ _).trans hle
  have hx : p.1 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  have hy : apexSign σ * p.2 = 0 := by rw [hx] at h2; simp at h2; linarith
  refine h (Prod.ext hx ?_)
  have := apexSign_sq hσ
  rcases mul_eq_zero.1 hy with h0 | h0
  · rw [h0] at this; norm_num at this
  · exact h0

lemma faceGauge_apex (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) :
    faceGauge σ ((0 : ℝ), apexSign σ / 3) = 1 / 4 := by
  have h := apexSign_sq hσ
  simp only [faceGauge, abs_zero, mul_zero, add_zero]
  rw [show apexSign σ * (apexSign σ / 3) = 1 / 3 by linarith [sq (apexSign σ)]]
  norm_num

lemma continuous_faceGauge (σ : ℝ) : Continuous (faceGauge σ) := by
  unfold faceGauge; fun_prop

lemma planeGauge_bounds (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {v : ℝ × ℝ} (hv : planeLength v = 1) :
    planeGauge σ v ∈ Ioc (0 : ℝ) 3 := by
  have hv' := planeLength_sq v
  rw [hv] at hv'
  have h := apexSign_sq hσ
  have h1 := abs_fst_le_planeLength v
  have h2 := abs_snd_le_planeLength v
  rw [hv] at h1 h2
  have hy : |apexSign σ * v.2| ≤ 1 := by
    refine abs_le_one_iff_mul_self_le_one.2 ?_
    have := mul_self_nonneg v.1
    nlinarith
  obtain ⟨a, b⟩ := abs_le.1 hy
  refine ⟨?_, max_le (by linarith) (by linarith)⟩
  by_contra! hle
  have e1 := (le_max_left _ _).trans hle
  have e2 := (le_max_right _ _).trans hle
  have e : |v.1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
  have e' : apexSign σ * v.2 = 0 := by rw [e] at e2; linarith
  rw [abs_eq_zero.1 e] at hv'
  rcases mul_eq_zero.1 e' with h0 | h0
  · rw [h0] at h; norm_num at h
  · rw [h0] at hv'; norm_num at hv'

/-! ### The angles -/

lemma discShare_mem (g : ℝ) : discShare g ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (smoothTransition.le_one _), sub_le_self _ (smoothTransition.nonneg _)⟩

lemma cellTurn_injective (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (cellTurn σ t) := by
  intro p q e
  obtain ⟨t0, t1⟩ := ht
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [cellTurn] at e1 e2
  set m := 1 - t * σ ^ 2 / 2 with hm
  have hσ2 : σ ^ 2 ≤ 1 := by rcases hσ with rfl | rfl | rfl <;> norm_num
  have hm0 : 0 < m := by rw [hm]; nlinarith [sq_nonneg σ]
  have hD : 0 < m ^ 2 + 3 / 4 * (t * σ) ^ 2 := by positivity
  have a : (m ^ 2 + 3 / 4 * (t * σ) ^ 2) * (p.1 - q.1) = 0 := by
    linear_combination m * e1 - 3 / 4 * (t * σ) * e2
  have b : (m ^ 2 + 3 / 4 * (t * σ) ^ 2) * (p.2 - q.2) = 0 := by
    linear_combination t * σ * e1 + m * e2
  rcases mul_eq_zero.1 a with a | a <;> rcases mul_eq_zero.1 b with b | b <;>
    first | linarith | exact Prod.ext (by linarith) (by linarith)

lemma cellTurn_smul (σ t c : ℝ) (p : ℝ × ℝ) : cellTurn σ t (c • p) = c • cellTurn σ t p := by
  simp only [cellTurn, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk]
  ext <;> ring

lemma cellTurn_zero (σ t : ℝ) : cellTurn σ t 0 = 0 := by
  simp only [cellTurn, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Prod.mk_zero_zero]

/-- The point whose turn gives the angle. -/
private def movedPoint (σ t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + ((1 - t) * faceGauge σ p) • ((0 : ℝ), -(apexSign σ / 3))

lemma movedPoint_ne_zero (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ≠ 0) : movedPoint σ t p ≠ 0 := by
  intro h
  have hg := faceGauge_pos hσ hp
  have e : p = ((1 - t) * faceGauge σ p) • ((0 : ℝ), apexSign σ / 3) := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [movedPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h1 h2
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> linarith
  have := congrArg (faceGauge σ) e
  rw [faceGauge_smul (mul_nonneg (by linarith [ht.2]) hg.le), faceGauge_apex hσ] at this
  nlinarith [ht.1]

lemma cellArm_ne_zero (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ} (hp : p ≠ 0) : cellArm σ t p ≠ 0 := by
  intro h
  have hu : cellTurn σ t (movedPoint σ t p) ≠ 0 := fun e => movedPoint_ne_zero hσ ht hp
    (cellTurn_injective hσ ht (e.trans (cellTurn_zero σ t).symm))
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [cellArm, Prod.fst_zero, Prod.snd_zero] at h1 h2
  change (cellTurn σ t (movedPoint σ t p)).1 = 0 at h1
  change (cellTurn σ t (movedPoint σ t p)).2 -
    3 / 4 * t * planeLength (cellTurn σ t (movedPoint σ t p)) = 0 at h2
  set u := cellTurn σ t (movedPoint σ t p)
  have hpos := planeLength_pos hu
  have hsq := planeLength_sq u
  rw [h1, show u.2 = 3 / 4 * t * planeLength u by linarith] at hsq
  have hk : 0 < 1 - (3 / 4 * t) ^ 2 := by nlinarith [ht.1, ht.2]
  linarith [mul_pos (mul_pos hpos hpos) hk]

lemma planeLength_cellDirection (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) (g : ℝ) {p : ℝ × ℝ}
    (hp : p ≠ 0) : planeLength (cellDirection σ g p) = 1 := by
  have h := planeLength_pos (cellArm_ne_zero hσ (discShare_mem g) hp)
  rw [cellDirection, planeLength_smul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne']

/-- Two unit vectors moved by the same vector shorter than one have one direction only if they
are equal. -/
private lemma eq_one_of_smul_shift {a b : ℝ × ℝ} {k c : ℝ} (ha : planeLength a = 1)
    (hb : planeLength b = 1) (hk : k ∈ Ico (0 : ℝ) 1) (hc : 0 < c)
    (h1 : a.1 = c * b.1) (h2 : a.2 - k = c * (b.2 - k)) : c = 1 := by
  have sa := planeLength_sq a
  have sb := planeLength_sq b
  rw [ha] at sa; rw [hb] at sb
  rw [h1, show a.2 = c * b.2 + (1 - c) * k by linarith] at sa
  have key : (c - 1) * ((c + 1) + (c - 1) * k ^ 2 - 2 * c * k * b.2) = 0 := by
    have sb' : b.1 ^ 2 + b.2 ^ 2 - 1 = 0 := by linarith
    linear_combination -sa - c ^ 2 * sb'
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · exfalso
    have hb2 : b.2 ≤ 1 := by nlinarith [sq_nonneg b.1]
    nlinarith [hk.1, hk.2, mul_nonneg (mul_nonneg hc.le hk.1) (sub_nonneg.2 hb2),
      mul_pos (sub_pos.2 hk.2) (sub_pos.2 hk.2),
      mul_pos hc (mul_pos (sub_pos.2 hk.2) (sub_pos.2 hk.2))]

/-- At one gauge the angles determine the point. -/
theorem cellDirection_injective (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {g : ℝ} {p q : ℝ × ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : faceGauge σ p = faceGauge σ q)
    (e : cellDirection σ g p = cellDirection σ g q) : p = q := by
  set t := discShare g
  obtain ⟨t0, t1⟩ := discShare_mem g
  set u := cellTurn σ t (movedPoint σ t p)
  set w := cellTurn σ t (movedPoint σ t q)
  have hu : 0 < planeLength u := planeLength_pos fun h => movedPoint_ne_zero hσ ⟨t0, t1⟩ hp
    (cellTurn_injective hσ ⟨t0, t1⟩ (h.trans (cellTurn_zero σ t).symm))
  have hw : 0 < planeLength w := planeLength_pos fun h => movedPoint_ne_zero hσ ⟨t0, t1⟩ hq
    (cellTurn_injective hσ ⟨t0, t1⟩ (h.trans (cellTurn_zero σ t).symm))
  have ha := planeLength_pos (cellArm_ne_zero hσ ⟨t0, t1⟩ hp)
  have hb := planeLength_pos (cellArm_ne_zero hσ ⟨t0, t1⟩ hq)
  obtain ⟨c, hc, e1, e2⟩ : ∃ c > 0, u.1 = c * w.1 ∧
      u.2 - 3 / 4 * t * planeLength u = c * (w.2 - 3 / 4 * t * planeLength w) := by
    refine ⟨planeLength (cellArm σ t p) / planeLength (cellArm σ t q), div_pos ha hb, ?_, ?_⟩
    · have := congrArg Prod.fst e
      simp only [cellDirection, Prod.smul_fst, smul_eq_mul] at this
      change (planeLength (cellArm σ t p))⁻¹ * u.1 =
        (planeLength (cellArm σ t q))⁻¹ * w.1 at this
      have ha' : 0 < planeLength (cellArm σ t p) := ha
      have hb' : 0 < planeLength (cellArm σ t q) := hb
      field_simp at this ⊢
      linarith
    · have := congrArg Prod.snd e
      simp only [cellDirection, Prod.smul_snd, smul_eq_mul] at this
      change (planeLength (cellArm σ t p))⁻¹ * (u.2 - 3 / 4 * t * planeLength u) =
        (planeLength (cellArm σ t q))⁻¹ * (w.2 - 3 / 4 * t * planeLength w) at this
      have ha' : 0 < planeLength (cellArm σ t p) := ha
      have hb' : 0 < planeLength (cellArm σ t q) := hb
      field_simp at this ⊢
      linarith
  set a := (planeLength u)⁻¹ • u with hadef
  set b := (planeLength w)⁻¹ • w with hbdef
  have hc' : c * planeLength w / planeLength u = 1 := by
    refine eq_one_of_smul_shift (a := a) (b := b) (k := 3 / 4 * t) ?_ ?_
      ⟨by positivity, by linarith⟩ (by positivity) ?_ ?_
    · rw [hadef, planeLength_smul (inv_nonneg.2 hu.le), inv_mul_cancel₀ hu.ne']
    · rw [hbdef, planeLength_smul (inv_nonneg.2 hw.le), inv_mul_cancel₀ hw.ne']
    · simp only [hadef, hbdef, Prod.smul_fst, smul_eq_mul]
      field_simp
      linarith
    · simp only [hadef, hbdef, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  have huw : u = c • w := by
    have hlen : planeLength u = c * planeLength w := by
      rw [div_eq_one_iff_eq hu.ne'] at hc'; exact hc'.symm
    exact Prod.ext e1 (by rw [Prod.smul_snd, smul_eq_mul, ← sub_eq_zero]; rw [hlen] at e2; linarith)
  have hmp : movedPoint σ t p = c • movedPoint σ t q :=
    cellTurn_injective hσ ⟨t0, t1⟩ (huw.trans (cellTurn_smul σ t c _).symm)
  set G := faceGauge σ p with hG
  have hGpos : 0 < G := faceGauge_pos hσ hp
  have key : ∀ {x y : ℝ × ℝ} {r : ℝ}, faceGauge σ x = G → faceGauge σ y = G → 0 ≤ r → r ≤ 1 →
      movedPoint σ t x = r • movedPoint σ t y → r = 1 := fun {x y r} hx hy r0 r1 h => by
    have ex : x = r • y + ((1 - r) * ((1 - t) * G)) • ((0 : ℝ), apexSign σ / 3) := by
      simp only [movedPoint, hx, hy] at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      refine Prod.ext ?_ ?_ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        linarith
    have := faceGauge_add_le σ (r • y) (((1 - r) * ((1 - t) * G)) • ((0 : ℝ), apexSign σ / 3))
    rw [← ex, hx, faceGauge_smul r0, hy,
      faceGauge_smul (mul_nonneg (by linarith) (mul_nonneg (by linarith) hGpos.le)),
      faceGauge_apex hσ] at this
    nlinarith [mul_nonneg (sub_nonneg.2 r1) hGpos.le]
  have hc1 : c = 1 := by
    rcases le_total c 1 with h | h
    · exact key rfl hpq.symm hc.le h hmp
    · have := key hpq.symm rfl (inv_nonneg.2 hc.le) (inv_le_one_of_one_le₀ h)
        (by rw [hmp, smul_smul, inv_mul_cancel₀ hc.ne', one_smul])
      rwa [inv_eq_one] at this
  rw [hc1, one_smul, movedPoint, movedPoint, ← hG, ← hpq, add_left_inj] at hmp
  exact hmp

/-! ### The radius -/

lemma capShift_of_le {g : ℝ} (h : g ≤ 67 / 100) : capShift g = 0 := by
  rw [capShift, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)), zero_div]

lemma capShift_of_ge {g : ℝ} (h : 4 / 5 ≤ g) : capShift g = 1 / 2 := by
  rw [capShift, smoothTransition.one_of_one_le (by linarith)]

lemma capShift_nonneg (g : ℝ) : 0 ≤ capShift g :=
  div_nonneg (smoothTransition.nonneg _) zero_le_two

lemma capGauge_bounds {g : ℝ} (hg : 0 ≤ g) :
    g ≤ capGauge g ∧ capGauge g ≤ 2 * g ∧ capGauge g ≤ g + 1 / 2 := by
  have h1 : capShift g ≤ 1 / 2 := by
    rw [capShift]; linarith [smoothTransition.le_one ((g - 67 / 100) / (13 / 100))]
  refine ⟨le_add_of_nonneg_right (capShift_nonneg g), ?_, by rw [capGauge]; linarith⟩
  rcases le_or_gt g (67 / 100) with h | h
  · rw [capGauge, capShift_of_le h]; linarith
  · rw [capGauge]; linarith

lemma strictMono_capGauge : StrictMono capGauge :=
  strictMono_id.add_monotone fun a b h => div_le_div_of_nonneg_right
    (smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num)))
    zero_le_two

lemma capRadius_bounds (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {v : ℝ × ℝ} (hv : planeLength v = 1)
    {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) :
    0 < 1 - capGauge g / 32 * (apexSign σ * v.2) ∧ capRadius σ g v ∈ Icc (g / 64) (g / 15) := by
  have h2 := abs_snd_le_planeLength v
  rw [hv] at h2
  have hy : |apexSign σ * v.2| ≤ 1 := by
    have := apexSign_sq hσ
    rw [abs_mul, show |apexSign σ| = 1 by
      rw [← sq_abs] at this; nlinarith [abs_nonneg (apexSign σ)], one_mul]
    exact h2
  obtain ⟨a, b⟩ := abs_le.1 hy
  obtain ⟨k1, k2, k3⟩ := capGauge_bounds hg.1
  have hlo : 15 / 16 ≤ 1 - capGauge g / 32 * (apexSign σ * v.2) := by nlinarith [hg.1, hg.2]
  have hhi : 1 - capGauge g / 32 * (apexSign σ * v.2) ≤ 2 := by nlinarith [hg.1, hg.2]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [capRadius, le_div_iff₀ (by linarith)]; nlinarith [hg.1]
  · rw [capRadius, div_le_iff₀ (by linarith)]; nlinarith [hg.1]

lemma cellRadius_nonneg (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {v : ℝ × ℝ} (hv : planeLength v = 1)
    {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) :
    g / 64 ≤ cellRadius σ g v ∧ capRadius σ g v ≤ g * (planeGauge σ v)⁻¹ := by
  obtain ⟨-, hlo, hhi⟩ := capRadius_bounds hσ hv hg
  obtain ⟨c0, c3⟩ := planeGauge_bounds hσ hv
  have hc : 1 / 3 ≤ (planeGauge σ v)⁻¹ := by
    rw [one_div]; exact inv_anti₀ c0 c3
  have h : capRadius σ g v ≤ g * (planeGauge σ v)⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left hc hg.1, hg.1]
  refine ⟨?_, h⟩
  rw [cellRadius]
  have := mul_nonneg (smoothTransition.nonneg ((g - 9 / 10) / (1 / 20))) (sub_nonneg.2 h)
  simp only [rimShare]
  linarith

/-- In one direction the radius increases with the gauge. -/
theorem cellRadius_strictMonoOn (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {v : ℝ × ℝ}
    (hv : planeLength v = 1) : StrictMonoOn (fun g => cellRadius σ g v) (Icc 0 1) := by
  intro a ha b hb hab
  have h := (cellRadius_nonneg hσ hv hb).2
  have hG := inv_pos.2 (planeGauge_bounds hσ hv).1
  obtain ⟨da, -⟩ := capRadius_bounds hσ hv ha
  obtain ⟨db, -⟩ := capRadius_bounds hσ hv hb
  have hcap : capRadius σ a v < capRadius σ b v := by
    have := strictMono_capGauge hab
    rw [capRadius, capRadius, div_lt_div_iff₀ da db]
    linarith
  have hrim : rimShare a ≤ rimShare b :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  obtain ⟨r0, r1⟩ : rimShare a ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hout := mul_lt_mul_of_pos_right hab hG
  simp only [cellRadius]
  nlinarith [mul_le_mul_of_nonneg_right hrim (sub_nonneg.2 h),
    mul_le_mul_of_nonneg_left hcap.le (sub_nonneg.2 r1), mul_le_mul_of_nonneg_left hout.le r0,
    mul_pos (sub_pos.2 hcap) (sub_pos.2 hout)]

/-- The radius stays inside the cell. -/
lemma cellRadius_le (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {v : ℝ × ℝ} (hv : planeLength v = 1)
    {g : ℝ} (hg : g ∈ Icc (0 : ℝ) 1) : cellRadius σ g v ≤ (planeGauge σ v)⁻¹ := by
  refine ((cellRadius_strictMonoOn hσ hv).monotoneOn hg ⟨zero_le_one, le_rfl⟩ hg.2).trans_eq ?_
  simp only [cellRadius, rimShare]
  rw [smoothTransition.one_of_one_le (by norm_num)]
  ring

/-! ### The map -/

lemma cellPoint_zero (σ : ℝ) : cellPoint σ 0 = 0 := by
  simp [cellPoint, cellDirection, cellArm, cellTurn, faceGauge, planeLength]

/-- The map of the face is injective. -/
theorem cellPoint_injOn (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) :
    InjOn (cellPoint σ) {p | faceGauge σ p ≤ 1} := by
  intro p hp q hq e
  have len : ∀ {x : ℝ × ℝ}, faceGauge σ x ≤ 1 → x ≠ 0 →
      planeLength (cellPoint σ x) =
        cellRadius σ (faceGauge σ x) (cellDirection σ (faceGauge σ x) x) ∧
      0 < cellRadius σ (faceGauge σ x) (cellDirection σ (faceGauge σ x) x) := fun {x} hx hx0 => by
    have hd := planeLength_cellDirection hσ (faceGauge σ x) hx0
    have hr := (cellRadius_nonneg hσ hd ⟨faceGauge_nonneg σ x, hx⟩).1
    have := faceGauge_pos hσ hx0
    exact ⟨by rw [cellPoint, planeLength_smul (by linarith), hd, mul_one], by linarith⟩
  rcases eq_or_ne p 0 with rfl | hp0 <;> rcases eq_or_ne q 0 with rfl | hq0
  · rfl
  · obtain ⟨h1, h2⟩ := len hq hq0
    rw [← e, cellPoint_zero] at h1
    simp [planeLength] at h1
    linarith
  · obtain ⟨h1, h2⟩ := len hp hp0
    rw [e, cellPoint_zero] at h1
    simp [planeLength] at h1
    linarith
  · obtain ⟨h1, h2⟩ := len hp hp0
    obtain ⟨h3, -⟩ := len hq hq0
    set gp := faceGauge σ p
    set gq := faceGauge σ q
    have hr : cellRadius σ gp (cellDirection σ gp p) = cellRadius σ gq (cellDirection σ gq q) := by
      rw [← h1, ← h3, e]
    have hv : cellDirection σ gp p = cellDirection σ gq q := by
      have := e
      simp only [cellPoint] at this
      rw [← hr] at this
      exact smul_right_injective (ℝ × ℝ) h2.ne' this
    have hg : gp = gq := (cellRadius_strictMonoOn hσ (planeLength_cellDirection hσ gp hp0)).injOn
      ⟨faceGauge_nonneg σ p, hp⟩ ⟨faceGauge_nonneg σ q, hq⟩ (hr.trans (by rw [hv]))
    exact cellDirection_injective hσ hp0 hq0 hg (by rw [hv, hg])

/-- The map of the face is continuous. -/
theorem continuousOn_cellPoint (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) :
    ContinuousOn (cellPoint σ) {p | faceGauge σ p ≤ 1} := by
  have hgc := continuous_faceGauge σ
  have harm : Continuous fun p => cellArm σ (discShare (faceGauge σ p)) p := by
    have := continuous_planeLength
    unfold cellArm cellTurn discShare
    fun_prop
  intro p hp
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [ContinuousWithinAt, cellPoint_zero]
    refine squeeze_zero_norm' ?_ ((hgc.tendsto' 0 0 (by simp [faceGauge])).mono_left
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hgc.tendsto' 0 0 (by simp [faceGauge])).eventually
        (eventually_le_nhds (show (0 : ℝ) < 9 / 10 by norm_num)))] with x hx hsmall
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [cellPoint_zero, faceGauge]
    have hd := planeLength_cellDirection hσ (faceGauge σ x) hx0
    obtain ⟨-, -, hhi⟩ := capRadius_bounds hσ hd ⟨faceGauge_nonneg σ x, hx⟩
    have hr0 := (cellRadius_nonneg hσ hd ⟨faceGauge_nonneg σ x, hx⟩).1
    have hrim : rimShare (faceGauge σ x) = 0 :=
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
    have he : cellRadius σ (faceGauge σ x) (cellDirection σ (faceGauge σ x) x) ≤
        faceGauge σ x := by
      rw [cellRadius, hrim, zero_mul, add_zero]
      linarith [faceGauge_nonneg σ x]
    rw [cellPoint, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by linarith [faceGauge_nonneg σ x]) hr0)]
    refine (mul_le_of_le_one_right (le_trans (by linarith [faceGauge_nonneg σ x]) hr0) ?_).trans he
    rw [Prod.norm_def]
    exact max_le ((abs_fst_le_planeLength _).trans hd.le) ((abs_snd_le_planeLength _).trans hd.le)
  · have hd := planeLength_cellDirection hσ (faceGauge σ p) hp0
    have hne := (planeLength_pos (cellArm_ne_zero hσ (discShare_mem (faceGauge σ p)) hp0)).ne'
    have hdir : ContinuousAt (fun x => cellDirection σ (faceGauge σ x) x) p :=
      ((continuous_planeLength.comp harm).continuousAt.inv₀ hne).smul harm.continuousAt
    obtain ⟨hden, -⟩ := capRadius_bounds hσ hd ⟨faceGauge_nonneg σ p, hp⟩
    have hG := (planeGauge_bounds hσ hd).1.ne'
    have hkc : Continuous fun x => capGauge (faceGauge σ x) := by
      unfold capGauge capShift
      fun_prop
    have hcap : ContinuousAt
        (fun x => capRadius σ (faceGauge σ x) (cellDirection σ (faceGauge σ x) x)) p :=
      (hkc.continuousAt.div_const _).div (continuousAt_const.sub
        ((hkc.continuousAt.div_const _).mul (continuousAt_const.mul hdir.snd))) hden.ne'
    have hcg : Continuous (planeGauge σ) := by unfold planeGauge; fun_prop
    have hrim : ContinuousAt (fun x => rimShare (faceGauge σ x)) p := by
      unfold rimShare
      exact (smoothTransition.continuous.comp ((hgc.sub continuous_const).div_const _)).continuousAt
    exact ((hcap.add (hrim.mul ((hgc.continuousAt.mul (((hcg.continuousAt).comp hdir).inv₀ hG)).sub
      hcap))).smul hdir).continuousWithinAt

/-- Near the rim the map is linear on each side and takes it onto the side of the scaled cell. -/
theorem cellPoint_rim (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {p : ℝ × ℝ} (hp : 19 / 20 ≤ faceGauge σ p) :
    cellPoint σ p = p + faceGauge σ p • ((0 : ℝ), -(apexSign σ / 3)) := by
  set g := faceGauge σ p with hg
  have hg0 : 0 < g := by linarith
  have h9 : discShare g = 0 := by
    simp only [discShare]
    rw [smoothTransition.one_of_one_le (by linarith), sub_self]
  have harm : cellArm σ 0 p = p + g • ((0 : ℝ), -(apexSign σ / 3)) := by
    ext <;> simp [cellArm, cellTurn, hg]
  set q := p + g • ((0 : ℝ), -(apexSign σ / 3)) with hq
  have hG : planeGauge σ q = g := by
    have hs := apexSign_sq hσ
    have e1 : apexSign σ * q.2 = apexSign σ * p.2 - g / 3 := by
      simp only [hq, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      linear_combination (-g / 3) * hs
    have e0 : q.1 = p.1 := by simp [hq]
    rw [planeGauge, e1, e0]
    rw [faceGauge] at hg
    rcases max_choice (-(3 / 2 * (apexSign σ * p.2)))
      (3 / 4 * (apexSign σ * p.2) + 3 / 2 * |p.1|) with h | h <;>
    · have := le_max_left (-(3 / 2 * (apexSign σ * p.2)))
        (3 / 4 * (apexSign σ * p.2) + 3 / 2 * |p.1|)
      have := le_max_right (-(3 / 2 * (apexSign σ * p.2)))
        (3 / 4 * (apexSign σ * p.2) + 3 / 2 * |p.1|)
      refine le_antisymm (max_le (by linarith) (by linarith)) ?_
      rw [le_max_iff]
      first
        | exact .inl (by linarith)
        | exact .inr (by linarith)
  have hq0 : q ≠ 0 := fun h => by rw [h] at hG; simp [planeGauge] at hG; linarith
  have hl := planeLength_pos hq0
  have hr : rimShare g = 1 := smoothTransition.one_of_one_le (by linarith)
  have hgauge : planeGauge σ ((planeLength q)⁻¹ • q) = (planeLength q)⁻¹ * g := by
    simp only [planeGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
      abs_of_nonneg (inv_nonneg.2 hl.le)]
    rw [planeGauge] at hG
    calc max _ _ = max ((planeLength q)⁻¹ * -(apexSign σ * q.2))
          ((planeLength q)⁻¹ * (apexSign σ * q.2 + 2 * |q.1|)) := by ring_nf
      _ = _ := by rw [← mul_max_of_nonneg _ _ (inv_nonneg.2 hl.le), hG]
  simp only [cellPoint, ← hg, cellDirection, h9, harm, cellRadius, hr, hgauge, one_mul,
    add_sub_cancel, smul_smul]
  rw [show g * ((planeLength q)⁻¹ * g)⁻¹ * (planeLength q)⁻¹ = 1 by field_simp, one_smul]

/-- Up to the gauge `9/10` the face becomes the round disc of radius `capGauge g / 16` about
the axis. -/
theorem cellPoint_disc (hσ : σ = 0 ∨ σ = 1 ∨ σ = -1) {p : ℝ × ℝ}
    (hp : faceGauge σ p ≤ 9 / 10) :
    (2 : ℝ) • cellPoint σ p =
      ((1 + apexSign σ * (cellPoint σ p).2) * (capGauge (faceGauge σ p) / 16)) •
        cellDirection σ (faceGauge σ p) p := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [cellPoint_zero, faceGauge, capGauge, capShift_of_le (show (0 : ℝ) ≤ 67 / 100 by norm_num)]
  set g := faceGauge σ p
  set v := cellDirection σ g p with hv
  obtain ⟨hden, -⟩ := capRadius_bounds hσ (planeLength_cellDirection hσ g hp0)
    ⟨faceGauge_nonneg σ p, by linarith⟩
  have hrim : rimShare g = 0 :=
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have e : cellPoint σ p = capRadius σ g v • v := by
    simp [cellPoint, cellRadius, hrim, g, v]
  rw [e, smul_smul, Prod.smul_snd, smul_eq_mul]
  congr 1
  rw [capRadius]
  have hden' : (1 : ℝ) - capGauge g / 32 * (apexSign σ * v.2) ≠ 0 := hden.ne'
  field_simp [hden']
  have hd32 : (32 : ℝ) - capGauge g * apexSign σ * v.2 ≠ 0 := fun h => hden' (by linarith)
  field_simp
  ring

end Canon.ChainMail

end
