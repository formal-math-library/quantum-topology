/-
The meridian discs and balls of the solid tori of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Meridians
import Canon.Lemmas.Gauge.SeifertTorsion.Cells.Shear
import Canon.Lemmas.Manifold3.SeifertBlocks.Cells.Grid
import Canon.Lemmas.Manifold3.SeifertBlocks.Profile
import Canon.Lemmas.Topology.CubeDisc

/-!
# Discs and balls in the solid tori

The sheared solid torus `i` is cut by the discs over `0` and `π` into two balls.  The boundary
of a disc is its staircase on the grid of the boundary torus, the lateral boundary of a ball the
band between two staircases.

* `Manifold3.SeifertBlocks.capShear`: the sheared solid tori, with
  `Manifold3.SeifertBlocks.capShear_eq_iff` and
  `Manifold3.SeifertBlocks.exists_eq_pants_or_capShear`.
* `Manifold3.SeifertBlocks.image_capShear_circle`: the boundary in the grid.
* `Manifold3.SeifertBlocks.discCell`, `Manifold3.SeifertBlocks.ballCell`: the cubes, with their
  images.
-/

open Metric Set Real
open scoped Manifold ContDiff
open Canon.CubeBall (cubeToDisc norm_cubeToDisc image_cubeToDisc_ball image_cubeToDisc_sphere)
open Gauge.SeifertTorsion (capIndex)

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) (h : ℕ)

/-- The ends are numbered bijectively. -/
theorem bijective_endIndex : Function.Bijective endIndex := by decide

/-- The squares of the radii beyond the boundary circles. -/
theorem radii_lt {u : ℝ} (hu : u < 0) : 2 < outerRadius u ∧ innerRadius u < 1 / 4 := by
  have he : Real.exp u ^ 2 < 1 := by nlinarith [Real.exp_pos u, Real.exp_lt_one_iff.2 hu]
  have h1 := eight_mul_innerRadius_sq u
  have h2 := outerRadius_sq u
  have h3 : 1 / 4 < (1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h4 : Real.exp u ^ 2 / (1 + Real.exp u ^ 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  constructor <;> nlinarith [(innerRadius_mem u).1, (outerRadius_mem u).1]

/-- The circles beyond the boundary circles miss the holed pants. -/
theorem ring_notMem_holedPants (i : Fin 3) {u : ℝ} (hu : u < 0) (χ : ℝ) :
    ring i u χ ∉ holedPants := by
  obtain ⟨hR, hr⟩ := radii_lt hu
  have h0 := (innerRadius_mem u).1
  have hn := norm_mul_exp h0.le (-χ)
  push_cast at hn
  rintro ⟨g1, g2, g3⟩
  fin_cases i <;> simp only [ring, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val] at g1 g2 g3
  · rw [norm_mul_exp (by linarith) χ] at g1
    linarith
  · rw [hn] at g2
    linarith
  · rw [add_sub_cancel_left, hn] at g3
    linarith

/-- Beyond the boundary circles the pants consist of circles around the ends. -/
theorem exists_ring_eq_of_notMem_holedPants {z : ℂ} (hz : z ∈ domain) (hz' : z ∉ holedPants) :
    ∃ (k : Fin 3) (u χ : ℝ), u < 0 ∧ ring k u χ = z := by
  have key : ∀ (c : ℂ) {r : ℝ}, 0 < r → ‖z - c‖ = r → ∃ χ : ℝ,
      z = c + (r : ℂ) * Complex.exp (-(χ : ℂ) * Complex.I) := by
    intro c r _ he
    refine ⟨-Complex.arg (z - c), ?_⟩
    rw [← he, Complex.ofReal_neg, neg_neg, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hinner : ∀ {r : ℝ}, 0 < r → r < 1 / 4 → ∃ u < 0, innerRadius u = r := by
    intro r h0 h1
    have h8 : 8 * r ^ 2 < 1 := by nlinarith
    refine ⟨innerLog r, ?_, innerRadius_innerLog h0 h8⟩
    refine div_neg_of_neg_of_pos (Real.log_neg (div_pos (by positivity) (by linarith)) ?_) two_pos
    rw [div_lt_one (by linarith)]
    nlinarith
  have h4 := mem_ball_zero_iff.1 hz.1
  have h00 : z ≠ 0 := fun e => hz.2 (Or.inl e)
  have h34 : z ≠ ((3 / 4 : ℝ) : ℂ) := fun e => hz.2 (Or.inr e)
  rcases lt_or_ge 2 ‖z‖ with h2 | h2
  · refine ⟨0, outerLog ‖z‖, Complex.arg z, ?_, ?_⟩
    · have h7 : 16 < 7 * ‖z‖ ^ 2 := by nlinarith
      refine div_neg_of_neg_of_pos (Real.log_neg (div_pos (by nlinarith) (by linarith)) ?_) two_pos
      rw [div_lt_one (by linarith)]
      nlinarith
    · rw [show ring 0 (outerLog ‖z‖) (Complex.arg z) =
        (outerRadius (outerLog ‖z‖) : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) from rfl,
        outerRadius_outerLog (by linarith) h4 (by nlinarith), Complex.norm_mul_exp_arg_mul_I]
  rcases lt_or_ge ‖z‖ (1 / 4) with h1 | h1
  · obtain ⟨u, hu, hur⟩ := hinner (norm_pos_iff.2 h00) h1
    obtain ⟨χ, hχ⟩ := key 0 (norm_pos_iff.2 h00) (by rw [sub_zero])
    rw [zero_add, ← hur] at hχ
    exact ⟨1, u, χ, hu, hχ.symm⟩
  have h3 : ‖z - ((3 / 4 : ℝ) : ℂ)‖ < 1 / 4 := not_le.1 fun h3 => hz' ⟨h2, h1, h3⟩
  obtain ⟨u, hu, hur⟩ := hinner (norm_pos_iff.2 (sub_ne_zero.2 h34)) h3
  obtain ⟨χ, hχ⟩ := key _ (norm_pos_iff.2 (sub_ne_zero.2 h34)) rfl
  rw [← hur] at hχ
  exact ⟨2, u, χ, hu, hχ.symm⟩

/-- The sheared solid torus at the end `i`. -/
def capShear (i : Fin 3) (p : ℝ × ℂ) : M :=
  B.capPoint i ((B.endSlope hβ i).shear h p)

/-- The grid in the coordinates of the solid torus. -/
theorem gridPoint_eq_capPoint_latticeCoord (i : Fin 3) (x : ℝ × ℝ) :
    B.gridPoint (2 * h) i x = B.capPoint i ((B.endSlope hβ i).latticeCoord h x) := by
  rw [gridPoint_eq_capPoint, Gauge.SeifertTorsion.Slope.latticeCoord]
  simp only [endSlope, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast, mul_assoc,
    mul_div_mul_left _ _ (two_ne_zero' ℝ)]

/-- Two points of the solid tori in the coordinates of the grids agree exactly up to a turn. -/
theorem capPoint_eq_iff (i j : Fin 3) (p q : ℝ × ℂ) : B.capPoint i p = B.capPoint j q ↔
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := by
  rw [capPoint, capPoint, B.torus_eq_iff, bijective_endIndex.1.eq_iff]
  refine and_congr_right fun e => ?_
  subst e
  simp [Complex.exp_ne_zero]

variable {h}

/-- The grid points are periodic in `t`. -/
theorem capShear_add_int (hh : h ≠ 0) (i : Fin 3) (t : ℝ) (w : ℂ) (k : ℤ) :
    B.capShear hβ h i (t + k * (2 * π), w) = B.capShear hβ h i (t, w) := by
  rw [capShear, capShear, B.capPoint_eq_iff]
  rw [Gauge.SeifertTorsion.Slope.shear_add_two_pi (t, w) (by exact_mod_cast hh)]
  exact ⟨rfl, rfl, k, by ring⟩

variable (hw : ∀ i, (B.endSlope hβ i).width ≤ (h : ℤ))
include hw

/-- The steps are not zero. -/
theorem steps_ne_zero : h ≠ 0 := by
  have := hw 0
  have := (B.endSlope hβ 0).width_pos
  omega

/-- The sheared solid tori are continuous. -/
theorem continuous_capShear (i : Fin 3) : Continuous (B.capShear hβ h i) :=
  (B.continuous_capPoint i).comp (Gauge.SeifertTorsion.Slope.continuous_shear (hw i))

/-- Two points of the sheared solid tori agree exactly up to a turn. -/
theorem capShear_eq_iff {i j : Fin 3} {p q : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) (hq : ‖q.2‖ ≤ 1) :
    B.capShear hβ h i p = B.capShear hβ h j q ↔
      i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := by
  constructor
  · intro he
    rw [capShear, capShear, capPoint_eq_iff] at he
    obtain ⟨rfl, h2, k, hk⟩ := he
    have h0 : ((h : ℤ)) ≠ 0 := by exact_mod_cast B.steps_ne_zero hβ hw
    have e := Gauge.SeifertTorsion.Slope.injOn_shear (hw i) (x₁ := p)
      (x₂ := (q.1 + k * (2 * π), q.2)) hp hq (by
        rw [Gauge.SeifertTorsion.Slope.shear_add_two_pi q h0 k]
        exact Prod.ext (by linarith) h2)
    exact ⟨rfl, by rw [e], k, by rw [e]; ring⟩
  · rintro ⟨rfl, h2, k, hk⟩
    obtain ⟨t, w⟩ := p
    obtain ⟨t', w'⟩ := q
    obtain rfl : w = w' := h2
    rw [show t = t' + k * (2 * π) by linarith, B.capShear_add_int hβ (B.steps_ne_zero hβ hw)]

omit hw in
/-- The open solid tori miss the holed pants. -/
theorem capShear_ne_pants (i : Fin 3) (t φ : ℝ) {w : ℂ} (hw1 : ‖w‖ < 1) {z : ℂ}
    (hz : z ∈ holedPants) : B.capShear hβ h i (t, w) ≠ B.pants (φ, z) := by
  intro he
  set p := (B.endSlope hβ i).shear h (t, w) with hp
  set v := p.2 * Complex.exp (((-((a (endIndex i) : ℝ) * endShift i) : ℝ) : ℂ) * Complex.I) with hv
  have hn : ‖v‖ = ‖w‖ := by
    rw [hv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hp,
        Gauge.SeifertTorsion.Slope.norm_shear]
  rw [capShear, capPoint] at he
  rcases eq_or_ne v 0 with h0 | h0
  · rw [← hp, ← hv, h0] at he
    exact B.torus_zero_ne _ _ _ z (holedPants_subset_domain hz) he
  · have hu : Real.log ‖v‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) (hn ▸ hw1)
    have hve : Complex.exp ((Real.log ‖v‖ : ℂ) + (Complex.arg v : ℂ) * Complex.I) = v := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h0),
        Complex.norm_mul_exp_arg_mul_I]
    rw [← hp, ← hv, ← hve, B.torus_exp, B.pants_eq_iff _ _ _ _ (ring_mem_domain _ _ _)
      (holedPants_subset_domain hz)] at he
    exact ring_notMem_holedPants _ hu _ (he.1 ▸ hz)

/-- The holed pants and the open solid tori cover. -/
theorem exists_eq_pants_or_capShear (x : M) :
    (∃ φ, ∃ z ∈ holedPants, B.pants (φ, z) = x) ∨
      ∃ (i : Fin 3) (t : ℝ) (w : ℂ), ‖w‖ < 1 ∧ B.capShear hβ h i (t, w) = x := by
  have hsurj : ∀ (i : Fin 3) (t : ℝ) (v : ℂ), ‖v‖ < 1 →
      ∃ (t' : ℝ) (w : ℂ), ‖w‖ < 1 ∧ B.capShear hβ h i (t', w) = B.torus (endIndex i) (t, v) := by
    intro i t v hv
    set c := Complex.exp (((-((a (endIndex i) : ℝ) * endShift i) : ℝ) : ℂ) * Complex.I) with hc
    have hcn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    obtain ⟨⟨t', w⟩, -, he⟩ := Gauge.SeifertTorsion.Slope.surjOn_shear (hw i)
      (show (t - (α (endIndex i) : ℝ) * endShift i, v / c) ∈ {p : ℝ × ℂ | ‖p.2‖ ≤ 1} by
        show ‖v / c‖ ≤ 1
        rw [norm_div, hcn, div_one]
        exact hv.le)
    refine ⟨t', w, ?_, ?_⟩
    · have h1 := congrArg (fun p : ℝ × ℂ => ‖p.2‖) he
      simp only [Gauge.SeifertTorsion.Slope.norm_shear, norm_div, hcn, div_one] at h1
      rw [h1]
      exact hv
    · rw [capShear, he, capPoint, ← hc, sub_add_cancel, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨k, t, rfl⟩
  · by_cases hz' : z ∈ holedPants
    · exact Or.inl ⟨φ, z, hz', rfl⟩
    obtain ⟨k, u, χ, hu, rfl⟩ := exists_ring_eq_of_notMem_holedPants hz hz'
    obtain ⟨i, rfl⟩ := bijective_endIndex.2 k
    set k := endIndex i
    have hdet : (α k : ℝ) * b k - β k * a k = 1 := by exact_mod_cast B.det k
    obtain ⟨t', w, hw', he⟩ := hsurj i ((α k : ℝ) * χ - (β k : ℝ) * φ)
      (Complex.exp ((u : ℂ) + (((b k : ℝ) * φ - (a k : ℝ) * χ : ℝ) : ℂ) * Complex.I)) (by
        rw [Complex.norm_exp]
        simpa using hu)
    refine Or.inr ⟨i, t', w, hw', he.trans ?_⟩
    rw [B.torus_exp]
    refine congrArg B.pants (Prod.ext ?_ (congrArg (ring k u) ?_))
    · linear_combination φ * hdet
    · linear_combination χ * hdet
  · obtain ⟨i, rfl⟩ := bijective_endIndex.2 k
    obtain ⟨t', w, hw', he⟩ := hsurj i t 0 (by simp)
    exact Or.inr ⟨i, t', w, hw', he⟩

/-- The boundary of a sheared solid torus over a set of values of `t`, in the grid: the points
whose heights over the staircases compare with zero as `t` with the multiples of `π`. -/
theorem image_capShear_circle (i : Fin 3) (k l : ℤ) :
    B.capShear hβ h i '' (Icc ((k : ℝ) * π) (l * π) ×ˢ sphere (0 : ℂ) 1) =
      B.gridPoint (2 * h) i ''
        {x | 0 ≤ (B.endSlope hβ i).height h k x ∧ (B.endSlope hβ i).height h l x ≤ 0} := by
  set s := B.endSlope hβ i with hs
  have hpos : (0 : ℝ) < (h : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero (B.steps_ne_zero hβ hw)
  have hmain : ∀ {t θ : ℝ} {x : ℝ × ℝ},
      s.shear h (t, Complex.exp (θ * Complex.I)) = s.latticeCoord h x →
      ∀ m : ℤ, (0 ≤ s.height h m x ↔ (m : ℝ) * π ≤ t) ∧ (s.height h m x ≤ 0 ↔ t ≤ m * π) := by
    intro t θ x he m
    obtain ⟨t', θ', he', hsign⟩ := Gauge.SeifertTorsion.Slope.exists_shear_eq_latticeCoord (hw i) x
    have e := Gauge.SeifertTorsion.Slope.injOn_shear (hw i)
      (show (t, Complex.exp (θ * Complex.I)) ∈ {p : ℝ × ℂ | ‖p.2‖ ≤ 1} by
        simp [Complex.norm_exp_ofReal_mul_I])
      (show (t', Complex.exp (θ' * Complex.I)) ∈ {p : ℝ × ℂ | ‖p.2‖ ≤ 1} by
        simp [Complex.norm_exp_ofReal_mul_I]) (he.trans he'.symm)
    obtain rfl : t = t' := congrArg Prod.fst e
    rw [← not_lt, ← not_lt, ← not_lt, ← not_lt, (hsign m).1, (hsign m).2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  ext y
  constructor
  · rintro ⟨⟨t, w⟩, ⟨ht, hw'⟩, rfl⟩
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = w :=
      (Complex.norm_eq_one_iff w).1 (mem_sphere_zero_iff_norm.1 hw')
    set q := s.shear h (t, Complex.exp (θ * Complex.I)) with hq
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Complex.exp (φ * Complex.I) = q.2 := (Complex.norm_eq_one_iff q.2).1
      (by rw [hq, Gauge.SeifertTorsion.Slope.norm_shear]; exact Complex.norm_exp_ofReal_mul_I θ)
    have hdet : (s.α : ℝ) * s.b - s.β * s.a = 1 := by exact_mod_cast s.det
    obtain ⟨x, hx⟩ : ∃ x : ℝ × ℝ, s.latticeCoord h x = q := by
      refine ⟨((h : ℤ) / π * (s.β * φ + s.b * q.1), (h : ℤ) / π * (s.α * φ + s.a * q.1)),
        Prod.ext ?_ (Eq.trans ?_ hφ)⟩
      · show π * _ / _ = q.1
        field_simp
        linear_combination q.1 * hdet
      · show Complex.exp _ = _
        refine congrArg (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) ?_
        field_simp
        linear_combination φ * hdet
    refine ⟨x, ⟨((hmain (hx.symm ▸ hq.symm) k).1).2 ht.1,
        ((hmain (hx.symm ▸ hq.symm) l).2).2 ht.2⟩, ?_⟩
    rw [B.gridPoint_eq_capPoint_latticeCoord hβ, ← hs, hx, hq, capShear]
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    obtain ⟨t, θ, he, -⟩ := Gauge.SeifertTorsion.Slope.exists_shear_eq_latticeCoord (hw i) x
    refine ⟨(t, Complex.exp (θ * Complex.I)), ⟨⟨((hmain he k).1).1 h1, ((hmain he l).2).1 h2⟩,
      mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ)⟩, ?_⟩
    rw [B.gridPoint_eq_capPoint_latticeCoord hβ, capShear, he]

omit hw
variable (h)

/-- The disc `b` of the solid torus `i`. -/
def discCell (c : Fin 3 × Bool) (v : Fin 2 → ℝ) : M :=
  B.capShear hβ h c.1 ((capIndex c.2 : ℝ) * π, cubeToDisc v)

/-- The ball of the solid torus `i` after the disc `b`. -/
def ballCell (c : Fin 3 × Bool) (v : Fin 3 → ℝ) : M :=
  B.capShear hβ h c.1 (((capIndex c.2 : ℝ) + (v 0 + 1) / 2) * π, cubeToDisc fun j => v j.succ)

variable {h}
include hw

/-- The discs are continuous. -/
theorem continuous_discCell (c : Fin 3 × Bool) : Continuous (B.discCell hβ h c) :=
  (B.continuous_capShear hβ hw _).comp (continuous_const.prodMk cubeToDisc.continuous)

/-- The balls are continuous. -/
theorem continuous_ballCell (c : Fin 3 × Bool) : Continuous (B.ballCell hβ h c) :=
  (B.continuous_capShear hβ hw _).comp ((by fun_prop : Continuous fun v : Fin 3 → ℝ =>
      ((capIndex c.2 : ℝ) + (v 0 + 1) / 2) * π).prodMk (cubeToDisc.continuous.comp
    (continuous_pi fun j => continuous_apply _)))

/-- The discs are injective. -/
theorem injOn_discCell (c : Fin 3 × Bool) : InjOn (B.discCell hβ h c) (closedBall 0 1) := by
  intro v hv v' hv' he
  rw [discCell, discCell, B.capShear_eq_iff hβ hw
      (by rwa [norm_cubeToDisc, ← mem_closedBall_zero_iff])
    (by rwa [norm_cubeToDisc, ← mem_closedBall_zero_iff])] at he
  exact cubeToDisc.injective he.2.1

omit hw in
/-- A closed cube of dimension three as an interval times a square. -/
theorem norm_le_iff_head_tail {v : Fin 3 → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    ‖v‖ ≤ r ↔ |v 0| ≤ r ∧ ‖fun j : Fin 2 => v j.succ‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr, pi_norm_le_iff_of_nonneg hr, Fin.forall_fin_succ]
  rfl

/-- The balls are injective. -/
theorem injOn_ballCell (c : Fin 3 × Bool) : InjOn (B.ballCell hβ h c) (closedBall 0 1) := by
  intro v hv v' hv' he
  obtain ⟨a1, a2⟩ := (norm_le_iff_head_tail zero_le_one).1 (mem_closedBall_zero_iff.1 hv)
  obtain ⟨b1, b2⟩ := (norm_le_iff_head_tail zero_le_one).1 (mem_closedBall_zero_iff.1 hv')
  rw [ballCell, ballCell, B.capShear_eq_iff hβ hw (by rwa [norm_cubeToDisc])
    (by rwa [norm_cubeToDisc])] at he
  obtain ⟨-, e, k, hk⟩ := he
  have hk' : (v 0 - v' 0) / 2 = 2 * k := by
    simp only at hk
    field_simp at hk ⊢
    linarith
  obtain rfl : k = 0 := by
    have h1 := abs_le.1 a1
    have h2 := abs_le.1 b1
    have : |(k : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · push_cast at hk'
    linarith
  · exact congrFun (cubeToDisc.injective e) j

omit hw in
/-- A point of the space with coordinates in an interval times the plane as a point of the cube. -/
theorem mem_image_ballCell_iff {c : Fin 3 × Bool} {S : Set (Fin 3 → ℝ)} {y : M} :
    y ∈ B.ballCell hβ h c '' S ↔ ∃ (r : ℝ) (w : ℂ),
      Fin.cons r (cubeToDisc.symm w) ∈ S ∧
        B.capShear hβ h c.1 (((capIndex c.2 : ℝ) + (r + 1) / 2) * π, w) = y := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v 0, cubeToDisc fun j => v j.succ, ?_, rfl⟩
    rw [cubeToDisc.symm_apply_apply]
    exact (Fin.cons_self_tail v).symm ▸ hv
  · rintro ⟨r, w, hv, rfl⟩
    exact ⟨_, hv, by simp [ballCell]⟩

omit hw in
/-- The norm of a point of the cube in the coordinates of the plane. -/
theorem norm_cons_symm_cubeToDisc_le_iff {r : ℝ} {w : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    ‖(Fin.cons r (cubeToDisc.symm w) : Fin 3 → ℝ)‖ ≤ R ↔ |r| ≤ R ∧ ‖w‖ ≤ R := by
  rw [norm_le_iff_head_tail hR]
  simp [← norm_cubeToDisc]

omit hw in
/-- An open disc. -/
theorem image_discCell_ball (c : Fin 3 × Bool) :
    B.discCell hβ h c '' ball 0 1 =
      B.capShear hβ h c.1 '' ({(capIndex c.2 : ℝ) * π} ×ˢ ball (0 : ℂ) 1) := by
  rw [show B.discCell hβ h c = B.capShear hβ h c.1 ∘
      (fun w => ((capIndex c.2 : ℝ) * π, w)) ∘ cubeToDisc from rfl,
    image_comp, image_comp, image_cubeToDisc_ball, singleton_prod]

/-- The boundary of a disc is its staircase. -/
theorem image_discCell_sphere (c : Fin 3 × Bool) :
    B.discCell hβ h c '' sphere 0 1 = B.gridPoint (2 * h) c.1 ''
      {x | (B.endSlope hβ c.1).height h (capIndex c.2) x = 0} := by
  rw [show B.discCell hβ h c = B.capShear hβ h c.1 ∘
      (fun w => ((capIndex c.2 : ℝ) * π, w)) ∘ cubeToDisc from rfl,
    image_comp, image_comp, image_cubeToDisc_sphere, ← singleton_prod, ← Icc_self,
    B.image_capShear_circle hβ hw]
  refine congrArg _ (ext fun x => ?_)
  simp only [mem_ofPred_eq, le_antisymm_iff, and_comm]

omit hw in
/-- The open ball. -/
theorem image_ballCell_ball (c : Fin 3 × Bool) :
    B.ballCell hβ h c '' ball 0 1 = B.capShear hβ h c.1 ''
      (Ioo ((capIndex c.2 : ℝ) * π) (((capIndex c.2 : ℝ) + 1) * π) ×ˢ ball (0 : ℂ) 1) := by
  have hlt : ∀ (r : ℝ) (w : ℂ),
      ‖(Fin.cons r (cubeToDisc.symm w) : Fin 3 → ℝ)‖ < 1 ↔ |r| < 1 ∧ ‖w‖ < 1 := by
    intro r w
    rw [pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs]
    rw [show (∀ i, |cubeToDisc.symm w i| < 1) ↔ ‖cubeToDisc.symm w‖ < 1 by
      simp [pi_norm_lt_iff, Real.norm_eq_abs], ← norm_cubeToDisc, cubeToDisc.apply_symm_apply]
  ext y
  rw [B.mem_image_ballCell_iff hβ, mem_image]
  constructor
  · rintro ⟨r, w, hv, rfl⟩
    rw [mem_ball_zero_iff, hlt, abs_lt] at hv
    exact ⟨(_, w), ⟨⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩, mem_ball_zero_iff.2 hv.2⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, ⟨⟨h1, h2⟩, hw'⟩, rfl⟩
    refine ⟨2 * (t / π - capIndex c.2) - 1, w, ?_, ?_⟩
    · rw [mem_ball_zero_iff, hlt, abs_lt]
      rw [← lt_div_iff₀ pi_pos] at h1
      rw [← div_lt_iff₀ pi_pos] at h2
      exact ⟨⟨by linarith, by linarith⟩, mem_ball_zero_iff.1 hw'⟩
    · congr 2
      field_simp
      ring

/-- The boundary of a ball: the two discs and the band between their staircases. -/
theorem image_ballCell_sphere (c : Fin 3 × Bool) :
    B.ballCell hβ h c '' sphere 0 1 = B.capShear hβ h c.1 ''
        ({(capIndex c.2 : ℝ) * π} ×ˢ ball (0 : ℂ) 1) ∪
      B.capShear hβ h c.1 '' ({((capIndex c.2 : ℝ) + 1) * π} ×ˢ ball (0 : ℂ) 1) ∪
      B.gridPoint (2 * h) c.1 '' {x | 0 ≤ (B.endSlope hβ c.1).height h (capIndex c.2) x ∧
        (B.endSlope hβ c.1).height h (capIndex c.2 + 1) x ≤ 0} := by
  rw [← B.image_capShear_circle hβ hw, ← image_union, ← image_union]
  push_cast
  ext y
  rw [B.mem_image_ballCell_iff hβ, mem_image]
  have hcube : ∀ (r : ℝ) (w : ℂ),
      ‖(Fin.cons r (cubeToDisc.symm w) : Fin 3 → ℝ)‖ = max |r| ‖w‖ := fun r w =>
    eq_of_forall_ge_iff fun R => by
      rcases lt_or_ge R 0 with hR | hR
      · exact ⟨fun h => absurd (h.trans_lt hR) (norm_nonneg _).not_gt,
          fun h => absurd ((le_max_right _ _).trans h |>.trans_lt hR) (norm_nonneg _).not_gt⟩
      · rw [norm_cons_symm_cubeToDisc_le_iff hR, max_le_iff]
  constructor
  · rintro ⟨r, w, hv, rfl⟩
    rw [mem_sphere_zero_iff_norm, hcube] at hv
    have h1 := abs_le.1 ((le_max_left |r| ‖w‖).trans hv.le)
    rcases ((le_max_right |r| ‖w‖).trans hv.le).lt_or_eq with hw' | hw'
    · have : |r| = 1 := by
        rcases max_choice |r| ‖w‖ with e | e <;> rw [e] at hv <;> linarith
      rcases (abs_eq zero_le_one).1 this with rfl | rfl
      · exact ⟨(_, w), Or.inl (Or.inr ⟨by norm_num, mem_ball_zero_iff.2 hw'⟩), rfl⟩
      · exact ⟨(_, w), Or.inl (Or.inl ⟨by norm_num, mem_ball_zero_iff.2 hw'⟩), rfl⟩
    · exact ⟨(_, w), Or.inr ⟨⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩,
        mem_sphere_zero_iff_norm.2 hw'⟩, rfl⟩
  · rintro ⟨⟨t, w⟩, (⟨ht, hw'⟩ | ⟨ht, hw'⟩) | ⟨⟨h1, h2⟩, hw'⟩, rfl⟩
    · obtain rfl : t = _ := ht
      refine ⟨-1, w, mem_sphere_zero_iff_norm.2 ?_, by norm_num⟩
      rw [hcube, abs_neg, abs_one, max_eq_left (mem_ball_zero_iff.1 hw').le]
    · obtain rfl : t = _ := ht
      refine ⟨1, w, mem_sphere_zero_iff_norm.2 ?_, by norm_num⟩
      rw [hcube, abs_one, max_eq_left (mem_ball_zero_iff.1 hw').le]
    · rw [← le_div_iff₀ pi_pos] at h1
      rw [← div_le_iff₀ pi_pos] at h2
      refine ⟨2 * (t / π - capIndex c.2) - 1, w, mem_sphere_zero_iff_norm.2 ?_, ?_⟩
      · rw [hcube, mem_sphere_zero_iff_norm.1 hw']
        exact max_eq_right (abs_le.2 ⟨by linarith, by linarith⟩)
      · congr 2
        field_simp
        ring

/-- An interior point of a solid torus lies in one open disc or ball. -/
theorem exists_mem_image_ball (i : Fin 3) (t : ℝ) {w : ℂ} (hw1 : ‖w‖ < 1) :
    ∃ b : Bool, B.capShear hβ h i (t, w) ∈ B.discCell hβ h (i, b) '' ball 0 1 ∨
      B.capShear hβ h i (t, w) ∈ B.ballCell hβ h (i, b) '' ball 0 1 := by
  have hh := B.steps_ne_zero hβ hw
  set k : ℤ := ⌊t / (2 * π)⌋
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h1 := Int.floor_le (t / (2 * π))
  have h2 := Int.lt_floor_add_one (t / (2 * π))
  rw [le_div_iff₀ hπ] at h1
  rw [div_lt_iff₀ hπ] at h2
  have e : B.capShear hβ h i (t, w) = B.capShear hβ h i (t - k * (2 * π), w) := by
    rw [← B.capShear_add_int hβ hh i (t - k * (2 * π)) w k, sub_add_cancel]
  set s := t - k * (2 * π) with hs
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw1
  simp only [B.image_discCell_ball hβ, B.image_ballCell_ball hβ, e]
  rcases lt_trichotomy s π with h3 | h3 | h3
  · refine ⟨false, ?_⟩
    rcases (show 0 ≤ s by linarith).eq_or_lt with h0 | h0
    · exact Or.inl ⟨(s, w), ⟨by simp [capIndex, ← h0], hw'⟩, rfl⟩
    · exact Or.inr ⟨(s, w), ⟨by simp [capIndex, h0, h3], hw'⟩, rfl⟩
  · exact ⟨true, Or.inl ⟨(s, w), ⟨by simp [capIndex, h3], hw'⟩, rfl⟩⟩
  · refine ⟨true, Or.inr ⟨(s, w), ⟨?_, hw'⟩, rfl⟩⟩
    simp only [capIndex, cond_true, Int.cast_one, one_mul, mem_Ioo]
    exact ⟨h3, by linarith⟩

end Manifold3.SeifertBlocks
