/-
The plane without two points retracts onto a rectangle with two triangular holes.
-/
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Topology.DeformationRetract
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The plane without two points

The plane without the points `(±3, 4/3)` is an open disc with two holes and retracts by
deformation onto the rectangle `[-5, 5] × [0, 3]` without the open triangles
`1 < y < 2 - |x ∓ 3|` around the two points.  Moving radially about a point is used for both.

## Main results

* `Skein.TwicePuncturedPlane.isDeformationRetract_holed`: the retraction.
* `Skein.TwicePuncturedPlane.nonempty_homeomorph_region`: the open disc with two holes.
-/

open Set

noncomputable section

namespace Skein.TwicePuncturedPlane

/-- The centre of the hole on the left for `false` and on the right for `true`. -/
def centre (b : Bool) : EuclideanSpace ℝ (Fin 2) := !₂[if b then 3 else -3, 4 / 3]

/-- The plane without the two centres. -/
def region : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{centre false}ᶜ ∩ {centre true}ᶜ, isOpen_compl_singleton.inter isOpen_compl_singleton⟩

/-- A point of the region is neither centre. -/
theorem mem_region_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ region ↔ x ≠ centre false ∧ x ≠ centre true := Iff.rfl

/-- The rectangle `[-5, 5] × [0, 3]`. -/
def rectangle : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc (-5) 5 ∧ x 1 ∈ Icc 0 3}

/-- The gauge of a triangular hole about its centre. -/
def gauge (d : EuclideanSpace ℝ (Fin 2)) : ℝ := max (-3 * d 1) (3 / 2 * (|d 0| + d 1))

/-- The open triangle about a centre. -/
def hole (b : Bool) : Set (EuclideanSpace ℝ (Fin 2)) := {x | gauge (x - centre b) < 1}

/-- The rectangle without the two holes. -/
def holed : Set (EuclideanSpace ℝ (Fin 2)) := rectangle \ (hole false ∪ hole true)

/-- The hole is the triangle `1 < y < 2 - |x - m|`. -/
theorem mem_hole_iff (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ hole b ↔ 1 < x 1 ∧ x 1 < 2 - |x 0 - if b then 3 else -3| := by
  simp only [hole, mem_ofPred_eq, gauge, max_lt_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> simp [centre] at h₁ h₂ ⊢ <;> constructor <;> linarith

/-- The gauge is positive away from zero. -/
theorem gauge_pos {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) : 0 < gauge d := by
  rcases lt_or_ge (d 1) 0 with h | h
  · exact lt_max_of_lt_left (by linarith)
  · refine lt_max_of_lt_right (lt_of_le_of_ne (by positivity) fun h0 => hd ?_)
    have := abs_nonneg (d 0)
    have hd0 : |d 0| = 0 := by linarith
    ext i
    fin_cases i
    · simpa using abs_eq_zero.1 hd0
    · show d 1 = 0
      linarith

/-- The gauge is homogeneous for positive factors. -/
theorem gauge_smul {r : ℝ} (hr : 0 ≤ r) (d : EuclideanSpace ℝ (Fin 2)) :
    gauge (r • d) = r * gauge d := by
  rw [gauge, gauge, mul_max_of_nonneg _ _ hr]
  simp [abs_mul, abs_of_nonneg hr]
  congr 1 <;> ring

/-- The factor by which a point is pushed out of a hole. -/
def pushFactor (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (min 1 (gauge (x - centre b)))⁻¹

/-- The push of a point out of a hole, away from its centre. -/
def push (b : Bool) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  centre b + pushFactor b x • (x - centre b)

/-- Outside its hole a push does nothing. -/
theorem push_of_notMem {b : Bool} {x : EuclideanSpace ℝ (Fin 2)} (h : x ∉ hole b) :
    push b x = x := by
  have h' : ¬ gauge (x - centre b) < 1 := h
  simp [push, pushFactor, min_eq_left (not_lt.1 h')]

/-- A point of a hole other than the centre is pushed out to the boundary. -/
theorem gauge_push {b : Bool} {x : EuclideanSpace ℝ (Fin 2)} (h : gauge (x - centre b) < 1)
    (hx : x ≠ centre b) : 1 ≤ pushFactor b x ∧ gauge (push b x - centre b) = 1 := by
  have hpos := gauge_pos (sub_ne_zero.2 hx)
  have hf : pushFactor b x = (gauge (x - centre b))⁻¹ := by
    rw [pushFactor, min_eq_right h.le]
  refine ⟨by rw [hf]; exact one_le_inv_iff₀.2 ⟨hpos, h.le⟩, ?_⟩
  rw [push, add_sub_cancel_left, hf, gauge_smul (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']

/-- A point with gauge at most one about a centre lies within the rectangle, on its side. -/
theorem of_gauge_le {b : Bool} {x : EuclideanSpace ℝ (Fin 2)}
    (h : gauge (x - centre b) ≤ 1) :
    x ∈ rectangle ∧ x ∉ hole (!b) ∧ x ≠ centre (!b) := by
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 h
  have key : x ∈ rectangle ∧ x ∉ hole (!b) := by
    cases b
    · simp [centre] at h₁ h₂
      obtain ⟨a₁, a₂⟩ := abs_le.1 (le_refl |x 0 + 3|)
      have a₀ := abs_nonneg (x 0 + 3)
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun hh => ?_⟩
      obtain ⟨c₁, c₂⟩ := (mem_hole_iff _ _).1 hh
      simp at c₁ c₂
      linarith [(abs_le.1 (le_refl |x 0 - 3|)).1]
    · simp [centre] at h₁ h₂
      obtain ⟨a₁, a₂⟩ := abs_le.1 (le_refl |x 0 - 3|)
      have a₀ := abs_nonneg (x 0 - 3)
      refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun hh => ?_⟩
      obtain ⟨c₁, c₂⟩ := (mem_hole_iff _ _).1 hh
      simp at c₁ c₂
      linarith [(abs_le.1 (le_refl |x 0 + 3|)).2]
  exact ⟨key.1, key.2,
    fun he => key.2 (by rw [he, mem_hole_iff]; cases b <;> simp [centre] <;> norm_num)⟩

/-- The nearest point of the rectangle. -/
def clampPoint (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[max (-5) (min 5 (x 0)), max 0 (min 3 (x 1))]

/-- A point of the rectangle is its own nearest point. -/
theorem clampPoint_of_mem {x : EuclideanSpace ℝ (Fin 2)} (h : x ∈ rectangle) :
    clampPoint x = x := by
  ext i
  fin_cases i
  · simp [clampPoint, min_eq_right h.1.2, max_eq_right h.1.1]
  · simp [clampPoint, min_eq_right h.2.2, max_eq_right h.2.1]

/-- The retraction onto the rectangle without holes. -/
def retraction (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  clampPoint (push true (push false x))

/-- Between a number and its nearest one in an interval, inner numbers occur only from inner
ones. -/
theorem lerp_clamp {a b r t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (1 - t) * r + t * max a (min b r) ∈ Ioo a b) : r ∈ Ioo a b := by
  constructor
  · by_contra hra
    have hra := not_lt.1 hra
    rw [min_eq_right (hra.trans hab), max_eq_left hra] at h
    nlinarith [h.1, ht.1, ht.2]
  · by_contra hrb
    have hrb := not_lt.1 hrb
    rw [min_eq_left hrb, max_eq_right hab] at h
    nlinarith [h.2, ht.1, ht.2]

/-- The retraction of a point of the region, and the segment to it. -/
theorem retraction_spec {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ region) :
    retraction x ∈ holed ∧ (x ∈ holed → retraction x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • retraction x ∈ region := by
  by_cases hh : ∃ b, x ∈ hole b
  · obtain ⟨b, hb⟩ := hh
    have hb' : gauge (x - centre b) < 1 := hb
    have hxb : x ≠ centre b := by
      cases b <;> [exact (mem_region_iff.1 hx).1; exact (mem_region_iff.1 hx).2]
    obtain ⟨hf, hg⟩ := gauge_push hb' hxb
    obtain ⟨hR, hN, -⟩ := of_gauge_le hg.le
    have hN' : push b x ∉ hole b := not_lt.2 hg.ge
    have hr : retraction x = push b x := by
      cases b
      · rw [retraction, push_of_notMem (b := true) hN, clampPoint_of_mem hR]
      · rw [retraction, push_of_notMem (b := false) (of_gauge_le (le_of_lt hb')).2.1,
          clampPoint_of_mem hR]
    refine ⟨hr ▸ ⟨hR, fun h => ?_⟩, fun h => absurd ?_ h.2, fun t ht => ?_⟩
    · cases b <;> rcases h with h | h <;> first | exact hN h | exact hN' h
    · cases b <;> [exact Or.inl hb; exact Or.inr hb]
    · rw [hr]
      have he : (1 - t) • x + t • push b x - centre b =
          (1 + t * (pushFactor b x - 1)) • (x - centre b) := by
        simp only [push]; module
      have hl : 1 ≤ 1 + t * (pushFactor b x - 1) := by nlinarith [ht.1]
      have h1 : (1 - t) • x + t • push b x ≠ centre b := fun h => by
        rw [h, sub_self] at he
        exact smul_ne_zero (by linarith) (sub_ne_zero.2 hxb) he.symm
      have h2 : gauge ((1 - t) • x + t • push b x - centre b) ≤ 1 := by
        rw [he, gauge_smul (by linarith)]
        have hpos := gauge_pos (sub_ne_zero.2 hxb)
        have hfg : pushFactor b x * gauge (x - centre b) = 1 := by
          rw [push, add_sub_cancel_left, gauge_smul (by linarith)] at hg; exact hg
        nlinarith [ht.2, mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 (le_of_lt hb'))]
      cases b
      · exact mem_region_iff.2 ⟨h1, (of_gauge_le h2).2.2⟩
      · exact mem_region_iff.2 ⟨(of_gauge_le h2).2.2, h1⟩
  · push Not at hh
    have hr : retraction x = clampPoint x := by
      rw [retraction, push_of_notMem (hh false), push_of_notMem (hh true)]
    have hR : clampPoint x ∈ rectangle := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [clampPoint]
    have key : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • clampPoint x ≠ x →
        ∀ b, (1 - t) • x + t • clampPoint x ∉ hole b ∧
          (1 - t) • x + t • clampPoint x ≠ centre b := by
      intro t ht hne b
      have hout : ¬ ((1 - t) * x 0 + t * max (-5) (min 5 (x 0)) ∈ Ioo (-5 : ℝ) 5 ∧
          (1 - t) * x 1 + t * max 0 (min 3 (x 1)) ∈ Ioo (0 : ℝ) 3) := by
        rintro ⟨h0, h1⟩
        have g0 := lerp_clamp (by norm_num) ht h0
        have g1 := lerp_clamp (by norm_num) ht h1
        rw [clampPoint_of_mem ⟨Ioo_subset_Icc_self g0, Ioo_subset_Icc_self g1⟩] at hne
        exact hne (by module)
      have hin : ∀ y ∈ hole b, y 0 ∈ Ioo (-5 : ℝ) 5 ∧ y 1 ∈ Ioo (0 : ℝ) 3 := fun y hy => by
        rw [mem_hole_iff] at hy
        obtain ⟨p₁, p₂⟩ := abs_le.1 (le_refl |y 0 - 3|)
        obtain ⟨q₁, q₂⟩ := abs_le.1 (le_refl |y 0 + 3|)
        have p₀ := abs_nonneg (y 0 - 3)
        have q₀ := abs_nonneg (y 0 + 3)
        cases b <;> simp at hy <;> obtain ⟨y₁, y₂⟩ := hy <;>
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hnot : (1 - t) • x + t • clampPoint x ∉ hole b := fun h => hout (by
        simpa [clampPoint] using hin _ h)
      exact ⟨hnot, fun h => hnot (by rw [h, mem_hole_iff]; cases b <;> simp [centre] <;> norm_num)⟩
    have hfin : ∀ b, clampPoint x ∉ hole b := fun b => by
      by_cases he : clampPoint x = x
      · rw [he]; exact hh b
      · simpa using (key 1 ⟨zero_le_one, le_rfl⟩ (by simpa using he) b).1
    refine ⟨hr ▸ ⟨hR, fun h => h.elim (hfin _) (hfin _)⟩,
      fun h => hr.trans (clampPoint_of_mem h.1), fun t ht => ?_⟩
    rw [hr]
    by_cases he : (1 - t) • x + t • clampPoint x = x
    · rw [he]; exact hx
    · exact mem_region_iff.2 ⟨(key t ht he false).2, (key t ht he true).2⟩

/-- The rectangle without holes is a deformation retract of the plane without the two points. -/
theorem isDeformationRetract_holed :
    Topology.IsDeformationRetract ((↑) ⁻¹' holed : Set region) := by
  have hpush : ∀ b, ContinuousOn (push b) {centre b}ᶜ := fun b => by
    have hg : Continuous fun y => gauge (y - centre b) := by
      unfold gauge; fun_prop
    have hne : ∀ y ∈ ({centre b}ᶜ : Set (EuclideanSpace ℝ (Fin 2))),
        min 1 (gauge (y - centre b)) ≠ 0 := fun y hy =>
      (lt_min one_pos (gauge_pos (sub_ne_zero.2 hy))).ne'
    exact continuousOn_const.add (((continuous_const.min hg).continuousOn.inv₀ hne).smul
      (continuousOn_id.sub continuousOn_const))
  have hne1 : ∀ x : region, push false x.1 ≠ centre true := fun x => by
    by_cases h : x.1 ∈ hole false
    · have h' : gauge (x.1 - centre false) < 1 := h
      exact (of_gauge_le (gauge_push h' (mem_region_iff.1 x.2).1).2.le).2.2
    · rw [push_of_notMem h]; exact (mem_region_iff.1 x.2).2
  have hr : Continuous fun x : region => retraction x.1 := by
    have h1 := (hpush false).comp_continuous (continuous_subtype_val (p := (· ∈ region)))
      fun x => (mem_region_iff.1 x.2).1
    have h2 := (hpush true).comp_continuous h1 hne1
    have hc : Continuous clampPoint := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    exact hc.comp h2
  let H : C(unitInterval × region, region) :=
    ⟨fun p => ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • retraction p.2.1,
      (retraction_spec p.2.2).2.2 _ p.1.2⟩,
      ((by fun_prop : Continuous fun p : unitInterval × region => (1 - (p.1 : ℝ)) • p.2.1).add
        ((by fun_prop : Continuous fun p : unitInterval × region => (p.1 : ℝ)).smul
          (hr.comp continuous_snd))).subtype_mk _⟩
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), fun x => ?_,
    ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl,
       prop' := fun t x hx => ?_ }⟩⟩
  · show (1 - (1 : ℝ)) • x.1 + (1 : ℝ) • retraction x.1 ∈ holed
    simpa using (retraction_spec x.2).1
  · exact Subtype.ext (by simp [H])
  · apply Subtype.ext
    show (1 - (t : ℝ)) • x.1 + (t : ℝ) • retraction x.1 = x.1
    rw [(retraction_spec x.2).2.1 hx]
    module

/-- The radial change about `c` with the new radius `φ r`. -/
def radial (c : ℂ) (φ : ℝ → ℝ) (z : ℂ) : ℂ := c + (φ ‖z - c‖ / ‖z - c‖) • (z - c)

/-- The distance to the centre after a radial change. -/
theorem norm_radial {c z : ℂ} {φ : ℝ → ℝ} (hz : z ≠ c) (h : 0 ≤ φ ‖z - c‖) :
    ‖radial c φ z - c‖ = φ ‖z - c‖ := by
  have hn : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  rw [radial, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    abs_of_nonneg h, div_mul_cancel₀ _ hn.ne']

/-- A radial change does nothing where the radius stays. -/
theorem radial_eq_self {c z : ℂ} {φ : ℝ → ℝ} (hz : z ≠ c) (h : φ ‖z - c‖ = ‖z - c‖) :
    radial c φ z = z := by
  rw [radial, h, div_self (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)), one_smul, add_sub_cancel]

/-- Undoing the change of radius undoes the radial change. -/
theorem radial_radial {c z : ℂ} {φ ψ : ℝ → ℝ} (hz : z ≠ c) (h : 0 < φ ‖z - c‖)
    (hinv : ψ (φ ‖z - c‖) = ‖z - c‖) : radial c ψ (radial c φ z) = z := by
  have hn : ‖z - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hz)
  rw [radial, norm_radial hz h.le, hinv]
  have : radial c φ z - c = (φ ‖z - c‖ / ‖z - c‖) • (z - c) := by
    rw [radial, add_sub_cancel_left]
  rw [this, smul_smul, div_mul_div_comm, mul_comm, div_self (mul_ne_zero h.ne' hn), one_smul,
    add_sub_cancel]

/-- Mutually inverse radial changes between two sets give a homeomorphism. -/
theorem nonempty_homeomorph_radial {c : ℂ} {φ ψ : ℝ → ℝ} {S T : Set ℂ}
    (hφ : ContinuousOn φ ((fun z => ‖z - c‖) '' S))
    (hψ : ContinuousOn ψ ((fun z => ‖z - c‖) '' T)) (hS : c ∉ S) (hT : c ∉ T)
    (hf : ∀ z ∈ S, radial c φ z ∈ T) (hg : ∀ z ∈ T, radial c ψ z ∈ S)
    (h₁ : ∀ z ∈ S, 0 < φ ‖z - c‖ ∧ ψ (φ ‖z - c‖) = ‖z - c‖)
    (h₂ : ∀ z ∈ T, 0 < ψ ‖z - c‖ ∧ φ (ψ ‖z - c‖) = ‖z - c‖) : Nonempty (S ≃ₜ T) := by
  have hc : ∀ (φ : ℝ → ℝ) (U : Set ℂ), ContinuousOn φ ((fun z => ‖z - c‖) '' U) → c ∉ U →
      Continuous fun z : U => radial c φ z.1 := fun φ U hφ hU => by
    have hne : ∀ z : U, ‖z.1 - c‖ ≠ 0 := fun z =>
      norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hU (h ▸ z.2))
    have hn : Continuous fun z : U => ‖z.1 - c‖ := by fun_prop
    exact continuous_const.add (((hφ.comp_continuous hn fun z =>
      ⟨z.1, z.2, rfl⟩).div hn hne).smul (by fun_prop))
  exact ⟨⟨⟨fun z => ⟨_, hf z.1 z.2⟩, fun z => ⟨_, hg z.1 z.2⟩,
    fun z => Subtype.ext (radial_radial (fun h => hS (h ▸ z.2)) (h₁ _ z.2).1 (h₁ _ z.2).2),
    fun z => Subtype.ext (radial_radial (fun h => hT (h ▸ z.2)) (h₂ _ z.2).1 (h₂ _ z.2).2)⟩,
    (hc φ S hφ hS).subtype_mk _, (hc ψ T hψ hT).subtype_mk _⟩⟩

/-- The radius that opens a hole of radius `1 / 4`. -/
def openRadius (r : ℝ) : ℝ := max r (1 / 4 + r / 2)

/-- The radius that closes a hole of radius `1 / 4`. -/
def closeRadius (r : ℝ) : ℝ := min r (2 * r - 1 / 2)

/-- The two radii undo each other, and change only radii below `1 / 2`. -/
theorem radius_facts (r : ℝ) :
    (0 < r → 1 / 4 < openRadius r ∧ closeRadius (openRadius r) = r) ∧
      (1 / 4 < r → 0 < closeRadius r ∧ openRadius (closeRadius r) = r) ∧
      (1 / 2 ≤ r → openRadius r = r ∧ closeRadius r = r) ∧
      (r ≤ 1 / 2 → openRadius r ≤ 1 / 2 ∧ closeRadius r ≤ 1 / 2) := by
  rcases le_total (1 / 2) r with h | h
  · have e₁ : openRadius r = r := max_eq_left (by linarith)
    have e₂ : closeRadius r = r := min_eq_left (by linarith)
    simp only [e₁, e₂]
    exact ⟨fun _ => ⟨by linarith, trivial⟩, fun _ => ⟨by linarith, trivial⟩,
      fun _ => ⟨trivial, trivial⟩, fun h' => ⟨h', h'⟩⟩
  · have e₁ : openRadius r = 1 / 4 + r / 2 := max_eq_right (by linarith)
    have e₂ : closeRadius r = 2 * r - 1 / 2 := min_eq_right (by linarith)
    have e₃ : closeRadius (1 / 4 + r / 2) = r := by
      rw [closeRadius, min_eq_right (by linarith)]; ring
    have e₄ : openRadius (2 * r - 1 / 2) = r := by
      rw [openRadius, max_eq_right (by linarith)]; ring
    simp only [e₁, e₂, e₃, e₄]
    exact ⟨fun h' => ⟨by linarith, trivial⟩, fun h' => ⟨by linarith, trivial⟩,
      fun h' => ⟨by linarith, by linarith⟩, fun _ => ⟨by linarith, by linarith⟩⟩

/-- One hole is opened, away from the other point. -/
theorem radial_hole_away {c d z : ℂ} (hcd : ‖c - d‖ = 1) (hz : z ≠ c) (hzd : z ≠ d)
    {φ : ℝ → ℝ} (hbig : ∀ r, 1 / 2 ≤ r → φ r = r)
    (hsmall : ∀ r, r ≤ 1 / 2 → φ r ≤ 1 / 2) (h0 : 0 ≤ φ ‖z - c‖) :
    radial c φ z ≠ d ∧ (∀ s, s ≤ 1 / 2 → s < ‖z - d‖ → s ≤ 1 / 4 → s < ‖radial c φ z - d‖) := by
  rcases le_total (1 / 2) ‖z - c‖ with h | h
  · rw [radial_eq_self hz (hbig _ h)]
    exact ⟨hzd, fun _ _ hs _ => hs⟩
  · have hn := norm_radial hz h0
    have hs := hsmall _ h
    have htri : 1 / 2 ≤ ‖radial c φ z - d‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub c (radial c φ z) d
      rw [norm_sub_rev c (radial c φ z)] at h1
      linarith
    exact ⟨fun he => by rw [he, sub_self, norm_zero] at htri; linarith,
      fun s _ _ hs4 => by linarith⟩

/-- The outer radius: beyond `2` the radii are squeezed below `3`. -/
def squeeze (r : ℝ) : ℝ := 3 - (max r 2 - 1)⁻¹ + min (r - 2) 0

/-- The radii below `3` are stretched back. -/
def stretch (r : ℝ) : ℝ := 1 + (3 - max r 2)⁻¹ + min (r - 2) 0

/-- Squeezing and stretching keep radii up to `2` and are mutually inverse. -/
theorem squeeze_facts (r : ℝ) :
    (r ≤ 2 → squeeze r = r ∧ stretch r = r) ∧ (2 ≤ r → 2 ≤ squeeze r) ∧
      (2 ≤ r → r < 3 → 2 ≤ stretch r) ∧
      (0 < r → squeeze r < 3 ∧ 0 < squeeze r ∧ stretch (squeeze r) = r) ∧
      (0 < r → r < 3 → 0 < stretch r ∧ squeeze (stretch r) = r) := by
  have low : ∀ r : ℝ, r ≤ 2 → squeeze r = r ∧ stretch r = r := fun r h => by
    constructor
    · rw [squeeze, max_eq_right h, min_eq_left (by linarith)]; norm_num
    · rw [stretch, max_eq_right h, min_eq_left (by linarith)]; norm_num
  have high : ∀ r : ℝ, 2 ≤ r → squeeze r = 3 - (r - 1)⁻¹ ∧ stretch r = 1 + (3 - r)⁻¹ := fun r h =>
    ⟨by rw [squeeze, max_eq_left h, min_eq_right (by linarith), add_zero],
      by rw [stretch, max_eq_left h, min_eq_right (by linarith), add_zero]⟩
  have h₁ : ∀ r : ℝ, 2 ≤ r → 2 ≤ squeeze r ∧ squeeze r < 3 := fun r h => by
    rw [(high r h).1]
    have : 0 < (r - 1)⁻¹ := inv_pos.2 (by linarith)
    have := inv_le_one_of_one_le₀ (by linarith : 1 ≤ r - 1)
    constructor <;> linarith
  have h₂ : ∀ r : ℝ, 2 ≤ r → r < 3 → 2 ≤ stretch r := fun r h h' => by
    rw [(high r h).2]
    have := one_le_inv_iff₀.2 ⟨(by linarith : 0 < 3 - r), (by linarith : 3 - r ≤ 1)⟩
    linarith
  refine ⟨low r, fun h => (h₁ r h).1, h₂ r, fun h0 => ?_, fun h0 h3 => ?_⟩
  · rcases le_total r 2 with h | h
    · rw [(low r h).1, (low r h).2]; exact ⟨by linarith, h0, rfl⟩
    · refine ⟨(h₁ r h).2, by linarith [(h₁ r h).1], ?_⟩
      rw [(high _ (h₁ r h).1).2, (high r h).1, sub_sub_cancel, inv_inv]; ring
  · rcases le_total r 2 with h | h
    · rw [(low r h).2, (low r h).1]; exact ⟨h0, rfl⟩
    · refine ⟨by linarith [h₂ r h h3], ?_⟩
      rw [(high _ (h₂ r h h3)).1, (high r h).2, add_sub_cancel_left, inv_inv]; ring

/-- The plane without `0` and `1` is the open disc with two holes. -/
theorem nonempty_homeomorph_punctured :
    Nonempty (({0}ᶜ ∩ {1}ᶜ : Set ℂ) ≃ₜ interior (Manifold3.discWithHoles 2)) := by
  have ho : Continuous openRadius := by unfold openRadius; fun_prop
  have hcl : Continuous closeRadius := by unfold closeRadius; fun_prop
  have hI : ∀ z : ℂ, z ∈ interior (Manifold3.discWithHoles 2) ↔
      ‖z‖ < 3 ∧ 1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖ := fun z => by
    rw [Manifold3.interior_discWithHoles]
    constructor
    · rintro ⟨h, hk⟩
      exact ⟨by norm_num at h; exact h, by simpa using hk 0 two_pos, by simpa using hk 1 one_lt_two⟩
    · rintro ⟨h, h0, h1⟩
      refine ⟨by norm_num; exact h, fun k hk => ?_⟩
      interval_cases k
      · simpa using h0
      · simpa using h1
  -- open the hole at zero
  have f₁ : ∀ z : ℂ, z ≠ 0 ∧ z ≠ 1 → 1 / 4 < ‖radial 0 openRadius z‖ ∧
      radial 0 openRadius z ≠ 1 := fun z hz => by
    have hf := (radius_facts ‖z - 0‖).1 (by simpa using norm_pos_iff.2 hz.1)
    have hn := norm_radial (φ := openRadius) hz.1 (by linarith [hf.1])
    rw [sub_zero] at hn
    refine ⟨by rw [hn]; simpa using hf.1, (radial_hole_away (d := 1) (by simp) hz.1 hz.2
      (fun r h => ((radius_facts r).2.2.1 h).1) (fun r h => ((radius_facts r).2.2.2 h).1)
      (by linarith [hf.1])).1⟩
  have g₁ : ∀ z : ℂ, 1 / 4 < ‖z‖ ∧ z ≠ 1 → radial 0 closeRadius z ≠ 0 ∧
      radial 0 closeRadius z ≠ 1 := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by have h' := hz.1; rw [h] at h'; norm_num at h'
    have hf := (radius_facts ‖z - 0‖).2.1 (by simpa using hz.1)
    refine ⟨fun h => ?_, (radial_hole_away (d := 1) (by simp) hz0 hz.2
      (fun r h => ((radius_facts r).2.2.1 h).2) (fun r h => ((radius_facts r).2.2.2 h).2)
      hf.1.le).1⟩
    have hn := norm_radial (φ := closeRadius) hz0 hf.1.le
    rw [h] at hn
    simp at hn hf
    linarith [hf.1]
  obtain ⟨e₁⟩ := nonempty_homeomorph_radial (c := 0) (φ := openRadius) (ψ := closeRadius)
    (S := ({0}ᶜ ∩ {1}ᶜ : Set ℂ)) (T := {z | 1 / 4 < ‖z‖ ∧ z ≠ 1})
    ho.continuousOn hcl.continuousOn (fun h => h.1 rfl)
    (fun h => by have h' := h.1; norm_num at h') f₁ g₁
    (fun z hz => by
      have hf := (radius_facts ‖z - 0‖).1 (by simpa using norm_pos_iff.2 hz.1)
      exact ⟨by linarith [hf.1], hf.2⟩)
    (fun z hz => (radius_facts _).2.1 (by simpa using hz.1))
  -- open the hole at one
  have f₂ : ∀ z : ℂ, 1 / 4 < ‖z‖ ∧ z ≠ 1 → 1 / 4 < ‖radial 1 openRadius z‖ ∧
      1 / 4 < ‖radial 1 openRadius z - 1‖ := fun z hz => by
    have hd : z ≠ 0 := fun h => by have h' := hz.1; rw [h] at h'; norm_num at h'
    have hf := (radius_facts ‖z - 1‖).1 (norm_pos_iff.2 (sub_ne_zero.2 hz.2))
    refine ⟨?_, by rw [norm_radial hz.2 (by linarith [hf.1])]; exact hf.1⟩
    simpa using (radial_hole_away (d := 0) (by simp) hz.2 hd
      (fun r h => ((radius_facts r).2.2.1 h).1) (fun r h => ((radius_facts r).2.2.2 h).1)
      (by linarith [hf.1])).2 (1 / 4) (by norm_num) (by simpa using hz.1) le_rfl
  have g₂ : ∀ z : ℂ, 1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖ → 1 / 4 < ‖radial 1 closeRadius z‖ ∧
      radial 1 closeRadius z ≠ 1 := fun z hz => by
    have hd : z ≠ 0 := fun h => by have h' := hz.1; rw [h] at h'; norm_num at h'
    have hz1 : z ≠ 1 := fun h => by have h' := hz.2; rw [h] at h'; norm_num at h'
    have hf := (radius_facts ‖z - 1‖).2.1 hz.2
    refine ⟨by simpa using (radial_hole_away (d := 0) (by simp) hz1 hd
      (fun r h => ((radius_facts r).2.2.1 h).2) (fun r h => ((radius_facts r).2.2.2 h).2)
      hf.1.le).2 (1 / 4) (by norm_num) (by simpa using hz.1) le_rfl, fun h => ?_⟩
    have hn := norm_radial (φ := closeRadius) hz1 hf.1.le
    rw [h, sub_self, norm_zero] at hn
    linarith [hf.1]
  obtain ⟨e₂⟩ := nonempty_homeomorph_radial (c := 1) (φ := openRadius) (ψ := closeRadius)
    (S := {z | 1 / 4 < ‖z‖ ∧ z ≠ 1}) (T := {z | 1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖})
    ho.continuousOn hcl.continuousOn (fun h => h.2 rfl)
    (fun h => by have h' := h.2; norm_num at h') f₂ g₂
    (fun z hz => by
      have hf := (radius_facts ‖z - 1‖).1 (norm_pos_iff.2 (sub_ne_zero.2 hz.2))
      exact ⟨by linarith [hf.1], hf.2⟩)
    (fun z hz => (radius_facts _).2.1 hz.2)
  -- squeeze the plane into the disc of radius three
  have keep : ∀ (φ : ℝ → ℝ) (z : ℂ), (∀ r, r ≤ 2 → φ r = r) → (2 ≤ ‖z‖ → 2 ≤ φ ‖z‖) →
      1 / 4 < ‖z‖ → 1 / 4 < ‖z - 1‖ →
      1 / 4 < ‖radial 0 φ z‖ ∧ 1 / 4 < ‖radial 0 φ z - 1‖ := fun φ z hlow hhigh h0 h1 => by
    have hz : z ≠ 0 := fun h => by rw [h] at h0; norm_num at h0
    rcases le_total ‖z‖ 2 with h | h
    · rw [radial_eq_self hz (by simpa using hlow _ h)]; exact ⟨h0, h1⟩
    · have hn := norm_radial (c := 0) (φ := φ) hz
        (by simpa using le_trans zero_le_two (hhigh h))
      rw [sub_zero, sub_zero] at hn
      have h2 := hhigh h
      have h3 := norm_sub_norm_le (radial 0 φ z) 1
      rw [norm_one, hn] at h3
      exact ⟨by rw [hn]; linarith, by linarith⟩
  have hsq : Continuous squeeze := by
    unfold squeeze
    exact (continuous_const.sub ((by fun_prop : Continuous fun r : ℝ => max r 2 - 1).inv₀
      fun r => by linarith [le_max_right r 2])).add (by fun_prop)
  have hst : ContinuousOn stretch (Iio 3) := by
    unfold stretch
    exact (continuousOn_const.add
      ((by fun_prop : Continuous fun r : ℝ => 3 - max r 2).continuousOn.inv₀
      fun r hr => (sub_pos.2 (max_lt hr (by norm_num))).ne')).add (by fun_prop)
  have inDisc : ∀ z : ℂ, 1 / 4 < ‖z‖ → ‖radial 0 squeeze z‖ < 3 := fun z h => by
    have hz0 : z ≠ 0 := fun h' => by rw [h'] at h; norm_num at h
    obtain ⟨h3, hpos, -⟩ := (squeeze_facts ‖z‖).2.2.2.1 (norm_pos_iff.2 hz0)
    have hn := norm_radial (c := 0) (φ := squeeze) hz0 (by simpa using hpos.le)
    rw [sub_zero, sub_zero] at hn
    rw [hn]; exact h3
  obtain ⟨e₃⟩ := nonempty_homeomorph_radial (c := 0) (φ := squeeze) (ψ := stretch)
    (S := {z | 1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖}) (T := interior (Manifold3.discWithHoles 2))
    hsq.continuousOn
    (hst.mono (by rintro _ ⟨z, hz, rfl⟩; simpa using ((hI z).1 hz).1))
    (fun h => by have h' := h.1; norm_num at h')
    (fun h => by have h' := ((hI 0).1 h).2.1; norm_num at h')
    (fun z hz => (hI _).2 ⟨inDisc z hz.1, keep squeeze z (fun r h => ((squeeze_facts r).1 h).1)
      (squeeze_facts _).2.1 hz.1 hz.2⟩)
    (fun z hz => keep stretch z (fun r h => ((squeeze_facts r).1 h).2)
      (fun h => (squeeze_facts _).2.2.1 h ((hI z).1 hz).1) ((hI z).1 hz).2.1 ((hI z).1 hz).2.2)
    (fun z hz =>
      ((squeeze_facts _).2.2.2.1 (show 0 < ‖z - 0‖ by rw [sub_zero]; linarith [hz.1])).2)
    (fun z hz => (squeeze_facts _).2.2.2.2
      (show 0 < ‖z - 0‖ by rw [sub_zero]; linarith [((hI z).1 hz).2.1])
      (by simpa using ((hI z).1 hz).1))
  exact ⟨e₁.trans (e₂.trans e₃)⟩

/-- The plane without the two centres is the open disc with two holes. -/
theorem nonempty_homeomorph_region :
    Nonempty (region ≃ₜ interior (Manifold3.discWithHoles 2)) := by
  obtain ⟨e⟩ := nonempty_homeomorph_punctured
  let J : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
    (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.trans
      (Homeomorph.addRight (3 - 4 / 3 * Complex.I))).trans
      (Homeomorph.mulRight₀ ((1 : ℂ) / 6) (by norm_num))
  have hJ : J '' region = ({0}ᶜ ∩ {1}ᶜ : Set ℂ) := by
    show J '' ({centre false}ᶜ ∩ {centre true}ᶜ) = _
    rw [image_inter J.injective, image_compl_eq J.bijective, image_compl_eq J.bijective,
      image_singleton, image_singleton]
    congr 2 <;> ext w <;> simp [J, centre, Complex.ext_iff,
      Complex.orthonormalBasisOneI_repr_symm_apply] <;> norm_num
  exact ⟨((J.image _).trans (Homeomorph.setCongr hJ)).trans e⟩

end Skein.TwicePuncturedPlane
