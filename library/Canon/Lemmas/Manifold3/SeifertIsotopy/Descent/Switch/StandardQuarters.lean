/-
The quarters of a standard level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Quarters
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Upright
import Mathlib.Topology.Homotopy.Contractible

/-!
# The quarters of a standard level

The common boundary of two standard sides is two copies of the middle of the pants, over the
fibre coordinates `± π/2`, joined along half a fibre on each of the three circles. The signs of
`sin φ` and `im z` cut it into four quarters, each contractible: the fibre coordinate is pushed to
`± π/2` and the point of the pants to the top of the outer circle. The six points with `sin φ = 0`
on the real axis are the corners.

## Main definitions

* `Manifold3.SeifertBlocks.stdLevel`, `Manifold3.SeifertBlocks.signQuarter`
* `Manifold3.SeifertBlocks.cornerPoint`

## Main results

* `Manifold3.SeifertBlocks.exists_stdQuarters`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The sign of a boolean. -/
def boolSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> simp [boolSign]

theorem sin_boolSign_mul (b : Bool) (x : ℝ) : Real.sin (boolSign b * x) = boolSign b * Real.sin x := by
  cases b <;> simp [boolSign]

theorem cos_boolSign_mul (b : Bool) (x : ℝ) : Real.cos (boolSign b * x) = Real.cos x := by
  cases b <;> simp [boolSign]

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-- The fibre coordinates and points of the pants with the given signs. -/
def signPoints (s t : Bool) : Set (ℝ × ℂ) :=
  {p | p.2 ∈ domain ∧ 0 ≤ boolSign s * Real.sin p.1 ∧ 0 ≤ boolSign t * p.2.im}

/-- The points over the standard level: on the middle with `cos φ = 0`, and on the circle `j`
with the side of the fibre that `S` assigns to it. -/
def OnStdLevel (u : ℝ) (S : Set (Fin 3)) (p : ℝ × ℂ) : Prop :=
  p.2 ∈ middleRegion u ∧ (Real.cos p.1 = 0 ∨ (Real.cos p.1 ≤ 0 ∧ ∃ j ∉ S, collarEnd u j p.2) ∨
    (0 ≤ Real.cos p.1 ∧ ∃ j ∈ S, collarEnd u j p.2))

/-- The wall of a corner. -/
def cornerWall : Fin 6 → Fin 3 := ![0, 0, 2, 2, 1, 1]

/-- The angle of a corner on its circle. -/
def cornerAngle : Fin 6 → ℝ := ![π, 0, 0, π, 0, π]

open Classical in
/-- The fibre coordinate of a wall. -/
def wallPhase (S : Set (Fin 3)) (j : Fin 3) : ℝ :=
  if j ∈ S then 0 else π

/-- The corners over the standard level. -/
def cornerPoint (u : ℝ) (S : Set (Fin 3)) (c : Fin 6) : ℝ × ℂ :=
  (wallPhase S (cornerWall c), ring (cornerWall c) u (cornerAngle c))

theorem middleRegion_subset_domain (u : ℝ) : middleRegion u ⊆ domain := fun z ⟨h1, h2, h3⟩ => by
  have hp := (innerRadius_mem u).1
  refine ⟨mem_ball_zero_iff.2 (h1.trans_lt (outerRadius_mem u).2), ?_⟩
  rintro (rfl | rfl)
  · simp at h2
    linarith
  · simp [Sweep.hole] at h3
    linarith

theorem sin_wallPhase (S : Set (Fin 3)) (j : Fin 3) : Real.sin (wallPhase S j) = 0 := by
  unfold wallPhase
  split_ifs <;> simp

theorem wallPhase_mem (S : Set (Fin 3)) (j : Fin 3) : wallPhase S j ∈ Icc 0 π := by
  unfold wallPhase
  split_ifs <;> simp [Real.pi_pos.le]

theorem ring_im (j : Fin 3) (u χ : ℝ) :
    (ring j u χ).im = ![outerRadius u, -innerRadius u, -innerRadius u] j * Real.sin χ := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals simp [ring, Complex.exp_im]

theorem cornerPoint_im (u : ℝ) (S : Set (Fin 3)) (c : Fin 6) : (cornerPoint u S c).2.im = 0 := by
  rw [cornerPoint, ring_im]
  fin_cases c <;> simp [cornerAngle]

theorem cornerPoint_re (u : ℝ) (S : Set (Fin 3)) :
    (cornerPoint u S 0).2.re = -outerRadius u ∧ (cornerPoint u S 1).2.re = outerRadius u ∧
      (cornerPoint u S 2).2.re = 3 / 4 + innerRadius u ∧
      (cornerPoint u S 3).2.re = 3 / 4 - innerRadius u ∧
      (cornerPoint u S 4).2.re = innerRadius u ∧ (cornerPoint u S 5).2.re = -innerRadius u := by
  simp [cornerPoint, cornerWall, cornerAngle, ring]
  norm_num [sub_eq_add_neg]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The common boundary of two standard sides. -/
def stdLevel (u : ℝ) (S : Set (Fin 3)) : Set M :=
  B.stdSide u S 1 ∩ B.stdSide u Sᶜ (-1)

/-- The quarter of a set with the given signs of `sin φ` and `im z`. -/
def signQuarter (L : Set M) (s t : Bool) : Set L :=
  Subtype.val ⁻¹' (B.pants '' signPoints s t)

theorem pants_mem_stdLevel {u : ℝ} (hu : u ≤ -2) (S : Set (Fin 3)) {φ : ℝ} {z : ℂ}
    (hz : z ∈ domain) : B.pants (φ, z) ∈ B.stdLevel u S ↔ OnStdLevel u S (φ, z) :=
  B.pants_mem_level_iff hu S hz

theorem pants_add_two_pi {φ : ℝ} {z : ℂ} (hz : z ∈ domain) (k : ℤ) :
    B.pants (φ + k * (2 * π), z) = B.pants (φ, z) :=
  (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, k, by ring⟩

/-- A continuous curve over the standard level joins its ends in the quarters it stays in. -/
theorem joinedIn_signQuarter {u : ℝ} (hu : u ≤ -2) {S : Set (Fin 3)} {γ : ℝ → ℝ × ℂ}
    (hγ : Continuous γ) (hdom : ∀ r ∈ Icc (0 : ℝ) 1, (γ r).2 ∈ domain)
    (hon : ∀ r ∈ Icc (0 : ℝ) 1, OnStdLevel u S (γ r)) {P : Set (B.stdLevel u S)}
    (hP : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x : B.stdLevel u S, (x : M) = B.pants (γ r) → x ∈ P)
    {x y : B.stdLevel u S} (hx : (x : M) = B.pants (γ 0)) (hy : (y : M) = B.pants (γ 1)) :
    JoinedIn P x y := by
  let f : ℝ → B.stdLevel u S := fun r => ⟨B.pants (γ (projIcc 0 1 zero_le_one r)),
    (B.pants_mem_stdLevel hu S (hdom _ (projIcc _ _ _ r).2)).2 (hon _ (projIcc _ _ _ r).2)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun r => ?_) _
    have hc : Continuous fun r : ℝ => γ (projIcc 0 1 zero_le_one r) :=
      hγ.comp (continuous_subtype_val.comp continuous_projIcc)
    exact ContinuousAt.comp (f := fun r : ℝ => γ (projIcc 0 1 zero_le_one r)) (g := B.pants)
      (B.continuousAt_pants (hdom _ (projIcc _ _ _ r).2)) hc.continuousAt
  refine JoinedIn.ofLine hf.continuousOn (Subtype.ext ?_) (Subtype.ext ?_) ?_
  · simp [f, hx]
  · simp [f, hy]
  · rintro _ ⟨r, -, rfl⟩
    exact hP _ (projIcc _ _ _ r).2 _ rfl

variable [T2Space M]

/-- The top or the bottom of the outer circle over a real part. -/
def arcPoint (u : ℝ) (t : Bool) (x : ℝ) : ℂ :=
  ⟨x, boolSign t * √(outerRadius u ^ 2 - x ^ 2)⟩

theorem middle_lift {u : ℝ} (hu : u ≤ -2) {t : Bool} {z : ℂ} (hz : z ∈ middleRegion u)
    (ht : 0 ≤ boolSign t * z.im) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (⟨z.re, (1 - r) * z.im + r * (boolSign t * √(outerRadius u ^ 2 - z.re ^ 2))⟩ : ℂ) ∈
        middleRegion u ∧
      0 ≤ boolSign t * ((1 - r) * z.im + r * (boolSign t * √(outerRadius u ^ 2 - z.re ^ 2))) ∧
      arcPoint u t ((1 - r) * z.re) ∈ middleRegion u := by
  obtain ⟨hR, hr1, hr2⟩ := hz
  obtain ⟨hin, hout⟩ := radii_of_le hu
  set R := outerRadius u
  have hR2 : z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg z) hR
    rw [← sq, ← sq, Complex.sq_norm, Complex.normSq_apply] at this
    linarith
  set w := √(R ^ 2 - z.re ^ 2) with hw
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = R ^ 2 - z.re ^ 2 := Real.sq_sqrt (by nlinarith)
  have hyw : boolSign t * z.im ≤ w := by
    refine (abs_le.1 (abs_le_of_sq_le_sq ?_ hw0)).2
    rw [mul_pow, sq (boolSign t), boolSign_mul_self, one_mul, hw2]
    linarith
  set y := (1 - r) * z.im + r * (boolSign t * w) with hy
  have hty : boolSign t * y = (1 - r) * (boolSign t * z.im) + r * w := by
    linear_combination (r * w) * boolSign_mul_self t
  have hy1 : boolSign t * z.im ≤ boolSign t * y := by
    rw [hty]; nlinarith [mul_le_mul_of_nonneg_left hyw hr.1]
  have hy2 : boolSign t * y ≤ w := by
    rw [hty]; nlinarith [mul_le_mul_of_nonneg_left hyw (sub_nonneg.2 hr.2)]
  have hsq : z.im ^ 2 ≤ y ^ 2 ∧ y ^ 2 ≤ w ^ 2 := by
    have e : ∀ v : ℝ, (boolSign t * v) ^ 2 = v ^ 2 := fun v => by
      rw [mul_pow, sq (boolSign t), boolSign_mul_self, one_mul]
    rw [← e z.im, ← e y]
    exact ⟨pow_le_pow_left₀ ht hy1 2, pow_le_pow_left₀ (ht.trans hy1) hy2 2⟩
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := fun a b => by
    rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
  have hh : ‖z - Sweep.hole‖ = √((z.re - 3 / 4) ^ 2 + z.im ^ 2) := by
    rw [← hn]; congr 1; apply Complex.ext <;> simp [Sweep.hole]
  have hz0 : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := hn _ _
  have hshift : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ) - Sweep.hole‖ = √((a - 3 / 4) ^ 2 + b ^ 2) := fun a b => by
    rw [← hn]; congr 1; apply Complex.ext <;> simp [Sweep.hole]
  refine ⟨⟨?_, ?_, ?_⟩, ht.trans hy1, ?_⟩
  · rw [hn, Real.sqrt_le_left (by linarith)]
    linarith [hsq.2]
  · rw [hn]
    exact (hr1.trans hz0.le).trans (Real.sqrt_le_sqrt (by linarith [hsq.1]))
  · rw [hshift]
    exact (hr2.trans hh.le).trans (Real.sqrt_le_sqrt (by linarith [hsq.1]))
  set x := (1 - r) * z.re
  have hx : x ^ 2 ≤ R ^ 2 := by
    have : x ^ 2 = (1 - r) ^ 2 * z.re ^ 2 := by ring
    nlinarith [pow_le_one₀ (n := 2) (sub_nonneg.2 hr.2) (by linarith [hr.1]), sq_nonneg z.re]
  have hone : ‖arcPoint u t x‖ = R := by
    rw [arcPoint, hn, mul_pow (boolSign t), sq (boolSign t), boolSign_mul_self, one_mul,
      Real.sq_sqrt (by linarith), show x ^ 2 + (R ^ 2 - x ^ 2) = R ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have := norm_sub_norm_le (arcPoint u t x) Sweep.hole
  rw [Sweep.norm_hole] at this
  exact ⟨hone.le, by linarith, by linarith⟩

/-- The model of a quarter of a standard level. -/
def quarterModel (u : ℝ) (S : Set (Fin 3)) (s t : Bool) : Set (ℝ × ℂ) :=
  {p | boolSign s * p.1 ∈ Icc 0 π ∧ 0 ≤ boolSign t * p.2.im ∧ p.2 ∈ domain ∧ OnStdLevel u S p}

omit [T2Space M] in
theorem isCompact_quarterModel (u : ℝ) (S : Set (Fin 3)) (s t : Bool) :
    IsCompact (quarterModel u S s t) := by
  have e : quarterModel u S s t = {p : ℝ × ℂ | boolSign s * p.1 ∈ Icc 0 π ∧
      0 ≤ boolSign t * p.2.im ∧ OnStdLevel u S p} := by
    ext p
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2.1, middleRegion_subset_domain u h.2.2.1, h.2.2⟩⟩
  rw [e]
  refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := -π) (b := π)).prod
    (isCompact_closedBall (0 : ℂ) (outerRadius u))) ?_ fun p h => ⟨?_, ?_⟩
  · have hc : ∀ j, IsClosed {p : ℝ × ℂ | collarEnd u j p.2} := fun j => by
      obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      · exact isClosed_le (f := fun _ : ℝ × ℂ => outerRadius u) continuous_const (by fun_prop)
      · exact isClosed_le (g := fun _ : ℝ × ℂ => innerRadius u) (by fun_prop) continuous_const
      · exact isClosed_le (g := fun _ : ℝ × ℂ => innerRadius u) (by fun_prop) continuous_const
    have hm : IsClosed {p : ℝ × ℂ | p.2 ∈ middleRegion u} :=
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_const
          (continuous_norm.comp (continuous_sub_right Sweep.hole))))).preimage continuous_snd
    have h1 : ∀ T : Set (Fin 3), IsClosed {p : ℝ × ℂ | ∃ j ∈ T, collarEnd u j p.2} := fun T => by
      have : {p : ℝ × ℂ | ∃ j ∈ T, collarEnd u j p.2} =
          ⋃ j ∈ T, {p : ℝ × ℂ | collarEnd u j p.2} := by ext; simp
      rw [this]
      exact T.toFinite.isClosed_biUnion fun j _ => hc j
    have hcos : Continuous fun p : ℝ × ℂ => Real.cos p.1 := by fun_prop
    refine (isClosed_Icc.preimage (continuous_const.mul continuous_fst)).inter
      ((isClosed_le continuous_const (continuous_const.mul
        (Complex.continuous_im.comp continuous_snd))).inter (hm.inter ?_))
    exact (isClosed_eq hcos continuous_const).union
      (((isClosed_le hcos continuous_const).inter (h1 Sᶜ)).union
        ((isClosed_le continuous_const hcos).inter (h1 S)))
  · obtain ⟨h0, h1⟩ := h.1
    cases s <;> simp [boolSign] at h0 h1 <;> constructor <;> linarith [Real.pi_pos]
  · simpa using h.2.2.1.1

omit [T2Space M] in
theorem contractibleSpace_quarterModel {u : ℝ} (hu : u ≤ -2) (S : Set (Fin 3)) (s t : Bool) :
    ContractibleSpace (quarterModel u S s t) := by
  set K := quarterModel u S s t
  have step : ∀ G : ℝ × (ℝ × ℂ) → ℝ × ℂ, Continuous G →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, G (r, p) ∈ K) →
      ∀ f₀ f₁ : C(K, K), (∀ p : K, (f₀ p : ℝ × ℂ) = G (0, p)) →
        (∀ p : K, (f₁ p : ℝ × ℂ) = G (1, p)) → f₀.Homotopic f₁ := fun G hG hK f₀ f₁ h0 h1 =>
    ⟨{ toFun := fun x => ⟨G ((x.1 : ℝ), (x.2 : ℝ × ℂ)), hK _ x.1.2 _ x.2.2⟩
       continuous_toFun := Continuous.subtype_mk (hG.comp
         (f := fun x : I × K => ((x.1 : ℝ), (x.2 : ℝ × ℂ))) (by fun_prop)) _
       map_zero_left := fun p => Subtype.ext (h0 p).symm
       map_one_left := fun p => Subtype.ext (h1 p).symm }⟩
  have hπ := Real.pi_pos
  have hfix : ∀ r ∈ Icc (0 : ℝ) 1, ∀ p ∈ K,
      ((1 - r) * p.1 + r * (boolSign s * (π / 2)), p.2) ∈ K := by
    rintro r ⟨r0, r1⟩ ⟨φ, z⟩ ⟨⟨h0, h1⟩, ht, hd, hm, hor⟩
    set ψ := boolSign s * φ with hψ
    have e : boolSign s * ((1 - r) * φ + r * (boolSign s * (π / 2))) =
        (1 - r) * ψ + r * (π / 2) := by
      rw [hψ]; linear_combination (r * (π / 2)) * boolSign_mul_self s
    have hc : ∀ x, Real.cos x = Real.cos (boolSign s * x) := fun x =>
      (cos_boolSign_mul s x).symm
    simp only at h0 h1 ht hd hm hor ⊢
    refine ⟨by rw [e]; constructor <;> nlinarith, ht, hd, hm, ?_⟩
    dsimp only
    rw [hc, e]
    rw [hc] at hor
    rcases le_total ψ (π / 2) with hle | hle
    · have hnn : 0 ≤ Real.cos ψ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hle⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · left
        rw [heq, show (1 - r) * (π / 2) + r * (π / 2) = π / 2 by ring, Real.cos_pi_div_two]
      · have hpos : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
        rcases hor with h | h | h
        · linarith
        · linarith [h.1]
        · exact Or.inr (Or.inr ⟨Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩, h.2⟩)
    · rcases eq_or_lt_of_le hle with heq | hlt
      · left
        rw [← heq, show (1 - r) * (π / 2) + r * (π / 2) = π / 2 by ring, Real.cos_pi_div_two]
      · have hneg : Real.cos ψ < 0 :=
          Real.cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith)
        rcases hor with h | h | h
        · linarith
        · exact Or.inr (Or.inl ⟨Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith)
            (by nlinarith), h.2⟩)
        · linarith [h.1]
  have hplane : ∀ (r : ℝ), r ∈ Icc (0 : ℝ) 1 → ∀ p ∈ K,
      ((boolSign s * (π / 2), (⟨p.2.re, (1 - r) * p.2.im +
        r * (boolSign t * √(outerRadius u ^ 2 - p.2.re ^ 2))⟩ : ℂ)) : ℝ × ℂ) ∈ K ∧
      ((boolSign s * (π / 2), arcPoint u t ((1 - r) * p.2.re)) : ℝ × ℂ) ∈ K := by
    rintro r hr ⟨φ, z⟩ ⟨-, ht, -, hm, -⟩
    obtain ⟨h1, h2, h3⟩ := middle_lift hu hm ht hr
    have hs : boolSign s * (boolSign s * (π / 2)) = π / 2 := by
      rw [← mul_assoc, boolSign_mul_self, one_mul]
    have hd := middleRegion_subset_domain u
    have hcos : Real.cos (boolSign s * (π / 2)) = 0 := by
      rw [cos_boolSign_mul, Real.cos_pi_div_two]
    exact ⟨⟨by rw [hs]; constructor <;> linarith, h2, hd h1, h1, Or.inl hcos⟩,
      by rw [hs]; constructor <;> linarith, by
        simp only [arcPoint, ← mul_assoc, boolSign_mul_self, one_mul]
        positivity, hd h3, h3, Or.inl hcos⟩
  let f₁ : C(K, K) := ⟨fun p => ⟨_, hfix 1 ⟨zero_le_one, le_rfl⟩ p p.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  let f₂ : C(K, K) := ⟨fun p => ⟨_, (hplane 1 ⟨zero_le_one, le_rfl⟩ p p.2).1⟩,
    Continuous.subtype_mk (continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : K => ((p : ℝ × ℂ).2.re, (1 - 1) * (p : ℝ × ℂ).2.im +
        1 * (boolSign t * √(outerRadius u ^ 2 - (p : ℝ × ℂ).2.re ^ 2)))) (by fun_prop))) _⟩
  have hpt : ((boolSign s * (π / 2), arcPoint u t 0) : ℝ × ℂ) ∈ K := by
    obtain ⟨hin, hout⟩ := radii_of_le hu
    have hn : ‖arcPoint u t 0‖ = outerRadius u := by
      rw [arcPoint, Complex.norm_def, Complex.normSq_mk, zero_mul, zero_add,
        mul_mul_mul_comm, boolSign_mul_self, one_mul,
        Real.mul_self_sqrt (by nlinarith), show outerRadius u ^ 2 - 0 ^ 2 = outerRadius u ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
    have h := norm_sub_norm_le (arcPoint u t 0) Sweep.hole
    rw [Sweep.norm_hole] at h
    have hm : arcPoint u t 0 ∈ middleRegion u := ⟨hn.le, by linarith, by linarith⟩
    refine ⟨by rw [← mul_assoc, boolSign_mul_self, one_mul]; constructor <;> linarith, ?_,
      middleRegion_subset_domain u hm, hm, Or.inl (by rw [cos_boolSign_mul, Real.cos_pi_div_two])⟩
    simp only [arcPoint, ← mul_assoc, boolSign_mul_self, one_mul]
    positivity
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨_, hpt⟩, ?_⟩
  refine (step (fun x => ((1 - x.1) * x.2.1 + x.1 * (boolSign s * (π / 2)), x.2.2)) (by fun_prop)
    hfix (.id K) f₁ (fun p => by simp) fun p => rfl).trans ?_
  refine (step (fun x => (boolSign s * (π / 2), (⟨x.2.2.re, (1 - x.1) * x.2.2.im +
      x.1 * (boolSign t * √(outerRadius u ^ 2 - x.2.2.re ^ 2))⟩ : ℂ)))
    (continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun x : ℝ × (ℝ × ℂ) => (x.2.2.re, (1 - x.1) * x.2.2.im +
        x.1 * (boolSign t * √(outerRadius u ^ 2 - x.2.2.re ^ 2)))) (by fun_prop)))
    (fun r hr p hp => (hplane r hr p hp).1) f₁ f₂
    (fun p => by simp [f₁]) fun p => rfl).trans ?_
  refine step (fun x => (boolSign s * (π / 2), arcPoint u t ((1 - x.1) * x.2.2.re)))
    (continuous_const.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun x : ℝ × (ℝ × ℂ) => ((1 - x.1) * x.2.2.re,
        boolSign t * √(outerRadius u ^ 2 - ((1 - x.1) * x.2.2.re) ^ 2))) (by fun_prop)))
    (fun r hr p hp => (hplane r hr p hp).2) f₂ (.const K _) (fun p => ?_) fun p => ?_
  · simp [f₂, arcPoint]
  · simp

variable {u : ℝ} (hu : u ≤ -2) (S : Set (Fin 3))
include hu

omit [T2Space M] in
theorem onStdLevel_cornerPoint (c : Fin 6) :
    (cornerPoint u S c).2 ∈ domain ∧ OnStdLevel u S (cornerPoint u S c) := by
  refine ⟨ring_mem_domain _ _ _, (ring_mem_middleRegion_iff hu hu _ _).2 le_rfl, Or.inr ?_⟩
  have hc := (collarEnd_ring_iff hu hu (cornerWall c) (cornerWall c) (cornerAngle c)).2 ⟨rfl, le_rfl⟩
  by_cases h : cornerWall c ∈ S
  · exact Or.inr ⟨by simp [cornerPoint, wallPhase, h], _, h, hc⟩
  · exact Or.inl ⟨by simp [cornerPoint, wallPhase, h], _, h, hc⟩

/-- **The quarters of a standard level.** -/
theorem exists_stdQuarters :
    ∃ Q : Quarters (B.stdLevel u S), (∀ s t, Q.quarter s t = B.signQuarter (B.stdLevel u S) s t) ∧
      ∀ c, (Q.corner c : M) = B.pants (cornerPoint u S c) := by
  have hπ := Real.pi_pos
  let v : Fin 6 → B.stdLevel u S := fun c => ⟨B.pants (cornerPoint u S c),
    (B.pants_mem_stdLevel hu S (onStdLevel_cornerPoint hu S c).1).2
      (onStdLevel_cornerPoint hu S c).2⟩
  have hmem : ∀ s t c, v c ∈ B.signQuarter (B.stdLevel u S) s t := fun s t c =>
    ⟨_, ⟨(onStdLevel_cornerPoint hu S c).1, by simp [cornerPoint, sin_wallPhase],
      by simp [cornerPoint_im]⟩, rfl⟩
  have hsimp : ∀ s t, IsSimplyConnected (B.signQuarter (B.stdLevel u S) s t) := by
    intro s t
    have := isCompact_iff_compactSpace.1 (isCompact_quarterModel u S s t)
    have := contractibleSpace_quarterModel hu S s t
    let f : quarterModel u S s t → B.stdLevel u S := fun p =>
      ⟨B.pants p, (B.pants_mem_stdLevel hu S p.2.2.2.1).2 p.2.2.2.2⟩
    have hf : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p =>
      (B.continuousAt_pants p.2.2.2.1).comp continuous_subtype_val.continuousAt) _
    have hinj : Injective f := by
      rintro ⟨⟨φ, z⟩, hp⟩ ⟨⟨φ', z'⟩, hp'⟩ h
      obtain ⟨hz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hp.2.2.1 hp'.2.2.1).1 (congrArg Subtype.val h)
      obtain ⟨a0, a1⟩ := hp.1
      obtain ⟨b0, b1⟩ := hp'.1
      have hk0 : k = 0 := by
        have : |(k : ℝ) * (2 * π)| ≤ π := by
          rw [← hk, ← one_mul |φ - φ'|, ← abs_boolSign s, ← abs_mul, mul_sub]
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at this
        have : |(k : ℝ)| < 1 := by nlinarith [abs_nonneg (k : ℝ)]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      simp only [Subtype.mk.injEq, Prod.mk.injEq]
      exact ⟨hk, hz⟩
    have hr : range f = B.signQuarter (B.stdLevel u S) s t := by
      ext x
      constructor
      · rintro ⟨⟨⟨φ, z⟩, h⟩, rfl⟩
        refine ⟨(φ, z), ⟨h.2.2.1, ?_, h.2.1⟩, rfl⟩
        rw [← sin_boolSign_mul]
        exact Real.sin_nonneg_of_mem_Icc h.1
      · rintro ⟨⟨φ, z⟩, ⟨hz, hs, ht⟩, hx⟩
        simp only at hz hs ht
        obtain ⟨k, hk⟩ : ∃ k : ℤ, boolSign s * (φ + k * (2 * π)) ∈ Icc 0 π := by
          set ψ := boolSign s * φ
          set n := ⌊ψ / (2 * π)⌋
          have h0 := Int.floor_le (ψ / (2 * π))
          have h1 := Int.lt_floor_add_one (ψ / (2 * π))
          rw [le_div_iff₀ Real.two_pi_pos] at h0
          rw [div_lt_iff₀ Real.two_pi_pos] at h1
          have hle : ψ - n * (2 * π) ≤ π := by
            by_contra hgt
            have := Real.sin_neg_of_neg_of_neg_pi_lt (x := ψ - n * (2 * π) - 2 * π)
              (by linarith) (by linarith [not_le.1 hgt])
            rw [Real.sin_sub_two_pi, Real.sin_sub_int_mul_two_pi, sin_boolSign_mul] at this
            linarith
          refine ⟨if s then -n else n, ?_⟩
          have : boolSign s * (φ + ((if s then -n else n : ℤ) : ℝ) * (2 * π)) =
              ψ - n * (2 * π) := by
            simp only [ψ, boolSign]
            cases s <;> simp <;> ring
          rw [this]
          exact ⟨by linarith, hle⟩
        have hp : B.pants (φ + k * (2 * π), z) = B.pants (φ, z) := B.pants_add_two_pi hz k
        refine ⟨⟨(φ + k * (2 * π), z), hk, ht, hz, (B.pants_mem_stdLevel hu S hz).1 ?_⟩,
          Subtype.ext (hp.trans hx)⟩
        rw [hp, hx]
        exact x.2
    rw [← hr]
    exact ((hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.toHomotopyEquiv
      |>.simplyConnectedSpace_iff).1 inferInstance
  have hsegd : ∀ z ∈ middleRegion u, z ∈ domain := fun z h => middleRegion_subset_domain u h
  refine ⟨⟨B.signQuarter (B.stdLevel u S), v, hsimp, hmem, fun s k => ?_, fun t k => ?_⟩,
    fun _ _ => rfl, fun _ => rfl⟩
  · -- along a seam: up the wall, across the interval, down the wall
    set a := seamStart k with ha
    set b := seamEnd k with hb
    let x : Fin 6 → ℝ := fun c => (cornerPoint u S c).2.re
    have hx : ∀ c, (cornerPoint u S c).2 = (x c : ℂ) := fun c =>
      Complex.ext rfl (by simp [cornerPoint_im])
    let γ : Fin 6 → ℝ → ℝ × ℂ := fun c r => (boolSign s *
      ((1 - r) * wallPhase S (cornerWall c) + r * (π / 2)), (x c : ℂ))
    let δ : ℝ → ℝ × ℂ := fun r => (boolSign s * (π / 2), (((1 - r) * x a + r * x b : ℝ) : ℂ))
    have hδm : ∀ r ∈ Icc (0 : ℝ) 1, ((((1 - r) * x a + r * x b : ℝ) : ℂ)) ∈ middleRegion u := by
      intro r hr
      obtain ⟨hin, hout⟩ := radii_of_le hu
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := cornerPoint_re u S
      have hR := (outerRadius_mem u)
      have h3 := (innerRadius_mem u).1
      have key : ∀ y : ℝ, |y| ≤ outerRadius u → innerRadius u ≤ |y| →
          innerRadius u ≤ |y - 3 / 4| → ((y : ℝ) : ℂ) ∈ middleRegion u := fun y h1 h2 h3 =>
        ⟨by simpa, by simpa, by
          rw [Sweep.hole, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact h3⟩
      fin_cases k <;> simp only [a, b, seamStart, seamEnd, x, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, e0, e1, e2, e3, e4, e5]
      · refine key _ ?_ ?_ ?_
        · rw [abs_of_nonneg (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
        · rw [abs_of_nonneg (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
        · rw [abs_of_nonneg (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
      · refine key _ ?_ ?_ ?_
        · rw [abs_of_nonneg (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
        · rw [abs_of_nonneg (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
        · rw [abs_of_nonpos (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
      · refine key _ ?_ ?_ ?_
        · rw [abs_of_nonpos (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
        · rw [abs_of_nonpos (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
        · rw [abs_of_nonpos (by nlinarith [hr.1, hr.2])]; nlinarith [hr.1, hr.2]
    have hδon : ∀ r ∈ Icc (0 : ℝ) 1, OnStdLevel u S (δ r) := fun r hr =>
      ⟨hδm r hr, Or.inl (by simp [δ, cos_boolSign_mul])⟩
    have hγon : ∀ c, ∀ r ∈ Icc (0 : ℝ) 1, OnStdLevel u S (γ c r) := by
      intro c r hr
      obtain ⟨hm, hor⟩ := (onStdLevel_cornerPoint hu S c).2
      refine ⟨?_, Or.inr ?_⟩
      · show ((x c : ℝ) : ℂ) ∈ middleRegion u
        rw [← hx]
        exact hm
      have hcol : collarEnd u (cornerWall c) ((x c : ℝ) : ℂ) := by
        rw [← hx]
        exact (collarEnd_ring_iff hu hu _ _ _).2 ⟨rfl, le_rfl⟩
      simp only [γ, cos_boolSign_mul, wallPhase]
      by_cases hS : cornerWall c ∈ S
      · refine Or.inr ⟨?_, _, hS, hcol⟩
        simp only [if_pos hS, mul_zero, zero_add]
        exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      · refine Or.inl ⟨?_, _, hS, hcol⟩
        simp only [if_neg hS]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [hr.2]) (by nlinarith [hr.1])
    have hP : ∀ p : ℝ × ℂ, p.2 ∈ domain → 0 ≤ boolSign s * Real.sin p.1 → p.2.im = 0 →
        ∀ y : B.stdLevel u S, (y : M) = B.pants p → y ∈ B.signQuarter (B.stdLevel u S) s true ∩
          B.signQuarter (B.stdLevel u S) s false := fun p hp h1 h2 y hy =>
      ⟨⟨p, ⟨hp, h1, by simp [h2]⟩, hy.symm⟩, ⟨p, ⟨hp, h1, by simp [h2]⟩, hy.symm⟩⟩
    have hsgn : ∀ ψ ∈ Icc (0 : ℝ) π, 0 ≤ boolSign s * Real.sin (boolSign s * ψ) := fun ψ hψ => by
      rw [sin_boolSign_mul, ← mul_assoc, boolSign_mul_self, one_mul]
      exact Real.sin_nonneg_of_mem_Icc hψ
    have hleg : ∀ c (y : B.stdLevel u S), (y : M) = B.pants (γ c 1) →
        JoinedIn (B.signQuarter (B.stdLevel u S) s true ∩ B.signQuarter (B.stdLevel u S) s false)
          (v c) y := by
      intro c y hy
      have hdc : ((x c : ℝ) : ℂ) ∈ domain := hx c ▸ (onStdLevel_cornerPoint hu S c).1
      refine B.joinedIn_signQuarter hu (γ := γ c) (by fun_prop) (fun r _ => hdc) (hγon c)
        (fun r hr => hP _ hdc (hsgn _ ?_) (by simp [γ])) ?_ hy
      · obtain ⟨w0, w1⟩ := wallPhase_mem S (cornerWall c)
        constructor <;> nlinarith [hr.1, hr.2]
      · show B.pants (cornerPoint u S c) = _
        simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
        rw [show cornerPoint u S c = (wallPhase S (cornerWall c), ((x c : ℝ) : ℂ)) from
          Prod.ext rfl (hx c)]
        have hz : ((x c : ℝ) : ℂ) ∈ domain := hdc
        cases s
        · by_cases hS : cornerWall c ∈ S
          · simp [wallPhase, hS, boolSign]
          · refine (B.pants_eq_iff _ _ _ _ hz hz).2 ⟨rfl, 1, ?_⟩
            simp [wallPhase, hS, boolSign]
            ring
        · simp [boolSign]
    have hend : ∀ c, (B.pants (γ c 1)) ∈ B.stdLevel u S := fun c =>
      (B.pants_mem_stdLevel hu S (hsegd _ (hγon c 1 ⟨zero_le_one, le_rfl⟩).1)).2
        (hγon c 1 ⟨zero_le_one, le_rfl⟩)
    refine (hleg a ⟨_, hend a⟩ rfl).trans (JoinedIn.trans ?_ (hleg b ⟨_, hend b⟩ rfl).symm)
    refine B.joinedIn_signQuarter hu (γ := δ) (by fun_prop) (fun r hr => hsegd _ (hδm r hr)) hδon
      (fun r hr => hP _ (hsegd _ (hδm r hr)) (hsgn _ ⟨by linarith, by linarith⟩) (by simp [δ]))
      ?_ ?_ <;> simp [γ, δ]
  · -- along a wall
    set j := cornerWall (wallStart k)
    have hj : cornerWall (wallEnd k) = j := by fin_cases k <;> rfl
    let ρ : ℝ := boolSign t * if j = 0 then 1 else -1
    have hsg : ρ = 1 ∨ ρ = -1 := by
      simp only [ρ, boolSign]
      split_ifs <;> simp
    let χ₀ := cornerAngle (wallStart k)
    let γ : ℝ → ℝ × ℂ := fun r =>
      (wallPhase S j, ring j u (ρ * ((1 - r) * χ₀ + r * (π - χ₀))))
    have hring : ∀ c, cornerWall c = j →
        ring j u (ρ * cornerAngle c) = (cornerPoint u S c).2 := by
      intro c hc
      rw [cornerPoint, hc]
      rcases hsg with h | h <;> rw [h]
      · rw [one_mul]
      · obtain hA | hA : cornerAngle c = 0 ∨ cornerAngle c = π := by
          fin_cases c <;> simp [cornerAngle]
        · rw [hA, mul_zero]
        · rw [hA, show (-1 : ℝ) * π = π + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring,
            ring_add_int]
    have hχ : cornerAngle (wallEnd k) = π - χ₀ ∧ χ₀ ∈ Icc 0 π := by
      fin_cases k <;> simp [χ₀, cornerAngle, wallStart, wallEnd, Real.pi_pos.le]
    have hon : ∀ r, OnStdLevel u S (γ r) := fun r => by
      refine ⟨(ring_mem_middleRegion_iff hu hu _ _).2 le_rfl, Or.inr ?_⟩
      have hc := (collarEnd_ring_iff hu hu j j (ρ * ((1 - r) * χ₀ + r * (π - χ₀)))).2 ⟨rfl, le_rfl⟩
      by_cases h : j ∈ S
      · exact Or.inr ⟨by simp [γ, wallPhase, h], _, h, hc⟩
      · exact Or.inl ⟨by simp [γ, wallPhase, h], _, h, hc⟩
    refine B.joinedIn_signQuarter hu (γ := γ) ?_ (fun r _ => ring_mem_domain _ _ _)
      (fun r _ => hon r) ?_ ?_ ?_
    · exact continuous_const.prodMk ((contDiff_ring j).continuous.comp
        (f := fun r : ℝ => (u, ρ * ((1 - r) * χ₀ + r * (π - χ₀)))) (by fun_prop))
    · intro r hr y hy
      have him : 0 ≤ boolSign t * (γ r).2.im := by
        have hs : 0 ≤ Real.sin ((1 - r) * χ₀ + r * (π - χ₀)) :=
          Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [hr.1, hr.2, hχ.2.1, hχ.2.2],
            by nlinarith [hr.1, hr.2, hχ.2.1, hχ.2.2]⟩
        have e : Real.sin (ρ * ((1 - r) * χ₀ + r * (π - χ₀))) =
            ρ * Real.sin ((1 - r) * χ₀ + r * (π - χ₀)) := by
          rcases hsg with h | h <;> simp only [h, one_mul, neg_mul, Real.sin_neg]
        simp only [γ, ring_im, e]
        obtain ⟨hri, -⟩ := innerRadius_mem u
        have hR : 0 ≤ outerRadius u := by linarith [(outerRadius_mem u).1]
        have hb : (0 : ℝ) ≤ boolSign t * ((![outerRadius u, -innerRadius u, -innerRadius u] j) *
            ρ) := by
          simp only [ρ]
          rw [show ∀ a b : ℝ, boolSign t * (a * (boolSign t * b)) = (boolSign t * boolSign t) *
            (a * b) from fun a b => by ring, boolSign_mul_self, one_mul]
          obtain h | h | h : j = 0 ∨ j = 1 ∨ j = 2 := by
            generalize j = j'
            fin_cases j' <;> simp
          all_goals simp [h]
          all_goals linarith
        nlinarith [mul_nonneg hb hs]
      exact ⟨⟨γ r, ⟨ring_mem_domain _ _ _, by simp [γ, sin_wallPhase], him⟩, hy.symm⟩,
        ⟨γ r, ⟨ring_mem_domain _ _ _, by simp [γ, sin_wallPhase], him⟩, hy.symm⟩⟩
    · show B.pants (cornerPoint u S _) = _
      simp only [γ, sub_zero, one_mul, zero_mul, add_zero, χ₀]
      rw [hring _ rfl]
      rfl
    · show B.pants (cornerPoint u S _) = _
      simp only [γ, sub_self, zero_mul, one_mul, zero_add]
      rw [← hχ.1, hring _ hj, cornerPoint, hj]

end Manifold3.SeifertBlocks

end
