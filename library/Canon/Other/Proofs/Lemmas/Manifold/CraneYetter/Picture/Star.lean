import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The star of a block

A star is a ball: the box of a block with its five fingers pulled up to just short of the height
`24`. The ball of radius `5000/5001` already holds the box and the middle of each finger, and the
outside of that ball is the domain of the chart of the outside of a star.

## Main definitions

* `Canon.CraneYetter.starInner`, `Canon.CraneYetter.starOuter`: the bounds on a star;
* `Canon.CraneYetter.fingerShare`, `Canon.CraneYetter.starLift`: the pull on the fingers.

## Main results

* `Canon.CraneYetter.exists_starModel`: the ball between the bounds;
* `Canon.CraneYetter.exists_sphereHomeomorph`, `Canon.CraneYetter.exists_outerChart`: the sphere
  outside the image of a ball as a chart.
-/

open Set Metric Topology Filter

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- What every star holds well inside: the box of its block and the middles of the fingers. -/
def starInner : Set E :=
  {x | x 0 ∈ Icc (-6) 70 ∧ x 1 ∈ Icc (-20) (2251 / 100) ∧ |x 2| ≤ 20} ∪
    {x | ∃ k : Fin 5, |x 0 - 16 * (k : ℕ)| ≤ 7 / 100 ∧ |x 2| ≤ 7 / 100 ∧
      x 1 ∈ Icc 21 (2397 / 100)}

/-- What holds every star. -/
def starOuter : Set E :=
  {x | x 0 ∈ Icc (-7) 71 ∧ x 1 ∈ Icc (-21) (2252 / 100) ∧ |x 2| ≤ 21} ∪
    {x | ∃ k : Fin 5, |x 0 - 16 * (k : ℕ)| ≤ 9 / 100 ∧ |x 2| ≤ 9 / 100 ∧
      x 1 ∈ Icc 21 (959 / 40)}

/-- The share of one finger at a place: all near its middle, none off it. -/
def oneFingerShare (k : Fin 5) (x z : ℝ) : ℝ :=
  max 0 (min 1 ((9 / 100 - max |x - 16 * (k : ℕ)| |z|) * 50))

/-- The share of all fingers at a place. -/
def fingerShare (x z : ℝ) : ℝ := ∑ k, oneFingerShare k x z

/-- The pull of the fingers upwards. -/
def starLift (p : E) : E :=
  !₂[p 0, p 1 + 73 / 50 * fingerShare (p 0) (p 2) * max 0 (min 1 (p 1 - 21)), p 2]

theorem oneFingerShare_eq_zero {k : Fin 5} {x z : ℝ}
    (h : 9 / 100 ≤ |x - 16 * (k : ℕ)| ∨ 9 / 100 ≤ |z|) : oneFingerShare k x z = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonpos_of_nonneg
    (by rcases h with h | h <;>
      linarith [le_max_left |x - 16 * (k : ℕ)| |z|, le_max_right |x - 16 * (k : ℕ)| |z|])
    (by norm_num)))

theorem fingerShare_eq_zero {x z : ℝ}
    (h : ∀ k : Fin 5, 9 / 100 ≤ |x - 16 * (k : ℕ)| ∨ 9 / 100 ≤ |z|) : fingerShare x z = 0 :=
  Finset.sum_eq_zero fun k _ => oneFingerShare_eq_zero (h k)

theorem fingerShare_eq {k : Fin 5} {x z : ℝ} (h : |x - 16 * (k : ℕ)| ≤ 9 / 100) :
    fingerShare x z = oneFingerShare k x z := by
  refine Finset.sum_eq_single k (fun l _ hl => oneFingerShare_eq_zero (.inl ?_)) (by simp)
  obtain ⟨a, b⟩ := abs_le.1 h
  rw [le_abs]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with c | c
  · have : (l : ℕ) + 1 ≤ (k : ℕ) := c
    have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast this
    exact .inl (by linarith)
  · have : (k : ℕ) + 1 ≤ (l : ℕ) := c
    have : ((k : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast this
    exact .inr (by linarith)

theorem fingerShare_mem (x z : ℝ) : fingerShare x z ∈ Icc (0 : ℝ) 1 := by
  by_cases h : ∀ k : Fin 5, 9 / 100 ≤ |x - 16 * (k : ℕ)| ∨ 9 / 100 ≤ |z|
  · simp [fingerShare_eq_zero h]
  push Not at h
  obtain ⟨k, hk, -⟩ := h
  rw [fingerShare_eq hk.le]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem continuous_starLift : Continuous starLift := by
  have hp : ∀ i, Continuous fun p : E => p i := fun i => PiLp.continuous_apply 2 _ i
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hp 0
  · simp only [fingerShare, oneFingerShare, Fin.isValue, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    fun_prop
  · exact hp 2

/-- The pull keeps the order upwards. -/
theorem strictMono_starLift {w : ℝ} (hw : 0 ≤ w) :
    StrictMono fun s : ℝ => s + 73 / 50 * w * max 0 (min 1 (s - 21)) := fun s s' h => by
  have : max 0 (min 1 (s - 21)) ≤ max 0 (min 1 (s' - 21)) :=
    max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have h2 := mul_le_mul_of_nonneg_left this (show 0 ≤ 73 / 50 * w by linarith)
  simp only
  linarith

theorem exists_starLift_homeomorph : ∃ h : E ≃ₜ E, ∀ p, h p = starLift p := by
  have hc := continuous_starLift
  have hmono := fun x z => strictMono_starLift (fingerShare_mem x z).1
  have hinj : Function.Injective starLift := fun p q e => by
    have e0 : p 0 = q 0 := by simpa [starLift] using congrArg (fun a : E => a 0) e
    have e2 : p 2 = q 2 := by simpa [starLift] using congrArg (fun a : E => a 2) e
    have e1 := congrArg (fun a : E => a 1) e
    simp only [starLift, Matrix.cons_val_one, Matrix.cons_val_zero, e0, e2] at e1
    ext i
    fin_cases i
    exacts [e0, (hmono _ _).injective e1, e2]
  have hsurj : Function.Surjective starLift := fun q => by
    have hcs : Continuous fun s => starLift !₂[q 0, s, q 2] := hc.comp (by fun_prop)
    have hw := fingerShare_mem (q 0) (q 2)
    have hb : ∀ s, s ≤ starLift !₂[q 0, s, q 2] 1 ∧ starLift !₂[q 0, s, q 2] 1 ≤ s + 73 / 50 := by
      intro s
      have h0 : 0 ≤ max 0 (min 1 (s - 21)) := le_max_left _ _
      have h1 : max 0 (min 1 (s - 21)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      simp [starLift]
      constructor <;> nlinarith [hw.1, hw.2, mul_le_mul hw.2 h1 h0 zero_le_one]
    obtain ⟨s, hs⟩ := ((PiLp.continuous_apply 2 _ 1).comp hcs).surjective
      (tendsto_atTop_mono (fun s => (hb s).1) tendsto_id)
      (tendsto_atBot_mono (fun s => (hb s).2) (tendsto_atBot_add_const_right _ _ tendsto_id)) (q 1)
    refine ⟨!₂[q 0, s, q 2], ?_⟩
    ext i
    fin_cases i
    exacts [by simp [starLift], hs, by simp [starLift]]
  exact ⟨(Equiv.ofBijective _ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc
    fun U hU => isOpen_image_of_continuousOn_injOn hU hc.continuousOn hinj.injOn, fun _ => rfl⟩

/-- The half sides of the box of a star about its middle. -/
def boxHalf : Fin 3 → ℝ := ![38 * (5001 / 5000), 2126 / 100 * (5001 / 5000), 20 * (5001 / 5000)]

/-- **A ball between the bounds on a star.** -/
theorem exists_starModel : ∃ σ : E ≃ₜ E,
    starInner ⊆ σ '' closedBall 0 (5000 / 5001) ∧ σ '' closedBall 0 1 ⊆ starOuter := by
  obtain ⟨Φ, hΦ⟩ := exists_starLift_homeomorph
  set t : Set E := {v | ∀ i, |v i| ≤ boxHalf i} with ht
  have hp : ∀ i, Continuous fun p : E => p i := fun i => PiLp.continuous_apply 2 _ i
  have hpos : ∀ i, 0 < boxHalf i := fun i => by fin_cases i <;> simp [boxHalf]
  have hcl : IsClosed t := by
    rw [ht, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (hp i).abs continuous_const
  have htc : Convex ℝ t := fun v hv w hw a b ha hb hab i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc a * |v i| + b * |w i| ≤ a * boxHalf i + b * boxHalf i := by gcongr; exacts [hv i, hw i]
      _ = boxHalf i := by rw [← add_mul, hab, one_mul]
  have ht0 : t ∈ 𝓝 0 := by
    refine mem_of_superset ((isOpen_iInter_of_finite fun i =>
      isOpen_lt (hp i).abs continuous_const).mem_nhds (mem_iInter.2 fun i => ?_))
      (fun v hv i => le_of_lt (mem_iInter.1 hv i))
    simpa using hpos i
  have htb : Bornology.IsVonNBounded ℝ t := by
    refine NormedSpace.isVonNBounded_of_isBounded _ ((isBounded_closedBall (x := (0 : E))
      (r := 100)).subset fun v hv => ?_)
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_le_left (by norm_num)]
    have a := hv 0
    have b := hv 1
    have c := hv 2
    simp [boxHalf] at a b c
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]
  have hs0 : closedBall (0 : E) 1 ∈ 𝓝 0 := closedBall_mem_nhds _ one_pos
  set G := gaugeRescaleHomeomorph (closedBall (0 : E) 1) t (convex_closedBall 0 1) hs0
    (NormedSpace.isVonNBounded_closedBall _ _ _) htc ht0 htb with hG
  have hGball : G '' closedBall 0 1 = t := by
    have := image_gaugeRescaleHomeomorph_closure (convex_closedBall (0 : E) 1) hs0
      (NormedSpace.isVonNBounded_closedBall _ _ _) htc ht0 htb
    rwa [isClosed_closedBall.closure_eq, hcl.closure_eq] at this
  set c0 : E := !₂[32, 5 / 4, 0] with hc0
  refine ⟨(G.trans (Homeomorph.addLeft c0)).trans Φ, fun x hx => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := Φ.surjective x
    obtain ⟨v, hv⟩ := (G.trans (Homeomorph.addLeft c0)).surjective y
    refine ⟨v, ?_, by simp only [← hv]; rfl⟩
    have hy0 : Φ y 0 = y 0 := by simp [hΦ, starLift]
    have hy2 : Φ y 2 = y 2 := by simp [hΦ, starLift]
    have hy1 : Φ y 1 = y 1 + 73 / 50 * fingerShare (y 0) (y 2) * max 0 (min 1 (y 1 - 21)) := by
      simp [hΦ, starLift]
    have hw := fingerShare_mem (y 0) (y 2)
    have hmono := strictMono_starLift hw.1
    have box : y 0 ∈ Icc (-6) 70 ∧ y 1 ∈ Icc (-20) (2251 / 100) ∧ |y 2| ≤ 20 := by
      have low : ∀ s, s ≤ 21 → s + 73 / 50 * fingerShare (y 0) (y 2) * max 0 (min 1 (s - 21)) = s :=
        fun s hs => by rw [max_eq_left ((min_le_right _ _).trans (by linarith))]; ring
      rcases hx with ⟨a, ⟨b, b'⟩, c⟩ | ⟨k, a, c, b, b'⟩
      · refine ⟨hy0 ▸ a, ⟨?_, ?_⟩, hy2 ▸ c⟩
        · refine hmono.le_iff_le.1 ?_
          rw [low _ (by norm_num), ← hy1]
          exact b
        · have : 0 ≤ 73 / 50 * fingerShare (y 0) (y 2) * max 0 (min 1 (y 1 - 21)) :=
            mul_nonneg (by linarith [hw.1]) (le_max_left _ _)
          linarith
      · rw [hy0] at a
        rw [hy2] at c
        have hk : (k : ℕ) ≤ 4 := by omega
        have hk' : ((k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hk
        have hk0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
        obtain ⟨a0, a1⟩ := abs_le.1 a
        have hone : fingerShare (y 0) (y 2) = 1 := by
          rw [fingerShare_eq (k := k) (by linarith), oneFingerShare, min_eq_left,
            max_eq_right zero_le_one]
          linarith [max_le a c]
        refine ⟨⟨by linarith, by linarith⟩, ⟨hmono.le_iff_le.1 ?_, hmono.le_iff_le.1 ?_⟩,
          by linarith⟩
        · rw [low _ (by norm_num), ← hy1]
          linarith
        · rw [← hy1]
          norm_num [hone]
          linarith
    rw [mem_closedBall_zero_iff]
    have hmem : (5001 / 5000 : ℝ) • G v ∈ t := by
      have hyv : G v = y - c0 := by
        rw [← hv]
        simp
      obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c⟩ := box
      intro i
      fin_cases i <;> simp [hyv, hc0, boxHalf, abs_mul] <;>
        first
          | linarith [abs_le.2 (⟨by linarith, by linarith⟩ : -(38 : ℝ) ≤ y 0 - 32 ∧ y 0 - 32 ≤ 38)]
          | linarith [abs_le.2
              (⟨by linarith, by linarith⟩ :
                -(2126 / 100 : ℝ) ≤ y 1 - 5 / 4 ∧ y 1 - 5 / 4 ≤ 2126 / 100)]
    rw [show (5001 / 5000 : ℝ) • G v = G ((5001 / 5000 : ℝ) • v) from
      (gaugeRescale_smul _ _ (by norm_num) _).symm, ← hGball,
      G.injective.mem_set_image, mem_closedBall_zero_iff, norm_smul] at hmem
    simp at hmem
    linarith
  · rintro _ ⟨v, hv, rfl⟩
    have hm : G v ∈ t := hGball ▸ mem_image_of_mem G hv
    set y := c0 + G v with hy
    have hb0 := abs_le.1 (hm 0)
    have hb1 := abs_le.1 (hm 1)
    have hb2 := hm 2
    simp [boxHalf] at hb0 hb1 hb2
    have e0 : y 0 = 32 + G v 0 := by simp [hy, hc0]
    have e1 : y 1 = 5 / 4 + G v 1 := by simp [hy, hc0]
    have e2 : y 2 = G v 2 := by simp [hy, hc0]
    change Φ y ∈ starOuter
    rw [hΦ]
    have hw := fingerShare_mem (y 0) (y 2)
    have h0 : 0 ≤ max 0 (min 1 (y 1 - 21)) := le_max_left _ _
    have h1 : max 0 (min 1 (y 1 - 21)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hl := mul_le_mul_of_nonneg_left (mul_le_one₀ hw.2 h0 h1)
      (show (0 : ℝ) ≤ 73 / 50 by norm_num)
    have hl0 := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 73 / 50 by norm_num) hw.1) h0
    rw [← e2] at hb2
    rcases le_or_gt (starLift y 1) (2252 / 100) with h | h
    · refine .inl ⟨?_, ⟨?_, h⟩, ?_⟩
      · simp [starLift]
        constructor <;> linarith
      · simp [starLift]
        linarith
      · simp [starLift]
        linarith
    · simp [starLift] at h
      obtain ⟨k, hk, hk'⟩ : ∃ k : Fin 5, |y 0 - 16 * (k : ℕ)| < 9 / 100 ∧ |y 2| < 9 / 100 := by
        by_contra hne
        push Not at hne
        rw [fingerShare_eq_zero fun k =>
          (lt_or_ge |y 0 - 16 * (k : ℕ)| (9 / 100)).elim (fun h => .inr (hne k h)) .inl] at h
        linarith
      refine .inr ⟨k, ?_, ?_, ?_⟩
      · simpa [starLift] using hk.le
      · simpa [starLift] using hk'.le
      · simp [starLift]
        constructor <;> linarith

/-- A homeomorphism of space extends to the sphere fixing the north pole. -/
theorem exists_sphereHomeomorph (H : E ≃ₜ E) : ∃ Ĥ : SphereThree ≃ₜ SphereThree,
    ∀ p, Ĥ (toSphereThree p) = toSphereThree (H p) := by
  let B := OnePoint.equivOfIsEmbeddingOfRangeEq northPole toSphereThree
    isOpenEmbedding_toSphereThree.isEmbedding range_toSphereThree
  refine ⟨B.symm.trans (H.onePointCongr.trans B), fun p => ?_⟩
  have : B.symm (toSphereThree p) = (p : OnePoint E) := by
    rw [Homeomorph.symm_apply_eq]; rfl
  simp only [Homeomorph.trans_apply, this]
  rfl

/-- **The outside of a ball in the sphere as a chart**: it agrees on the unit sphere with the chart
of the ball, takes the open unit ball onto what is outside the closed ball and misses the ball of
radius `b`. -/
theorem exists_outerChart (Ĥ : SphereThree ≃ₜ SphereThree) {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ outer : E → SphereThree, IsOpenEmbedding outer ∧
      (∀ v ∈ sphere (0 : E) 1, outer v = Ĥ (toSphereThree v)) ∧
      outer '' ball 0 1 = ((fun v => Ĥ (toSphereThree v)) '' closedBall 0 1)ᶜ ∧
      Disjoint (range outer) ((fun v => Ĥ (toSphereThree v)) '' closedBall 0 b) := by
  have hp : ∀ i, Continuous fun q : SphereThree => q.1 i :=
    fun i => (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  let f : SphereThree → SphereThree := fun q =>
    mk' !₂[q.1 0, q.1 1, q.1 2, -q.1 3] (by simpa using sq_sum_eq_one q)
  have hf : Continuous f := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> first | exact hp _ | exact (hp _).neg
  have hff : Function.Involutive f := fun q => by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [f, mk']
  let flip : SphereThree ≃ₜ SphereThree :=
    { hff.toPerm f with continuous_toFun := hf, continuous_invFun := hf }
  have hflip : ∀ q : SphereThree, ∀ i : Fin 4,
      (flip q).1 i = if i = 3 then -q.1 i else q.1 i := fun q i => by
    change (f q).1 i = _
    fin_cases i <;> simp [f, mk']
  have hinv : ∀ y : E, y ≠ 0 → flip (toSphereThree y) = toSphereThree ((‖y‖ ^ 2)⁻¹ • y) := by
    intro y hy
    have hn : ‖y‖ ^ 2 = sqLength y := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [sqLength]
    have hpos : 0 < sqLength y := hn ▸ pow_pos (norm_pos_iff.2 hy) 2
    have hs : sqLength ((sqLength y)⁻¹ • y) = (sqLength y)⁻¹ := by
      simp only [sqLength, PiLp.smul_apply, smul_eq_mul] at hpos ⊢
      field_simp
    rw [hn]
    apply Subtype.ext
    ext i
    rw [hflip]
    fin_cases i <;> simp [toSphereThree, mk', hs] <;> field_simp <;> ring
  have hflip0 : flip (toSphereThree 0) = northPole := by
    rw [eq_northPole_iff, hflip]
    simp [toSphereThree, mk', sqLength]
  set sc : E → E := fun v => (b * ‖v‖ + (1 - b))⁻¹ • v with hsc
  have hden : ∀ v : E, 0 < b * ‖v‖ + (1 - b) := fun v => by
    have := norm_nonneg v
    nlinarith
  have hscn : ∀ v : E, ‖sc v‖ = ‖v‖ / (b * ‖v‖ + (1 - b)) := fun v => by
    rw [hsc, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hden v), inv_mul_eq_div]
  have hscc : Continuous sc :=
    ((continuous_const.mul continuous_norm).add continuous_const).inv₀
      (fun v => (hden v).ne') |>.smul continuous_id
  have hscinj : Function.Injective sc := fun v w e => by
    have h := congrArg norm e
    rw [hscn, hscn, div_eq_div_iff (hden v).ne' (hden w).ne'] at h
    have hvw : ‖v‖ = ‖w‖ :=
      mul_left_cancel₀ (show (1 - b) ≠ 0 by linarith) (by linear_combination h)
    simp only [hsc, hvw] at e
    exact smul_right_injective E (inv_ne_zero (hden w).ne') e
  have hscemb : IsOpenEmbedding sc := .of_continuous_injective_isOpenMap hscc hscinj
    fun U hU => isOpen_image_of_continuousOn_injOn hU hscc.continuousOn hscinj.injOn
  have hscone : ∀ v : E, ‖v‖ = 1 → sc v = v := fun v hv => by
    simp [hsc, hv]
  refine ⟨fun v => Ĥ (flip (toSphereThree (sc v))),
    Ĥ.isOpenEmbedding.comp (flip.isOpenEmbedding.comp (isOpenEmbedding_toSphereThree.comp hscemb)),
    fun v hv => ?_, ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm] at hv
    simp only
    rw [hscone v hv, hinv v (norm_pos_iff.1 (by rw [hv]; exact one_pos)), hv]
    simp
  · ext q
    constructor
    · rintro ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
      rw [mem_ball_zero_iff] at hv
      rw [mem_closedBall_zero_iff] at hw
      have e' := Ĥ.injective e
      have hy : ‖sc v‖ < 1 := by
        rw [hscn, div_lt_one (hden v)]
        nlinarith
      rcases eq_or_ne (sc v) 0 with h0 | h0
      · rw [h0, hflip0] at e'
        exact toSphereThree_ne_northPole w e'
      · rw [hinv _ h0] at e'
        have h := congrArg norm (toSphereThree_injective e')
        rw [norm_smul, norm_inv, norm_pow, norm_norm, pow_two, mul_inv, mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one] at h
        have := (one_lt_inv₀ (norm_pos_iff.2 h0)).2 hy
        linarith
    · intro hq
      obtain ⟨r, rfl⟩ : ∃ r, Ĥ (flip r) = q := ⟨flip.symm (Ĥ.symm q), by simp⟩
      have hr : r ≠ northPole := by
        rintro rfl
        refine hq ⟨0, by simp, ?_⟩
        simp only
        rw [← flip.apply_symm_apply (toSphereThree 0)]
        congr 2
      obtain ⟨y, rfl⟩ : r ∈ range toSphereThree := range_toSphereThree ▸ hr
      have hy : ‖y‖ < 1 := by
        by_contra hy
        have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
        refine hq ⟨(‖y‖ ^ 2)⁻¹ • y, ?_, by rw [hinv y hy0]⟩
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_pow, norm_norm, pow_two, mul_inv,
          mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0), mul_one]
        exact inv_le_one_of_one_le₀ (not_lt.1 hy)
      have hd : 0 < 1 - b * ‖y‖ := by nlinarith
      refine ⟨((1 - b) / (1 - b * ‖y‖)) • y, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (by linarith) hd), div_mul_eq_mul_div, div_lt_one hd]
        nlinarith
      · simp only
        congr 3
        simp only [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (sub_pos.2 hb') hd),
          smul_smul]
        convert one_smul ℝ y using 2
        have : (1 - b : ℝ) ≠ 0 := by linarith
        field_simp
        ring

  · rw [disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨w, hw, e⟩
    rw [mem_closedBall_zero_iff] at hw
    have e' := Ĥ.injective e
    rcases eq_or_ne (sc v) 0 with h0 | h0
    · rw [h0, hflip0] at e'
      exact toSphereThree_ne_northPole w e'
    · rw [hinv _ h0] at e'
      have h := congrArg norm (toSphereThree_injective e')
      rw [norm_smul, norm_inv, norm_pow, norm_norm, pow_two, mul_inv, mul_assoc,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0), mul_one, hscn, inv_div] at h
      have hv : 0 < ‖v‖ := norm_pos_iff.2 fun hv => h0 (by simp [hsc, hv])
      have : b < (b * ‖v‖ + (1 - b)) / ‖v‖ := by
        rw [lt_div_iff₀ hv]
        linarith
      linarith

end Canon.CraneYetter

end
