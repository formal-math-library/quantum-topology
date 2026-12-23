/-
Two strands and their resolutions, and their full turn, in a ball narrowed by a factor two.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Twist.Stages
import Canon.Lemmas.Skein.RogerYang.Quantum.StrandPair

/-!
# The resolutions in a narrowed ball

In the ball `φ ∘ squashShift 2 0` the band of a resolution is `halfBand`, which keeps within the
radius `3 / 4` where it is not straight.  There the full turn commutes with the narrowing, so the
resolutions of the turned ball are the twisted half bands in the same narrowed ball.

## Main statements

* `Skein.RogerYang.Quantum.IsAxisBall.comp_squashShift`: the narrowed ball is an axis ball.
* `Skein.RogerYang.Quantum.IsAxisTriple.eq_joinSet`: the resolutions as joined sets.
* `Skein.RogerYang.Quantum.joinSet_scaled`, `joinSet_scaled_twist`.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Skein.RogerYang.Quantum

open Merge

/-- The set outside the ball `φ`, and the band `W` inside. -/
def joinSet {α : Type*} (φ : EuclideanSpace ℝ (Fin 3) → α) (X : Set α)
    (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Set α :=
  X \ φ '' standardBall ∪ φ '' (W '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))

/-! ### The narrowed ball -/

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- An axis ball with narrowed planes is an axis ball. -/
theorem IsAxisBall.comp_squashShift (hφ : IsAxisBall o V v φ) {k : ℝ} (hk : 0 < k) :
    IsAxisBall o V v fun p => φ (squashShift k 0 p) := by
  refine ⟨isOrientedBall_comp_squashShift hφ.isOrientedBall hφ.injective hk,
    hφ.injective.comp (squashShift_injective hk.ne'), fun p => ?_, fun z => ?_, ?_, ?_⟩
  · simp [hφ.mem_iff, squashLine_eq_zero_iff, hk.ne']
  · simpa [squashShift_axis] using hφ.fst_axis z
  · simpa [squashShift_axis] using hφ.strictMono_axis
  · obtain ⟨ψ, h, hψ⟩ := hφ.exists_slab
    exact ⟨fun q => ψ (squashLine (k * q.1), squashLine (k * q.2)), h, fun p hp => by
      simpa using hψ (squashShift k 0 p) (by simpa using hp)⟩

/-- A resolution is the join of the strands by the band of the resolution. -/
theorem IsAxisTriple.eq_joinSet [T2Space Sbar] {Lp Ll Lr : Link V}
    (h : IsAxisTriple o v φ Lp Ll Lr) :
    Ll.1 = joinSet φ Lp.1 (resBand 1) ∧ Lr.1 = joinSet φ Lp.1 (resBand (-1)) := by
  constructor <;> rw [joinSet]
  · rw [h.diff_left, ← punctureResolution_inter_standardBall (show |(1 : ℝ)| = 1 by norm_num),
      ← h.inter_left, sdiff_union_inter]
  · rw [h.diff_right, ← punctureResolution_inter_standardBall (show |(-1 : ℝ)| = 1 by norm_num),
      ← h.inter_right, sdiff_union_inter]

/-! ### Sets in the narrowed ball -/

variable {α : Type*} {ψ : EuclideanSpace ℝ (Fin 3) → α} {X : Set α}

theorem squashShift_two_mem_punctureStrands (p : EuclideanSpace ℝ (Fin 3)) :
    squashShift 2 0 p ∈ punctureStrands ↔ p ∈ punctureStrands := by
  have h0 : ∀ t : ℝ, 0 ≤ squashLine (2 * t) ↔ 0 ≤ t := fun t => by
    conv_lhs => rw [← squashLine_zero]
    rw [squashLine_strictMono.le_iff_le]
    constructor <;> intro h <;> linarith
  have h1 : ∀ t : ℝ, squashLine (2 * t) ≤ 0 ↔ t ≤ 0 := fun t => by
    rw [squashLine_nonpos_iff]
    constructor <;> intro h <;> linarith
  simp [punctureStrands, squashLine_eq_zero_iff, h0, h1]

theorem squashShift_two_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    squashShift 2 0 p ∈ standardBall :=
  squashShift_mem_standardBall (by simpa using hp 2)

/-- The strands in the narrowed ball. -/
theorem inter_scaled (hψ : Injective ψ)
    (hset : X ∩ ψ '' standardBall = ψ '' (punctureStrands ∩ standardBall)) :
    X ∩ (fun p => ψ (squashShift 2 0 p)) '' standardBall =
      (fun p => ψ (squashShift 2 0 p)) '' (punctureStrands ∩ standardBall) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    obtain ⟨q, ⟨hq, -⟩, e⟩ :=
      hset.subset ⟨hx, mem_image_of_mem ψ (squashShift_two_mem_standardBall hp)⟩
    obtain rfl := hψ e
    exact ⟨p, ⟨(squashShift_two_mem_punctureStrands p).1 hq, hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hpb⟩, rfl⟩
    exact ⟨(hset.symm.subset (mem_image_of_mem ψ ⟨(squashShift_two_mem_punctureStrands p).2 hp,
      squashShift_two_mem_standardBall hpb⟩)).1, p, hpb, rfl⟩

theorem squashLine_two_mul_mem (x : ℝ) : squashLine (2 * x) ∈ Icc (-3 : ℝ) 3 :=
  abs_le.1 ((abs_squashLine_lt _).le.trans (by norm_num))

/-- The narrowing carries the half band to the band of the resolution. -/
theorem squashShift_halfBand {e : ℝ} (he : |e| = 1) (p : ℝ × ℝ) :
    squashShift 2 0 (halfBand e p) = resBand e (squashLine (2 * p.1), p.2) := by
  have hh : |e * hill (2 * p.1)| ≤ 3 / 2 := by
    rw [abs_mul, he, one_mul, abs_of_nonneg (hill_nonneg _)]
    exact (hill_le_one _).trans (by norm_num)
  have hg : hill (squashLine (2 * p.1)) = hill (2 * p.1) ∧
      resHeight (squashLine (2 * p.1)) = resHeight (2 * p.1) := by
    rcases le_or_gt |2 * p.1| (3 / 2) with h | h
    · rw [squashLine_of_abs_le h]
      exact ⟨rfl, rfl⟩
    · rcases lt_abs.1 h with h' | h'
      · have hs : 1 ≤ squashLine (2 * p.1) := by
          have := squashLine_strictMono.monotone (show (1 : ℝ) ≤ 2 * p.1 by linarith)
          rwa [squashLine_of_abs_le (by norm_num)] at this
        rw [hill_of_one_le (le_abs.2 (Or.inl hs)), hill_of_one_le (le_abs.2 (Or.inl (by linarith))),
          resHeight_of_ge hs, resHeight_of_ge (by linarith)]
        exact ⟨rfl, rfl⟩
      · have hs : squashLine (2 * p.1) ≤ -1 := by
          have := squashLine_strictMono.monotone (show 2 * p.1 ≤ -1 by linarith)
          rwa [squashLine_of_abs_le (show |(-1 : ℝ)| ≤ 3 / 2 by norm_num)] at this
        rw [hill_of_one_le (le_abs.2 (Or.inr (by linarith))),
          hill_of_one_le (le_abs.2 (Or.inr (by linarith))), resHeight_of_le hs,
          resHeight_of_le (by linarith)]
        exact ⟨rfl, rfl⟩
  ext k
  fin_cases k
  · simp [halfBand, resBand]
  · simp [halfBand, resBand, hg.1,
      show 2 * (e * (hill (2 * p.1) / 2)) = e * hill (2 * p.1) by ring, squashLine_of_abs_le hh]
  · simp [halfBand, resBand, hg.2]

/-- **A resolution in the narrowed ball.** -/
theorem joinSet_scaled (hψ : Injective ψ)
    (hset : X ∩ ψ '' standardBall = ψ '' (punctureStrands ∩ standardBall)) {e : ℝ}
    (he : |e| = 1) :
    joinSet ψ X (resBand e) = joinSet (fun p => ψ (squashShift 2 0 p)) X (halfBand e) := by
  have h6 : 3 / 2 ≤ squashLine 6 := by
    have h := squashLine_strictMono.monotone (show (3 : ℝ) / 2 ≤ 6 by norm_num)
    rwa [squashLine_of_abs_le (by norm_num)] at h
  have hneg := squashLine_neg 6
  ext y
  constructor
  · rintro (⟨hy, hn⟩ | ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩)
    · exact Or.inl ⟨hy, fun ⟨p, hp, e'⟩ => hn ⟨_, squashShift_two_mem_standardBall hp, e'⟩⟩
    by_cases hle : |x| ≤ squashLine 6
    · obtain ⟨x', hx', rfl⟩ : x ∈ (fun t => squashLine (2 * t)) '' Icc (-3) 3 :=
        intermediate_value_Icc (by norm_num)
          (contDiff_squashLine.continuous.comp (by fun_prop)).continuousOn (by
            norm_num
            rw [hneg]
            exact abs_le.1 hle)
      exact Or.inr ⟨_, mem_image_of_mem _ (show ((x', s) : ℝ × ℝ) ∈ _ from ⟨hx', hs⟩),
        congrArg ψ (squashShift_halfBand he (x', s))⟩
    · have hmem : resBand e (x, s) ∈ punctureStrands := by
        rcases lt_abs.1 (not_le.1 hle) with h | h
        · rw [resBand_of_ge e s (by linarith)]
          exact Or.inr ⟨rfl, by simp; linarith,
            by simp [abs_le]; constructor <;> linarith [hs.1, hs.2]⟩
        · rw [resBand_of_le e s (by linarith)]
          exact Or.inl ⟨rfl, by simp; linarith,
            by simp [abs_le]; constructor <;> linarith [hs.1, hs.2]⟩
      refine Or.inl ⟨(hset.symm.subset (mem_image_of_mem ψ
        ⟨hmem, resBand_mem_standardBall he (p := (x, s)) ⟨hx, hs⟩⟩)).1, ?_⟩
      rintro ⟨p, hp, e'⟩
      have h0 : squashShift 2 0 p 0 = x := by
        rw [hψ e']
        rfl
      rw [squashShift_apply_zero] at h0
      refine hle (h0 ▸ abs_le.2 ⟨?_, squashLine_strictMono.monotone (by linarith [(abs_le.1 (hp 0)).2])⟩)
      rw [← hneg]
      exact squashLine_strictMono.monotone (by linarith [(abs_le.1 (hp 0)).1])
  · rintro (⟨hy, hn⟩ | ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩)
    · by_cases hb : y ∈ ψ '' standardBall
      · obtain ⟨q, ⟨hq, hqB⟩, rfl⟩ := hset.subset ⟨hy, hb⟩
        refine Or.inr (mem_image_of_mem ψ ?_)
        have hbig : squashLine 6 < |q 0| := by
          by_contra hle
          obtain ⟨x', hx', hxe⟩ : q 0 ∈ (fun t => squashLine (2 * t)) '' Icc (-3) 3 :=
            intermediate_value_Icc (by norm_num)
              (contDiff_squashLine.continuous.comp (by fun_prop)).continuousOn (by
                norm_num
                rw [hneg]
                exact abs_le.1 (not_lt.1 hle))
          have hq1 : q 1 = 0 := by rcases hq with h | h <;> exact h.1
          have hxe' : squashLine (2 * x') = q 0 := hxe
          refine hn ⟨!₂[x', 0, q 2], fun k => ?_, congrArg ψ ?_⟩
          · fin_cases k
            · simpa using abs_le.2 hx'
            · simp
            · simpa using hqB 2
          · ext k
            fin_cases k <;> simp [squashShift, hxe', hq1]
        obtain ⟨b1, b2⟩ := abs_le.1 (hqB 0)
        rcases hq with ⟨hy0, hx0, hz⟩ | ⟨hy0, hx0, hz⟩ <;> obtain ⟨z1, z2⟩ := abs_le.1 hz
        · refine ⟨(q 0, 4 * (q 2 - 1)), ⟨⟨b1, b2⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          rw [abs_of_nonpos hx0] at hbig
          rw [resBand_of_le e _ (show q 0 ≤ -1 by linarith)]
          ext i
          fin_cases i <;> simp [hy0]
        · refine ⟨(q 0, 4 * (q 2 + 1)), ⟨⟨b1, b2⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          rw [abs_of_nonneg hx0] at hbig
          rw [resBand_of_ge e _ (show 1 ≤ q 0 by linarith)]
          ext i
          fin_cases i <;> simp [hy0]
      · exact Or.inl ⟨hy, hb⟩
    · exact Or.inr ⟨_, mem_image_of_mem _
        (show ((squashLine (2 * x), s) : ℝ × ℝ) ∈ _ from ⟨squashLine_two_mul_mem x, hs⟩),
        congrArg ψ (squashShift_halfBand he (x, s)).symm⟩

/-- The full turn fixes the two strands. -/
theorem twist_punctureStrands {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ punctureStrands) :
    twist 1 q = q := by
  rcases hq with ⟨-, -, hz⟩ | ⟨-, -, hz⟩ <;> obtain ⟨z1, z2⟩ := abs_le.1 hz <;>
    rw [twist_one_apply]
  · rw [twistAngle_of_ge (by linarith)]
    ext i
    fin_cases i <;> simp [turnPoint]
  · rw [twistAngle_of_le (by linarith)]
    ext i
    fin_cases i <;> simp [turnPoint]

theorem halfBand_out (e : ℝ) (x s : ℝ) :
    (x ≤ -(1 / 2) → halfBand e (x, s) = !₂[x, 0, 1 + s / 4]) ∧
      (1 / 2 ≤ x → halfBand e (x, s) = !₂[x, 0, -1 + s / 4]) := by
  constructor <;> intro hx
  · simp [halfBand, hill_of_one_le (le_abs.2 (Or.inr (show 1 ≤ -(2 * x) by linarith))),
      resHeight_of_le (show 2 * x ≤ -1 by linarith)]
  · simp [halfBand, hill_of_one_le (le_abs.2 (Or.inl (show 1 ≤ 2 * x by linarith))),
      resHeight_of_ge (show 1 ≤ 2 * x by linarith)]

/-- Where the half band is not straight it keeps within the radius `3 / 4`. -/
theorem halfBand_radius {e : ℝ} (he : |e| = 1) {p : ℝ × ℝ} (hp : |p.1| ≤ 1 / 2) :
    halfBand e p 0 ^ 2 + halfBand e p 1 ^ 2 ≤ (3 / 4) ^ 2 := by
  have h0 := hill_nonneg (2 * p.1)
  have h1 := hill_le_one (2 * p.1)
  have he2 : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
  simp only [halfBand]
  simp [mul_pow, he2]
  nlinarith [abs_le.1 hp]

/-- **A resolution of the turned ball in the narrowed ball.** -/
theorem joinSet_scaled_twist (hψ : Injective ψ)
    (hset : X ∩ ψ '' standardBall = ψ '' (punctureStrands ∩ standardBall))
    (hset' : X ∩ (ψ ∘ twist 1) '' standardBall =
      (ψ ∘ twist 1) '' (punctureStrands ∩ standardBall)) {e : ℝ} (he : |e| = 1) :
    joinSet (ψ ∘ twist 1) X (resBand e) =
      joinSet (fun p => ψ (squashShift 2 0 p)) X (twistBand (halfBand e)) := by
  have hinj : Injective (ψ ∘ twist 1) :=
    hψ.comp (LeftInverse.injective (twist_neg_twist 1))
  rw [joinSet_scaled hinj hset' he, joinSet, joinSet]
  congr 1
  · have hinter : X ∩ (fun p => (ψ ∘ twist 1) (squashShift 2 0 p)) '' standardBall =
        X ∩ (fun p => ψ (squashShift 2 0 p)) '' standardBall := by
      rw [inter_scaled hinj hset', inter_scaled hψ hset]
      refine image_congr fun p hp => ?_
      rw [comp_apply, twist_punctureStrands ((squashShift_two_mem_punctureStrands p).2 hp.1)]
    rw [← sdiff_inter_self_eq_sdiff, inter_comm, hinter, inter_comm, sdiff_inter_self_eq_sdiff]
  · rw [image_image, image_image]
    refine image_congr fun p hp => ?_
    rw [comp_apply, twistBand_eqOn (halfBand_out e) hp]
    refine congrArg ψ ?_
    obtain ⟨x, s⟩ := p
    rcases le_or_gt |x| (1 / 2) with h | h
    · -- within the radius `3 / 4` the narrowing is linear
      have hr := halfBand_radius he (p := (x, s)) h
      rw [comp_apply]
      set q := halfBand e (x, s)
      have hlin : ∀ r : EuclideanSpace ℝ (Fin 3), r 0 ^ 2 + r 1 ^ 2 ≤ (3 / 4) ^ 2 →
          squashShift 2 0 r = !₂[2 * r 0, 2 * r 1, r 2] := fun r hr => by
        have a : |r 0| ≤ 3 / 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        have b : |r 1| ≤ 3 / 4 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        ext i
        fin_cases i
        · simp [squashShift, squashLine_of_abs_le (show |2 * r 0| ≤ 3 / 2 by
            rw [abs_mul, abs_two]; linarith)]
        · simp [squashShift, squashLine_of_abs_le (show |2 * r 1| ≤ 3 / 2 by
            rw [abs_mul, abs_two]; linarith)]
        · simp [squashShift]
      have hr' : twist 1 q 0 ^ 2 + twist 1 q 1 ^ 2 ≤ (3 / 4) ^ 2 := by
        simp [twist]
        nlinarith [sin_sq_add_cos_sq (twistAngle (q 2))]
      rw [hlin q hr, hlin _ hr']
      ext i
      fin_cases i <;> simp [twist] <;> ring
    · -- on the straight parts the full turn is the identity
      rcases lt_abs.1 h with h | h
      · have e1 := (halfBand_out e x s).2 h.le
        have hm : halfBand e (x, s) ∈ punctureStrands := by
          rw [e1]
          exact Or.inr ⟨rfl, by simp; linarith,
            by simp [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]⟩
        rw [comp_apply, twist_punctureStrands hm,
          twist_punctureStrands ((squashShift_two_mem_punctureStrands _).2 hm)]
      · have e1 := (halfBand_out e x s).1 (by linarith)
        have hm : halfBand e (x, s) ∈ punctureStrands := by
          rw [e1]
          exact Or.inl ⟨rfl, by simp; linarith,
            by simp [abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]⟩
        rw [comp_apply, twist_punctureStrands hm,
          twist_punctureStrands ((squashShift_two_mem_punctureStrands _).2 hm)]

end Skein.RogerYang.Quantum
