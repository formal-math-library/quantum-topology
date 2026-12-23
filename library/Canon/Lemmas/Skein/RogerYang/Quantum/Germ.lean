/-
The end of a strand of a link in an axis ball, in affine parameters.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Setup
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureEnds
import Canon.Lemmas.Skein.BallCompress

/-!
# Ends of a link in affine parameters

When a link is one standing strand in the box of a height `h` of an axis ball, that strand is the
end of an arc, and the arc can be read in a parameter which runs along the strand at a constant
speed.  For this the planes are squashed into the open square of half-side `2`, keeping the square
of half-side `3 / 2` fixed.

## Main definitions and statements

* `Skein.RogerYang.Quantum.squashShift k d`: the planes scaled by `k` and squashed, the heights
  moved by `d`; `squashShift 1 0` is the squash.
* `Skein.RogerYang.Quantum.IsAxisBall.comp_squash`: the squashed ball is an axis ball.
* `Skein.RogerYang.Quantum.IsEndGerm`: a band whose last part runs along a strand at constant
  speed.
* `Skein.RogerYang.Quantum.exists_isEndGerm`: the affine parameters.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten RibbonSurgery

/-! ### The squash of the planes -/

/-- The line squashed into `(-2, 2)`, the identity on `[-3/2, 3/2]`. -/
def squashLine (t : ℝ) : ℝ :=
  compressLine 1 (2 * t) / 2

theorem contDiff_squashLine : ContDiff ℝ ∞ squashLine :=
  ((contDiff_compressLine 1).comp (by fun_prop)).div_const 2

theorem squashLine_of_abs_le {t : ℝ} (ht : |t| ≤ 3 / 2) : squashLine t = t := by
  rw [squashLine, compressLine_of_abs_le one_pos (by rw [abs_mul, abs_two]; linarith)]
  ring

@[simp]
theorem squashLine_zero : squashLine 0 = 0 :=
  squashLine_of_abs_le (by norm_num)

theorem abs_squashLine_lt (t : ℝ) : |squashLine t| < 2 := by
  rw [squashLine, abs_div, abs_two]
  linarith [abs_compressLine_lt (ε := 1) one_pos (2 * t)]

theorem deriv_squashLine_pos (t : ℝ) : 0 < deriv squashLine t := by
  have h : HasDerivAt squashLine (deriv (compressLine 1) (2 * t) * (2 * 1) / 2) t :=
    (((contDiff_compressLine 1).differentiable (by simp) _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul 2)).div_const 2
  rw [h.deriv]
  have := deriv_compressLine_pos (ε := 1) one_pos (2 * t)
  linarith

theorem squashLine_strictMono : StrictMono squashLine :=
  strictMono_of_deriv_pos deriv_squashLine_pos

theorem squashLine_eq_zero_iff {t : ℝ} : squashLine t = 0 ↔ t = 0 :=
  ⟨fun h => squashLine_strictMono.injective (h.trans squashLine_zero.symm),
    fun h => h ▸ squashLine_zero⟩

theorem squashLine_nonpos_iff {t : ℝ} : squashLine t ≤ 0 ↔ t ≤ 0 := by
  conv_lhs => rw [← squashLine_zero]
  exact squashLine_strictMono.le_iff_le

/-- The planes scaled by `k` and squashed, the heights moved by `d`. -/
def squashShift (k d : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[squashLine (k * p 0), squashLine (k * p 1), p 2 + d]

variable {k d : ℝ}

@[simp]
theorem squashShift_apply_zero (p : EuclideanSpace ℝ (Fin 3)) :
    squashShift k d p 0 = squashLine (k * p 0) := rfl

@[simp]
theorem squashShift_apply_one (p : EuclideanSpace ℝ (Fin 3)) :
    squashShift k d p 1 = squashLine (k * p 1) := rfl

@[simp]
theorem squashShift_apply_two (p : EuclideanSpace ℝ (Fin 3)) :
    squashShift k d p 2 = p 2 + d := rfl

theorem contDiff_squashShift : ContDiff ℝ ∞ (squashShift k d) := by
  have hk : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [squashShift, Function.comp_def] using
      contDiff_squashLine.comp (contDiff_const.mul (hk 0))
  · simpa [squashShift, Function.comp_def] using
      contDiff_squashLine.comp (contDiff_const.mul (hk 1))
  · simpa [squashShift] using (hk 2).add contDiff_const

theorem squashShift_injective (hk : k ≠ 0) : Injective (squashShift k d) := by
  intro p q h
  have h0 := congrArg (fun r => r 0) h
  have h1 := congrArg (fun r => r 1) h
  have h2 := congrArg (fun r => r 2) h
  simp only [squashShift_apply_zero, squashShift_apply_one, squashShift_apply_two] at h0 h1 h2
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hk (squashLine_strictMono.injective h0)
  · exact mul_left_cancel₀ hk (squashLine_strictMono.injective h1)
  · exact add_right_cancel h2

/-- The squash is the identity over the square of half-side `3 / 2`. -/
theorem squashShift_of_le {p : EuclideanSpace ℝ (Fin 3)} (h0 : |p 0| ≤ 3 / 2)
    (h1 : |p 1| ≤ 3 / 2) : squashShift 1 0 p = p := by
  ext i
  fin_cases i <;> simp [squashShift, squashLine_of_abs_le, h0, h1]

/-- The squash carries the standard ball into itself. -/
theorem squashShift_mem_standardBall {p : EuclideanSpace ℝ (Fin 3)} (hp : |p 2 + d| ≤ 3) :
    squashShift k d p ∈ standardBall := by
  intro i
  fin_cases i
  · simpa using (abs_squashLine_lt (k * p 0)).le.trans (by norm_num)
  · simpa using (abs_squashLine_lt (k * p 1)).le.trans (by norm_num)
  · simpa using hp

theorem preserves_squashShift (hk : 0 < k) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (squashShift k d) := by
  intro x
  set c : Fin 3 → ℝ :=
    ![k * deriv squashLine (k * x 0), k * deriv squashLine (k * x 1), 1] with hc
  have hd : HasFDerivAt (squashShift k d) (fderiv ℝ (squashShift k d) x) x :=
    (contDiff_squashShift.differentiable (by simp) x).hasFDerivAt
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hs : ∀ i, HasFDerivAt (fun y => squashShift k d y i)
      (c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    have hl : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => squashLine (k * y i))
        ((k * deriv squashLine (k * x i)) •
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := fun i => by
      have := ((contDiff_squashLine.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt x
        ((hp i).const_mul k)
      rwa [smul_smul, mul_comm] at this
    intro i
    fin_cases i
    · simpa [squashShift, hc] using hl 0
    · simpa [squashShift, hc] using hl 1
    · simpa [squashShift, hc] using (hp 2).add_const d
  have hf : ∀ i v, fderiv ℝ (squashShift k d) x v i = c i * v i := fun i v => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).unique (hs i)
    simpa using DFunLike.congr_fun this v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (squashShift k d) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal c := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hf, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  refine Finset.prod_pos fun i _ => ?_
  fin_cases i
  · simpa [hc] using mul_pos hk (deriv_squashLine_pos (k * x 0))
  · simpa [hc] using mul_pos hk (deriv_squashLine_pos (k * x 1))
  · simp [hc]

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

theorem isOrientedBall_comp_squashShift (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hinj : Injective φ) (hk : 0 < k) :
    IsOrientedBall (thickenedOrientation o) fun p => φ (squashShift k d p) :=
  ⟨hφ.1.comp contDiff_squashShift.contMDiff,
    fun x => Manifold.Orientation.PreservesAt.comp (f := squashShift k d) (g := φ)
      (hφ.2.1 (squashShift k d x)) (preserves_squashShift hk x)
      (hφ.1.mdifferentiableAt (by simp))
      (contDiff_squashShift.contMDiff.mdifferentiableAt (by simp)),
    (hinj.comp (squashShift_injective hk.ne')).injOn⟩

theorem squashShift_axis (k d z : ℝ) : squashShift k d !₂[0, 0, z] = !₂[0, 0, z + d] := by
  ext i
  fin_cases i <;> simp [squashShift]

/-- The squashed ball is an axis ball. -/
theorem IsAxisBall.comp_squash (hφ : IsAxisBall o V v φ) :
    IsAxisBall o V v fun p => φ (squashShift 1 0 p) := by
  refine ⟨isOrientedBall_comp_squashShift hφ.isOrientedBall hφ.injective one_pos,
    hφ.injective.comp (squashShift_injective one_ne_zero), fun p => ?_, fun z => ?_, ?_, ?_⟩
  · simp [hφ.mem_iff, squashLine_eq_zero_iff]
  · simpa [squashShift_axis] using hφ.fst_axis z
  · simpa [squashShift_axis] using hφ.strictMono_axis
  · obtain ⟨ψ, h, hψ⟩ := hφ.exists_slab
    exact ⟨fun q => ψ (squashLine q.1, squashLine q.2), h, fun p hp => by
      simpa using hψ (squashShift 1 0 p) (by simpa using hp)⟩

/-- From the time `1 - 3 * c₀` on, the band runs at constant speed inwards along the strand of
height `h` over the negative first axis. -/
def IsEndGerm {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (h c₀ : ℝ) (A : ℝ × ℝ → M) : Prop :=
  ∀ x ∈ Icc (-3 : ℝ) 0, ∀ s ∈ Icc (-1 : ℝ) 1, A (1 + c₀ * x, s) = φ !₂[x, 0, h + s / 4]

variable [T2Space Sbar] {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- **The end of a strand in an affine parameter.**  If a link is, at heights less than `1 / 2`
from `h` in an axis ball, the standing strand of height `h` over the negative first axis, then it
has parameters in which one arc ends along that strand of the squashed ball at constant speed.
The end of the arc is at one of those heights in the old parameters; the other arcs are kept,
and so are the points of that arc outside those heights and away from this end. -/
theorem exists_isEndGerm (hφ : IsOrientedBall (thickenedOrientation o) φ) (hinj : Injective φ)
    (hax : ∀ q, (φ q).1 ∈ V ↔ q 0 = 0 ∧ q 1 = 0)
    (hmono : StrictMono fun z : ℝ => (φ !₂[0, 0, z]).2)
    (hP : IsLinkParam V c a) {h : ℝ} (hh : |h| ≤ 5 / 2)
    (hset : bandSystemSet c a ∩ φ '' {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} =
      φ '' ({q | q 1 = 0 ∧ q 0 ≤ 0 ∧ |q 2 - h| ≤ 1 / 4} ∩
        {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2})) :
    ∃ (a' : Fin m → ℝ × ℝ → Sbar × ℝ) (j : Fin m) (η : Bool) (c₀ : ℝ),
      IsLinkParam V c a' ∧ bandSystemSet c a' = bandSystemSet c a ∧ c₀ ∈ Ioo 0 (1 / 6) ∧
      IsEndGerm (fun p => φ (squashShift 1 0 p)) h c₀ (a' j ∘ endFlip η) ∧
      (∃ t ∈ Icc (-1 : ℝ) 1,
        a j (endFlip η (1, t)) ∈ φ '' {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2}) ∧
      ∀ i, ∀ p ∈ bandRect, (i ≠ j ∨ (endFlip η p).1 ≤ 3 / 4) →
        a i p ∉ φ '' {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} → a' i p = a i p := by
  classical
  set B : Set (EuclideanSpace ℝ (Fin 3)) := {q | q ∈ standardBall ∧ |q 2 - h| < 1 / 2} with hB
  obtain ⟨hh1, hh2⟩ := abs_le.1 hh
  set χ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ := fun p => φ (squashShift (6 / 5) (h - 1) p)
  have hbox : ∀ q : EuclideanSpace ℝ (Fin 3), |q 2 - 1| < 1 / 2 →
      squashShift (6 / 5) (h - 1) q ∈ B := fun q hq => by
    obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
    refine ⟨squashShift_mem_standardBall (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
    rw [squashShift_apply_two, abs_lt]
    constructor <;> linarith
  have hstrand : ∀ (x : ℝ) (s : ℝ), squashShift (6 / 5) (h - 1) (strandPoint 1 (x, s)) =
      !₂[squashLine (-(6 / 5 * x)), 0, h + s / 4] := fun x s => by
    ext i
    fin_cases i <;> simp [squashShift]
    ring
  have hχset : bandSystemSet c a ∩ χ '' strandBox 1 =
      χ '' ((strandPoint 1 '' (Ici 0 ×ˢ Icc (-1) 1)) ∩ strandBox 1) := by
    ext x
    constructor
    · rintro ⟨hx, q, hq, rfl⟩
      obtain ⟨q', ⟨⟨h1, h0, h2⟩, -⟩, hqq⟩ :=
        hset.subset ⟨hx, mem_image_of_mem φ (hbox q hq.2)⟩
      obtain rfl := hinj hqq
      simp only [squashShift_apply_zero, squashShift_apply_one, squashShift_apply_two,
        squashLine_eq_zero_iff, squashLine_nonpos_iff] at h0 h1 h2
      refine mem_image_of_mem χ ⟨⟨(-q 0, 4 * (q 2 - 1)), ⟨by simp; linarith, ?_⟩, ?_⟩, hq⟩
      · obtain ⟨h3, h4⟩ := abs_le.1 h2
        exact ⟨by linarith, by linarith⟩
      · ext i
        fin_cases i
        · simp
        · simp at h1 ⊢
          linarith
        · simp
    · rintro ⟨q, ⟨⟨p, ⟨hp0, hp1⟩, rfl⟩, hq⟩, rfl⟩
      refine ⟨(hset.symm.subset ⟨_, ⟨⟨?_, ?_, ?_⟩, hbox _ hq.2⟩, rfl⟩).1, mem_image_of_mem χ hq⟩
      all_goals rw [hstrand]
      · simp
      · simp only [Matrix.cons_val_zero]
        rw [squashLine_nonpos_iff]
        linarith [show 0 ≤ p.1 from hp0]
      · simp [abs_le]
        constructor <;> linarith [hp1.1, hp1.2]
  obtain ⟨j, η, ψ, hψ, hfst, hop, hval⟩ := exists_isEndEmbedding_strand
    (o := o) (isOrientedBall_comp_squashShift hφ hinj (by norm_num))
    (fun q _ => by simp [hax, squashLine_eq_zero_iff])
    ((hmono.comp (fun _ _ hz => by linarith : StrictMono fun z : ℝ => z + (h - 1))).strictMonoOn
      _ |>.congr fun z _ => by simp [squashShift_axis]) hP (Or.inl rfl) hχset
  obtain ⟨l₁, hl₁, hG⟩ := exists_isRectReparam_endGerm hfst hψ hop (a := 10 / 11)
    ⟨by norm_num, by norm_num⟩ (δ := 1 / 4) ⟨by norm_num, by norm_num⟩
  set lam := min l₁ (1 / 4) with hlamdef
  have hlam : 0 < lam := lt_min hl₁ (by norm_num)
  have hlam' : lam ≤ 1 / 4 := min_le_right _ _
  obtain ⟨Ψ, hΨ, hΨv, hΨi⟩ := hG lam ⟨hlam, min_le_left _ _⟩
  have hR := isRectReparam_comp (isRectReparam_endFlip η)
    (isRectReparam_comp hΨ (isRectReparam_endFlip η))
  obtain ⟨hP', hset'⟩ := hP.update_reparam j hR
  refine ⟨_, j, !η, lam / 3, hP', hset', ⟨by linarith, by linarith⟩, fun x hx s hs => ?_, ?_,
    fun i p hp hi hn => ?_⟩
  · set t := -(lam / 3 * x) with ht
    have ht0 : 0 ≤ t := by
      rw [ht]; nlinarith [hx.2]
    have htl : t ≤ lam := by
      rw [ht]; nlinarith [hx.1]
    have hmem : ((t, s) : ℝ × ℝ) ∈ bandRect := ⟨⟨ht0, by linarith⟩, hs⟩
    have hm : ((10 / 11 / lam * t, s) : ℝ × ℝ) ∈ bandRect := by
      refine ⟨⟨by positivity, ?_⟩, hs⟩
      calc 10 / 11 / lam * t ≤ 10 / 11 / lam * lam := by gcongr
        _ = 10 / 11 := div_mul_cancel₀ _ hlam.ne'
        _ ≤ 1 := by norm_num
    have hflip : endFlip (!η) (1 + lam / 3 * x, s) = endFlip η (t, s) := by
      cases η <;> simp [endFlip, ht]
    rw [comp_apply, hflip, update_self, comp_apply]
    simp only [comp_apply, endFlip_endFlip]
    rw [hΨv _ hmem htl, hval _ hm, hstrand]
    congr 1
    have e : squashLine (-(6 / 5 * (11 / 4 * (10 / 11 / lam * t)))) = squashLine (1 * x) := by
      congr 1
      rw [ht]
      field_simp
      ring
    ext i
    fin_cases i <;> simp [squashShift, e]
  · -- the old end is the image of a point of the edge of the germ
    have hq : ((0, 0) : ℝ × ℝ) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num, zero_le_one⟩
    refine ⟨(ψ (0, 0)).2, (hψ.mapsTo hq).2, ?_⟩
    have e : endFlip (!η) ((1, (ψ (0, 0)).2) : ℝ × ℝ) = endFlip η (ψ (0, 0)) := by
      have h1 : (ψ (0, 0)).1 = 0 := (hfst _ hq).1.2 rfl
      cases η <;> simp [endFlip, h1, Prod.ext_iff]
    rw [e, hval _ hq]
    refine mem_image_of_mem φ (hbox _ ?_)
    rw [strandPoint_two, add_sub_cancel_left, abs_lt]
    norm_num
  · rcases eq_or_ne i j with rfl | hij
    · rw [update_self, comp_apply]
      simp only [comp_apply]
      rw [hΨi _ (mapsTo_endFlip _ hp) ?_ ?_, endFlip_endFlip]
      · rcases hi with hi | hi
        · exact absurd rfl hi
        · revert hi
          cases η <;> simp [endFlip] <;> intro hi <;> linarith
      · rintro ⟨q, hq, e⟩
        refine hn ?_
        have e' : p = endFlip η (ψ q) := by rw [e, endFlip_endFlip]
        rw [e', hval q ⟨Ico_subset_Icc_self hq.1, hq.2⟩]
        refine mem_image_of_mem φ (hbox _ ?_)
        rw [strandPoint_two, add_sub_cancel_left, abs_lt]
        constructor <;> linarith [hq.2.1, hq.2.2]
    · rw [update_of_ne hij]

end Skein.RogerYang.Quantum
