/-
A band across the slab whose parametrisation stalls in the middle.
-/
import Canon.Lemmas.Skein.SlabBand

/-!
# A stalled band

The rectangle `(s, t) ↦ slabBand 0 (((2 s - 1)³ + 1) / 2, t)` is smooth and injective and sweeps
out the straight band across the slab, but its derivative in `s` vanishes on the middle segment
`s = 1 / 2`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.SlabBand

/-- The reparametrisation `(s, t) ↦ (((2 s - 1)³ + 1) / 2, t)` of the rectangle. -/
def stall (p : ℝ × ℝ) : ℝ × ℝ := (((2 * p.1 - 1) ^ 3 + 1) / 2, p.2)

theorem stall_injective : Function.Injective stall := by
  intro p q h
  have h1 : ((2 * p.1 - 1) ^ 3 + 1) / 2 = ((2 * q.1 - 1) ^ 3 + 1) / 2 := (congrArg Prod.fst h :)
  have h2 := (Odd.strictMono_pow (R := ℝ) ⟨1, rfl⟩).injective
    (by linarith : (2 * p.1 - 1) ^ 3 = (2 * q.1 - 1) ^ 3)
  exact Prod.ext (by linarith) (congrArg Prod.snd h :)

theorem stall_fst_mem {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    (stall p).1 ∈ Icc (0 : ℝ) 1 := by
  have hm := (Odd.strictMono_pow (R := ℝ) (⟨1, rfl⟩ : Odd 3)).monotone
  have h0 : (-1 : ℝ) ^ 3 ≤ (2 * p.1 - 1) ^ 3 := hm (by linarith [hp.1])
  have h1 : (2 * p.1 - 1) ^ 3 ≤ (1 : ℝ) ^ 3 := hm (by linarith [hp.2])
  constructor <;> simp only [stall] <;> linarith

theorem stall_fst_eq_zero_iff (p : ℝ × ℝ) : (stall p).1 = 0 ↔ p.1 = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [stall, h]; norm_num⟩
  simp only [stall] at h
  have h2 := (Odd.strictMono_pow (R := ℝ) (⟨1, rfl⟩ : Odd 3)).injective
    (show (2 * p.1 - 1) ^ 3 = (-1 : ℝ) ^ 3 by linarith)
  linarith

theorem stall_fst_eq_one_iff (p : ℝ × ℝ) : (stall p).1 = 1 ↔ p.1 = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [stall, h]; norm_num⟩
  simp only [stall] at h
  have h2 := (Odd.strictMono_pow (R := ℝ) (⟨1, rfl⟩ : Odd 3)).injective
    (show (2 * p.1 - 1) ^ 3 = (1 : ℝ) ^ 3 by linarith)
  linarith

/-- The straight band across the slab, stalled in the middle. -/
def stalledBand (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) := slabBand (fun _ => 0) (stall p)

theorem contDiff_stalledBand : ContDiff ℝ ∞ stalledBand := by
  have h : ContDiff ℝ ∞ stall := by
    unfold stall
    fun_prop
  exact (contDiff_slabBand contDiff_const).comp h

theorem stalledBand_injective : Function.Injective stalledBand :=
  (slabBand_injective _).comp stall_injective

theorem stalledBand_mem_slab {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) : stalledBand p ∈ slab :=
  (slabBand_mem_slab_iff _ _).2 (stall_fst_mem hp)

theorem stalledBand_mem_frontier_iff {p : ℝ × ℝ} (hp : p.1 ∈ Icc (0 : ℝ) 1) :
    stalledBand p ∈ frontier slab ↔ p.1 = 0 ∨ p.1 = 1 := by
  rw [frontier_slab, mem_ofPred_eq, stalledBand, slabBand_apply_zero,
    ← stall_fst_eq_zero_iff, ← stall_fst_eq_one_iff]
  obtain ⟨h0, h1⟩ := stall_fst_mem hp
  constructor
  · intro h
    rcases abs_choice (8 * (stall p).1 - 4) with e | e <;> rw [e] at h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (h | h) <;> rw [h] <;> norm_num

theorem stalledBand_zero (t : ℝ) : stalledBand (0, t) = points 0 (-t) := by
  have h : stall (0, t) = (0, t) := by simp [stall]; norm_num
  rw [stalledBand, h]
  exact slabBand_zero_left rfl t

theorem stalledBand_one (t : ℝ) : stalledBand (1, t) = points 1 t := by
  have h : stall (1, t) = (1, t) := by simp [stall]; norm_num
  rw [stalledBand, h]
  exact slabBand_one_right rfl t

/-- The differential of the stalled band within the rectangle is not injective at `(1 / 2, 0)`. -/
theorem not_injective_mfderivWithin_stalledBand :
    ¬ Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) stalledBand
      (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ((1 / 2 : ℝ), (0 : ℝ))) := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ((1 / 2 : ℝ), (0 : ℝ)) :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) _
      ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have hdiff := contDiff_stalledBand.differentiable (by simp) ((1 / 2 : ℝ), (0 : ℝ))
  rw [mfderivWithin_eq_fderivWithin, hdiff.fderivWithin hu]
  intro hinj
  have hline : HasDerivAt (fun s : ℝ => (((1 / 2 : ℝ) + s, (0 : ℝ)) : ℝ × ℝ)) (1, 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).prodMk (hasDerivAt_const 0 0)
  have hF : HasFDerivAt stalledBand (fderiv ℝ stalledBand ((1 / 2 : ℝ), (0 : ℝ)))
      ((1 / 2 : ℝ) + 0, (0 : ℝ)) := by
    rw [add_zero]
    exact hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => stalledBand ((1 / 2 : ℝ) + s, 0))
      (fderiv ℝ stalledBand ((1 / 2 : ℝ), (0 : ℝ)) (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (((1 / 2 : ℝ) + s, (0 : ℝ)) : ℝ × ℝ)) (0 : ℝ)
      hF hline
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
  have hg := ((contDiff_slabBand (contDiff_const (c := (0 : ℝ)))).comp
    ((contDiff_id.const_smul (4 : ℝ)).add (contDiff_const (c := (1 / 2 : ℝ))) |>.prodMk
      (contDiff_const (c := (0 : ℝ))))).differentiable (by simp) ((0 : ℝ) ^ 3) |>.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => stalledBand ((1 / 2 : ℝ) + s, 0)) 0 0 := by
    have h := HasDerivAt.scomp (h := fun s : ℝ => s ^ 3) (0 : ℝ) hg h3
    rw [zero_smul] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    show slabBand (fun _ => 0) (stall ((1 / 2 : ℝ) + s, 0)) =
      slabBand (fun _ => 0) ((4 : ℝ) • s ^ 3 + 1 / 2, 0)
    congr 1
    refine Prod.ext ?_ rfl
    simp only [stall, smul_eq_mul]
    ring
  have := hinj ((h1.unique h2).trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst this : (1 : ℝ) = 0)

end Skein.SlabBand
