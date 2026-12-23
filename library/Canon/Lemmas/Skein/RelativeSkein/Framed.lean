/-
Framed relative links in the slab.
-/
import Canon.Lemmas.Skein.RelativeSkein.SlabTriple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The framed identity braid

The two strands of the identity braid of the slab, framed by the horizontal vector `(0, 1, 0)`,
form a relative link that is oriented and framed.  A cap on the bottom plane, with both ends there,
forms one that is framed and not oriented.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace RelativeSkeinSlab

/-- The horizontal vector `(0, 1, 0)` as boundary data. -/
def sideways (x : SlabSpace) : TangentSpace slabModel x := ((0, 1, 0) : ℝ × ℝ × ℝ)

/-- A smooth curve in the slab with the horizontal framing is smooth in the tangent bundle. -/
theorem contMDiffOn_sideways {c : ℝ → SlabSpace} {s : Set ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) slabModel ∞ c s) :
    ContMDiffOn 𝓘(ℝ, ℝ) slabModel.tangent ∞
      (fun t => (⟨c t, sideways (c t)⟩ : TangentBundle slabModel SlabSpace)) s := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ) slabModel.tangent ∞
      (fun t => (c t, ((0, 1, 0) : ℝ × ℝ × ℝ))) s :=
    hc.prodMk contMDiffOn_const
  rw [chartedSpaceSelf_prod] at h
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (n := ∞)).comp_contMDiffOn h

/-- The identity braid with the horizontal framing. -/
def framedBraid : Skein.RelativeLink slabModel SlabSpace ⟨true, true⟩ bottomPoints topPoints
    sideways where
  numArcs := 2
  numLoops := 0
  loops := noLoops
  arc i := strand (smoothCurve i)
  loopFraming _ j := j.elim0
  arcFraming _ i t := sideways (strand (smoothCurve i) t)
  contMDiffOn_arc' := identityBraid.contMDiffOn_arc'
  velocity_ne_zero' := identityBraid.velocity_ne_zero'
  injective_arc' := identityBraid.injective_arc'
  arc_ne_loop' _ j := j.elim0
  loop_mem_interior' j := j.elim0
  arc_mem_boundary_iff' := identityBraid.arc_mem_boundary_iff'
  transverse' := identityBraid.transverse'
  range_ends' := identityBraid.range_ends'
  range_oriented' := identityBraid.range_oriented'
  contMDiff_loopFraming' _ j := j.elim0
  periodic_loopFraming' _ j := j.elim0
  independent_loopFraming' _ j := j.elim0
  contMDiffOn_arcFraming' _ i :=
    contMDiffOn_sideways (contMDiffOn_strand (contDiff_smoothCurve i))
  independent_arcFraming' _ i t ht := by
    rw [mfderivWithin_strand (contDiff_smoothCurve i) ht]
    have h := deriv_riseCurve_height (contDiff_smoothCurve i) t
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h' : a • deriv (riseCurve (smoothCurve i)) t + b • ((0, 1, 0) : ℝ × ℝ × ℝ) = 0 := hab
    have ha : a = 0 := by
      have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h'
      simpa [h] using this
    subst ha
    exact ⟨rfl, by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h'⟩
  arcFraming_end' _ i t ht := by
    refine ⟨rfl, mem_boundaryTangentSpace_of_height_eq_zero ?_ rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact (identityBraid.arc_mem_boundary_iff' i t ht').2 ht

/-- The cap over the bottom plane from `(1, 0, 0)` to `(-1, 0, 0)`. -/
def capCurve (u : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (Real.pi * u), 0, Real.sin (Real.pi * u) / 2)

/-- The cap is smooth. -/
theorem contDiff_capCurve : ContDiff ℝ ∞ capCurve := by
  unfold capCurve
  fun_prop

/-- The velocity of the cap. -/
theorem deriv_capCurve (u : ℝ) :
    deriv capCurve u =
      (-Real.pi * Real.sin (Real.pi * u), 0, Real.pi * Real.cos (Real.pi * u) / 2) := by
  have h : HasDerivAt (fun v : ℝ => Real.pi * v) Real.pi u := by
    simpa using (hasDerivAt_id u).const_mul Real.pi
  have h' : HasDerivAt capCurve
      (-Real.sin (Real.pi * u) * Real.pi, 0, Real.cos (Real.pi * u) * Real.pi / 2) u :=
    h.cos.prodMk ((hasDerivAt_const u (0 : ℝ)).prodMk (h.sin.div_const 2))
  rw [h'.deriv]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> dsimp <;> ring

/-- The cap stays in the slab. -/
theorem capCurve_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (capCurve u).2.2 ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu.1)
      (mul_le_of_le_one_right Real.pi_pos.le hu.2)
  have h1 := Real.sin_le_one (Real.pi * u)
  constructor <;> simp only [capCurve] <;> linarith

/-- The cap is injective on the interval. -/
theorem capCurve_injective {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (h : capCurve s = capCurve t) : s = t := by
  have hc : Real.cos (Real.pi * s) = Real.cos (Real.pi * t) := congrArg Prod.fst h
  exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
    ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
    ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩ hc)

open scoped Classical in
/-- The two feet `(±1, 0, 0)` of the cap. -/
def capFeet : Finset SlabSpace := {slabClamp (1, 0, 0), slabClamp (-1, 0, 0)}

/-- The cap, framed by `(0, 1, 0)` and not oriented, as a relative link with two marked points on
the bottom plane. -/
def capLink : Skein.RelativeLink slabModel SlabSpace ⟨false, true⟩ capFeet ∅ sideways where
  numArcs := 1
  numLoops := 0
  loops := noLoops
  arc _ u := slabClamp (capCurve u)
  loopFraming _ j := j.elim0
  arcFraming _ _ t := sideways (slabClamp (capCurve t))
  contMDiffOn_arc' _ := contMDiffOn_slabCurve contDiff_capCurve fun _ h => capCurve_mem h
  velocity_ne_zero' _ t ht h := by
    rw [mfderivWithin_slabCurve contDiff_capCurve (fun _ h => capCurve_mem h) ht,
      deriv_capCurve] at h
    have h1 : -Real.pi * Real.sin (Real.pi * t) = 0 := congrArg Prod.fst h
    have h2 : Real.pi * Real.cos (Real.pi * t) / 2 = 0 :=
      congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    have e := Real.sin_sq_add_cos_sq (Real.pi * t)
    simp only [mul_eq_zero, neg_eq_zero, Real.pi_ne_zero, false_or, div_eq_zero_iff] at h1 h2
    rw [h1, h2.resolve_right (by norm_num)] at e
    norm_num at e
  injective_arc' i j s hs t ht h := by
    refine ⟨Subsingleton.elim i j, capCurve_injective hs ht ?_⟩
    have e := congrArg (Subtype.val : SlabSpace → ℝ × ℝ × ℝ) h
    rwa [coe_slabClamp_of_mem (capCurve_mem hs), coe_slabClamp_of_mem (capCurve_mem ht)] at e
  arc_ne_loop' _ j := j.elim0
  loop_mem_interior' j := j.elim0
  arc_mem_boundary_iff' _ t ht := by
    rw [mem_boundary_slab_iff, coe_slabClamp_of_mem (capCurve_mem ht)]
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have h0 : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (ht.1.lt_of_ne (Ne.symm hne.1)))
          (mul_lt_of_lt_one_right Real.pi_pos (ht.2.lt_of_ne hne.2))
      have h1 := Real.sin_le_one (Real.pi * t)
      rcases h with h | h <;> simp only [capCurve] at h <;> linarith
    · rintro (rfl | rfl) <;> simp [capCurve]
  transverse' _ t ht h := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have e := height_eq_zero_of_mem_boundaryTangentSpace h
    rw [mfderivWithin_slabCurve contDiff_capCurve (fun _ h => capCurve_mem h) ht',
      deriv_capCurve] at e
    rcases ht with rfl | rfl <;> simp [Real.pi_ne_zero] at e
  range_ends' := by
    ext x
    simp [capFeet, capCurve, or_comm]
  range_oriented' h := absurd h Bool.false_ne_true
  contMDiff_loopFraming' _ j := j.elim0
  periodic_loopFraming' _ j := j.elim0
  independent_loopFraming' _ j := j.elim0
  contMDiffOn_arcFraming' _ _ :=
    contMDiffOn_sideways (contMDiffOn_slabCurve contDiff_capCurve fun _ h => capCurve_mem h)
  independent_arcFraming' _ _ t ht := by
    rw [mfderivWithin_slabCurve contDiff_capCurve (fun _ h => capCurve_mem h) ht, deriv_capCurve]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h' : a • ((-Real.pi * Real.sin (Real.pi * t), 0,
        Real.pi * Real.cos (Real.pi * t) / 2) : ℝ × ℝ × ℝ) + b • ((0, 1, 0) : ℝ × ℝ × ℝ) = 0 :=
      hab
    have hb : b = 0 := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h'
    subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    simp [ha, Real.pi_ne_zero] at h'
    have e := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [h'.1, h'.2] at e
    norm_num at e
  arcFraming_end' _ _ t ht := by
    refine ⟨rfl, mem_boundaryTangentSpace_of_height_eq_zero ?_ rfl⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    rw [mem_boundary_slab_iff, coe_slabClamp_of_mem (capCurve_mem ht')]
    rcases ht with rfl | rfl <;> simp [capCurve]

end RelativeSkeinSlab
