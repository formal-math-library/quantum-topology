/-
The straight framed segment across a thickened interval.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The segment across a thickened interval

The segment `t ↦ (t, 0)` in `[0, 1] × ℝ` with vertical framing is smooth, its framing is
continuous and independent of its velocity, and its two ends lie on different components of the
boundary.  It is stated without reference to webs.
-/

open scoped Manifold ContDiff
open Set Bundle

noncomputable section

namespace Skein.WebPicture

local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-- The segment from one end of the thickened interval to the other at the height `0`, with
vertical framing. -/
def acrossCurve : ℝ → TangentBundle (ModelWithCorners.prod (𝓡∂ 1) 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
  fun t => ⟨(projIcc 0 1 zero_le_one t, 0), ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ))⟩

/-- The tail and the head of the segment across the interval are its two end points. -/
theorem acrossCurve_ends :
    (acrossCurve 0).proj = ((⊥ : Icc (0 : ℝ) 1), 0) ∧
      (acrossCurve 1).proj = ((⊤ : Icc (0 : ℝ) 1), 0) := by
  constructor <;> simp [acrossCurve] <;> rfl

/-- The base curve of the segment across the interval is smooth. -/
theorem contMDiffOn_acrossCurve :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (acrossCurve t).proj) (Icc 0 1) :=
  contMDiffOn_projIcc.prodMk contMDiffOn_const

/-- The framing of the segment across the interval is continuous. -/
theorem continuousOn_acrossCurve : ContinuousOn acrossCurve (Icc 0 1) := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  have hz : ContinuousOn (fun t : ℝ => zeroSection (EuclideanSpace ℝ (Fin 1))
      (TangentSpace (𝓡∂ 1)) (projIcc (0 : ℝ) 1 zero_le_one t)) (Icc 0 1) :=
    (contMDiff_zeroSection (n := ∞) (IB := 𝓡∂ 1) ℝ
      (TangentSpace (𝓡∂ 1) (M := Icc (0 : ℝ) 1))).continuous.comp_continuousOn
      hp.continuousOn
  have he : Continuous (equivTangentBundleProd (𝓡∂ 1) (Icc (0 : ℝ) 1) 𝓘(ℝ, ℝ) ℝ).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := ∞)).continuous
  exact (he.comp_continuousOn
      (hz.prodMk (continuousOn_const (c := (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))).congr
    fun t _ => rfl

/-- The framing of the segment across the interval is independent of its velocity. -/
theorem independent_acrossCurve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (fun t => (acrossCurve t).proj) (Icc 0 1) t (1 : ℝ), (acrossCurve t).2] := by
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) :=
    contMDiffOn_projIcc
  let velocity : ℝ → EuclideanSpace ℝ (Fin 1) × ℝ := fun t =>
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (fun t => (acrossCurve t).proj) (Icc 0 1) t (1 : ℝ)
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have hv : (velocity t).1 =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t (1 : ℝ) := by
    change ((mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (fun t : ℝ => (projIcc (0 : ℝ) 1 zero_le_one t, (0 : ℝ))) (Icc 0 1) t) (1 : ℝ)).1 = _
    rw [mfderivWithin_prodMk ((hp t ht).mdifferentiableWithinAt (by simp))
      mdifferentiableWithinAt_const ((uniqueDiffOn_Icc zero_lt_one) t ht).uniqueMDiffWithinAt]
    rfl
  let v₀ : EuclideanSpace ℝ (Fin 1) × ℝ := velocity t
  have hab' : a • v₀ + b • ((0 : EuclideanSpace ℝ (Fin 1)), (1 : ℝ)) = 0 := hab
  have h1 : a • v₀.1 = 0 := by
    simpa using congrArg Prod.fst hab'
  have ha : a = 0 := by
    have hid := mfderivWithin_comp_projIcc_one (x := (0 : ℝ)) (y := 1)
      (f := fun p : Icc (0 : ℝ) 1 => (p : ℝ)) (I := 𝓘(ℝ, ℝ)) (w := ⟨t, ht⟩)
    have hval : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u) (Icc 0 1) t (1 : ℝ) = (1 : ℝ) :=
      by rw [mfderivWithin_eq_fderivWithin, fderivWithin_fun_id ((uniqueDiffOn_Icc zero_lt_one) t ht)]
         rfl
    have hcong : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        ((fun p : Icc (0 : ℝ) 1 => (p : ℝ)) ∘ projIcc (0 : ℝ) 1 zero_le_one) (Icc 0 1) t =
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u) (Icc 0 1) t :=
      mfderivWithin_congr (fun u hu => by
        simp only [Function.comp_apply, projIcc_of_mem _ hu]) (by
        simp only [Function.comp_apply, projIcc_of_mem _ ht])
    erw [hcong, hval] at hid
    have h0 : a • (1 : TangentSpace (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one t)) = 0 := by
      rw [← mfderivWithin_projIcc_one (x := (0 : ℝ)) (y := 1) ht]
      exact (congrArg (a • ·) hv.symm).trans h1
    have h2 : a • (1 : TangentSpace (𝓡∂ 1) (⟨t, ht⟩ : Icc (0 : ℝ) 1)) = 0 := by
      have e : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := projIcc_of_mem _ ht
      rw [e] at h0
      exact h0
    have h3 := congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun p : Icc (0 : ℝ) 1 => (p : ℝ)) ⟨t, ht⟩) h2
    rw [map_smul, ← hid, map_zero] at h3
    exact (mul_one a).symm.trans h3
  subst ha
  simpa using congrArg Prod.snd hab'

/-- The segment across the interval stays in the interior between its ends. -/
theorem acrossCurve_mem_interior {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (acrossCurve t).proj.1 ∈ (𝓡∂ 1).interior (Icc (0 : ℝ) 1) :=
  Icc_isInteriorPoint_interior
    (by simpa [acrossCurve, projIcc_of_mem _ (Ioo_subset_Icc_self ht)] using ht)

/-- The segment across the interval is injective. -/
theorem acrossCurve_injective {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : (acrossCurve t).proj = (acrossCurve t').proj) : t = t' := by
  simpa [acrossCurve, projIcc_of_mem _ ht, projIcc_of_mem _ ht'] using congrArg (fun p => p.1.1) h

/-- The two ends of the interval lie on different components of its boundary. -/
theorem connectedComponentIn_boundary_Icc_ne :
    connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥ ≠
      connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊤ := fun hne => by
  have htop : (⊤ : Icc (0 : ℝ) 1) ∈
      connectedComponentIn ((𝓡∂ 1).boundary (Icc (0 : ℝ) 1)) ⊥ := by
    rw [hne]
    exact mem_connectedComponentIn (by simp [boundary_Icc])
  obtain ⟨q, hq, hq'⟩ := (isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).ordConnected.out
      ⟨⊥, mem_connectedComponentIn (by simp [boundary_Icc]), rfl⟩ ⟨⊤, htop, rfl⟩
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)
  have := connectedComponentIn_subset _ _ hq
  rw [boundary_Icc] at this
  rcases this with rfl | rfl <;> norm_num at hq'

end Skein.WebPicture

end
