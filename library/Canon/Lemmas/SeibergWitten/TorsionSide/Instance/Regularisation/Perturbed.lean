/-
Data perturbed by exact forms supported away from the ends.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.Manifold.Integral.FrameVolumeIntegrable
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndForm
import Canon.Lemmas.SeibergWitten.Cylinder.EndGeneric.GaugeKernel
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Data perturbed away from the ends

Some compact set with interior misses the closure of the region of the ends.  Adding to every
perturbation of a datum the differential of one smooth one-form supported in a compact set away
from the ends gives a datum: the two-form stays closed, its pairing with the class does not
change, and on the ends nothing changes.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.PreData.addExact`: the perturbed datum.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_support_region`: room for the
  perturbations.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Quaternion Manifold MeasureTheory Module AlgebraicTopology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **A compact set with interior away from the ends.** -/
theorem exists_support_region [Nonempty P.carrier] :
    ∃ K U : Set P.carrier, IsCompact K ∧ IsOpen U ∧ U.Nonempty ∧ U ⊆ K ∧
      Disjoint K (closure {x | 0 < d.exhaustion x}) := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ closure {x | 0 < d.exhaustion x} := by
    set C := ⋃ i, P.torusEnd i '' {p | 0 ≤ p.2} with hC
    have hsub : closure {x | 0 < d.exhaustion x} ⊆ C :=
      closure_minimal (fun x hx => by
        obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 hx
        exact mem_iUnion.2 ⟨i, p, hp.le, rfl⟩)
        (isClosed_iUnion_of_finite P.isClosed_image_torusEnd)
    rcases isEmpty_or_nonempty (Fin P.numEnds) with h | ⟨⟨i⟩⟩
    · exact ⟨Classical.arbitrary _, fun hx => by simpa [hC] using hsub hx⟩
    · refine ⟨P.torusEnd i (((1 : Circle), (1 : Circle)), -1), fun hx => ?_⟩
      obtain ⟨j, q, hq, hqe⟩ := mem_iUnion.1 (hsub hx)
      obtain rfl : j = i := by
        by_contra hji
        exact disjoint_left.1 (P.disjoint_torusEnd hji) ⟨q, hqe⟩ ⟨_, rfl⟩
      rw [(P.isOpenEmbedding_torusEnd j).injective hqe] at hq
      exact absurd hq (by norm_num)
  obtain ⟨K, hK, hzK, hKc⟩ := exists_compact_subset isClosed_closure.isOpen_compl hz
  exact ⟨K, interior K, hK, isOpen_interior, ⟨z, hzK⟩, interior_subset,
    disjoint_compl_left.mono_left hKc⟩

/-- The form with the components of the differential of `c`. -/
private def exactForm (c : P.carrier → Fin 3 → ℝ) : P.TwoForm :=
  frameTwoForm d.isFrame fun x k => frameCurl d.isFrame (fun i y => c y i) k x

variable {K : Set P.carrier} {c : P.carrier → Fin 3 → ℝ}

/-- The differential vanishes outside the support. -/
private theorem exactForm_eq_zero (hK : IsCompact K) (hc0 : ∀ x ∉ K, c x = 0) {x : P.carrier}
    (hx : x ∉ K) : exactForm d c x = 0 := by
  have h : ∀ k, frameCurl d.isFrame (fun i y => c y i) k x = 0 := fun k => by
    rw [frameCurl_congr d.isFrame (μ' := fun _ _ => (0 : ℝ)) (fun l => by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [hc0 y hy]) k]
    simp [frameCurl, FrameHodge.frameDeriv_constant]
  simp [exactForm, frameTwoForm, h]
  rfl

/-- The pairing of the differential with a closed one-form vanishes. -/
private theorem integral_mul_frameCurl_eq_zero (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c)
    (hs : HasCompactSupport c) {a : P.carrier → Fin 3 → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    (hcl : ∀ k x, frameCurl d.isFrame (fun i y => a y i) k x = 0) :
    ∫ x, ∑ k, a x k * frameCurl d.isFrame (fun i y => c y i) k x ∂frameVolume d.frame = 0 := by
  rw [integral_sum_mul_frameCurl_of_hasCompactSupport d.isFrame ha hc hs]
  simp [hcl]

/-- **The perturbed datum**: the differential of `c`, which vanishes on the ends, is added to
every perturbation. -/
def addExact (hK : IsCompact K) (hKd : Disjoint K {x | 0 < d.exhaustion x})
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) (hc0 : ∀ x ∉ K, c x = 0) : P.PreData b :=
  { d with
    form := fun u => d.form u + exactForm d c
    form_conjugate := fun p q h => congrArg (· + exactForm d c) (d.form_conjugate p q h)
    form_eq := fun h u => congrArg (· + exactForm d c) (d.form_eq h u)
    isSmoothForm_form := fun u => (d.isSmoothForm_form u).add <|
      isSmoothForm_frameTwoForm d.isFrame
        (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi d.isFrame hc))
    integral_form := fun u w hw hws => by
      have := isLocallyFiniteMeasure_frameVolume d.isFrame
      have hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x i => frameDeriv d.frame i w x :=
        FrameHodge.contMDiff_frameDeriv_pi d.isFrame hw
      have he : ∀ i : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
          fun x => d.form u x ![d.frame (i + 1) x, d.frame (i + 2) x] := fun i =>
        (d.isSmoothForm_form u).contMDiff_apply_vectorFields
          (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
          (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
      have hcc := FrameHodge.contMDiff_frameCurl_pi d.isFrame hc
      have hdw : ∀ i, HasCompactSupport fun x => frameDeriv d.frame i w x := fun i =>
        hasCompactSupport_frameDeriv d.frame i hws
      have hsplit : (fun x => ∑ i : Fin 3, frameDeriv d.frame i w x *
          (d.form u + exactForm d c) x ![d.frame (i + 1) x, d.frame (i + 2) x]) = fun x =>
          ∑ i : Fin 3, frameDeriv d.frame i w x *
              d.form u x ![d.frame (i + 1) x, d.frame (i + 2) x] +
            ∑ i : Fin 3, frameDeriv d.frame i w x *
              frameCurl d.isFrame (fun l y => c y l) i x := funext fun x => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_add]
        refine congrArg (frameDeriv d.frame i w x * ·) ?_
        exact congrArg (d.form u x ![d.frame (i + 1) x, d.frame (i + 2) x] + ·)
          (frameTwoForm_apply_succ d.isFrame _ x i)
      rw [hsplit, integral_add, d.integral_form u w hw hws,
        d.integral_mul_frameCurl_eq_zero hc (HasCompactSupport.intro hK hc0) hd
          (fun k x => frameCurl_frameDeriv d.isFrame hw k x), add_zero]
      · exact integrable_finsetSum _ fun i _ =>
          ((contMDiff_pi_space.1 hd i).continuous.mul
            (he i).continuous).integrable_of_hasCompactSupport (hdw i).mul_right
      · exact integrable_finsetSum _ fun i _ =>
          ((contMDiff_pi_space.1 hd i).continuous.mul
            (contMDiff_pi_space.1 hcc i).continuous).integrable_of_hasCompactSupport
              (hdw i).mul_right
    chamber := fun hP u hu => by
      have := P.compactSpace_of_numEnds_eq_zero hP
      have := isLocallyFiniteMeasure_frameVolume d.isFrame
      refine (d.chamber hP u hu).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      refine congrArg (d.periods j * ·) ?_
      have ha : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
          fun x => angularForm (𝓡 3) (d.circleMap j) x fun _ => d.frame i x :=
        contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j)
      have he : ∀ η : P.TwoForm, IsSmoothForm (𝓡 3) η → Integrable (fun x => ∑ i : Fin 3,
          angularForm (𝓡 3) (d.circleMap j) x (fun _ => d.frame i x) *
            η x ![d.frame (i + 1) x, d.frame (i + 2) x]) (frameVolume d.frame) := fun η hη =>
        integrable_finsetSum _ fun i _ => ((ha i).continuous.mul
          (hη.contMDiff_apply_vectorFields
            (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)
            (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame _)).continuous)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hX : IsSmoothForm (𝓡 3) (exactForm d c) := isSmoothForm_frameTwoForm d.isFrame
        (contMDiff_pi_space.1 (FrameHodge.contMDiff_frameCurl_pi d.isFrame hc))
      rw [integral_wedgeOne_eq_integral_frameVolume (𝓡 3) P.orientation d.isFrame d.orientation_eq
          _ _ (he _ (d.isSmoothForm_form u)),
        integral_wedgeOne_eq_integral_frameVolume (𝓡 3) P.orientation d.isFrame d.orientation_eq
          _ _ (he _ ((d.isSmoothForm_form u).add hX))]
      simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, mul_add, Finset.sum_add_distrib]
      rw [integral_add (he _ (d.isSmoothForm_form u)) (he _ hX), left_eq_add]
      simp only [exactForm, frameTwoForm_apply_succ]
      exact d.integral_mul_frameCurl_eq_zero hc (HasCompactSupport.of_compactSpace _)
        (contMDiff_pi_space.2 ha) fun k x =>
          frameCurl_angularForm d.isFrame (d.contMDiff_circleMap j)
            (d.isWindingHom_circleMap j).2.1 k x
    finite_form := fun r => by
      rw [← image_image (· + exactForm d c) d.form]
      exact (d.finite_form r).image _
    reference_equation := fun x hx => by
      have h0 : exactForm d c x = 0 :=
        exactForm_eq_zero d hK hc0 fun h => disjoint_left.1 hKd h hx
      have hval : (d.form d.endField + exactForm d c) x = d.form d.endField x := by
        rw [Pi.add_apply, h0, add_zero]
      simpa only [seibergWittenAt, hval] using d.reference_equation x hx }

/-- Its perturbations. -/
@[simp]
theorem addExact_form (hK : IsCompact K) (hKd : Disjoint K {x | 0 < d.exhaustion x})
    (hc : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c) (hc0 : ∀ x ∉ K, c x = 0) (u : P.Field) :
    (d.addExact hK hKd hc hc0).form u = d.form u +
      frameTwoForm d.isFrame fun x k => frameCurl d.isFrame (fun i y => c y i) k x :=
  rfl

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
