/-
The holomorphic strips of a sheared family of complex structures on the symmetric square of two
planes.
-/
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.BigonPairs
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.PairIndex
import Canon.Lemmas.Supplements.HeegaardFloer.TwoPlanes.PairMultiplicity
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# The strips of a sheared family

For a real polynomial `q` the complex structures `(v, w) ↦ (i v, i w + 2 i c v̄)` with `c` the value
of `q` at the bigon make up a family over the strip.  Its strips from `{-1, 1}` to `{1, -1}` between
the real axes and the punctured circles correspond to the roots of `q - 1` between `-1` and `1`.
-/

noncomputable section

open Set Metric Complex HeegaardFloer FloerAnalysis SymmetricProductSpace Polynomial
open scoped Manifold ContDiff ComplexConjugate Real

namespace Supplements.TwoPlanes

open BigonPairs

theorem bigonStrip_stripCoordinate {z : ℂ} (hz : ‖z‖ < 1) :
    Orientation.bigonStrip (stripCoordinate z, stripTime z) = bigonMap z := by
  have h1 : stripCoordinate z = (stripInv z).re := (re_stripInv z).symm
  have h2 : stripTime z = (stripInv z).im := by
    have h : stripInv z = -I * log (halfPlanePoint z) / π := by
      rw [stripInv, div_eq_div_iff (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
        (by exact_mod_cast Real.pi_ne_zero)]
      linear_combination ((π : ℂ) * log (halfPlanePoint z)) * I_mul_I
    rw [h, div_ofReal_im, neg_mul, neg_im, I_mul_im, log_re]
    rfl
  have h := Orientation.bigonMap_stripPoint (p := ((stripInv z).re, (stripInv z).im))
    ⟨⟨(re_stripInv_pos hz).le, (re_stripInv_lt_one hz).le⟩, mem_univ _⟩
  rw [Orientation.stripPoint_eq_stripMap] at h
  simp only [re_add_im] at h
  rw [stripMap_stripInv hz, diskExtension, dif_pos (mem_closedBall_zero_iff.2 hz.le)] at h
  rw [h1, h2]
  exact (congrFun h 0).symm

/-- The family of the polynomial `q`. -/
def strips (q : ℝ[X]) : ℝ → ℝ → ∀ x : SymmetricProductSpace (ℂ ⊕ ℂ) 2,
    TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 2 → ℂ) x :=
  family fun s t => aeval (Orientation.bigonStrip (s, t)) q

theorem isAlmostComplexFamily_strips (q : ℝ[X]) :
    IsAlmostComplexFamily 𝓘(ℝ, Fin 2 → ℂ) (strips q) :=
  isAlmostComplexFamily_family (((Polynomial.contDiff_aeval q ∞).restrict_scalars ℝ).comp_contDiffOn
    Orientation.contDiffOn_bigonStrip)

theorem bigonStrip_eq_tanh (s t : ℝ) :
    Orientation.bigonStrip (s, t) = tanh (π / 4 * (t + I * (1 - s))) := by
  set x : ℂ := π / 4 * (t + I * (1 - s)) with hx
  have h : Orientation.halfExp (Orientation.endCoord (s, t)) = exp (-x) * exp (-x) := by
    rw [← exp_add, Orientation.halfExp, Orientation.endCoord, hx]
    ring_nf
  have h1 : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [Orientation.bigonStrip, Orientation.bigonFunction, h, tanh_eq_sinh_div_cosh, sinh, cosh,
    div_div_div_cancel_right₀ two_ne_zero, ← mul_div_mul_left _ _ (exp_ne_zero x), mul_sub, mul_add,
    ← mul_assoc, h1, mul_one, one_mul]

/-- The family in the coordinates of the two planes. -/
theorem strips_place (q : ℝ[X]) (s t : ℝ) (p v : Fin 2 → ℂ) :
    strips q s t (place p) (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p v) =
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p
        ![I * v 0, I * v 1 + 2 * I * aeval (tanh (π / 4 * (t + I * (1 - s)))) q * conj (v 0)] := by
  rw [← bigonStrip_eq_tanh, ← shear_apply]
  exact family_place _ s t p v

theorem injective_mfderiv_place (p : Fin 2 → ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord (place p) :=
    (contMDiffOn_coord.contMDiffAt (isClopen_range_place.isOpen.mem_nhds
      (mem_range_self p))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place p :=
    (contMDiff_place p).mdifferentiableAt (by simp)
  have h3 := mfderiv_comp p h1 h2
  rw [show coord ∘ place = id from funext coord_place, mfderiv_id] at h3
  exact fun v v' h => (DFunLike.congr_fun h3 v).trans ((congrArg (mfderiv 𝓘(ℝ, Fin 2 → ℂ)
    𝓘(ℝ, Fin 2 → ℂ) coord (place p)) h).trans (DFunLike.congr_fun h3 v').symm)

/-- The equation of the family at a disk of pairs. -/
theorem equation_iff {q : ℝ[X]} {w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)} {z : ℂ} (hz : ‖z‖ < 1)
    (hw : DifferentiableAt ℝ (values w) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension (pairDisk w)) z I =
        strips q (stripCoordinate z) (stripTime z) (diskExtension (pairDisk w) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension (pairDisk w)) z (1 : ℂ)) ↔
      fderiv ℝ (values w) z I = shear (coefficient q z) (fderiv ℝ (values w) z 1) := by
  have hU : diskExtension (pairDisk w) = place ∘ values w := funext diskExtension_pairDisk
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place (values w z) :=
    (contMDiff_place _).mdifferentiableAt (by simp)
  have h3 : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension (pairDisk w)) z v =
      mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) place (values w z) (fderiv ℝ (values w) z v) :=
    fun v => by
      rw [hU]
      exact (DFunLike.congr_fun (mfderiv_comp z h2 hw.mdifferentiableAt) v).trans (by
        rw [mfderiv_eq_fderiv]; rfl)
  rw [h3, h3, show diskExtension (pairDisk w) z = place (values w z) from congrFun hU z, strips,
    family_place, bigonStrip_stripCoordinate hz]
  exact (injective_mfderiv_place _).eq_iff

/-- The sheared equation of a pair of functions says that the first and a change of the second are
holomorphic. -/
theorem sheared_iff {u v c : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) (hc : DifferentiableAt ℂ c z) :
    (fderiv ℝ u z I = I * fderiv ℝ u z 1 ∧
      fderiv ℝ v z I = I * fderiv ℝ v z 1 + 2 * I * c z * conj (fderiv ℝ u z 1)) ↔
      DifferentiableAt ℂ u z ∧ DifferentiableAt ℂ (fun z => v z + c z * conj (u z)) z := by
  have hc' := hc.restrictScalars ℝ
  have hcu : HasFDerivAt (fun z => conj (u z)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ u z)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hu.hasFDerivAt
  have hd : HasFDerivAt (fun z => v z + c z * conj (u z)) _ z :=
    hv.hasFDerivAt.add (hc'.hasFDerivAt.mul hcu)
  have h1 := (differentiableAt_complex_iff_differentiableAt_real.1 hc).2
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hu, smul_eq_mul]
  refine and_congr_right fun h => ?_
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hd.differentiableAt,
    hd.fderiv]
  simp only [smul_eq_mul, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply, h, h1, map_mul,
    conj_I]
  constructor
  · intro h2
    rw [h2]
    ring
  · intro h2
    linear_combination h2

/-- A disk of pairs solves the equation of the family at a point exactly when its two functions
solve the sheared one. -/
theorem equation_iff_differentiableAt {q : ℝ[X]} {w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)} {z : ℂ}
    (hz : ‖z‖ < 1) (hw : ∀ k, DifferentiableAt ℝ (diskExtension (w k)) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension (pairDisk w)) z I =
        strips q (stripCoordinate z) (stripTime z) (diskExtension (pairDisk w) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (diskExtension (pairDisk w)) z (1 : ℂ)) ↔
      DifferentiableAt ℂ (diskExtension (w 0)) z ∧ DifferentiableAt ℂ
        (fun z => diskExtension (w 1) z + coefficient q z * conj (diskExtension (w 0) z)) z := by
  rw [equation_iff hz (differentiableAt_pi.2 hw), ← sheared_iff (hw 0) (hw 1)
    (differentiableOn_coefficient.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))),
    show values w = fun z k => diskExtension (w k) z from rfl, fderiv_pi hw, funext_iff,
    Fin.forall_fin_two]
  rfl

/-- The two functions of a root of `q - 1`, as disks of the plane. -/
def solutionPair (q : ℝ[X]) (r : Ioo (-1 : ℝ) 1) : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ) :=
  ![⟨fun z => first r z, (continuousOn_first (abs_lt.2 r.2)).comp_continuous
      continuous_subtype_val fun z => z.2⟩,
    ⟨fun z => second q r z, (continuousOn_second (abs_lt.2 r.2)).comp_continuous
      continuous_subtype_val fun z => z.2⟩]

/-- The strip of a root of `q - 1`. -/
def solution (q : ℝ[X]) (r : Ioo (-1 : ℝ) 1) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ℂ ⊕ ℂ) 2) := pairDisk (solutionPair q r)

variable {q : ℝ[X]}

theorem diskExtension_solutionPair {r : Ioo (-1 : ℝ) 1} :
    EqOn (diskExtension (solutionPair q r 0)) (first r) (ball 0 1) ∧
      EqOn (diskExtension (solutionPair q r 1)) (second q r) (ball 0 1) :=
  ⟨fun _ hz => dif_pos (ball_subset_closedBall hz), fun _ hz => dif_pos (ball_subset_closedBall hz)⟩

theorem contDiffOn_solutionPair {r : Ioo (-1 : ℝ) 1} (k : Fin 2) :
    ContDiffOn ℝ ∞ (diskExtension (solutionPair q r k)) (ball 0 1) := by
  have hr := abs_lt.2 r.2
  have h1 : ContDiffOn ℝ ∞ (first r) (ball 0 1) :=
    ((differentiableOn_first hr).contDiffOn isOpen_ball).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ ∞ (coefficient q) (ball 0 1) :=
    (differentiableOn_coefficient.contDiffOn isOpen_ball).restrict_scalars ℝ
  have h3 : ContDiffOn ℝ ∞ (fun z => second q r z + coefficient q z * conj (first r z))
      (ball 0 1) := (differentiableOn_second.contDiffOn isOpen_ball).restrict_scalars ℝ
  fin_cases k
  · exact h1.congr diskExtension_solutionPair.1
  · exact (h3.sub (h2.mul (conjCLE.contDiff.comp_contDiffOn h1))).congr fun z hz =>
      (diskExtension_solutionPair.2 hz).trans (add_sub_cancel_right _ _).symm

theorem mem_arc_of_im_nonneg {w : ℂ} (h : ‖w‖ = 1 ∧ 0 ≤ w.im) : w ∈ arc :=
  ⟨h.1, fun h' => by
    have := h.2
    rw [h'] at this
    norm_num at this⟩

theorem isWhitneyDisk_solution {r : Ioo (-1 : ℝ) 1} (hq : q.eval (r : ℝ) = 1) :
    IsWhitneyDisk (torus (copies line)) (torus (copies arc)) (place ![-1, 1]) (place ![1, -1])
      (solution q r) := by
  have hr := abs_lt.2 r.2
  refine isWhitneyDisk_pairDisk.2 fun k => ?_
  fin_cases k
  · exact ⟨fun z hz => (congrArg (first r) hz).trans (first_neg_I hr),
      fun z hz => (congrArg (first r) hz).trans (first_I hr),
      fun z hz hre => im_first hz hre, fun z hz hre => mem_arc_of_im_nonneg (norm_first hr hz hre)⟩
  · exact ⟨fun z hz => (congrArg (second q r) hz).trans (second_neg_I hr hq),
      fun z hz => (congrArg (second q r) hz).trans (second_I hr hq),
      fun z hz hre => im_second hz hre,
      fun z hz hre => mem_arc_of_im_nonneg (norm_second hr hq hz hre)⟩

/-- The two functions of a strip of the family solve the sheared equation. -/
theorem differentiableAt_of_mem {Tα Tβ : Set (SymmetricProductSpace (ℂ ⊕ ℂ) 2)}
    {x y : SymmetricProductSpace (ℂ ⊕ ℂ) 2} {φ : WhitneyClass Tα Tβ x y}
    {w : Fin 2 → C(closedBall (0 : ℂ) 1, ℂ)}
    (h : pairDisk w ∈ continuationModuli 𝓘(ℝ, Fin 2 → ℂ) (strips q) Tα Tβ x y φ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (diskExtension (w 0)) z ∧ DifferentiableAt ℂ
      (fun z => diskExtension (w 1) z + coefficient q z * conj (diskExtension (w 0) z)) z := by
  obtain ⟨-, -, -, hsm, heq⟩ := h
  have hU := (hsm.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) coord
      (diskExtension (pairDisk w) z) := by
    rw [diskExtension_pairDisk]
    exact (contMDiffOn_coord.contMDiffAt (isClopen_range_place.isOpen.mem_nhds
      (mem_range_self (values w z)))).mdifferentiableAt (by simp)
  have h := (hc.comp z hU).differentiableAt
  rw [show coord ∘ diskExtension (pairDisk w) = values w from funext fun z => by
    rw [Function.comp_apply, diskExtension_pairDisk]; exact coord_place _] at h
  exact (equation_iff_differentiableAt (mem_ball_zero_iff.1 hz) (differentiableAt_pi.1 h)).1
    (heq z hz)

/-- **The strips of the family** correspond to the roots of `q - 1` between `-1` and `1`. -/
theorem continuationModuli_strips (φ : WhitneyClass (torus (copies line)) (torus (copies arc))
    (place ![-1, 1]) (place ![1, -1])) :
    continuationModuli 𝓘(ℝ, Fin 2 → ℂ) (strips q) (torus (copies line)) (torus (copies arc))
      (place ![-1, 1]) (place ![1, -1]) φ = solution q '' {r | q.eval (r : ℝ) = 1} := by
  ext U
  constructor
  · intro h
    obtain ⟨-, hW, -⟩ := id h
    obtain ⟨w, rfl⟩ := exists_eq_pairDisk hW
    have hWk := isWhitneyDisk_pairDisk.1 hW
    obtain ⟨hα0, hβ0, hm0, hp0⟩ := PlaneModel.boundary_of_isWhitneyDisk (hWk 0)
    obtain ⟨hα1, hβ1, hm1, hp1⟩ := PlaneModel.boundary_of_isWhitneyDisk (hWk 1)
    obtain ⟨r, hr, hq, hsol⟩ := exists_eq_first_second (q := q)
      (PlaneModel.continuousOn_diskExtension (w 0)) (PlaneModel.continuousOn_diskExtension (w 1))
      (fun z hz => (differentiableAt_of_mem h hz).1.differentiableWithinAt)
      (fun z hz => (differentiableAt_of_mem h hz).2.differentiableWithinAt)
      (fun z hz hre => ⟨hα0 z hz hre, hα1 z hz hre⟩)
      (fun z hz hre => ⟨hβ0 z hz hre, hβ1 z hz hre⟩) hm0 hp0 hm1 hp1
    refine ⟨⟨r, abs_lt.1 hr⟩, hq, ?_⟩
    rw [solution]
    congr 1
    funext k
    ext1 z
    have h := hsol z z.2
    simp only [PlaneModel.diskExtension_of_mem _ z.2] at h
    fin_cases k
    exacts [h.1.symm, h.2.symm]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨isAlmostComplexFamily_strips q, isWhitneyDisk_solution hr,
      (subsingleton_whitneyClass _ _).elim _ _, ?_, fun z hz => ?_⟩
    · have h : ContDiffOn ℝ ∞ (values (solutionPair q r)) (ball 0 1) :=
        contDiffOn_pi.2 contDiffOn_solutionPair
      exact (contMDiff_place.comp_contMDiffOn h.contMDiffOn).congr fun z _ =>
        diskExtension_pairDisk z
    · have hr' := abs_lt.2 r.2
      obtain ⟨h0, h1⟩ := diskExtension_solutionPair (q := q) (r := r)
      have hn := isOpen_ball.mem_nhds hz
      refine (equation_iff_differentiableAt (mem_ball_zero_iff.1 hz) fun k =>
        ((contDiffOn_solutionPair k).contDiffAt hn).differentiableAt (by simp)).2
          ⟨((differentiableOn_first hr').differentiableAt hn).congr_of_eventuallyEq
            (Filter.eventually_of_mem hn h0),
          ((differentiableOn_second (q := q) (r := r)).differentiableAt hn).congr_of_eventuallyEq
            (Filter.eventually_of_mem hn fun z hz => ?_)⟩
      simp only [h0 hz, h1 hz]

/-- In the opposite direction there is no strip. -/
theorem continuationModuli_strips_reversed (φ : WhitneyClass (torus (copies line))
    (torus (copies arc)) (place ![1, -1]) (place ![-1, 1])) :
    continuationModuli 𝓘(ℝ, Fin 2 → ℂ) (strips q) (torus (copies line)) (torus (copies arc))
      (place ![1, -1]) (place ![-1, 1]) φ = ∅ := by
  refine eq_empty_of_forall_notMem fun U h => ?_
  obtain ⟨-, hW, -⟩ := id h
  obtain ⟨w, rfl⟩ := exists_eq_pairDisk hW
  exact PlaneModel.not_differentiableOn_of_isWhitneyDisk_reversed (isWhitneyDisk_pairDisk.1 hW 0)
    fun z hz => (differentiableAt_of_mem h hz).1.differentiableWithinAt

/-- With the two tori exchanged there is no strip. -/
theorem continuationModuli_strips_exchanged (φ : WhitneyClass (torus (copies arc))
    (torus (copies line)) (place ![-1, 1]) (place ![1, -1])) :
    continuationModuli 𝓘(ℝ, Fin 2 → ℂ) (strips q) (torus (copies arc)) (torus (copies line))
      (place ![-1, 1]) (place ![1, -1]) φ = ∅ := by
  refine eq_empty_of_forall_notMem fun U h => ?_
  obtain ⟨-, hW, -⟩ := id h
  obtain ⟨w, rfl⟩ := exists_eq_pairDisk hW
  obtain ⟨hm, hp, hα, hβ⟩ := isWhitneyDisk_pairDisk.1 hW 0
  have hneg : MapsTo Neg.neg (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun z hz => by
    simpa using hz
  have hext : ∀ (z : ℂ) (hz : -z ∈ closedBall (0 : ℂ) 1),
      diskExtension (w 0) (-z) = w 0 ⟨-z, hz⟩ := fun z hz => PlaneModel.diskExtension_of_mem _ hz
  have hball : ∀ z : ℂ, ‖z‖ = 1 → -z ∈ closedBall (0 : ℂ) 1 := fun z hz => by simp [hz]
  refine ModelDisk.not_bigon_reversed (f := fun z => diskExtension (w 0) (-z))
    ((PlaneModel.continuousOn_diskExtension (w 0)).comp continuous_neg.continuousOn hneg)
    (fun z hz => ?_) (fun z hz hre => ?_) (fun z hz hre => ?_) ?_ ?_
  · exact ((differentiableAt_of_mem h (z := -z) (by simpa using hz)).1.comp z
      differentiableAt_id.neg).differentiableWithinAt
  · rw [hext z (hball z hz)]
    exact hβ _ (by simpa using hz) (by simpa using hre)
  · rw [hext z (hball z hz)]
    exact hα _ (by simpa using hz) (by simpa using hre)
  · rw [hext _ (hball _ (by simp))]
    exact hp _ (by simp)
  · rw [hext _ (hball _ (by simp))]
    exact hm _ rfl

theorem solution_injective : Function.Injective (solution q) := fun r r' h => by
  have h0 : place (fun k => solutionPair q r k ⟨1, by simp⟩) =
      place fun k => solutionPair q r' k ⟨1, by simp⟩ := DFunLike.congr_fun h _
  have h1 := congrFun (place_injective h0) 0
  have h2 : ∀ r : Ioo (-1 : ℝ) 1, solutionPair q r 0 ⟨1, by simp⟩ = ((-r : ℝ) : ℂ) := fun r => by
    change first r 1 = _
    rw [first, ModelDisk.bigonMap_one]
    simp
  rw [h2, h2] at h1
  exact Subtype.ext (neg_injective (ofReal_injective h1))

/-- The number of the strips is that of the roots. -/
theorem ncard_solution :
    (solution q '' {r | q.eval (r : ℝ) = 1}).ncard =
      {r : ℝ | r ∈ Ioo (-1 : ℝ) 1 ∧ q.eval r = 1}.ncard := by
  rw [ncard_image_of_injective _ solution_injective,
    ← ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext r
  exact ⟨fun ⟨s, hs, h⟩ => h ▸ ⟨s.2, hs⟩, fun h => ⟨⟨r, h.1⟩, h.2, rfl⟩⟩

end Supplements.TwoPlanes
