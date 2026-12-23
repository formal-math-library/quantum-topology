/-
Bounds along the ends of a regular datum.
-/
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ConstantSolution
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.FrameShift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Bounds along the ends

On an end of a regular datum the field, the forms of the circle maps and the frame are constant
along the end in its coordinates, and the coordinates of the torus run over a compact set.  So
the direction, its derivatives, the structure functions and the forms are bounded on the whole
manifold, although it is not compact.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.reference_eq`: the reference on the ends.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_bound_of_translation`: functions constant
  along the ends are bounded.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_bound_direction_frameDeriv`: the direction.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_bound_structureFunction`: the frame.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_bound_angularForm`: the forms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- **The reference on the ends** is the constant solution. -/
theorem reference_eq {x : P.carrier} (hx : 0 < d.exhaustion x) :
    d.reference x = (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0) := by
  refine Prod.ext (d.reference_spinor x hx) ?_
  have hfst : ∀ i, (frameDeriv d.frame i d.reference x).1 = 0 := fun i => by
    have hev : (fun y => (d.reference y).1) =ᶠ[𝓝 x]
        fun _ => ((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]) := by
      filter_upwards [d.isRotatedFlatRegion.isOpen.mem_nhds hx] with y hy
      exact d.reference_spinor y hy
    have h1 := frameDeriv_clm_apply d.frame i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (d.contMDiff_reference.mdifferentiableAt (by simp) (x := x))
    refine h1.symm.trans ?_
    show frameDeriv d.frame i (fun y => (d.reference y).1) x = 0
    rw [frameDeriv, hev.mfderiv_eq, mfderiv_const]
    rfl
  have hJ : (d.reference x, fun i => frameDeriv d.frame i d.reference x) =
      ((((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), (d.reference x).2),
        fun i => ((0 : ℍ[ℝ]), (frameDeriv d.frame i d.reference x).2)) :=
    Prod.ext (Prod.ext (d.reference_spinor x hx) rfl) (funext fun i => Prod.ext (hfst i) rfl)
  have heq := d.reference_equation x hx
  rw [hJ] at heq
  exact d.isRotatedFlatRegion.snd_eq_zero_of_dirac_eq_zero d.isEndField.contMDiff
    d.isEndField.ne_zero hx (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 d.strength_pos).ne')
    (congrArg Prod.fst heq)

/-- The direction of the field is smooth. -/
theorem contMDiff_direction_endField :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction d.isFrame d.endField) :=
  contMDiff_direction d.isFrame _ d.isEndField.contMDiff d.isEndField.ne_zero

/-- The entries of the turning matrix are at most one. -/
theorem abs_axisTurn_le (x : P.carrier) (k l : Fin 3) :
    |axisTurn (direction d.isFrame d.endField x) k l| ≤ 1 := by
  have h := norm_direction_le_one d.isFrame d.endField x
  have h' : ∀ i, |direction d.isFrame d.endField x i| ≤ 1 := fun i =>
    (norm_le_pi_norm (direction d.isFrame d.endField x) i).trans h
  fin_cases k <;> fin_cases l <;> simp [axisTurn, h']

/-- The turning matrix of the field is inverted by its transpose. -/
theorem sum_axisTurn_smul_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {x : P.carrier}
    (hx : 0 < d.exhaustion x) (v : Fin 3 → V) (k : Fin 3) :
    ∑ m, axisTurn (direction d.isFrame d.endField x) m k •
      ∑ l, axisTurn (direction d.isFrame d.endField x) m l • v l = v k := by
  have ho := mul_eq_one_comm.1 (axisTurn_orthogonal (d.direction_two x hx)
    (d.isRotatedFlatRegion.sum_direction_sq x hx)).1
  have ho' : ∀ l, ∑ m, axisTurn (direction d.isFrame d.endField x) m k *
      axisTurn (direction d.isFrame d.endField x) m l = (1 : Matrix (Fin 3) (Fin 3) ℝ) k l :=
    fun l => by simpa [Matrix.mul_apply] using congrFun (congrFun ho k) l
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ho']
  simp [Matrix.one_apply]

/-- An end in its coordinates is differentiable. -/
theorem mdifferentiableAt_endMap (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) :
    MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (d.endCoord i)) y := by
  by_contra h
  have h2 := d.mfderiv_endMap i y hy 2
  rw [mfderiv_zero_of_not_mdifferentiableAt h, flatField_two] at h2
  exact (d.isFrame.linearIndependent (mem_univ _)).ne_zero 2 h2.symm

/-- The derivatives of a function on an end are those along the turned fields. -/
theorem fderiv_comp_endMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P.carrier → V} (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (P.endMap i (d.endCoord i) y)) (k : Fin 3) :
    fderiv ℝ (fun z => f (P.endMap i (d.endCoord i) z)) y (Pi.single k 1) =
      ∑ l, axisTurn (direction d.isFrame d.endField (P.endMap i (d.endCoord i) y)) k l •
        frameDeriv d.frame l f (P.endMap i (d.endCoord i) y) := by
  set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] V :=
    mfderiv (𝓡 3) 𝓘(ℝ, V) f (P.endMap i (d.endCoord i) y)
  have hcomp := mfderiv_comp y hf (d.mdifferentiableAt_endMap i hy)
  rw [mfderiv_eq_fderiv] at hcomp
  refine (DFunLike.congr_fun hcomp (Pi.single k 1 : Fin 3 → ℝ)).trans ?_
  refine (congrArg D (d.mfderiv_endMap i y hy k)).trans ?_
  simp only [flatField]
  exact (map_sum D _ _).trans (Finset.sum_congr rfl fun l _ => map_smul D _ _)

/-- A function without derivative along the last coordinate is constant along the end. -/
theorem eq_of_frameDeriv_two_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P.carrier → V} (hf : ∀ x, 0 < d.exhaustion x → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x)
    (h2 : ∀ x, 0 < d.exhaustion x → frameDeriv d.frame 2 f x = 0) (i : Fin P.numEnds)
    {y : Fin 3 → ℝ} (hy : 0 < y 2) {t : ℝ} (ht : 0 < t) :
    f (P.endMap i (d.endCoord i) (Function.update y 2 t)) = f (P.endMap i (d.endCoord i) y) := by
  set g : ℝ → V := fun s => f (P.endMap i (d.endCoord i) (Function.update y 2 s))
  have hd : ∀ s > 0, HasDerivAt g 0 s := fun s hs => by
    have hys : 0 < (Function.update y 2 s) 2 := by simpa using hs
    have hpos : 0 < d.exhaustion (P.endMap i (d.endCoord i) (Function.update y 2 s)) := by
      rwa [d.exhaustion_endMap i hys]
    have hfd : DifferentiableAt ℝ (fun z => f (P.endMap i (d.endCoord i) z))
        (Function.update y 2 s) :=
      mdifferentiableAt_iff_differentiableAt.1
        ((hf _ hpos).comp _ (d.mdifferentiableAt_endMap i hys))
    have h := hfd.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update (i := (2 : Fin 3)) y s)
    rw [d.fderiv_comp_endMap i hys (hf _ hpos) 2] at h
    simp [axisTurn, Fin.sum_univ_three, h2 _ hpos] at h
    exact h
  have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero (f := g) isPreconnected_Ioi
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) (x := t) (y := y 2) ht hy
  simpa [g, Function.update_eq_self] using hconst

/-- **Functions constant along the ends are bounded.** -/
theorem exists_bound_of_translation {V : Type*} [NormedAddCommGroup V] {f : P.carrier → V}
    (hf : Continuous f)
    (h : ∀ i, ∀ (y : Fin 3 → ℝ), 0 < y 2 → ∀ t, 0 < t →
      f (P.endMap i (d.endCoord i) (Function.update y 2 t)) = f (P.endMap i (d.endCoord i) y)) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := ((d.isCompact_le 1).image hf.norm).bddAbove
  refine ⟨B, fun x => ?_⟩
  by_cases hx : d.exhaustion x ≤ 1
  · exact hB ⟨x, hx, rfl⟩
  obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq (x := x) (by linarith [not_le.1 hx])
  rw [← h i y hy 1 one_pos]
  refine hB ⟨_, ?_, rfl⟩
  show d.exhaustion _ ≤ 1
  rw [d.exhaustion_endMap i (by simp)]
  simp

/-- A function constant along the ends has derivatives constant along them. -/
theorem fderiv_comp_endMap_update {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : P.carrier → V}
    (h : ∀ i, ∀ (y : Fin 3 → ℝ), 0 < y 2 → ∀ t, 0 < t →
      f (P.endMap i (d.endCoord i) (Function.update y 2 t)) = f (P.endMap i (d.endCoord i) y))
    (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) {t : ℝ} (ht : 0 < t) :
    fderiv ℝ (fun z => f (P.endMap i (d.endCoord i) z)) (Function.update y 2 t) =
      fderiv ℝ (fun z => f (P.endMap i (d.endCoord i) z)) y := by
  set g : (Fin 3 → ℝ) → V := fun z => f (P.endMap i (d.endCoord i) z)
  set a : Fin 3 → ℝ := (t - y 2) • Pi.single 2 1
  have hupd : ∀ (z : Fin 3 → ℝ) (c : ℝ),
      z + c • (Pi.single 2 1 : Fin 3 → ℝ) = Function.update z 2 (z 2 + c) := fun z c => by
    funext k
    fin_cases k <;> simp [Function.update]
  have hev : (fun z => g (z + a)) =ᶠ[𝓝 y] g := by
    have h1 : ∀ᶠ z in 𝓝 y, 0 < z 2 + (t - y 2) :=
      ((continuous_apply 2).add continuous_const).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (by simpa using ht))
    filter_upwards [h1, (isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz hz2
    show g (z + a) = g z
    rw [show z + a = Function.update z 2 (z 2 + (t - y 2)) from hupd z _]
    exact h i z hz2 _ hz
  have h3 := hev.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp_add_right] at h3
  rwa [show y + a = Function.update y 2 t from (hupd y _).trans (by simp)] at h3

/-- The direction is constant along the ends. -/
theorem direction_endMap_update (i : Fin P.numEnds) {y : Fin 3 → ℝ} (hy : 0 < y 2) {t : ℝ}
    (ht : 0 < t) :
    direction d.isFrame d.endField (P.endMap i (d.endCoord i) (Function.update y 2 t)) =
      direction d.isFrame d.endField (P.endMap i (d.endCoord i) y) :=
  d.eq_of_frameDeriv_two_eq_zero
    (fun _ _ => d.contMDiff_direction_endField.mdifferentiableAt (by simp))
    d.isRotatedFlatRegion.frameDeriv_direction i hy ht

/-- **The derivatives of the direction are bounded.** -/
theorem exists_bound_direction_frameDeriv :
    ∃ B : ℝ, ∀ x k, ‖frameDeriv d.frame k (direction d.isFrame d.endField) x‖ ≤ B := by
  have hdir := d.contMDiff_direction_endField
  have hc : ∀ k, Continuous (frameDeriv d.frame k (direction d.isFrame d.endField)) := fun k =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame k).continuous hdir
      (by simp)
  have key : ∀ k, ∃ B : ℝ, ∀ x, ‖frameDeriv d.frame k (direction d.isFrame d.endField) x‖ ≤ B := by
    intro k
    refine d.exists_bound_of_translation (hc k) fun i y hy t ht => ?_
    set n : P.carrier → Fin 3 → ℝ := direction d.isFrame d.endField
    have hy' : 0 < (Function.update y 2 t) 2 := by simpa using ht
    have hval : ∀ z : Fin 3 → ℝ, 0 < z 2 →
        frameDeriv d.frame k n (P.endMap i (d.endCoord i) z) =
          ∑ m, axisTurn (n (P.endMap i (d.endCoord i) z)) m k •
            fderiv ℝ (fun w => n (P.endMap i (d.endCoord i) w)) z (Pi.single m 1) := fun z hz => by
      have hx : 0 < d.exhaustion (P.endMap i (d.endCoord i) z) := by rwa [d.exhaustion_endMap i hz]
      simp only [d.fderiv_comp_endMap i hz (hdir.mdifferentiableAt (by simp))]
      exact (d.sum_axisTurn_smul_sum hx (fun l => frameDeriv d.frame l n _) k).symm
    rw [hval y hy, hval _ hy',
      show n (P.endMap i (d.endCoord i) (Function.update y 2 t)) = _ from
        d.direction_endMap_update i hy ht,
      d.fderiv_comp_endMap_update (f := n) (fun i y hy t ht => d.direction_endMap_update i hy ht)
        i hy ht]
  choose B hB using key
  obtain ⟨k₀, hk₀⟩ := Finite.exists_max B
  exact ⟨B k₀, fun x k => (hB k x).trans (hk₀ k)⟩

/-- The derivatives of the turning matrix are bounded by those of the direction. -/
theorem abs_frameDeriv_axisTurn_le {B : ℝ} {x : P.carrier}
    (hB : ∀ k, ‖frameDeriv d.frame k (direction d.isFrame d.endField) x‖ ≤ B) (k a c : Fin 3) :
    |frameDeriv d.frame k (fun y => axisTurn (direction d.isFrame d.endField y) a c) x| ≤ B := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (direction d.isFrame d.endField) x :=
    d.contMDiff_direction_endField.mdifferentiableAt (by simp)
  have h1 : ∀ m, |frameDeriv d.frame k (fun y => direction d.isFrame d.endField y m) x| ≤ B :=
    fun m => by
      have e : frameDeriv d.frame k (fun y => direction d.isFrame d.endField y m) x =
          frameDeriv d.frame k (direction d.isFrame d.endField) x m :=
        frameDeriv_clm_apply d.frame k (ContinuousLinearMap.proj (R := ℝ) m) hd
      rw [e]
      exact (norm_le_pi_norm _ m).trans (hB k)
  have h2 : ∀ m, |frameDeriv d.frame k (fun y => -direction d.isFrame d.endField y m) x| ≤ B :=
    fun m => by
      have e : frameDeriv d.frame k (fun y => -direction d.isFrame d.endField y m) x =
          -frameDeriv d.frame k (direction d.isFrame d.endField) x m :=
        frameDeriv_clm_apply d.frame k (-ContinuousLinearMap.proj (R := ℝ) m) hd
      rw [e, abs_neg]
      exact (norm_le_pi_norm _ m).trans (hB k)
  have h0 : ∀ r : ℝ, |frameDeriv d.frame k (fun _ => r) x| ≤ B := fun r => by
    rw [frameDeriv, mfderiv_const]
    exact (abs_zero (α := ℝ)).le.trans ((norm_nonneg _).trans (hB k))
  fin_cases a <;> fin_cases c <;> simp [axisTurn] <;>
    first | exact h0 _ | exact h1 _ | exact h2 _

/-- **The structure functions are bounded.** -/
theorem exists_bound_structureFunction :
    ∃ B : ℝ, ∀ x i j k, |structureFunction d.isFrame i j k x| ≤ B := by
  obtain ⟨D, hD⟩ := d.exists_bound_direction_frameDeriv
  have hc : Continuous fun x => ∑ i, ∑ j, ∑ k, |structureFunction d.isFrame i j k x| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ =>
        (contMDiff_structureFunction d.isFrame i j k).continuous.abs
  obtain ⟨B, hB⟩ := ((d.isCompact_le 0).image hc).bddAbove
  refine ⟨max B (30 * D), fun x i j k => ?_⟩
  by_cases hx : d.exhaustion x ≤ 0
  · refine le_trans ?_ ((hB (mem_image_of_mem _ hx)).trans (le_max_left _ _))
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, ∑ k,
      |structureFunction d.isFrame i j k x|) (fun _ _ => by positivity) (Finset.mem_univ i))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k,
      |structureFunction d.isFrame i j k x|) (fun _ _ => by positivity) (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => |structureFunction d.isFrame i j k x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  replace hx : 0 < d.exhaustion x := not_le.1 hx
  refine le_trans ?_ (le_max_right B (30 * D))
  set U := {x | 0 < d.exhaustion x}
  have h := d.isRotatedFlatRegion
  set T : P.carrier → Matrix (Fin 3) (Fin 3) ℝ := fun y =>
    axisTurn (direction d.isFrame d.endField y)
  set f : Fin 3 → P.Field := flatField d.isFrame d.endField
  have hT : ∀ a c, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun y => T y a c) x := fun a c =>
    ((h.contMDiffOn_axisTurn a c).contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf : ∀ l, MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun y => (⟨y, f l y⟩ : TangentBundle (𝓡 3) P.carrier)) x := fun l => by
    have hs : ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, f l y⟩ : TangentBundle (𝓡 3) P.carrier)) U :=
      ContMDiffOn.sum_section fun m _ => (h.contMDiffOn_axisTurn l m).smul_section
        ((d.isFrame.contMDiffOn m).mono (subset_univ U))
    exact (hs.contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hrec : ∀ a, d.frame a =ᶠ[𝓝 x] fun y => ∑ l, T y l a • f l y := fun a => by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    exact (d.sum_axisTurn_smul_sum hy (fun m => d.frame m y) a).symm
  have hcoeff : ∀ l m, d.isFrame.coeff m x (f l x) = T x l m := fun l m =>
    coeff_sum_smul d.isFrame x (fun p => T x l p) m
  have hbr := (hrec i).mlieBracket_vectorField_eq (hrec j) (I := 𝓡 3)
  replace hbr := hbr.trans (mlieBracket_sum_fun_smul_right (I := 𝓡 3) Finset.univ
    (fun y => ∑ l, T y l i • f l y) (g := fun l y => T y l j) (Y := f) (fun l => hT l j) hf)
  have hl : ∀ l, VectorField.mlieBracket (𝓡 3) (fun y => ∑ p, T y p i • f p y) (f l) x =
      ∑ m, -(mvfderiv (𝓡 3) (fun y => T y m i) x (f l x) • f m x) := fun l => by
    refine (mlieBracket_sum_fun_smul_left (I := 𝓡 3) Finset.univ (f l)
      (f := fun m y => T y m i) (X := f) (fun m => hT m i) hf).trans
      (Finset.sum_congr rfl fun m _ => ?_)
    rw [h.mlieBracket_flatField x hx, smul_zero, add_zero]
  simp only [hl] at hbr
  have hval : ∀ (a l : Fin 3) (v : TangentSpace (𝓡 3) x) (c : Fin 3 → ℝ),
      v = ∑ p, c p • d.frame p x → (∀ p, |c p| ≤ 1) →
        |mvfderiv (𝓡 3) (fun y => T y a l) x v| ≤ 3 * D := fun a l v c hv hc => by
    have e : mvfderiv (𝓡 3) (fun y => T y a l) x v =
        ∑ p, c p * frameDeriv d.frame p (fun y => T y a l) x := by
      rw [hv, map_sum]
      exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (smul_eq_mul _ _)
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
      (le_of_eq (by simp : ∑ _p : Fin 3, D = 3 * D)))
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc p)).trans
      (d.abs_frameDeriv_axisTurn_le (hD x) p a l)
  have hi : ∀ a l, |mvfderiv (𝓡 3) (fun y => T y a l) x (∑ p, T x p i • f p x)| ≤ D := by
    intro a l
    have : ∑ p, T x p i • f p x = d.frame i x := (hrec i).eq_of_nhds.symm
    rw [this]
    exact d.abs_frameDeriv_axisTurn_le (hD x) i a l
  have hfl : ∀ a l p, |mvfderiv (𝓡 3) (fun y => T y a l) x (f p x)| ≤ 3 * D := fun a l p =>
    hval a l _ (fun q => T x p q) rfl fun q => d.abs_axisTurn_le x p q
  have hc1 : ∀ a l, |T x a l| ≤ 1 := fun a l => d.abs_axisTurn_le x a l
  have hterm : ∀ l, |d.isFrame.coeff k x
      (mvfderiv (𝓡 3) (fun y => T y l j) x (∑ p, T x p i • f p x) • f l x +
        T x l j • ∑ m, -(mvfderiv (𝓡 3) (fun y => T y m i) x (f l x) • f m x))| ≤ 10 * D := by
    intro l
    have h4 := hi l j
    simp only [map_sum, map_smul, smul_eq_mul] at h4
    simp only [map_add, map_smul, map_sum, map_neg, smul_eq_mul, hcoeff, Finset.sum_neg_distrib]
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD x 0)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg]
    have h1 : |∑ m, mvfderiv (𝓡 3) (fun y => T y m i) x (f l x) * T x m k| ≤ 9 * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
        (le_of_eq (by simp; ring : ∑ _m : Fin 3, 3 * D = 9 * D)))
      rw [abs_mul]
      exact (mul_le_mul (hfl m i l) (hc1 m k) (abs_nonneg _) (by linarith)).trans (mul_one _).le
    exact (add_le_add (mul_le_mul h4 (hc1 l k) (abs_nonneg _) hD0)
      (mul_le_mul (hc1 l j) h1 (abs_nonneg _) zero_le_one)).trans
        (le_of_eq (by ring : D * 1 + 1 * (9 * D) = 10 * D))
  show |d.isFrame.coeff k x (VectorField.mlieBracket (𝓡 3) (d.frame i) (d.frame j) x)| ≤ _
  rw [hbr, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => hterm l).trans ?_)
  simp
  linarith

/-- The forms on the turned fields. -/
theorem angularForm_flatField (j : Fin n) (x : P.carrier) (k : Fin 3) :
    angularForm (𝓡 3) (d.circleMap j) x (fun _ => flatField d.isFrame d.endField k x) =
      ∑ m, axisTurn (direction d.isFrame d.endField x) k m *
        angularForm (𝓡 3) (d.circleMap j) x (fun _ => d.frame m x) := by
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (2 * Real.pi)⁻¹ • (Complex.imCLM ∘L
    (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ (d.circleMap j x)) ∘L
      (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (d.circleMap j) x)))
  exact ((map_sum L _ _).trans (Finset.sum_congr rfl fun m _ =>
    (map_smul L _ _).trans (smul_eq_mul _ _)))

/-- In the turned fields the forms have vanishing derivatives on the ends. -/
theorem frameDeriv_angularForm_flatField {x : P.carrier} (hx : 0 < d.exhaustion x) (j : Fin n)
    (k l : Fin 3) :
    frameDeriv d.frame l (fun y => ∑ m, axisTurn (direction d.isFrame d.endField y) k m *
      angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame m y)) x = 0 := by
  set g : P.carrier → ℝ := fun y => ∑ m, axisTurn (direction d.isFrame d.endField y) k m *
    angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame m y)
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) g x :=
    ((contMDiffOn_finsetSum fun m _ => (d.isRotatedFlatRegion.contMDiffOn_axisTurn k m).mul
      (contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) m).contMDiffOn).contMDiffAt
        (d.isRotatedFlatRegion.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨i, y, hy, rfl⟩ := d.exists_endMap_eq hx
  obtain ⟨a, -, ha⟩ := d.exists_angularForm_eq i j
  have hlin : ∀ z, g z =
      angularForm (𝓡 3) (d.circleMap j) z (fun _ => flatField d.isFrame d.endField k z) :=
    fun z => (d.angularForm_flatField j z k).symm
  have hev : (fun z => g (P.endMap i (d.endCoord i) z)) =ᶠ[𝓝 y] fun _ => a k := by
    filter_upwards [(isOpen_Ioi.preimage (continuous_apply 2)).mem_nhds hy] with z hz
    rw [hlin, ha z hz k]
  have h0 : ∀ m, ∑ p, axisTurn (direction d.isFrame d.endField (P.endMap i (d.endCoord i) y)) m p •
      frameDeriv d.frame p g (P.endMap i (d.endCoord i) y) = 0 := fun m => by
    rw [← d.fderiv_comp_endMap i hy hg m, hev.fderiv_eq, fderiv_fun_const]
    rfl
  have h := d.sum_axisTurn_smul_sum hx
    (fun p => frameDeriv d.frame p g (P.endMap i (d.endCoord i) y)) l
  simp only [h0, smul_zero, Finset.sum_const_zero] at h
  exact h.symm

/-- **The forms and their derivatives along the frame are bounded.** -/
theorem exists_bound_angularForm : ∃ B : ℝ, ∀ x j k,
    |angularForm (𝓡 3) (d.circleMap j) x (fun _ => d.frame k x)| ≤ B ∧
      ∀ l, |frameDeriv d.frame l
        (fun y => angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame k y)) x| ≤ B := by
  obtain ⟨D, hD⟩ := d.exists_bound_direction_frameDeriv
  set θ : Fin n → Fin 3 → P.carrier → ℝ := fun j k y =>
    angularForm (𝓡 3) (d.circleMap j) y (fun _ => d.frame k y)
  have hθ : ∀ j k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (θ j k) := fun j k =>
    contMDiff_angularForm_frame d.isFrame (d.contMDiff_circleMap j) k
  have hflat : ∀ (j : Fin n) {x : P.carrier}, 0 < d.exhaustion x → ∀ k, θ j k x =
      ∑ p, axisTurn (direction d.isFrame d.endField x) p k *
        ∑ m, axisTurn (direction d.isFrame d.endField x) p m * θ j m x := fun j x hx k => by
    exact (d.sum_axisTurn_smul_sum hx (fun m => θ j m x) k).symm
  have key : ∀ j k, ∃ B : ℝ, ∀ x, |θ j k x| ≤ B := fun j k =>
    d.exists_bound_of_translation (hθ j k).continuous fun i y hy t ht => by
      obtain ⟨a, -, ha⟩ := d.exists_angularForm_eq i j
      have hval : ∀ z : Fin 3 → ℝ, 0 < z 2 → θ j k (P.endMap i (d.endCoord i) z) =
          ∑ p, axisTurn (direction d.isFrame d.endField (P.endMap i (d.endCoord i) z)) p k * a p :=
        fun z hz => by
          rw [hflat j (by rwa [d.exhaustion_endMap i hz]) k]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← ha z hz p, d.angularForm_flatField]
      rw [hval y hy, hval _ (by simpa using ht), d.direction_endMap_update i hy ht]
  choose B hB using key
  have hc : Continuous fun x => ∑ j, ∑ k, ∑ l, |frameDeriv d.frame l (θ j k) x| :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun l _ => (continuous_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame l).continuous (hθ j k) (by simp)).abs
  obtain ⟨C, hC⟩ := ((d.isCompact_le 0).image hc).bddAbove
  set S : ℝ := ∑ j, ∑ k, |B j k| with hS
  have hBS : ∀ j k x, |θ j k x| ≤ S := fun j k x => (hB j k x).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun k => |B j k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun j => ∑ k, |B j k|)
        (fun _ _ => by positivity) (Finset.mem_univ j))))
  refine ⟨max S (max C (9 * (|D| * S))), fun x j k =>
    ⟨(hBS j k x).trans (le_max_left _ _), fun l => ?_⟩⟩
  by_cases hx : d.exhaustion x ≤ 0
  · refine le_trans ?_ ((hC (mem_image_of_mem _ hx)).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k, ∑ l,
      |frameDeriv d.frame l (θ j k) x|) (fun _ _ => by positivity) (Finset.mem_univ j))
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l,
      |frameDeriv d.frame l (θ j k) x|) (fun _ _ => by positivity) (Finset.mem_univ k))
    exact Finset.single_le_sum (f := fun l => |frameDeriv d.frame l (θ j k) x|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  replace hx : 0 < d.exhaustion x := not_le.1 hx
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  set g : Fin 3 → P.carrier → ℝ := fun p y =>
    ∑ m, axisTurn (direction d.isFrame d.endField y) p m * θ j m y
  have hd : ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (g p) x := fun p =>
    ((contMDiffOn_finsetSum fun m _ => (d.isRotatedFlatRegion.contMDiffOn_axisTurn p m).mul
      (hθ j m).contMDiffOn).contMDiffAt
        (d.isRotatedFlatRegion.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hT : ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
      (fun y => axisTurn (direction d.isFrame d.endField y) p k) x := fun p =>
    ((d.isRotatedFlatRegion.contMDiffOn_axisTurn p k).contMDiffAt
      (d.isRotatedFlatRegion.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hev : θ j k =ᶠ[𝓝 x]
      fun y => ∑ p, axisTurn (direction d.isFrame d.endField y) p k * g p y := by
    filter_upwards [d.isRotatedFlatRegion.isOpen.mem_nhds hx] with y hy
    exact hflat j hy k
  have hder : frameDeriv d.frame l (θ j k) x = ∑ p,
      frameDeriv d.frame l (fun y => axisTurn (direction d.isFrame d.endField y) p k) x *
        g p x := by
    rw [frameDeriv, hev.mfderiv_eq]
    show frameDeriv d.frame l (fun y => ∑ p, _) x = _
    have hm : ∀ p, MDifferentiableAt (𝓡 3) 𝓘(ℝ)
        (fun y => axisTurn (direction d.isFrame d.endField y) p k * g p y) x := fun p =>
      (hT p).mul (hd p)
    simp only [Fin.sum_univ_three]
    have h01 : MDifferentiableAt (𝓡 3) 𝓘(ℝ)
        (fun y => axisTurn (direction d.isFrame d.endField y) 0 k * g 0 y +
          axisTurn (direction d.isFrame d.endField y) 1 k * g 1 y) x := (hm 0).add (hm 1)
    rw [frameDeriv_fun_add d.frame l h01 (hm 2),
      frameDeriv_fun_add d.frame l (hm 0) (hm 1), frameDeriv_fun_mul d.frame l (hT 0) (hd 0),
      frameDeriv_fun_mul d.frame l (hT 1) (hd 1), frameDeriv_fun_mul d.frame l (hT 2) (hd 2),
      d.frameDeriv_angularForm_flatField hx j 0 l, d.frameDeriv_angularForm_flatField hx j 1 l,
      d.frameDeriv_angularForm_flatField hx j 2 l]
    simp [g, Fin.sum_univ_three]
  rw [hder]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => ?_).trans
    (le_of_eq (by simp; ring : ∑ _p : Fin 3, |D| * (3 * S) = 9 * (|D| * S))))
  rw [abs_mul]
  refine mul_le_mul ((d.abs_frameDeriv_axisTurn_le (hD x) l p k).trans (le_abs_self D)) ?_
    (abs_nonneg _) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
    (le_of_eq (by simp : ∑ _m : Fin 3, S = 3 * S)))
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.abs_axisTurn_le x p m)).trans (hBS j m x)

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
