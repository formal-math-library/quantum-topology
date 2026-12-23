/-
Tame perturbations on the reversed manifold.
-/
import Canon.Lemmas.MonopoleFloer.Reversal.Frame
import Canon.MonopoleFloer.Perturbation

/-!
# Tame perturbations on the reversed manifold

The norms of fields and paths do not see the signs of the frame, of the one-form and of the field.
So the opposite of a tame perturbation is tame for the opposite frame and field.

## Main result

* `MonopoleFloer.IsTame.reverse`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

section Norms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of the opposite of a map. -/
theorem frameDeriv_neg_map (i : Fin 3) (f : Y → V) : frameDeriv e i (-f) = -frameDeriv e i f :=
  funext fun y => congrArg (· (e i y)) (mfderiv_neg (I := 𝓡 3) (f := f) (x := y))

theorem derivNormSq_neg_map (l : ℕ) (f : Y → V) : derivNormSq e l (-f) = derivNormSq e l f := by
  induction l generalizing f with
  | zero => exact funext fun y => by simp [derivNormSq]
  | succ l ih => exact funext fun y => by simp [derivNormSq, frameDeriv_neg_map, ih]

theorem derivNormSq_neg_frame (l : ℕ) (f : Y → V) : derivNormSq (-e) l f = derivNormSq e l f := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    exact funext fun y => by simp [derivNormSq, frameDeriv_neg, derivNormSq_neg_map, ih]

end Norms

variable [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

section Frame

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

theorem fieldNorm_neg_frame : fieldNorm (-e) = fieldNorm e := by
  funext k x
  simp only [fieldNorm, derivNormSq_neg_frame, frameVolume_neg he]

theorem fieldInner_neg_frame : fieldInner (-e) = fieldInner e := by
  funext x y
  simp only [fieldInner, frameVolume_neg he]

theorem pathNormNat_neg_frame : pathNormNat (-e) = pathNormNat e := by
  funext k z
  simp only [pathNormNat, fieldNorm_neg_frame he]

theorem dualPathNorm_neg_frame : dualPathNorm (-e) = dualPathNorm e := by
  funext k z
  simp only [dualPathNorm, pathPairing, fieldInner_neg_frame he, pathNormNat_neg_frame he]

end Frame

/-- The pair with the signs `a` and `b`. -/
private def signs {Y : Type*} (a b : ℤˣ) (x : Field Y) : Field Y := (a • x.1, b • x.2)

private theorem mirror_eq {Y : Type*} : (mirror : Field Y → Field Y) = signs (-1) 1 :=
  funext fun x => by simp [mirror, signs]

private theorem neg_mirror_eq {Y : Type*} (x : Field Y) : -mirror x = signs 1 (-1) x :=
  Prod.ext (by simp [mirror, signs]) (by simp [mirror, signs])

section Signs

variable (a b : ℤˣ)

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem derivNormSq_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : ℕ)
    (f : Y → V) : derivNormSq e l (a • f) = derivNormSq e l f := by
  obtain rfl | rfl := Int.units_eq_one_or a
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, derivNormSq_neg_map]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
private theorem signs_vec (x : Field Y) : (fun i => signs a b (![x] i)) = ![signs a b x] :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
private theorem signs_sub (x y : Field Y) : signs a b x - signs a b y = signs a b (x - y) :=
  Prod.ext (smul_sub _ _ _).symm (smul_sub _ _ _).symm

private theorem fieldNorm_signs (k : ℕ) (x : Field Y) :
    fieldNorm e k (signs a b x) = fieldNorm e k x := by
  have h1 (l : ℕ) (i : Fin 3) : derivNormSq e l (fun p => (a • x.1) p i) =
      derivNormSq e l fun p => x.1 p i := derivNormSq_smul a l fun p => x.1 p i
  simp only [fieldNorm, signs, derivNormSq_smul, h1]

private theorem timeDeriv_signs {Y : Type*} (j : ℕ) (z : ℝ → Field Y) (t : ℝ) :
    timeDeriv j (fun t => signs a b (z t)) t = signs a b (timeDeriv j z t) := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · obtain rfl | rfl := Int.units_eq_one_or a <;> simp [timeDeriv, signs]
  · obtain rfl | rfl := Int.units_eq_one_or b <;> simp [timeDeriv, signs]

private theorem pathNormNat_signs (k : ℕ) (z : ℝ → Field Y) :
    pathNormNat e k (fun t => signs a b (z t)) = pathNormNat e k z := by
  simp only [pathNormNat, timeDeriv_signs, fieldNorm_signs]

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem isSmoothFamily_signs {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {z : P → Field Y} (hz : IsSmoothFamily z) : IsSmoothFamily fun p => signs a b (z p) := by
  refine ⟨?_, ?_⟩
  · obtain rfl | rfl := Int.units_eq_one_or a
    · simpa [signs] using hz.1
    · simpa [signs] using hz.1.neg
  · obtain rfl | rfl := Int.units_eq_one_or b
    · simpa [signs] using hz.2
    · simpa [signs] using hz.2.neg

private theorem fieldInner_signs (x y : Field Y) :
    fieldInner e (signs a b x) y = fieldInner e x (signs a b y) := by
  obtain rfl | rfl := Int.units_eq_one_or a <;> obtain rfl | rfl := Int.units_eq_one_or b <;>
    simp [fieldInner, signs]

private theorem dualPathNorm_signs (k : ℕ) (z : ℝ → Field Y) :
    dualPathNorm e k (fun t => signs a b (z t)) = dualPathNorm e k z := by
  have hs (x : Field Y) : signs a b (signs a b x) = x := by
    simp [signs, smul_smul]
  have key (z : ℝ → Field Y) : {r : ℝ | ∃ w : ℝ → Field Y, IsSmoothFamily w ∧ tsupport w ⊆ Ioo 0 1 ∧
      pathNormNat e k w ≤ 1 ∧ r = pathPairing e (fun t => signs a b (z t)) w} ⊆
        {r : ℝ | ∃ w : ℝ → Field Y, IsSmoothFamily w ∧ tsupport w ⊆ Ioo 0 1 ∧
          pathNormNat e k w ≤ 1 ∧ r = pathPairing e z w} := by
    rintro r ⟨w, h1, h2, h3, rfl⟩
    refine ⟨fun t => signs a b (w t), isSmoothFamily_signs a b h1, (closure_mono
      (Function.support_comp_subset (g := signs a b) (by simp [signs]) w)).trans h2,
        (pathNormNat_signs a b k w).trans_le h3, ?_⟩
    simp only [pathPairing, fieldInner_signs]
  refine congrArg sSup ((key z).antisymm ?_)
  have h1 := key fun t => signs a b (z t)
  simp only [hs] at h1
  exact h1

end Signs

section Extends

variable (q : Field Y → Field Y)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] in
private theorem fieldDerivative_reverse {m : ℕ} (hs : Fin m → Field Y) (x : Field Y) :
    fieldDerivative (reverse q) hs x =
      signs 1 (-1) (fieldDerivative q (fun i => signs (-1) 1 (hs i)) (signs (-1) 1 x)) := by
  induction m generalizing x with
  | zero => exact (neg_mirror_eq _).trans (by rw [mirror_eq]; rfl)
  | succ m ih =>
    have h1 (s : ℝ) : signs (-1) 1 (x + s • hs 0) = signs (-1) 1 x + s • signs (-1) 1 (hs 0) :=
      Prod.ext (by simp [signs]) (by simp [signs])
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp only [fieldDerivative, ih, h1]
      simp only [signs, one_smul]
      rfl
    · simp only [fieldDerivative, ih, h1]
      simp only [signs, Units.neg_smul, one_smul]
      exact deriv.fun_neg

private theorem extendsContinuously_reverse {k m : ℕ} {σ : Fin m → (ℝ → Field Y) → ℝ}
    {l : (ℝ → Field Y) → ℝ} (hσ : ∀ i a b z, σ i (fun t => signs a b (z t)) = σ i z)
    (hl : ∀ a b z, l (fun t => signs a b (z t)) = l z) (h : ExtendsContinuously e q k σ l) :
    ExtendsContinuously e (reverse q) k σ l := by
  have h1 (hs : Fin m → ℝ → Field Y) (z : ℝ → Field Y) : slicewiseDerivative (reverse q) hs z =
      fun t => signs 1 (-1) (slicewiseDerivative q (fun i t => signs (-1) 1 (hs i t))
        (fun t => signs (-1) 1 (z t)) t) := funext fun t => fieldDerivative_reverse q _ _
  have h2 (a b : ℤˣ) (z w : ℝ → Field Y) : (fun t => signs a b (z t)) - (fun t => signs a b (w t)) =
      fun t => signs a b ((z - w) t) := funext fun t => signs_sub a b (z t) (w t)
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := h.1 _ (isSmoothFamily_signs (-1) 1 hz)
    refine ⟨C, fun hs hhs => ?_⟩
    have h4 := hC _ fun i => isSmoothFamily_signs (-1) 1 (hhs i)
    rw [h1, hl]
    simpa only [hσ] using h4
  · have h4 := h.2 (fun i t => signs (-1) 1 (z i t)) (fun i => isSmoothFamily_signs (-1) 1 (hz i))
      (by simpa only [h2, pathNormNat_signs] using hc) ε hε
    filter_upwards [h4] with p hp hs hhs
    have h5 := hp _ fun i => isSmoothFamily_signs (-1) 1 (hhs i)
    rw [h1, h1, h2, hl]
    simpa only [hσ] using h5

end Extends

section Covariant

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x)

omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem spinorDeriv_smul (a : Fin 3 → ℝ) (d : ℤˣ) (ψ : Y → ℍ[ℝ]) (x : Y) (i : Fin 3) :
    SeibergWitten.spinorDeriv he u x a ((d • ψ) x) (fun i => frameDeriv e i (d • ψ) x) i =
      d • SeibergWitten.spinorDeriv he u x a (ψ x) (fun i => frameDeriv e i ψ x) i := by
  obtain rfl | rfl := Int.units_eq_one_or d
  · simp only [one_smul]
  · simp only [Units.neg_smul, one_smul, SeibergWitten.spinorDeriv, frameDeriv_neg_map,
      Pi.neg_apply, neg_mul, mul_neg, smul_neg]
    abel

private theorem covariantNormSq_neg (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (b d : ℤˣ)
    (w : ℝ → Field Y) :
    covariantNormSq he.neg (-u) c (fun t => -a t) (fun t => signs b d (w t)) =
      covariantNormSq he u c a w := by
  have h1 (x : Field Y) (y : Y) : ‖(signs b d x).2 y‖ = ‖x.2 y‖ := norm_units_zsmul d (x.2 y)
  have h2 (x : Field Y) (y : Y) (i : Fin 3) : (signs b d x).1 y i ^ 2 = x.1 y i ^ 2 := by
    obtain rfl | rfl := Int.units_eq_one_or b <;> simp [signs]
  have h3 (t : ℝ) (y : Y) : ‖deriv (fun s => (signs b d (w s)).2 y) t + (c t y / 2) •
      SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I ((signs b d (w t)).2 y)‖ =
        ‖deriv (fun s => (w s).2 y) t + (c t y / 2) •
          SeibergWitten.spinorSMul (SeibergWitten.direction he u y) Complex.I ((w t).2 y)‖ := by
    obtain rfl | rfl := Int.units_eq_one_or d
    · simp [signs]
    · rw [← norm_neg]
      simp [signs, SeibergWitten.spinorSMul, add_comm]
  have h4 (x : Field Y) (a : Fin 3 → ℝ) (y : Y) (i : Fin 3) :
      ‖SeibergWitten.spinorDeriv he.neg (-u) y (-a) ((signs b d x).2 y)
        (fun j => frameDeriv (-e) j (signs b d x).2 y) i‖ =
          ‖SeibergWitten.spinorDeriv he u y a (x.2 y) (fun j => frameDeriv e j x.2 y) i‖ := by
    rw [spinorDeriv_neg he, norm_neg]
    exact (congrArg norm (spinorDeriv_smul he u a d x.2 y i)).trans (norm_units_zsmul d _)
  have h5 (t : ℝ) (y : Y) (i : Fin 3) : deriv (fun s => (signs b d (w s)).1 y i) t ^ 2 =
      deriv (fun s => (w s).1 y i) t ^ 2 := by
    obtain rfl | rfl := Int.units_eq_one_or b <;> simp [signs]
  have h6 (x : Field Y) (y : Y) (i j : Fin 3) :
      frameDeriv (-e) j (fun p => (signs b d x).1 p i) y ^ 2 =
        frameDeriv e j (fun p => x.1 p i) y ^ 2 := by
    rw [frameDeriv_neg, Pi.neg_apply, neg_sq]
    obtain rfl | rfl := Int.units_eq_one_or b
    · simp [signs]
    · rw [← neg_sq (frameDeriv e j _ y), ← Pi.neg_apply, ← frameDeriv_neg_map]
      simp [signs, Pi.neg_def]
  simp only [covariantNormSq, frameVolume_neg he, direction_neg he, Pi.neg_apply, h1, h2, h3, h4,
    h5, h6]

end Covariant

variable [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] in
private theorem reverse_apply (x : Field Y) :
    reverse q x = signs 1 (-1) (q (signs (-1) 1 x)) :=
  fieldDerivative_reverse q (m := 0) ![] x

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
private theorem isSmoothField_signs (a b : ℤˣ) {x : Field Y} (hx : IsSmoothField x) :
    IsSmoothField (signs a b x) := by
  refine ⟨?_, ?_⟩
  · obtain rfl | rfl := Int.units_eq_one_or a
    · simpa [signs] using hx.1
    · simpa only [signs, Units.neg_smul, one_smul] using! hx.1.neg
  · obtain rfl | rfl := Int.units_eq_one_or b
    · simpa [signs] using hx.2
    · simpa only [signs, Units.neg_smul, one_smul] using! hx.2.neg

/-- **The opposite of a tame perturbation is tame** on the reversed manifold. -/
theorem IsTame.reverse (h : IsTame he u q) : IsTame he.neg (-u) (reverse q) where
  exists_gradient := by
    obtain ⟨f, hf, hf'⟩ := h.exists_gradient
    refine ⟨fun x => -f (signs (-1) 1 x), fun g hg x hx => ?_, fun x k hx hk => ?_⟩
    · have h1 := gaugeField_mirror he u g (mirror x)
      rw [mirror_mirror] at h1
      simp only [h1, ← mirror_eq, mirror_mirror]
      rw [hf g hg _ (by rw [mirror_eq]; exact isSmoothField_signs _ _ hx)]
    · have h1 := (hf' _ _ (isSmoothField_signs (-1) 1 hx) (isSmoothField_signs (-1) 1 hk)).neg
      have h2 (s : ℝ) : signs (-1) 1 (x + s • k) = signs (-1) 1 x + s • signs (-1) 1 k :=
        Prod.ext (by simp [signs]) (by simp [signs])
      have h3 (y : Field Y) : fieldInner e y (signs 1 (-1) k) =
          -fieldInner e y (signs (-1) 1 k) := by
        simp [fieldInner, signs, ← integral_neg, add_comm]
      simp only [h2]
      rwa [reverse_apply, fieldInner_neg_frame he, fieldInner_signs, h3]
  smooth n z hz := by
    simp only [reverse_apply]
    exact isSmoothFamily_signs _ _ (h.smooth n _ (isSmoothFamily_signs _ _ hz))
  smooth_sobolev k hk m := by
    have h1 := extendsContinuously_reverse q (fun _ a b z => pathNormNat_signs a b k z)
      (fun a b z => pathNormNat_signs a b k z) (h.smooth_sobolev k hk m)
    simpa only [ExtendsContinuously, pathNormNat_neg_frame he] using h1
  continuous_sobolev j hj := by
    have h1 := extendsContinuously_reverse q (fun _ a b z => pathNormNat_signs a b j z)
      (fun a b z => pathNormNat_signs a b j z) (h.continuous_sobolev j hj)
    simpa only [ExtendsContinuously, pathNormNat_neg_frame he] using h1
  derivative_sobolev k hk j hj m := by
    have h1 := extendsContinuously_reverse q (fun i a b z => i.cases (pathNormNat_signs a b j z)
      fun _ => pathNormNat_signs a b k z) (fun a b z => pathNormNat_signs a b j z)
        (h.derivative_sobolev k hk j hj m)
    simpa only [ExtendsContinuously, pathNormNat_neg_frame he] using h1
  derivative_sobolev_dual k hk j hj m := by
    have h1 := extendsContinuously_reverse q (fun i a b z => i.cases (dualPathNorm_signs a b j z)
      fun _ => pathNormNat_signs a b k z) (fun a b z => dualPathNorm_signs a b j z)
        (h.derivative_sobolev_dual k hk j hj m)
    simpa only [ExtendsContinuously, pathNormNat_neg_frame he, dualPathNorm_neg_frame he] using h1
  linear_bound := by
    obtain ⟨C, hC⟩ := h.linear_bound
    refine ⟨C, fun x hx => ?_⟩
    have h1 := hC _ (isSmoothField_signs (-1) 1 hx)
    rw [fieldNorm_neg_frame he, reverse_apply, fieldNorm_signs, frameVolume_neg he]
    simpa [signs] using h1
  covariant_bound c₀ a₀ hc ha := by
    obtain ⟨μ, hμ⟩ := h.covariant_bound c₀ (fun t => -a₀ t) hc ha.neg
    refine ⟨μ, fun c z hc' hz => ?_⟩
    have h1 := hμ c _ hc' (isSmoothFamily_signs (-1) 1 hz)
    have h2 : functionNormSq (-e) (c - c₀) = functionNormSq e (c - c₀) := by
      simp only [functionNormSq, frameDeriv_neg, Pi.neg_apply, neg_sq, frameVolume_neg he]
    rw [← covariantNormSq_neg he u c _ 1 (-1), ← covariantNormSq_neg he u c₀ _ (-1) 1, ← h2] at h1
    simp only [← reverse_apply] at h1
    convert h1 using 6 <;> simp [signs, neg_add_eq_sub]
  continuous_slice x hx hc := by
    have h1 := h.continuous_slice _ (fun i => isSmoothField_signs (-1) 1 (hx i))
    simp only [signs_sub, fieldNorm_signs, reverse_apply, fieldNorm_neg_frame he] at h1 hc ⊢
    exact h1 hc
  derivative_slice x hx := by
    obtain ⟨C, hC⟩ := h.derivative_slice _ (isSmoothField_signs (-1) 1 hx)
    refine ⟨C, fun k hk => ?_⟩
    have h1 := hC _ (isSmoothField_signs (-1) 1 hk)
    rw [fieldNorm_signs] at h1
    rwa [fieldNorm_neg_frame he, fieldDerivative_reverse, fieldNorm_signs, signs_vec]
  derivative_slice_continuous x hx hc ε hε := by
    have h1 := h.derivative_slice_continuous _ (fun i => isSmoothField_signs (-1) 1 (hx i))
    simp only [signs_sub, fieldNorm_signs, fieldDerivative_reverse, signs_vec,
      fieldNorm_neg_frame he] at h1 hc ⊢
    filter_upwards [h1 hc ε hε] with p hp k hk
    have h2 := hp _ (isSmoothField_signs (-1) 1 hk)
    rwa [fieldNorm_signs] at h2

end MonopoleFloer
