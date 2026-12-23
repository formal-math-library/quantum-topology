/-
Monopoles of a regular datum tend to the constant solution along the ends.
-/
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange
import Canon.Lemmas.SeibergWitten.Cylinder.ConjugationLimit.Ball
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.End
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.EndLimit
import Canon.Lemmas.SeibergWitten.FrameRotation.Quaternion
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# The limit of a monopole along the ends

Let the perturbation of a field be `r ⋆` its direction on the ends.  Far out on an end the
direction of the field is that of the datum, so a monopole of it is one of the flat end, and its
spinor is within a square integrable function of the constant one.  Hence, by the decay on half
necks, `|α|²` tends to `4 r` and `|β|²` to zero along the end, in whatever gauge.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_forall_close`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold}

/-- The periods of an end in its coordinates. -/
private def periodSet (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  range fun k : ℤ × ℤ => A.symm ![(k.1 : ℝ), k.2, 0]

/-- The periods lie along the torus, are discrete and have a bounded fundamental domain. -/
private theorem periodSet_spec {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hA : ∀ z, A z 2 = z 2) :
    (∀ l ∈ periodSet A, l 2 = 0) ∧
      (∃ ρ > 0, ∀ l ∈ periodSet A, ‖l‖ < ρ → l = 0) ∧
      ∃ R, ∀ x : Fin 3 → ℝ, ∃ l ∈ periodSet A, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R := by
  have h2 : ∀ z, A.symm z 2 = z 2 := fun z => by
    conv_rhs => rw [← A.apply_symm_apply z]
    exact (hA _).symm
  set C := ‖(A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖
  have hC : 0 ≤ C := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨?_, ⟨(C + 1)⁻¹, by positivity, ?_⟩,
    ‖(A.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖, fun x => ?_⟩
  · rintro _ ⟨k, rfl⟩
    show A.symm ![(k.1 : ℝ), k.2, 0] 2 = 0
    rw [h2]
    rfl
  · rintro _ ⟨k, rfl⟩ hk
    change ‖A.symm ![(k.1 : ℝ), k.2, 0]‖ < (C + 1)⁻¹ at hk
    show A.symm ![(k.1 : ℝ), k.2, 0] = 0
    have h1 : ‖(![(k.1 : ℝ), k.2, 0] : Fin 3 → ℝ)‖ < 1 := by
      refine lt_of_le_of_lt (le_of_eq_of_le (by rw [ContinuousLinearEquiv.coe_coe,
        A.apply_symm_apply]) ((A : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).le_opNorm _)) ?_
      calc C * ‖A.symm ![(k.1 : ℝ), k.2, 0]‖ ≤ (C + 1) * ‖A.symm ![(k.1 : ℝ), k.2, 0]‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (C + 1)⁻¹ := mul_lt_mul_of_pos_left hk (by linarith)
        _ = 1 := mul_inv_cancel₀ (by linarith)
    have h0 := (norm_le_pi_norm (![(k.1 : ℝ), k.2, 0] : Fin 3 → ℝ) 0).trans_lt h1
    have h1' := (norm_le_pi_norm (![(k.1 : ℝ), k.2, 0] : Fin 3 → ℝ) 1).trans_lt h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      ← Int.cast_abs] at h0 h1'
    have e0 : k.1 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h0)
    have e1 : k.2 = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1')
    rw [show (![(k.1 : ℝ), k.2, 0] : Fin 3 → ℝ) = 0 by simp [e0, e1]]
    exact map_zero _
  · set z := A (Function.update x 2 0)
    have hz : z 2 = 0 := (hA _).trans (Function.update_self _ _ _)
    refine ⟨_, ⟨(-⌊z 0⌋, -⌊z 1⌋), rfl⟩, ?_⟩
    set w : Fin 3 → ℝ := ![Int.fract (z 0), Int.fract (z 1), 0]
    have hsum : Function.update x 2 0 + A.symm ![((-⌊z 0⌋ : ℤ) : ℝ), ((-⌊z 1⌋ : ℤ) : ℝ), 0] =
        A.symm w := by
      rw [← A.symm_apply_apply (Function.update x 2 0), ← map_add]
      congr 1
      funext j
      fin_cases j <;> simp [w, hz, Int.fract, z, sub_eq_add_neg]
    have hw : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      fin_cases j <;>
        simp [w, abs_of_nonneg (Int.fract_nonneg (z 0)), abs_of_nonneg (Int.fract_nonneg (z 1)),
          (Int.fract_lt_one _).le]
    have hb : ∀ j, |A.symm w j| ≤ ‖(A.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))‖ := fun j =>
      (norm_le_pi_norm (A.symm w) j).trans
        (((A.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).le_opNorm w).trans
          (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) hw))
    have e : ∀ j : Fin 3, j ≠ 2 →
        (x + A.symm ![((-⌊z 0⌋ : ℤ) : ℝ), ((-⌊z 1⌋ : ℤ) : ℝ), 0]) j = A.symm w j := fun j hj => by
      rw [← hsum, Pi.add_apply, Pi.add_apply, Function.update_of_ne hj]
    exact ⟨by rw [e 0 (by decide)]; exact hb 0, by rw [e 1 (by decide)]; exact hb 1⟩

variable {e : Fin 3 → P.Field} {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- An end in linear coordinates is periodic. -/
private theorem endMap_add_period_linear (i : Fin P.numEnds) (A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))
    (k : ℤ × ℤ) (y : Fin 3 → ℝ) :
    P.endMap i A (y + A.symm ![(k.1 : ℝ), k.2, 0]) = P.endMap i A y := by
  have h : ∀ (n : ℤ) (t : ℝ), Circle.exp (2 * Real.pi * (t + n)) = Circle.exp (2 * Real.pi * t) :=
    fun n t => Circle.exp_eq_exp.2 ⟨n, by ring⟩
  simp [endMap, endCollar, torusCover, h]

/-- Where two fields have the same direction nearby the equations are the same. -/
private theorem seibergWittenAt_eq_of_direction {u v : P.Field} {x : P.carrier}
    (h : direction he u =ᶠ[𝓝 x] direction he v) (η : P.TwoForm)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    seibergWittenAt he u η x J = seibergWittenAt he v η x J := by
  have h1 : ∀ i, frameDeriv e i (direction he u) x = frameDeriv e i (direction he v) x := fun i =>
    frameDeriv_congr_germ i h
  have h2 : ∀ i, frameDeriv e i (fun y => imQ (direction he u y)) x =
      frameDeriv e i (fun y => imQ (direction he v y)) x := fun i =>
    frameDeriv_congr_germ i (h.fun_comp imQ)
  refine Prod.ext ?_ (funext fun k => ?_)
  · simp only [seibergWittenAt, dirac, spinorDeriv, h.self_of_nhds, h2]
  · simp only [seibergWittenAt, curvature, h.self_of_nhds, h1]

/-- **Along the ends a monopole tends to the constant solution**: its spinor has `|α|²` close to
`4 r` and `|β|²` close to zero for the direction of its field. -/
theorem exists_forall_close {τ : P.carrier → ℝ} (hτ : Continuous τ)
    {u₀ : P.Field} (hu₀ : IsEndField he u₀ u₀)
    (hflat₀ : IsRotatedFlatRegion he u₀ {x | 0 < τ x})
    {A : Fin P.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hA : ∀ i z, A i z 2 = z 2)
    (hτA : ∀ i y, 0 < y 2 → τ (P.endMap i (A i) y) = y 2)
    (hcover : ∀ x, 0 < τ x → ∃ i y, 0 < y 2 ∧ P.endMap i (A i) y = x)
    (hAd : ∀ i (y : Fin 3 → ℝ), 0 < y 2 → ∀ k,
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (A i)) y (Pi.single k 1) =
        flatField he u₀ k (P.endMap i (A i) y))
    (hAdense : ∀ i, Dense (range fun k : ℤ × ℤ => (A i).symm ![(k.1 : ℝ), k.2, 0] 1))
    {r : ℝ} (hr : 0 < r) {η : P.TwoForm}
    (hη : ∀ x, 0 < τ x → ∀ k, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u₀ x k)
    {R : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hR : ∀ x, 0 < τ x → (R x).1 = ((2 * √r : ℝ) : ℍ[ℝ]))
    {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField he u₀ u) (hf : IsEndMonopole he u η R f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ x, T < τ x →
      |‖(f x).1‖ ^ 2 - normalBetaSq (direction he u x) (f x).1 - 4 * r| ≤ ε ∧
        normalBetaSq (direction he u x) (f x).1 ≤ ε := by
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  obtain ⟨T₁, hT₁⟩ := (hK.image hτ).bddAbove
  set T₀ := max T₁ 0
  have hdir : ∀ x, T₀ < τ x →
      direction he u x = direction he u₀ x := fun x hx => hKu x fun hxK =>
    not_lt.2 ((hT₁ ⟨x, hxK, rfl⟩).trans (le_max_left _ _)) hx
  have hsub : {x | T₀ < τ x} ⊆ {x | 0 < τ x} := fun x hx =>
    (le_max_right T₁ 0).trans_lt hx
  have hopen : IsOpen {x | T₀ < τ x} :=
    isOpen_lt continuous_const hτ
  have h := hflat₀
  have hU : IsRotatedFlatRegion he u₀ {x | T₀ < τ x} :=
    ⟨hopen, h.contMDiffOn_direction.mono hsub, fun x hx => h.direction_two x (hsub hx),
      fun x hx => h.sum_direction_sq x (hsub hx),
      fun x hx => h.frameDeriv_direction x (hsub hx),
      fun x hx => h.mlieBracket_flatField x (hsub hx)⟩
  have hflat : ∀ x ∈ {x | T₀ < τ x}, ∀ k,
      η x ![flatField he u₀ (k + 1) x,
        flatField he u₀ (k + 2) x] = r * (Pi.single 0 1 : Fin 3 → ℝ) k :=
    fun x hx k => by
    obtain ⟨hA, hdet⟩ := axisTurn_orthogonal (hU.direction_two x hx) (hU.sum_direction_sq x hx)
    refine (twoForm_apply_rotation (η x) (fun a => e a x) hA hdet k).trans ?_
    simp only [hη x (hsub hx)]
    calc ∑ i, axisTurn (direction he u₀ x) k i *
          (r * direction he u₀ x i)
        = r * (axisTurn (direction he u₀ x)).mulVec
            (direction he u₀ x) k := by
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      _ = _ := by rw [axisTurn_mulVec (hU.direction_two x hx) (hU.sum_direction_sq x hx)]
  have hsol : ∀ x ∈ {x | T₀ < τ x}, seibergWittenAt he u₀ (η) x
      (f x, fun i => frameDeriv e i f x) = 0 := fun x hx => by
    rw [← seibergWittenAt_eq_of_direction (u := u)
      (eventually_of_mem (hopen.mem_nhds hx) hdir)]
    exact hf.equation x
  set η₀ := frameTwoForm isLocalFrameOn_stdFrame fun (_ : Fin 3 → ℝ) =>
    r • (Pi.single 0 1 : Fin 3 → ℝ)
  have hη₀ : ∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := fun y k => by
    rw [frameTwoForm_apply_succ]
    rfl
  have hend : ∀ i, ∃ D : ℝ, ∀ y : Fin 3 → ℝ, D ≤ y 2 →
      |alphaSq (flatReading he u₀ f
          (P.endMap i (A i) (y + T₀ • Pi.single 2 1))).1 - 4 * r| ≤ ε ∧
        betaSq (flatReading he u₀ f
          (P.endMap i (A i) (y + T₀ • Pi.single 2 1))).1 ≤ ε := by
    intro i
    obtain ⟨hL2, ⟨ρ, hρ, hdisc⟩, R, hbox⟩ := periodSet_spec (hA i)
    obtain ⟨N, hN⟩ := exists_nat_horizontal hL2 hρ hdisc
    have hdense : Dense ((fun l : Fin 3 → ℝ => l 1) '' periodSet (A i)) := by
      rw [periodSet, ← range_comp]
      exact hAdense i
    have hAL : ∀ j : Fin 3, j ≠ 2 → (A i).symm (Pi.single j 1) ∈ periodSet (A i) :=
      fun j hj => by
      refine ⟨(if j = 0 then 1 else 0, if j = 1 then 1 else 0), ?_⟩
      show (A i).symm _ = _
      congr 1
      funext l
      fin_cases j <;> fin_cases l <;> simp at hj ⊢
    obtain ⟨δ, θ, B, hδ, -, -, -, hmain⟩ := exists_neckEnergy_le_of_end (I := 𝓡 3)
      (M := P.carrier) hr (A i).symm (fun y => by
        conv_rhs => rw [← (A i).apply_symm_apply y]
        exact (hA i _).symm) hL2 hAL hbox hdense
    set m := √(4 * r + 112)
    set E₀ := ((m + 2 * √r) ^ 2 * (9 / 16)) * (((N + 1 : ℝ) ^ 2) *
      ∫ x in {x | T₀ < τ x}, ‖(f x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2
        ∂frameVolume e)
    obtain ⟨D, hD⟩ := hmain (min ε δ) (lt_min hε hδ) (min_le_right _ _) E₀
    set t : Fin 3 → ℝ := T₀ • Pi.single 2 1
    set Φ : (Fin 3 → ℝ) → P.carrier := fun y => P.endMap i (A i) (y + t)
    have ht2 : ∀ y : Fin 3 → ℝ, (y + t) 2 = y 2 + T₀ := fun y => by simp [t]
    have hpos : ∀ y : Fin 3 → ℝ, 0 < y 2 → 0 < (y + t) 2 := fun y hy => by
      rw [ht2]; linarith [le_max_right T₁ 0]
    have hexh : ∀ y : Fin 3 → ℝ, 0 < y 2 → τ (Φ y) = y 2 + T₀ := fun y hy =>
      (hτA i _ (hpos y hy)).trans (ht2 y)
    have hO : IsOpen {y : Fin 3 → ℝ | 0 < y 2} := isOpen_lt continuous_const (continuous_apply 2)
    have hsmooth : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ Φ :=
      (P.isLocalDiffeomorph_torusEnd i).contMDiff.comp (contMDiff_torusCover.comp
        ((A i).contDiff.comp (contDiff_id.add contDiff_const)).contMDiff)
    have hmaps : MapsTo Φ {y : Fin 3 → ℝ | 0 < y 2} {x | T₀ < τ x} := fun y hy => by
      show T₀ < τ (Φ y)
      rw [hexh y hy]
      linarith [show (0 : ℝ) < y 2 from hy]
    have hΦd : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ k, mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y (Pi.single k 1) =
        flatField he u₀ k (Φ y) := fun y hy k => by
      have htr : HasMFDerivAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (fun z : Fin 3 → ℝ => z + t) y
          (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id y).add_const t)
      have hend : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (P.endMap i (A i)) (y + t) :=
        (((P.isLocalDiffeomorph_torusEnd i).contMDiff.comp (contMDiff_torusCover.comp
          (A i).contDiff.contMDiff)) _).mdifferentiableAt (by simp)
      rw [show Φ = P.endMap i (A i) ∘ fun z => z + t from rfl,
        (hend.hasMFDerivAt.comp y htr).mfderiv]
      exact hAd i (y + t) (hpos y hy) k
    have hper : ∀ l ∈ periodSet (A i), ∀ y : Fin 3 → ℝ, 0 < y 2 → Φ (y + l) = Φ y := by
      rintro _ ⟨k, rfl⟩ y -
      show P.endMap i (A i) (_ + _ + t) = _
      rw [add_right_comm]
      exact endMap_add_period_linear i (A i) k (y + t)
    have hinj : ∀ y : Fin 3 → ℝ, 0 < y 2 → ∀ z : Fin 3 → ℝ, 0 < z 2 → Φ y = Φ z →
        |(z - y) 0| * N ≤ 1 → |(z - y) 1| * N ≤ 1 → z = y := fun y hy z hz hyz h0 h1 => by
      set ℓ := |(y + t) 2| + |(z + t) 2| + 1
      have hs : ∀ w : Fin 3 → ℝ, |w 2| < ℓ → A i w ∈ slab ℓ := fun w hw => by
        rwa [mem_slab, hA]
      have hmem := ((P.isTorusCollar_endCollar i ℓ).eq_iff _
        (hs _ (by simp only [ℓ]; linarith [abs_nonneg ((z + t) 2)])) _
        (hs _ (by simp only [ℓ]; linarith [abs_nonneg ((y + t) 2)]))).1 hyz
      obtain ⟨k, hk⟩ := mem_torusPeriods.1 hmem
      rw [← map_sub, add_sub_add_right_eq_sub] at hk
      refine sub_eq_zero.1 (hN _ ⟨(k 0, k 1), ?_⟩ h0 h1)
      show (A i).symm ![(k 0 : ℝ), k 1, 0] = _
      rw [show (![(k 0 : ℝ), k 1, 0] : Fin 3 → ℝ) = A i (z - y) by
        rw [hk]; funext j; fin_cases j <;> simp]
      exact (A i).symm_apply_apply _
    have hspin : IntegrableOn (fun x => ‖(f x).1 - ((2 * √r : ℝ) : ℍ[ℝ])‖ ^ 2)
        {x | T₀ < τ x} (frameVolume e) := by
      refine (hf.memLp_sub.fst.norm.integrable_sq.integrableOn).congr_fun (fun x hx => ?_)
        hopen.measurableSet
      simp only [Prod.fst_sub, hR x (hsub hx)]
    have h4 := hD e he u₀ _ hU hu₀.contMDiff hu₀.ne_zero
      Φ hsmooth.contMDiffOn hmaps hΦd hper η hflat η₀ hη₀ f hf.contMDiff.contMDiffOn hsol
      fun hm p q z z' hz hzz' => hU.setIntegral_box_curvature_sq_le_of_spinor hO hsmooth.contMDiffOn
        hmaps hΦd hinj (fun y hy => lt_of_lt_of_le
          (show (0 : ℝ) < z by linarith) (by simpa using hy.1 2))
        hr.le (fun y hy => by
          rw [← Real.sqrt_sq (norm_nonneg (f (Φ y)).1)]
          exact Real.sqrt_le_sqrt (hm y (lt_of_lt_of_le hz (by simpa using hy.1 2))))
        hspin hf.contMDiff.contMDiffOn
    exact ⟨D, fun y hy => ⟨(h4.1 y hy).1.trans (min_le_left _ _),
      (h4.1 y hy).2.1.trans (min_le_left _ _)⟩⟩
  choose D hD using hend
  refine ⟨T₀ + ∑ i, |D i|, fun x hx => ?_⟩
  have hxT : T₀ < τ x :=
    lt_of_le_of_lt (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)) hx
  obtain ⟨i, z, hz, rfl⟩ := hcover _ (hsub hxT)
  rw [hτA i z hz] at hx
  obtain ⟨ha, hb⟩ := hD i (z - T₀ • Pi.single 2 1) (by
    have := (le_abs_self (D i)).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (D j)) (Finset.mem_univ i))
    simp
    linarith)
  rw [sub_add_cancel] at ha hb
  set x := P.endMap i (A i) z
  have hn := hU.norm_sq_flatReading f hxT
  rw [← alphaSq_add_betaSq] at hn
  have hb' : betaSq (flatReading he u₀ f x).1 =
      normalBetaSq (direction he u₀ x) (f x).1 :=
    betaSq_rotQ_axisTurn (hU.direction_two x hxT) (hU.sum_direction_sq x hxT) (f x).1
  rw [hdir x hxT]
  exact ⟨by rw [← hn, ← hb', add_sub_cancel_right]; exact ha, hb' ▸ hb⟩

end SeibergWitten.TorsionSide.TorusManifold

end
