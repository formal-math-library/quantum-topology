/-
The Dirac operator on sections of a line bundle of spinors.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TruncatedSeries
import Canon.Lemmas.SeibergWitten.VortexSurface.MetricDefect

/-!
# The Dirac operator on sections of the line bundle

On sections of the line bundle `v σ = σ n` the Dirac operator is the sum of the terms with the
projected derivatives and of terms of order zero, which are complex linear.

## Main definition

* `SeibergWitten.VortexSurface.lineTerm`: the terms of order zero.

## Main results

* `SeibergWitten.VortexSurface.pathDirac_eq_sum_alphaDeriv`: the Dirac operator of a section.
* `SeibergWitten.VortexSurface.lineTerm_mul_direction`: the terms of order zero are complex linear.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

open LargeField VortexLine

/-- The symbol of the Dirac operator kills complex linear maps. -/
theorem sum_star_unit_mul_eq_zero {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hL : ∀ h, L (imQ v * h) = -(imQ v * L h)) : ∑ k, star (unit k) * L (unit k) = 0 := by
  have hv2 := imQ_mul_self_of_dotProduct_self hv
  have h1 (L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) (hL : ∀ h, L (imQ v * h) = -(imQ v * L h)) :
      ∑ k, star (unit k) * (imQ v * L (unit k)) = 0 := by
    have h2 (j : Fin 4) : ∑ k, ⟪unit j, imQ v * unit k⟫ • star (unit k) =
        star (unit j) * imQ v := by
      have h3 := congrArg star (sum_inner_unit_smul (imQ v * unit j))
      simp only [star_sum, Quaternion.star_smul, star_mul, star_imQ, mul_neg] at h3
      rw [← neg_eq_iff_eq_neg] at h3
      rw [← h3, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm, LargeField.inner_imQ_mul, neg_smul]
    have h4 : ∑ k, star (unit k) * L (imQ v * unit k) =
        ∑ j, star (unit j) * (imQ v * L (unit j)) := by
      have h5 (k : Fin 4) : L (imQ v * unit k) = ∑ j, ⟪unit j, imQ v * unit k⟫ • L (unit j) := by
        conv_lhs => rw [← sum_inner_unit_smul (imQ v * unit k), map_sum]
        simp only [map_smul]
      simp only [h5, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← h2, Finset.sum_mul]
      simp only [mul_smul_comm, smul_mul_assoc]
    simp only [hL, mul_neg, Finset.sum_neg_distrib] at h4
    exact (smul_eq_zero.1 ((two_smul ℝ _).trans (add_eq_zero_iff_eq_neg.2 h4.symm))).resolve_left
      two_ne_zero
  have h2 := h1 (LinearMap.mulLeft ℝ (imQ v) ∘ₗ L) fun h => by simp [hL]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc (imQ v), hv2, neg_one_mul,
    mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at h2
  exact h2

/-- The projection to the line bundle is complex linear. -/
theorem alphaCLM_mul_imQ (v n : Fin 3 → ℝ) (q : ℍ[ℝ]) :
    alphaCLM v n (q * imQ n) = alphaCLM v n q * imQ n := by
  simp only [alphaCLM_apply, alphaPart, smul_mul_assoc, sub_mul, mul_assoc]

/-- Changes of the direction are orthogonal to the line bundle. -/
theorem alphaCLM_mul_eq_zero {v n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {s m : ℍ[ℝ]}
    (hs : imQ v * s = s * imQ n) (hm : m * imQ n + imQ n * m = 0) : alphaCLM v n (s * m) = 0 := by
  rw [alphaCLM_apply, alphaPart, ← mul_assoc, hs, mul_assoc, eq_neg_of_add_eq_zero_left hm, mul_neg,
    mul_assoc s, ← mul_assoc (imQ n), imQ_mul_self_of_dotProduct_self hn]
  simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y]

/-- The terms of order zero in the Dirac operator. -/
def diracTerm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ j, innerSMul (unit j) (pathDirac he u 0 (fun _ _ => unit j) 0 y)

/-- The terms of order zero in the Dirac operator on sections of the line bundle. -/
def lineTerm (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y) :
    ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ k, ContinuousLinearMap.mul ℝ ℍ[ℝ] (star (unit k)) ∘L
    pathDeriv e (fun t y => alphaCLM (v t y) (direction he u y)) t y (unit k) + diracTerm he u y

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}

/-- The Dirac operator as a sum of the terms of order one and zero. -/
theorem pathDirac_eq_sum_add (φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : pathDirac he u 0 φ t y =
    ∑ k, star (unit k) * pathDeriv e φ t y (unit k) + diracTerm he u y (φ t y) := by
  have h1 (φ : ℝ → Y → ℍ[ℝ]) (t : ℝ) : pathDirac he u 0 φ t y =
      ∑ k, star (unit k) * pathDeriv e φ t y (unit k) - dirac he u y 0 (φ t y) 0 := by
    rw [pathDirac_eq_sum]
    simp [spinorDeriv]
  have h2 := dirac_sum_smul (he := he) (u := u) (y := y) Finset.univ (fun k => ⟪unit k, φ t y⟫) 0
    unit fun _ => 0
  rw [sum_inner_unit_smul] at h2
  have h3 : (fun i : Fin 3 => ∑ k, ⟪unit k, φ t y⟫ • (0 : Fin 3 → ℍ[ℝ]) i) = 0 := by
    funext i
    simp
  rw [h1, diracTerm, sub_eq_add_neg, ← h3, h2]
  simp [sum_apply, innerSMul_apply, h1, pathDeriv_const]

variable [CompactSpace Y] [T2Space Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : IsSteady e v) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)

include hn in
/-- The terms of order zero do not depend on the time. -/
theorem isSteady_diracTerm : IsSteady e fun _ => diracTerm he u := by
  have h1 (j : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
      pathDirac he u 0 (fun _ _ => unit j) 0 y :=
    (contMDiff_pathDirac hn (P := 0) (φ := fun _ _ => unit j) contMDiff_const
      contMDiff_const).comp (contMDiff_const.prodMk contMDiff_id)
  have h2 (j : Fin 4) := IsSteady.bilin (H := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) he
    (.const he (contMDiff_const (c := unit j))) (.const he (h1 j)) innerSMul
  exact .sum he Finset.univ h2

include hn in
/-- The Dirac operator of paths that come to rest. -/
theorem IsSteady.pathDirac (h : IsSteady e σ) : IsSteady e (pathDirac he u 0 σ) := by
  have h1 := (IsSteady.sum he Finset.univ fun k => (h.pathDeriv he k).clm he
    (.mul ℝ ℍ[ℝ] (star (unit k)))).add he (apply he (isSteady_diracTerm hn) h)
  have h2 : VortexSurface.pathDirac he u 0 σ = fun t y => _ := funext₂ fun t y =>
    pathDirac_eq_sum_add σ t y
  rw [h2]
  exact h1

include hn hv in
/-- The terms of order zero on sections come to rest. -/
theorem isSteady_lineTerm : IsSteady e (lineTerm he u v) := by
  have h1 (k : Fin 4) := ((isSteady_alphaCLM he hn hv).pathDeriv he k).clm he
    (.compL ℝ ℍ[ℝ] ℍ[ℝ] ℍ[ℝ] (.mul ℝ ℍ[ℝ] (star (unit k))))
  exact (IsSteady.sum he Finset.univ h1).add he (isSteady_diracTerm hn)

include hn hn1 hv in
/-- The Dirac operator on sections of the line bundle. -/
theorem pathDirac_eq_sum_alphaDeriv (h : HasBoundedDerivs e σ)
    (hσ : ∀ t y, imQ (v t y) * σ t y = σ t y * imQ (direction he u y)) (t : ℝ) (y : Y) :
    pathDirac he u 0 σ t y = ∑ k, star (unit k) * alphaDeriv e v (direction he u) σ k t y +
      lineTerm he u v t y (σ t y) := by
  have h1 (k : Fin 4) : pathDeriv e σ t y (unit k) =
      pathDeriv e (fun t y => alphaCLM (v t y) (direction he u y)) t y (unit k) (σ t y) +
        alphaDeriv e v (direction he u) σ k t y := by
    have h2 := (isSteady_alphaCLM he hn hv).pathDeriv_bilin h
      (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (t := t) (y := y) (unit k)
    have h3 : (fun (t : ℝ) (y : Y) => ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        (alphaCLM (v t y) (direction he u y)) (σ t y)) = σ :=
      funext₂ fun t y => alphaCLM_eq_self (hn1 y) (hσ t y)
    rw [h3] at h2
    exact h2
  rw [pathDirac_eq_sum_add, lineTerm, add_apply, ← add_assoc]
  congr 1
  simp only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, mul_add, add_comm]

include hn hn1 hv hv1 in
/-- The terms of order zero are complex linear. -/
theorem lineTerm_mul_direction {t : ℝ} {y : Y} {s : ℍ[ℝ]}
    (hs : imQ (v t y) * s = s * imQ (direction he u y)) :
    lineTerm he u v t y (s * imQ (direction he u y)) =
      lineTerm he u v t y s * imQ (direction he u y) := by
  set τ : ℝ → Y → ℍ[ℝ] := fun t y => alphaCLM (v t y) (direction he u y) s
  have hN : IsSteady e fun _ y => imQ (direction he u y) :=
    .const he (imQCLM.contMDiff.comp hn)
  have hτ : IsSteady e τ := .apply he (isSteady_alphaCLM he hn hv)
    (.const he (contMDiff_const (c := s)))
  have hτ' (t : ℝ) (y : Y) : imQ (v t y) * τ t y = τ t y * imQ (direction he u y) :=
    imQ_mul_alphaCLM (hv1 t y) (hn1 y) s
  have hτs : τ t y = s := alphaCLM_eq_self (hn1 y) hs
  have h1 := pathDirac_eq_sum_alphaDeriv hn hn1 hv hτ.1 hτ' t y
  have h2 := pathDirac_eq_sum_alphaDeriv (σ := fun t y => τ t y * imQ (direction he u y)) hn hn1 hv
    (hτ.mul he hN).1 (fun t y => by rw [← mul_assoc, hτ' t y]) t y
  have h3 := pathDirac_mul_direction (he := he) (P := 0) hn hn1 hτ.contMDiff t y
  have h4 (k : Fin 4) : alphaDeriv e v (direction he u) (fun t y => τ t y * imQ (direction he u y))
      k t y = alphaDeriv e v (direction he u) τ k t y * imQ (direction he u y) := by
    have h5 := hτ.pathDeriv_bilin hN.1 (.mul ℝ ℍ[ℝ]) (t := t) (y := y) (unit k)
    have h6 := hN.pathDeriv_bilin hN.1 (.mul ℝ ℍ[ℝ]) (t := t) (y := y) (unit k)
    have h7 : (fun (_ : ℝ) y => ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (direction he u y))
        (imQ (direction he u y))) = fun _ _ => -1 :=
      funext₂ fun _ y => imQ_mul_self_of_dotProduct_self (hn1 y)
    rw [h7, pathDeriv_const] at h6
    have h8 := alphaCLM_mul_eq_zero (hn1 y) hs h6.symm
    refine (congrArg (alphaCLM (v t y) (direction he u y)) h5).trans ?_
    rw [map_add, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply', hτs, h8, add_zero,
      alphaCLM_mul_imQ, alphaDeriv]
  simp only [h4] at h2
  rw [h3, h1, hτs, add_mul, Finset.sum_mul] at h2
  simp only [mul_assoc] at h2
  exact (add_left_cancel h2).symm

end SeibergWitten.VortexSurface
