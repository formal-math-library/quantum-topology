/-
The error in the Seiberg-Witten equations of a field that converges to monopoles decays.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyMonopole
import Canon.Lemmas.SeibergWitten.VortexSurface.PathBound
import Canon.Lemmas.SeibergWitten.VortexSurface.PathDerivs

/-!
# The error decays at the ends

Let a connection and a spinor on the product of the line with a three-manifold converge to monopoles
at both ends. Then their error in the Seiberg-Witten equations decays with all derivatives.

## Main results

* `SeibergWitten.VortexSurface.contMDiff_pathError`: the error is smooth.
* `SeibergWitten.VortexSurface.exists_norm_pathDerivs_pathError_le`: the error decays.
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open SeibergWitten.VortexLine Topology
open scoped ContDiff Manifold Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {w : ℝ → Y → Fin 3 → ℝ} {A φ : ℝ → Y → ℍ[ℝ]}
  {V : ℝ → Y → SpinorPair}

/-- The equations near a monopole. -/
private theorem pathHessian_const_add {x : MonopoleFloer.Field Y} (t : ℝ) (y : Y) :
    pathHessian he u 1 (fun _ y => imQ (x.1 y)) (fun _ => x.2) V t y =
      ∑ k, symbolBilin 1 (unit k) (pathDeriv e V t y (unit k)) + sliceTerm u x he y (V t y) := by
  have h1 : (imQ (x.1 y)).im - ((1 * (imQ (x.1 y)).re : ℝ) : ℍ[ℝ]) = imQ (x.1 y) := by
    ext <;> simp [imQ_re]
  rw [sliceTerm_eq_add, pathHessian, fieldTerm, h1, add_assoc]
  rfl

variable (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
include hu hu0 hA hφ

/-- The error is smooth. -/
theorem contMDiff_pathError
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => pathError he u w A φ p.1 p.2 := by
  have hn := contMDiff_direction he u hu hu0
  have hφ' : IsSmoothFunctionFamily φ := hφ
  have h1 := isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ])
    hφ' (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)))
      (hφ'.clm_comp starQuaternionCLM)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
      (((contMDiff_pathCurvature hn hA).sub h1).add (imQCLM.contMDiff.comp hw)))).prodMk_space
        (contMDiff_pathDirac (he := he) hn hA hφ))

variable [CompactSpace Y] [T2Space Y]

/-- **The error near a monopole** decays like the distance. -/
theorem hasPathBound_pathError {v b : Y → Fin 3 → ℝ} {r : ℝ} {x : MonopoleFloer.Field Y}
    (hx : IsStationary he u (perturbation v b r) x) {I : Set ℝ} (hI : IsOpen I)
    (hw : ∀ t ∈ I, ∀ y, w t y = r • v y - b y) {κ : ℝ → ℝ} (hκ : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1)
    (h1 : HasPathBound e κ (fun t y => A t y - imQ (x.1 y)) (I ×ˢ univ))
    (h2 : HasPathBound e κ (fun t y => φ t y - x.2 y) (I ×ˢ univ)) :
    HasPathBound e κ (pathError he u w A φ) (I ×ˢ univ) := by
  have hn := contMDiff_direction he u hu hu0
  have hκ0 (t : ℝ) : 0 ≤ κ t := (hκ t).1
  have hx1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y) :=
    imQCLM.contMDiff.comp hx.smooth.1
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => A p.1 p.2 - imQ (x.1 p.2) := hA.sub (hx1.comp contMDiff_snd)
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => φ p.1 p.2 - x.2 p.2 := hφ.sub (hx.smooth.2.comp contMDiff_snd)
  let L : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm : ℍ[ℝ] × ℍ[ℝ] →L[ℝ] SpinorPair)
  let L₁ : ℍ[ℝ] →L[ℝ] SpinorPair := L ∘L .inl ℝ ℍ[ℝ] ℍ[ℝ] ∘L ((-2⁻¹ : ℝ) • starQuaternionCLM)
  let L₂ : ℍ[ℝ] →L[ℝ] SpinorPair := L ∘L .inr ℝ ℍ[ℝ] ℍ[ℝ]
  set V : ℝ → Y → SpinorPair := fun t y => L₁ (A t y - imQ (x.1 y)) + L₂ (φ t y - x.2 y)
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2 :=
    (L₁.contMDiff.comp hA').add (L₂.contMDiff.comp hφ')
  have h3 : HasPathBound e κ V (I ×ˢ univ) :=
    .add he (L₁.contMDiff.comp hA') (L₂.contMDiff.comp hφ') hκ0 (.clm he hA' L₁ hκ0 h1)
      (.clm he hφ' L₂ hκ0 h2)
  have h3' : HasPathBound e (fun _ => 1) V (I ×ˢ univ) := fun l => by
    obtain ⟨C, hC⟩ := h3 l
    exact ⟨|C|, fun p hp => (hC p hp).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (hκ0 _)).trans (mul_le_mul_of_nonneg_left (hκ _).2 (abs_nonneg C)))⟩
  let P : SpinorPair →L[ℝ] SpinorPair := LinearMap.toContinuousLinearMap
    { toFun := fun V => WithLp.toLp 2 (V.fst.im, V.snd)
      map_add' := fun V W => by simp [← WithLp.toLp_add]
      map_smul' := fun c V => by simp [← WithLp.toLp_smul] }
  let F (t : ℝ) (y : Y) : SpinorPair :=
    P (∑ k, symbolBilin 1 (unit k) (pathDeriv e V t y (unit k)) + sliceTerm u x he y (V t y) +
      quadraticBilin (direction he u y) (V t y) (V t y))
  have h4 (t : ℝ) (ht : t ∈ I) (y : Y) : pathError he u w A φ t y = F t y := by
    have h5 (A φ : ℝ → Y → ℍ[ℝ]) : pathError he u w A φ t y =
        pathError he u (fun _ y => r • v y - b y) A φ t y := by
      simp only [pathError, hw t ht]
    have h6 : pathError he u w (fun _ y => imQ (x.1 y)) (fun _ => x.2) t y = 0 := by
      have h8 : transversePart (fun y => imQ (x.1 y)) x.2 = x := Prod.ext (funext fun y => by
        funext k
        fin_cases k <;> simp [imPart, imQ_imI, imQ_imJ, imQ_imK, transversePart]) rfl
      have h9 : orbitDirection he u x (fun y => (imQ (x.1 y)).re / 2) = 0 := by
        simp only [imQ_re, zero_div]
        exact Prod.ext (funext fun y => funext fun k => by
          simp [orbitDirection, frameDeriv_fun_const]) (funext fun y => by simp [orbitDirection])
      rw [h5, pathError_const_apply, pathError_const hx1, h8, hx.gradient_eq_zero, h9, add_zero]
      exact congrFun (map_zero extendedSection) y
    have h7 := pathError_add (he := he) (A := fun _ y => imQ (x.1 y)) (φ := fun _ => x.2) hu hu0
      (hx1.comp contMDiff_snd) (hx.smooth.2.comp contMDiff_snd) hV w t y rfl
    rw [h6, zero_add, pathHessian_const_add] at h7
    refine (congrArg₂ (fun A φ => pathError he u w A φ t y) (funext₂ fun t y => ?_)
      (funext₂ fun t y => ?_)).trans h7
    · have h9 : (V t y).fst = (-2⁻¹ : ℝ) • star (A t y - imQ (x.1 y)) + 0 := rfl
      rw [h9, add_zero, Quaternion.star_smul, star_star, two_mul]
      module
    · exact (add_sub_cancel _ _).symm.trans (congrArg (x.2 y + ·) (zero_add _).symm)
  have hZ := contMDiff_sliceTerm (he := he) hu hu0 hx.smooth
  have hQ := contMDiff_quadraticBilin hn
  have h10 := hasPathBound_sum_pathDeriv he hV hκ0 h3 fun k => symbolBilin 1 (unit k)
  have h11 : HasPathBound e κ (fun t y => sliceTerm u x he y (V t y)) (I ×ˢ univ) := by
    have h := HasPathBound.bilin he (f := fun _ => sliceTerm u x he) (hZ.comp contMDiff_snd) hV
      (.id ℝ (SpinorPair →L[ℝ] SpinorPair)) (fun _ => zero_le_one) hκ0 (.const he hZ) h3
    simpa only [one_mul, ContinuousLinearMap.id_apply] using h
  have h12 : HasPathBound e κ (fun t y => quadraticBilin (direction he u y) (V t y) (V t y))
      (I ×ˢ univ) := by
    have h := HasPathBound.bilin he (f := fun _ y => quadraticBilin (direction he u y))
      (hQ.comp contMDiff_snd) hV (.id ℝ (SpinorPair →L[ℝ] SpinorPair →L[ℝ] SpinorPair))
      (fun _ => zero_le_one) hκ0 (.const he hQ) h3
    have h' := HasPathBound.bilin he (f := fun t y => quadraticBilin (direction he u y) (V t y))
      ((hQ.comp contMDiff_snd).clm_apply hV) hV (.id ℝ (SpinorPair →L[ℝ] SpinorPair))
      (fun t => mul_nonneg zero_le_one (hκ0 t)) (fun _ => zero_le_one) h h3'
    simpa only [one_mul, mul_one, ContinuousLinearMap.id_apply] using h'
  have hZ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => sliceTerm u x he p.2 (V p.1 p.2) := (hZ.comp contMDiff_snd).clm_apply hV
  have hQ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => quadraticBilin (direction he u p.2) (V p.1 p.2) (V p.1 p.2) :=
    ((hQ.comp contMDiff_snd).clm_apply hV).clm_apply hV
  have h13 := HasPathBound.clm he ((h10.1.add hZ').add hQ') P hκ0
    (.add he (h10.1.add hZ') hQ' hκ0 (.add he h10.1 hZ' hκ0 h10.2 h11) h12)
  intro l
  refine (h13 l).imp fun C hC p hp => ?_
  have h14 : ∀ᶠ q : ℝ × Y in 𝓝 p, q.1 ∈ I := (hI.preimage continuous_fst).mem_nhds hp.1
  have h15 := (pathDerivs_congr (e := e) (g := F) (h14.mono fun q hq => h4 q.1 hq q.2)
    l).self_of_nhds
  exact (congrArg norm h15).trans_le (hC p hp)

/-- **The error decays** if the field converges to monopoles at both ends. -/
theorem exists_norm_pathDerivs_pathError_le {v₀ v₁ b b' : Y → Fin 3 → ℝ} {r r' S : ℝ}
    {x y : MonopoleFloer.Field Y}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (hw0 : ∀ t p, t ≤ -S → w t p = r • v₀ p - b p) (hw1 : ∀ t p, S ≤ t → w t p = r' • v₁ p - b' p)
    (hx : IsStationary he u (perturbation v₀ b r) x)
    (hy : IsStationary he u (perturbation v₁ b' r') y)
    (hAx : HasEnd e (fun p => imQ (x.1 p)) fun t => A (-t)) (hφx : HasEnd e x.2 fun t => φ (-t))
    (hAy : HasEnd e (fun p => imQ (y.1 p)) A) (hφy : HasEnd e y.2 φ) :
    ∃ δ > 0, ∀ l, ∃ B, ∀ t p, ‖pathDerivs e (pathError he u w A φ) l t p‖ ≤
      B * Real.exp (-(δ * |t|)) := by
  have h1 {σ : ℝ → Y → ℍ[ℝ]} {z : Y → ℍ[ℝ]} (h : HasEnd e z σ) : ∃ δ > 0, ∀ δ' ≤ δ, HasPathBound e
      (fun t => Real.exp (-(δ' * |t|))) (fun t y => σ t y - z y) (Ici 0 ×ˢ univ) := by
    obtain ⟨δ, hδ, h⟩ := h
    refine ⟨δ, hδ, fun δ' hδ' l => ?_⟩
    obtain ⟨C, hC⟩ := h l
    refine ⟨|C|, fun p ⟨(hp : 0 ≤ p.1), _⟩ => (hC _ hp _).trans ((mul_le_mul_of_nonneg_right
      (le_abs_self C) (Real.exp_pos _).le).trans ?_)⟩
    change _ ≤ |C| * Real.exp (-(δ' * |p.1|))
    rw [abs_of_nonneg hp]
    gcongr
  have h2 {σ : ℝ → Y → ℍ[ℝ]} (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => σ p.1 p.2) {κ : ℝ → ℝ}
      (h : HasPathBound e κ (fun t => σ (-t)) (Ici 0 ×ˢ univ)) :
      HasPathBound e (fun t => κ (-t)) σ (Iic 0 ×ˢ univ) :=
    fun l => (h l).imp fun C hC p ⟨(hp : p.1 ≤ 0), _⟩ => by
      have h3 := hC (-p.1, p.2) ⟨neg_nonneg.2 hp, trivial⟩
      rwa [norm_pathDerivs_neg_time he hσ, neg_neg] at h3
  obtain ⟨δ₁, hδ₁, hA1⟩ := h1 hAx
  obtain ⟨δ₂, hδ₂, hφ1⟩ := h1 hφx
  obtain ⟨δ₃, hδ₃, hA2⟩ := h1 hAy
  obtain ⟨δ₄, hδ₄, hφ2⟩ := h1 hφy
  set δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  have hκ (t : ℝ) : 0 ≤ Real.exp (-(δ * |t|)) ∧ Real.exp (-(δ * |t|)) ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))⟩
  have h3 {I J : Set ℝ} (hIJ : I ⊆ J) {κ : ℝ → ℝ} {σ : ℝ → Y → ℍ[ℝ]}
      (h : HasPathBound e κ σ (J ×ˢ univ)) : HasPathBound e κ σ (I ×ˢ univ) :=
    fun l => (h l).imp fun C hC p hp => hC p ⟨hIJ hp.1, trivial⟩
  have hx1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y) :=
    imQCLM.contMDiff.comp hx.smooth.1
  have h4 := hasPathBound_pathError (he := he) hu hu0 hA hφ hy (isOpen_Ioi (a := |S|))
    (fun t ht p => hw1 t p ((le_abs_self S).trans ht.le)) hκ
    (h3 (fun t ht => (abs_nonneg S).trans ht.le)
      (hA2 δ ((min_le_right _ _).trans (min_le_left _ _))))
    (h3 (fun t ht => (abs_nonneg S).trans ht.le)
      (hφ2 δ ((min_le_right _ _).trans (min_le_right _ _))))
  have h5 := hasPathBound_pathError (he := he) hu hu0 hA hφ hx (isOpen_Iio (a := -|S|))
    (fun t ht p => hw0 t p (ht.le.trans (neg_le_neg (le_abs_self S))))
    (κ := fun t => Real.exp (-(δ * |t|))) hκ
    (h3 (J := Iic 0) (fun t ht => ht.le.trans (neg_nonpos.2 (abs_nonneg S))) (by
      simpa only [abs_neg] using h2 (σ := fun t y => A t y - imQ (x.1 y))
        (hA.sub (hx1.comp contMDiff_snd)) (hA1 δ ((min_le_left _ _).trans (min_le_left _ _)))))
    (h3 (J := Iic 0) (fun t ht => ht.le.trans (neg_nonpos.2 (abs_nonneg S))) (by
      simpa only [abs_neg] using h2 (σ := fun t y => φ t y - x.2 y)
        (hφ.sub (hx.smooth.2.comp contMDiff_snd))
          (hφ1 δ ((min_le_left _ _).trans (min_le_right _ _)))))
  refine ⟨δ, hδ, fun l => ?_⟩
  obtain ⟨B₁, hB₁⟩ := h4 l
  obtain ⟨B₂, hB₂⟩ := h5 l
  obtain ⟨B₃, hB₃⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (s := Icc (-|S|) |S| ×ˢ (univ : Set Y)) (contMDiff_pathDerivs he
      (contMDiff_pathError (he := he) hu hu0 hA hφ hw) l).continuous.continuousOn
  refine ⟨|B₁| + |B₂| + |B₃| * Real.exp (δ * |S|), fun t p => ?_⟩
  have h6 {B : ℝ} (hB : B ≤ |B₁| + |B₂| + |B₃| * Real.exp (δ * |S|)) :
      B * Real.exp (-(δ * |t|)) ≤ _ := mul_le_mul_of_nonneg_right hB (hκ t).1
  have h7 : 0 ≤ |B₃| * Real.exp (δ * |S|) := by positivity
  obtain ht | ht := lt_or_ge |S| t
  · exact (hB₁ (t, p) ⟨ht, trivial⟩).trans (h6 (by linarith [le_abs_self B₁, abs_nonneg B₂]))
  obtain ht' | ht' := lt_or_ge t (-|S|)
  · exact (hB₂ (t, p) ⟨ht', trivial⟩).trans (h6 (by linarith [le_abs_self B₂, abs_nonneg B₁]))
  refine ((hB₃ (t, p) ⟨⟨ht', ht⟩, trivial⟩).trans ?_).trans
    (h6 (B := |B₃| * Real.exp (δ * |S|)) (by linarith [abs_nonneg B₁, abs_nonneg B₂]))
  rw [mul_assoc, ← Real.exp_add]
  have h8 : δ * |t| ≤ δ * |S| := mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht', ht⟩) hδ.le
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (by linarith)))

end SeibergWitten.VortexSurface
