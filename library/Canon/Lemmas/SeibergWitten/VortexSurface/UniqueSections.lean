/-
Normal sections with the same zeros are equal up to terms of third order.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEquation
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscChart
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldCommutator
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldError
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalZero
import Canon.Lemmas.SeibergWitten.VortexSurface.PositiveMultiple
import Canon.Lemmas.SeibergWitten.VortexSurface.SecondOrder
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# Normal sections of a curve are unique

Two normal sections of one holomorphic curve that are positive multiples of each other are equal up
to terms of third order, and the terms of order zero of their Dirac operators are equal along the
curve.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.pathDeriv_derivMap_eq`: the second derivatives along
  the curve.
* `SeibergWitten.VortexSurface.IsCurveSetting.exists_norm_sub_le`: bounds for the differences.
-/

open Filter Set SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

section Algebra

/-- A symmetric bilinear map vanishes, if it does so on the kernel of a linear map `D`, and if it
changes the vectors that `D` maps isometrically by rotations only. -/
theorem eq_zero_of_comm_of_skew {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {D : E →L[ℝ] F} {N : F →ₗ[ℝ] E}
    {L : Submodule ℝ F} {T : E →ₗ[ℝ] E →L[ℝ] F} (hD : ∀ x, D x ∈ L) (hN : ∀ a ∈ L, D (N a) = a)
    (hT : ∀ x y, T x y ∈ L) (h0 : ∀ x, D x = 0 → T x = 0) (hs : ∀ x y, T x y = T y x)
    (hL : ∀ x, ∀ a ∈ L, ⟪T x (N a), a⟫ = 0) : T = 0 := by
  have h1 (x y : E) : T x y = T (N (D x)) y := by
    have h2 := congrArg (fun A => A y) (h0 (x - N (D x)) (by rw [map_sub, hN _ (hD x), sub_self]))
    rw [map_sub] at h2
    exact sub_eq_zero.1 h2
  have h2 {x : E} {b c : F} (hb : b ∈ L) (hc : c ∈ L) : ⟪T x (N b), c⟫ = -⟪T x (N c), b⟫ := by
    have h3 := hL x (b + c) (L.add_mem hb hc)
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, hL x b hb,
      hL x c hc] at h3
    linarith
  ext x y
  set c := T x y with hc
  have h3 : c = T (N (D x)) (N (D y)) := by rw [hc, h1 x y, hs, h1 y, hs]
  have h4 : ⟪c, c⟫ = -⟪c, c⟫ := by
    have hx := hD x
    have hy := hD y
    have hc' : c ∈ L := hT x y
    nth_rw 1 [h3]
    rw [h2 hy hc', hs, h2 hx hy, neg_neg, hs, h2 hc' hx, hs, ← h3]
  exact inner_self_eq_zero.1 (by linarith : ⟪c, c⟫ = 0)

/-- A complex linear and an antilinear map on the line bundle are equal only if both vanish. -/
theorem eq_zero_of_forall_mul_eq {v n : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1)
    {x b : ℍ[ℝ]} {N : ℍ[ℝ] → ℍ[ℝ]} (hb : imQ v * b = -(b * imQ n))
    (hN : ∀ w, N (imQ v * w) = -(imQ v * N w))
    (hN1 : ∀ w, imQ v * w = w * imQ n → ‖N w‖ = ‖w‖)
    (h : ∀ w, imQ v * w = w * imQ n → x * w * imQ n = star (N w) * b) : x = 0 ∧ b = 0 := by
  have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
  have hn0 := imQ_mul_self_of_dotProduct_self hn
  obtain ⟨w, hw : imQ v * w = w * imQ n, hw0⟩ := (lineSpace v n).exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.1 (by rw [finrank_lineSpace hv hn]; exact one_le_two))
  have h1 : x * (imQ v * w) * imQ n = -(star (N w) * b * imQ n) := by
    rw [h _ (by rw [hw, ← mul_assoc, hw]), hN, star_neg, star_mul, star_imQ, mul_neg, neg_neg,
      mul_assoc, hb, mul_neg, mul_assoc]
  rw [← h w hw, hw, ← mul_assoc, self_eq_neg, mul_assoc, hn0, mul_neg_one, neg_eq_zero] at h1
  have hx := (mul_eq_zero.1 h1).resolve_right hw0
  refine ⟨hx, ?_⟩
  have h2 := h w hw
  rw [hx, zero_mul, zero_mul] at h2
  refine (mul_eq_zero.1 h2.symm).resolve_left fun h3 => hw0 ?_
  rw [← norm_eq_zero, ← hN1 w hw, norm_eq_zero]
  exact star_eq_zero.1 h3

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {σ P B σ₁ P₁ B₁ q : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {p : ℝ × Y}

section Second

variable (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2)

include hq

/-- The second derivatives of a function are those of its first derivative. -/
theorem pathDeriv_derivMap_apply
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (p : ℝ × Y) (a b : ℍ[ℝ]) :
    pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 a b =
      pathDeriv e (fun s z => pathDeriv e q s z b) p.1 p.2 a := by
  have h1 := pathDeriv_comp (e := e) (f := fun s z => derivMap e q (s, z))
    (g := ContinuousLinearMap.apply ℝ ℍ[ℝ] b) (t := p.1) (y := p.2)
    ((contMDiff_derivMap (he := he) hq).mdifferentiableAt (by simp))
    (ContinuousLinearMap.differentiableAt _) a
  rw [ContinuousLinearMap.fderiv] at h1
  simpa [derivMap_apply] using h1.symm

/-- Second derivatives are symmetric where the first ones vanish. -/
theorem pathDeriv_derivMap_comm
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (h0 : derivMap e q p = 0)
    (a b : ℍ[ℝ]) : pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 a b =
      pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 b a := by
  set T : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] := pathDerivHom e (fun s z => derivMap e q (s, z)) p.1 p.2
  have h1 (j k : Fin 4) : T (unit j) (unit k) = T (unit k) (unit j) := by
    have h2 := pathDerivs_sub he hq j k p.1 p.2
    rw [← derivMap_apply, h0, zero_apply, sub_eq_zero] at h2
    exact (pathDeriv_derivMap_apply hq he p _ _).trans
      (h2.trans (pathDeriv_derivMap_apply hq he p _ _).symm)
  have h2 (a b : ℍ[ℝ]) : T a b = ∑ k, ∑ j, (⟪unit k, b⟫ * ⟪unit j, a⟫) • T (unit j) (unit k) := by
    conv_lhs => rw [← sum_inner_unit_smul a, ← sum_inner_unit_smul b]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  change T a b = T b a
  rw [h2, h2 b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [h1, mul_comm]

/-- The second derivatives of a section of the line bundle where the first ones vanish. -/
theorem imQ_mul_pathDeriv_derivMap
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hqv : ∀ t y, imQ (v t y) * q t y = q t y * imQ (direction he u y)) (h0 : q p.1 p.2 = 0)
    (h1 : derivMap e q p = 0) (a b : ℍ[ℝ]) :
    imQ (v p.1 p.2) * pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 a b =
      pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 a b * imQ (direction he u p.2) := by
  let Λ (s : ℝ) (z : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (v s z)) -
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imQ (direction he u z))
  have hΛ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ fun p : ℝ × Y => Λ p.1 p.2 :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp (imQCLM.contMDiff.comp hv)).sub
      ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp (imQCLM.contMDiff.comp
        (hn.comp contMDiff_snd)))
  have hΛb := contMDiff_pathDeriv he hΛ b
  have hqb := contMDiff_pathDeriv he hq b
  have h2 (s : ℝ) (z : Y) : pathDeriv e Λ s z b (q s z) + Λ s z (pathDeriv e q s z b) = 0 := by
    rw [← pathDeriv_clm_apply (p := (s, z)) (hΛ.mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp))]
    exact pathDeriv_eq_zero (p := (s, z)) (.of_forall fun x => sub_eq_zero.2 (hqv x.1 x.2)) b
  have h3 := pathDeriv_eq_zero (e := e) (p := p) (f := fun s z => pathDeriv e Λ s z b (q s z) +
    Λ s z (pathDeriv e q s z b)) (.of_forall fun x => h2 x.1 x.2) a
  rw [pathDeriv_add (f := fun s z => pathDeriv e Λ s z b (q s z))
    (g := fun s z => Λ s z (pathDeriv e q s z b))
    ((hΛb.clm_apply hq).mdifferentiableAt (by simp))
    ((hΛ.clm_apply hqb).mdifferentiableAt (by simp)), pathDeriv_clm_apply
      (hΛb.mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp)), pathDeriv_clm_apply
      (hΛ.mdifferentiableAt (by simp)) (hqb.mdifferentiableAt (by simp)), h0, map_zero, zero_add,
    ← derivMap_apply, h1, ← derivMap_apply, h1, zero_apply, zero_apply, map_zero, map_zero,
    zero_add, zero_add, ← pathDeriv_derivMap_apply hq he] at h3
  exact sub_eq_zero.1 h3

end Second

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The differential of the retraction is onto the tangent vectors of the curve. -/
theorem IsRetraction.exists_apply_eq (hd : IsRetraction e σ d foot R)
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (h0 : σ p.1 p.2 = 0) {b : ℍ[ℝ]} (hb : derivMap e σ p b = 0) : ∃ a, R p.1 p.2 a = b := by
  have hp : ‖σ p.1 p.2‖ < d := by rw [h0, norm_zero]; exact hd.pos
  let K := LinearMap.ker (derivMap e σ p).toLinearMap
  have h1 (a : ℍ[ℝ]) : R p.1 p.2 a ∈ K := by
    have h2 := derivMap_foot_apply hσ hd hp a
    rwa [hd.eq_self p h0] at h2
  let S : K →ₗ[ℝ] K := ((R p.1 p.2).toLinearMap.comp K.subtype).codRestrict K fun a => h1 a
  have h2 : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).2 fun a ha => Subtype.ext ?_
    obtain ⟨C, hC⟩ := hd.exists_norm_le
    have h3 : derivMap e σ p a = 0 := a.2
    have h4 : R p.1 p.2 a = 0 := congrArg Subtype.val ha
    have h5 := hC p.1 p.2 hp a
    rw [h4, ← derivMap_apply, h3, norm_zero, add_zero, mul_zero] at h5
    exact norm_le_zero_iff.1 h5
  obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.1 h2 ⟨b, hb⟩
  exact ⟨a, congrArg Subtype.val ha⟩

section Unique

variable (hσ : IsNormalSection he u v Ω σ P B) (hσ₁ : IsNormalSection he u v Ω₁ σ₁ P₁ B₁)
  (hd : IsRetraction e σ d foot R) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hp : p ∈ interior Ω) (hp₁ : p ∈ interior Ω₁)
  (h0 : σ p.1 p.2 = 0) (h : ∀ᶠ x in 𝓝 p, σ x.1 x.2 = 0 → σ₁ x.1 x.2 = 0 ∧
    derivMap e σ₁ x = derivMap e σ x)

include hσ hσ₁ hd hn hn1 hv hv1 hp hp₁ h0 h

/-- The second derivatives of two normal sections of a curve are equal along the curve. -/
theorem IsNormalSection.pathDeriv_derivMap_eq (a : ℍ[ℝ]) :
    pathDeriv e (fun s z => derivMap e σ₁ (s, z)) p.1 p.2 a =
      pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 a := by
  obtain ⟨h0', h1⟩ := h.self_of_nhds h0
  set q : ℝ → Y → ℍ[ℝ] := fun s z => σ₁ s z - σ s z
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2 :=
    hσ₁.contMDiff.sub hσ.contMDiff
  have hqm (x : ℝ × Y) : derivMap e q x = derivMap e σ₁ x - derivMap e σ x := by
    ext1 b
    rw [_root_.sub_apply, derivMap_apply, derivMap_apply, derivMap_apply]
    exact pathDeriv_sub (hσ₁.contMDiff.mdifferentiableAt (by simp))
      (hσ.contMDiff.mdifferentiableAt (by simp)) b
  have hq1 : derivMap e q p = 0 := by rw [hqm, h1, sub_self]
  have hqa (a : ℍ[ℝ]) : pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 a =
      pathDeriv e (fun s z => derivMap e σ₁ (s, z)) p.1 p.2 a -
        pathDeriv e (fun s z => derivMap e σ (s, z)) p.1 p.2 a := by
    simp only [hqm]
    exact pathDeriv_sub ((contMDiff_derivMap (he := he) hσ₁.contMDiff).mdifferentiableAt (by simp))
      ((contMDiff_derivMap (he := he) hσ.contMDiff).mdifferentiableAt (by simp)) a
  have hN (w : ℍ[ℝ]) : normalVector e σ₁ p.1 p.2 w = normalVector e σ p.1 p.2 w := by
    rw [normalVector_eq_adjoint, normalVector_eq_adjoint, h1]
  have hqN (a w : ℍ[ℝ]) (hw : imQ (v p.1 p.2) * w = w * imQ (direction he u p.2)) :
      ⟪pathDeriv e (fun s z => derivMap e q (s, z)) p.1 p.2 a (normalVector e σ p.1 p.2 w), w⟫ =
        0 := by
    have h2 := inner_pathDeriv_derivMap_eq_zero hn hn1 hv hv1 hσ₁ h0' hp₁ a hw
    have h3 := inner_pathDeriv_derivMap_eq_zero hn hn1 hv hv1 hσ h0 hp a hw
    rw [hN] at h2
    rw [hqa, _root_.sub_apply, inner_sub_left, h2, h3, sub_zero]
  have h2 : pathDerivHom e (fun s z => derivMap e q (s, z)) p.1 p.2 = 0 := by
    refine eq_zero_of_comm_of_skew (D := derivMap e σ p)
      (N := (derivMap e σ p).adjoint.toLinearMap) (L := lineSpace (v p.1 p.2) (direction he u p.2))
      (hσ.imQ_mul_derivMap hn hv h0) (fun w hw => ?_) (fun a b => ?_) (fun a ha => ?_)
      (pathDeriv_derivMap_comm hq he hq1) fun a w hw => ?_
    · rw [ContinuousLinearMap.coe_coe, ← normalVector_eq_adjoint]
      exact hσ.derivMap_normalVector hn hv h0 (interior_subset hp) hw
    · exact imQ_mul_pathDeriv_derivMap hq hn hv (fun t y => by
        rw [mul_sub, sub_mul, hσ₁.imQ_mul, hσ.imQ_mul]) (by simp [q, h0, h0']) hq1 a b
    · obtain ⟨b, rfl⟩ := hd.exists_apply_eq hσ.contMDiff h0 ha
      refine hd.pathDeriv_eq_zero (g := fun s z => derivMap e q (s, z))
        ((contMDiff_derivMap (he := he) hq).mdifferentiableAt (by simp)) hσ.contMDiff.continuous h0
        ?_ b
      filter_upwards [h] with x hx hx0
      exact (hqm x).trans (sub_eq_zero.2 (hx hx0).2)
    · rw [ContinuousLinearMap.coe_coe, ← normalVector_eq_adjoint]
      exact hqN a w hw
  have h3 := congrArg (fun T => T a) h2
  exact sub_eq_zero.1 ((hqa a).symm.trans h3)

/-- The terms of order zero in the Dirac operators of two normal sections are equal along the
curve. -/
theorem IsNormalSection.form_eq_and_spinor_eq :
    P₁ p.1 p.2 = P p.1 p.2 ∧ B₁ p.1 p.2 = B p.1 p.2 := by
  obtain ⟨h0', h1⟩ := h.self_of_nhds h0
  have hS := hσ.pathDeriv_derivMap_eq hσ₁ hd hn hn1 hv hv1 hp hp₁ h0 h
  have hN (w : ℍ[ℝ]) : normalVector e σ₁ p.1 p.2 w = normalVector e σ p.1 p.2 w := by
    rw [normalVector_eq_adjoint, normalVector_eq_adjoint, h1]
  have h2 := eq_zero_of_forall_mul_eq (hv1 p.1 p.2) (hn1 p.2)
    (x := (-(1 / 2 : ℝ)) • star (P₁ p.1 p.2 - P p.1 p.2)) (b := B₁ p.1 p.2 - B p.1 p.2)
    (N := normalVector e σ p.1 p.2) ?_ ?_ (fun w hw => hσ.norm_normalVector h0
      (interior_subset hp) hw) fun w hw => ?_
  · have h3 := star_eq_zero.1 ((smul_eq_zero.1 h2.1).resolve_left (by norm_num))
    exact ⟨sub_eq_zero.1 h3, sub_eq_zero.1 h2.2⟩
  · rw [mul_sub, hσ₁.imQ_mul_spinor, hσ.imQ_mul_spinor, sub_mul]
    abel
  · refine normalVector_imQ_mul fun a => ?_
    rw [defect, ← derivMap_apply, hσ.derivMap_imQ_mul hn hn1 hv hv1 h0 (interior_subset hp),
      derivMap_apply, neg_add_cancel]
  · let N (s : ℝ) (z : Y) : ℍ[ℝ] := alphaMap (v s z) (direction he u z) w
    have hNv (t : ℝ) (y : Y) : imQ (v t y) * N t y = N t y * imQ (direction he u y) :=
      imQ_mul_alphaPart (hv1 t y) (hn1 y)
    have hNw : N p.1 p.2 = w := (isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)).map_id w hw
    have h3 := curveOperator_eq_sum hn hv hσ h0 hp hNv
    have h4 := curveOperator_eq_sum hn hv hσ₁ h0' hp₁ hNv
    rw [hN, hS, ← h3, curveOperator, curveOperator, pathDirac_eq_sub P P₁, hN, hNw] at h4
    rw [smul_mul_assoc, smul_mul_assoc, mul_sub]
    linear_combination (norm := module) h4

end Unique

/-- Two positive multiples of a section are positive multiples of each other. -/
theorem IsPositiveMultiple.exists_norm_sub_smul_le {Y : Type*} {Ω Ω₁ : Set (ℝ × Y)} {c c₁ : ℝ}
    {σ₀ σ σ₁ : ℝ → Y → ℍ[ℝ]} (h : IsPositiveMultiple Ω c σ₀ σ)
    (h₁ : IsPositiveMultiple Ω₁ c₁ σ₀ σ₁) : ∃ C d : ℝ, 0 < d ∧ ∀ p ∈ Ω, p ∈ Ω₁ → ∃ f ∈ Icc d C,
      ‖σ p.1 p.2 - f • σ₁ p.1 p.2‖ ≤ C * ‖σ₁ p.1 p.2‖ ^ 2 := by
  obtain ⟨C, d, hd, h⟩ := h
  obtain ⟨C₁, d₁, hd₁, h₁⟩ := h₁
  refine ⟨max (C / d₁) ((C + C / d₁ * C₁) * (2 / d₁) ^ 2), d / max C₁ 1, by positivity,
    fun p hp hp₁ => ?_⟩
  obtain ⟨f, hf, hfC, -, hf1, -⟩ := h p hp
  obtain ⟨f₁, hf₁, hfC₁, hf2, hf3, -⟩ := h₁ p hp₁
  have hf0 : 0 < f := hd.trans_le hf
  have hf0₁ : 0 < f₁ := hd₁.trans_le hf₁
  have h2 : f / f₁ ≤ C / d₁ := div_le_div₀ (hf0.le.trans hfC) hfC hd₁ hf₁
  have h3 : ‖σ₀ p.1 p.2‖ ≤ 2 / d₁ * ‖σ₁ p.1 p.2‖ := by
    have h4 := norm_sub_norm_le (f₁ • σ₀ p.1 p.2) (σ₁ p.1 p.2)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg hf0₁.le] at h4
    rw [div_mul_eq_mul_div, le_div_iff₀ hd₁]
    nlinarith [norm_nonneg (σ₀ p.1 p.2)]
  refine ⟨f / f₁, ⟨div_le_div₀ hf0.le hf hf0₁ (hfC₁.trans (le_max_left _ _)),
    h2.trans (le_max_left _ _)⟩, ?_⟩
  have h4 : σ p.1 p.2 - (f / f₁) • σ₁ p.1 p.2 = (σ p.1 p.2 - f • σ₀ p.1 p.2) -
      (f / f₁) • (σ₁ p.1 p.2 - f₁ • σ₀ p.1 p.2) := by
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ hf0₁.ne']
    abel
  have hC : 0 ≤ C := hf0.le.trans hfC
  have hC₁ : 0 ≤ C₁ := hf0₁.le.trans hfC₁
  rw [h4]
  calc _ ≤ C * ‖σ₀ p.1 p.2‖ ^ 2 + C / d₁ * (C₁ * ‖σ₀ p.1 p.2‖ ^ 2) := by
        refine (norm_sub_le _ _).trans (add_le_add hf1 ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul h2 hf3 (norm_nonneg _) (by positivity)
    _ = (C + C / d₁ * C₁) * ‖σ₀ p.1 p.2‖ ^ 2 := by ring
    _ ≤ (C + C / d₁ * C₁) * (2 / d₁ * ‖σ₁ p.1 p.2‖) ^ 2 := by gcongr
    _ = (C + C / d₁ * C₁) * (2 / d₁) ^ 2 * ‖σ₁ p.1 p.2‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Functions that vanish on a curve are of the order `m + 1` near it, if their derivatives are of
the order `m`. -/
theorem IsCurveSetting.exists_norm_le_pow [T2Space Y] [CompactSpace Y]
    (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => q p.1 p.2)
    {G : Set (ℝ × Y)} (hG : G ⊆ Ω) (h0 : ∀ z ∈ G, σ z.1 z.2 = 0 → q z.1 z.2 = 0) {m : ℕ}
    (hm : ∀ k, ∃ K, ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ G →
      ‖pathDeriv e q p.1 p.2 (unit k)‖ ≤ K * ‖σ p.1 p.2‖ ^ m) :
    ∃ K, ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → foot p ∈ G →
      ‖q p.1 p.2‖ ≤ K * ‖σ p.1 p.2‖ ^ (m + 1) := by
  have hσ := h.isNormalSection
  have hd := h.isRetraction
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap h.exists_norm_le
  choose K hK using hm
  refine ⟨√(∑ k, |K k| ^ 2) * C, fun p hp hf => ?_⟩
  have h1 := norm_sub_foot_le hσ.contMDiff hσ.imQ_mul
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero) hn1 h.contMDiff h.dotProduct_self
    hd hC0 hC hp (hσ.mem_regularSet hn1 h.dotProduct_self (hG hf) (hd.eq_zero p hp)) (F := q)
    (K := √(∑ k, |K k| ^ 2) * ‖σ p.1 p.2‖ ^ m) fun x hx hxf =>
      ⟨.of_forall fun z => hq z, fun b => ?_⟩
  · rw [h0 _ hf (hd.eq_zero p hp), sub_zero] at h1
    exact h1.trans_eq (by ring)
  · rw [pathDeriv_eq_sum]
    refine (norm_sum_inner_smul_le _ b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg b))
    rw [← Real.sqrt_sq (pow_nonneg (norm_nonneg (σ p.1 p.2)) m), ← Real.sqrt_mul (by positivity),
      Finset.sum_mul]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((hK k x (hx.trans_lt hp) (hxf ▸ hf)).trans ?_) 2
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (norm_nonneg _) hx m) (by positivity)
      (abs_nonneg _)

/-- **Normal sections are unique** up to terms of third order, and the terms of order zero of their
Dirac operators are equal along the curve: `σ` and `σ₁` are positive multiples of `σ₀`. -/
theorem IsCurveSetting.exists_norm_sub_le [T2Space Y] [CompactSpace Y]
    (h : IsCurveSetting he u v Ω σ P B d foot R) (h₁ : IsNormalSection he u v Ω₁ σ₁ P₁ B₁)
    {σ₀ : ℝ → Y → ℍ[ℝ]} {c c₁ : ℝ} (hσ : IsPositiveMultiple Ω c σ₀ σ)
    (hσ₁ : IsPositiveMultiple Ω₁ c₁ σ₀ σ₁) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
      foot p ∈ interior Ω → foot p ∈ interior Ω₁ →
        ‖σ₁ p.1 p.2 - σ p.1 p.2‖ ≤ C * ‖σ p.1 p.2‖ ^ 3 ∧
          ‖P₁ p.1 p.2 - P p.1 p.2‖ ≤ C * ‖σ p.1 p.2‖ ∧
            ‖B₁ p.1 p.2 - B p.1 p.2‖ ≤ C * ‖σ p.1 p.2‖ := by
  have hs := h.isNormalSection
  have hd := h.isRetraction
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  set G := interior Ω ∩ interior Ω₁
  have hG : G ⊆ Ω := inter_subset_left.trans interior_subset
  -- the first derivatives at the zeros
  obtain ⟨D, δ, hδ, hD⟩ := hσ.exists_norm_sub_smul_le hσ₁
  have h2 (x : ℝ × Y) (hx : x ∈ G) (h0 : σ x.1 x.2 = 0) :
      σ₁ x.1 x.2 = 0 ∧ derivMap e σ₁ x = derivMap e σ x := by
    have h3 : σ₁ x.1 x.2 = 0 := (hσ₁.eq_zero_iff (interior_subset hx.2)).2
      ((hσ.eq_zero_iff (interior_subset hx.1)).1 h0)
    refine ⟨h3, ContinuousLinearMap.ext fun a => ?_⟩
    rw [derivMap_apply, derivMap_apply]
    refine (hs.pathDeriv_eq h₁ hn h.contMDiff (interior_subset hx.1) (interior_subset hx.2) h0 h3 hδ
      (C := D) ?_ a).symm
    filter_upwards [mem_interior_iff_mem_nhds.1 hx.1, mem_interior_iff_mem_nhds.1 hx.2] using hD
  have h3 (x : ℝ × Y) (hx : x ∈ G) : ∀ᶠ z in 𝓝 x, σ z.1 z.2 = 0 → σ₁ z.1 z.2 = 0 ∧
      derivMap e σ₁ z = derivMap e σ z := by
    filter_upwards [(isOpen_interior.inter isOpen_interior).mem_nhds hx] using h2
  -- the differences have bounded derivatives
  have hb {f g : ℝ → Y → ℍ[ℝ]} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g) :
      HasBoundedDerivs e fun t y => f t y - g t y :=
    (hf.prodMk he hg).comp he (Φ := fun x => x.1 - x.2) (contDiff_fst.sub contDiff_snd)
  have hb1 {f : ℝ → Y → ℍ[ℝ]} (hf : HasBoundedDerivs e f)
      (hf0 : ∀ z ∈ G, σ z.1 z.2 = 0 → f z.1 z.2 = 0) : ∃ K, ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d →
        foot p ∈ G → ‖f p.1 p.2‖ ≤ K * ‖σ p.1 p.2‖ ^ 1 :=
    h.exists_norm_le_pow hf.contMDiff hG hf0 fun k => (hf.exists_norm_le [k]).imp
      fun K hK p _ _ => (hK p.1 p.2).trans_eq (by rw [pow_zero, mul_one])
  have hq := hb ⟨h₁.contMDiff, fun l => (h₁.exists_norm_le l).imp fun C hC t y => (hC t y).1⟩
    ⟨hs.contMDiff, fun l => (hs.exists_norm_le l).imp fun C hC t y => (hC t y).1⟩
  have hP := hb ⟨h₁.contMDiff_form, fun l => (h₁.exists_norm_le l).imp fun C hC t y => (hC t y).2.1⟩
    ⟨hs.contMDiff_form, fun l => (hs.exists_norm_le l).imp fun C hC t y => (hC t y).2.1⟩
  have hB := hb ⟨h₁.contMDiff_spinor,
    fun l => (h₁.exists_norm_le l).imp fun C hC t y => (hC t y).2.2⟩
    ⟨hs.contMDiff_spinor, fun l => (hs.exists_norm_le l).imp fun C hC t y => (hC t y).2.2⟩
  have hPB (z : ℝ × Y) (hz : z ∈ G) (h0 : σ z.1 z.2 = 0) := hs.form_eq_and_spinor_eq h₁ hd hn hn1
    h.contMDiff h.dotProduct_self hz.1 hz.2 h0 (h3 z hz)
  obtain ⟨C₁, hC₁⟩ := hb1 hP fun z hz h0 => sub_eq_zero.2 (hPB z hz h0).1
  obtain ⟨C₂, hC₂⟩ := hb1 hB fun z hz h0 => sub_eq_zero.2 (hPB z hz h0).2
  have hq1 (t : ℝ) (y : Y) (a : ℍ[ℝ]) : pathDeriv e (fun t y => σ₁ t y - σ t y) t y a =
      pathDeriv e σ₁ t y a - pathDeriv e σ t y a :=
    pathDeriv_sub (h₁.contMDiff.mdifferentiableAt (by simp))
      (hs.contMDiff.mdifferentiableAt (by simp)) a
  obtain ⟨C₃, hC₃⟩ := h.exists_norm_le_pow (m := 2) hq.contMDiff hG
    (fun z hz h0 => sub_eq_zero.2 ((h2 z hz h0).1.trans h0.symm)) fun k =>
      h.exists_norm_le_pow (m := 1) (hq.pathDeriv he k).contMDiff hG (fun z hz h0 => by
        rw [hq1, ← derivMap_apply, (h2 z hz h0).2, derivMap_apply, sub_self]) fun j =>
          hb1 ((hq.pathDeriv he k).pathDeriv he j) fun z hz h0 => by
            simp only [hq1]
            rw [pathDeriv_sub ((contMDiff_pathDeriv he h₁.contMDiff _).mdifferentiableAt (by simp))
              ((contMDiff_pathDeriv he hs.contMDiff _).mdifferentiableAt (by simp)),
              ← pathDeriv_derivMap_apply h₁.contMDiff he,
              ← pathDeriv_derivMap_apply hs.contMDiff he, hs.pathDeriv_derivMap_eq h₁ hd hn hn1
                h.contMDiff h.dotProduct_self hz.1 hz.2 h0 (h3 z hz), sub_self]
  refine ⟨max |C₃| (max |C₁| |C₂|), by positivity, fun p hp hf hf₁ => ⟨?_, ?_, ?_⟩⟩
  · refine (hC₃ p hp ⟨hf, hf₁⟩).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self _).trans (le_max_left _ _)
  · refine (hC₁ p hp ⟨hf, hf₁⟩).trans ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((le_max_left _ _).trans
      (le_max_right _ _))) (norm_nonneg _)
  · refine (hC₂ p hp ⟨hf, hf₁⟩).trans ?_
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((le_max_right _ _).trans
      (le_max_right _ _))) (norm_nonneg _)

end SeibergWitten.VortexSurface
