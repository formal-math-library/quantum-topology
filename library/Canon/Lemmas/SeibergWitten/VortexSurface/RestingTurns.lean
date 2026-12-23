/-
Two normal sections with the same zeros at an end.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.SpinCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.EndRules
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingSheets

/-!
# Rotations between normal sections

Let the zeros of two normal sections tend to the same point at an end of the time, and let the unit
vectors of the sections have the same limit there. The derivative of the limit of each section is
an isometry of the normal plane of the zeros onto a complex line of spinors, and it respects the
complex structures. So the two derivatives differ by a rotation. We deduce that two curves have
common limits of functions on their strips, if their sheets come to rest at the same places.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_derivMap_eq_mul`: the rotation at a zero.
* `SeibergWitten.VortexSurface.AreRestingSheets.eventually_eq_zero_iff`: the zeros of the limit.
* `SeibergWitten.VortexSurface.AreRestingSheets.exists_common_liftEnd`: **common limits.**
-/

open Complex Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A quaternion that commutes with an imaginary unit is a complex number. -/
private theorem exists_eq_add_smul {v k : ℍ[ℝ]} (hv : v * v = -1) (hk : k * v = v * k) :
    ∃ a b : ℝ, k = a + b • v := by
  have h1 := eq_inner_smul_of_commute hv (p := k - k.re) (by simp)
    (by rw [sub_mul, mul_sub, hk, Quaternion.coe_commutes])
  exact ⟨k.re, ⟪v, k - k.re⟫, by rw [← h1, add_sub_cancel]⟩

/-- Quaternions that anticommute with an imaginary unit are a complex line. -/
private theorem exists_eq_mul {v x y : ℍ[ℝ]} (hv : v * v = -1) (hx : x * v = -(v * x))
    (hy : y * v = -(v * y)) (hy0 : y ≠ 0) : ∃ a b : ℝ, x = (a + b • v) * y := by
  have h1 : y⁻¹ * v = -(v * y⁻¹) := by
    rw [inv_mul_eq_iff_eq_mul₀ hy0, mul_neg, ← mul_assoc, hy, neg_mul, neg_neg, mul_assoc,
      mul_inv_cancel₀ hy0, mul_one]
  obtain ⟨a, b, h2⟩ := exists_eq_add_smul (k := x * y⁻¹) hv (by
    rw [mul_assoc, h1, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc])
  exact ⟨a, b, by rw [← h2, inv_mul_cancel_right₀ hy0]⟩

/-- Maps of a quaternion line onto a complex line, complex linear and isometric across the kernel,
differ by a rotation. -/
private theorem exists_mul_eq {v : ℍ[ℝ]} (hv : v * v = -1) {D D₁ : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h0 : D 1 = 0)
    (h0₁ : D₁ 1 = 0) (hD : ∀ b, D (v * b) = -(v * D b)) (hD₁ : ∀ b, D₁ (v * b) = -(v * D₁ b))
    {a : ℍ[ℝ]} (ha : ‖a‖ = 1) (hDa : D (D.adjoint a) = a) (hDa₁ : D₁ (D₁.adjoint a) = a) :
    ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ ∀ b, D₁ b = D b * w := by
  have hv1 : ‖v‖ = 1 := by
    have h1 : ‖v‖ * ‖v‖ = 1 := by rw [← norm_mul, hv, norm_neg, norm_one]
    nlinarith [norm_nonneg v]
  have hvs : star v = -v := by
    have h1 : v * star v = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hv1]
      simp
    have h2 : v ≠ 0 := norm_ne_zero_iff.1 (by rw [hv1]; exact one_ne_zero)
    exact mul_left_cancel₀ h2 (by rw [h1, mul_neg, hv, neg_neg])
  have hlin {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hD : ∀ b, D (v * b) = -(v * D b)) (α β : ℝ) (y : ℍ[ℝ]) :
      D ((α + β • v) * y) = (α - β • v) * D y := by
    rw [add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, Quaternion.coe_mul_eq_smul,
      Quaternion.coe_mul_eq_smul, map_add, map_smul, map_smul, hD, smul_neg, sub_eq_add_neg]
  have hanti {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h0 : D 1 = 0) (hD : ∀ b, D (v * b) = -(v * D b)) :
      D.adjoint a * v = -(v * D.adjoint a) := by
    have h1 : ⟪D.adjoint a, 1⟫ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_right]
    have h2 : ⟪D.adjoint a, v⟫ = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, ← mul_one v, hD, h0, mul_zero, neg_zero,
        inner_zero_right]
    rw [Quaternion.inner_def, star_one, mul_one] at h1
    rw [Quaternion.inner_def, hvs, mul_neg, Quaternion.re_neg, neg_eq_zero] at h2
    have h3 : star (D.adjoint a) = -D.adjoint a := Quaternion.star_eq_neg.2 h1
    have h4 : star (D.adjoint a * v) = -(D.adjoint a * v) := Quaternion.star_eq_neg.2 h2
    rw [star_mul, hvs, h3, neg_mul_neg] at h4
    rw [h4, neg_neg]
  have hnorm {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hDa : D (D.adjoint a) = a) : ‖D.adjoint a‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, ContinuousLinearMap.adjoint_inner_left, hDa,
      ← norm_eq_sqrt_real_inner, ha]
  have hb0 : D.adjoint a ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm hDa]; exact one_ne_zero)
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
  have hrot (α β : ℝ) : ‖(α - β • v : ℍ[ℝ])‖ = ‖(α + β • v : ℍ[ℝ])‖ := by
    rw [← norm_star (α + β • v : ℍ[ℝ])]
    simp [hvs, sub_eq_add_neg]
  have h1 : ‖D₁ (D.adjoint a)‖ = 1 := by
    obtain ⟨α, β, h1⟩ := exists_eq_mul hv (hanti h0₁ hD₁) (hanti h0 hD) hb0
    have h2 := congrArg norm h1
    rw [norm_mul, hnorm hDa, hnorm hDa₁, mul_one] at h2
    have h3 := congrArg norm hDa₁
    rwa [h1, hlin hD₁, norm_mul, hrot, ← h2, one_mul, ha] at h3
  refine ⟨a⁻¹ * D₁ (D.adjoint a), by rw [norm_mul, norm_inv, ha, h1, inv_one, one_mul], fun b => ?_⟩
  let p : ℍ[ℝ] := (1 / 2 : ℝ) • (b - v * b * v)
  let q : ℍ[ℝ] := (1 / 2 : ℝ) • (b + v * b * v)
  have hb : b = p + q := by
    simp only [p, q]
    module
  obtain ⟨α, β, hp⟩ := exists_eq_add_smul (k := p) hv (by
    simp only [p, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc, hv]
    simp only [← mul_assoc, hv]
    simp [add_comm])
  obtain ⟨γ, δ, hq⟩ := exists_eq_mul (x := q) hv (by
    simp only [q, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, hv]
    simp only [← mul_assoc, hv]
    simp) (hanti h0 hD) hb0
  have hp0 {D : ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (h0 : D 1 = 0) (hD : ∀ b, D (v * b) = -(v * D b)) : D p = 0 := by
    rw [hp, ← mul_one (α + β • v : ℍ[ℝ]), hlin hD, h0, mul_zero]
  rw [hb, map_add, map_add, hp0 h0 hD, hp0 h0₁ hD₁, zero_add, zero_add, hq, hlin hD, hlin hD₁, hDa,
    mul_assoc, mul_inv_cancel_left₀ ha0]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v₁ : ℝ → Y → Fin 3 → ℝ} {Ω Ω₁ : Set (ℝ × Y)}
  {σ A B σ₁ A₁ B₁ : ℝ → Y → ℍ[ℝ]} {d d₁ : ℝ} {foot foot₁ : ℝ × Y → ℝ × Y}
  {R R₁ : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {ς : ℝ} {s s₁ ν ν₁ : Y → ℍ[ℝ]} {l l₁ : Filter (ℝ × Y)} {y : Y}

/-- The derivative of the limit of a normal section at a limit of zeros. -/
private theorem IsCurveSetting.derivMap_limit (hS : IsCurveSetting he u v Ω σ A B d foot R)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hς : |ς| = 1) (hσs : HasEnd e s fun t => σ (ς * t))
    (hν : Continuous ν) (hv : HasEnd e ν fun t y => imQ (v (ς * t) y)) [l.NeBot]
    (hl : l ≤ lateZeros σ ς y) (hΩ : ∀ᶠ p in l, p ∈ Ω) :
    let D := derivMap e (fun _ => s) (0, y)
    ν y * ν y = -1 ∧ D 1 = 0 ∧ (∀ b, D (ν y * b) = -(ν y * D b)) ∧
      ∀ a, ν y * a = a * imQ (direction he u y) → D (D.adjoint a) = a := by
  intro D
  obtain ⟨h1, h2, h3⟩ := tendsto_lateZeros.1 (tendsto_id'.2 hl)
  have hσ := hS.isNormalSection.contMDiff
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have h4 : Tendsto (fun p : ℝ × Y => imQ (v p.1 p.2)) l (𝓝 (ν y)) :=
    HasEnd.tendsto_late (σ := fun t y => imQ (v t y)) hv hς h1 h2 hν
  have h5 {b : ℝ × Y → ℍ[ℝ]} {b₀ : ℍ[ℝ]} (hb : Tendsto b l (𝓝 b₀)) :
      Tendsto (fun p => derivMap e σ p (b p)) l (𝓝 (D b₀)) := by
    simp only [derivMap_apply, D]
    exact hσs.tendsto_pathDeriv_late (he := he) hς h1 h2 hσ hs hb
  have h6 : Tendsto (fun p : ℝ × Y => imQ (direction he u p.2)) l (𝓝 (imQ (direction he u y))) :=
    ((contMDiff_imQ hn).continuous.tendsto y).comp h2
  refine ⟨tendsto_nhds_unique (h4.mul h4) ?_, by simp [D, derivMap_apply, pathDeriv], fun b => ?_,
    fun a ha => ?_⟩
  · exact tendsto_const_nhds.congr fun p => (imQ_mul_self_of_dotProduct_self
      (hS.dotProduct_self _ _)).symm
  · refine tendsto_nhds_unique (h5 (h4.mul_const b))
      ((h4.mul (h5 tendsto_const_nhds)).neg.congr' ?_)
    filter_upwards [h3, hΩ] with p hp hp'
    exact (hS.isNormalSection.derivMap_imQ_mul hn hn1 hS.contMDiff hS.dotProduct_self hp hp' b).symm
  · have h7 : Tendsto (fun p : ℝ × Y => alphaPart (v p.1 p.2) (direction he u p.2) a) l (𝓝 a) := by
      have h7 := (tendsto_const_nhds (x := a) (f := l)).sub ((h4.mul_const a).mul h6)
      rw [ha, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 y), mul_neg, mul_one, sub_neg_eq_add]
        at h7
      refine (h7.const_smul (1 / 2 : ℝ)).trans_eq ?_
      congr 1
      module
    have h8 : Tendsto (fun p : ℝ × Y => (derivMap e σ p).adjoint
        (alphaPart (v p.1 p.2) (direction he u p.2) a)) l (𝓝 (D.adjoint a)) := by
      simp only [← normalVector_eq_adjoint, D]
      exact tendsto_finsetSum _ fun k _ => ((hσs.tendsto_pathDeriv_late (he := he) hς h1 h2 hσ hs
        tendsto_const_nhds).inner h7).smul_const _
    refine tendsto_nhds_unique (h5 h8) (h7.congr' ?_)
    filter_upwards [h3, hΩ] with p hp hp'
    exact ((hS.apply_adjoint_derivMap hp' hp).1 _ (imQ_mul_alphaPart (hS.dotProduct_self _ _)
      (hn1 _))).symm

/-- **Two normal sections with the same zeros** and the same direction at an end of the time differ
there by a rotation. -/
theorem IsCurveSetting.exists_derivMap_eq_mul (hS : IsCurveSetting he u v Ω σ A B d foot R)
    (hS₁ : IsCurveSetting he u v₁ Ω₁ σ₁ A₁ B₁ d₁ foot₁ R₁) (hς : |ς| = 1)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₁)
    (hσs : HasEnd e s fun t => σ (ς * t)) (hσs₁ : HasEnd e s₁ fun t => σ₁ (ς * t))
    (hν : Continuous ν) (hν₁ : Continuous ν₁) (hv : HasEnd e ν fun t y => imQ (v (ς * t) y))
    (hv₁ : HasEnd e ν₁ fun t y => imQ (v₁ (ς * t) y)) (h : ν y = ν₁ y) [l.NeBot] [l₁.NeBot]
    (hl : l ≤ lateZeros σ ς y) (hl₁ : l₁ ≤ lateZeros σ₁ ς y) (hΩ : ∀ᶠ p in l, p ∈ Ω)
    (hΩ₁ : ∀ᶠ p in l₁, p ∈ Ω₁) :
    ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ ∀ b,
      derivMap e (fun _ => s₁) (0, y) b = derivMap e (fun _ => s) (0, y) b * w := by
  obtain ⟨h1, h2, h3, h4⟩ := hS.derivMap_limit hs hς hσs hν hv hl hΩ
  obtain ⟨-, h5, h6, h7⟩ := hS₁.derivMap_limit hs₁ hς hσs₁ hν₁ hv₁ hl₁ hΩ₁
  rw [← h] at h6 h7
  obtain ⟨n, hn, hn1⟩ : ∃ n : Fin 3 → ℝ, imQ n = ν y ∧ n ⬝ᵥ n = 1 := by
    obtain ⟨h8, h9, -⟩ := tendsto_lateZeros.1 (tendsto_id'.2 hl)
    have h10 : (ν y).re = 0 := tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp
      (HasEnd.tendsto_late (σ := fun t y => imQ (v t y)) hv hς h8 h9 hν)) tendsto_const_nhds
    have h11 := congrArg (fun q : ℍ[ℝ] => q.re) h1
    simp only [Quaternion.re_mul, h10, Quaternion.re_neg, Quaternion.re_one] at h11
    refine ⟨![(ν y).imI, (ν y).imJ, (ν y).imK], ?_, ?_⟩
    · ext <;> simp [h10, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val]
      linarith
  obtain ⟨q, hq⟩ := exists_alphaPart_ne_zero n (direction he u y)
  have ha : ν y * (‖alphaPart n (direction he u y) q‖⁻¹ • alphaPart n (direction he u y) q) =
      ‖alphaPart n (direction he u y) q‖⁻¹ • alphaPart n (direction he u y) q *
        imQ (direction he u y) := by
    rw [← hn, mul_smul_comm, imQ_mul_alphaPart hn1 (dotProduct_direction_self he u
      (hS.field_ne_zero _)), smul_mul_assoc]
  exact exists_mul_eq h1 h2 h5 h3 h6 (norm_smul_inv_norm hq) (h4 _ ha) (h7 _ ha)

namespace AreRestingSheets

variable {ι : Type*} {n : ℕ} {c T T₁ x : ℝ} {W : Fin n → Set ℝ} {π π₁ : ℝ × Y → ℂ} {I J : ι → Set ℝ}
  {P : ι → ℝ → Y} {L L' L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]}
  {q q' q₁ q₁' : ι → ℝ → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]} {F F₁ : ι → ℂ → ℝ × Y} {κ : ι}

/-- **The zeros of the limit** near a point of an arc are the points of the arc. -/
theorem eventually_eq_zero_iff [T2Space Y] [CompactSpace Y]
    (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P q q' F)
    (hS : IsCurveSetting he u v Ω σ A B d foot R) (hς : |ς| = 1) (hc : 0 < c)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hσs : HasEnd e s fun t => σ (ς * t))
    (hI : IsOpen (I κ)) (hx : x ∈ I κ) (hP : InjOn (P κ) (I κ)) :
    ∀ᶠ y in 𝓝 (P κ x), s y = 0 ↔ y ∈ P κ '' I κ := by
  have h1 (x' : ℝ) (hx' : x' ∈ I κ) := h.apply_arc hS hς hc hs hσs hI hx'
  have h2 : HasEnd e s fun t => (fun _ => s : ℝ → Y → ℍ[ℝ]) (1 * t) :=
    hasEnd_of_eq he (σ := fun _ => s) (hs.comp contMDiff_snd) (R := 0) fun _ _ _ _ _ => rfl
  have h3 := h.continuousOn_arc hς (κ := κ)
  have h4 : ContinuousOn (fun z : ℂ => (z.im, P κ z.re)) {z | z.re ∈ I κ ∧ 0 ≤ 1 * z.im} :=
    continuous_im.continuousOn.prodMk (h3.comp continuous_re.continuousOn fun z hz => hz.1)
  have h5 (x' : ℝ) (hx' : x' ∈ I κ) : Tendsto (fun z : ℂ => P κ z.re)
      (comap re (𝓝 x') ⊓ comap (fun z => 1 * z.im) atTop) (𝓝 (P κ x')) :=
    ((h3.continuousAt (hI.mem_nhds hx')).tendsto.comp tendsto_comap).mono_left inf_le_left
  have h6 := HasEnd.eventually_exists_eq_sheet he (σ := fun _ => s) abs_one one_pos
    (hs.comp contMDiff_snd) hs h2 hI hx hP (h1 x hx).2 h4
    (fun z hz _ => ⟨(one_mul z.im).symm, (h1 _ hz).1⟩) h5 (hI.mem_nhds hx)
  obtain ⟨⟨T', U⟩, ⟨-, hU⟩, hTU⟩ := ((atTop_basis.comap fun p : ℝ × Y => 1 * p.1).inf
    ((𝓝 (P κ x)).basis_sets.comap Prod.snd)).eventually_iff.1 h6
  filter_upwards [hU] with y hy
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨z, hz, -, hzy⟩ := hTU (x := (T', y)) ⟨by simp, hy⟩ h0
    exact ⟨z.re, hz, congrArg Prod.snd hzy⟩
  · rintro ⟨x', hx', rfl⟩
    exact (h1 x' hx').1

/-- **Two curves whose sheets come to rest at the same places**, with the same direction: their
sections differ there by rotations. -/
theorem exists_pathDeriv_eq_mul (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P q q' F)
    (h₁ : AreRestingSheets he u c ς T₁ W v₁ Ω₁ σ₁ π₁ L₁ L₁' I J P q₁ q₁' F₁)
    (hS : IsCurveSetting he u v Ω σ A B d foot R)
    (hS₁ : IsCurveSetting he u v₁ Ω₁ σ₁ A₁ B₁ d₁ foot₁ R₁) (hς : |ς| = 1) (hc : 0 < c)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₁)
    (hσs : HasEnd e s fun t => σ (ς * t)) (hσs₁ : HasEnd e s₁ fun t => σ₁ (ς * t))
    (hν : Continuous ν) (hν₁ : Continuous ν₁) (hv : HasEnd e ν fun t y => imQ (v (ς * t) y))
    (hv₁ : HasEnd e ν₁ fun t y => imQ (v₁ (ς * t) y)) (hI : ∀ κ, IsOpen (I κ))
    (hνν : ∀ κ, ∀ x ∈ I κ, ν (P κ x) = ν₁ (P κ x)) :
    ∃ w : Y → ℍ[ℝ], ∀ κ, ∀ x ∈ I κ, ‖w (P κ x)‖ = 1 ∧ ∀ b,
      pathDeriv e (fun _ => s₁) 0 (P κ x) b =
        pathDeriv e (fun _ => s) 0 (P κ x) b * w (P κ x) := by
  suffices h2 : ∀ y ∈ ⋃ κ, P κ '' I κ, ∃ w : ℍ[ℝ], ‖w‖ = 1 ∧ ∀ b,
      pathDeriv e (fun _ => s₁) 0 y b = pathDeriv e (fun _ => s) 0 y b * w by
    choose! w hw using h2
    exact ⟨w, fun κ x hx => hw _ (mem_iUnion.2 ⟨κ, mem_image_of_mem _ hx⟩)⟩
  intro y hy
  obtain ⟨κ, x, hx, rfl⟩ := mem_iUnion.1 hy
  let f : Filter ℂ := comap re (𝓝 x) ⊓ comap (fun z => ς * z.im) atTop
  have hf : f.NeBot := (((𝓝 x).basis_sets.comap re).inf (atTop_basis.comap _)).neBot_iff.2
    fun {p} hp => ⟨⟨x, ς * p.2⟩, show x ∈ p.1 from mem_of_mem_nhds hp.1, by
      change p.2 ≤ ς * (ς * p.2)
      rw [← mul_assoc, ← abs_mul_abs_self, hς, one_mul, one_mul]⟩
  have hf1 : Tendsto re f (𝓝 x) := tendsto_comap.mono_left inf_le_left
  have hf2 : Tendsto (fun z => ς * z.im) f atTop := tendsto_comap.mono_left inf_le_right
  have h2 {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ : ℝ → Y → ℍ[ℝ]} {π : ℝ × Y → ℂ}
      {L L' : ℝ × Y → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]} {T : ℝ}
      {q q' : ι → ℝ → EuclideanSpace ℂ (Fin n) →L[ℝ] ℍ[ℝ]} {F : ι → ℂ → ℝ × Y}
      (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P q q' F) :
      map (F κ) f ≤ lateZeros σ ς (P κ x) ∧ ∀ᶠ p in map (F κ) f, p ∈ Ω := by
    have h2 : ∀ᶠ z in f, z.re ∈ I κ ∧ T ≤ ς * z.im :=
      (hf1.eventually_mem ((hI κ).mem_nhds hx)).and (hf2.eventually_ge_atTop T)
    refine ⟨tendsto_lateZeros.2 ⟨(hf2.const_mul_atTop hc).congr' ?_, (h.tendsto κ x hx).1, ?_⟩,
      eventually_map.2 ?_⟩ <;> filter_upwards [h2] with z hz
    · rw [(h.mem κ z hz.1 hz.2).1, mul_left_comm]
    · exact (h.mem κ z hz.1 hz.2).2.2.1
    · exact interior_subset (h.mem κ z hz.1 hz.2).2.1
  simpa only [derivMap_apply] using hS.exists_derivMap_eq_mul hS₁ hς hs hs₁ hσs hσs₁ hν hν₁ hv hv₁
    (hνν κ x hx) (h2 h).1 (h2 h₁).1 (h2 h).2 (h2 h₁).2

/-- **Two curves whose sheets come to rest at the same places**, with the same direction, have
common limits of functions on their strips, if these limits differ by rotations as the sections do.
-/
theorem exists_common_liftEnd [T2Space Y] [CompactSpace Y] [Finite ι]
    (h : AreRestingSheets he u c ς T W v Ω σ π L L' I J P q q' F)
    (h₁ : AreRestingSheets he u c ς T₁ W v₁ Ω₁ σ₁ π₁ L₁ L₁' I J P q₁ q₁' F₁)
    (hS : IsCurveSetting he u v Ω σ A B d foot R)
    (hS₁ : IsCurveSetting he u v₁ Ω₁ σ₁ A₁ B₁ d₁ foot₁ R₁) (hς : |ς| = 1) (hc : 0 < c)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hs₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₁)
    (hσs : HasEnd e s fun t => σ (ς * t)) (hσs₁ : HasEnd e s₁ fun t => σ₁ (ς * t))
    (hν : Continuous ν) (hν₁ : Continuous ν₁) (hv : HasEnd e ν fun t y => imQ (v (ς * t) y))
    (hv₁ : HasEnd e ν₁ fun t y => imQ (v₁ (ς * t) y)) (hI : ∀ κ, IsOpen (I κ))
    (hJ : ∀ κ, IsCompact (J κ)) (hJI : ∀ κ, J κ ⊆ I κ) (hP : ∀ κ, InjOn (P κ) (I κ))
    (hνν : ∀ κ, ∀ x ∈ I κ, ν (P κ x) = ν₁ (P κ x))
    (hq : ∀ κ, ∀ x ∈ I κ, ∀ w : ℍ[ℝ], (∀ b, pathDeriv e (fun _ => s₁) 0 (P κ x) b =
      pathDeriv e (fun _ => s) 0 (P κ x) b * w) →
        ∀ b, q₁ κ x b = q κ x b * w ∧ q₁' κ x b = q' κ x b * w)
    {V : Fin n → Set ℝ}
    (hV : ∀ κ, ∀ x ∈ J κ, ∃ j b, x ∈ V j ∧ q κ x (EuclideanSpace.single j b) ≠ 0) :
    ∃ Q : LiftEnd Y n, IsClosed Q.Z ∧ (∀ y ∈ Q.Z, (∃ j b, Q.s y ∈ V j ∧
        pathDeriv e (fun _ => s) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0 ∧
        pathDeriv e (fun _ => s₁) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0) ∧
        ν y = ν₁ y ∧ ∀ᶠ z in 𝓝 y, s z = 0 ↔ s₁ z = 0) ∧
      Q.IsEnd e c ς W σ π L L' ∧ Q.IsEnd e c ς W σ₁ π₁ L₁ L₁' := by
  obtain ⟨w, hw⟩ := h.exists_pathDeriv_eq_mul h₁ hS hS₁ hς hc hs hs₁ hσs hσs₁ hν hν₁ hv hv₁ hI hνν
  obtain ⟨Q, hQZ, hQc, hQ, hQ1, hQ2⟩ := h.exists_liftEnd h₁ hS hS₁ hς hc hs hs₁ hσs hσs₁ hI hJ hJI
    hP (fun κ x hx => ⟨(hw κ x hx).1, (hw κ x hx).2, hq κ x hx _ (hw κ x hx).2⟩) hV
  refine ⟨Q, hQc, fun y hy => ?_, hQ1, hQ2⟩
  obtain ⟨j, b, hj, hb⟩ := hQ y hy
  rw [hQZ] at hy
  obtain ⟨κ, x, hx, rfl⟩ := mem_iUnion.1 hy
  replace hx := hJI κ hx
  refine ⟨⟨j, b, hj, hb, ?_⟩, hνν κ x hx, ?_⟩
  · rw [(hw κ x hx).2]
    exact mul_ne_zero hb (norm_ne_zero_iff.1 (by rw [(hw κ x hx).1]; exact one_ne_zero))
  · filter_upwards [h.eventually_eq_zero_iff hS hς hc hs hσs (hI κ) hx (hP κ),
      h₁.eventually_eq_zero_iff hS₁ hς hc hs₁ hσs₁ (hI κ) hx (hP κ)] with y h2 h3
    rw [h2, h3]

end AreRestingSheets

end SeibergWitten.VortexSurface
