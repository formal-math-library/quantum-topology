/-
The planes along a holomorphic curve are nearly integrable.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscChart
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldCommutator
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionCoordinates

/-!
# Planes along a holomorphic curve

Let `σ` be a section that is zero on a holomorphic curve, with planes that are orthogonal to the
normal vectors of the curve at the points of the curve. The commutators of vector fields in the
planes are in the planes at the curve, because the curve is tangent to them. So the planes are
integrable up to multiples of `σ`.

## Main results

* `SeibergWitten.VortexSurface.alphaPart_fieldCommutator_foot`: the commutators at the curve.
* `SeibergWitten.VortexSurface.exists_isNearlyIntegrable`: the planes are nearly integrable.
-/

open Filter Manifold Module MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v m : ℝ → Y → Fin 3 → ℝ} {d K : ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- At the curve the section is constant along the planes. -/
theorem IsNormalSection.pathDeriv_betaPart (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hK : HasFieldBounds he u v σ P B K) {t : ℝ} {y : Y}
    (h0 : σ t y = 0) (hm1 : m t y ⬝ᵥ m t y = 1)
    (hm2 : ∀ w : ℍ[ℝ], imQ (v t y) * w = w * imQ (direction he u y) →
      normalVector e σ t y w * imQ (m t y) = imQ (v t y) * normalVector e σ t y w) (x : ℍ[ℝ]) :
    pathDeriv e σ t y (betaPart (v t y) (m t y) x) = 0 := by
  set D := pathDeriv e σ t y (betaPart (v t y) (m t y) x) with hD
  have h1 : betaPart (v t y) (direction he u y) D = 0 := by
    have h2 := hK.norm_betaPart_le t y (betaPart (v t y) (m t y) x)
    rw [h0, norm_zero, mul_zero, zero_mul] at h2
    exact norm_le_zero_iff.1 h2
  set w := alphaPart (v t y) (direction he u y) D with hw
  have hwL : w ∈ lineSpace (v t y) (direction he u y) :=
    (isProj_alphaMap (hv1 t y) (hn1 y)).map_mem D
  have h2 : ⟪w, D⟫ = 0 := by
    have h3 := inner_normalVector (e := e) (σ := σ) (t, y) w (betaPart (v t y) (m t y) x)
    rw [derivMap_apply] at h3
    rw [hD, ← h3]
    have h4 : alphaPart (v t y) (m t y) (normalVector e σ t y w) = normalVector e σ t y w :=
      (isProj_alphaMap (hv1 t y) hm1).map_id _ (hm2 w hwL).symm
    have h5 : alphaPart (v t y) (m t y) (betaPart (v t y) (m t y) x) = 0 := by
      rw [alphaPart, imQ_mul_betaPart (hv1 t y) hm1, neg_mul, mul_assoc,
        imQ_mul_self_of_dotProduct_self hm1, mul_neg_one, neg_neg, sub_self, smul_zero]
    show ⟪normalVector e σ t y w, _⟫ = 0
    rw [← h4, inner_alphaPart, h5, inner_zero_right]
  have h3 := alphaPart_add_betaPart (v t y) (direction he u y) D
  rw [h1, add_zero] at h3
  rwa [hw, h3, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h2

/-- Every vector along the curve is the image of one at a given point of the normal disc. -/
theorem exists_apply_eq_of_derivMap
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hd : IsRetraction e σ d foot R) {C : ℝ} {p : ℝ × Y} (hp : ‖σ p.1 p.2‖ < d)
    (hC : ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖) (hf : foot p ∈ regularSet e σ) {x : ℍ[ℝ]}
    (hx : pathDeriv e σ (foot p).1 (foot p).2 x = 0) : ∃ h, R p.1 p.2 h = x := by
  have h1 (h : ℍ[ℝ]) := derivMap_foot_apply hσ hd hp h
  have h2 (h : ℍ[ℝ]) := (isProj_alphaMap (hv1 p.1 p.2) (hn1 p.2)).map_mem
    (pathDeriv e σ p.1 p.2 h)
  obtain ⟨h, hh⟩ := exists_apply_eq_toLp (injective_discMap hC)
    (K := LinearMap.ker (derivMap e σ (foot p) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]))
    (L := lineSpace (v p.1 p.2) (direction he u p.2)) (fun h => by rw [discMap_apply]; exact h1 h)
    (fun h => by rw [discMap_apply]; exact h2 h)
    (finrank_add_finrank_le (hv1 _ _) (hn1 _) hf) (k := x) (l := 0)
    ((derivMap_apply σ (foot p) x).trans hx) (Submodule.zero_mem _)
  rw [discMap_apply] at hh
  exact ⟨h, congrArg WithLp.fst hh⟩

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R)
  (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
  (hΩ : ∀ p q : ℝ × Y, ‖σ p.1 p.2‖ < d → ‖σ q.1 q.2‖ < d → foot p = foot q → p ∈ Ω → q ∈ Ω)
  (hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => m p.1 p.2)
  (hml : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e m l t y‖ ≤ C)
  (hm1 : ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → m t y ⬝ᵥ m t y = 1)
  (hm2 : ∃ C, ∀ t y, (t, y) ∈ Ω → ‖σ t y‖ < d → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) →
      ‖normalVector e σ t y w * imQ (m t y) - imQ (v t y) * normalVector e σ t y w‖ ≤
        C * ‖σ t y‖ * ‖w‖)

include hn1 hv hv1 hσ hd hΩ hm hm1 hm2

/-- **The planes are integrable at the curve.** -/
theorem alphaPart_fieldCommutator_foot (hK : HasFieldBounds he u v σ P B K) {C : ℝ} {p : ℝ × Y}
    (hp : p ∈ interior (Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}))
    (hC : ∀ h, ‖h‖ ≤ C * ‖discMap he u v σ R p h‖) (j k : Fin 4) :
    alphaPart (v (foot p).1 (foot p).2) (m (foot p).1 (foot p).2)
      (fieldCommutator he (planeField v m j) (planeField v m k) (foot p).1 (foot p).2) = 0 := by
  have hb (k : Fin 4) := (contMDiff_betaPart (e := e) hv hm (unit k)).1
  obtain ⟨C₂, hC₂⟩ := hm2
  obtain ⟨C₁, hC₁⟩ := hσ.exists_normalVector_le
  have hfoot {q : ℝ × Y} (hq : q ∈ Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}) :
      foot q ∈ Ω ∧ σ (foot q).1 (foot q).2 = 0 := by
    have h0 := hd.eq_zero q hq.2
    exact ⟨hΩ q (foot q) hq.2 (by rw [h0, norm_zero]; exact hd.pos) (hd.eq_self _ h0).symm hq.1, h0⟩
  have h1 {q : ℝ × Y} (hq : q ∈ Ω) (h0 : σ q.1 q.2 = 0) (k : Fin 4) :
      pathDeriv e σ q.1 q.2 (planeField v m k q.1 q.2) = 0 := by
    have hqd : ‖σ q.1 q.2‖ < d := by rw [h0, norm_zero]; exact hd.pos
    refine IsNormalSection.pathDeriv_betaPart hn1 hv1 hK h0 (hm1 _ _ hq hqd) (fun w hw => ?_) _
    have h2 := hC₂ q.1 q.2 hq hqd w hw
    rw [h0, norm_zero, mul_zero, zero_mul] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  have hpΩ := interior_subset hp
  obtain ⟨hq, hq0⟩ := hfoot hpΩ
  have hqr := hσ.mem_regularSet hn1 hv1 hq hq0
  have h2 (j k : Fin 4) : pathDeriv e (fun t y => pathDeriv e σ t y (planeField v m k t y))
      (foot p).1 (foot p).2 (planeField v m j (foot p).1 (foot p).2) = 0 := by
    obtain ⟨h, hh⟩ := exists_apply_eq_of_derivMap hσ.contMDiff hn1 hv1 hd hpΩ.2 hC hqr (h1 hq hq0 j)
    rw [← hh]
    refine ((pathDeriv_comp_foot hσ.contMDiff hd (contMDiff_planeDeriv he hv hm hσ.contMDiff k)
      hpΩ.2).2 h).symm.trans ?_
    refine (congrFun (pathDeriv_congr (g := fun _ _ => 0) ?_) h).trans (pathDeriv_const _ _)
    filter_upwards [mem_interior_iff_mem_nhds.1 hp] with q hq'
    exact h1 (hfoot hq').1 (hfoot hq').2 k
  have h3 := pathDeriv_fieldCommutator he hσ.contMDiff (b := planeField v m j)
    (c := planeField v m k) (hb j) (hb k) (foot p).1 (foot p).2
  rw [h2, h2, sub_zero] at h3
  have hqd : ‖σ (foot p).1 (foot p).2‖ < d := by rw [hq0, norm_zero]; exact hd.pos
  have h4 := norm_alphaPart_le_of_slow (hv1 (foot p).1 (foot p).2) (hm1 _ _ hq hqd) (hn1 (foot p).2)
    (inner_normalVector (e := e) (σ := σ) (foot p)) one_pos (fun w hw => ?_) le_rfl zero_le_one
    (fun w hw => ?_) (b := 0)
    (h := fieldCommutator he (planeField v m j) (planeField v m k) (foot p).1 (foot p).2)
    ?_
  · rw [add_zero, mul_zero, zero_mul] at h4
    exact norm_le_zero_iff.1 h4
  · have h5 := hC₁ _ _ hq w hw
    rw [hq0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at h5
    rw [one_mul]
    exact abs_le_of_sq_le_sq' (sub_eq_zero.1 (abs_nonpos_iff.1 h5)).ge (norm_nonneg _) |>.2
  · refine (hC₂ _ _ hq hqd w hw).trans_eq ?_
    rw [hq0, norm_zero, mul_zero]
  · rw [derivMap_apply, h3, zero_mul, norm_le_zero_iff]
    exact (alphaMap (v (foot p).1 (foot p).2) (direction he u (foot p).2)).map_zero

variable [T2Space Y] [CompactSpace Y]

include hn hvl hc hml

/-- Commutators of fields in the planes are nearly in the planes. -/
theorem exists_norm_alphaPart_fieldCommutator_le (j k : Fin 4) : ∃ C, 0 ≤ C ∧ ∀ t y,
    ‖fieldCommutator he (planeField v m j) (planeField v m k) t y‖ ≤ C ∧
      ((t, y) ∈ interior (Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}) →
        ‖alphaPart (v t y) (m t y) (fieldCommutator he (planeField v m j) (planeField v m k) t y)‖ ≤
          C * ‖σ t y‖) := by
  obtain ⟨K, hK⟩ := hσ.exists_fieldBounds hn hn1 hv hvl
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have hvb : HasBoundedDerivs e v := ⟨hv, hvl⟩
  have hmb : HasBoundedDerivs e m := ⟨hm, hml⟩
  have hα : ContDiff ℝ ∞ fun q : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℍ[ℝ] => alphaPart q.1.1 q.1.2 q.2 :=
    (contDiff_alphaMap.comp contDiff_fst).clm_apply contDiff_snd
  have hb (k : Fin 4) : HasBoundedDerivs e (planeField v m k) := by
    have h1 (q : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
        betaPart q.1 q.2 (unit k) = unit k - alphaPart q.1 q.2 (unit k) :=
      eq_sub_of_add_eq' (alphaPart_add_betaPart _ _ _)
    refine (hvb.prodMk he hmb).comp he (Φ := fun q => betaPart q.1 q.2 (unit k)) ?_
    simp only [h1]
    exact contDiff_const.sub (hα.comp (contDiff_id.prodMk contDiff_const))
  set c := fieldCommutator he (planeField v m j) (planeField v m k)
  have hcb : HasBoundedDerivs e c := (hb j).fieldCommutator he (hb k)
  have ha : HasBoundedDerivs e fun t y => alphaPart (v t y) (m t y) (c t y) :=
    ((hvb.prodMk he hmb).prodMk he hcb).comp he hα
  obtain ⟨D, hD0, hD⟩ := exists_norm_pathDeriv_le_of_forall ha.exists_norm_le
  obtain ⟨M, hM⟩ := hcb.exists_norm_le []
  refine ⟨|M| + D * C, by positivity, fun t y => ⟨(hM t y).trans ((le_abs_self M).trans
    (le_add_of_nonneg_right (by positivity))), fun hp => ?_⟩⟩
  have hpd : ‖σ t y‖ < d := (interior_subset hp).2
  have h0 := alphaPart_fieldCommutator_foot hn1 hv hv1 hσ hd hΩ hm hm1 hm2 hK hp (hC _ hpd) j k
  have hfr : foot (t, y) ∈ regularSet e σ := by
    have h1 := hd.eq_zero (t, y) hpd
    exact hσ.mem_regularSet hn1 hv1 (hΩ (t, y) _ hpd (by rw [h1, norm_zero]; exact hd.pos)
      (hd.eq_self _ h1).symm (interior_subset hp).1) h1
  have h1 := norm_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC (p := (t, y)) hpd hfr
    fun q _ _ => ⟨.of_forall fun x => ha.contMDiff x, hD q.1 q.2⟩
  simp only at h1
  rw [h0, sub_zero] at h1
  exact h1.trans (by gcongr; exact le_add_of_nonneg_left (abs_nonneg M))

/-- Commutators of derivatives along the planes. -/
theorem exists_abs_planeDeriv_sub_le : ∃ K, 0 ≤ K ∧ ∀ f : ℝ → Y → ℝ,
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => f p.1 p.2) → ∀ t y,
    (t, y) ∈ interior (Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}) → ∀ j k,
    |planeDeriv e v m (planeDeriv e v m f k) j t y -
      planeDeriv e v m (planeDeriv e v m f j) k t y| ≤
        K * ∑ l, (|planeDeriv e v m f l t y| + ‖σ t y‖ * |pathDeriv e f t y (unit l)|) := by
  choose C hC0 hC using
    exists_norm_alphaPart_fieldCommutator_le hn hn1 hv hvl hv1 hσ hd hc hΩ hm hml hm1 hm2
  set K := ∑ j, ∑ k, C j k
  have hCK (j k : Fin 4) : C j k ≤ K :=
    (Finset.single_le_sum (fun k _ => hC0 j k) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun j => ∑ k, C j k)
        (fun j _ => Finset.sum_nonneg fun k _ => hC0 j k) (Finset.mem_univ j))
  refine ⟨K, (hC0 0 0).trans (hCK 0 0), fun f hf t y hp j k => ?_⟩
  set c := fieldCommutator he (planeField v m j) (planeField v m k) t y
  have h2 := pathDeriv_fieldCommutator he hf (b := planeField v m j) (c := planeField v m k)
    (contMDiff_betaPart (e := e) hv hm (unit j)).1 (contMDiff_betaPart (e := e) hv hm (unit k)).1
    t y
  have h3 : pathDeriv e f t y c = (∑ l, ⟪unit l, c⟫ * planeDeriv e v m f l t y) +
      ∑ l, ⟪unit l, alphaPart (v t y) (m t y) c⟫ * pathDeriv e f t y (unit l) := by
    conv_lhs => rw [← alphaPart_add_betaPart (v t y) (m t y) c, add_comm,
      ← pathDerivHom_apply, map_add, pathDerivHom_apply, pathDerivHom_apply,
      pathDeriv_betaPart_eq_sum, pathDeriv_eq_sum f t y (alphaPart _ _ c)]
    rfl
  have h4 (q : ℍ[ℝ]) (x : Fin 4 → ℝ) : |∑ l, ⟪unit l, q⟫ * x l| ≤ ‖q‖ * ∑ l, |x l| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [norm_unit, one_mul])) (abs_nonneg _)
  obtain ⟨h5, h6⟩ := hC j k t y
  refine (congrArg abs (h2.symm.trans h3)).trans_le ((abs_add_le _ _).trans ?_)
  rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
  refine add_le_add ((h4 _ _).trans ?_) ((h4 _ _).trans ?_)
  · exact mul_le_mul_of_nonneg_right (h5.trans (hCK j k)) (by positivity)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((h6 hp).trans
      (mul_le_mul_of_nonneg_right (hCK j k) (norm_nonneg _))) (by positivity)

/-- **The planes along a holomorphic curve are nearly integrable.** -/
theorem exists_isNearlyIntegrable : ∃ K, 0 ≤ K ∧ ∀ w : ℝ → Y → ℝ, (∀ t y, ‖σ t y‖ ≤ |w t y|) →
    IsNearlyIntegrable e v m (closure (interior (Ω ∩ {p : ℝ × Y | ‖σ p.1 p.2‖ < d}))) K w := by
  obtain ⟨K, hK0, hK⟩ :=
    exists_abs_planeDeriv_sub_le hn hn1 hv hvl hv1 hσ hd hc hΩ hm hml hm1 hm2
  refine ⟨K, hK0, fun w hw f hf t y hp j k => ?_⟩
  have h1 (l : Fin 4) := contMDiff_planeDeriv he hv hm hf l
  have h2 (j k : Fin 4) := (contMDiff_planeDeriv he hv hm (h1 k) j).continuous
  have h3 (l : Fin 4) := (contMDiff_pathDeriv he hf (unit l)).continuous
  have h4 := closure_minimal (fun p hp => hK f hf p.1 p.2 hp j k)
    (isClosed_le ((h2 j k).sub (h2 k j)).abs (continuous_const.mul (continuous_finsetSum _
      fun l _ => (h1 l).continuous.abs.add (hσ.contMDiff.continuous.norm.mul (h3 l).abs)))) hp
  refine LE.le.trans h4 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) hK0)
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw t y) (abs_nonneg _))

end SeibergWitten.VortexSurface
