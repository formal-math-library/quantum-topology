/-
The local sign of a homeomorphism of oriented surfaces in planar charts.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# Local signs of homeomorphisms of oriented surfaces

A homeomorphism of oriented surfaces preserves orientation exactly when, read in planar charts,
its local sign at every point is the product of the signs of the two orientations, and this
product with the local sign is constant on a preconnected surface.

## Main results

* `Manifold.Orientation.localSign_planarChart_eq`
* `Manifold.Orientation.homeomorphPreserves_of_localSign_eq`
* `Manifold.Orientation.localSign_planarChart_mul_sign_eq`
-/

open Set Filter Topology Module
open scoped Manifold unitInterval ComplexConjugate

noncomputable section

namespace Manifold

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M'] [IsManifold (𝓡 2) 1 M']

open Classical in
/-- The signs of two orientations, one carried to the other by a linear automorphism, multiply
to the sign of its determinant. -/
theorem ite_mul_ite_mul_det_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ω w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (A : E ≃ₗ[ℝ] E)
    (h : _root_.Orientation.map _ A w = w') :
    0 < (if w = ω then 1 else -1 : ℝ) * (if w' = ω then 1 else -1) *
      LinearMap.det (A : E →ₗ[ℝ] E) := by
  have hne : ω ≠ -ω := Module.Ray.ne_neg_self ω
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  have hd : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := (LinearEquiv.isUnit_det' A).ne_zero
  have hiff := _root_.Orientation.map_eq_iff_det_pos w A hcard
  rw [h] at hiff
  rcases _root_.Orientation.eq_or_eq_neg w ω hcard with h1 | h1 <;>
    rcases _root_.Orientation.eq_or_eq_neg w' ω hcard with h2 | h2 <;> subst h1 <;> subst h2
  · simpa using hiff.1 rfl
  · rw [if_pos rfl, if_neg fun e => hne e.symm]
    have := hd.lt_of_le (not_lt.1 fun hp => hne (hiff.2 hp).symm)
    linarith
  · rw [if_neg fun e => hne e.symm, if_pos rfl]
    have := hd.lt_of_le (not_lt.1 fun hp => hne (hiff.2 hp))
    linarith
  · rw [if_neg fun e => hne e.symm]
    simpa using hiff.1 rfl

open Classical in
/-- Conversely, a linear automorphism whose determinant has the product of the signs of two
orientations as its sign carries the one to the other. -/
theorem map_eq_of_ite_mul_ite_mul_det_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (ω w w' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (A : E ≃ₗ[ℝ] E)
    (h : 0 < (if w = ω then 1 else -1 : ℝ) * (if w' = ω then 1 else -1) *
      LinearMap.det (A : E →ₗ[ℝ] E)) :
    _root_.Orientation.map _ A w = w' := by
  have hpos := ite_mul_ite_mul_det_pos ω w (_root_.Orientation.map _ A w) A rfl
  have hne : ω ≠ -ω := Module.Ray.ne_neg_self ω
  have hcard : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E := Fintype.card_fin _
  rcases _root_.Orientation.eq_or_eq_neg (_root_.Orientation.map _ A w) ω hcard with h1 | h1 <;>
    rcases _root_.Orientation.eq_or_eq_neg w' ω hcard with h2 | h2 <;>
    rw [h1] at hpos ⊢ <;> rw [h2] at h ⊢
  · rw [if_pos rfl] at hpos
    rw [if_neg (fun e : -ω = ω => hne e.symm)] at h
    linarith
  · rw [if_neg (fun e : -ω = ω => hne e.symm)] at hpos
    rw [if_pos rfl] at h
    linarith

/-- **The local sign of a homeomorphism that preserves orientation**, read in the preferred
planar charts, is the product of the signs of the two orientations. -/
theorem Orientation.localSign_planarChart_eq {o : Orientation (𝓡 2) M}
    {o' : Orientation (𝓡 2) M'} {h : M ≃ₜ M'} (hh : o.HomeomorphPreserves o' h)
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (x : M) :
    Complex.localSign (planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm)
      (planarChart (𝓡 2) x x) = o.sign ω x * o'.sign ω (h x) := by
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    homeomorphPreserves_iff_forall_exists_chart.1 hh x BoundarylessManifold.isInteriorPoint
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hdet : 0 < o.sign ω x * o'.sign ω (h x) * LinearMap.det
      (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ite_mul_ite_mul_det_pos (E := EuclideanSpace ℝ (Fin 2)) ω (o.toFun x) (o'.toFun (h x)) A'
      ((Orientation.reindex_finCongr_self _ _).symm.trans hA)
  set P : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := planeToComplex.toContinuousLinearEquiv
  set φ := extChartAt (𝓡 2) x
  set ψ := extChartAt (𝓡 2) (h x)
  set L : ℂ ≃L[ℝ] ℂ := P.symm.trans (A'.toContinuousLinearEquiv.trans P) with hL
  have hLdet : (L : ℂ →L[ℝ] ℂ).det =
      LinearMap.det (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.det_conj _ P.toLinearEquiv
  set r : ℂ → ℂ := planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm
  have hr : ∀ w, r w = P (ψ (h (φ.symm (P.symm w)))) := fun w => rfl
  set p : ℂ := planarChart (𝓡 2) x x
  have hp : P.symm p = φ x := planeToComplex.symm_apply_apply _
  have hrp : r p = P (ψ (h x)) := by rw [hr, hp, φ.left_inv (mem_extChartAt_source x)]
  have hrc : ContinuousAt r p := by
    have hx : x ∈ (planarChart (𝓡 2) x).source :=
      mem_planarChart_source.2 ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩
    have hy : h x ∈ (planarChart (𝓡 2) (h x)).source :=
      mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
    exact (OpenPartialHomeomorph.continuousOn_planarRead h.continuous).continuousAt
      ((OpenPartialHomeomorph.isOpen_planarDom h.continuous).mem_nhds
        (OpenPartialHomeomorph.mem_planarDom hx hy))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (show P.symm ⁻¹' U ∈ 𝓝 p from P.symm.continuous.continuousAt.preimage_mem_nhds (hp.symm ▸ hU))
  have hop : IsOrientationPreservingAt (L.symm ∘ r) p := by
    refine isOrientationPreservingAt_of_homotopy (L.symm.continuous.continuousAt.comp hrc) hε
      (fun t w => L.symm (P (G (P.symm w, t)) - P (ψ (h x)))) ?_ (fun w hw => ?_) (fun w hw => ?_)
      fun t ht w hw h0 => ?_
    · refine L.symm.continuous.comp_continuousOn (ContinuousOn.sub ?_ continuousOn_const)
      exact P.continuous.comp_continuousOn (hG.comp (by fun_prop :
        Continuous fun z : ℝ × ℂ => (P.symm z.2, z.1)).continuousOn
          fun z hz => ⟨hball hz.2.1, hz.1⟩)
    · show L.symm (P (G (P.symm w, 0)) - P (ψ (h x))) = L.symm (r w) - L.symm (r p)
      rw [(hv _ (hball hw.1)).1, map_sub, hrp, hr]
    · show L.symm (P (G (P.symm w, 1)) - P (ψ (h x))) = w - p
      rw [← map_sub P, (hv _ (hball hw.1)).2.1, L.symm_apply_eq, hL]
      show P (A' (P.symm w - φ x)) = P (A' (P.symm (w - p)))
      rw [map_sub P.symm, hp]
    · have h1 : P (G (P.symm w, t)) = P (ψ (h x)) := by
        have := congrArg L h0
        rwa [L.apply_symm_apply, map_zero, sub_eq_zero] at this
      have h2 := ((hv _ (hball hw.1)).2.2 t ht).1 (P.injective h1)
      exact hw.2 (P.symm.injective (h2.trans hp.symm))
  have hLr : ∀ (K : ℂ →L[ℝ] ℂ), 0 < K.det → IsOrientationPreservingAt (K ∘ L.symm ∘ r) p :=
    fun K hK => (K.isOrientationPreservingAt_of_det_pos hK _).comp hop
  unfold Complex.localSign
  rcases lt_or_gt_of_ne (LinearEquiv.isUnit_det' A').ne_zero with hd | hd
  · have h1 := hLr ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (L : ℂ →L[ℝ] ℂ)) (by
      have : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
      show 0 < LinearMap.det (((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        ((L : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ))
      rw [LinearMap.det_comp]
      exact mul_pos_of_neg_of_neg (this.trans_lt (by norm_num)) (hLdet.trans_lt hd))
    have h2 : IsOrientationPreservingAt (fun w => conj (r w)) p := h1.congr
      (Eventually.of_forall fun w => by
        show conj (L (L.symm (r w))) = conj (r w)
        rw [L.apply_symm_apply])
    rw [if_neg fun h3 => Complex.not_isOrientationPreservingAt_conj h3 h2]
    unfold Orientation.sign at hdet ⊢
    split_ifs at hdet ⊢ <;> linarith
  · have h1 : IsOrientationPreservingAt r p := (hLr L (hLdet.symm ▸ hd)).congr
      (Eventually.of_forall fun w => L.apply_symm_apply (r w))
    rw [if_pos h1]
    unfold Orientation.sign at hdet ⊢
    split_ifs at hdet ⊢ <;> linarith

/-- The sign of an orientation is `1` or `-1`. -/
theorem Orientation.sign_eq_one_or (o : Orientation (𝓡 2) M)
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (x : M) :
    o.sign ω x = 1 ∨ o.sign ω x = -1 := by
  unfold Orientation.sign
  split_ifs <;> simp

/-- A product of numbers `1` or `-1` is `1` or `-1`. -/
theorem sign_unit_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Two numbers `1` or `-1` with positive product with a third one are equal. -/
theorem sign_unit_eq_of_mul_pos {a b d : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (had : 0 < a * d) (hbd : 0 < b * d) : a = b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith

/-- **A homeomorphism is determined by its local signs**: it preserves orientation if at every
point its local sign is the product of the signs of the two orientations. -/
theorem Orientation.homeomorphPreserves_of_localSign_eq {o : Orientation (𝓡 2) M}
    {o' : Orientation (𝓡 2) M'} {h : M ≃ₜ M'}
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
    (hs : ∀ x, Complex.localSign (planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm)
      (planarChart (𝓡 2) x x) = o.sign ω x * o'.sign ω (h x)) :
    o.HomeomorphPreserves o' h := by
  refine homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
  set P : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := planeToComplex.toContinuousLinearEquiv
  set φ := extChartAt (𝓡 2) x
  set ψ := extChartAt (𝓡 2) (h x)
  set r : ℂ → ℂ := planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm with hrdef
  set p : ℂ := planarChart (𝓡 2) x x
  have hp : P.symm p = φ x := planeToComplex.symm_apply_apply _
  have hrp : r p = P (ψ (h x)) := by
    show P (ψ (h (φ.symm (P.symm p)))) = _
    rw [hp, φ.left_inv (mem_extChartAt_source x)]
  -- the linear part is the identity or the conjugation
  obtain ⟨L, hdet, hop⟩ : ∃ L : ℂ ≃L[ℝ] ℂ,
      0 < o.sign ω x * o'.sign ω (h x) * (L : ℂ →L[ℝ] ℂ).det ∧
        IsOrientationPreservingAt (L.symm ∘ r) p := by
    by_cases hr : IsOrientationPreservingAt r p
    · refine ⟨ContinuousLinearEquiv.refl ℝ ℂ, ?_, hr⟩
      rw [← hs x, Complex.localSign, if_pos hr]
      simp [ContinuousLinearMap.det]
    · refine ⟨Complex.conjCLE, ?_, ?_⟩
      · rw [← hs x, Complex.localSign, if_neg hr]
        have : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
        rw [this]
        norm_num
      · have hx : x ∈ (planarChart (𝓡 2) x).source :=
          mem_planarChart_source.2 ⟨mem_chart_source _ x, BoundarylessManifold.isInteriorPoint⟩
        have hy : h x ∈ (planarChart (𝓡 2) (h x)).source :=
          mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
        exact (Complex.isOrientationPreservingAt_or_conj
          (OpenPartialHomeomorph.isOpen_planarDom h.continuous)
          (OpenPartialHomeomorph.continuousOn_planarRead h.continuous)
          (OpenPartialHomeomorph.injOn_planarRead h.injective)
          (OpenPartialHomeomorph.mem_planarDom hx hy)).resolve_left hr
  let A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (P.trans (L.trans P.symm)).toLinearEquiv
  have hA : _root_.Orientation.map _ A' (o.toFun x) = o'.toFun (h x) := by
    have hd : (L : ℂ →L[ℝ] ℂ).det = LinearMap.det
        (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      (LinearMap.det_conj _ P.symm.toLinearEquiv).symm
    rw [hd] at hdet
    exact map_eq_of_ite_mul_ite_mul_det_pos (E := EuclideanSpace ℝ (Fin 2)) ω (o.toFun x)
      (o'.toFun (h x)) A' hdet
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hop.exists_ball_homotopy
  have hPp : P (φ x) = p := rfl
  refine ⟨A', P ⁻¹' Metric.ball p ε,
    fun z => P.symm (r p + L (K (z.2, P z.1))),
    (Orientation.reindex_finCongr_self _ _).trans hA,
    P.continuous.continuousAt.preimage_mem_nhds (hPp.symm ▸ Metric.ball_mem_nhds p hε),
    P.symm.continuous.comp_continuousOn (continuousOn_const.add (L.continuous.comp_continuousOn
      (hK.comp (continuous_snd.prodMk (P.continuous.comp continuous_fst)).continuousOn
        fun z hz => ⟨hz.2, hz.1⟩))), fun v hv => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · show P.symm (r p + L (K (0, P v))) = ψ (h (φ.symm v))
    rw [(hK01 _ hv).1, Function.comp_apply, Function.comp_apply, map_sub, L.apply_symm_apply,
      L.apply_symm_apply, add_sub_cancel]
    show P.symm (P (ψ (h (φ.symm (P.symm (P v)))))) = _
    rw [P.symm_apply_apply, P.symm_apply_apply]
  · show P.symm (r p + L (K (1, P v))) - ψ (h x) = P.symm (L (P (v - φ x)))
    rw [(hK01 _ hv).2, hrp, map_add, P.symm_apply_apply, add_sub_cancel_left, map_sub P, hPp]
  · show P.symm (r p + L (K (t, P v))) = ψ (h x) ↔ v = φ x
    rw [hrp, map_add, P.symm_apply_apply, add_eq_left, P.symm.map_eq_zero_iff,
      L.map_eq_zero_iff, hK0 t ht _ hv, ← hPp]
    exact P.injective.eq_iff

/-- **The sign of a homeomorphism of surfaces is locally constant**, hence constant on a
preconnected surface. -/
theorem Orientation.localSign_planarChart_mul_sign_eq [PreconnectedSpace M]
    (o : Orientation (𝓡 2) M) (o' : Orientation (𝓡 2) M') (h : M ≃ₜ M')
    (ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (x y : M) :
    Complex.localSign (planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm)
        (planarChart (𝓡 2) x x) * (o.sign ω x * o'.sign ω (h x)) =
      Complex.localSign (planarChart (𝓡 2) (h y) ∘ h ∘ (planarChart (𝓡 2) y).symm)
        (planarChart (𝓡 2) y y) * (o.sign ω y * o'.sign ω (h y)) := by
  refine isPreconnected_univ.induction₂ (fun a b =>
    Complex.localSign (planarChart (𝓡 2) (h a) ∘ h ∘ (planarChart (𝓡 2) a).symm)
        (planarChart (𝓡 2) a a) * (o.sign ω a * o'.sign ω (h a)) =
      Complex.localSign (planarChart (𝓡 2) (h b) ∘ h ∘ (planarChart (𝓡 2) b).symm)
        (planarChart (𝓡 2) b b) * (o.sign ω b * o'.sign ω (h b)))
    (fun x₀ _ => mem_nhdsWithin_of_mem_nhds ?_) (fun a b c _ _ _ h1 h2 => h1.trans h2)
    (fun a b _ _ h => h.symm) (mem_univ x) (mem_univ y)
  set Φ := planarChart (𝓡 2) x₀
  set Ψ := planarChart (𝓡 2) (h x₀)
  have hs : x₀ ∈ Φ.source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  have hs' : h x₀ ∈ Ψ.source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  filter_upwards [Φ.open_source.mem_nhds hs,
    h.continuous.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds hs'),
    o.eventually_sign_mul_det_pos ω x₀,
    h.continuous.continuousAt.eventually (o'.eventually_sign_mul_det_pos ω (h x₀)),
    (Φ.continuousAt hs).eventually (Complex.eventually_localSign_eq
      (OpenPartialHomeomorph.isOpen_planarDom h.continuous)
      (OpenPartialHomeomorph.continuousOn_planarRead h.continuous)
      (OpenPartialHomeomorph.injOn_planarRead h.injective)
      (OpenPartialHomeomorph.mem_planarDom hs hs'))] with x hxs hxs' hdet hdet' heq
  have hxx : x ∈ (planarChart (𝓡 2) x).source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  have hxx' : h x ∈ (planarChart (𝓡 2) (h x)).source :=
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  have h1 := OpenPartialHomeomorph.localSign_planarRead_codomain (f := h) (Ψ' := Ψ) h.continuous
    h.injective hxx hxx' hxs'
  rw [OpenPartialHomeomorph.localSign_planarRead_domain (f := h) (Φ := Φ) (Ψ := Ψ) h.continuous
    h.injective hxs hxx hxs', heq] at h1
  have hjac := localSign_planarChart_mul_det_pos hxx hxs
  have hjac' := localSign_planarChart_mul_det_pos hxx' hxs'
  change 0 < Complex.localSign (Φ ∘ (planarChart (𝓡 2) x).symm) _ * _ at hjac
  rw [sign_unit_eq_of_mul_pos (Complex.localSign_eq_one_or _ _)
    (sign_unit_mul (o.sign_eq_one_or ω x) (o.sign_eq_one_or ω x₀)) hjac hdet,
    sign_unit_eq_of_mul_pos (Complex.localSign_eq_one_or _ _)
    (sign_unit_mul (o'.sign_eq_one_or ω (h x)) (o'.sign_eq_one_or ω (h x₀))) hjac' hdet'] at h1
  linear_combination (o.sign ω x * o'.sign ω (h x₀)) * h1 -
    (Complex.localSign (Ψ ∘ h ∘ Φ.symm) (Φ x₀) * o.sign ω x₀ * o'.sign ω (h x₀)) *
      mul_self_eq_one_iff.2 (o.sign_eq_one_or ω x) +
    (Complex.localSign (planarChart (𝓡 2) (h x) ∘ h ∘ (planarChart (𝓡 2) x).symm)
      (planarChart (𝓡 2) x x) * o.sign ω x * o'.sign ω (h x)) *
      mul_self_eq_one_iff.2 (o'.sign_eq_one_or ω (h x₀))

end Manifold
