/-
Generic tangencies of the boundary to the vector field are framing changes.
-/
import Canon.Lemmas.SkeinCount.Tangency.Generic
import Canon.Lemmas.SkeinCount.Walls.FramingChange.Data

/-!
# Generic tangencies are framing changes

In a family of curves the boundary of one of them is tangent to the vector field at one point.  If
the projections of the boundaries along the field unfold a semi-cubical cusp versally, then in
suitable coordinates the boundaries are those of the tangency model.  So the tangency is a framing
change.

## Main results

* `SkeinsOnBranes.isFramingChange_of_versal_cusp`: generic tangencies are framing changes.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- The line is mapped smoothly into an open set by a map that keeps the points near a given one. -/
theorem exists_contDiff_eventually_eq_id {T : Set ℝ} {t₀ : ℝ} (hT : T ∈ 𝓝 t₀) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t, τ t ∈ T) ∧ ∀ᶠ t in 𝓝 t₀, τ t = t := by
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  let b : ContDiffBump t₀ := ⟨r / 3, r / 2, by positivity, by linarith⟩
  refine ⟨fun t => t₀ + b t * (t - t₀),
    contDiff_const.add (b.contDiff.mul (contDiff_id.sub contDiff_const)), fun t => hrT ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg b.nonneg]
    by_cases ht : dist t t₀ < r / 2
    · rw [Real.dist_eq] at ht
      exact (mul_le_of_le_one_left (abs_nonneg _) b.le_one).trans_lt (by linarith)
    · rwa [b.zero_of_le_dist (not_lt.1 ht), zero_mul]
  · filter_upwards [b.eventuallyEq_one] with t ht
    rw [ht, Pi.one_apply, one_mul, add_sub_cancel]

/-- In a proper family of curves the points near a simple one have parameters near the one of this
point. -/
theorem eventually_forall_mem_of_proper {V : Type*} [TopologicalSpace V] [T2Space V]
    [LocallyCompactSpace V] {f : ℝ × ℝ → V} (hf : Continuous f) {t₀ x₀ : ℝ}
    (hprop : Tendsto f (𝓝 t₀ ×ˢ cocompact ℝ) (cocompact V))
    (hinj : ∀ x, f (t₀, x) = f (t₀, x₀) → x = x₀) {O : Set ℝ} (hO : O ∈ 𝓝 x₀) :
    ∀ᶠ q : ℝ × V in 𝓝 (t₀, f (t₀, x₀)), ∀ x, f (q.1, x) = q.2 → x ∈ O := by
  obtain ⟨K, hK, hKv⟩ := exists_compact_mem_nhds (f (t₀, x₀))
  obtain ⟨O', hO', hO'o, hx₀⟩ := mem_nhds_iff.1 hO
  obtain ⟨pt, hpt, px, hpx, hp⟩ := eventually_prod_iff.1 (hprop.eventually hK.compl_mem_cocompact)
  obtain ⟨L, hL, hLx⟩ := mem_cocompact.1 hpx
  have h1 : ∀ᶠ q : ℝ × V in 𝓝 (t₀, f (t₀, x₀)), ∀ x ∈ L \ O', f (q.1, x) ≠ q.2 := by
    refine (hL.diff hO'o).eventually_forall_of_forall_eventually fun x hx => ?_
    have h2 : f (t₀, x) ≠ f (t₀, x₀) := fun h => hx.2 (hinj x h ▸ hx₀)
    have h3 : Continuous fun z : (ℝ × V) × ℝ => (f (z.1.1, z.2), z.1.2) :=
      (hf.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd
    have h4 : {y : V × V | y.1 ≠ y.2} ∈ 𝓝 (f (t₀, x), f (t₀, x₀)) :=
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h2
    exact h3.continuousAt (x := ((t₀, f (t₀, x₀)), x)) |>.preimage_mem_nhds h4
  filter_upwards [h1, continuousAt_fst.eventually hpt, continuousAt_snd.eventually hKv]
    with q h2 h3 h4 x hx
  by_contra hxO
  by_cases hxL : x ∈ L
  · exact h2 x ⟨hxL, fun h => hxO (hO' h)⟩ hx
  · exact hp h3 (hLx hxL) (show f (q.1, x) ∈ K by rwa [hx])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- An arc in the boundary of an embedded curve has no double points. -/
theorem NodalMap.IsBoundaryArc.injective {u : NodalMap E X} {U : Set X} {Φ : X → Fin 3 → ℂ}
    {f : ℝ → Fin 3 → ℂ} (h : u.IsBoundaryArc U Φ f) (hu : Function.Injective u.toFun)
    (hΦ : InjOn Φ U) : Function.Injective f := by
  obtain ⟨δ, -, hbij, hall⟩ := h
  intro x y hxy
  rw [← (hall x).2, ← (hall y).2] at hxy
  exact hbij.injOn (mem_univ x) (mem_univ y) (hu (hΦ (hbij.mapsTo (mem_univ x)).2
    (hbij.mapsTo (mem_univ y)).2 hxy))

/-- An axial family carries the arcs in the boundary to the arcs in the new coordinates. -/
theorem NodalMap.IsBoundaryArc.onRealPart {u : NodalMap E X} {U : Set X} {Φ : X → Fin 3 → ℂ}
    {f : ℝ → Fin 3 → ℝ} (h : u.IsBoundaryArc U Φ fun x => realIncl (f x)) {V : Set (Fin 3 → ℝ)}
    {ψ : (Fin 3 → ℝ) → Fin 3 → ℝ} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ y, 0 < deriv θ y)
    (hbij : BijOn θ univ {x | f x ∈ V}) :
    u.IsBoundaryArc (U ∩ Φ ⁻¹' (realCoord ⁻¹' V)) (onRealPart ψ ∘ Φ)
      fun y => realIncl (ψ (f (θ y))) := by
  obtain ⟨δ, hδ, hδb, hall⟩ := h
  have hr (x : ℝ) : realCoord (Φ (u.toFun (δ x))) = f x := by rw [(hall x).2, realCoord_realIncl]
  refine ⟨δ ∘ θ, hδ.comp hθ.contMDiff, ⟨fun y _ => ?_, hδb.injOn.comp hbij.injOn
    fun y _ => mem_univ _, fun q hq => ?_⟩, fun y =>
      ⟨boundarySpeed_comp_reparam_pos hδ (hθ' y) (hall (θ y)).1, ?_⟩⟩
  · have h1 := hδb.mapsTo (mem_univ (θ y))
    refine ⟨h1.1, h1.2, ?_⟩
    show realCoord (Φ (u.toFun (δ (θ y)))) ∈ V
    rw [hr]
    exact hbij.mapsTo (mem_univ y)
  · obtain ⟨x, -, rfl⟩ := hδb.surjOn ⟨hq.1, hq.2.1⟩
    obtain ⟨y, -, rfl⟩ := hbij.surjOn (show f x ∈ V from hr x ▸ hq.2.2)
    exact ⟨y, mem_univ y, rfl⟩
  · show SkeinsOnBranes.onRealPart ψ (Φ (u.toFun (δ (θ y)))) = _
    rw [(hall (θ y)).2, SkeinsOnBranes.onRealPart, realCoord_realIncl, sub_self, add_zero]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {P Ω : Type*} [TopologicalSpace Ω] {time : P → ℝ} {curve : Ω → NodalMap E X}
  {moduli : P → Set Ω}

/-- A vector at a point of the Lagrangian which runs along the third axis in adapted coordinates
depends on the vector field. -/
theorem BraneFamily.IsAdaptedChart.not_linearIndependent {B : BraneFamily σ IM M} {s : ℝ}
    {U : Set X} {Φ : X → Fin 3 → ℂ} (h : B.IsAdaptedChart s U Φ) {x : X} (hx : x ∈ U) {m : M}
    (hm : B.map s m = x) {v : E} {c : ℝ}
    (hv : (show E →L[ℝ] (Fin 3 → ℂ) from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ x) v =
      Pi.single 2 (c : ℂ)) :
    ¬ LinearIndependent ℝ
      ![v, (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m))] := by
  subst hm
  intro hi
  obtain ⟨r, hr, hξ⟩ := h.2.2.2.2.2.1 m hx
  let L : E →L[ℝ] (Fin 3 → ℂ) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) Φ (B.map s m)
  set w : E := mfderiv IM 𝓘(ℝ, E) (B.map s) m (B.vectorField s m)
  have hw : L w = Pi.single 2 (r : ℂ) := by
    refine Eq.trans ?_ hξ
    exact (DFunLike.congr_fun (mfderiv_comp m (h.isPointChart.mdifferentiableAt hx)
      ((B.contMDiff_map_time s).mdifferentiableAt (by simp))) (B.vectorField s m)).symm
  have h0 : r • v + (-c) • w = 0 := by
    refine (h.isPointChart.bijective_mfderiv hx).injective ?_
    show L _ = L _
    rw [map_add, map_smul, map_smul, show L v = _ from hv, hw, map_zero, ← Pi.single_smul,
      ← Pi.single_smul, ← Pi.single_add]
    simp [mul_comm]
  exact hr (LinearIndependent.pair_iff.1 hi r (-c) h0).1

/-- **A generic tangency of the boundary to the vector field is a framing change.**  Let the curve
`a t₀` be an embedding, symplectic at the point `p` of its boundary and transverse to the brane off
`p`, and let the chain not come back to the image of `p`.  Let the curves near it at a time `t` near
`t₀` be `a t` alone, and let its boundary in a moving chart be the arc `x ↦ (κ t x, z t x)`, smooth
in `t` and `x`, which leaves every compact set at its ends, uniformly in `t`.  If the projection `κ`
along the vector field has a semi-cubical cusp at `p` at the time `t₀` and deforms it versally, then
`a t₀` is a framing change. -/
theorem isFramingChange_of_versal_cusp {γ : ℝ → P} {t₀ : ℝ} {a : ℝ → Ω}
    {p : (curve (a t₀)).carrier} (hu : (curve (a t₀)).IsEmbedded)
    (hp : p ∈ (𝓡∂ 2).boundary (curve (a t₀)).carrier)
    (htr : (curve (a t₀)).IsTransverseOff B (time (γ t₀)) {p})
    (hσ : 0 < (σ (time (γ t₀))).toFun ((curve (a t₀)).toFun p)
      ![(curve (a t₀)).partialDeriv p 1, (curve (a t₀)).partialDeriv p 0])
    (hL : (curve (a t₀)).toFun p ∈ B.offReturnAt (time (γ t₀)))
    (ha : ContinuousAt a t₀) {O : Set Ω} (hO : IsOpen O) {T : Set ℝ} (hT : IsOpen T) (ht₀ : t₀ ∈ T)
    {U : ℝ → Set X} {Φ : ℝ → X → Fin 3 → ℂ} (hΦ : IsMovingChart B time γ T U Φ)
    (hpU : (curve (a t₀)).toFun p ∈ U t₀) {κ : ℝ → ℝ → ℝ × ℝ} {z : ℝ → ℝ → ℝ}
    (hκ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => κ q.1 q.2) (T ×ˢ univ))
    (hz : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => z q.1 q.2) (T ×ˢ univ))
    (hprop : Tendsto (fun q : ℝ × ℝ => (κ q.1 q.2, z q.1 q.2)) (𝓝 t₀ ×ˢ cocompact ℝ)
      (cocompact ((ℝ × ℝ) × ℝ)))
    (hall : ∀ t ∈ T, O ∩ moduli (γ t) = {a t} ∧ (curve (a t)).IsBoundaryArc (U t) (Φ t) fun x =>
      ![((κ t x).1 : ℂ), ((κ t x).2 : ℂ), (z t x : ℂ)])
    {x₀ : ℝ} (hx₀ : Φ t₀ ((curve (a t₀)).toFun p) =
      ![((κ t₀ x₀).1 : ℂ), ((κ t₀ x₀).2 : ℂ), (z t₀ x₀ : ℂ)])
    (h1 : deriv (κ t₀) x₀ = 0)
    (h2 : LinearIndependent ℝ ![deriv^[2] (κ t₀) x₀, deriv^[3] (κ t₀) x₀])
    (h3 : LinearIndependent ℝ ![deriv^[2] (κ t₀) x₀, deriv (fun t => deriv (κ t) x₀) t₀]) :
    IsFramingChange B time curve moduli γ t₀ (a t₀) := by
  have hch := hΦ.1 t₀ ht₀
  let f : ℝ → ℝ → Fin 3 → ℝ := fun t x => ![(κ t x).1, (κ t x).2, z t x]
  have hfI (t x : ℝ) : ![((κ t x).1 : ℂ), ((κ t x).2 : ℂ), (z t x : ℂ)] = realIncl (f t x) := by
    funext i
    fin_cases i <;> simp [f, realIncl]
  have hsec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {K : ℝ → ℝ → V}
      (hK : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => K q.1 q.2) (T ×ˢ univ)) {τ : ℝ → ℝ}
      (hτ : ContDiff ℝ ∞ τ) (hτT : ∀ t, τ t ∈ T) : ContDiff ℝ ∞ fun q : ℝ × ℝ => K (τ q.1) q.2 :=
    contDiffOn_univ.1 (hK.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun q _ => ⟨hτT q.1, mem_univ _⟩)
  have hκ₀ : ContDiff ℝ ∞ (κ t₀) :=
    (hsec hκ contDiff_const fun _ => ht₀).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  have hz₀ : ContDiff ℝ ∞ (z t₀) :=
    (hsec hz contDiff_const fun _ => ht₀).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)
  -- the direction of the boundary at the point of tangency
  have hinj := (hall t₀ ht₀).2.injective hu.2.1 hch.2.1.injOn
  have hd (x : ℝ) : HasDerivAt (fun x => ![((κ t₀ x).1 : ℂ), ((κ t₀ x).2 : ℂ), (z t₀ x : ℂ)])
      ![((deriv (κ t₀) x).1 : ℂ), ((deriv (κ t₀) x).2 : ℂ), ((deriv (z t₀) x : ℝ) : ℂ)] x := by
    have h5 := (hκ₀.differentiable (by simp) x).hasDerivAt
    have h6 := (hz₀.differentiable (by simp) x).hasDerivAt.ofReal_comp
    have h7 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h5).ofReal_comp
    have h8 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x h5).ofReal_comp
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [h7, h8, h6]
  obtain ⟨x₁, l, hl, hx₁, hdir⟩ :=
    (hall t₀ ht₀).2.exists_pos_smul_partialDeriv hd hch.1 hch.2.2.1 hp hpU
  obtain rfl : x₁ = x₀ := hinj (hx₁.symm.trans hx₀)
  have hdir' : l • ![((deriv (κ t₀) x₁).1 : ℂ), ((deriv (κ t₀) x₁).2 : ℂ),
      ((deriv (z t₀) x₁ : ℝ) : ℂ)] = Pi.single 2 ((l * deriv (z t₀) x₁ : ℝ) : ℂ) := by
    rw [h1]
    funext i
    fin_cases i <;> simp
  rw [hdir'] at hdir
  have h4 : deriv (z t₀) x₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, Complex.ofReal_zero, Pi.single_zero] at hdir
    have h5 : (curve (a t₀)).partialDeriv p 1 = 0 :=
      (hch.isPointChart.bijective_mfderiv hpU).injective (hdir.trans (map_zero _).symm)
    have h6 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) = 0 :=
      hu.2.2 p (h5.trans (map_zero _).symm)
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h6
  obtain ⟨m, hm⟩ := (hch.2.2.2.2.1 _ hpU).2 fun i => by
    rw [hx₀, hfI]
    exact realIncl_im _ _
  -- the coordinates
  obtain ⟨τ, hτ, hτT, hτ0⟩ := exists_contDiff_eventually_eq_id (hT.mem_nhds ht₀)
  have hτt : τ t₀ = t₀ := hτ0.self_of_nhds
  have hf : Continuous fun q : ℝ × ℝ => f (τ q.1) q.2 := by
    refine continuous_pi fun i => ?_
    fin_cases i
    exacts [(hsec hκ hτ hτT).continuous.fst, (hsec hκ hτ hτT).continuous.snd,
      (hsec hz hτ hτT).continuous]
  have hfp : Tendsto (fun q : ℝ × ℝ => f (τ q.1) q.2) (𝓝 t₀ ×ˢ cocompact ℝ)
      (cocompact (Fin 3 → ℝ)) := by
    refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    have h5 : Continuous fun v : Fin 3 → ℝ => ((v 0, v 1), v 2) := by fun_prop
    filter_upwards [hprop.eventually (hK.image h5).compl_mem_cocompact, hτ0.prod_inl (cocompact ℝ)]
      with q h6 h7 h8
    rw [h7] at h8
    exact h6 ⟨_, h8, rfl⟩
  have hfi (x : ℝ) (hx : f (τ t₀) x = f (τ t₀) x₁) : x = x₁ := by
    rw [hτt] at hx
    exact hinj ((hfI _ _).trans ((congrArg realIncl hx).trans (hfI _ _).symm))
  obtain ⟨e, S, g, V, ψ, θ, he, hS, hg, hψ, h0, harc⟩ := exists_axialFamily (t₀ := t₀) (x₀ := x₁)
    (κ := fun t => κ (τ t)) (z := fun t => z (τ t)) (hsec hκ hτ hτT) (hsec hz hτ hτT) (by rwa [hτt])
    (by rwa [hτt]) (by
      rw [hτt]
      have h5 : (fun t => deriv (κ (τ t)) x₁) =ᶠ[𝓝 t₀] fun t => deriv (κ t) x₁ :=
        hτ0.mono fun t ht => by simp only [ht]
      rwa [h5.deriv_eq]) (by rwa [hτt]) (f := fun t => f (τ t)) (fun _ _ => rfl)
    (fun O hO => eventually_forall_mem_of_proper hf hfp hfi hO) hτ0
  have hST : S ⊆ T := fun t ht => (hS ht : τ t = t) ▸ hτT t
  refine ⟨hu, p, hp, ⟨htr, hσ, hL⟩, ⟨m, hm, ?_⟩, a, e, O, S, g, _, _, rfl, ha, hO, he, hg,
    hψ.isMovingChart hST hΦ, ⟨hpU, ?_⟩, fun t ht => ⟨(hall t (hST ht)).1, ?_⟩⟩
  · exact hch.not_linearIndependent hpU hm hdir
  · show realCoord (Φ t₀ ((curve (a t₀)).toFun p)) ∈ V t₀
    rw [hx₀, hfI, realCoord_realIncl]
    rwa [hτt] at h0
  · have h5 : τ t = t := hS ht
    obtain ⟨h6, h7, h8, h9⟩ := harc t ht
    simp only [h5] at h8 h9
    have h10 := (hall t (hST ht)).2
    simp only [hfI] at h10
    have h11 := h10.onRealPart (ψ := ψ t) h6 h7 h8
    simp only [h9] at h11
    convert h11 using 2 with x
    exact tangencyCurve_ofReal e (g t) x

end SkeinsOnBranes
