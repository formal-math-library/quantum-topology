/-
The curves about an elliptic crossing are embedded and transverse to the flat brane.
-/
import Canon.Lemmas.SkeinCount.Elliptic.Pieces
import Canon.Lemmas.SkeinCount.FlatChain

/-!
# Transversality of the curves about an elliptic crossing

The discs with a parameter other than zero and the annuli are embedded and transverse to the flat
brane.  The disc with the parameter zero is so outside its centre, where it meets `ℝ³`, and there it
is transverse to the chain.
-/

noncomputable section

open Set Filter Topology Module
open Canon.Models.CayleyDisc Canon.Models.Annulus EuclideanHalfSpace
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinsOnBranes.Elliptic

/-- The derivative of a graph, whose factor has the value `n` and the derivative `n'`. -/
def graphDeriv (n n' : ℂ) (s' : ℝ) (v h : ℂ) : Fin 3 → ℂ :=
  ![h + (2 * Disc.dot v h * n' * conj v + n * conj h),
    -Complex.I * (h - (2 * Disc.dot v h * n' * conj v + n * conj h)),
    Complex.I * (2 * Disc.dot v h * s')]

theorem fderiv_graph {N : ℝ → ℂ} {S : ℝ → ℝ} {n' v : ℂ} {s' : ℝ}
    (hN : HasDerivAt N n' (Complex.normSq v)) (hS : HasDerivAt S s' (Complex.normSq v)) (h : ℂ) :
    fderiv ℝ (fun w : ℂ => graph (N (Complex.normSq w)) (S (Complex.normSq w)) w) v h =
      graphDeriv (N (Complex.normSq v)) n' s' v h := by
  have hx : HasFDerivAt (fun w : ℂ => Complex.normSq w)
      ((2 * v.re) • Complex.reCLM + (2 * v.im) • Complex.imCLM) v := by
    have h1 := (Complex.reCLM.hasFDerivAt (x := v)).mul (Complex.reCLM.hasFDerivAt (x := v))
    have h2 := (Complex.imCLM.hasFDerivAt (x := v)).mul (Complex.imCLM.hasFDerivAt (x := v))
    refine ((h1.add h2).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => Complex.normSq_apply w)
    ext1 w
    simp
    ring
  have h1 := hN.hasFDerivAt.comp v hx
  have h2 := hS.hasFDerivAt.comp v hx
  have h3 := h1.mul (Complex.conjCLE.hasFDerivAt (x := v))
  have h4 := hasFDerivAt_id (𝕜 := ℝ) v
  have key (k : Fin 3) : ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w : ℂ =>
      graph (N (Complex.normSq w)) (S (Complex.normSq w)) w k) A v ∧
        A h = graphDeriv (N (Complex.normSq v)) n' s' v h k := by
    fin_cases k
    · exact ⟨_, h4.add h3, by simp [graphDeriv, Disc.dot]; ring⟩
    · exact ⟨_, (h4.sub h3).const_mul (-Complex.I), by simp [graphDeriv, Disc.dot]; ring⟩
    · exact ⟨_, (Complex.ofRealCLM.hasFDerivAt.comp v h2).const_mul Complex.I, by
        simp [graphDeriv, Disc.dot]; ring⟩
  choose A hA hA' using key
  rw [(hasFDerivAt_pi.2 hA).fderiv]
  exact funext hA'

/-- Along a circle of the graph on which it is real the derivative is real. -/
theorem graphDeriv_along (a c : ℝ) (v : ℂ) : graphDeriv 1 (-c) 0 v (a * (Complex.I * v)) =
    Flat.real (WithLp.toLp 2 ![-(2 * a * v.im), 2 * a * v.re, 0]) := by
  have hd : Disc.dot v (a * (Complex.I * v)) = 0 := by
    simp [Disc.dot]
    ring
  funext k
  apply Complex.ext <;> fin_cases k <;> simp [graphDeriv, hd, Flat.real_apply] <;> ring

/-- Across such a circle the graph is symplectic, if its factor decreases. -/
theorem form_graphDeriv_pos {v : ℂ} (hv : v ≠ 0) {a b c : ℝ} (hab : 0 < a * b) (hc : 0 < c) :
    0 < Flat.form ![graphDeriv 1 (-c) 0 v (a * (Complex.I * v)),
      graphDeriv 1 (-c) 0 v (-(b * v))] := by
  have hd : Disc.dot v (-(b * v)) = -(b * Complex.normSq v) := by
    simp [Disc.dot, Complex.normSq_apply]
    ring
  have hx := Complex.normSq_pos.2 hv
  have h :
      Flat.form ![graphDeriv 1 (-c) 0 v (a * (Complex.I * v)), graphDeriv 1 (-c) 0 v (-(b * v))] =
      4 * (a * b) * c * Complex.normSq v ^ 2 := by
    rw [graphDeriv_along, Flat.form_apply]
    simp [Fin.sum_univ_three, graphDeriv, hd, Flat.real_apply]
    rw [Complex.normSq_apply]
    ring
  rw [h]
  positivity

/-- The boundary of the graph is nowhere tangent to the vector field. -/
theorem linearIndependent_graphDeriv {v : ℂ} (hv : v ≠ 0) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    LinearIndependent ℝ ![graphDeriv 1 (-c) 0 v (a * (Complex.I * v)), Flat.real Flat.field] := by
  rw [graphDeriv_along, LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg Complex.re (congrFun hst 0)
  have h1 := congrArg Complex.re (congrFun hst 1)
  have h2 := congrArg Complex.re (congrFun hst 2)
  simp [Flat.real_apply, Flat.field, ha] at h0 h1 h2
  refine ⟨?_, h2⟩
  by_contra hs
  exact hv (Complex.ext (h1.resolve_left hs) (h0.resolve_left hs))

/-- The derivative of a graph over a map of a surface to the plane. -/
theorem mfderiv_graph {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    {G : ℂ → Fin 3 → ℂ} {f : S → ℂ} {p : S} (hG : DifferentiableAt ℝ G (f p))
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) (e : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun x => G (f x)) p e =
      fderiv ℝ G (f p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p e) :=
  DFunLike.congr_fun (hG.hasFDerivAt.hasMFDerivAt.comp p
    (hf.mdifferentiable (by simp) p).hasMFDerivAt).mfderiv e

/-- A graph over an embedding in the plane is an embedding. -/
theorem isEmbedded_graph (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) (hu : u.nodes = ∅)
    {f : u.carrier → ℂ} (h : ∀ p, recover (u.toFun p) = f p) (hf : Function.Injective f)
    (hf' : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f p)) : u.IsEmbedded := by
  refine ⟨hu, fun p q hpq => hf ((h p).symm.trans ((congrArg recover hpq).trans (h q))),
    fun p => ?_⟩
  have h1 := (recover.hasFDerivAt (x := u.toFun p)).hasMFDerivAt.comp p
    (u.contMDiff_toFun.mdifferentiable (by simp) p).hasMFDerivAt
  rw [show recover ∘ u.toFun = f from funext h] at h1
  intro v w hvw
  refine hf' p ?_
  rw [h1.mfderiv]
  exact congrArg recover hvw

theorem differentiable_discMap (t : ℝ) : Differentiable ℝ (discMap t) :=
  (contDiff_discMap.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

/-- The discs are embedded. -/
theorem isEmbedded_disc (t : ℝ) : (disc t ∅ (isNodeSet_empty _)).IsEmbedded := by
  refine isEmbedded_graph _ rfl (f := val) (fun p => recover_graph _ _ _) val_injective
    fun (p : Surface) v w h => Disc.planeEquiv.injective ?_
  have h1 := (Disc.mfderiv_val p v).symm.trans (h.trans (Disc.mfderiv_val p w))
  refine mul_left_cancel₀ ?_ h1
  rw [← Disc.scale_eq (Disc.val_ne_centre p)]
  exact div_ne_zero (mul_ne_zero (centre_ne_zero _) (by simp))
    (pow_ne_zero _ (add_I_ne_zero (im_cayley_nonneg _ p)))

/-- A graph is transverse to the flat brane at a boundary point, if its factor is one and decreases
there.  Its boundary has the third coordinate zero. -/
theorem boundary_graph (u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)) {p : u.carrier} {v : ℂ} (hv : v ≠ 0)
    {a b c : ℝ} (hab : 0 < a * b) (hc : 0 < c)
    (h1 : u.partialDeriv p 1 = graphDeriv 1 (-c) 0 v (a * (Complex.I * v)))
    (h0 : u.partialDeriv p 0 = graphDeriv 1 (-c) 0 v (-(b * v))) (s : ℝ) :
    (0 < Flat.symplectic.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
      ∀ m, Flat.brane.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map s) m
          (Flat.brane.vectorField s m))]) ∧ u.partialDeriv p 1 2 = 0 := by
  rw [h0, h1]
  refine ⟨⟨form_graphDeriv_pos hv hab hc, fun m _ => ?_⟩,
    (congrFun (graphDeriv_along a c v) 2).trans (by simp [Flat.real_apply])⟩
  rw [show (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map s) m
      (Flat.brane.vectorField s m)) = Flat.real Flat.field from
    DFunLike.congr_fun Flat.real.hasFDerivAt.hasMFDerivAt.mfderiv _]
  exact linearIndependent_graphDeriv hv (left_ne_zero_of_mul hab.ne') c

theorem graph_mem_real (v : ℂ) : graph 1 0 v ∈ range Flat.real :=
  Flat.mem_range_real.2 fun k => by rw [graph_one]; fin_cases k <;> simp

theorem normSq_boundary {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    Complex.normSq (val p) = 1 := by
  rw [← Complex.sq_norm, (Canon.Models.CayleyDisc.mem_boundary_iff p).1 hp, one_pow]

theorem discMap_boundary (t : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    discMap t (val p) = graph 1 0 (val p) := by
  rw [discMap, normSq_boundary hp, factor_one, cutoff_eq_zero (by norm_num), mul_zero]

theorem hasDerivAt_cutoff {x : ℝ} (hx : x < 1 / 8 ∨ 1 / 4 < x) : HasDerivAt cutoff 0 x := by
  rcases hx with hx | hx
  · exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx).mono fun y hy => cutoff_eq_one hy.le)
  · exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((lt_mem_nhds hx).mono fun y hy => cutoff_eq_zero hy.le)

/-- The discs are transverse to the flat brane at their boundary. -/
theorem boundary_disc (t s : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    let u := disc t ∅ (isNodeSet_empty _)
    (0 < Flat.symplectic.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
      ∀ m, Flat.brane.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map s) m
          (Flat.brane.vectorField s m))]) ∧ u.partialDeriv p 1 2 = 0 := by
  have hx := normSq_boundary hp
  have hv : val p ≠ 0 := fun h => by simp [h] at hx
  have hd (h : ℂ) : fderiv ℝ (discMap t) (val p) h = graphDeriv 1 (-(1 : ℝ)) 0 (val p) h := by
    have h1 := fderiv_graph (N := factor) (S := fun x => t * cutoff x) (v := val p) (n' := -1)
      (s' := t * 0) (hx ▸ hasDerivAt_factor_one)
      ((hasDerivAt_cutoff (.inr (by rw [hx]; norm_num))).const_mul t) h
    rw [hx, factor_one, mul_zero] at h1
    rw [Complex.ofReal_one]
    exact h1
  have key (e : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ)
      (fun x => discMap t (val x)) p e = graphDeriv 1 (-(1 : ℝ)) 0 (val p)
        (Disc.stretch p * (Complex.I * val p) * Disc.planeEquiv e) := by
    refine (mfderiv_graph (differentiable_discMap t _) Disc.contMDiff_val e).trans ((hd _).trans ?_)
    refine congrArg _ ((Disc.mfderiv_val p e).trans ?_)
    rw [Disc.scale_boundary _ ((Canon.Models.CayleyDisc.mem_boundary_iff p).1 hp)]
    rfl
  have hs := Disc.stretch_pos p
  refine boundary_graph (disc t ∅ (isNodeSet_empty _)) hv (mul_pos hs hs) one_pos ?_ ?_ s
  · refine (key _).trans ?_
    rw [Disc.planeEquiv_single_one, mul_one]
  · refine (key _).trans ?_
    rw [Disc.planeEquiv_single_zero]
    congr 1
    linear_combination (Disc.stretch p : ℂ) * val p * Complex.I_sq

/-- A map misses the chain, and so the flat brane, where its first two coordinates are not real. -/
theorem notMem_of_im_ne_zero {x : Fin 3 → ℂ} (hx : (x 0).im = 0 → (x 1).im ≠ 0) :
    x ∉ range Flat.real ∧ ∀ w, x ≠ Flat.chainMap w :=
  ⟨fun h => hx (Flat.mem_range_real.1 h 0) (Flat.mem_range_real.1 h 1),
    fun w h => hx (h ▸ (Flat.im_chainMap w).1) (h ▸ (Flat.im_chainMap w).2)⟩

theorem ne_middle_iff {p : Surface} : val p ≠ 0 ↔ p ≠ Disc.middle :=
  not_congr ⟨fun h => val_injective h, fun h => h ▸ Disc.val_middle⟩

/-- Inside the disc, but for its centre, the discs do not meet the chain. -/
theorem interior_disc (t : ℝ) {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface)
    (hp' : p ≠ Disc.middle) :
    discMap t (val p) ∉ range Flat.real ∧ ∀ w, discMap t (val p) ≠ Flat.chainMap w := by
  refine notMem_of_im_ne_zero fun h0 h1 => factor_ne_one (Complex.normSq_nonneg _) ?_
    (eq_one_of_im_eq_zero (ne_middle_iff.2 hp') h0 h1)
  rw [Complex.normSq_apply, ← sq, ← sq]
  exact Disc.norm_lt_one hp

/-- The disc and the chain span at the centre of the disc. -/
theorem surjective_disc (t : ℝ) (w : Flat.Chain) : Function.Surjective
    (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (fun p => discMap t (val p)) Flat.chainMap
      Disc.middle w) := by
  intro (q : Fin 3 → ℂ)
  have hd (h : ℂ) : fderiv ℝ (discMap t) 0 h = ![h, -Complex.I * h, 0] := by
    have h1 : HasDerivAt factor 0 (Complex.normSq 0) := by
      rw [map_zero]
      exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
        ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)).mono fun y hy => factor_eq_zero hy.le)
    have h2 : HasDerivAt (fun x => t * cutoff x) (t * 0) (Complex.normSq 0) :=
      (hasDerivAt_cutoff (.inl (by rw [map_zero]; norm_num))).const_mul t
    refine (fderiv_graph h1 h2 h).trans ?_
    rw [map_zero, factor_eq_zero (by norm_num)]
    simp [graphDeriv]
  let h : ℂ := ⟨-(q 1).im, (q 0).im⟩
  have hs := Disc.scale_ne_zero Disc.middle
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun p => discMap t (val p)) Disc.middle
      (Disc.planeEquiv.symm (h / Disc.scale (Disc.index Disc.middle) (val Disc.middle))) =
        ![h, -Complex.I * h, 0] := by
    refine (mfderiv_graph (differentiable_discMap t _) Disc.contMDiff_val _).trans ?_
    refine (congrArg _ ((Disc.mfderiv_val _ _).trans ?_)).trans (hd h)
    rw [ContinuousLinearEquiv.apply_symm_apply, mul_div_cancel₀ _ hs]
  obtain ⟨e, he, hw⟩ : ∃ e : ℝ, e * e = 1 ∧ ∀ ν : EuclideanSpace ℝ (Fin 4),
      mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Flat.chainMap w ν = Flat.halfLinear e ν := by
    rcases w with y | y
    · exact ⟨1, one_mul 1, Flat.mfderiv_chainMap_inl y⟩
    · exact ⟨-1, by norm_num, Flat.mfderiv_chainMap_inr y⟩
  have h2 := (Flat.halfLinear_eq_iff (x := q - ![h, -Complex.I * h, 0]) (by simp [h]) (by simp [h])
    he).2 rfl
  exact ⟨(_, _), (congrArg₂ (fun a b : Fin 3 → ℂ => a + b) h1 ((hw _).trans h2)).trans
    (add_sub_cancel _ _)⟩

/-- The disc with the parameter zero passes through `ℝ³` at its centre. -/
theorem discMap_middle (t : ℝ) : discMap t (val Disc.middle) = ![0, 0, Complex.I * t] := by
  rw [discMap, Disc.val_middle, map_zero, factor_eq_zero (by norm_num), cutoff_eq_one (by norm_num)]
  simp [graph]

/-- Outside the centre the discs are transverse to the flat brane. -/
theorem isTransverseOff_disc (t s : ℝ) :
    (disc t ∅ (isNodeSet_empty _)).IsTransverseOff Flat.brane.toBraneFamily s {Disc.middle} := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_, fun p hp => (boundary_disc t s hp.1).1,
    fun p hp => ?_⟩
  · show discMap t (val p) ∈ range Flat.real
    rw [discMap_boundary t hp]
    exact graph_mem_real _
  · obtain ⟨h1, h2⟩ := interior_disc t hp.1 hp.2
    exact ⟨h1, fun w hw => absurd hw (h2 w)⟩

/-- The discs with a parameter other than zero are transverse to the flat brane. -/
theorem isTransverse_disc {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    (disc t ∅ (isNodeSet_empty _)).IsTransverse Flat.brane.toBraneFamily s := by
  obtain ⟨h1, h2, h3⟩ := isTransverseOff_disc t s
  refine NodalMap.isTransverseOff_of_radial ⟨h1, fun p hp => (boundary_disc t s hp.1).1, fun p hp =>
    ?_⟩
  by_cases hp' : p = Disc.middle
  · subst hp'
    refine ⟨fun h => ht ?_, fun w _ => surjective_disc t w⟩
    have h4 := Flat.mem_range_real.1 (show discMap t (val Disc.middle) ∈ _ from h) 2
    rw [discMap_middle] at h4
    simpa using h4
  · exact h3 p ⟨hp.1, hp'⟩

open BorderedRiemannSurface.Ring (toPlane)

/-- The annuli are embedded. -/
theorem isEmbedded_annulus {r : ℝ} (hr : 0 < r) : (annulus r).IsEmbedded := by
  refine isEmbedded_graph _ rfl (f := toPlane (width r)) (fun p => recover_graph _ _ _)
    (BorderedRiemannSurface.Ring.toPlane_injective (width_pos hr))
    fun (p : Ann) (v w : EuclideanSpace ℝ (Fin 2)) h => ?_
  obtain ⟨ε, hε, hd⟩ := BorderedRiemannSurface.Ring.mfderiv_toPlane (width r) p
  have h1 := (hd v).symm.trans (h.trans (hd w))
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h0 => by simp [h0] at hε
  have h2 := mul_left_cancel₀ (mul_ne_zero hε0 (toPlane_ne_zero _ p)) h1
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  simp [(width_pos hr).ne', Real.pi_ne_zero] at h3 h4
  exact PiLp.ext (Fin.forall_fin_two.2 ⟨h3, h4⟩)

/-- On the boundary of the annulus the factor is one and decreases. -/
theorem hasDerivAt_ringFactor {r : ℝ} (hr : 0 < r) {p : Ann} (hp : p ∈ (𝓡∂ 2).boundary Ann) :
    ∃ c : ℝ, 0 < c ∧ ringFactor r (Complex.normSq (toPlane (width r) p)) = 1 ∧
      HasDerivAt (ringFactor r) (-c) (Complex.normSq (toPlane (width r) p)) := by
  rw [BorderedRiemannSurface.Ring.mem_boundary_iff (width_pos hr), exp_neg_width hr] at hp
  rw [← Complex.sq_norm]
  rcases hp with hp | hp
  · have h1 : radius r ^ 2 < 1 / 16 := by
      rw [radius_sq, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 := pow_pos (radius_pos hr) 2
    have he : ringFactor r =ᶠ[𝓝 (radius r ^ 2)] fun x => ((r ^ 2 / x - 16 * r ^ 2 : ℝ) : ℂ) := by
      filter_upwards [gt_mem_nhds h1, lt_mem_nhds h2] with x hx hx0
      rw [ringFactor, factor_eq_zero (by linarith), cutoff_eq_one (by linarith), add_zero, mul_one]
      congr 1
      field_simp
    rw [hp]
    refine ⟨r ^ 2 / (radius r ^ 2) ^ 2, by positivity, ?_, ?_⟩
    · have h3 : r ^ 2 / (r ^ 2 / (1 + 16 * r ^ 2)) - 16 * r ^ 2 = 1 := by
        field_simp
        ring
      rw [he.self_of_nhds, radius_sq]
      exact congrArg Complex.ofReal h3
    · have h3 := (((hasDerivAt_inv h2.ne').const_mul (r ^ 2)).sub_const (16 * r ^ 2)).ofReal_comp
      refine (h3.congr_of_eventuallyEq he).congr_deriv ?_
      push_cast
      ring
  · rw [hp, one_pow]
    have he : ringFactor r =ᶠ[𝓝 1] factor := by
      filter_upwards [lt_mem_nhds (show (1 : ℝ) / 4 < 1 by norm_num)] with x hx
      rw [ringFactor, cutoff_eq_zero hx.le, mul_zero, Complex.ofReal_zero, zero_add]
    refine ⟨1, one_pos, he.self_of_nhds.trans factor_one, ?_⟩
    rw [Complex.ofReal_one]
    exact hasDerivAt_factor_one.congr_of_eventuallyEq he

/-- Inside the annulus the factor is not one. -/
theorem ringFactor_ne_one {r : ℝ} (hr : 0 < r) {p : Ann} (hp : p ∈ (𝓡∂ 2).interior Ann) :
    ringFactor r (Complex.normSq (toPlane (width r) p)) ≠ 1 := by
  have hb : p ∉ (𝓡∂ 2).boundary Ann := fun h =>
    ((𝓡∂ 2).disjoint_interior_boundary (M := Ann)).ne_of_mem hp h rfl
  rw [BorderedRiemannSurface.Ring.mem_boundary_iff (width_pos hr), exp_neg_width hr, not_or] at hb
  obtain ⟨h0, h1⟩ := BorderedRiemannSurface.Ring.toPlane_mem_ring (width_pos hr) p
  rw [exp_neg_width hr] at h0
  have h2 := pow_lt_pow_left₀ (h0.lt_of_ne' hb.1) (radius_pos hr).le two_ne_zero
  have h3 := pow_lt_one₀ (norm_nonneg _) (h1.lt_of_ne hb.2) two_ne_zero
  rw [← Complex.sq_norm]
  set x := ‖toPlane (width r) p‖ ^ 2
  rw [radius_sq, div_lt_iff₀ (by positivity)] at h2
  have hx : 0 < x := by nlinarith [sq_nonneg r]
  rcases lt_or_ge x (1 / 4) with h4 | h4
  · rw [ringFactor, factor_eq_zero h4.le, add_zero]
    norm_cast
    refine ne_of_lt ?_
    have h5 : r ^ 2 * (1 - 16 * x) / x < 1 := by
      rw [div_lt_one hx]
      linarith
    obtain ⟨h6, h7⟩ := cutoff_mem x
    rcases le_total 0 (r ^ 2 * (1 - 16 * x) / x) with h8 | h8
    · exact (mul_le_of_le_one_right h8 h7).trans_lt h5
    · exact (mul_nonpos_of_nonpos_of_nonneg h8 h6).trans_lt one_pos
  · rw [ringFactor, cutoff_eq_zero h4, mul_zero, Complex.ofReal_zero, zero_add]
    exact factor_ne_one hx.le h3

/-- The annuli are transverse to the flat brane at their boundary. -/
theorem boundary_annulus {r : ℝ} (hr : 0 < r) (s : ℝ) {p : Ann} (hp : p ∈ (𝓡∂ 2).boundary Ann) :
    let u := annulus r
    (0 < Flat.symplectic.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] ∧
      ∀ m, Flat.brane.map s m = u.toFun p → LinearIndependent ℝ ![u.partialDeriv p 1,
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map s) m
          (Flat.brane.vectorField s m))]) ∧ u.partialDeriv p 1 2 = 0 := by
  obtain ⟨c, hc, h, h'⟩ := hasDerivAt_ringFactor hr hp
  obtain ⟨ε, hε, hd⟩ := BorderedRiemannSurface.Ring.mfderiv_toPlane (width r) p
  have key (e : EuclideanSpace ℝ (Fin 2)) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ)
      (fun x => ringMap r (toPlane (width r) x)) p e =
        graphDeriv 1 (-(c : ℂ)) 0 (toPlane (width r) p) (ε * toPlane (width r) p *
          (width r * e 0 - 2 * Real.pi * e 1 * Complex.I)) := by
    have h1 : ContDiffAt ℝ ∞ (ringMap r) (toPlane (width r) p) :=
      (contDiffAt_ringMap (q := (r, _)) (toPlane_ne_zero _ p)).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    refine (mfderiv_graph (h1.differentiableAt (by simp))
      (BorderedRiemannSurface.Ring.contMDiff_toPlane _) e).trans ?_
    refine (congrArg _ (hd e)).trans ((fderiv_graph h' (hasDerivAt_const _ 0) _).trans ?_)
    rw [h]
  refine boundary_graph (annulus r) (toPlane_ne_zero (width r) p) (a := -(2 * Real.pi * ε))
    (b := -(ε * width r)) ?_ hc ((key _).trans ?_) ((key _).trans ?_) s
  · rw [neg_mul_neg, show 2 * Real.pi * ε * (ε * width r) =
      2 * Real.pi * width r * ε ^ 2 by ring, hε]
    have := width_pos hr
    have := Real.pi_pos
    positivity
  · congr 1
    simp
    ring
  · congr 1
    simp
    ring

/-- The annuli are transverse to the flat brane. -/
theorem isTransverse_annulus {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (annulus r).IsTransverse Flat.brane.toBraneFamily s := by
  refine NodalMap.isTransverseOff_of_radial ⟨fun p hp => ?_, fun p hp =>
    (boundary_annulus hr s hp.1).1, fun p hp => ?_⟩
  · obtain ⟨c, -, h, -⟩ := hasDerivAt_ringFactor hr hp
    show graph (ringFactor r (Complex.normSq (toPlane (width r) p))) 0 _ ∈ range Flat.real
    rw [h]
    exact graph_mem_real _
  · obtain ⟨h1, h2⟩ := notMem_of_im_ne_zero (x := ringMap r (toPlane (width r) p))
      fun h0 h1 => ringFactor_ne_one hr hp.1 (eq_one_of_im_eq_zero (toPlane_ne_zero _ p) h0 h1)
    exact ⟨h1, fun w hw => absurd hw (h2 w)⟩

end SkeinsOnBranes.Elliptic
