/-
Curves with the same embedded shadows under a fibred map: moving cores along the fibres.
-/
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Fibred.CoreFamily

/-!
# Moving cores along the fibres

Let `p : M → F` be a fibred map from an oriented three-manifold and let `c` be a system of cores
whose shadows on `F` are regular and have no crossings, so that the shadows are disjoint embedded
closed curves.  Any other system of smooth closed curves in the interior of `M` with the same
shadows is then a system of cores as well, and it can be reached from `c` by moving the curves
along the fibres, window by window: in a fibre chart the height of a curve over a window of
parameters is moved to the height of the other curve.

## Main results

* `Skein.Fibred.isCoreSystem_of_proj_eq`: curves with the shadows of a core system whose shadows
  are regular without crossings form a core system.
* `Skein.Fibred.exists_isCoreFamily_of_window`: the move over one window, a smooth family of core
  systems.
* `Skein.Fibred.coreSpan_eq_of_proj_eq`: curves with the same embedded shadows carry the same
  framed links up to the span in the skein module.
* `Skein.Fibred.coreSpan_eq_coreSpan_level`: in a thickened surface the cores can be pushed to
  the level `0`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Points in a fibre chart -/

section Inverse

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A fibre chart undoes its inverse at the interior points over the domain of the base
chart. -/
theorem IsFibreChart.apply_fibreInv_of_mem_source (h : IsFibreChart o p e ψ) {x : M}
    (hx : I.IsInteriorPoint x) (hpx : p x ∈ e.source) : ψ (fibreInv ψ x) = x :=
  h.apply_fibreInv (h.mem_range x hx hpx)

/-- The inverse of a fibre chart is smooth at the interior points over the domain of the base
chart. -/
theorem IsFibreChart.contMDiffAt_fibreInv_of_mem_source (h : IsFibreChart o p e ψ) {x : M}
    (hx : I.IsInteriorPoint x) (hpx : p x ∈ e.source) :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ) x :=
  h.contMDiffAt_fibreInv (h.mem_range x hx hpx)

/-- The first two coordinates of a point in a fibre chart are the coordinates of its shadow in
the base chart. -/
theorem IsFibreChart.vertical_fibreInv (h : IsFibreChart o p e ψ) {x : M}
    (hx : I.IsInteriorPoint x) (hpx : p x ∈ e.source) :
    (!₂[fibreInv ψ x 0, fibreInv ψ x 1] : EuclideanSpace ℝ (Fin 2)) = e (p x) := by
  have h1 : p x = e.symm !₂[fibreInv ψ x 0, fibreInv ψ x 1] := by
    rw [← h.proj, h.apply_fibreInv_of_mem_source hx hpx]
  rw [h1]
  exact (e.right_inv (by rw [h.target_eq]; trivial)).symm

end Inverse

/-! ### Curves with the shadows of a simple core system -/

/-- A linear map on the real line which is not injective is zero. -/
theorem eq_zero_of_not_injective {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : ℝ →L[ℝ] V) (h : ¬ Function.Injective L) : L = 0 := by
  by_contra hL
  refine h fun a b hab => ?_
  by_contra hne
  refine hL (ContinuousLinearMap.ext_ring ?_)
  have h1 : (a - b) • L 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · exact absurd (sub_eq_zero.1 h2) hne
  · rw [h2, zero_apply]

/-- A smooth curve in the interior of `M` whose shadow is the shadow of a core with regular
shadow is an immersion. -/
theorem IsRegularOver.injective_mfderiv_of_proj_eq {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hreg : IsRegularOver o p c Set.univ)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hint : ∀ s, I.IsInteriorPoint (γ s))
    {i : Fin n} (hproj : ∀ s, p (γ s) = p (c i s)) (s : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) I γ s) := by
  obtain ⟨e, ψ, h, hpx⟩ := hp (γ s) (hint s)
  have hne := hreg.1 e ψ h i s trivial (hproj s ▸ hpx)
  have hfun : (fun s => e (p (c i s))) = fun s => e (p (γ s)) :=
    funext fun t => by rw [hproj t]
  rw [hfun] at hne
  have hg : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fibreInv ψ) (γ s) :=
    h.contMDiffAt_fibreInv_of_mem_source (hint s) hpx
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fibreInv ψ ∘ γ) s := hg.comp s hγ.contMDiffAt
  have hev : (fun t => e (p (γ t))) =ᶠ[𝓝 s] fun t =>
      (!₂[(fibreInv ψ ∘ γ) t 0, (fibreInv ψ ∘ γ) t 1] :
        EuclideanSpace ℝ (Fin 2)) := by
    have hcont : ContinuousAt (fun t => p (γ t)) s :=
      ContinuousAt.comp (hp.continuousAt (hint s)) hγ.continuous.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hpx)] with t ht
    exact (h.vertical_fibreInv (hint t) ht).symm
  by_contra hinj
  have hzero : mfderiv 𝓘(ℝ, ℝ) I γ s = 0 := eq_zero_of_not_injective _ hinj
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fibreInv ψ ∘ γ) s =
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fibreInv ψ) (γ s)).comp
        (mfderiv 𝓘(ℝ, ℝ) I γ s) :=
    mfderiv_comp s (hg.mdifferentiableAt (by simp)) (hγ.contMDiffAt.mdifferentiableAt (by simp))
  rw [hzero, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at hd
  have hdiff : DifferentiableAt ℝ (fibreInv ψ ∘ γ) s :=
    (contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt (by simp)
  have hderiv : deriv (fibreInv ψ ∘ γ) s = 0 := by
    show fderiv ℝ (fibreInv ψ ∘ γ) s 1 = 0
    rw [hd]
    rfl
  refine hne ?_
  rw [hev.deriv_eq]
  have h2 := ((contDiff_vertical.differentiable (by simp)).differentiableAt (x :=
    (fibreInv ψ ∘ γ) s)).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
  rw [hderiv, map_zero] at h2
  exact h2.deriv

/-- Smooth closed curves in the interior of `M` with the shadows of a core system whose shadows
are regular and have no crossings form a core system. -/
theorem isCoreSystem_of_proj_eq {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {n : ℕ} {c c' : Fin n → ℝ → M} (hreg : IsRegularOver o p c Set.univ)
    (h0 : crossingSet p c = ∅) (hc' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c' i))
    (hper : ∀ i s, c' i (s + 1) = c' i s) (hint : ∀ i s, I.IsInteriorPoint (c' i s))
    (hproj : ∀ i s, p (c' i s) = p (c i s)) : IsCoreSystem I c' := by
  refine ⟨hc', hper, fun i s => hreg.injective_mfderiv_of_proj_eq hp (hc' i) (hint i) (hproj i) s,
    fun i j s s' heq => ?_, hint⟩
  by_contra hcon
  have hmem : p (c i s) ∈ crossingSet p c :=
    ⟨i, j, s, s', rfl, by rw [← hproj, ← hproj, heq], hcon⟩
  rw [h0] at hmem
  exact hmem

/-! ### The move over one window -/

section Window

variable {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

open Classical in
/-- The curve `γ` moved towards the curve `γ'` over a window: at the parameters `s` at which the
shadow of `γ` lies in the domain of the base chart `e`, the height of `γ s` in the fibre chart
`ψ` is replaced by the mean of the heights of `γ s` and of `γ' s` with the weights `1 - u μ s`
and `u μ s`; the other parameters are not moved. -/
def windowMove (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (μ : ℝ → ℝ) (γ γ' : ℝ → M) (u s : ℝ) : M :=
  if p (γ s) ∈ e.source then
    ψ !₂[fibreInv ψ (γ s) 0, fibreInv ψ (γ s) 1,
      (1 - u * μ s) * fibreInv ψ (γ s) 2 + u * μ s * fibreInv ψ (γ' s) 2]
  else γ s

/-- A point of `ℝ³` is given by its three coordinates. -/
theorem toLp_eta (x : EuclideanSpace ℝ (Fin 3)) :
    (!₂[x 0, x 1, x 2] : EuclideanSpace ℝ (Fin 3)) = x := by
  ext k
  fin_cases k <;> rfl

variable {μ : ℝ → ℝ} {γ γ' : ℝ → M} {u s : ℝ}

/-- The window move does not change the shadow. -/
theorem IsFibreChart.proj_windowMove (h : IsFibreChart o p e ψ) (hint : I.IsInteriorPoint (γ s)) :
    p (windowMove p e ψ μ γ γ' u s) = p (γ s) := by
  unfold windowMove
  split_ifs with hs
  · rw [h.proj]
    show e.symm !₂[fibreInv ψ (γ s) 0, fibreInv ψ (γ s) 1] = p (γ s)
    rw [h.vertical_fibreInv hint hs, e.left_inv hs]
  · rfl

/-- The window move stays in the interior of `M`. -/
theorem IsFibreChart.isInteriorPoint_windowMove (h : IsFibreChart o p e ψ)
    (hint : I.IsInteriorPoint (γ s)) : I.IsInteriorPoint (windowMove p e ψ μ γ γ' u s) := by
  unfold windowMove
  split_ifs with hs
  · exact h.isInteriorPoint _
  · exact hint

/-- Where the weight vanishes the window move does nothing. -/
theorem IsFibreChart.windowMove_of_mul_eq_zero (h : IsFibreChart o p e ψ)
    (hint : I.IsInteriorPoint (γ s)) (hz : u * μ s = 0) :
    windowMove p e ψ μ γ γ' u s = γ s := by
  unfold windowMove
  split_ifs with hs
  · rw [hz, sub_zero, one_mul, zero_mul, add_zero, toLp_eta, h.apply_fibreInv_of_mem_source hint hs]
  · rfl

/-- Where the two curves agree the window move does nothing. -/
theorem IsFibreChart.windowMove_of_eq (h : IsFibreChart o p e ψ)
    (hint : I.IsInteriorPoint (γ s)) (heq : γ s = γ' s) :
    windowMove p e ψ μ γ γ' u s = γ s := by
  unfold windowMove
  split_ifs with hs
  · rw [← heq]
    have h1 : (1 - u * μ s) * fibreInv ψ (γ s) 2 + u * μ s * fibreInv ψ (γ s) 2 =
        fibreInv ψ (γ s) 2 := by ring
    rw [h1, toLp_eta, h.apply_fibreInv_of_mem_source hint hs]
  · rfl

/-- Where the weight is `1` the window move reaches the second curve. -/
theorem IsFibreChart.windowMove_of_mul_eq_one (h : IsFibreChart o p e ψ)
    (hint : I.IsInteriorPoint (γ s)) (hint' : I.IsInteriorPoint (γ' s))
    (hproj : p (γ' s) = p (γ s)) (hs : p (γ s) ∈ e.source) (h1 : u * μ s = 1) :
    windowMove p e ψ μ γ γ' u s = γ' s := by
  unfold windowMove
  rw [if_pos hs, h1, sub_self, zero_mul, zero_add, one_mul]
  have hs' : p (γ' s) ∈ e.source := hproj ▸ hs
  have h2 : (!₂[fibreInv ψ (γ s) 0, fibreInv ψ (γ s) 1] :
      EuclideanSpace ℝ (Fin 2)) = !₂[fibreInv ψ (γ' s) 0, fibreInv ψ (γ' s) 1] := by
    rw [h.vertical_fibreInv hint hs, h.vertical_fibreInv hint' hs', hproj]
  have h3 : fibreInv ψ (γ s) 0 = fibreInv ψ (γ' s) 0 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h2
  have h4 : fibreInv ψ (γ s) 1 = fibreInv ψ (γ' s) 1 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h2
  rw [h3, h4, toLp_eta, h.apply_fibreInv_of_mem_source hint' hs']

omit [TopologicalSpace M] in
/-- The window move of curves of period `1` with a weight of period `1` has period `1`. -/
theorem windowMove_add_one (hμ : μ (s + 1) = μ s) (hγ : γ (s + 1) = γ s)
    (hγ' : γ' (s + 1) = γ' s) :
    windowMove p e ψ μ γ γ' u (s + 1) = windowMove p e ψ μ γ γ' u s := by
  unfold windowMove
  rw [hμ, hγ, hγ']

/-- The window move is smooth in the time and the parameter, when the weight vanishes on an
open set that contains the parameters whose shadow is outside the domain of the base chart. -/
theorem IsFibreChart.contMDiff_windowMove (h : IsFibreChart o p e ψ) (hp : IsFibred o p)
    (hμ : ContDiff ℝ ∞ μ) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγ' : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ')
    (hint : ∀ s, I.IsInteriorPoint (γ s)) (hint' : ∀ s, I.IsInteriorPoint (γ' s))
    (hproj : ∀ s, p (γ' s) = p (γ s)) {U : Set ℝ} (hU : IsOpen U) (hμU : ∀ s ∈ U, μ s = 0)
    (hUe : ∀ s, s ∉ U → p (γ s) ∈ e.source) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => windowMove p e ψ μ γ γ' q.1 q.2 := by
  rintro ⟨u, s⟩
  by_cases hs : s ∈ U
  · -- near `s` nothing moves
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => γ q.2) (u, s) :=
      hγ.contMDiffAt.comp (u, s) contDiffAt_snd.contMDiffAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hs] with q hq
    exact h.windowMove_of_mul_eq_zero (hint q.2) (by rw [hμU q.2 hq, mul_zero])
  · -- near `s` the curve lies in the fibre chart
    have hsrc := hUe s hs
    have hcont : ContinuousAt (fun q : ℝ × ℝ => p (γ q.2)) (u, s) :=
      ContinuousAt.comp (f := fun q : ℝ × ℝ => γ q.2) (hp.continuousAt (hint s))
        (hγ.continuous.continuousAt.comp continuous_snd.continuousAt)
    have ha : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (γ q.2)) (u, s) :=
      ContDiffAt.comp (u, s) (f := fun q : ℝ × ℝ => q.2) (g := fun t => fibreInv ψ (γ t))
        (h.deriv_chart_shadow hγ.contMDiffAt (h.mem_range _ (hint s) hsrc)).1 contDiffAt_snd
    have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => fibreInv ψ (γ' q.2)) (u, s) :=
      ContDiffAt.comp (u, s) (f := fun q : ℝ × ℝ => q.2) (g := fun t => fibreInv ψ (γ' t))
        (h.deriv_chart_shadow hγ'.contMDiffAt (h.mem_range _ (hint' s) (hproj s ▸ hsrc))).1
        contDiffAt_snd
    have hw : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 * μ q.2) (u, s) :=
      contDiffAt_fst.mul (hμ.contDiffAt.comp (u, s) contDiffAt_snd)
    have hG : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
        (!₂[fibreInv ψ (γ q.2) 0, fibreInv ψ (γ q.2) 1,
          (1 - q.1 * μ q.2) * fibreInv ψ (γ q.2) 2 +
            q.1 * μ q.2 * fibreInv ψ (γ' q.2) 2] : EuclideanSpace ℝ (Fin 3))) (u, s) := by
      rw [contDiffAt_euclidean]
      intro k
      fin_cases k
      · exact contDiffAt_euclidean.1 ha 0
      · exact contDiffAt_euclidean.1 ha 1
      · exact ((contDiffAt_const.sub hw).mul (contDiffAt_euclidean.1 ha 2)).add
          (hw.mul (contDiffAt_euclidean.1 hb 2))
    have h2 := h.contMDiff.contMDiffAt.comp (u, s) hG.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with q hq
    exact if_pos hq

/-- **The move over one window.**  Let `c` be a core system whose shadows are regular without
crossings, and let `d` and `c'` be systems of smooth closed curves of period `1` in the interior
of `M` with the same shadows as `c`.  Let `(e, ψ)` be a fibre chart, `i₀` an index and `μ` a
smooth function of period `1` which vanishes on an open set `U` containing every parameter at
which the shadow of `c i₀` is outside the domain of `e`.  Then there is a smooth family of core
systems from `d` to a system with the same shadows which agrees with `c'` wherever `d` does, and
at the parameters of the `i₀`-th curve at which `μ = 1`. -/
theorem exists_isCoreFamily_of_window (hp : IsFibred o p) {n : ℕ} {c d c' : Fin n → ℝ → M}
    (hreg : IsRegularOver o p c Set.univ) (h0 : crossingSet p c = ∅)
    (hd : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (d i)) (hdper : ∀ i s, d i (s + 1) = d i s)
    (hdint : ∀ i s, I.IsInteriorPoint (d i s)) (hdproj : ∀ i s, p (d i s) = p (c i s))
    (hc' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c' i)) (hper : ∀ i s, c' i (s + 1) = c' i s)
    (hint : ∀ i s, I.IsInteriorPoint (c' i s)) (hproj : ∀ i s, p (c' i s) = p (c i s))
    (hψ : IsFibreChart o p e ψ) (i₀ : Fin n) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμper : ∀ s, μ (s + 1) = μ s) {U : Set ℝ} (hU : IsOpen U) (hμU : ∀ s ∈ U, μ s = 0)
    (hUe : ∀ s, s ∉ U → p (c i₀ s) ∈ e.source) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = d ∧
      (∀ i s, p (C 1 i s) = p (c i s)) ∧
      (∀ i s, d i s = c' i s → C 1 i s = c' i s) ∧
      ∀ s, μ s = 1 → C 1 i₀ s = c' i₀ s := by
  classical
  obtain ⟨C, hC⟩ : ∃ C : ℝ → Fin n → ℝ → M, C = fun u =>
      Function.update d i₀ (fun s => windowMove p e ψ μ (d i₀) (c' i₀) u s) := ⟨_, rfl⟩
  have hCi₀ : ∀ u s, C u i₀ s = windowMove p e ψ μ (d i₀) (c' i₀) u s := fun u s => by
    rw [hC]
    exact congrFun (Function.update_self i₀ _ d) s
  have hCne : ∀ u i, i ≠ i₀ → C u i = d i := fun u i hi => by
    rw [hC]
    exact Function.update_of_ne hi _ _
  have hpC : ∀ u i s, p (C u i s) = p (c i s) := by
    intro u i s
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hCi₀, hψ.proj_windowMove (hdint i s), hdproj]
    · rw [hCne u i hi, hdproj]
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C q.1 i q.2 := by
    intro i
    rcases eq_or_ne i i₀ with rfl | hi
    · have h1 := hψ.contMDiff_windowMove hp hμ (hd i) (hc' i) (hdint i) (hint i)
        (fun s => by rw [hproj, hdproj]) hU hμU (fun s hs => by rw [hdproj]; exact hUe s hs)
      have h2 : (fun q : ℝ × ℝ => C q.1 i q.2) =
          fun q : ℝ × ℝ => windowMove p e ψ μ (d i) (c' i) q.1 q.2 :=
        funext fun q => hCi₀ q.1 q.2
      rw [h2]
      exact h1
    · have h2 : (fun q : ℝ × ℝ => C q.1 i q.2) = fun q : ℝ × ℝ => d i q.2 :=
        funext fun q => by rw [hCne q.1 i hi]
      rw [h2]
      exact (hd i).comp contDiff_snd.contMDiff
  refine ⟨C, ⟨hsm, fun u _ => isCoreSystem_of_proj_eq hp hreg h0 (fun i => ?_) (fun i s => ?_)
    (fun i s => ?_) (hpC u)⟩, ?_, hpC 1, ?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ fun s : ℝ => ((u, s) : ℝ × ℝ) := contDiff_const.prodMk contDiff_id
    have h2 : ContMDiff 𝓘(ℝ, ℝ) I ∞
        ((fun q : ℝ × ℝ => C q.1 i q.2) ∘ fun s : ℝ => ((u, s) : ℝ × ℝ)) :=
      (hsm i).comp h1.contMDiff
    exact h2
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [hCi₀, hCi₀]
      exact windowMove_add_one (hμper s) (hdper i s) (hper i s)
    · rw [hCne u i hi]
      exact hdper i s
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [hCi₀]
      exact hψ.isInteriorPoint_windowMove (hdint i s)
    · rw [hCne u i hi]
      exact hdint i s
  · funext i s
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hCi₀]
      exact hψ.windowMove_of_mul_eq_zero (hdint i s) (zero_mul _)
    · rw [hCne 0 i hi]
  · intro i s heq
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hCi₀, hψ.windowMove_of_eq (hdint i s) heq, heq]
    · rw [hCne 1 i hi, heq]
  · intro s h1
    have hsU : s ∉ U := fun hs => by
      rw [hμU s hs] at h1
      exact zero_ne_one h1
    rw [hCi₀]
    exact hψ.windowMove_of_mul_eq_one (hdint i₀ s) (hint i₀ s) (by rw [hproj, hdproj])
      (by rw [hdproj]; exact hUe s hsU) (by rw [one_mul, h1])

end Window

/-! ### Curves with the same embedded shadows -/

/-- Around every parameter of a core there is a window: a fibre chart and a periodic cut-off
which is `1` near the parameter and vanishes on an open set containing the parameters whose
shadow is outside the domain of the base chart. -/
theorem exists_window {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n) (t₀ : ℝ) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (μ : ℝ → ℝ) (U : Set ℝ),
      IsFibreChart o p e ψ ∧ ContDiff ℝ ∞ μ ∧ (∀ s, μ (s + 1) = μ s) ∧
      (∀ᶠ s in 𝓝 t₀, μ s = 1) ∧ IsOpen U ∧ (∀ s ∈ U, μ s = 0) ∧
      ∀ s, s ∉ U → p (c i s) ∈ e.source := by
  obtain ⟨e, ψ, h, hpx⟩ := hp (c i t₀) (hc.2.2.2.2 i t₀)
  have hW : IsOpen {s | p (c i s) ∈ e.source} :=
    e.open_source.preimage (hp.continuous_comp_core hc i)
  have hWper : ∀ s, s + 1 ∈ {s | p (c i s) ∈ e.source} ↔ s ∈ {s | p (c i s) ∈ e.source} := by
    intro s
    show p (c i (s + 1)) ∈ e.source ↔ p (c i s) ∈ e.source
    rw [hc.2.1 i s]
  obtain ⟨μ, S, hμ, hμper, -, hμ1, hS, -, hSW, hμ0⟩ := exists_periodic_bump hW hpx hWper
  exact ⟨e, ψ, μ, Sᶜ, h, hμ, hμper, hμ1, hS.isOpen_compl, fun s hs => hμ0 s hs,
    fun s hs => hSW (not_not.1 hs)⟩

/-- **Curves with the same embedded shadows.**  Let `p : M → F` be fibred and let `c` be a core
system whose shadows are regular and have no crossings.  Let `c'` be a system of smooth closed
curves of period `1` in the interior of `M` with the same shadows.  Then the framed links with
cores `c'` span the same submodule of the skein module as those with cores `c`: the curves `c`
are moved to `c'` along the fibres, window by window. -/
theorem coreSpan_eq_of_proj_eq [T2Space M] {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsFibred o p) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} {c c' : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c Set.univ) (h0 : crossingSet p c = ∅)
    (hc' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c' i)) (hper : ∀ i s, c' i (s + 1) = c' i s)
    (hint : ∀ i s, I.IsInteriorPoint (c' i s)) (hproj : ∀ i s, p (c' i s) = p (c i s)) :
    coreSpan o R A c = coreSpan o R A c' := by
  classical
  choose e ψ μ U hψ hμ hμper hμ1 hU hμU hUe using
    fun x : Fin n × ℝ => exists_window hp hc x.1 x.2
  -- after finitely many windows the curves agree with `c'` where one of the cut-offs is `1`
  have key : ∀ T : Finset (Fin n × ℝ), ∃ d : Fin n → ℝ → M,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (d i)) ∧ (∀ i s, d i (s + 1) = d i s) ∧
      (∀ i s, I.IsInteriorPoint (d i s)) ∧ (∀ i s, p (d i s) = p (c i s)) ∧
      coreSpan o R A c = coreSpan o R A d ∧
      ∀ i s, (∃ x ∈ T, x.1 = i ∧ μ x s = 1) → d i s = c' i s := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨c, hc.1, hc.2.1, hc.2.2.2.2, fun _ _ => rfl, rfl,
        fun i s ⟨x, hx, _⟩ => absurd hx (Finset.notMem_empty x)⟩
    | insert x T hxT ih =>
      obtain ⟨d, hd, hdper, hdint, hdproj, hspan, hagree⟩ := ih
      obtain ⟨C, hC, hC0, hCproj, hCeq, hCμ⟩ := exists_isCoreFamily_of_window hp hreg h0 hd
        hdper hdint hdproj hc' hper hint hproj (hψ x) x.1 (hμ x) (hμper x) (hU x) (hμU x)
        (hUe x)
      have hC1 := hC.2 1 (Set.right_mem_Icc.2 zero_le_one)
      refine ⟨C 1, hC1.1, hC1.2.1, hC1.2.2.2.2, hCproj, ?_, ?_⟩
      · rw [hspan, ← hC0]
        exact coreSpan_eq_of_isCoreFamily o R A hC
      · rintro i s ⟨y, hy, rfl, hys⟩
        rcases Finset.mem_insert.1 hy with rfl | hyT
        · exact hCμ s hys
        · exact hCeq _ s (hagree _ s ⟨y, hyT, rfl, hys⟩)
  -- finitely many windows cover each curve
  have hcover : ∀ i : Fin n, ∃ ts : Finset ℝ,
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ ts, μ (i, t) s = 1 := by
    intro i
    obtain ⟨ts, -, hts⟩ := isCompact_Icc.elim_nhds_subcover (fun t => {s | μ (i, t) s = 1})
      (fun t _ => hμ1 (i, t))
    refine ⟨ts, fun s hs => ?_⟩
    obtain ⟨t, ht, hst⟩ := Set.mem_iUnion₂.1 (hts hs)
    exact ⟨t, ht, hst⟩
  choose ts hts using hcover
  obtain ⟨d, -, -, -, -, hspan, hagree⟩ :=
    key (Finset.univ.biUnion fun i => (ts i).image (Prod.mk i))
  have hd : d = c' := by
    funext i s
    obtain ⟨t, ht, hts1⟩ := hts i (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    refine hagree i s ⟨(i, t), ?_, rfl, ?_⟩
    · exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ ht⟩
    · have hper' : Function.Periodic (μ (i, t)) 1 := hμper (i, t)
      have h1 := hper'.int_mul ⌊s⌋ (Int.fract s)
      rw [mul_one, Int.fract_add_floor] at h1
      rw [h1]
      exact hts1
  rw [hspan, hd]

/-! ### The thickened surface -/

section Product

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J ∞ S]

/-- **Pushing simple cores to the level `0`.**  In the thickened surface `S × ℝ`, fibred by the
first projection, let `c` be a core system whose shadows are regular and have no crossings.
Then the shadows of `c`, placed at the level `0`, form a core system, and the framed links on
this core system span the same submodule of the skein module as those with cores `c`. -/
theorem coreSpan_eq_coreSpan_level [T2Space S]
    {o : Manifold.Orientation (J.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hp : IsFibred o (Prod.fst : S × ℝ → S)) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → S × ℝ} (hc : IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) c)
    (hreg : IsRegularOver o (Prod.fst : S × ℝ → S) c Set.univ)
    (h0 : crossingSet (Prod.fst : S × ℝ → S) c = ∅) :
    IsCoreSystem (J.prod 𝓘(ℝ, ℝ)) (fun i t => ((c i t).1, (0 : ℝ))) ∧
      coreSpan o R A c = coreSpan o R A fun i t => ((c i t).1, (0 : ℝ)) := by
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) ∞ fun t => ((c i t).1, (0 : ℝ)) :=
    fun i => (contMDiff_fst.comp (hc.1 i)).prodMk contMDiff_const
  have hper : ∀ i s, ((c i (s + 1)).1, (0 : ℝ)) = ((c i s).1, (0 : ℝ)) := fun i s => by
    rw [hc.2.1 i s]
  have hint : ∀ i s, (J.prod 𝓘(ℝ, ℝ)).IsInteriorPoint ((c i s).1, (0 : ℝ)) := by
    intro i s
    have h1 : c i s ∈ (J.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) := hc.2.2.2.2 i s
    rw [ModelWithCorners.interior_prod] at h1
    show ((c i s).1, (0 : ℝ)) ∈ (J.prod 𝓘(ℝ, ℝ)).interior (S × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨h1.1, BoundarylessManifold.isInteriorPoint⟩
  exact ⟨isCoreSystem_of_proj_eq hp hreg h0 hsm hper hint fun _ _ => rfl,
    coreSpan_eq_of_proj_eq hp R A hc hreg h0 hsm hper hint fun _ _ => rfl⟩

end Product

end Skein.Fibred
