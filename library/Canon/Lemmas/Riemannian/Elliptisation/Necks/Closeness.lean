/-
Metrics close to the round cylinder have Ricci tensors close to that of the cylinder.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Geometrisation.CurvatureLimit

/-!
# Metrics close to the cylinder

A metric on an open set of punctured space is `ε`-close to the cylinder when it and its first two
derivatives are, measured in the units of the radius, so that the condition is invariant under
dilations. The Ricci tensors of such metrics tend to that of the cylinder, uniformly.

* `Riemannian.TendstoJetTwo`: convergence of maps with two derivatives at moving points.
* `Riemannian.IsMetricOn.tendsto_ricci`: the Ricci tensor is continuous in the `C²` topology.
* `Riemannian.Neck.valueDist`, `Riemannian.Neck.derivDist`, `Riemannian.Neck.secondDerivDist`: the
  distances of the values and of the first and second derivatives of two maps at a point.
* `Riemannian.Neck.IsNearCylinder`: `ε`-closeness, with `IsNearCylinder.abs_sub_le`.
* `Riemannian.Neck.exists_ricci_close`: the uniform closeness of Ricci tensors.
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 6

namespace Riemannian

/-- The maps `G i` and their first two derivatives at the points `y i` tend to those of `g` at
`y₀`. It is a structure over general spaces, so that its uses at spaces of bilinear forms do not
compare the normed structures of iterated operator spaces. -/
structure TendstoJetTwo {X F ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : Filter ι) (G : ι → X → F) (y : ι → X)
    (g : X → F) (y₀ : X) : Prop where
  value : Tendsto (fun i => G i (y i)) l (𝓝 (g y₀))
  deriv : Tendsto (fun i => fderiv ℝ (G i) (y i)) l (𝓝 (fderiv ℝ g y₀))
  secondDeriv : Tendsto (fun i => fderiv ℝ (fderiv ℝ (G i)) (y i)) l
    (𝓝 (fderiv ℝ (fderiv ℝ g) y₀))

namespace IsMetricOn

variable {n : ℕ} {ι : Type*} {l : Filter ι}

/-- **The Ricci tensor is continuous in the `C²` topology**: if the metrics `G i` and their first
two derivatives converge at the points `y i` to those of `g` at `y₀`, then so do the Ricci
tensors on convergent vectors. -/
theorem tendsto_ricci {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {G : ι → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {V : ι → Set (EuclideanSpace ℝ (Fin n))} {y : ι → EuclideanSpace ℝ (Fin n)}
    {y₀ : EuclideanSpace ℝ (Fin n)} (hG : ∀ᶠ i in l, IsMetricOn (G i) (V i) ∧ y i ∈ V i)
    (hg : IsMetricOn g U) (hy : y₀ ∈ U) (h : TendstoJetTwo l G y g y₀)
    {v w : ι → EuclideanSpace ℝ (Fin n)} {v₀ w₀ : EuclideanSpace ℝ (Fin n)}
    (hv : Tendsto v l (𝓝 v₀)) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => ricci (G i) (y i) (v i) (w i)) l (𝓝 (ricci g y₀ v₀ w₀)) := by
  have hD : ∀ {a b c : ι → EuclideanSpace ℝ (Fin n)} {a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n)},
      Tendsto a l (𝓝 a₀) → Tendsto b l (𝓝 b₀) → Tendsto c l (𝓝 c₀) →
      Tendsto (fun i => fderiv ℝ (G i) (y i) (a i) (b i) (c i)) l
        (𝓝 (fderiv ℝ g y₀ a₀ b₀ c₀)) :=
    fun ha hb hc => tendsto_clm_apply₂ (tendsto_clm_apply h.deriv ha) hb hc
  have hDD : ∀ {a b c d : ι → EuclideanSpace ℝ (Fin n)} {a₀ b₀ c₀ d₀ : EuclideanSpace ℝ (Fin n)},
      Tendsto a l (𝓝 a₀) → Tendsto b l (𝓝 b₀) → Tendsto c l (𝓝 c₀) → Tendsto d l (𝓝 d₀) →
      Tendsto (fun i => fderiv ℝ (fderiv ℝ (G i)) (y i) (a i) (b i) (c i) (d i)) l
        (𝓝 (fderiv ℝ (fderiv ℝ g) y₀ a₀ b₀ c₀ d₀)) :=
    fun ha hb hc hd => tendsto_clm_apply₂ (tendsto_clm_apply₂ h.secondDeriv ha hb) hc hd
  -- functionals converge when their values on the basis do
  have hlin : ∀ {L : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
      {L₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ},
      (∀ j : Fin n, Tendsto (fun i => L i (EuclideanSpace.single j 1)) l
        (𝓝 (L₀ (EuclideanSpace.single j 1)))) → Tendsto L l (𝓝 L₀) := by
    intro L L₀ h
    have e : ∀ T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
        T = ∑ j, T (EuclideanSpace.single j 1) • innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) := by
      intro T
      ext x
      conv_lhs => rw [← Coord.sum_smul_vec x]
      simp [EuclideanSpace.inner_single_left, mul_comm]
    rw [e L₀, funext fun i => e (L i)]
    exact tendsto_finsetSum _ fun j _ => (h j).smul_const _
  have hlower : ∀ {a b c : ι → EuclideanSpace ℝ (Fin n)} {a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n)},
      Tendsto a l (𝓝 a₀) → Tendsto b l (𝓝 b₀) → Tendsto c l (𝓝 c₀) →
      Tendsto (fun i => christoffelLower (G i) (y i) (a i) (b i) (c i)) l
        (𝓝 (christoffelLower g y₀ a₀ b₀ c₀)) := fun ha hb hc => by
    simp only [christoffelLower_eq]
    exact ((((hD ha hb hc).add (hD hb ha hc)).sub (hD hc ha hb))).div_const 2
  have hinv : Tendsto (fun i => (G i (y i)).inverse) l (𝓝 (g y₀).inverse) :=
    ((hg.isInvertible hy).contDiffAt_map_inverse (n := 0)).continuousAt.tendsto.comp h.value
  have hΓ : ∀ {a b : ι → EuclideanSpace ℝ (Fin n)} {a₀ b₀ : EuclideanSpace ℝ (Fin n)},
      Tendsto a l (𝓝 a₀) → Tendsto b l (𝓝 b₀) →
      Tendsto (fun i => christoffel (G i) (y i) (a i) (b i)) l
        (𝓝 (christoffel g y₀ a₀ b₀)) := fun ha hb =>
    tendsto_clm_apply hinv (hlin fun j => hlower ha hb tendsto_const_nhds)
  have hR : ∀ {a b c : ι → EuclideanSpace ℝ (Fin n)} {a₀ b₀ c₀ : EuclideanSpace ℝ (Fin n)},
      Tendsto a l (𝓝 a₀) → Tendsto b l (𝓝 b₀) → Tendsto c l (𝓝 c₀) →
      Tendsto (fun i => curvature (G i) (y i) (a i) (b i) (c i)) l
        (𝓝 (curvature g y₀ a₀ b₀ c₀)) := by
    intro a b c a₀ b₀ c₀ ha hb hc
    have hL : Tendsto (fun i => G i (y i) (curvature (G i) (y i) (a i) (b i) (c i))) l
        (𝓝 (g y₀ (curvature g y₀ a₀ b₀ c₀))) := by
      refine hlin fun j => ?_
      rw [hg.apply_curvature_eq hy]
      refine Tendsto.congr' (hG.mono fun i hi => (hi.1.apply_curvature_eq hi.2 _ _ _ _).symm) ?_
      exact (((((hDD ha hb hc tendsto_const_nhds).add (hDD ha hc hb tendsto_const_nhds)).sub
        (hDD ha tendsto_const_nhds hb hc)).div_const 2).sub
          (hD ha (hΓ hb hc) tendsto_const_nhds)).sub
        (((((hDD hb ha hc tendsto_const_nhds).add (hDD hb hc ha tendsto_const_nhds)).sub
          (hDD hb tendsto_const_nhds ha hc)).div_const 2).sub
          (hD hb (hΓ ha hc) tendsto_const_nhds)) |>.add
        (hlower ha (hΓ hb hc) tendsto_const_nhds) |>.sub
        (hlower hb (hΓ ha hc) tendsto_const_nhds)
    have hfin := tendsto_clm_apply hinv hL
    rw [(hg.isInvertible hy).inverse_apply_self] at hfin
    exact Tendsto.congr' (hG.mono fun i hi => (hi.1.isInvertible hi.2).inverse_apply_self _) hfin
  unfold ricci
  exact tendsto_finsetSum _ fun j _ =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) j).continuous.tendsto _).comp
      (hR tendsto_const_nhds hv hw)

end IsMetricOn

namespace Neck

open Surgery (cylinder)

private abbrev E := EuclideanSpace ℝ (Fin 3)

section Dist

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The distance of the values of two maps at a point. It and the two distances of derivatives are
definitions, so that their uses at spaces of bilinear forms do not compare the normed structures
of iterated operator spaces. -/
noncomputable def valueDist (f g : E → F) (x : E) : ℝ :=
  ‖f x - g x‖

/-- The distance of the derivatives of two maps at a point. -/
noncomputable def derivDist (f g : E → F) (x : E) : ℝ :=
  ‖fderiv ℝ f x - fderiv ℝ g x‖

/-- The distance of the second derivatives of two maps at a point. -/
noncomputable def secondDerivDist (f g : E → F) (x : E) : ℝ :=
  ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x‖

/-- A smooth map tends to itself with two derivatives along a convergent sequence of points. -/
theorem tendstoJetTwo_const {ι : Type*} {l : Filter ι} {g : E → F} {z : ι → E} {z₀ : E}
    (hg : ContDiffAt ℝ ∞ g z₀) (hz : Tendsto z l (𝓝 z₀)) :
    TendstoJetTwo l (fun _ => g) z g z₀ :=
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) z₀ := hg.fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ g)) z₀ := h1.fderiv_right (by simp)
  ⟨hg.continuousAt.tendsto.comp hz, h1.continuousAt.tendsto.comp hz,
    h2.continuousAt.tendsto.comp hz⟩

theorem derivDist_nonneg (f g : E → F) (x : E) : 0 ≤ derivDist f g x := norm_nonneg _

theorem secondDerivDist_nonneg (f g : E → F) (x : E) : 0 ≤ secondDerivDist f g x := norm_nonneg _

/-- The iterated derivatives of a difference of smooth maps have the three distances as norms. -/
theorem norm_iteratedFDeriv_sub_eq_dist {f g : E → F} {s : Set E} (hs : IsOpen s) {z : E}
    (hz : z ∈ s) (hf : ∀ w ∈ s, ContDiffAt ℝ ∞ f w) (hg : ∀ w ∈ s, ContDiffAt ℝ ∞ g w) :
    ‖iteratedFDeriv ℝ 0 (fun w => f w - g w) z‖ = valueDist f g z ∧
      ‖iteratedFDeriv ℝ 1 (fun w => f w - g w) z‖ = derivDist f g z ∧
      ‖iteratedFDeriv ℝ 2 (fun w => f w - g w) z‖ = secondDerivDist f g z := by
  have hd : ∀ w ∈ s, fderiv ℝ (fun w => f w - g w) w = fderiv ℝ f w - fderiv ℝ g w := fun w hw =>
    fderiv_fun_sub ((hf w hw).differentiableAt (by simp)) ((hg w hw).differentiableAt (by simp))
  refine ⟨norm_iteratedFDeriv_zero, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_one, hd z hz, derivDist]
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one,
      (eventuallyEq_of_mem (hs.mem_nhds hz) hd).fderiv_eq,
      fderiv_fun_sub (((hf z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
        (((hg z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)), secondDerivDist]

/-- Maps whose distances with two derivatives from a smooth one tend to zero tend to it with two
derivatives along a convergent sequence of points. -/
theorem tendstoJetTwo_of_dist {ι : Type*} {l : Filter ι} {f : ι → E → F} {g : E → F}
    {z : ι → E} {z₀ : E} {e : ι → ℝ} (hg : ContDiffAt ℝ ∞ g z₀) (hz : Tendsto z l (𝓝 z₀))
    (he : Tendsto e l (𝓝 0)) (h0 : ∀ i, valueDist (f i) g (z i) ≤ e i)
    (h1 : ∀ i, derivDist (f i) g (z i) ≤ e i) (h2 : ∀ i, secondDerivDist (f i) g (z i) ≤ e i) :
    TendstoJetTwo l f z g z₀ := by
  obtain ⟨g0, g1, g2⟩ := tendstoJetTwo_const (l := l) hg hz
  exact ⟨by simpa using (squeeze_zero_norm h0 he).add g0,
    by simpa using (squeeze_zero_norm h1 he).add g1,
    by simpa using (squeeze_zero_norm h2 he).add g2⟩

end Dist

/-- The metric `G` is `ε`-close to the cylinder on `U` with two derivatives, in the units of the
radius. -/
structure IsNearCylinder (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (ε : ℝ) : Prop where
  isMetricOn : IsMetricOn G U
  ne_zero : ∀ x ∈ U, x ≠ 0
  close₀ : ∀ x ∈ U, ‖x‖ ^ 2 * valueDist G cylinder x ≤ ε
  close₁ : ∀ x ∈ U, ‖x‖ ^ 3 * derivDist G cylinder x ≤ ε
  close₂ : ∀ x ∈ U, ‖x‖ ^ 4 * secondDerivDist G cylinder x ≤ ε

/-- A metric `ε`-close to the cylinder differs from it on a vector by at most `ε / 2` times the
squared length in the cylinder. -/
theorem IsNearCylinder.abs_sub_le {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {ε : ℝ}
    (h : IsNearCylinder G U ε) {x : E} (hx : x ∈ U) (u : E) :
    |G x u u - cylinder x u u| ≤ ε / 2 * cylinder x u u := by
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (h.ne_zero x hx)
  have h1 : ‖G x - cylinder x‖ ≤ ε / ‖x‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h.close₀ x hx
  have h2 := (G x - cylinder x).le_opNorm₂ u u
  rw [Real.norm_eq_abs] at h2
  simp only [sub_apply] at h2
  calc |G x u u - cylinder x u u| ≤ ‖G x - cylinder x‖ * ‖u‖ * ‖u‖ := h2
    _ ≤ ε / ‖x‖ ^ 2 * ‖u‖ * ‖u‖ := by gcongr
    _ = ε / 2 * cylinder x u u := by
      rw [Surgery.cylinder_apply, real_inner_self_eq_norm_sq]
      field_simp

/-- A dilation pulls a metric back to one whose derivatives are scaled. -/
theorem fderiv_comp_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {r c : ℝ} {z : E} (hf : DifferentiableAt ℝ f (r • z)) :
    fderiv ℝ (fun w => c • f (r • w)) z = (c * r) • fderiv ℝ f (r • z) := by
  have h : HasFDerivAt (fun w : E => r • w) (r • ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).const_smul r
  have h2 : HasFDerivAt (fun w => f (r • w))
      ((fderiv ℝ f (r • z)).comp (r • ContinuousLinearMap.id ℝ E)) z := hf.hasFDerivAt.comp z h
  rw [(h2.fun_const_smul c).fderiv]
  ext u
  simp [smul_smul]

/-- The norm of the difference of two scalings. -/
theorem norm_smul_sub_smul {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {c : ℝ}
    (hc : 0 ≤ c) (A B : F) : ‖c • A - c • B‖ = c * ‖A - B‖ := by
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]

/-- The Ricci form is homogeneous of degree two. -/
theorem ricci_smul_smul {g : E → E →L[ℝ] E →L[ℝ] ℝ} {W : Set E} (hg : IsMetricOn g W) {y : E}
    (hy : y ∈ W) (s : ℝ) (v : E) : ricci g y (s • v) (s • v) = s ^ 2 * ricci g y v v := by
  obtain ⟨L, hL⟩ : ∃ L : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E, ∀ a b c, curvature g y a b c = L a b c :=
    ⟨curvatureLM hg hy, fun _ _ _ => rfl⟩
  simp [ricci, hL, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A dilation by `r` scales the distances of two maps and of their derivatives: if `f'` and `g'`
are `r²` times `f` and `g` composed with it near `z`, their derivatives differ by `r³` and `r⁴`
times as much. -/
theorem dist_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' g g' : E → F}
    {s : Set E} (hs : IsOpen s) {r : ℝ} (hr : 0 ≤ r) {z : E} (hz : z ∈ s)
    (hf : ∀ w ∈ s, f' w = r ^ 2 • f (r • w)) (hg : ∀ w ∈ s, g' w = r ^ 2 • g (r • w))
    (hfd : ∀ w ∈ s, ContDiffAt ℝ ∞ f (r • w)) (hgd : ∀ w ∈ s, ContDiffAt ℝ ∞ g (r • w)) :
    valueDist f' g' z = r ^ 2 * valueDist f g (r • z) ∧
      derivDist f' g' z = r ^ 3 * derivDist f g (r • z) ∧
      secondDerivDist f' g' z = r ^ 4 * secondDerivDist f g (r • z) := by
  have h1 : ∀ {f f' : E → F}, (∀ w ∈ s, f' w = r ^ 2 • f (r • w)) →
      (∀ w ∈ s, ContDiffAt ℝ ∞ f (r • w)) →
      fderiv ℝ f' z = r ^ 3 • fderiv ℝ f (r • z) ∧
        fderiv ℝ (fderiv ℝ f') z = r ^ 4 • fderiv ℝ (fderiv ℝ f) (r • z) := by
    intro f f' h hd
    have h' : ∀ w ∈ s, fderiv ℝ f' w = r ^ 3 • fderiv ℝ f (r • w) := fun w hw => by
      rw [(eventuallyEq_of_mem (hs.mem_nhds hw) h).fderiv_eq, show r ^ 3 = r ^ 2 * r by ring]
      exact fderiv_comp_dilation ((hd w hw).differentiableAt (by simp))
    refine ⟨h' z hz, ?_⟩
    rw [(eventuallyEq_of_mem (hs.mem_nhds hz) h').fderiv_eq, show r ^ 4 = r ^ 3 * r by ring]
    exact fderiv_comp_dilation (((hd z hz).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp))
  rw [valueDist, valueDist, derivDist, derivDist, secondDerivDist, secondDerivDist, hf z hz,
    hg z hz, (h1 hf hfd).1, (h1 hg hgd).1, (h1 hf hfd).2, (h1 hg hgd).2,
    norm_smul_sub_smul (pow_nonneg hr 2), norm_smul_sub_smul (pow_nonneg hr 3),
    norm_smul_sub_smul (pow_nonneg hr 4)]
  exact ⟨rfl, rfl, rfl⟩

/-- The Ricci tensor under a dilation: if `H` is `r²` times the pull-back of `G` by `w ↦ r w`
near `z`, its Ricci form at `z` is that of `G` at `r z` on dilated vectors. -/
theorem ricci_dilation {G H : E → E →L[ℝ] E →L[ℝ] ℝ} {U V : Set E} (hH : IsMetricOn H V)
    (hG : IsMetricOn G U) {r : ℝ} {z : E} (hz : z ∈ V) (hrz : r • z ∈ U)
    (hHG : ∀ w ∈ V, ∀ p q, G (r • w) (r • p) (r • q) = H w p q) (a : E) :
    ricci H z a a = r ^ 2 * ricci G (r • z) a a := by
  have hdτ : ∀ w p : E, fderiv ℝ (fun w : E => r • w) w p = r • p := fun w p => by
    rw [fderiv_fun_const_smul differentiableAt_fun_id, fderiv_fun_id]
    rfl
  have hp : PullsBackNear H G (fun w : E => r • w) z :=
    (hH.isOpen.eventually_mem hz).mono fun w hw p q => by rw [hdτ, hdτ, hHG w hw]
  have e := ricci_pullback hH hG hz hrz (contDiffAt_id.const_smul r) hp a a
  rw [hdτ] at e
  rw [← e, ricci_smul_smul hG hrz]

/-- Rescaling to the unit sphere: a failure of closeness of Ricci tensors at some point gives one
at a unit point and a unit vector, for a metric as close to the cylinder there. -/
theorem IsNearCylinder.exists_unit_failure {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {ε δ : ℝ}
    (hG : IsNearCylinder G U ε) {x u : E} (hx : x ∈ U)
    (hu : δ * cylinder x u u < |ricci G x u u - ricci cylinder x u u|) :
    ∃ (H : E → E →L[ℝ] E →L[ℝ] ℝ) (V : Set E) (z a : E), IsMetricOn H V ∧ z ∈ V ∧ ‖z‖ = 1 ∧
      ‖a‖ = 1 ∧ valueDist H cylinder z ≤ ε ∧ derivDist H cylinder z ≤ ε ∧
      secondDerivDist H cylinder z ≤ ε ∧
      δ * 2 < |ricci H z a a - ricci cylinder z a a| := by
  have hxne : x ≠ 0 := hG.ne_zero x hx
  set r := ‖x‖ with hr'
  have hr : 0 < r := norm_pos_iff.2 hxne
  have hune : u ≠ 0 := by
    rintro rfl
    have e1 := ricci_smul_smul hG.isMetricOn hx 0 x
    have e2 := ricci_smul_smul isMetricOn_cylinder hxne 0 x
    rw [zero_smul, zero_pow two_ne_zero, zero_mul] at e1 e2
    simp [e1, e2] at hu
  set z : E := r⁻¹ • x with hz
  have hxz : r • z = x := by rw [hz, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hzn : ‖z‖ = 1 := by rw [hz, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hzne : z ≠ 0 := fun h => by simp [h] at hzn
  set V : Set E := (fun w : E => r • w) ⁻¹' U with hV
  set H : E → E →L[ℝ] E →L[ℝ] ℝ := fun w => r ^ 2 • G (r • w) with hH
  have hzV : z ∈ V := by
    show r • z ∈ U
    rw [hxz]
    exact hx
  have hVo : IsOpen V := hG.isMetricOn.isOpen.preimage (by fun_prop)
  have hHm : IsMetricOn H V :=
    { isOpen := hVo
      contDiffOn := (hG.isMetricOn.contDiffOn.comp (contDiff_id.const_smul r).contDiffOn
        fun _ hw => hw).const_smul _
      symm := fun w a b => by simp [H, hG.isMetricOn.symm _ a b]
      pos := fun w hw a ha => by
        simpa [H] using mul_pos (pow_pos hr 2) (hG.isMetricOn.pos _ hw a ha) }
  have hcyl : ∀ w : E, w ≠ 0 → cylinder w = r ^ 2 • cylinder (r • w) := fun w hw => by
    refine ContinuousLinearMap.ext fun p => ContinuousLinearMap.ext fun q => ?_
    have := cylinder_smul hw hr.ne' p q
    simp only [map_smul, smul_apply, smul_eq_mul] at this ⊢
    linarith
  obtain ⟨hd0, hd1, hd2⟩ := dist_dilation (f := G) (f' := H) (g := cylinder) (g' := cylinder)
    (s := V ∩ {0}ᶜ) (hVo.inter isOpen_compl_singleton) hr.le ⟨hzV, hzne⟩ (fun _ _ => rfl)
    (fun w hw => hcyl w hw.2) (fun w hw => hG.isMetricOn.contDiffAt hw.1)
    (fun w hw => isMetricOn_cylinder.contDiffAt (smul_ne_zero hr.ne' hw.2))
  refine ⟨H, V, z, ‖u‖⁻¹ • u, hHm, hzV, hzn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hune)]
  · rw [hd0, hxz]
    exact hG.close₀ x hx
  · rw [hd1, hxz]
    exact hG.close₁ x hx
  · rw [hd2, hxz]
    exact hG.close₂ x hx
  have e1 := ricci_dilation hHm hG.isMetricOn hzV hzV
    (fun w _ p q => by simp [H]; ring) (‖u‖⁻¹ • u)
  have e2 := ricci_dilation isMetricOn_cylinder isMetricOn_cylinder hzne
    (smul_ne_zero hr.ne' hzne) (fun w hw p q => cylinder_smul hw hr.ne' p q) (‖u‖⁻¹ • u)
  simp only [hxz] at e1 e2
  rw [e1, e2, ricci_smul_smul hG.isMetricOn hx, ricci_smul_smul isMetricOn_cylinder hxne,
    ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hsp : 0 < r * ‖u‖⁻¹ := mul_pos hr (inv_pos.2 (norm_pos_iff.2 hune))
  calc δ * 2 = (r * ‖u‖⁻¹) ^ 2 * (δ * cylinder x u u) := by
        rw [Surgery.cylinder_apply, real_inner_self_eq_norm_sq, hr']
        field_simp [hr.ne', norm_ne_zero_iff.2 hune]
    _ < _ := mul_lt_mul_of_pos_left hu (pow_pos hsp 2)

/-- The Ricci forms of metrics that approach a metric with two derivatives at convergent points
approach that of the metric. -/
theorem tendsto_ricci_sub {ι : Type*} {l : Filter ι} {g : E → E →L[ℝ] E →L[ℝ] ℝ} {W : Set E}
    (hg : IsMetricOn g W) {H : ι → E → E →L[ℝ] E →L[ℝ] ℝ} {V : ι → Set E} {z a : ι → E} {z₀ a₀ : E}
    {e : ι → ℝ} (hH : ∀ᶠ i in l, IsMetricOn (H i) (V i) ∧ z i ∈ V i ∧ z i ∈ W) (hz₀ : z₀ ∈ W)
    (hz : Tendsto z l (𝓝 z₀)) (ha : Tendsto a l (𝓝 a₀)) (he : Tendsto e l (𝓝 0))
    (h0 : ∀ i, valueDist (H i) g (z i) ≤ e i) (h1 : ∀ i, derivDist (H i) g (z i) ≤ e i)
    (h2 : ∀ i, secondDerivDist (H i) g (z i) ≤ e i) :
    Tendsto (fun i => ricci (H i) (z i) (a i) (a i) - ricci g (z i) (a i) (a i)) l (𝓝 0) := by
  have hlimH := IsMetricOn.tendsto_ricci (G := H) (V := V) (y := z)
    (hH.mono fun i hi => ⟨hi.1, hi.2.1⟩) hg hz₀
    (tendstoJetTwo_of_dist (hg.contDiffAt hz₀) hz he h0 h1 h2) ha ha
  have hlimg := IsMetricOn.tendsto_ricci (G := fun _ => g) (V := fun _ => W) (y := z)
    (hH.mono fun i hi => ⟨hg, hi.2.2⟩) hg hz₀
    (tendstoJetTwo_const (hg.contDiffAt hz₀) hz) ha ha
  simpa using hlimH.sub hlimg

/-- **Metrics close to the cylinder have Ricci tensors close to that of the cylinder.** -/
theorem exists_ricci_close {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ (G : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E), IsNearCylinder G U ε →
      ∀ x ∈ U, ∀ u, |ricci G x u u - ricci cylinder x u u| ≤ δ * cylinder x u u := by
  by_contra hcon
  push Not at hcon
  choose G U hG x hx u hu using fun k : ℕ =>
    hcon (1 / (k + 1)) Nat.one_div_pos_of_nat
  choose H V z a hHm hmem hzn han hb0 hb1 hb2 hbad using fun k =>
    (hG k).exists_unit_failure (hx k) (hu k)
  obtain ⟨⟨z₀, a₀⟩, hz₀, φ, hφ, hlim⟩ :=
    ((isCompact_sphere (0 : E) 1).prod (isCompact_sphere (0 : E) 1)).tendsto_subseq
      (x := fun k => (z k, a k)) fun k =>
        ⟨mem_sphere_zero_iff_norm.2 (hzn k), mem_sphere_zero_iff_norm.2 (han k)⟩
  have hz₀ne : z₀ ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.1 hz₀.1
  have hzne : ∀ k, z k ≠ 0 := fun k h => by simpa [h] using hzn k
  have hzl : Tendsto (fun k => z (φ k)) atTop (𝓝 z₀) := (continuous_fst.tendsto _).comp hlim
  have hal : Tendsto (fun k => a (φ k)) atTop (𝓝 a₀) := (continuous_snd.tendsto _).comp hlim
  have hε : Tendsto (fun k : ℕ => (1 : ℝ) / (φ k + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlim0 := tendsto_ricci_sub isMetricOn_cylinder (Filter.Eventually.of_forall fun k =>
    ⟨hHm (φ k), hmem (φ k), hzne (φ k)⟩) hz₀ne hzl hal hε (fun k => hb0 (φ k)) (fun k => hb1 (φ k))
    (fun k => hb2 (φ k))
  have := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := δ * 2)) hlim0.abs
    fun k => (hbad (φ k)).le
  rw [abs_zero] at this
  linarith

end Neck

end Riemannian
