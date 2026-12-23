/-
The chart of a line that slides slowly in the neck of a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckLengths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedHandle
import Canon.Lemmas.SeibergWitten.VortexSurface.GraphChart
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowGraph

/-!
# Charts of sliding lines

A line that slides in the neck of a handle sweeps out a holomorphic curve of a moving field. If the
line moves slowly, then this curve has coordinates in which the linearised equation is nearly that
of the lines that do not move.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.exists_neckChart`: **the chart of a line that
  moves slowly.**
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Slide

variable {E : Slide} {w d : ℝ}

private theorem hasDerivAt_curve (h : E.IsFlat w d) (s t : ℝ) :
    HasDerivAt (fun t => E.curve (s, t)) (fderiv ℝ E.curve (s, t) (0, 1)) t :=
  (h.contDiff_curve.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))

private theorem width_pos (h : E.IsFlat w d) (p : ℝ × ℝ) : 0 < E.width p := by
  linarith [abs_le.1 (h.abs_width_sub_le p.1 p.2)]

/-- The numbers of the slide along the line are smooth. -/
private theorem contDiff_line (h : E.IsFlat w d) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => E.slope p.1 p.2 + E.shear (E.curve p, p.2)) ∧
      ContDiff ℝ ∞ fun p : ℝ × ℝ => E.width (E.curve p, p.2) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (E.curve p, p.2) := h.contDiff_curve.prodMk contDiff_snd
  have h2 : (fun p : ℝ × ℝ => E.slope p.1 p.2) = fun p => fderiv ℝ E.curve p (0, 1) :=
    funext fun p => (hasDerivAt_curve h p.1 p.2).deriv
  exact ⟨(h2 ▸ (h.contDiff_curve.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).add
    (h.contDiff_shear.comp h1), h.contDiff_width.comp h1⟩

/-- The density of the line. -/
private def lineDensity (E : Slide) (p : ℝ × ℝ) : ℝ := E.density p.1 (E.curve p) p.2

private theorem lineDensity_pos (h : E.IsFlat w d) (p : ℝ × ℝ) : 0 < lineDensity E p := by
  have h1 := width_pos h (E.curve p, p.2)
  exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

private theorem contDiff_lineDensity (h : E.IsFlat w d) : ContDiff ℝ ∞ (lineDensity E) := by
  obtain ⟨h1, h2⟩ := contDiff_line h
  have h3 (p : ℝ × ℝ) : 0 < (E.slope p.1 p.2 + E.shear (E.curve p, p.2)) ^ 2 +
      E.width (E.curve p, p.2) ^ 2 := by
    have h3 := width_pos h (E.curve p, p.2)
    positivity
  exact (((h1.pow 2).add (h2.pow 2)).sqrt fun p => (h3 p).ne').inv fun p =>
    (Real.sqrt_pos.2 (h3 p)).ne'

/-- Off its inner part the line does not move. -/
private theorem eq_of_notMem_Icc (h : E.IsFlat w d) {t : ℝ} (ht : t ∉ Icc E.first E.last) (s : ℝ) :
    E.curve (s, t) = E.curve (0, t) ∧ fderiv ℝ E.curve (s, t) (1, 0) = 0 ∧
      E.slope s t = E.slope 0 t ∧ lineDensity E (s, t) = lineDensity E (0, t) := by
  have h1 : (fun t => E.curve (s, t)) =ᶠ[𝓝 t] fun t => E.curve (0, t) :=
    eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds ht) fun t ht => h.curve_eq s t ht
  have h2 : E.slope s t = E.slope 0 t := h1.deriv_eq
  refine ⟨h1.self_of_nhds, ?_, h2, ?_⟩
  · have h3 : HasDerivAt (fun s => E.curve (s, t)) (fderiv ℝ E.curve (s, t) (1, 0)) s :=
      (h.contDiff_curve.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    rw [← h3.deriv, show (fun s => E.curve (s, t)) = fun _ => E.curve (0, t) from
      funext fun s => h.curve_eq s t ht, deriv_const]
  · simp only [lineDensity, Slide.density, h2, h1.self_of_nhds]

variable {ρ : ℝ → ℝ} {ξ : ℂ → ℂ} {c α β : ℝ}

/-- The surface that a moving line sweeps out is smooth. -/
private theorem contDiff_sweep (h : E.IsFlat w d) (hρ : ContDiff ℝ ∞ ρ)
    (hξ : ∀ z, ξ z = (E.curve (ρ (c * z.im), α + β * z.re) : ℂ)) : ContDiff ℝ ∞ ξ := by
  rw [funext hξ]
  exact ofRealCLM.contDiff.comp (h.contDiff_curve.comp ((hρ.comp
    (contDiff_const.mul imCLM.contDiff)).prodMk (contDiff_const.add
      (contDiff_const.mul reCLM.contDiff))))

/-- The derivative of the surface that a moving line sweeps out. -/
private theorem fderiv_sweep (h : E.IsFlat w d) (hρ : ContDiff ℝ ∞ ρ)
    (hξ : ∀ z, ξ z = (E.curve (ρ (c * z.im), α + β * z.re) : ℂ)) (z a : ℂ) :
    let p := (ρ (c * z.im), α + β * z.re)
    fderiv ℝ ξ z a = (β * a.re * E.slope p.1 p.2 +
      c * a.im * (deriv ρ (c * z.im) * fderiv ℝ E.curve p (1, 0)) : ℝ) := by
  intro p
  have h1 : HasFDerivAt (fun z : ℂ => (ρ (c * z.im), α + β * z.re))
      ((deriv ρ (c * z.im) • c • imCLM).prod (β • reCLM)) z :=
    (HasDerivAt.comp_hasFDerivAt z (hρ.differentiable (by simp) _).hasDerivAt
      (imCLM.hasFDerivAt.const_mul c)).prodMk ((reCLM.hasFDerivAt.const_mul β).const_add α)
  have h2 := ofRealCLM.hasFDerivAt.comp z (HasFDerivAt.comp (g := E.curve) z
    (h.contDiff_curve.differentiable (by simp) p).hasFDerivAt h1)
  have h3 : (deriv ρ (c * z.im) * (c * a.im), β * a.re) =
      (deriv ρ (c * z.im) * (c * a.im)) • ((1 : ℝ), (0 : ℝ)) + (β * a.re) • (0, 1) := by simp
  rw [(h2.congr_of_eventuallyEq (.of_forall hξ)).fderiv, Slide.slope,
    (hasDerivAt_curve h p.1 p.2).deriv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ofRealCLM_apply,
    _root_.smul_apply, imCLM_apply, reCLM_apply, smul_eq_mul, h3, map_add, map_smul]
  push_cast
  ring

/-- The frame of the normal planes of the lines that do not move, and their equation. -/
private theorem exists_restFrame (h : E.IsFlat w d) {μ : ℝ} (hμ : 0 < μ) (α β σ c : ℝ) (u : ℂ) :
    ∃ D S : ℝ × ℝ → ℂ →L[ℝ] ℂ, ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ S ∧ ∀ (q : ℝ × ℝ) (b : ℂ),
      let t := α + β * q.2
      let f := lineDensity E (q.1, t)
      D q b = (u * b).re / (μ * f) + σ * (u * b).im / μ * I ∧
        S q b = σ * (c / μ * (deriv (fun t => lineDensity E (q.1, t)) t / f)) * I *
          (conj (u * b) / u) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, α + β * q.2) :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have h2 := (contDiff_lineDensity h).comp h1
  have h3 (q : ℝ × ℝ) : lineDensity E (q.1, α + β * q.2) ≠ 0 := (lineDensity_pos h _).ne'
  have h4 (s t : ℝ) : deriv (fun t => lineDensity E (s, t)) t =
      fderiv ℝ (lineDensity E) (s, t) (0, 1) :=
    (((contDiff_lineDensity h).differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  have h5 := (((contDiff_lineDensity h).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiff_const (c := ((0 : ℝ), (1 : ℝ))))).comp h1
  let P : ℂ →L[ℝ] ℂ := .mul ℝ ℂ u
  refine ⟨fun q => (μ * lineDensity E (q.1, α + β * q.2))⁻¹ • ofRealCLM.comp (reCLM.comp P) +
    (σ / μ) • (ContinuousLinearMap.mul ℝ ℂ I).comp (ofRealCLM.comp (imCLM.comp P)), fun q =>
    (σ * (c / μ * (fderiv ℝ (lineDensity E) (q.1, α + β * q.2) (0, 1) /
      lineDensity E (q.1, α + β * q.2)))) • (ContinuousLinearMap.mul ℝ ℂ (I / u)).comp
        (conjCLE.toContinuousLinearMap.comp P), ?_, ?_, fun q b => ⟨?_, ?_⟩⟩
  · exact (((contDiff_const.mul h2).inv fun q => mul_ne_zero hμ.ne' (h3 q)).smul
      contDiff_const).add contDiff_const
  · exact (contDiff_const.mul (contDiff_const.mul (h5.div h2 h3))).smul contDiff_const
  · simp [P]
    ring
  · rw [h4]
    simp [P]
    ring

/-- An affine function takes intervals to intervals. -/
private theorem exists_mem_iff {β : ℝ} (hβ : β ≠ 0) (α s t : ℝ) : ∃ a b : ℝ, ∀ x,
    (x ∈ Icc a b ↔ α + β * x ∈ Icc s t) ∧ (x ∈ Ioo a b ↔ α + β * x ∈ Ioo s t) := by
  rcases hβ.lt_or_gt with h | h
  · refine ⟨(t - α) / β, (s - α) / β, fun x => ⟨?_, ?_⟩⟩
    · rw [mem_Icc, mem_Icc, div_le_iff_of_neg h, le_div_iff_of_neg h, sub_le_iff_le_add',
        le_sub_iff_add_le', mul_comm x, and_comm]
    · rw [mem_Ioo, mem_Ioo, div_lt_iff_of_neg h, lt_div_iff_of_neg h, sub_lt_iff_lt_add',
        lt_sub_iff_add_lt', mul_comm x, and_comm]
  · refine ⟨(s - α) / β, (t - α) / β, fun x => ⟨?_, ?_⟩⟩
    · rw [mem_Icc, mem_Icc, div_le_iff₀ h, le_div_iff₀ h, sub_le_iff_le_add', le_sub_iff_add_le',
        mul_comm x]
    · rw [mem_Ioo, mem_Ioo, div_lt_iff₀ h, lt_div_iff₀ h, sub_lt_iff_lt_add', lt_sub_iff_add_lt',
        mul_comm x]

/-- The real and the imaginary part of the frame. -/
private theorem frame_eq_mk (x y μ f σ : ℝ) :
    (x / (μ * f) + σ * y / μ * I : ℂ) = ⟨x / (μ * f), σ * y / μ⟩ := by
  rw [mk_eq_add_mul_I]
  push_cast
  ring

end Slide

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The left multiplication by the field of a line that moves takes the line to the surface that it
sweeps out. -/
private theorem leftMul_eq_of_eq_smul (N : ExactField o) {v : M → Fin 3 → ℝ} {y : M}
    {v₀ Z : Fin 3 → ℝ} {l r κ : ℝ} (hv : v y = l • (v₀ + r • (Z ⨯₃ v₀))) :
    leftMul N.isFrame v y ((0, N.vector (κ • v₀) y) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      -(κ * l * (v₀ ⬝ᵥ v₀)) • ((1, r • N.vector Z y) : ℝ × EuclideanSpace ℝ (Fin 3)) +
        (l * r * (Z ⬝ᵥ v₀)) • ((0, N.vector (κ • v₀) y) : ℝ × EuclideanSpace ℝ (Fin 3)) := by
  have h1 : v y ⬝ᵥ (κ • v₀) = κ * l * (v₀ ⬝ᵥ v₀) := by
    rw [hv, smul_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_comm (Z ⨯₃ v₀), dot_cross_self]
    simp
    ring
  have h2 : v y ⨯₃ (κ • v₀) =
      -(κ * l * (v₀ ⬝ᵥ v₀)) • r • Z + (l * r * (Z ⬝ᵥ v₀)) • κ • v₀ := by
    rw [hv]
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, cross_self,
      cross_cross_eq_smul_sub_smul, zero_add]
    ext i
    simp
    ring
  refine (leftMul_apply N.isFrame v y _).trans (Prod.ext ?_ ?_)
  · change -(v y ⬝ᵥ N.coord y (N.vector (κ • v₀) y)) = _
    rw [N.coord_vector, h1]
    simp
  · change N.vector ((0 : ℝ) • v y + v y ⨯₃ N.coord y (N.vector (κ • v₀) y)) y = _
    rw [N.coord_vector, h2, zero_smul, zero_add]
    simp only [← N.coord_symm_apply, map_add, map_smul]
    rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of coordinates on the product. -/
private theorem mfderiv_neck_apply {n : ℂ × ℝ → M} {α β c : ℝ} {x : ℂ × ℂ}
    (hx : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (x.2, α + β * x.1.re)) (a : ℂ × ℂ) :
    (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun x : ℂ × ℂ => (c * x.1.im, n (x.2, α + β * x.1.re))) x a : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (c * a.1.im, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (x.2, α + β * x.1.re) (a.2, β * a.1.re)) := by
  have h1 : HasFDerivAt (fun x : ℂ × ℂ => c * x.1.im) (c • imCLM.comp (.fst ℝ ℂ ℂ)) x :=
    (imCLM.hasFDerivAt.comp x hasFDerivAt_fst).const_mul c
  have h2 : HasFDerivAt (fun x : ℂ × ℂ => (x.2, α + β * x.1.re))
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (β • reCLM.comp (.fst ℝ ℂ ℂ))) x :=
    hasFDerivAt_snd.prodMk (((reCLM.hasFDerivAt.comp x hasFDerivAt_fst).const_mul β).const_add α)
  exact congrArg (fun A : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => A a)
    (h1.hasMFDerivAt.prodMk (hx.hasMFDerivAt.comp x h2.hasMFDerivAt)).mfderiv

/-- **Surfaces in the coordinates of a neck**: here the surface is a graph, and `D` is a frame of
its normal planes. -/
private theorem exists_isSurfaceChart_graph {N : ExactField o} {n : ℂ × ℝ → M} {c α β K : ℝ}
    (hK : 0 ≤ K) {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℂ × ℂ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hJ : IsComplexChart N.isFrame v Ω (fun x => (c * x.1.im, n (x.2, α + β * x.1.re))) J)
    {O : Set ℂ} (hO : IsOpen O) {ξ : ℂ → ℂ} (hξ : ContDiff ℝ ∞ ξ) (hξΩ : ∀ z ∈ O, (z, ξ z) ∈ Ω)
    (hi : InjOn (fun z => (c * z.im, n (ξ z, α + β * z.re))) O)
    (hn : ∀ z ∈ O, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (ξ z, α + β * z.re))
    {D S : ℂ → ℂ →L[ℝ] ℂ} {m l : ℂ → ℂ} (hD : ContDiffOn ℝ ∞ D O) {G : ℂ × ℂ → ℝ × M}
    (hG : G = fun x => (c * x.1.im, n (ξ x.1 + D x.1 x.2, α + β * x.1.re)))
    (hGK : ∀ z ∈ O, ∀ (a : ℂ × ℂ) (r : ℝ) (u : Fin 3 → ℝ),
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) a : ℝ × EuclideanSpace ℝ (Fin 3)) =
        (r, N.vector u (G (z, 0)).2) →
      ‖a‖ ^ 2 ≤ K ^ 2 * (r ^ 2 + u ⬝ᵥ u) ∧ r ^ 2 + u ⬝ᵥ u ≤ K ^ 2 * ‖a‖ ^ 2)
    (h : ∀ z ∈ O, let T : ℂ × ℂ := (1, fderiv ℝ ξ z 1)
      let π (x : ℂ × ℂ) : ℂ := x.2 - fderiv ℝ ξ z x.1
      let j := J (z, ξ z)
      ∀ y : ℂ, D z (m z * (I * y)) = π (j (0, D z y)) - (j T).1.re • D z y ∧
        m z * (l z * y) = -(j T).1.im • y ∧
        D z (m z * S z y) = π (fderiv ℝ J (z, ξ z) (0, D z y) T + j (0, fderiv ℝ D z 1 y)) -
          fderiv ℝ D z (j T).1 y) :
    ∃ D' : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart N.isFrame v K O
        (fun z => (c * z.im, n (ξ z, α + β * z.re))) D' (fun z => .mul ℝ ℂ (m z * I))
        (fun z => .mul ℝ ℂ (m z * l z)) (fun z => m z • S z) ∧
      ∀ z ∈ O, ∀ b : ℂ, tangentVector N.frame (c * z.im, n (ξ z, α + β * z.re)) (D' z b) =
        ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (ξ z, α + β * z.re) (D z b, (0 : ℝ))) :
          ℝ × EuclideanSpace ℝ (Fin 3)) := by
  have h1 (z) (hz : z ∈ O) : (z, ξ z + D z 0) ∈ Ω := by simpa using hξΩ z hz
  have h2 (z) (hz : z ∈ O) : HasFDerivAt (fun x : ℂ × ℂ => (x.1, ξ x.1 + D x.1 x.2))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((fderiv ℝ ξ z).comp (.fst ℝ ℂ ℂ) +
        (D z).comp (.snd ℝ ℂ ℂ))) (z, 0) := by
    have h2 : HasFDerivAt ξ (fderiv ℝ ξ z) ((z, 0) : ℂ × ℂ).1 :=
      (hξ.differentiable (by simp) z).hasFDerivAt
    have h3 : HasFDerivAt D (fderiv ℝ D z) ((z, 0) : ℂ × ℂ).1 :=
      ((hD.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    refine (hasFDerivAt_fst.prodMk ((h2.comp (z, 0) hasFDerivAt_fst).add
      ((h3.comp (z, 0) hasFDerivAt_fst).clm_apply hasFDerivAt_snd))).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun a => Prod.ext (by simp) (by simp)
  have hG0 (z : ℂ) : G (z, 0) = (c * z.im, n (ξ z, α + β * z.re)) := by simp [hG]
  -- vectors across the surface
  have h3 (z) (hz : z ∈ O) (b : ℂ) :
      (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) ((0 : ℂ), b) :
        ℝ × EuclideanSpace ℝ (Fin 3)) =
          (0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (ξ z, α + β * z.re) (D z b, (0 : ℝ))) := by
    have h3 := hJ.mfderiv_comp (H := fun x : ℂ × ℂ => (x.1, ξ x.1 + D x.1 x.2)) (h1 z hz)
      (h2 z hz).differentiableAt (0, b)
    have h4 : ξ z + D z 0 = ξ z := by simp
    rw [(h2 z hz).fderiv] at h3
    rw [hG]
    refine h3.trans ((congrArg (fun y : ℂ => (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun x : ℂ × ℂ => (c * x.1.im, n (x.2, α + β * x.1.re))) (z, y)
        (0, fderiv ℝ ξ z 0 + D z b) : ℝ × EuclideanSpace ℝ (Fin 3))) h4).trans
          ((mfderiv_neck_apply (hn z hz) _).trans ?_))
    exact congrArg₂ (fun (r : ℝ) (y : ℂ × ℝ) => ((r, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n
      (ξ z, α + β * z.re) y) : ℝ × EuclideanSpace ℝ (Fin 3))) (by simp) (by simp)
  have hDi (z) (hz : z ∈ O) : Function.Injective (D z) := by
    refine (injective_iff_map_eq_zero _).2 fun b hb => ?_
    have h4 : (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (ξ z, α + β * z.re) (D z b, (0 : ℝ)) :
        EuclideanSpace ℝ (Fin 3)) = N.vector 0 (G (z, 0)).2 := by
      rw [hb, ← N.coord_symm_apply, map_zero]
      exact map_zero (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n (ξ z, α + β * z.re))
    have h5 := (hGK z hz (0, b) 0 0 ((h3 z hz b).trans (Prod.ext rfl h4))).1
    rw [dotProduct_zero, zero_pow two_ne_zero, add_zero, mul_zero] at h5
    simpa using norm_le_zero_iff.1 (sq_nonpos_iff _ |>.1 h5).le
  obtain ⟨J', hJ', hJ''⟩ := hJ.exists_graph hO hξ.contDiffOn hD hDi
  replace hJ' : IsComplexChart N.isFrame v _ G J' := hG ▸ hJ'
  obtain ⟨D', hD1, hD2⟩ := N.exists_isSurfaceChart hJ' hK hO (fun z hz => ⟨hz, h1 z hz⟩)
    (hi.congr fun z _ => (hG0 z).symm) hGK
  refine ⟨D', hD1.congr fun z hz => ⟨(hG0 z).symm, rfl, ContinuousLinearMap.ext fun b => ?_,
    ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_⟩, fun z hz b => ?_⟩
  · exact hDi z hz (by simpa [mul_assoc] using (h z hz b).1.trans (hJ'' z hz (hξΩ z hz) b).1.symm)
  · simpa [mul_assoc] using (h z hz b).2.1.trans (hJ'' z hz (hξΩ z hz) b).2.1.symm
  · exact hDi z hz (by simpa using (h z hz b).2.2.trans (hJ'' z hz (hξΩ z hz) b).2.2.symm)
  · rw [← hG0]
    exact (hD2 z hz b).symm.trans (h3 z hz b)

end Chart

section Line

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {k : Fin g ⊕ Fin g} {E : Slide}
  {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o} {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ}
  {ζ : ℝ} {Γ : ℝ → ℝ → ExactField o}

namespace AlignedField

/-- Lengths in the neck. -/
private theorem HasNeckMetric.injective {r : ℝ} {G : ExactField o} (h : N.HasNeckMetric k E r G)
    (hμ : 0 < μ) {p : ℂ × ℝ} (ht : p.2 ∈ Ioo 0 d) (hp : |p.1.im| < r)
    (hw : E.width (p.1.re, p.2) ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) p) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  have h1 := h p.1 p.2 ht hp q 0 (hq.trans (by simp [ExactField.vector]))
  rw [dotProduct_zero, eq_comm, mul_eq_zero_iff_left (by positivity)] at h1
  have h2 := sq_nonneg ((q.1.re + E.shear (p.1.re, p.2) * q.2) / E.width (p.1.re, p.2))
  have h3 : q.1.im = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg q.2, sq_nonneg q.1.im])
  have h4 : q.2 = 0 := sq_eq_zero_iff.1 (by linarith [sq_nonneg q.2, sq_nonneg q.1.im])
  have h5 : q.1.re = 0 := by simpa [h3, h4, hw] using h1
  exact Prod.ext (Complex.ext h5 h3) h4

/-- **The surface that a moving line sweeps out is holomorphic.** -/
private theorem IsSlide.apply_snd_eq (h : N.IsSlide k E Θ Kf) (hμ : 0 < μ)
    (hE : 3 / 4 + ζ ≤ E.first ∧ E.last + ζ ≤ d - 3 / 4)
    (hn : n = fun p => N.neck k (p.1 + E.curve (0, p.2), p.2))
    (hZ : IsSlidingLine Kf Θ Z n E.first E.last ζ)
    (hΓ : IsSpeedFamily Kf Θ Z n E.first E.last ζ Γ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    {c₁ α β : ℝ} (hβ : β ≠ 0) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) {v' : ℝ → M → Fin 3 → ℝ}
    {Ω : Set (ℂ × ℂ)} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hJ : IsComplexChart (Kf 0).isFrame v' Ω
      (fun x => (c₁ * x.1.im, N.neck k (x.2, α + β * x.1.re))) J) {z : ℂ} {s r t l : ℝ}
    (hs : s = ρ (c₁ * z.im)) (hr : r = deriv ρ (c₁ * z.im)) (ht : t = α + β * z.re)
    (hz : (z, (E.curve (s, t) : ℂ)) ∈ Ω) (ht' : t ∈ Ioo (E.first - ζ) (E.last + ζ))
    (hl : l ≠ 0) (hv : (Γ s r).field (N.neck k ((E.curve (s, t) : ℂ), t)) =
      l • v' (c₁ * z.im) (N.neck k ((E.curve (s, t) : ℂ), t))) {ξ : ℂ →L[ℝ] ℂ}
    (hξ : HasFDerivAt (fun z : ℂ => (E.curve (ρ (c₁ * z.im), α + β * z.re) : ℂ)) ξ z) :
    let q := J (z, (E.curve (s, t) : ℂ)) (1, ξ 1)
    q.2 = ξ q.1 := by
  obtain ⟨r₁, hr₁, hm, hp⟩ := h.exists_pos
  have hf := h.isFlat
  have ht0 : t ∈ Ioo 0 d := ⟨by linarith [ht'.1, hE.1], by linarith [ht'.2, hE.2]⟩
  have hw (x : ℝ) : 0 < E.width (x, t) := by linarith [abs_le.1 (hf.abs_width_sub_le x t)]
  have hnd (x : ℝ) : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) ((x : ℂ), t) :=
    (N.contMDiffAt_neck k (q := ((x : ℂ), t)) ⟨ht0.1, ht0.2.le⟩ (by simp)
      (mem_ball_zero_iff.2 (hB _ (by simp) ⟨ht0.1.le, ht0.2.le⟩))).mdifferentiableAt (by simp)
  have hE1 := (hf.contDiff_curve.differentiable (by simp) (s, t)).hasFDerivAt
  -- the velocity of the line
  have hΘ (s : ℝ) : Θ s (n (0, t)) = N.neck k ((E.curve (s, t) : ℂ), t) := by
    obtain ⟨⟨y', hy', h1⟩, -⟩ := hp s (E.curve (0, t)) t ht0 (by simpa using hr₁)
    rw [hn]
    simp only [zero_add]
    rw [h1, hy' (by simp)]
    congr 2
    exact Complex.ext (by simp) (by simp)
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = fderiv ℝ E.curve (s, t) (1, 0) := ⟨_, rfl⟩
  have hp1 := (hp s (E.curve (s, t)) t ht0 (by simpa using hr₁)).2 (by simpa using hr₁)
  have hD1 := hm.injective hμ (p := ((E.curve (s, t) : ℂ), t)) ht0 (by simpa using hr₁) (hw _).ne'
  have hd1 := hnd (E.curve (s, t))
  have hΓ1 := (hΓ.field_eq s r t ht').1
  rw [hΘ s] at hΓ1
  set x₀ : ℝ := E.curve (s, t)
  set y := N.neck k ((x₀ : ℂ), t) with hy
  obtain ⟨D, hD⟩ : ∃ D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      D = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) ((x₀ : ℂ), t) := ⟨_, rfl⟩
  replace hD1 : Function.Injective D := hD ▸ hD1
  have hx₀ : HasDerivAt (fun s => ((E.curve (s, t) : ℂ), t)) ((e : ℂ), 0) s :=
    (HasDerivAt.ofReal_comp (he ▸ hE1.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))).prodMk (hasDerivAt_const s t)
  have hZ1 : D ((e : ℂ), 0) = (Kf 0).vector (Z s y) y := by
    have h1 : D ((e : ℂ), 0) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ s (n (0, t))) s (1 : ℝ) := by
      have h2 := ((hd1.hasMFDerivAt.comp s hx₀.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        (.of_forall hΘ)).mfderiv
      refine Eq.trans ?_ (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h2).symm
      exact (congrArg D (one_smul ℝ ((e : ℂ), (0 : ℝ))).symm).trans (hD ▸ rfl)
    exact h1.trans ((hZ.velocity_eq s (n (0, t))).trans
      (congrArg (fun y => ((Kf 0).vector (Z s y) y : EuclideanSpace ℝ (Fin 3))) (hΘ s)))
  -- the field along the line
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = (Kf s).field y := ⟨_, rfl⟩
  rw [← hv₀] at hp1 hΓ1
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, D ((E.slope s t : ℂ), 1) = (Kf 0).vector (κ • v₀) y := by
    have h1 : E.vector s ((x₀ : ℂ), t) =
        (E.width (x₀, t) * E.density s x₀ t) • ((E.slope s t : ℂ), (1 : ℝ)) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [Slide.vector]
      ring
    have h2 : E.density s x₀ t ≠ 0 := by
      have h2 := pow_pos (hw x₀) 2
      exact inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
    have h3 : zeroSign k / μ * (E.width (x₀, t) * E.density s x₀ t) ≠ 0 := by
      refine mul_ne_zero (div_ne_zero ?_ hμ.ne') (mul_ne_zero (hw x₀).ne' h2)
      rcases k with k | k <;> simp [zeroSign]
    refine ⟨(zeroSign k / μ * (E.width (x₀, t) * E.density s x₀ t))⁻¹, ?_⟩
    have h4 (a : Fin 3 → ℝ) : (Kf s).vector a y = (Kf 0).vector a y := by
      simp only [ExactField.vector, h.frame_eq s]
    have h5 : (show EuclideanSpace ℝ (Fin 3) from (Kf 0).vector v₀ y) =
        (zeroSign k / μ) • D (E.vector s ((x₀ : ℂ), t)) := (h4 v₀).symm.trans (hD ▸ hp1)
    rw [h1, map_smul, smul_smul] at h5
    rw [← ExactField.coord_symm_apply, map_smul, ExactField.coord_symm_apply]
    exact (eq_inv_smul_iff₀ h3).2 h5.symm
  -- the derivative of the surface
  have hξ1 : ξ 1 = ((β * E.slope s t : ℝ) : ℂ) ∧ ξ I = ((c₁ * r * e : ℝ) : ℂ) := by
    have h1 (a : ℂ) := fderiv_sweep (c := c₁) (α := α) (β := β) hf hρ (fun z => rfl) z a
    simp only [hξ.fderiv, ← hs, ← hr, ← ht, ← he] at h1
    refine ⟨(h1 1).trans ?_, (h1 I).trans ?_⟩
    · simp
    · simp
      ring
  have hG (a : ℂ × ℂ) : (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun x : ℂ × ℂ => (c₁ * x.1.im, N.neck k (x.2, α + β * x.1.re))) (z, (x₀ : ℂ)) a :
        ℝ × EuclideanSpace ℝ (Fin 3)) = (c₁ * a.1.im, D (a.2, β * a.1.re)) := by
    subst ht
    rw [hD]
    exact mfderiv_neck_apply hd1 a
  -- the almost complex structure
  obtain ⟨l', hl'⟩ : ∃ l' : ℝ, v' (c₁ * z.im) y = l' • (v₀ + r • (Z s y ⨯₃ v₀)) := by
    set x := r • (Z s y ⨯₃ v₀)
    have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    refine ⟨(√(1 + x ⬝ᵥ x) * l)⁻¹, (eq_inv_smul_iff₀ (mul_ne_zero ?_ hl)).2 ?_⟩
    · exact (Real.sqrt_pos.2 (by linarith)).ne'
    · rw [← hΓ1, hv, smul_smul]
  set q := J (z, (x₀ : ℂ)) (1, ξ 1)
  obtain ⟨p, hp'⟩ : ∃ p : ℝ, p = β * κ * l' * (v₀ ⬝ᵥ v₀) := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = l' * r * (Z s y ⬝ᵥ v₀) := ⟨_, rfl⟩
  have h1 : ((Kf 0).vector ((β * κ) • v₀) y : EuclideanSpace ℝ (Fin 3)) = D (ξ 1, β) := by
    have h1 : (ξ 1, β) = β • ((E.slope s t : ℂ), (1 : ℝ)) := by simp [hξ1.1]
    rw [h1, map_smul, hκ, ← ExactField.coord_symm_apply, ← ExactField.coord_symm_apply, mul_smul,
      map_smul]
    rfl
  have h2 : ((c₁ * q.1.im, D (q.2, β * q.1.re)) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      -p • (1, r • D ((e : ℂ), 0)) + m • (0, D (ξ 1, β)) := by
    rw [← hG q, hZ1, ← h1, hp', hm']
    refine (hJ.leftMul_apply (z, (x₀ : ℂ)) hz (1, ξ 1)).symm.trans (Eq.trans ?_
      (leftMul_eq_of_eq_smul (Kf 0) hl'))
    exact congrArg₂ (fun y => leftMul (Kf 0).isFrame (v' (c₁ * z.im)) y)
      (by rw [hy, ht] : N.neck k ((x₀ : ℂ), α + β * z.re) = y) ((hG (1, ξ 1)).trans
        (Prod.ext (by simp) ((congrArg D (by simp)).trans h1.symm)))
  have h3 := congrArg Prod.fst h2
  have h4 : (q.2, β * q.1.re) = -p • r • ((e : ℂ), (0 : ℝ)) + m • (ξ 1, β) := by
    refine hD1 ((congrArg Prod.snd h2).trans ?_)
    rw [map_add, map_smul, map_smul, map_smul]
    rfl
  have h5 : q.1.re = m := mul_left_cancel₀ hβ ((congrArg Prod.snd h4).trans (by simp [mul_comm]))
  have h6 : c₁ * q.1.im = -p := h3.trans (by simp)
  have h7 : q.1 = q.1.re • 1 + q.1.im • I := by simp
  change q.2 = ξ q.1
  have h8 : q.2 = -p • r • (e : ℂ) + m • ξ 1 := congrArg Prod.fst h4
  rw [h7, map_add, map_smul, map_smul, h8, hξ1.2, h5, ← h6, add_comm]
  congr 1
  simp
  ring

end AlignedField

end Line

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}

/-- **The chart of a line that moves slowly**, in the neck of a handle. -/
theorem AlignedField.IsSlide.exists_neckChart {F : PlugField o ι a b c thin T L} {A : Set M}
    {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
    {N : AlignedField F A H P ν ε δ μ B} (hμ : 0 < μ) (hε : ε ∈ Ioc 0 (1 / 4)) {E : Slide}
    {k : Fin g ⊕ Fin g} {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {Kf : ℝ → ExactField o}
    (h : N.IsSlide k E Θ Kf) {n : ℂ × ℝ → M} {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
    {Γ : ℝ → ℝ → ExactField o} (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hE : 3 / 4 + ζ ≤ E.first ∧ E.last + ζ ≤ d - 3 / 4)
    (hn : n = fun p => N.neck k (p.1 + E.curve (0, p.2), p.2))
    (hZ : IsSlidingLine Kf Θ Z n E.first E.last ζ)
    (hΓ : IsSpeedFamily Kf Θ Z n E.first E.last ζ Γ)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hB' : H.radius (d + 1) + 1 ≤ B) {u : ℂ} (hu : u ≠ 0) {K : ℝ} (hK : ‖u‖ ≤ K ∧ ‖u‖⁻¹ ≤ K)
    {η : ℝ} (hη : 0 < η) :
    ∃ η' > 0, ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c →
      (∀ t, c t ∈ Icc 0 1 ∧ |deriv c t| ≤ η' ∧ |deriv (deriv c) t| ≤ η') →
      let c₁ : ℝ := 1 - 2 * ε
      let O : Set ℂ := {z | N.neckTime k z ∈ Ioo (1 / 2) (d - 1 / 2)}
      let F₂ (z : ℂ) : ℝ × M :=
        (c₁ * z.im, N.neck k (E.curve (c (c₁ * z.im), N.neckTime k z), N.neckTime k z))
      ∀ {v' : ℝ → M → Fin 3 → ℝ}, (∀ t y, v' t y ⬝ᵥ v' t y = 1) →
      (∀ z ∈ O, ∀ᶠ p in 𝓝 (F₂ z), ∃ k : ℝ, 0 < k ∧
        (Γ (c p.1) (deriv c p.1)).field p.2 = k • v' p.1 p.2) →
      ∃ (E₂ : ℂ → ℂ →L[ℝ] ℍ[ℝ]) (M₂ N₂ : ℂ → ℂ) (S₂ : ℂ → ℂ →L[ℝ] ℂ), ContDiffOn ℝ ∞ M₂ O ∧
        ContDiffOn ℝ ∞ N₂ O ∧ ContDiffOn ℝ ∞ S₂ O ∧
        IsSurfaceChart (Kf 0).isFrame v' (8 * K) O F₂ E₂ (fun z => .mul ℝ ℂ (M₂ z * I))
          (fun z => .mul ℝ ℂ (M₂ z * N₂ z)) (fun z => M₂ z • S₂ z) ∧
        ∀ z ∈ O, let s := c (c₁ * z.im)
          let t := N.neckTime k z
          let x := E.curve (s, t)
          let f (t : ℝ) : ℝ := E.density s (E.curve (s, t)) t
          ‖M₂ z - 1‖ ≤ η ∧ ‖fderiv ℝ N₂ z I‖ ≤ η ∧
          ‖N₂ z + √(((E.slope s t + E.shear (x, t)) / E.width (x, t)) ^ 2 + 1)‖ ≤ η ∧
          (∀ b, ‖S₂ z b - zeroSign k * (c₁ / μ * (deriv f t / f t)) * I * (conj (u * b) / u)‖ ≤
            η * ‖b‖) ∧
          (t ∉ Icc (3 / 4) (d - 3 / 4) ∨
            deriv c (c₁ * z.im) = 0 ∧ deriv (deriv c) (c₁ * z.im) = 0 → M₂ z = 1 ∧
            N₂ z = -√(((E.slope s t + E.shear (x, t)) / E.width (x, t)) ^ 2 + 1) ∧ ∀ b,
            S₂ z b = zeroSign k * (c₁ / μ * (deriv f t / f t)) * I * (conj (u * b) / u) ∧
            tangentVector (Kf 0).frame (F₂ z) (E₂ z b) =
              ((0, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.neck k) ((x : ℂ), t)
                (((u * b).re / (μ * f t) + zeroSign k * (u * b).im / μ * I : ℂ), (0 : ℝ))) :
                  ℝ × EuclideanSpace ℝ (Fin 3))) := by
  have hf := h.isFlat
  obtain ⟨r₁, hr₁, hm, -⟩ := h.exists_pos
  obtain ⟨r₀, J, hr₀, hJ, hJJ, hJ0, hJc, hJs⟩ :=
    h.exists_neckStructure hμ hε hζ hζ1 hE hn hΓ hB hB'
  -- the time in the neck
  have hσ : |(zeroSign k : ℝ)| = 1 := by rcases k with k | k <;> simp [zeroSign]
  obtain ⟨σ, hσk⟩ : ∃ σ : ℝ, σ = zeroSign k := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 - 2 * ε := ⟨_, rfl⟩
  have hc₁' : c₁ ∈ Icc (1 / 2) 1 := by
    rw [hc₁]
    constructor <;> linarith [hε.1, hε.2]
  obtain ⟨α, β, hβ, hT⟩ : ∃ α β : ℝ, β = -(σ * c₁ / μ) ∧ ∀ z, N.neckTime k z = α + β * z.re :=
    ⟨N.neckTime k 0, _, rfl, fun z => by rw [N.neckTime_eq, hσk, hc₁]⟩
  simp only [hT, ofReal_re, ← hσk, ← hc₁] at hσ hJ hJJ hJ0 hJc hJs ⊢
  have hβ0 : β ≠ 0 := by
    rw [hβ, neg_ne_zero]
    have h1 : σ ≠ 0 := fun h => by simp [h] at hσ
    have h2 : c₁ ≠ 0 := (one_half_pos.trans_le hc₁'.1).ne'
    positivity
  set U : Set ((ℝ × ℝ × ℝ) × ℂ) := {q | q.1.1 ∈ Ioo (-r₀) (1 + r₀) ∧ |q.1.2.1| < r₀ ∧
    α + β * q.1.2.2 ∈ Ioo (1 / 4) (d - 1 / 4) ∧
      ‖q.2 - E.curve (q.1.1, α + β * q.1.2.2)‖ < r₀}
  have hCc := hf.contDiff_curve.continuous
  have hU : IsOpen U := by
    have h1 : Continuous fun q : (ℝ × ℝ × ℝ) × ℂ => q.1.1 := by fun_prop
    have h2 : Continuous fun q : (ℝ × ℝ × ℝ) × ℂ => |q.1.2.1| := by fun_prop
    have h3 : Continuous fun q : (ℝ × ℝ × ℝ) × ℂ => α + β * q.1.2.2 := by fun_prop
    have h4 : Continuous fun q : (ℝ × ℝ × ℝ) × ℂ =>
        ‖q.2 - E.curve (q.1.1, α + β * q.1.2.2)‖ := by fun_prop
    exact (isOpen_Ioo.preimage h1).and ((isOpen_lt h2 continuous_const).and
      ((isOpen_Ioo.preimage h3).and (isOpen_lt h4 continuous_const)))
  -- the lines that do not move
  obtain ⟨D₀, S₀, hD₀, hS₀, hDS⟩ := exists_restFrame hf hμ α β σ c₁ u
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1, α + β * q.2) :=
    contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))
  have hC : ContDiff ℝ ∞ fun q : ℝ × ℝ => (E.curve (q.1, α + β * q.2) : ℂ) :=
    ofRealCLM.contDiff.comp (hf.contDiff_curve.comp hφ)
  have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => √(((E.slope q.1 (α + β * q.2) +
      E.shear (E.curve (q.1, α + β * q.2), α + β * q.2)) /
        E.width (E.curve (q.1, α + β * q.2), α + β * q.2)) ^ 2 + 1) :=
    ((((((contDiff_line hf).1.div (contDiff_line hf).2 fun p => (width_pos hf _).ne').comp
      hφ)).pow 2).add contDiff_const).sqrt fun q => by positivity
  obtain ⟨a', b', hab⟩ : ∃ a' b' : ℝ, ∀ x, (x ∈ Icc a' b' ↔ α + β * x ∈ Icc (1 / 2) (d - 1 / 2)) ∧
      (x ∈ Ioo a' b' ↔ α + β * x ∈ Ioo (1 / 2) (d - 1 / 2)) := exists_mem_iff hβ0 _ _ _
  have hK0 : 0 < K := (norm_pos_iff.2 hu).trans_le hK.1
  obtain ⟨η₂, hη₂, hlen⟩ := h.exists_forall_norm_sq_le hμ hε hB hu hK
  obtain ⟨δ', hδ', hgr⟩ := exists_slowGraph (c := c₁) (a := a') (b := b')
    (R := {x | α + β * x ∉ Icc (3 / 4) (d - 3 / 4)}) hU hJ hJJ hC hL hD₀ hS₀
    (η := min η η₂) (fun s hs x hx => by
      have h1 := (hab x).1.1 hx
      have h2 : α + β * x ∈ Ioo (1 / 4) (d - 1 / 4) := ⟨by linarith [h1.1], by linarith [h1.2]⟩
      obtain ⟨h3, h4⟩ := hJs s hs x h2
      have h5 : HasDerivAt (fun x => (s, x)) ((0 : ℝ), (1 : ℝ)) x :=
        (hasDerivAt_const x s).prodMk (hasDerivAt_id x)
      have h6 : fderiv ℝ (fun q : ℝ × ℝ => (E.curve (q.1, α + β * q.2) : ℂ)) (s, x) (0, 1) =
          (deriv (fun x => E.curve (s, α + β * x)) x : ℝ) :=
        ((hC.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt x h5).unique
          ((((hf.contDiff_curve.comp hφ).differentiable (by simp)
            (s, x)).hasFDerivAt.comp_hasDerivAt x h5).differentiableAt.hasDerivAt.ofReal_comp)
      have h7 (y : ℂ) : fderiv ℝ D₀ (s, x) (0, 1) y =
          deriv (fun x => ((u * y).re / (μ * lineDensity E (s, α + β * x)) +
            σ * (u * y).im / μ * I : ℂ)) x := by
        have h7 := ((hD₀.differentiable (by simp) (s, x)).hasFDerivAt.comp_hasDerivAt x
          h5).clm_apply (hasDerivAt_const x y)
        rw [← show (fun x => D₀ (s, x) y) = fun x => ((u * y).re / (μ * lineDensity E
          (s, α + β * x)) + σ * (u * y).im / μ * I : ℂ) from funext fun x => (hDS (s, x) y).1]
        exact (by simpa using h7.deriv.symm)
      refine ⟨⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, by simpa, h2, by simpa⟩, ?_, ?_,
        fun y => ⟨?_, ?_⟩⟩
      · refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
        have h8 := (hDS (s, x) y).1.symm.trans hy
        have h9 := lineDensity_pos hf (s, α + β * x)
        have h10 : σ ≠ 0 := fun h => by simp [h] at hσ
        rw [frame_eq_mk] at h8
        have h11 : (u * y).re = 0 :=
          (div_eq_zero_iff.1 (congrArg re h8)).resolve_right (by positivity)
        have h12 : (u * y).im = 0 := (mul_eq_zero.1 ((div_eq_zero_iff.1
          (congrArg im h8)).resolve_right hμ.ne')).resolve_left h10
        exact (mul_eq_zero.1 (Complex.ext h11 h12)).resolve_left hu
      · rw [h6]
        exact h3
      · rw [h6, (hDS _ _).1, (hDS _ _).1, mul_left_comm]
        exact (h4 (u * y)).1
      · rw [h6, h7, (hDS _ _).1, (hDS _ _).1, (hDS _ _).2, mul_left_comm u, mul_div_cancel₀ _ hu]
        exact (h4 (u * y)).2) (by
      exact (isClosed_Icc.isOpen_compl.preimage (by fun_prop : Continuous fun x => α + β * x)))
      (fun s r x hx => by
        have hx' (t : ℝ) (ht : t ∉ Icc (3 / 4) (d - 3 / 4)) : t ∉ Icc E.first E.last :=
          fun h => ht ⟨by linarith [h.1, hE.1], by linarith [h.2, hE.2]⟩
        have h1 := eq_of_notMem_Icc hf (hx' _ hx) s
        refine ⟨congrArg _ h1.1, ContinuousLinearMap.ext fun y => ?_, fun y hy => ⟨?_, ?_⟩⟩
        · rw [(hDS _ _).1, (hDS _ _).1, h1.2.2.2]
        · refine ⟨⟨by linarith, by linarith⟩, by simpa, hy.2.2.1, ?_⟩
          have h2 := hy.2.2.2
          simp only [h1.1] at h2
          exact h2
        · exact hJ0 s r x y (fun h => hx ⟨by linarith [h.1, hE.1], by linarith [h.2, hE.2]⟩) hy)
      (lt_min hη hη₂)
  refine ⟨min δ' (min (r₀ / 2) η₂), by positivity, fun c hc hcb v' hv' hF => ?_⟩
  have hc1 (t : ℝ) := (hcb t).2.1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc2 (t : ℝ) := (hcb t).2.1.trans ((min_le_right _ _).trans (min_le_right _ _))
  set O : Set ℂ := {z | α + β * z.re ∈ Ioo (1 / 2) (d - 1 / 2)}
  have hO : IsOpen O := isOpen_Ioo.preimage (by fun_prop : Continuous fun z : ℂ => α + β * z.re)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℂ → ℂ, ξ = fun z => (E.curve (c (c₁ * z.im), α + β * z.re) : ℂ) :=
    ⟨_, rfl⟩
  have hOt (z) (hz : z ∈ O) : α + β * z.re ∈ Ioo 0 d := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hnk (z) (hz : z ∈ O) : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (N.neck k) (ξ z, α + β * z.re) :=
    N.contMDiffAt_neck k ⟨(hOt z hz).1, (hOt z hz).2.le⟩ (by simp [hξ])
      (mem_ball_zero_iff.2 (hB _ (by simp [hξ]) ⟨(hOt z hz).1.le, (hOt z hz).2.le⟩))
  -- the almost complex structure near the surface
  let W : Set (ℂ × ℂ) := {x | ((c (c₁ * x.1.im), deriv c (c₁ * x.1.im), x.1.re), x.2) ∈ U ∧
    ∃ l : ℝ, 0 < l ∧ (Γ (c (c₁ * x.1.im)) (deriv c (c₁ * x.1.im))).field
      (N.neck k (x.2, α + β * x.1.re)) = l • v' (c₁ * x.1.im) (N.neck k (x.2, α + β * x.1.re))}
  have hJ' := hJc hc hv' (isOpen_interior (s := W)) fun x hx => (interior_subset hx : x ∈ W)
  have hξW (z) (hz : z ∈ O) : (z, ξ z) ∈ interior W := by
    refine mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)
    · have h1 : Continuous fun x : ℂ × ℂ =>
          (((c (c₁ * x.1.im), deriv c (c₁ * x.1.im), x.1.re), x.2) : (ℝ × ℝ × ℝ) × ℂ) := by
        have h1 := hc.continuous
        have h2 := hc.continuous_deriv (by simp)
        fun_prop
      refine h1.continuousAt (hU.mem_nhds ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩)
      · linarith [(hcb (c₁ * z.im)).1.1]
      · linarith [(hcb (c₁ * z.im)).1.2]
      · linarith [hc1 (c₁ * z.im)]
      · exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      · simpa [hξ]
    · have h1 : ContinuousAt (fun x : ℂ × ℂ => (c₁ * x.1.im, N.neck k (x.2, α + β * x.1.re)))
          (z, ξ z) := by
        exact ContinuousAt.prodMk (by fun_prop) (ContinuousAt.comp (g := N.neck k)
          (hnk z hz).continuousAt (by fun_prop))
      have h2 := hF z hz
      rw [show (E.curve (c (c₁ * z.im), α + β * z.re) : ℂ) = ξ z by rw [hξ]] at h2
      exact h1.eventually h2
  have hξe (z : ℂ) : ξ z = (E.curve (c (c₁ * z.im), α + β * z.re) : ℂ) := by rw [hξ]
  have hξs := contDiff_sweep hf hc hξe
  have hξ' := fderiv_sweep hf hc hξe
  -- the surface is holomorphic
  have hhol (z) (hz : z ∈ O) :
      let y := J ((c (c₁ * z.im), deriv c (c₁ * z.im), z.re), ξ z) (1, fderiv ℝ ξ z 1)
      y.2 = fderiv ℝ ξ z y.1 := by
    by_cases ht : α + β * z.re ∈ Ioo (E.first - ζ) (E.last + ζ)
    · have hξ1 : HasFDerivAt ξ (fderiv ℝ ξ z) z := (hξs.differentiable (by simp) z).hasFDerivAt
      obtain ⟨l, hl, hl'⟩ := (hF z hz).self_of_nhds
      have h1 := h.apply_snd_eq hμ hE hn hZ hΓ hB hβ0 hc hJ' rfl rfl rfl
        (by simpa only [hξ] using hξW z hz) ht hl.ne' hl' (hξ ▸ hξ1)
      simpa only [hξ] using h1
    · have h1 := eq_of_notMem_Icc hf (t := α + β * z.re)
        (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)
      have h2 := hJ0 (c (c₁ * z.im)) (deriv c (c₁ * z.im)) z.re (ξ z)
        (fun h => ht ⟨by linarith [h.1], by linarith [h.2]⟩)
        (interior_subset (hξW z hz) : (z, ξ z) ∈ W).1
      have h3 : HasDerivAt (fun x => E.curve (0, α + β * x)) (E.slope 0 (α + β * z.re) * β)
          z.re := by
        have h3 := hasDerivAt_curve hf 0 (α + β * z.re)
        rw [← h3.deriv] at h3
        have h4 : HasDerivAt (fun x => α + β * x) β z.re := by
          simpa using ((hasDerivAt_id z.re).const_mul β).const_add α
        exact HasDerivAt.comp (h₂ := fun t => E.curve (0, t)) z.re h3 h4
      have h4 : fderiv ℝ ξ z 1 = (deriv (fun x => E.curve (0, α + β * x)) z.re : ℝ) := by
        rw [hξ' z 1, h3.deriv, (h1 _).2.2.1]
        simp [mul_comm]
      have h5 := (hJs 0 ⟨le_rfl, zero_le_one⟩ z.re
        ⟨by linarith [hz.1], by linarith [hz.2]⟩).1
      have h6 : fderiv ℝ ξ z I = 0 := by
        rw [hξ' z I, (h1 _).2.1]
        simp
      intro y
      have h7 : y = _ := (congrArg (fun A : ℂ × ℂ →L[ℝ] ℂ × ℂ => A (1, fderiv ℝ ξ z 1)) h2).trans
        ((by rw [h4, hξe, (h1 _).1] : _ = _).trans h5)
      rw [h7, ← real_smul, map_smul, h6, smul_zero]
  have hOO : {z : ℂ | z.re ∈ Ioo a' b'} = O := Set.ext fun z => (hab z.re).2
  have hgr' := hgr c hc fun τ => ⟨(hcb τ).1, (hcb τ).2.1.trans (min_le_left _ _),
    (hcb τ).2.2.trans (min_le_left _ _)⟩
  simp only [hOO, ← hξe] at hgr'
  obtain ⟨D, S, m, l, hD, hS, hm', hl, hall⟩ := hgr' hhol
  have hi : InjOn (fun z => (c₁ * z.im, N.neck k (ξ z, α + β * z.re))) O := by
    intro z hz z' hz' hzz
    have h1 : z.im = z'.im :=
      mul_left_cancel₀ (one_half_pos.trans_le hc₁'.1).ne' (congrArg Prod.fst hzz)
    have h2 := (N.handle k).injOn ?_ ?_ (congrArg Prod.snd hzz)
    · have h3 := (H.eq_of_neckPoint_eq (hOt z hz).1.le (hOt z' hz').1.le h2).1
      exact Complex.ext (mul_left_cancel₀ hβ0 (add_left_cancel h3)) h1
    · rw [(N.isScaled k).source_eq, mem_ball_zero_iff]
      exact hB _ (by simp [hξ]) ⟨(hOt z hz).1.le, (hOt z hz).2.le⟩
    · rw [(N.isScaled k).source_eq, mem_ball_zero_iff]
      exact hB _ (by simp [hξ]) ⟨(hOt z' hz').1.le, (hOt z' hz').2.le⟩
  have hs (z) (hz : z ∈ O) := hlen (c := c) (E₂ := D) (z := z) (hc.differentiable (by simp) _)
    (hcb _).1 (hc2 _) (hT z ▸ hOt z hz)
    ((hD.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)) fun b => by
      have h1 := ((D z - D₀ (c (c₁ * z.im), z.re)).le_opNorm b).trans
        (mul_le_mul_of_nonneg_right ((hall z hz).1.trans (min_le_right _ _)) (norm_nonneg b))
      rw [_root_.sub_apply, (hDS _ _).1] at h1
      rw [hT, ← hc₁, ← hσk]
      exact h1
  obtain ⟨D', hD1, hD2⟩ := exists_isSurfaceChart_graph (by positivity) hJ' hO hξs hξW hi
    (fun z hz => (hnk z hz).mdifferentiableAt (by simp)) hD
    (funext fun x => by simp only [hT, hξe, hc₁]) hs fun z hz => (hall z hz).2.2.2.2.2.2
  refine ⟨D', m, l, S, hm', hl, hS, by simpa only [hξe] using hD1, fun z hz => ?_⟩
  obtain ⟨-, h2, h3, h4, h5, h6, -⟩ := hall z hz
  refine ⟨h3.trans (min_le_left _ _), h5.trans (min_le_left _ _), h4.trans (min_le_left _ _),
    fun b => ?_, fun ht => ?_⟩
  · have h7 := ((S z - S₀ (c (c₁ * z.im), z.re)).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (h2.trans (min_le_left _ _)) (norm_nonneg b))
    rw [_root_.sub_apply, (hDS _ _).2] at h7
    exact h7
  · obtain ⟨h7, h8, h9, h10⟩ := h6 ht
    refine ⟨h9, h10, fun b => ⟨(congrArg (fun A : ℂ →L[ℝ] ℂ => A b) h8).trans (hDS _ _).2, ?_⟩⟩
    have h11 := hD2 z hz b
    rw [h7, (hDS _ _).1, hξe] at h11
    rw [hT, ← hc₁]
    exact h11

end SeibergWitten.HeegaardPlug
