/-
One resolution step at a crossing of the thickened punctured torus, read in the plane.
-/
import Canon.Lemmas.Skein.Punctured.CornerArc
import Canon.Lemmas.Skein.Fibred.StandardNear
import Canon.Lemmas.Skein.Punctured.SmoothingShadow
import Canon.Lemmas.Skein.Punctured.CrossPeriod

/-!
# One resolution step, read in the plane

Let the shadows of a system of core curves of the thickened once-punctured torus have a crossing
at the image of the point `X` of the plane, and let them look, in a small ball about `X`, like
the cross of two lines through `X`.  A standard chart at the crossing whose square lies over the
ball (`Skein.Fibred.exists_isStandardCores_near`), read through the inverse of the covering on
the ball, is an injective continuous map `g` of the square into the ball which carries the two
axes to the two lines.  The two smoothings of the crossing
(`Skein.Fibred.IsStandardCores.exists_smoothings`) keep the curves off the ball, and their
shadows are the shadow of the curves with the image of the smaller square replaced by the image
of the arcs of the smoothing (`Skein.Fibred.IsStandardCores.shadow_zeroArcs`,
`Skein.Fibred.IsStandardCores.shadow_inftyArcs`).

## Main results

* `Skein.Punctured.injOn_proj_ball`, `Skein.Punctured.continuousOn_invFunOn_proj_ball`: the
  covering is injective on a small ball off the lattice, with a continuous inverse.
* `Skein.Punctured.exists_smoothings_near`: one resolution step, read in the plane.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- The covering of the punctured torus is injective on a ball of radius less than `1 / 2` which
avoids the lattice. -/
theorem injOn_proj_ball {X : ℝ × ℝ} {ρ : ℝ} (hρ' : ρ < 1 / 2)
    (hXl : ∀ z ∈ Metric.ball X ρ, z ∉ lattice) : InjOn proj (Metric.ball X ρ) := by
  intro z hz z' hz' h
  have hl : z - z' ∈ lattice := (proj_eq_proj_iff (hXl z hz) (hXl z' hz')).1 h
  have hd : dist (z - z') 0 < 1 := by
    rw [dist_zero_right, ← dist_eq_norm]
    have h1 : dist z z' ≤ dist z X + dist z' X := dist_triangle_right z z' X
    have h2 : dist z X < ρ := Metric.mem_ball.1 hz
    have h3 : dist z' X < ρ := Metric.mem_ball.1 hz'
    linarith
  exact sub_eq_zero.1 (eq_of_mem_lattice_of_dist_lt_one hl lattice.zero_mem hd)

/-- The inverse of the covering of the punctured torus on a small ball off the lattice is
continuous on the image of the ball. -/
theorem continuousOn_invFunOn_proj_ball {X : ℝ × ℝ} {ρ : ℝ} (hρ' : ρ < 1 / 2)
    (hXl : ∀ z ∈ Metric.ball X ρ, z ∉ lattice) :
    ContinuousOn (Function.invFunOn proj (Metric.ball X ρ)) (proj '' Metric.ball X ρ) := by
  have hinj := injOn_proj_ball hρ' hXl
  rw [continuousOn_iff']
  intro V hV
  refine ⟨proj '' (V ∩ Metric.ball X ρ),
    isOpen_image_proj (hV.inter Metric.isOpen_ball) (fun q hq => hXl q hq.2), ?_⟩
  ext y
  constructor
  · rintro ⟨hyV, hyU⟩
    have h := Function.invFunOn_pos hyU
    exact ⟨⟨_, ⟨hyV, h.1⟩, h.2⟩, hyU⟩
  · rintro ⟨⟨z, ⟨hzV, hzB⟩, rfl⟩, hyU⟩
    refine ⟨?_, hyU⟩
    show Function.invFunOn proj (Metric.ball X ρ) (proj z) ∈ V
    rw [hinj.leftInvOn_invFunOn hzB]
    exact hzV

/-- The points of the plane with coordinates satisfying a relation, as a subset of the Euclidean
plane. -/
theorem image_vec_setOf (P : ℝ → ℝ → Prop) :
    (fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2))) '' {q | P q.1 q.2} =
      {v | P (v 0) (v 1)} := by
  ext v
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq
  · intro hv
    exact ⟨(v 0, v 1), hv, Fibred.vec_eta v⟩

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- One resolution step at a crossing which looks like a cross in a small ball of the
plane: the chart read in the plane, and the shadows of the two smoothings. -/
theorem exists_smoothings_near {n : ℕ} {c : Fin n → ℝ → Surface.puncturedTorus × ℝ}
    (hc : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) c)
    (hreg : Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c univ)
    {b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) = bandSet b)
    {X d₁ d₂ : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    (hXl : ∀ z ∈ Metric.ball X ρ, z ∉ lattice)
    (hX : proj X ∈ Fibred.crossingSet
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c)
    (hcross : ∀ z ∈ Metric.ball X ρ, (proj z ∈ shadowSet c ↔
      (∃ t : ℝ, z = X + t • d₁) ∨ ∃ t : ℝ, z = X + t • d₂)) :
    ∃ g : ℝ × ℝ → ℝ × ℝ, ContinuousOn g (sqBox 4) ∧ InjOn g (sqBox 4) ∧ g (0, 0) = X ∧
      (∀ q ∈ sqBox 4, g q ∈ Metric.ball X ρ) ∧
      (∀ q ∈ sqBox 4,
        ((∃ t : ℝ, g q = X + t • d₁) ∨ ∃ t : ℝ, g q = X + t • d₂) ↔ q.1 = 0 ∨ q.2 = 0) ∧
      ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → Surface.puncturedTorus × ℝ) (n₁ : ℕ)
        (b₁ : Fin n₁ → ℝ × ℝ → Surface.puncturedTorus × ℝ)
        (L₀ L₁ : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)),
        IsResolved o' c X ρ b₀ L₀ ∧ IsResolved o' c X ρ b₁ L₁ ∧
        SkeinModule.mk (thickenedOrientation o') R A L =
          (A : R) • SkeinModule.mk (thickenedOrientation o') R A L₀ +
            ((A⁻¹ : Rˣ) : R) • SkeinModule.mk (thickenedOrientation o') R A L₁ ∧
        shadowSet (fun i s => b₀ i (s, 0)) =
          (shadowSet c \ proj '' (g '' sqBox 3)) ∪ proj '' (g '' (zeroArcs2 ∩ sqBox 3)) ∧
        shadowSet (fun i s => b₁ i (s, 0)) =
          (shadowSet c \ proj '' (g '' sqBox 3)) ∪ proj '' (g '' (inftyArcs2 ∩ sqBox 3)) := by
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  have hp := Fibred.isFibred_fst hE2 o'
  -- a standard chart at the crossing whose square lies over the ball
  have hU : proj '' Metric.ball X ρ ∈ 𝓝 (proj X) :=
    (isOpen_image_proj Metric.isOpen_ball hXl).mem_nhds ⟨X, Metric.mem_ball_self hρ, rfl⟩
  obtain ⟨e, φ, i₁, i₂, t₁, c₁, t₂, c₂, hst, hy, hnear⟩ :=
    Fibred.exists_isStandardCores_near hp hc hreg hX hU
  obtain ⟨n₀, b₀, n₁, b₁, L₀, L₁, hb₀, hb₁, hL₀, hL₁, hcore₀, hcore₁, hreg₀, hreg₁, hlt₀, hlt₁,
    hrel⟩ := hst.exists_smoothings hp R A hc hreg hb hbc hL
  have hchart := hst.chart
  -- the coordinates of the plane
  obtain ⟨vec, hvec⟩ : ∃ vec : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
      vec = fun q => !₂[q.1, q.2] := ⟨_, rfl⟩
  have hvec0 : ∀ q, vec q 0 = q.1 := fun q => by rw [hvec]; rfl
  have hvec1 : ∀ q, vec q 1 = q.2 := fun q => by rw [hvec]; rfl
  have hvc : Continuous vec := by
    rw [hvec]
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => (!₂[q.1, q.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using contDiff_fst
      · simpa using contDiff_snd
    exact h2.continuous
  have hvinj : ∀ q q', vec q = vec q' → q = q' := fun q q' h =>
    Prod.ext (by rw [← hvec0 q, h, hvec0]) (by rw [← hvec1 q, h, hvec1])
  have hsinj : ∀ v v' : EuclideanSpace ℝ (Fin 2), e.symm v = e.symm v' → v = v' := fun v v' h =>
    e.symm.injOn (by simp [hchart.target_eq]) (by simp [hchart.target_eq]) h
  -- the chart over the square lies over the ball
  have hmemU : ∀ q ∈ sqBox 4, e.symm (vec q) ∈ proj '' Metric.ball X ρ := by
    intro q hq
    have h := hnear !₂[vec q 0, vec q 1, 0] (by simpa [hvec0] using hq.1)
      (by simpa [hvec1] using hq.2)
    rwa [hchart.proj_vec (vec q) 0] at h
  -- the inverse of the covering on the ball
  have hinjB := injOn_proj_ball hρ' hXl
  obtain ⟨σ, hσ⟩ : ∃ σ : Surface.puncturedTorus → ℝ × ℝ,
      σ = Function.invFunOn proj (Metric.ball X ρ) := ⟨_, rfl⟩
  have hσU : ∀ y ∈ proj '' Metric.ball X ρ, σ y ∈ Metric.ball X ρ ∧ proj (σ y) = y :=
    fun y hy => by rw [hσ]; exact Function.invFunOn_pos hy
  have hσproj : ∀ z ∈ Metric.ball X ρ, σ (proj z) = z :=
    fun z hz => by rw [hσ]; exact hinjB.leftInvOn_invFunOn hz
  have hσc : ContinuousOn σ (proj '' Metric.ball X ρ) := by
    rw [hσ]
    exact continuousOn_invFunOn_proj_ball hρ' hXl
  have hg : ∀ q ∈ sqBox 4, σ (e.symm (vec q)) ∈ Metric.ball X ρ ∧
      proj (σ (e.symm (vec q))) = e.symm (vec q) := fun q hq => hσU _ (hmemU q hq)
  have h34 : sqBox 3 ⊆ sqBox 4 := fun q hq => ⟨hq.1.trans (by norm_num), hq.2.trans (by norm_num)⟩
  -- the image of a part of the square, in the punctured torus
  have himg : ∀ T : Set (ℝ × ℝ), T ⊆ sqBox 4 →
      proj '' ((fun q => σ (e.symm (vec q))) '' T) = e.symm '' (vec '' T) := by
    intro T hT
    rw [image_image, image_image]
    exact image_congr fun q hq => (hg q (hT hq)).2
  have hsq3 : vec '' sqBox 3 = {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3} := by
    rw [hvec]
    exact image_vec_setOf fun a b => |a| ≤ 3 ∧ |b| ≤ 3
  have hzero : vec '' (zeroArcs2 ∩ sqBox 3) =
      {v | |v 1 - v 0| = smoothAbs (v 0 + v 1)} ∩ {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3} := by
    rw [hvec]
    exact image_vec_setOf fun a b => |b - a| = smoothAbs (a + b) ∧ (|a| ≤ 3 ∧ |b| ≤ 3)
  have hinfty : vec '' (inftyArcs2 ∩ sqBox 3) =
      {v | |v 0 + v 1| = smoothAbs (v 1 - v 0)} ∩ {v | |v 0| ≤ 3 ∧ |v 1| ≤ 3} := by
    rw [hvec]
    exact image_vec_setOf fun a b => |a + b| = smoothAbs (b - a) ∧ (|a| ≤ 3 ∧ |b| ≤ 3)
  -- the points of the curves off the ball are kept
  have hoff : ∀ x : Surface.puncturedTorus × ℝ, x.1 ∉ proj '' Metric.ball X ρ →
      x ∉ φ '' standardBall := by
    rintro _ hxU ⟨q, hq, rfl⟩
    exact hxU (hnear q ((hq 0).trans (by norm_num)) ((hq 1).trans (by norm_num)))
  refine ⟨fun q => σ (e.symm (vec q)), ?_, ?_, ?_, fun q hq => (hg q hq).1, fun q hq => ?_,
    n₀, b₀, n₁, b₁, L₀, L₁,
    ⟨hb₀, hL₀, hreg₀, hlt₀, fun x hx hxU => (hcore₀ x).2 (Or.inl ⟨hx, hoff x hxU⟩)⟩,
    ⟨hb₁, hL₁, hreg₁, hlt₁, fun x hx hxU => (hcore₁ x).2 (Or.inl ⟨hx, hoff x hxU⟩)⟩, hrel, ?_, ?_⟩
  · exact hσc.comp (hchart.continuous_symm.comp hvc).continuousOn fun q hq => hmemU q hq
  · intro q hq q' hq' h
    have h1 : proj (σ (e.symm (vec q))) = proj (σ (e.symm (vec q'))) := congrArg proj h
    rw [(hg q hq).2, (hg q' hq').2] at h1
    exact hvinj q q' (hsinj _ _ h1)
  · -- the centre of the chart lies over the crossing
    have h1 := hst.strand_over 0 ⟨by norm_num, by norm_num⟩
    rw [mul_zero, add_zero] at h1
    have h2 : (c i₁ t₁).1 = e.symm (vec (0, 0)) := by
      rw [h1]
      have h3 := hchart.proj_vec (vec (0, 0)) (hill 0)
      rwa [hvec0, hvec1] at h3
    show σ (e.symm (vec (0, 0))) = X
    rw [← h2, hy]
    exact hσproj X (Metric.mem_ball_self hρ)
  · -- the lines through the crossing are the axes of the chart
    rw [← hcross _ (hg q hq).1, (hg q hq).2]
    have hsq := hst.shadow_inter_square
    constructor
    · intro h
      have h1 : e.symm (vec q) ∈ {y | ∃ i s, (c i s).1 = y} ∩
          e.symm '' {v | |v 0| ≤ 4 ∧ |v 1| ≤ 4} :=
        ⟨h, vec q, ⟨by simpa [hvec0] using hq.1, by simpa [hvec1] using hq.2⟩, rfl⟩
      rw [hsq] at h1
      obtain ⟨v, ⟨hv, -⟩, hve⟩ := h1
      have hv' : vec q 0 = 0 ∨ vec q 1 = 0 := by
        rw [← hsinj _ _ hve]
        exact hv
      rwa [hvec0, hvec1] at hv'
    · intro h
      have h1 : e.symm (vec q) ∈ e.symm '' ({v | v 0 = 0 ∨ v 1 = 0} ∩
          {v | |v 0| ≤ 4 ∧ |v 1| ≤ 4}) :=
        ⟨vec q, ⟨by simpa [hvec0, hvec1] using h,
          by simpa [hvec0] using hq.1, by simpa [hvec1] using hq.2⟩, rfl⟩
      rw [← hsq] at h1
      exact h1.1
  · rw [himg _ h34, himg _ (inter_subset_right.trans h34), hsq3, hzero]
    exact hst.shadow_zeroArcs hcore₀
  · rw [himg _ h34, himg _ (inter_subset_right.trans h34), hsq3, hinfty]
    exact hst.shadow_inftyArcs hcore₁

end Skein.Punctured
