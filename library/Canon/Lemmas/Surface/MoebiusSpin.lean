/-
A class on the open Möbius strip that is nontrivial on the fibres of the tangent vectors.
-/
import Canon.Lemmas.Skein.FrameSign.SurfaceSpin
import Canon.Lemmas.Manifold.MoebiusStrip

/-!
# A fibrewise nontrivial class on the open Möbius strip

The open Möbius strip is not orientable, so it has no spin structure, and still the bundle of its
nonzero tangent vectors has double coverings that are nontrivial on every fibre.  One of them is constructed here.  A nonzero
vector `(a, b)` at the point `(x, y)` of the plane is sent to the frame of `ℝ³` of the pair

`(a, bC, bS)`, `(bC, (r - a)C² - r, (r - a)CS)`,

where `C = cos πx`, `S = sin πx` and `r = √(a² + b²)`; both vectors have length `r` and they are
orthogonal.  The glide reflection `(x, y) ↦ (x + 1, -y)` changes the signs of `b`, `C` and `S`
together, so that the frame depends only on the tangent vector of the strip.  As the vector turns
once around in its tangent plane, the frame turns once, so the pull-back of the sign of the loops
of frames of `ℝ³` is `-1` on the fibre circles.

## Main definitions

* `Manifold.MoebiusStrip.frame`: the frame of a tangent vector of the strip.
* `Manifold.MoebiusStrip.spinPullback_frame_fibreCircle`: the sign pulled back along this map is
  `-1` on every fibre circle.
-/

open Set Matrix FundamentalGroup

open scoped Manifold Topology

noncomputable section

namespace Manifold

namespace MoebiusStrip

open Skein.FrameSign

/-- The Euclidean length of a vector of the plane `ℝ × ℝ`. -/
def planeLength (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- The first vector of the pair attached to the vector `v` over the abscissa `x`. -/
def pairFst (x : ℝ) (v : ℝ × ℝ) : Fin 3 → ℝ :=
  ![v.1, v.2 * Real.cos (Real.pi * x), v.2 * Real.sin (Real.pi * x)]

/-- The second vector of the pair attached to the vector `v` over the abscissa `x`. -/
def pairSnd (x : ℝ) (v : ℝ × ℝ) : Fin 3 → ℝ :=
  ![v.2 * Real.cos (Real.pi * x),
    (planeLength v - v.1) * Real.cos (Real.pi * x) ^ 2 - planeLength v,
    (planeLength v - v.1) * (Real.cos (Real.pi * x) * Real.sin (Real.pi * x))]

/-- The frame attached to the vector `v` of the plane over the abscissa `x`. -/
def planeFrame (x : ℝ) (v : ℝ × ℝ) : Frame :=
  flagFrame (pairFst x v) (pairSnd x v)

/-- The square of the length of a nonzero vector of the plane is positive. -/
theorem sq_add_sq_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  rcases not_and_or.1 (fun h : v.1 = 0 ∧ v.2 = 0 => hv (Prod.ext h.1 h.2)) with h | h <;>
    positivity

/-- The pair attached to a nonzero vector is independent. -/
theorem cross_pair_ne_zero (x : ℝ) {v : ℝ × ℝ} (hv : v ≠ 0) :
    pairFst x v ⨯₃ pairSnd x v ≠ 0 := by
  have hpos := sq_add_sq_pos hv
  have hr : planeLength v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt hpos.le
  have hcs : Real.cos (Real.pi * x) ^ 2 + Real.sin (Real.pi * x) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h11 : pairFst x v ⬝ᵥ pairFst x v = planeLength v ^ 2 := by
    simp only [pairFst, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination v.2 ^ 2 * hcs - hr
  have h22 : pairSnd x v ⬝ᵥ pairSnd x v = planeLength v ^ 2 := by
    simp only [pairSnd, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination (planeLength v - v.1) ^ 2 * Real.cos (Real.pi * x) ^ 2 * hcs -
      Real.cos (Real.pi * x) ^ 2 * hr
  have h12 : pairFst x v ⬝ᵥ pairSnd x v = 0 := by
    simp only [pairFst, pairSnd, dotProduct, Fin.sum_univ_three]
    simp
    linear_combination v.2 * Real.cos (Real.pi * x) * (planeLength v - v.1) * hcs
  intro h0
  have h := cross_dot_cross (pairFst x v) (pairSnd x v) (pairFst x v) (pairSnd x v)
  rw [h0, zero_dotProduct, h11, h22, h12, dotProduct_comm, h12, mul_zero, sub_zero] at h
  rw [hr] at h
  exact (mul_pos hpos hpos).ne' h.symm

/-- The frame depends continuously on the abscissa and the vector, for nonzero vectors. -/
theorem continuousOn_planeFrame :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => planeFrame p.1 p.2) {p | p.2 ≠ 0} := by
  refine continuousOn_flagFrame_comp (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
    fun p hp => cross_pair_ne_zero p.1 hp
  · exact continuous_pi fun i => by fin_cases i <;> simp [pairFst] <;> fun_prop
  · have hl : Continuous fun p : ℝ × (ℝ × ℝ) => planeLength p.2 := by
      unfold planeLength
      fun_prop
    exact continuous_pi fun i => by fin_cases i <;> simp [pairSnd] <;> fun_prop

/-- The glides and their derivatives leave the frame unchanged. -/
theorem planeFrame_glide (n : ℤ) (q v : ℝ × ℝ) :
    planeFrame (glide n q).1 (glideDeriv n v) = planeFrame q.1 v := by
  have hc : Real.cos (Real.pi * (q.1 - n)) = (-1 : ℝ) ^ n * Real.cos (Real.pi * q.1) := by
    rw [mul_sub, mul_comm Real.pi (n : ℝ), Real.cos_sub_int_mul_pi]
  have hs : Real.sin (Real.pi * (q.1 - n)) = (-1 : ℝ) ^ n * Real.sin (Real.pi * q.1) := by
    rw [mul_sub, mul_comm Real.pi (n : ℝ), Real.sin_sub_int_mul_pi]
  have he : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_zpow]
    norm_num
  have hv : glideDeriv n v = (v.1, (-1 : ℝ) ^ n * v.2) := glideDeriv_apply n v
  have hl : planeLength (v.1, (-1 : ℝ) ^ n * v.2) = planeLength v := by
    unfold planeLength
    congr 1
    linear_combination v.2 ^ 2 * he
  have h1 : pairFst (glide n q).1 (glideDeriv n v) = pairFst q.1 v := by
    rw [hv]
    ext i
    fin_cases i <;> simp [pairFst, glide, hc, hs]
    · linear_combination v.2 * Real.cos (Real.pi * q.1) * he
    · linear_combination v.2 * Real.sin (Real.pi * q.1) * he
  have h2 : pairSnd (glide n q).1 (glideDeriv n v) = pairSnd q.1 v := by
    rw [hv]
    ext i
    fin_cases i <;> simp [pairSnd, glide, hc, hs, hl]
    · linear_combination v.2 * Real.cos (Real.pi * q.1) * he
    · exact Or.inl (by linear_combination Real.cos (Real.pi * q.1) ^ 2 * he)
    · exact Or.inl
        (by linear_combination Real.cos (Real.pi * q.1) * Real.sin (Real.pi * q.1) * he)
  rw [planeFrame, planeFrame, h1, h2]

/-- In its preferred chart a point of the strip has the coordinates of its representative in the
fundamental domain `[0, 1) × ℝ`. -/
theorem chartAt_self_apply (p : MoebiusStrip) : chartAt (ℝ × ℝ) p p = p.1 := by
  by_cases h : 0 < p.1.1
  · rw [chartAt_of_pos h]
    rfl
  · rw [chartAt_of_not_pos h]
    have h0 : p.1.1 < 1 / 2 := by linarith
    exact if_pos h0

/-- The frame of a tangent vector of the strip: the frame of its coordinates in the preferred
chart at its foot point. -/
def frame (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) : Frame :=
  planeFrame v.1.1.1 v.2

/-- The frame of a tangent vector can be read in the preferred chart at any point near its foot
point. -/
theorem frame_eq_planeFrame {p₀ : MoebiusStrip} (v : TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)
    (h : v.1 ∈ (chartAt (ℝ × ℝ) p₀).source) :
    frame v = planeFrame (chartAt (ℝ × ℝ) p₀ v.1).1
      (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) v.1 p₀ v.1 v.2) := by
  obtain ⟨n, hn⟩ := eventuallyEq_chart_proj (chart_mem_atlas (ℝ × ℝ) p₀)
    (q₀ := v.1.1) (by rwa [proj_val])
  have hval : chartAt (ℝ × ℝ) p₀ v.1 = glide n v.1.1 := by
    rw [← hn.eq_of_nhds, proj_val]
  rw [← chartAt_self_apply] at hn
  rw [tangentCoordChange_eq_glideDeriv hn, hval]
  exact (planeFrame_glide n v.1.1 v.2).symm

/-- The frame depends continuously on the nonzero tangent vector. -/
theorem continuous_frame :
    Continuous fun v : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip => frame v.1 := by
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  set p₀ := v₀.1.1 with hp₀
  set e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) : MoebiusStrip → Type _) p₀
    with he
  have hsrc : (e.source : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)) =
      Bundle.TotalSpace.proj ⁻¹' (chartAt (ℝ × ℝ) p₀).source := by
    rw [he, Bundle.Trivialization.source_eq, TangentBundle.trivializationAt_baseSet]
  have hU : IsOpen (Subtype.val ⁻¹' e.source :
      Set (PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)) :=
    e.open_source.preimage continuous_subtype_val
  have hv₀ : v₀ ∈ (Subtype.val ⁻¹' e.source :
      Set (PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)) := by
    rw [mem_preimage, hsrc]
    exact mem_chart_source (ℝ × ℝ) p₀
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hv₀)
  have hproj : Continuous (Bundle.TotalSpace.proj :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip → MoebiusStrip) :=
    FiberBundle.continuous_proj (ℝ × ℝ) _
  have hc : ContinuousOn
      (fun v : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip =>
        ((chartAt (ℝ × ℝ) p₀ v.1.1).1, (e v.1).2)) (Subtype.val ⁻¹' e.source) := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine continuous_fst.comp_continuousOn ((chartAt (ℝ × ℝ) p₀).continuousOn.comp
        (hproj.comp continuous_subtype_val).continuousOn fun v hv => ?_)
      rw [mem_preimage, hsrc] at hv
      exact hv
    · exact continuous_snd.comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn fun v hv => hv)
  have hne : ∀ v ∈ (Subtype.val ⁻¹' e.source :
      Set (PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)), (e v.1).2 ≠ 0 := by
    intro v hv h0
    have hb : v.1.1 ∈ e.baseSet := e.mem_source.1 hv
    refine v.2 ((e.linearEquivAt ℝ v.1.1 hb).injective ?_)
    rw [map_zero]
    exact h0
  refine (continuousOn_planeFrame.comp hc fun v hv => hne v hv).congr fun v hv => ?_
  rw [mem_preimage, hsrc] at hv
  exact frame_eq_planeFrame v.1 hv

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- A vector of the plane `ℝ × ℝ`, placed in the plane of the first two coordinates of `ℝ³`. -/
def planeVector : ℝ × ℝ →ₗ[ℝ] Fin 3 → ℝ where
  toFun v := ![v.1, v.2, 0]
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' c v := by ext i; fin_cases i <;> simp

/-- Along a circle around the origin of a tangent plane the frame has sign `-1`. -/
theorem seg_planeFrame (x : ℝ) {w e : ℝ × ℝ} (h : LinearIndependent ℝ ![w, e]) :
    seg (fun θ => planeFrame x (Real.cos θ • w + Real.sin θ • e)) 0 (2 * Real.pi) = -1 := by
  let c : ℝ → ℝ × ℝ := fun θ => Real.cos θ • w + Real.sin θ • e
  have hcc : Continuous c := by fun_prop
  have hcne : ∀ θ, c θ ≠ 0 := fun θ h0 => by
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ h0
    simpa [h1, h2] using Real.cos_sq_add_sin_sq θ
  have hper : c 0 = c (2 * Real.pi) := by simp [c]
  -- first, move the point of the strip to the abscissa `0`
  have hx : seg (fun θ => planeFrame x (c θ)) 0 (2 * Real.pi) =
      seg (fun θ => planeFrame 0 (c θ)) 0 (2 * Real.pi) :=
    segValue_eq_of_homotopy_loop (φ := spin) (η := spider)
      (G := fun p : ℝ × ℝ => planeFrame p.2 (c p.1)) (c := x) (d := 0)
      (continuousOn_planeFrame.comp (f := fun p : ℝ × ℝ => (p.2, c p.1))
        (by fun_prop) fun p _ => hcne p.1)
      (fun u _ => by simp only [hper])
  -- then, turn the second vector up to the third axis
  let second : ℝ × ℝ → Fin 3 → ℝ := fun p =>
    ![(c p.1).2 * Real.cos p.2, -(c p.1).1 * Real.cos p.2, Real.sin p.2]
  have hG : ContinuousOn (fun p : ℝ × ℝ => flagFrame (planeVector (c p.1)) (second p))
      (uIcc (0 : ℝ) (2 * Real.pi) ×ˢ uIcc (0 : ℝ) (Real.pi / 2)) := by
    refine continuousOn_flagFrame_comp (Continuous.continuousOn ?_) (Continuous.continuousOn ?_)
      fun p _ h0 => ?_
    · exact continuous_pi fun i => by fin_cases i <;> simp [planeVector] <;> fun_prop
    · exact continuous_pi fun i => by fin_cases i <;> simp [second] <;> fun_prop
    · have e0 := congrFun h0 0
      have e1 := congrFun h0 1
      have e2 := congrFun h0 2
      simp [planeVector, second, cross_apply] at e0 e1 e2
      have hpos := sq_add_sq_pos (hcne p.1)
      have hcs := Real.cos_sq_add_sin_sq p.2
      have hs : Real.sin p.2 = 0 := by
        by_contra hs
        exact hcne p.1 (Prod.ext (e1.resolve_right hs) (e0.resolve_right hs))
      have hc : Real.cos p.2 * ((c p.1).1 ^ 2 + (c p.1).2 ^ 2) = 0 := by
        linear_combination -e2
      rw [(mul_eq_zero.1 hc).resolve_right hpos.ne', hs] at hcs
      norm_num at hcs
  have hb : (fun θ => planeFrame 0 (c θ)) =
      fun θ => flagFrame (planeVector (c θ)) (second (θ, 0)) := by
    funext θ
    rw [planeFrame]
    congr 1 <;> ext i <;> fin_cases i <;> simp [pairFst, pairSnd, planeVector, second]
  have hy : seg (fun θ => flagFrame (planeVector (c θ)) (second (θ, 0))) 0 (2 * Real.pi) =
      seg (fun θ => flagFrame (planeVector (c θ)) (second (θ, Real.pi / 2))) 0 (2 * Real.pi) :=
    segValue_eq_of_homotopy_loop (φ := spin) (η := spider) hG
      (fun u _ => by simp only [second, hper])
  have hz : (fun θ => flagFrame (planeVector (c θ)) (second (θ, Real.pi / 2))) =
      fun θ => flagFrame (Real.cos θ • planeVector w + Real.sin θ • planeVector e) ![0, 0, 1] := by
    funext θ
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [second]
  have hA : Function.Injective planeVector := fun v v' hv =>
    Prod.ext (by simpa [planeVector] using congrFun hv 0)
      (by simpa [planeVector] using congrFun hv 1)
  have hn : (![0, 0, 1] : Fin 3 → ℝ) ∉ range planeVector := by
    rintro ⟨v, hv⟩
    simpa [planeVector] using congrFun hv 2
  have ht := seg_flagFrame_turn (linearIndependent_apply_triple hA hn h) 0
  rw [zero_add] at ht
  rw [hx, hb, hy, hz]
  exact ht

/-- The plane `ℝ × ℝ` has dimension two. -/
theorem finrank_model_fact : Fact (Module.finrank ℝ (ℝ × ℝ) = 2) :=
  ⟨by rw [Module.finrank_prod, Module.finrank_self]⟩

attribute [local instance] finrank_model_fact

/-- The sign of the loops of frames of `ℝ³`, pulled back by the frame of a nonzero tangent vector
of the open Möbius strip, is `-1` on every fibre circle. -/
theorem spinPullback_frame_fibreCircle (v₀ v : PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip)
    (e : TangentSpace 𝓘(ℝ, ℝ × ℝ) v.1.1) (h : LinearIndependent ℝ ![v.1.2, e])
    (g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℝ × ℝ) MoebiusStrip) v₀)
    (hg : RepresentsLoop g (Surface.fibreCircle v e h)) :
    spinPullback ⟨_, continuous_frame⟩ v₀ g = -1 := by
  rw [spinPullback_eq_seg _ hg]
  have hF : (fun t : ℝ => (⟨_, continuous_frame⟩ : C(_, Frame))
      (Surface.fibreCircle v e h (Circle.exp (2 * Real.pi * t)))) =
      (fun θ : ℝ => planeFrame v.1.1.1.1 (Real.cos θ • v.1.2 + Real.sin θ • e)) ∘
        fun t : ℝ => 2 * Real.pi * t := by
    funext t
    change planeFrame v.1.1.1.1
      (((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).re • v.1.2 +
        ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).im • e) = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rfl
  have hcont : Continuous fun θ : ℝ =>
      planeFrame v.1.1.1.1 (Real.cos θ • v.1.2 + Real.sin θ • e) := by
    refine continuousOn_planeFrame.comp_continuous (f := fun θ : ℝ => (v.1.1.1.1,
      Real.cos θ • v.1.2 + Real.sin θ • e)) (by fun_prop) fun θ h0 => ?_
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h _ _ h0
    simpa [h1, h2] using Real.cos_sq_add_sin_sq θ
  rw [hF, seg, segValue_comp (s := univ) ordConnected_univ hcont.continuousOn (by fun_prop)
    (mapsTo_univ _ _), mul_zero, mul_one]
  exact seg_planeFrame _ h

end MoebiusStrip

end Manifold

end
