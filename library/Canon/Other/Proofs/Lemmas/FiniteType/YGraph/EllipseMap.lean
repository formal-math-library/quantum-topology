import Canon.Other.Proofs.FiniteType.HomologySphere.YGraph
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.SurgeryWindings

/-!
# A map to the circle for each ellipse of a Y-graph

The disc of an ellipse of the standard surgery link lies in the handlebody. So the direction of
its plane vector, made constant away from a neighbourhood of the disc, is carried by a Y-graph to
a map to the circle on the complement of the image of the ellipse, constant away from the image of
that neighbourhood.

## Main results

* `Canon.YGraphSurgery.exists_ellipseMap`
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Canon.YGraphSurgery

open BorromeanTubes
open UnknotTube (V)
open LensGluing (phase)

/-- A periodic path in the circle winds `k` times. -/
def Winds (f : ℝ → Circle) (k : ℤ) : Prop :=
  ∃ L : C(ℝ, ℝ), (∀ t, Circle.exp (L t) = f t) ∧ L (2 * Real.pi) - L 0 = 2 * Real.pi * k

theorem winds_const (z : Circle) : Winds (fun _ => z) 0 :=
  ⟨⟨fun _ => Complex.arg (z : ℂ), continuous_const⟩, fun _ => Circle.exp_arg z, by simp⟩

/-- The ends of a homotopy of periodic paths in the circle wind equally. -/
theorem Winds.of_homotopy (F : ℝ × ℝ → Circle) (hF : Continuous F)
    (hper : ∀ r, F (2 * Real.pi, r) = F (0, r)) {f g : ℝ → Circle} (hf : ∀ t, F (t, 0) = f t)
    (hg : ∀ t, F (t, 1) = g t) {k : ℤ} (h : Winds f k) : Winds g k := by
  obtain ⟨L, hL, hd⟩ := h
  obtain ⟨L', hL', hd'⟩ := winding_of_homotopy ⟨F, hF⟩ hper L
    (fun t => (hL t).trans (hf t).symm) hd
  exact ⟨L', fun t => (hL' t).trans (hg t), hd'⟩

/-! ### The neighbourhood of the disc -/

/-- A closed neighbourhood, in the handlebody, of the disc of an ellipse. -/
def discRegion (k : Fin 3) : Set V :=
  {p | (planeVector (false, k) p).re + |(planeVector (false, k) p).im| ≤ 0}

/-- A plane vector made real and positive outside `x + |y| < 0`. -/
def flatten (z : ℂ) : ℂ := ⟨z.re + 2 * |z.im|, z.im * max 0 (-z.re - |z.im|)⟩

theorem continuous_flatten : Continuous flatten :=
  Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : ℂ =>
    ((z.re + 2 * |z.im|, z.im * max 0 (-z.re - |z.im|)) : ℝ × ℝ)) (by fun_prop)

/-- No point of the segment from a plane vector to its flattening is zero. -/
theorem segment_flatten_ne_zero {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s : ℝ) • z + s • flatten z ≠ 0 := fun h => by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [flatten] at hre him
  by_cases hy : z.im = 0
  · simp [hy] at hre
    exact hz (Complex.ext (by simpa using (by linarith : z.re = 0)) hy)
  have h2 : 1 - s + s * max 0 (-z.re - |z.im|) = 0 :=
    (mul_eq_zero.1 (show z.im * (1 - s + s * max 0 (-z.re - |z.im|)) = 0 by
      linear_combination him)).resolve_left hy
  have h3 : 0 ≤ s * max 0 (-z.re - |z.im|) := mul_nonneg hs.1 (le_max_left _ _)
  have hs1 : s = 1 := by linarith [hs.2]
  subst hs1
  have := abs_pos.2 hy
  have := le_max_right 0 (-z.re - |z.im|)
  linarith

theorem flatten_ne_zero {z : ℂ} (hz : z ≠ 0) : flatten z ≠ 0 := fun h =>
  segment_flatten_ne_zero hz (right_mem_Icc.2 zero_le_one) (by simp [h])

theorem phase_flatten_eq_one {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ z.re + |z.im|) :
    phase (flatten z) = 1 := by
  have hy : max 0 (-z.re - |z.im|) = 0 := max_eq_left (by linarith)
  have e : flatten z = ((z.re + 2 * |z.im| : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [flatten, hy]
  have hpos : 0 < z.re + 2 * |z.im| := by
    rcases (abs_nonneg z.im).eq_or_lt with h0 | h0
    · have hy0 : z.im = 0 := abs_eq_zero.1 h0.symm
      exact lt_of_le_of_ne (by linarith) fun e0 => hz (Complex.ext (by simp; linarith) hy0)
    · linarith
  rw [e]
  rw [phase, Complex.arg_ofReal_of_nonneg hpos.le, Circle.exp_zero]

/-- The direction of the plane vector of an ellipse, made constant away from its disc. -/
def discAngle (k : Fin 3) (p : V) : Circle := phase (flatten (planeVector (false, k) p))

theorem planeVector_ne_zero {c : Bool × Fin 3} {p : V} (hp : p ∉ yGraphComponent c) :
    planeVector c p ≠ 0 := fun h => hp (mem_component_of_planeVector_eq_zero h)

theorem component_subset_discRegion (k : Fin 3) :
    yGraphComponent (false, k) ⊆ discRegion k := fun p hp => by
  obtain ⟨h₁, h₂⟩ := hp
  have e : planeVector (false, k) p = 0 :=
    Complex.ext (by simp [planeVector, h₂]; linarith) (by simp [planeVector, h₂])
  simp [discRegion, e]

theorem discAngle_eq_one {k : Fin 3} {p : V} (hp : p ∉ discRegion k) : discAngle k p = 1 :=
  phase_flatten_eq_one (planeVector_ne_zero fun h => hp (component_subset_discRegion k h))
    (le_of_lt (not_le.1 hp))

theorem continuousAt_discAngle {k : Fin 3} {p : V} (hp : p ∉ yGraphComponent (false, k)) :
    ContinuousAt (discAngle k) p :=
  ContinuousAt.comp (g := phase) (f := fun p => flatten (planeVector (false, k) p))
    (continuousAt_phase (flatten_ne_zero (planeVector_ne_zero hp)))
    (continuous_flatten.comp (continuous_planeVector _)).continuousAt

/-- In coordinates the neighbourhood is bounded. -/
theorem discRegion_bound {k : Fin 3} {p : V} (hp : p ∈ discRegion k) :
    p k ^ 2 / 4 + p (k + 1) ^ 2 + p (k + 2) ^ 2 + |p (k + 2)| ≤ 1 := by
  have : _ ≤ (0 : ℝ) := hp
  simp only [planeVector] at this
  linarith

theorem discRegion_subset_domain (k : Fin 3) : discRegion k ⊆ yGraphDomain := by
  rintro p hp i ⟨h₁, h₂⟩
  have h := discRegion_bound hp
  fin_cases k <;> fin_cases i <;> simp at h₁ h₂ h <;>
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), abs_nonneg (p 0),
      abs_nonneg (p 1), abs_nonneg (p 2), le_abs_self (p 0), le_abs_self (p 1), le_abs_self (p 2)]

theorem isCompact_discRegion (k : Fin 3) : IsCompact (discRegion k) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le ?_ continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : V)) (r := 3)).subset fun p hp => ?_)
  · exact (Complex.continuous_re.comp (continuous_planeVector _)).add
      (Complex.continuous_im.comp (continuous_planeVector _)).abs
  · have h := discRegion_bound hp
    have := abs_nonneg (p (k + 2))
    refine mem_closedBall_zero_iff.2
      ((pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_)
    rw [show ‖p‖ ^ 2 = p k ^ 2 + p (k + 1) ^ 2 + p (k + 2) ^ 2 by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases k <;> simp <;> ring]
    nlinarith [sq_nonneg (p (k + 1)), sq_nonneg (p (k + 2))]

/-- The neighbourhood meets none of the other curves but its leaf and the ellipse through its
disc. -/
theorem notMem_discRegion {c : Bool × Fin 3} {k : Fin 3} {p : V} (hp : p ∈ yGraphComponent c)
    (hc : c.1 = true ∧ c.2 ≠ k ∨ c.1 = false ∧ c.2 = k + 1) : p ∉ discRegion k := fun h => by
  have hb := discRegion_bound h
  obtain ⟨b, j⟩ := c
  rcases hc with ⟨rfl, hj⟩ | ⟨rfl, rfl⟩ <;> obtain ⟨h₁, h₂⟩ := hp
  · fin_cases k <;> fin_cases j <;> simp at hj h₁ h₂ hb <;> simp [h₂] at h₁ hb <;>
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), le_abs_self (p 0),
        le_abs_self (p 1), le_abs_self (p 2)]
  · fin_cases k <;> simp at h₁ h₂ hb <;> simp [h₂] at h₁ hb <;>
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2), sq_abs (p 0), sq_abs (p 1),
        sq_abs (p 2)]

theorem curvePoint_mem (c : Bool × Fin 3) (t : ℝ) : curvePoint c t ∈ yGraphComponent c := by
  rw [curvePoint_eq]
  obtain ⟨b, j⟩ := c
  cases b <;> fin_cases j <;>
    simp [yGraphComponent, componentCentre, componentMap, ellipseMap, leafMap] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

theorem continuous_curvePoint (c : Bool × Fin 3) : Continuous (curvePoint c) :=
  (isLocalDiffeomorph_affineTube (by norm_num) _ _).contMDiff.continuous.comp
    (Circle.exp.continuous.prodMk continuous_const)

/-- About its ellipse the flattened direction winds along the leaf as the direction does. -/
theorem winds_discAngle_leaf (j : Fin 3) :
    Winds (fun t => discAngle j (curvePoint (true, j) t)) (-1) := by
  obtain ⟨L, hL, hd⟩ := exists_winding_curves (true, j) (false, j) (.inl rfl) (by simp)
  rw [if_pos rfl] at hd
  let cl : ℝ → ℝ := fun r => max 0 (min 1 r)
  let z : ℝ → ℂ := fun t => planeVector (false, j) (curvePoint (true, j) t)
  have hz : ∀ t, z t ≠ 0 := fun t h => by
    have h1 := mem_component_of_planeVector_eq_zero h
    obtain ⟨h₁, h₂⟩ := curvePoint_mem (true, j) t
    obtain ⟨h₃, h₄⟩ := h1
    fin_cases j <;> simp at h₁ h₂ h₃ h₄ <;> simp [h₂, h₄] at h₁ h₃ <;> nlinarith
  refine Winds.of_homotopy
    (fun v : ℝ × ℝ => phase ((1 - cl v.2 : ℝ) • z v.1 + cl v.2 • flatten (z v.1))) ?_ ?_
    (f := fun t => phase (z t)) (fun t => by simp [cl]) (fun t => by simp [cl, z, discAngle])
    ⟨L, hL, hd⟩
  · refine continuous_iff_continuousAt.2 fun v => ContinuousAt.comp (g := phase)
      (continuousAt_phase (segment_flatten_ne_zero (hz _) ⟨le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩)) ?_
    have hzc : Continuous z := (continuous_planeVector _).comp (continuous_curvePoint _)
    have hcl : Continuous cl := by fun_prop
    exact (((continuous_const.sub (hcl.comp continuous_snd)).smul (hzc.comp continuous_fst)).add
      ((hcl.comp continuous_snd).smul
        (continuous_flatten.comp (hzc.comp continuous_fst)))).continuousAt
  · intro r
    simp [z, curvePoint]

/-! ### Its image under a Y-graph -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : ManifoldOrientation (𝓡 3) M} {e : V → M}

/-- A Y-graph carries the direction about an ellipse to a map to the circle off the image of the
ellipse, which is one outside the image of the neighbourhood of the disc. -/
theorem exists_ellipseMap (he : IsYGraph o e) (k : Fin 3) :
    ∃ θ : C(↥(e '' yGraphComponent (false, k))ᶜ, Circle),
      (∀ p ∈ yGraphDomain, ∀ q : ↥(e '' yGraphComponent (false, k))ᶜ, q.1 = e p →
        θ q = discAngle k p) ∧
      ∀ q : ↥(e '' yGraphComponent (false, k))ᶜ, q.1 ∉ e '' discRegion k → θ q = 1 := by
  classical
  let F : M → Circle := fun q =>
    if h : q ∈ range (fun p : yGraphDomain => e p) then discAngle k h.choose.1 else 1
  have hF : ∀ p : yGraphDomain, F (e p) = discAngle k p := fun p => by
    have h : e p ∈ range (fun p : yGraphDomain => e p) := ⟨p, rfl⟩
    simp only [F, dif_pos h]
    rw [he.isOpenEmbedding.injective h.choose_spec]
  have hF1 : ∀ q, q ∉ e '' discRegion k → F q = 1 := fun q hq => by
    by_cases h : q ∈ range (fun p : yGraphDomain => e p)
    · obtain ⟨p, rfl⟩ := h
      exact (hF p).trans (discAngle_eq_one fun hp => hq ⟨p, hp, rfl⟩)
    · exact dif_neg h
  have hclosed : IsClosed (e '' discRegion k) :=
    ((isCompact_discRegion k).image_of_continuousOn fun p hp =>
      (he.isLocalDiffeomorphAt p (discRegion_subset_domain k hp)).contMDiffAt.continuousAt
        |>.continuousWithinAt).isClosed
  refine ⟨⟨fun q => F q.1, continuous_iff_continuousAt.2 fun q => ?_⟩,
    fun p hp q hq => ?_, fun q hq => hF1 _ hq⟩
  · refine ContinuousAt.comp (g := F) ?_ continuous_subtype_val.continuousAt
    by_cases hq : q.1 ∈ e '' discRegion k
    · obtain ⟨p, hp, hpq⟩ := hq
      have hd := discRegion_subset_domain k hp
      rw [← hpq]
      refine (he.isOpenEmbedding.continuousAt_iff (g := F) (x := ⟨p, hd⟩)).1 ?_
      have hc : (fun p : yGraphDomain => F (e p)) = fun p => discAngle k p.1 := funext hF
      show ContinuousAt (fun p : yGraphDomain => F (e p)) _
      rw [hc]
      exact ContinuousAt.comp (g := discAngle k)
        (continuousAt_discAngle fun hm => q.2 ⟨p, hm, hpq⟩) continuous_subtype_val.continuousAt
    · refine continuousAt_const.congr (f := fun _ => (1 : Circle)) ?_
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with r hr using (hF1 r hr).symm
  · show F q.1 = _
    rw [hq]
    exact hF ⟨p, hp⟩

end Canon.YGraphSurgery

end
