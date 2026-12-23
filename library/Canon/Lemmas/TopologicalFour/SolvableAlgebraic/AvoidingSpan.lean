/-
A spanning surface of one component of a link that misses the tubes of the other components.
-/
import Canon.Lemmas.Analysis.CircleValuedSard
import Canon.Lemmas.Knot.OrientedSpanComponent
import Canon.Lemmas.Knot.SeifertRegularLevel
import Canon.Lemmas.Knot.SpanType
import Canon.Lemmas.Knot.TubeAngleNormal
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.AvoidingLevel

/-!
# Spanning surfaces that avoid the other components

A regular level, away from zero, of the angle map of a component that vanishes near the other
components (`TopologicalFour.SolvableAlgebraic.exists_angleMap_avoiding`) contains a spanning
surface of the component.  It misses the other unit solid tori and meets the unit solid torus of
the component in the points whose disc coordinate is on one ray.

## Main results

* `TopologicalFour.SolvableAlgebraic.exists_avoidingSpan`: the surface, with its angle map.
-/

open scoped Manifold ContDiff Topology
open Set Metric AddCircle Knot

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The image of a link with one component taken from a link is the image of that component. -/
theorem carrier_component (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    (L.component i).carrier = range (L i) := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

/-- A nonzero complex number lies on the ray of angle `θ` exactly if, turned back by `θ`, it is
a nonnegative real number. -/
theorem exp_neg_mul_mem_ray_iff {θ : ℝ} {w : ℂ} :
    (Complex.exp (-θ * Complex.I) * w).im = 0 ∧ 0 ≤ (Complex.exp (-θ * Complex.I) * w).re ↔
      ∃ u : ℝ, 0 ≤ u ∧ w = u * Complex.exp (θ * Complex.I) := by
  have h1 : Complex.exp (-θ * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨(Complex.exp (-θ * Complex.I) * w).re, h3, ?_⟩
    have h4 : ((Complex.exp (-θ * Complex.I) * w).re : ℂ) = Complex.exp (-θ * Complex.I) * w :=
      Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h2.symm)
    rw [h4, mul_comm, ← mul_assoc, mul_comm (Complex.exp _) (Complex.exp (-θ * Complex.I)), h1,
      one_mul]
  · rintro ⟨u, hu, rfl⟩
    rw [mul_left_comm, h1, mul_one]
    exact ⟨Complex.ofReal_im u, by simpa using hu⟩

/-- **A spanning surface avoiding the other components.**  A component of a link with a tube `T`,
whose parallel does not link it and which is linked with no other component, bounds a compact
connected orientable surface `G` in a regular level `c` of a map `ψ` to the circle `ℝ / 4π`,
smooth off the component and twice the angle near it up to a sign; `G` is a smooth surface off the
component, misses the other unit solid tori and meets that of the component in the points on the
ray of angle `θ`. -/
theorem exists_avoidingSpan (T : Tube L) (i : Fin n)
    (hself : linkingIntegral (L i) (fun t => T i (t, 1)) = 0)
    (hpair : ∀ j, j ≠ i → linkingIntegral (L i) (L j) = 0) :
    ∃ (σ : ℤ) (ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi))
      (c : AddCircle (4 * Real.pi)) (θ : ℝ) (G : Set (EuclideanSpace ℝ (Fin 3))),
      (σ = 1 ∨ σ = -1) ∧ HasSmoothLiftsOn ψ (range (L i))ᶜ ∧
      (∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
        ψ (T i (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi))) ∧
      IsRegularValueOn ψ (range (L i))ᶜ c ∧ G ⊆ range (L i) ∪ {x | ψ x = c} ∧
      IsCompact G ∧
      ((∃ h, Surface.IsOfType G h 1 0) ∧ ∃ ν, IsOrientedSpan (L.component i) G ν) ∧
      (∀ p ∈ G \ range (L i), IsSurfaceAt G p) ∧
      (∀ j, j ≠ i → ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T j (t, w) ∉ G) ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        (T i (t, w) ∈ G ↔ ∃ u : ℝ, 0 ≤ u ∧ w = u * Complex.exp (θ * Complex.I)) := by
  obtain ⟨σ, ψ, R, hσ, hψ, hψT, hψ0, hfar⟩ := exists_angleMap_avoiding T i hself hpair
  set K := L.component i
  have hKr : K.carrier = range (L i) := carrier_component L i
  set T₁ : Tube K := T.componentTube i
  have hKc : IsCompact K.carrier := by
    rw [hKr]
    have h := T.isCompact_image_prod i (isCompact_singleton (x := (0 : ℂ)))
    convert h using 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(t, 0), ⟨mem_univ _, rfl⟩, T.core i t⟩
    · rintro ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      obtain rfl : w = 0 := hw
      exact ⟨t, (T.core i t).symm⟩
  have hψK : HasSmoothLiftsOn ψ K.carrierᶜ := hKr ▸ hψ
  have hIopen : IsOpen ((↑) '' Ioo (1 : ℝ) (4 * Real.pi - 1) : Set (AddCircle (4 * Real.pi))) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hIne : ((↑) '' Ioo (1 : ℝ) (4 * Real.pi - 1) : Set (AddCircle (4 * Real.pi))).Nonempty :=
    ⟨_, ⟨2, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩, rfl⟩⟩
  obtain ⟨c, ⟨c₀, hc₀, rfl⟩, hc⟩ := exists_mem_isRegularValueOn hψK hIopen hIne
  -- the class of a small number is not the level
  have hsmall : ∀ s : ℝ, |s| < 1 → (s : AddCircle (4 * Real.pi)) ≠ c₀ := by
    intro s hs h
    have hne : s ≠ c₀ := fun h' => by
      have := (abs_lt.1 hs).2
      linarith [hc₀.1]
    refine hne (eq_of_coe_eq_of_abs_sub_lt h ?_)
    rw [abs_of_pos (show (0 : ℝ) < 4 * Real.pi by positivity), abs_lt]
    constructor <;> linarith [(abs_lt.1 hs).1, (abs_lt.1 hs).2, hc₀.1, hc₀.2]
  set G₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    K.carrier ∪ {x | ψ x = (c₀ : AddCircle (4 * Real.pi))} with hG₀
  have hG₀c : IsCompact G₀ := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_union_levelSet_of_hasSmoothLiftsOn hKc.isClosed hψK _) (hKc.isBounded.union ?_)
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := R)).subset
      fun x hx => ?_
    rw [mem_ball_zero_iff]
    by_contra hle
    obtain ⟨s, hs, hsx⟩ := hfar x (not_lt.1 hle)
    exact hsmall s hs (hsx.trans hx)
  obtain ⟨ν, hν, hν1, hνo⟩ := T₁.exists_normal_of_angleMap hσ one_pos hψK hψT hc
  have hspan : IsOrientedSpan K (connectedComponentIn G₀ (K 0 0)) ν :=
    IsOrientedSpan.of_connectedComponentIn hG₀c
      (fun p hp => isSurfaceAt_levelSet_of_isRegularValueOn hKc.isClosed hψK hc hp)
      (fun p hp => T₁.isSurfaceWithEdgeAt_of_angleMap hσ one_pos hψT _ hp) hν hν1 hνo
  obtain ⟨h, hh, -, -⟩ := hspan.exists_isOfType
  set G := connectedComponentIn G₀ (K 0 0)
  have hGsub : G ⊆ range (L i) ∪ {x | ψ x = (c₀ : AddCircle (4 * Real.pi))} := by
    rw [← hKr]
    exact connectedComponentIn_subset _ _
  refine ⟨σ, ψ, c₀, σ * c₀ / 2, G, hσ, hψ, hψT, hKr ▸ hc, hGsub, hspan.isCompact,
    ⟨⟨h, hh⟩, ν, hspan⟩,
    hKr ▸ hspan.isSurfaceAt,
    fun j hj t w hw hmem => ?_, fun t w hw => ?_⟩
  · rcases hGsub hmem with ⟨s, hs⟩ | hlev
    · rw [← T.core i s] at hs
      exact hj (T.injective hs).1.symm
    · have h0 : ψ (T j (t, w)) = (c₀ : AddCircle (4 * Real.pi)) := hlev
      rw [hψ0 j hj t w hw, ← AddCircle.coe_zero] at h0
      exact hsmall 0 (by simp) h0
  · -- the level in the unit solid torus of the component
    have hlev : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T i (t, w) ∈ G₀ ↔
        ∃ u : ℝ, 0 ≤ u ∧ w = u * Complex.exp ((σ * c₀ / 2 : ℝ) * Complex.I)) := by
      intro t w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · rw [T.core i t]
        exact iff_of_true (Or.inl (hKr ▸ mem_range_self t)) ⟨0, le_rfl, by simp⟩
      · rw [← exp_neg_mul_mem_ray_iff, ← Knot.Tube.coe_two_mul_arg_eq_iff hσ hw0 c₀, ← hψT t w hw0 hw,
          hG₀, hKr, mem_union, or_iff_right]
        · rfl
        · exact T₁.apply_mem_compl_range 0 t hw0
    refine ⟨fun hmem => (hlev t w hw).1 (connectedComponentIn_subset _ _ hmem), ?_⟩
    rintro ⟨u, hu, rfl⟩
    set e := Complex.exp ((σ * c₀ / 2 : ℝ) * Complex.I) with he
    have hne : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
    have hu1 : u ≤ 1 := by
      rwa [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at hw
    have hmapsto : MapsTo (fun v : ℝ => T i (t, v * e)) (Icc 0 u) G₀ := by
      intro v hv
      refine (hlev t _ ?_).2 ⟨v, hv.1, rfl⟩
      rw [norm_mul, hne, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv.1]
      exact hv.2.trans hu1
    have hcore : L i t ∈ G :=
      carrier_subset_connectedComponentIn (K := K) (G := G₀) subset_union_left
        (hKr ▸ mem_range_self t)
    have hseg : (fun v : ℝ => T i (t, v * e)) '' Icc 0 u ⊆ connectedComponentIn G₀ (L i t) :=
      (isPreconnected_Icc.image _ ((T.continuous i).comp (by fun_prop)).continuousOn)
        |>.subset_connectedComponentIn ⟨0, left_mem_Icc.2 hu, by simp [T.core]⟩ hmapsto.image_subset
    rw [show G = connectedComponentIn G₀ (L i t) from connectedComponentIn_eq hcore]
    exact hseg ⟨u, right_mem_Icc.2 hu, rfl⟩

end TopologicalFour.SolvableAlgebraic
