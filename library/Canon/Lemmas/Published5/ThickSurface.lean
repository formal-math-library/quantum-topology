/-
The middle level of a thick surface.
-/
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.Published5.HoledTorus
import Canon.Lemmas.Surface.DiscType
import Canon.Published5.ThickSurface

/-!
# The middle level of a thick surface

The middle level of a thick surface of a knot is a Seifert surface of genus one of this knot.

## Main results

* `Published5.IsThickSurface.isOfType_middle`: the middle level has genus one and one boundary
  circle.
* `Published5.IsThickSurface.isSeifertSurface_middle`: it is a Seifert surface of the knot.
-/

open Set
open scoped Manifold ContDiff

namespace Published5

/-- The torus with one hole is a surface of genus one with one boundary circle. -/
theorem isOfType_holedTorus : Surface.IsOfType holedTorus 1 1 0 := HoledTorus.isOfType

/-- The boundary of the torus with one hole. -/
theorem frontier_holedTorus : frontier holedTorus = {p | (p.1 : ℂ).re + (p.2 : ℂ).re = 1} :=
  HoledTorus.frontier_eq

/-- The torus with one hole is compact. -/
theorem isCompact_holedTorus : IsCompact holedTorus :=
  (isClosed_le (by fun_prop) continuous_const).isCompact

namespace IsThickSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
  {e : (Circle × Circle) × ℝ → M}

/-- The middle level of a thick surface has genus one and one boundary circle. -/
theorem isOfType_middle (h : IsThickSurface o K e) :
    Surface.IsOfType ↥(e '' (holedTorus ×ˢ {0})) 1 1 0 := by
  have := K.t2Space
  have : CompactSpace ↥holedTorus := isCompact_iff_compactSpace.1 isCompact_holedTorus
  have h0 : ∀ p ∈ holedTorus, (p, (0 : ℝ)) ∈ holedTorus ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp, by norm_num⟩
  let f : ↥holedTorus → ↥(e '' (holedTorus ×ˢ {0})) :=
    fun p => ⟨e (p, 0), (p, 0), ⟨p.2, mem_singleton _⟩, rfl⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
    have hc : ContinuousAt e ((p : Circle × Circle), (0 : ℝ)) :=
      (h.isLocalDiffeomorphAt _ (h0 p p.2)).1.contMDiffAt.continuousAt
    exact hc.comp (f := fun p : holedTorus => ((p : Circle × Circle), (0 : ℝ)))
      (by fun_prop)
  have hb : Function.Bijective f := by
    constructor
    · intro p q hpq
      exact Subtype.ext (congrArg Prod.fst
        (h.injOn (h0 p p.2) (h0 q q.2) (congrArg Subtype.val hpq)))
    · rintro ⟨_, ⟨p, t⟩, ⟨hp, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨⟨p, hp⟩, rfl⟩
  exact isOfType_holedTorus.of_homeomorph
    (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb))

/-- Near a point of its middle level a thick surface is a product: on a neighbourhood of the point
there are coordinates, inverse to `e`, in which the middle level is the torus with one hole. -/
theorem exists_coordinates (h : IsThickSurface o K e) {p : Circle × Circle} (hp : p ∈ holedTorus) :
    ∃ (U : Set M) (c : M → (Circle × Circle) × ℝ), IsOpen U ∧ e (p, 0) ∈ U ∧
      ContMDiffOn (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ c U ∧
        (∀ᶠ q in nhds (p, 0), c (e q) = q) ∧
          ∀ x ∈ U, ∀ S ⊆ holedTorus, x ∈ e '' (S ×ˢ {0}) ↔ (c x).2 = 0 ∧ (c x).1 ∈ S := by
  have := K.t2Space
  have h0 : ∀ p ∈ holedTorus, (p, (0 : ℝ)) ∈ holedTorus ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp, by norm_num⟩
  obtain ⟨Φ, hΦ, heq⟩ := (h.isLocalDiffeomorphAt _ (h0 p hp)).1
  have hcpt : IsCompact (e '' ((holedTorus ×ˢ {0}) \ Φ.source)) := by
    refine ((isCompact_holedTorus.prod isCompact_singleton).diff
      Φ.open_source).image_of_continuousOn ?_
    rintro ⟨q, t⟩ ⟨⟨hq, ht⟩, -⟩
    obtain rfl : t = 0 := ht
    exact (h.isLocalDiffeomorphAt _ (h0 q hq)).1.contMDiffAt.continuousAt.continuousWithinAt
  have hleft : ∀ q ∈ Φ.source, Φ.invFun (e q) = q := fun q hq => by
    rw [heq hq]
    exact Φ.left_inv hq
  refine ⟨Φ.target \ e '' ((holedTorus ×ˢ {0}) \ Φ.source), Φ.invFun,
    Φ.open_target.sdiff hcpt.isClosed, ⟨?_, ?_⟩, Φ.contMDiffOn_invFun.mono sdiff_subset,
    Filter.mem_of_superset (Φ.open_source.mem_nhds hΦ) hleft, fun x hx S hS => ⟨?_, ?_⟩⟩
  · rw [heq hΦ]
    exact Φ.map_source hΦ
  · rintro ⟨⟨q, t⟩, ⟨⟨hq, ht⟩, hq'⟩, hqe⟩
    obtain rfl : t = 0 := ht
    exact hq' (h.injOn (h0 q hq) (h0 p hp) hqe ▸ hΦ)
  · rintro ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    obtain rfl : t = 0 := ht
    by_cases hs : (q, (0 : ℝ)) ∈ Φ.source
    · rw [hleft _ hs]
      exact ⟨rfl, hq⟩
    · exact (hx.2 ⟨_, ⟨⟨hS hq, mem_singleton _⟩, hs⟩, rfl⟩).elim
  · rintro ⟨h1, h2⟩
    exact ⟨Φ.invFun x, ⟨h2, h1⟩, (heq (Φ.map_target hx.1)).trans (Φ.right_inv hx.1)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The chain rule along a curve. -/
theorem mfderiv_curve {γ : ℝ → M} {f : M → ℝ} {t a : ℝ}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t)
    (h : HasDerivAt (f ∘ γ) a t) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ t (1 : ℝ)) = a := by
  have := mfderiv_comp t hf hγ
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv] at this
  exact (DFunLike.congr_fun this (1 : ℝ)).symm.trans (one_smul ℝ a)

/-- The function `1 - cos x - cos y` on the product of the torus and the line. -/
noncomputable def height (q : (Circle × Circle) × ℝ) : ℝ := 1 - (q.1.1 : ℂ).re - (q.1.2 : ℂ).re

/-- The function `height` is smooth. -/
theorem contMDiff_height : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ height := by
  have hre : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun z : Circle => (z : ℂ).re) :=
    Complex.reCLM.contMDiff.comp PlanarDomain.contMDiff_coe_circle
  exact (contMDiff_const.sub (hre.comp (contMDiff_fst.comp contMDiff_fst))).sub
    (hre.comp (contMDiff_snd.comp contMDiff_fst))

/-- A curve through a boundary point of the torus with one hole that crosses the boundary. -/
theorem exists_curve {p : Circle × Circle} (hp : (p.1 : ℂ).re + (p.2 : ℂ).re = 1) :
    ∃ (γ : ℝ → Circle × Circle) (s a : ℝ), ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ γ ∧
      HasDerivAt (fun t => height (γ t, 0)) a s ∧ a ≠ 0 ∧ γ s = p := by
  obtain ⟨z₁, z₂⟩ := p
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z₁
  obtain ⟨u, rfl⟩ := Circle.exp_surjective z₂
  simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hp
  simp only [height]
  by_cases hs : Real.sin s = 0
  · refine ⟨fun t => (Circle.exp s, Circle.exp t), u, Real.sin u,
      contMDiff_const.prodMk contMDiff_circleExp, ?_, fun hu => ?_, rfl⟩
    · simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      simpa using (Real.hasDerivAt_cos u).const_sub (1 - Real.cos s)
    · rcases Real.sin_eq_zero_iff_cos_eq.1 hs with h1 | h1 <;>
        rcases Real.sin_eq_zero_iff_cos_eq.1 hu with h2 | h2 <;> norm_num [h1, h2] at hp
  · refine ⟨fun t => (Circle.exp t, Circle.exp u), s, Real.sin s,
      contMDiff_circleExp.prodMk contMDiff_const, ?_, hs, rfl⟩
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    simpa using ((Real.hasDerivAt_cos s).const_sub 1).sub_const (Real.cos u)

omit [IsManifold (𝓡 3) ∞ M] in
/-- A curve that crosses the boundary of the torus with one hole gives a tangent vector of the
middle level along which the height changes. -/
theorem exists_tangent {c : M → (Circle × Circle) × ℝ} {γ : ℝ → Circle × Circle} {s a : ℝ}
    (he : MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (γ s, 0))
    (hce : ∀ᶠ q in nhds (γ s, 0), c (e q) = q)
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (c x).2) (e (γ s, 0)))
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => height (c x)) (e (γ s, 0)))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) γ s)
    (ha : HasDerivAt (fun t => height (γ t, 0)) a s) :
    ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (c x).2) (e (γ s, 0)) w = (0 : ℝ) ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => height (c x)) (e (γ s, 0)) w = a := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => e (γ t, 0)) s :=
    he.comp s (hγ.prodMk mdifferentiableAt_const)
  have hev : ∀ᶠ t in nhds s, c (e (γ t, 0)) = (γ t, 0) :=
    (hγ.continuousAt.prodMk continuousAt_const).eventually hce
  refine ⟨_, mfderiv_curve hf hd ((hasDerivAt_const s 0).congr_of_eventuallyEq ?_),
    mfderiv_curve hg hd (ha.congr_of_eventuallyEq ?_)⟩
  · filter_upwards [hev] with t ht
    exact congrArg Prod.snd ht
  · filter_upwards [hev] with t ht
    exact congrArg height ht

/-- The middle level of a thick surface of `K` is a Seifert surface of `K`. -/
theorem isSeifertSurface_middle (h : IsThickSurface o K e) :
    Knot.IsSeifertSurface K (e '' (holedTorus ×ˢ {0})) := by
  have hfr : frontier holedTorus ⊆ holedTorus := isCompact_holedTorus.isClosed.frontier_subset
  have hd : ∀ {p : Circle × Circle}, p ∈ holedTorus →
      MDifferentiableAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) e (p, 0) := fun hp =>
    (h.isLocalDiffeomorphAt _ ⟨hp, by norm_num⟩).1.mdifferentiableAt (by simp)
  -- the coordinate of the interval has nonzero differential
  have hv : ∀ {p : Circle × Circle} {c : M → (Circle × Circle) × ℝ}, p ∈ holedTorus →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (c x).2) (e (p, 0)) →
        (∀ᶠ q in nhds (p, 0), c (e q) = q) →
          ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (c x).2) (e (p, 0)) v = (1 : ℝ) := by
    intro p c hp hc hce
    refine ⟨_, mfderiv_curve (γ := fun t => e (p, t)) (t := 0) hc ?_ ?_⟩
    · exact (hd hp).comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    · refine (hasDerivAt_id 0).congr_of_eventuallyEq ?_
      have : ContinuousAt (fun t : ℝ => (p, t)) 0 := by fun_prop
      filter_upwards [this.eventually hce] with t ht
      exact congrArg Prod.snd ht
  refine ⟨⟨1, isOfType_middle h⟩, ?_, ?_⟩
  · rintro _ ⟨⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩, hpK⟩
    obtain rfl : t = 0 := ht
    obtain ⟨U, c, hU, hpU, hc, hce, hF⟩ := exists_coordinates h hp
    have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (c x).2) U := contMDiff_snd.comp_contMDiffOn hc
    have hpK : p ∉ frontier holedTorus := fun hp' =>
      hpK (h.image_frontier ▸ ⟨_, ⟨hp', mem_singleton _⟩, rfl⟩)
    obtain ⟨v, hv⟩ := hv hp
      ((hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)) hce
    have hlt : 0 < height (c (e (p, 0))) := by
      rw [hce.self_of_nhds]
      rw [frontier_holedTorus] at hpK
      have := lt_of_le_of_ne hp hpK
      simp only [height]
      linarith
    refine Knot.isSurfaceAt_of_levelSet (U := U ∩ (height ∘ c) ⁻¹' Ioi 0) (f := fun x => (c x).2)
      ((contMDiff_height.comp_contMDiffOn hc).continuousOn.isOpen_inter_preimage hU isOpen_Ioi)
      ⟨hpU, hlt⟩ (hf.mono inter_subset_left) (fun h0 => ?_) ?_
    · rw [h0] at hv
      exact (zero_ne_one : (0 : ℝ) ≠ 1) hv
    · ext x
      refine and_congr_left fun ⟨hx, hx'⟩ => ?_
      rw [hF x hx _ subset_rfl]
      refine and_iff_left ?_
      have hx' : 0 < height (c x) := hx'
      simp only [height] at hx'
      change ((c x).1.1 : ℂ).re + ((c x).1.2 : ℂ).re ≤ 1
      linarith
  · intro x hx
    rw [← h.image_frontier] at hx
    obtain ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩ := hx
    obtain rfl : t = 0 := ht
    have hp' := hfr hp
    obtain ⟨U, c, hU, hpU, hc, hce, hF⟩ := exists_coordinates h hp'
    have hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => (c x).2) U := contMDiff_snd.comp_contMDiffOn hc
    have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun x => height (c x)) U :=
      contMDiff_height.comp_contMDiffOn hc
    have hf' := (hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
    have hg' := (hg.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
    obtain ⟨v, hv⟩ := hv hp' hf' hce
    obtain ⟨w, hw, hw'⟩ : ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (c x).2) (e (p, 0)) w = (0 : ℝ) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => height (c x)) (e (p, 0)) w ≠ (0 : ℝ) := by
      clear hv hF v
      rw [frontier_holedTorus] at hp
      obtain ⟨γ, s, a, hγ, ha, ha0, rfl⟩ := exists_curve hp
      obtain ⟨w, hw, hw'⟩ := exists_tangent (hd hp') hce hf' hg' (hγ.mdifferentiableAt (by simp)) ha
      exact ⟨w, hw, hw'.trans_ne ha0⟩
    refine Knot.isSurfaceWithEdgeAt_of_levelSet hU hpU hf hg (v := v) (w := w)
      (by rw [hv]; exact (one_ne_zero : (1 : ℝ) ≠ 0)) hw hw' ?_ ?_
    · ext x
      refine and_congr_left fun hx => ?_
      rw [hF x hx _ subset_rfl]
      refine and_congr_right fun _ => ?_
      change ((c x).1.1 : ℂ).re + ((c x).1.2 : ℂ).re ≤ 1 ↔ 0 ≤ height (c x)
      simp only [height]
      constructor <;> intro <;> linarith
    · ext x
      refine and_congr_left fun hx => ?_
      rw [← h.image_frontier, hF x hx _ hfr]
      refine and_congr_right fun _ => ?_
      rw [frontier_holedTorus]
      change ((c x).1.1 : ℂ).re + ((c x).1.2 : ℂ).re = 1 ↔ height (c x) = 0
      simp only [height]
      constructor <;> intro <;> linarith

end IsThickSurface

end Published5
