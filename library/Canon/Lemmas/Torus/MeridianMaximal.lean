/-
The meridian of the torus: a smooth circle that no disjoint circle complements without separating.
-/
import Canon.Lemmas.Jordan.Theta
import Canon.Lemmas.Topology.Separating
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The meridian of the torus

## Main results

* `Torus.isSmoothEmbedding_prodMk_const`: the circles `z ↦ (z, c)` are smoothly embedded.
* `Torus.not_isConnected_compl_meridian_union`: with any circle that misses it, it separates.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace Torus

/-- Each circle `z ↦ (z, c)` of the torus is smoothly embedded. -/
theorem isSmoothEmbedding_prodMk_const (c : Circle) :
    Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞
      (fun z : Circle => ((z, c) : Circle × Circle)) := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin 1)) fun z => ?_,
    isEmbedding_prodMkLeft c⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    (continuous_id.prodMk continuous_const).continuousAt
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
    (chartAt _ z) (chartAt _ (z, c)) (mem_chart_source _ _) (mem_chart_source _ _)
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_
  intro u hu
  have h1 : (chartAt (EuclideanSpace ℝ (Fin 1)) z).symm u ∈ (chartAt _ z).source :=
    (chartAt _ z).map_target (by simpa using hu)
  refine Prod.ext ?_ ?_
  · simpa using (chartAt (EuclideanSpace ℝ (Fin 1)) z).right_inv (by simpa using hu)
  · have : (chartAt (EuclideanSpace ℝ (Fin 1)) c) c = 0 := by
      let v : Metric.sphere (0 : ℂ) 1 := c
      change stereographic' 1 (-v) v = 0
      simp only [stereographic', OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      rw [stereographic_neg_apply]
      exact (OrthonormalBasis.fromOrthogonalSpanSingleton 1
        (ne_zero_of_mem_unit_sphere (-v))).repr.map_zero
    simpa using this

/-- The circle `z ↦ (z, 1)` of the torus is smoothly embedded. -/
theorem isSmoothEmbedding_prodMk_one :
    Manifold.IsSmoothEmbedding (𝓡 1) ((𝓡 1).prod (𝓡 1)) ∞
      (fun z : Circle => ((z, 1) : Circle × Circle)) :=
  isSmoothEmbedding_prodMk_const 1

/-- The image of the meridian. -/
theorem range_prodMk_one :
    range (fun z : Circle => ((z, 1) : Circle × Circle)) = univ ×ˢ {1} := by
  ext ⟨a, b⟩
  simp [eq_comm]

/-- The meridian and a circle that misses it together separate the torus. -/
theorem not_isConnected_compl_meridian_union {δ : Circle → Circle × Circle} (hδ : Continuous δ)
    (hinj : Injective δ) (hd : Disjoint (range δ) (univ ×ˢ {1})) :
    ¬ IsConnected (univ ×ˢ ({1} : Set Circle) ∪ range δ)ᶜ := by
  intro hcon
  let W : Set (Circle × Circle) := {p | p.2 ≠ 1}
  have hWo : IsOpen W := isOpen_ne.preimage continuous_snd
  have hW : ∀ p, p ∈ W ↔ p ∉ (univ : Set Circle) ×ˢ ({1} : Set Circle) := fun p => by simp [W]
  -- the annulus chart of the torus without the meridian
  let F : Circle × Circle → ℂ := fun p => (Real.exp (Complex.arg (-(p.2 : ℂ))) : ℂ) * p.1
  let A : Set ℂ := {x | x ≠ 0 ∧ Real.log ‖x‖ ∈ Ioo (-Real.pi) Real.pi}
  have hslit : ∀ p ∈ W, -(p.2 : ℂ) ∈ Complex.slitPlane := fun p hp => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h => hp (Circle.ext ?_), by simp⟩
    have h' : ((‖-(p.2 : ℂ)‖ : ℂ)) * Complex.exp ((-(p.2 : ℂ)).arg * Complex.I) = -(p.2 : ℂ) :=
      Complex.norm_mul_exp_arg_mul_I _
    rw [h, norm_neg, Circle.norm_coe, Complex.exp_pi_mul_I] at h'
    simpa using h'.symm
  have hFc : ContinuousOn F W := by
    refine ContinuousOn.mul ?_ (continuous_subtype_val.comp continuous_fst).continuousOn
    intro p hp
    exact (Complex.continuous_ofReal.comp Real.continuous_exp).continuousAt.comp_continuousWithinAt
      (ContinuousAt.comp_continuousWithinAt (f := fun q : Circle × Circle => -(q.2 : ℂ))
        (Complex.continuousAt_arg (hslit p hp))
        ((continuous_subtype_val.comp continuous_snd).neg.continuousWithinAt))
  have hnorm : ∀ p, ‖F p‖ = Real.exp (Complex.arg (-(p.2 : ℂ))) := fun p => by
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hFi : InjOn F W := by
    intro p hp q hq h
    have ha : Complex.arg (-(p.2 : ℂ)) = Complex.arg (-(q.2 : ℂ)) :=
      Real.exp_injective (by rw [← hnorm, ← hnorm, h])
    refine Prod.ext (Circle.ext ?_) (Circle.ext (neg_injective (Complex.ext_norm_arg (by rw [norm_neg, norm_neg, Circle.norm_coe, Circle.norm_coe]) ha)))
    have h' : (Real.exp (Complex.arg (-(q.2 : ℂ))) : ℂ) * p.1 =
        (Real.exp (Complex.arg (-(q.2 : ℂ))) : ℂ) * q.1 := by
      simpa only [F, ha] using h
    exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h'
  have hA : IsOpen A := by
    refine (continuousOn_id.norm.log fun x hx => ?_).isOpen_inter_preimage isOpen_ne isOpen_Ioo
    exact norm_ne_zero_iff.2 hx
  have hFA : ∀ p ∈ W, F p ∈ A := fun p hp => by
    refine ⟨norm_ne_zero_iff.1 (by rw [hnorm]; exact (Real.exp_pos _).ne'), ?_⟩
    rw [hnorm, Real.log_exp]
    exact ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.mem_slitPlane_iff_arg.1 (hslit p hp)).1⟩
  have hAF : ∀ x ∈ A, ∃ p ∈ W, F p = x := by
    rintro x ⟨hx0, hx⟩
    let w : Circle := ⟨-(Circle.exp (Real.log ‖x‖) : ℂ), mem_sphere_zero_iff_norm.2 (by simp)⟩
    let z : Circle := ⟨x / ‖x‖, mem_sphere_zero_iff_norm.2 (by simp [hx0])⟩
    have harg : Complex.arg (-(w : ℂ)) = Real.log ‖x‖ := by
      simp only [w, neg_neg]
      exact Circle.arg_exp hx.1 hx.2.le
    refine ⟨(z, w), fun h => ?_, ?_⟩
    · have hw : Complex.arg (-(w : ℂ)) = Real.pi := by simp [show w = 1 from h]
      exact hx.2.ne (harg ▸ hw)
    · show (Real.exp (Complex.arg (-(w : ℂ))) : ℂ) * (z : ℂ) = x
      rw [harg, Real.exp_log (norm_pos_iff.2 hx0)]
      exact mul_div_cancel₀ x (by exact_mod_cast norm_ne_zero_iff.2 hx0)
  have hδW : ∀ z, δ z ∈ W := fun z =>
    (hW _).2 (Set.disjoint_left.1 hd (mem_range_self z))
  have hJ : Jordan.IsJordanCurve (F '' range δ) :=
    ⟨F ∘ δ, hFc.comp_continuous hδ hδW, fun z w h => hinj (hFi (hδW z) (hδW w) h), range_comp F δ⟩
  set J := F '' range δ with hJd
  have hcompl : (univ ×ˢ ({1} : Set Circle) ∪ range δ)ᶜ = W \ range δ := by
    ext p
    simp [hW p]
  rw [hcompl] at hcon
  have hne : ∀ U : Set ℂ, IsOpen U → frontier U = J → (U ⊆ Jᶜ) →
      ((W \ range δ) ∩ (W ∩ F ⁻¹' U)).Nonempty := by
    intro U hU hfr hsub
    have hcl : F (δ 1) ∈ closure U := by
      apply frontier_subset_closure
      rw [hfr]
      exact mem_image_of_mem F (mem_range_self 1)
    obtain ⟨x, hxA, hxU⟩ := mem_closure_iff.1 hcl A hA (hFA _ (hδW 1))
    obtain ⟨p, hp, rfl⟩ := hAF x hxA
    exact ⟨p, ⟨hp, fun h => hsub hxU (mem_image_of_mem F h)⟩, hp, hxU⟩
  obtain ⟨p, hp, ⟨-, hpi⟩, -, hpo⟩ := hcon.isPreconnected (W ∩ F ⁻¹' Jordan.inside J)
    (W ∩ F ⁻¹' Jordan.outside J) (hFc.isOpen_inter_preimage hWo hJ.isOpen_inside)
    (hFc.isOpen_inter_preimage hWo hJ.isOpen_outside) (by
      rintro p ⟨hp, hpδ⟩
      have hnJ : F p ∉ J := by
        rintro ⟨q, ⟨z, rfl⟩, hq⟩
        exact hpδ (hFi (hδW z) hp hq ▸ mem_range_self z)
      rcases Jordan.mem_inside_or_mem_outside hnJ with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩)
    (hne _ hJ.isOpen_inside hJ.frontier_inside Jordan.inside_subset_compl)
    (hne _ hJ.isOpen_outside hJ.frontier_outside fun x hx => hx.1)
  exact Set.disjoint_left.1 (Jordan.disjoint_inside_outside J) hpi hpo

end Torus

end
