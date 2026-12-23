/-
The leaf around a knot of genus one bounds no disc.
-/
import Canon.Lemmas.Manifold3.AlgebraicallySplitFiltration
import Canon.Lemmas.Manifold3.IncompressibleExclusions
import Canon.Lemmas.Published5.SpecialYGraph.HandleLeaf
import Canon.Models.Published5.SpecialYGraph.LeafFraming

/-!
# The leaf around a knot of genus one

A knot of framing `1` or `-1` in the leaf of `Published5.SpecialLeaf.handleY` around the unit circle
is homotopic to this circle, up to its direction, and the circle is not null-homotopic in the
complement of the handcuff graph.

* `Published5.SpecialLeaf.not_isOfType_of_handleY`: such a knot bounds no disc.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SpecialLeaf

open Clasper

/-- The unit circle is not null-homotopic in the complement of the handcuff graph. -/
theorem not_nullhomotopic_knot {k : C(Circle, Knot.Handcuff.compl)}
    (hk : ∀ t : ℝ, k (Circle.exp t) = Knot.Handcuff.knot 0 t) : ¬ k.Nullhomotopic := fun h => by
  obtain ⟨g, hg⟩ := Circle.exists_extension_closedBall_of_nullhomotopic h
  have hgk (t : ℝ) : (g (Circle.toClosedBall (Circle.exp t)) : EuclideanSpace ℝ (Fin 3)) =
      flatten (0, 2 * Complex.exp (t * Complex.I)) := by
    rw [hg, hk, flatten_circle]
    rfl
  have hc : Continuous fun x => (g x : EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have hmem (x : closedBall (0 : ℂ) 1) := Knot.Handcuff.mem_compl.1 (g x).2
  refine Complex.false_of_log_of_loop Manifold3.exists_continuous_log_closedBall
    (A := fun x => Knot.Handcuff.angleA (g x)) (B := fun x => Knot.Handcuff.angleB (g x))
    (Knot.Handcuff.continuous_angleA.comp hc) (Knot.Handcuff.continuous_angleB.comp hc)
    (fun x => (hmem x).1) (fun x => (hmem x).2.1) (fun x => (hmem x).2.2)
    (γ := fun t => Circle.toClosedBall (Circle.exp t)) (by fun_prop) (by simp) (fun t => ?_)
    (fun t => ?_) (fun t => ⟨1, one_pos, ?_⟩) fun t => ⟨1, one_pos, ?_⟩
  · rw [hgk]
    exact (re_angle_flatten_pos (by norm_num)).1
  · rw [hgk]
    exact (re_angle_flatten_pos (by norm_num)).2
  · rw [hgk, (im_angle_flatten _).1]
    simp [Complex.exp_ofReal_mul_I_im]
  · rw [hgk, (im_angle_flatten _).2]
    simp [Complex.exp_ofReal_mul_I_re]

/-- The star chart of the leaf. -/
def handleChart (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) := handleMap (leafPlace 0 (leafTwist q))

/-- The points of the star chart lie in the domain of `handleMap`. -/
theorem leafPlace_mem_handleDomain {q : ℝ × ℂ} (hq : q ∈ stdAnnulus) :
    leafPlace 0 (leafTwist q) ∈ handleDomain :=
  pieces_subset_handleDomain (Or.inl (Or.inl (mem_iUnion.2 ⟨0, _, ⟨q, hq, rfl⟩, rfl⟩)))

/-- The star chart in coordinates. -/
theorem handleChart_eq (q : ℝ × ℂ) : handleChart q = flatten (unroll (leafTwist q)) := by
  rw [handleChart, handleMap, leafPlace_leafPlace]

/-- The circle of radius `2` in the star chart is the unit circle. -/
theorem handleChart_circle (t : ℝ) :
    handleChart (0, 2 * Complex.exp (t * Complex.I)) = Knot.unknotCurve t := by
  have he := Complex.norm_exp_ofReal_mul_I t
  have hR : 0 < leafRadius (Complex.exp (t * Complex.I)) := by linarith [(leafRadius_mem he).1]
  rw [handleChart_eq, leafTwist_two he, unroll_polar _ he hR, sub_self, div_mul_cancel₀ _ hR.ne',
    Complex.ofReal_ofNat, flatten_circle]

/-- The star chart is smooth. -/
theorem contDiffOn_handleChart : ContDiffOn ℝ ∞ handleChart leafDomain := fun q hq => by
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show handleChart = flatten ∘ unroll ∘ leafTwist from funext handleChart_eq]
  exact contDiff_flatten.contDiffAt.comp q ((contDiffAt_unroll
    (snd_ne_zero_of_mem_leafDomain (leafTwist_mem hq).1)).comp q (contDiffAt_leafTwist hq))

/-- The star chart is injective. -/
theorem injOn_handleChart : InjOn handleChart leafDomain := fun p hp q hq h => by
  rw [handleChart_eq, handleChart_eq] at h
  have h1 := congrArg roll (injective_flatten h)
  rw [roll_unroll (snd_ne_zero_of_mem_leafDomain (leafTwist_mem hp).1),
    roll_unroll (snd_ne_zero_of_mem_leafDomain (leafTwist_mem hq).1)] at h1
  exact injOn_leafTwist hp hq h1

/-- **A knot of framing `1` or `-1` in the leaf around the unit circle bounds no disc.** -/
theorem not_isOfType_of_handleY {K : Knot.Link (𝓡 3) Knot.Handcuff.compl 1} {T : Knot.Tube K}
    (hband : ∀ t : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, T 0 (t, (s : ℂ)) ∈ handleY.leaf (0 : Fin 3))
    (hTo : T.PreservesOrientation
      ((Manifold.Orientation.euclidean 3).restrictOpens Knot.Handcuff.compl))
    {ε : ℤˣ} (hfr : T.HasFraming 0 ε) {D : Set Knot.Handcuff.compl} (hKD : ∀ t, K 0 t ∈ D) :
    ¬ Surface.IsOfType D 0 1 0 := fun hD => by
  -- the knot in space winds once around the leaf
  have hd (x : Knot.Handcuff.compl) :
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Knot.Handcuff.compl → _) x) := by
    rw [Manifold.mfderiv_opens_subtype_val]
    exact Function.injective_id
  have hv := contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := Knot.Handcuff.compl)
  let T' := T.map _ hv Subtype.val_injective hd
  have hfr' : T'.HasFraming 0 ε := by
    have hm (x : ↥(range (K 0))ᶜ) : (x.1 : EuclideanSpace ℝ (Fin 3)) ∈ (range fun t =>
        (K 0 t : EuclideanSpace ℝ (Fin 3)))ᶜ := fun ⟨t, ht⟩ => x.2 ⟨t, Subtype.ext ht⟩
    exact FundamentalGroup.abelianization_fromPath_eq_zpow_of_map ⟨fun x => ⟨_, hm x⟩, by fun_prop⟩
      (fun _ => rfl) (fun _ => rfl) hfr
  have hTo' : T'.PreservesOrientation (Manifold.Orientation.euclidean 3) := fun i p =>
    ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _ _).comp (hTo i p)
      (hv.mdifferentiableAt (by simp)) ((T.contMDiff_self i p).mdifferentiableAt (by simp))
  obtain ⟨c, hc, hdeg, -⟩ := exists_degree_sq_eq_one contDiffOn_handleChart injOn_handleChart
    (T := T') (fun t s hs => by
      obtain ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, h⟩ := hband t s hs
      exact ⟨q, hq, h⟩) hTo' hfr'
  -- so it is homotopic to the unit circle
  let j : C(stdAnnulus, Knot.Handcuff.compl) :=
    ⟨fun q => ⟨handleChart q, handleMap_mem_compl (leafPlace_mem_handleDomain q.2)⟩, by
      refine (contDiffOn_handleChart.continuousOn.comp_continuous continuous_subtype_val
        fun q => ?_).subtype_mk _
      exact stdAnnulus_union_stdBand_subset_leafDomain (Or.inl q.2)⟩
  let d := Circle.degree (annulusDir.comp c)
  let f : C(Circle, Circle) := ⟨fun z => z ^ d, continuous_zpow d⟩
  let u : C(Circle, stdAnnulus) := ⟨fun z => ⟨(0, ((2 : ℝ) : ℂ) * z),
    mem_stdAnnulus_ray z.norm_coe ⟨one_le_two, le_rfl⟩⟩, by fun_prop⟩
  have hu : annulusDir.comp u = .id Circle := ContinuousMap.ext fun z => Subtype.ext
    (planeDirection_mul z.norm_coe two_pos)
  have h1 : (c.comp f).Homotopic u := homotopic_of_degree_eq (by
    rw [← ContinuousMap.comp_assoc, Circle.degree_comp, Circle.degree_zpow, hu, Circle.degree_id,
      ← sq, hdeg])
  -- and the knot is null-homotopic in the disc
  have h2 : (j.comp c).Nullhomotopic := by
    have hm (z : Circle) : j (c z) ∈ D := by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      have h : j (c (Circle.exp t)) = K 0 t := Subtype.ext (hc t).symm
      exact h ▸ hKD t
    have h3 := contractibleSpace_of_isOfType hD
    exact ((id_nullhomotopic D).comp_left ⟨fun z => ⟨_, hm z⟩, by fun_prop⟩).comp_right
      ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨y, hy⟩ := h2.comp_left f
  exact not_nullhomotopic_knot (k := j.comp u) (fun t => Subtype.ext (handleChart_circle t))
    ⟨y, ((ContinuousMap.Homotopic.refl j).comp h1.symm).trans hy⟩

end Published5.SpecialLeaf
