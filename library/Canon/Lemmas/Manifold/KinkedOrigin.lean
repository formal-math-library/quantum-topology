/-
Two smooth structures on the line with a doubled origin.
-/
import Canon.Lemmas.FurtherTheory.BanachLieGroup.KinkChart
import Canon.Lemmas.Manifold.DoubledPoint
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# The line with a doubled origin and a bent chart

The line with a doubled origin is covered by two copies of the line.  If the coordinate of one copy
is changed by the homeomorphism `t ↦ t + t |t|`, which is smooth away from `0` and has no second
derivative at `0`, the two charts still form a smooth atlas, since the copies meet away from `0`.
This is another smooth structure: it is diffeomorphic to the first one of class `C^1`, but not
smoothly.

## Main results

* `Manifold.KinkedOrigin.isEmpty_diffeomorph`: there is no smooth diffeomorphism.
* `Manifold.exists_preserves_isEmpty_diffeomorph`: oriented manifolds that are related by a
  diffeomorphism of class `C^1`, but by no smooth one.
-/

open Set Topology FurtherTheory
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- The line with a doubled origin, to be given a bent chart. -/
def KinkedOrigin : Type := DoubledPoint ℝ (0 : ℝ)

namespace KinkedOrigin

instance : TopologicalSpace KinkedOrigin :=
  inferInstanceAs (TopologicalSpace (DoubledPoint ℝ (0 : ℝ)))

/-- The copy of index `k` of the line. -/
def copy (k : Bool) : ℝ → KinkedOrigin := DoubledPoint.copy (0 : ℝ) k

/-- The change of the coordinate of each copy. -/
def bend : Bool → ℝ ≃ₜ ℝ
  | false => .refl ℝ
  | true => kink

/-- The change of the coordinate fixes `0`. -/
theorem bend_zero (k : Bool) : bend k 0 = 0 := by
  cases k
  · rfl
  · exact (by simp : (0 : ℝ) + 0 * |0| = 0)

/-- The change of the coordinate is smooth away from `0`. -/
theorem contDiffAt_bend (k : Bool) {x : ℝ} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (bend k) x := by
  cases k
  · exact contDiffAt_id
  · exact contDiffAt_id.add (contDiffAt_id.mul (contDiffAt_abs hx))

/-- So is its inverse. -/
theorem contDiffAt_bend_symm (k : Bool) {x : ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (bend k).symm (bend k x) := by
  cases k
  · exact contDiffAt_id
  · refine kink.toOpenPartialHomeomorph.contDiffAt_symm_deriv (by positivity) (mem_univ _)
      (hasDerivAt_kink _) ?_
    exact (congrArg (ContDiffAt ℝ ∞ kink) (kink.symm_apply_apply x)).mpr (contDiffAt_bend true hx)

/-- The change of the coordinate and its inverse are continuously differentiable. -/
theorem contDiff_bend (k : Bool) : ContDiff ℝ 1 (bend k) ∧ ContDiff ℝ 1 (bend k).symm := by
  cases k
  · exact ⟨contDiff_id, contDiff_id⟩
  · exact ⟨contDiff_kink, contDiff_kink_symm⟩

/-- The change of the coordinate is not smooth at `0`. -/
theorem not_contDiffAt_kink : ¬ ContDiffAt ℝ ∞ kink 0 := by
  intro h
  have h1 : DifferentiableAt ℝ (fun t => fderiv ℝ kink t 1) 0 :=
    ((h.fderiv_right (m := 1) (by norm_cast)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  simp only [fderiv_apply_one_eq_deriv, (hasDerivAt_kink _).deriv] at h1
  exact not_differentiableAt_abs_zero (by simpa using (h1.sub_const 1).div_const 2)

/-- The chart of the copy `k`: the changed coordinate. -/
def chart (k : Bool) : OpenPartialHomeomorph KinkedOrigin ℝ :=
  (DoubledPoint.chart (0 : ℝ) k).transHomeomorph (bend k)

/-- The domain of a chart is its copy of the line. -/
theorem chart_source (k : Bool) : (chart k).source = range (copy k) :=
  DoubledPoint.chart_source k

/-- The chart on its copy of the line. -/
theorem chart_copy (k : Bool) (x : ℝ) : chart k (copy k x) = bend k x :=
  congrArg (bend k) (DoubledPoint.chart_copy k x)

/-- The inverse of a chart. -/
theorem chart_symm_apply (k : Bool) (y : ℝ) : (chart k).symm y = copy k ((bend k).symm y) :=
  rfl

instance : ChartedSpace ℝ KinkedOrigin where
  atlas := range chart
  chartAt p := chart (DoubledPoint.exists_mem_chart_source p).choose
  mem_chart_source p := (DoubledPoint.exists_mem_chart_source p).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The change of charts. -/
theorem chart_chart_symm {k l : Bool} {y : ℝ} (hy : (chart k).symm y ∈ (chart l).source) :
    chart l ((chart k).symm y) = bend l ((bend k).symm y) ∧ (k = l ∨ (bend k).symm y ≠ 0) := by
  rw [chart_source] at hy
  obtain ⟨x, hx⟩ := hy
  obtain ⟨h1, h2⟩ := DoubledPoint.copy_eq_copy_iff.1 (hx.trans (chart_symm_apply k y))
  rw [← hx, chart_copy, h1]
  exact ⟨rfl, h2.imp Eq.symm (h1 ▸ ·)⟩

/-- The two charts form a smooth atlas. -/
instance : IsManifold 𝓘(ℝ, ℝ) ∞ KinkedOrigin := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℝ) ∞ _ ?_
  rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩ y hy
  refine ContDiffWithinAt.congr (f := fun z => bend l ((bend k).symm z)) ?_
    (fun z hz => (chart_chart_symm hz.1.2).1) (chart_chart_symm hy.1.2).1
  rcases (chart_chart_symm hy.1.2).2 with rfl | hx
  · simpa using contDiffWithinAt_fun_id
  · have h1 := contDiffAt_bend_symm k hx
    rw [(bend k).apply_symm_apply] at h1
    exact ((contDiffAt_bend l hx).comp y h1).contDiffWithinAt

/-- A chart is smooth. -/
theorem contMDiffOn_chart (k : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chart k) (chart k).source :=
  contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ⟨k, rfl⟩)

/-- The inverse of a chart is smooth. -/
theorem contMDiff_chart_symm (k : Bool) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (chart k).symm :=
  contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas ⟨k, rfl⟩))

/-- The charts of the line with a doubled origin. -/
theorem doubledPoint_chart_mem_maximalAtlas (k : Bool) : DoubledPoint.chart (0 : ℝ) k ∈
    IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ (DoubledPoint ℝ (0 : ℝ)) :=
  IsManifold.subset_maximalAtlas ⟨_, ⟨k, rfl⟩, _, rfl, by simp⟩

/-- **The two smooth structures are different**: the manifold is not diffeomorphic to the line with
a doubled origin. -/
theorem isEmpty_diffeomorph :
    IsEmpty (KinkedOrigin ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ DoubledPoint ℝ (0 : ℝ)) := by
  refine ⟨fun F => not_contDiffAt_kink ?_⟩
  -- the images of the two copies, in the coordinate of the line
  let g (k : Bool) (t : ℝ) : ℝ := DoubledPoint.proj (F (copy k t))
  have hc (k : Bool) : Continuous fun t => F (copy k t) :=
    F.continuous.comp (DoubledPoint.continuous_copy k)
  have hg : ContDiff ℝ ∞ (g false) :=
    ((DoubledPoint.contMDiff_proj 𝓘(ℝ, ℝ)).comp
      (F.contMDiff.comp (contMDiff_chart_symm false))).contDiff
  have he : g false = g true :=
    (DoubledPoint.continuous_proj.comp (hc false)).ext_on (dense_compl_singleton 0)
      (DoubledPoint.continuous_proj.comp (hc true)) fun t ht =>
        congrArg (fun p => DoubledPoint.proj (F p))
          (DoubledPoint.copy_eq_copy_iff.2 ⟨rfl, Or.inr ht⟩ : copy false t = copy true t)
  -- the bent coordinate, as a function of the image
  obtain ⟨l, x, hx⟩ := DoubledPoint.exists_copy_eq (F (copy true 0))
  let h (t : ℝ) : ℝ := chart true (F.symm (DoubledPoint.copy (0 : ℝ) l t))
  have hh : ContDiffAt ℝ ∞ h x := by
    refine ContMDiffAt.contDiffAt ?_
    have h1 : F.symm (DoubledPoint.copy (0 : ℝ) l x) ∈ (chart true).source := by
      rw [hx, F.symm_apply_apply, chart_source]
      exact mem_range_self _
    exact ((contMDiffOn_chart true).contMDiffAt ((chart true).open_source.mem_nhds h1)).comp x
      (F.symm.contMDiff.comp (contMDiffOn_univ.1
        (contMDiffOn_symm_of_mem_maximalAtlas (doubledPoint_chart_mem_maximalAtlas l))) x)
  have hk : kink =ᶠ[𝓝 0] h ∘ g false := by
    have h1 : range (DoubledPoint.copy (0 : ℝ) l) ∈ 𝓝 (F (copy true 0)) :=
      (DoubledPoint.isOpenEmbedding_copy l).isOpen_range.mem_nhds (hx ▸ mem_range_self x)
    filter_upwards [(hc true).continuousAt.preimage_mem_nhds h1] with t ⟨y, hy⟩
    have h2 : g true t = y := congrArg DoubledPoint.proj hy.symm
    show kink t = chart true (F.symm (DoubledPoint.copy (0 : ℝ) l (g false t)))
    rw [he, h2, hy, F.symm_apply_apply, chart_copy]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.comp (0 : ℝ) ?_ hg.contDiffAt) hk
  have h3 : g true 0 = x := congrArg DoubledPoint.proj hx.symm
  rwa [he, h3]

/-- The identity is a diffeomorphism of class `C^1` onto the line with a doubled origin. -/
def toDoubledPoint : KinkedOrigin ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ DoubledPoint ℝ (0 : ℝ) where
  toEquiv := Equiv.refl (DoubledPoint ℝ (0 : ℝ))
  contMDiff_toFun p := by
    obtain ⟨k, hp⟩ := DoubledPoint.exists_mem_chart_source p
    have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (DoubledPoint.chart (0 : ℝ) k).symm :=
      (contMDiffOn_univ.1 (contMDiffOn_symm_of_mem_maximalAtlas
        (doubledPoint_chart_mem_maximalAtlas k))).of_le (by simp)
    refine ((h1.comp (contDiff_bend k).2.contMDiff).contMDiffAt.comp p
      (((contMDiffOn_chart k).contMDiffAt ((chart k).open_source.mem_nhds hp)).of_le
        (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(chart k).open_source.mem_nhds hp] with q hq
    exact ((chart k).left_inv hq).symm
  contMDiff_invFun p := by
    obtain ⟨k, hp⟩ := DoubledPoint.exists_mem_chart_source p
    have hs := (DoubledPoint.chart (0 : ℝ) k).open_source.mem_nhds hp
    refine ((((contMDiff_chart_symm k).of_le (by simp)).comp
      (contDiff_bend k).1.contMDiff).contMDiffAt.comp p
      (((contMDiffOn_of_mem_maximalAtlas (doubledPoint_chart_mem_maximalAtlas k)).contMDiffAt
        hs).of_le (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hs] with q hq
    exact ((chart k).left_inv hq).symm

end KinkedOrigin

/-- **Oriented manifolds that are related by a diffeomorphism of class `C^1` need not be related by
a smooth one**: the line with a doubled origin has two smooth structures of this kind. -/
theorem exists_preserves_isEmpty_diffeomorph : ∃ (M M' : Type) (_ : TopologicalSpace M)
    (_ : ChartedSpace ℝ M) (_ : IsManifold 𝓘(ℝ, ℝ) ∞ M) (_ : TopologicalSpace M')
    (_ : ChartedSpace ℝ M') (_ : IsManifold 𝓘(ℝ, ℝ) ∞ M') (o : Orientation 𝓘(ℝ, ℝ) M)
    (o' : Orientation 𝓘(ℝ, ℝ) M'), (∃ f : M ≃ₘ^1⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ M', o.Preserves o' f) ∧
      IsEmpty (M ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ M') := by
  obtain ⟨o⟩ := DoubledPoint.nonempty_orientation (I := 𝓘(ℝ, ℝ)) (N := (0 : ℝ))
    (Orientation.ofModel 𝓘(ℝ, ℝ) (Module.finBasis ℝ ℝ).orientation)
  let f := KinkedOrigin.toDoubledPoint
  have hf (p) : Function.Bijective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f p) :=
    (f.mfderivToContinuousLinearEquiv one_ne_zero p).bijective
  exact ⟨KinkedOrigin, DoubledPoint ℝ (0 : ℝ), _, _, inferInstance, _, _, inferInstance,
    o.comap f f.contMDiff hf, o, ⟨f, o.preserves_comap f f.contMDiff hf⟩,
    KinkedOrigin.isEmpty_diffeomorph⟩

end Manifold
