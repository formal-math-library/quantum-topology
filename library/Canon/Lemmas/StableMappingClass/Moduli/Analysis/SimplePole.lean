/-
Functions with one simple pole on compact Riemann surfaces.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.DivisorDegree
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PrincipalParts
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Infinitesimal
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Functions with one simple pole

If every holomorphic form vanishes at a point of a compact surface, some function has a simple
pole there and no other pole.  On a connected surface such a function takes every value once,
because the orders of its increments add up to zero.

## Main results

* `StableMappingClass.Moduli.exists_order_eq_neg_one`.
* `StableMappingClass.Moduli.existsUnique_eq_of_order_eq_neg_one`.
-/

namespace StableMappingClass.Moduli

open Set Filter Metric RiemannSurface
open scoped Topology Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- A point at which every holomorphic form vanishes is the only pole, a simple one, of some
function. -/
theorem exists_order_eq_neg_one {p : X} (h : ∀ θ ∈ holomorphicOneForms X,
    θ ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩ (chartAt ℂ p p) = 0) :
    ∃ f : X → ℂ, RiemannSurface.MeromorphicOn f univ ∧
      (∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
        RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ) := by
  set c := chartAt ℂ p p
  have hc : _root_.MeromorphicAt (fun w => (w - c)⁻¹) c :=
    ((MeromorphicAt.id c).sub (MeromorphicAt.const c c)).inv
  obtain ⟨f, hf, hfd, hfp⟩ := (exists_principalParts_iff (ι := Unit) (P := fun _ => p)
    (Function.injective_of_subsingleton _) (p := fun _ w => (w - c)⁻¹) fun _ => hc).2 fun θ hθ => by
      obtain ⟨s, hs, hsub⟩ := nhds_basis_closedBall.mem_iff.1
        ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs)] with r (hr : 0 < r) (hrs : r < s)
      have hd : DiffContOnCl ℂ (θ ⟨chartAt ℂ p, chart_mem_atlas ℂ p⟩) (ball c r) :=
        DifferentiableOn.diffContOnCl (((hθ ⟨_, chart_mem_atlas ℂ p⟩
          ⟨_, chart_mem_atlas ℂ p⟩).1).mono
          (closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall hrs.le).trans hsub)))
      have h1 := hd.circleIntegral_sub_inv_smul (mem_ball_self hr)
      simp only [smul_eq_mul, h θ hθ, mul_zero] at h1
      simp only [Finset.univ_unique, Finset.sum_singleton]
      exact h1
  refine ⟨f, hf, fun x hx => hfd x fun ⟨_, hx'⟩ => hx hx'.symm, ?_⟩
  obtain ⟨k, hk, hev⟩ := hfp ()
  refine (meromorphicOrderAt_eq_int_iff (hf p trivial)).2 ⟨fun w => 1 + (w - c) * k w,
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hk), by simp [c], ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with w hw hne
  rw [hw, smul_eq_mul, zpow_neg_one, mul_add, mul_one,
    inv_mul_cancel_left₀ (sub_ne_zero.2 hne)]

/-- A function with one simple pole and no other takes every value exactly once. -/
theorem existsUnique_eq_of_order_eq_neg_one [PreconnectedSpace X] {f : X → ℂ} {p : X}
    (hf : RiemannSurface.MeromorphicOn f univ) (hfd : ∀ x ≠ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
    (hp : RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) (v : ℂ) :
    ∃! x, x ≠ p ∧ f x = v := by
  classical
  set g : X → ℂ := fun x => f x - v with hg
  have hgm : RiemannSurface.MeromorphicOn g univ := fun x hx =>
    (hf x hx).sub (MeromorphicAt.const v _)
  have hgp : RiemannSurface.order g p = ((-1 : ℤ) : WithTop ℤ) := by
    rw [← hp]
    show meromorphicOrderAt ((f ∘ (chartAt ℂ p).symm) + fun _ => -v) _ = _
    refine meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _) ?_
    refine lt_of_lt_of_le ?_ analyticAt_const.meromorphicOrderAt_nonneg
    rw [show meromorphicOrderAt (f ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) = _ from hp]
    exact WithTop.coe_lt_coe.2 (by norm_num)
  have hne : ∀ x, RiemannSurface.order g x ≠ ⊤ := fun x hx => by
    have := (isClopen_setOf_order_eq_top hgm).eq_univ ⟨x, hx⟩
    exact absurd (hgp.symm.trans (this.ge (mem_univ p))) WithTop.coe_ne_top
  have han : ∀ x ≠ p, AnalyticAt ℂ (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := fun x hx => by
    refine AnalyticAt.sub ?_ analyticAt_const
    exact analyticAt_chart (mem_chart_source ℂ x) (eventually_of_mem (isOpen_ne.mem_nhds hx) hfd)
  have hpos : ∀ x ≠ p, 0 ≤ (RiemannSurface.order g x).untop₀ ∧
      (f x = v ↔ (RiemannSurface.order g x).untop₀ ≠ 0) := fun x hx => by
    have h0 : (0 : WithTop ℤ) ≤ RiemannSurface.order g x := (han x hx).meromorphicOrderAt_nonneg
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hne x)
    rw [← hm] at h0 ⊢
    refine ⟨WithTop.coe_le_coe.1 h0, ?_⟩
    rw [WithTop.untop₀_coe]
    have he : meromorphicOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = (m : WithTop ℤ) :=
      hm.symm
    rw [(han x hx).meromorphicOrderAt_eq] at he
    have hval : (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = f x - v := by
      simp [g, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    rw [← sub_eq_zero, ← hval, ← not_iff_not, not_not, ← ne_eq,
      ← (han x hx).analyticOrderAt_eq_zero]
    generalize analyticOrderAt (g ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = o at he
    cases o with
    | top => simp at he
    | coe a =>
      rw [ENat.map_natCast, WithTop.coe_eq_coe] at he
      simp [← he]
  set S := (finite_setOf_order_ne_zero hgm hne).toFinset with hS
  have hsum : ∑ x ∈ S.erase p, (RiemannSurface.order g x).untop₀ = 1 := by
    have h := finsum_order_eq_zero hgm hne
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx => by
        simp only [hS, Finite.coe_toFinset, mem_ofPred_eq]
        intro h0
        simp [Function.mem_support, h0] at hx,
      ← Finset.add_sum_erase S _ (show p ∈ S by simp [hS, hgp]), hgp, WithTop.untop₀_coe] at h
    linarith
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; norm_num :
    ∑ x ∈ S.erase p, (RiemannSurface.order g x).untop₀ ≠ 0)
  have hxp := Finset.ne_of_mem_erase hx
  refine ⟨x, ⟨hxp, (hpos x hxp).2.2 hx0⟩, fun y ⟨hy, hyv⟩ => by_contra fun hyx => ?_⟩
  have hy0 := (hpos y hy).2.1 hyv
  have hyS : y ∈ S.erase p := Finset.mem_erase.2 ⟨hy, by
    simp only [hS, Finite.mem_toFinset, mem_ofPred_eq]
    intro h0
    simp [h0] at hy0⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z => (RiemannSurface.order g z).untop₀)
    (s := {x, y}) (t := S.erase p)
    (Finset.insert_subset hx (Finset.singleton_subset_iff.2 hyS))
    fun z hz _ => (hpos z (Finset.ne_of_mem_erase hz)).1
  rw [Finset.sum_pair (Ne.symm hyx), hsum] at h2
  have := (hpos x hxp).1
  have := (hpos y hy).1
  omega

end

end StableMappingClass.Moduli
