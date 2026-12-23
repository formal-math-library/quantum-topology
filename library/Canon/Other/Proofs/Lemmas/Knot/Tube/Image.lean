import Canon.Other.Proofs.Knot.Sphere.Orientation
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree

/-!
# Images of tubes under homeomorphisms of the three-sphere

An orientation-preserving homeomorphism of the 3-sphere carries orientation-preserving
Seifert-framed tubes to tubes of the same kind.
-/

noncomputable section

open Topology Metric Filter

namespace Canon

open SphereThree

variable {τ : SolidTorus → SphereThree}

theorem IsTube.homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {τ : SolidTorus → X} (hτ : IsTube τ) (h : X ≃ₜ Y) : IsTube (h ∘ τ) :=
  let ⟨f, hf, hfτ⟩ := hτ
  ⟨h ∘ f, h.isOpenEmbedding.comp hf, fun p => congrArg h (hfτ p)⟩

theorem tubeCore_homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (τ : SolidTorus → X) (h : X ≃ₜ Y) : tubeCore (h ∘ τ) = h '' tubeCore τ :=
  Set.range_comp h (τ ∘ SolidTorus.core)

/-- The exterior of a tube is carried to that of the image tube by a homeomorphism. -/
def knotExteriorHomeomorph (g : SphereThree ≃ₜ SphereThree) (τ : SolidTorus → SphereThree) :
    knotExterior τ ≃ₜ knotExterior (g ∘ τ) :=
  g.subtype fun x => by
    simp only [tubeExterior, Set.iUnion_const, Set.image_comp, Set.mem_compl_iff,
      g.injective.mem_set_image]

theorem IsSeifertFramed.homeomorph_comp (hn : IsSeifertFramed τ) (h : SphereThree ≃ₜ SphereThree) :
    IsSeifertFramed (h ∘ τ) := by
  obtain ⟨hτ, hl⟩ := hn
  refine ⟨hτ.homeomorph_comp h, ?_⟩
  have hmem : ∀ x : ↥(tubeCore τ)ᶜ, h x ∈ (tubeCore (h ∘ τ))ᶜ := fun x => by
    rw [tubeCore_homeomorph_comp]
    exact fun hm => x.2 (h.injective.mem_set_image.1 hm)
  let g : C(↥(tubeCore τ)ᶜ, ↥(tubeCore (h ∘ τ))ᶜ) :=
    ⟨fun x => ⟨h x, hmem x⟩, (h.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  show IsNullHomologousCurve (g.comp hτ.longitudeLoop)
  have h0 : abelianizedClass (curveClass hτ.longitudeLoop) = 0 := hl
  have h1 : abelianizedClass (curveClass (g.comp hτ.longitudeLoop)) =
      AbelianizedFundamentalGroup.map g _ (abelianizedClass (curveClass hτ.longitudeLoop)) := by
    simp only [abelianizedClass, AbelianizedFundamentalGroup.map, MonoidHom.toAdditive_apply_apply,
      toMul_ofMul, Abelianization.map_of]
    rfl
  rw [h0, map_zero] at h1
  exact h1

theorem IsOrientationPreservingTube.homeomorph_comp (hτ : IsOrientationPreservingTube τ)
    {h : SphereThree ≃ₜ SphereThree}
    (hh : IsOrientationPreservingEmbedding fun q : (Set.univ : Set SphereThree) => h q) :
    IsOrientationPreservingTube (h ∘ τ) := by
  obtain ⟨f, hf, hfτ, hfo⟩ := hτ
  refine ⟨h ∘ f, h.isOpenEmbedding.comp hf, fun p => congrArg h (hfτ p), fun v hv => ?_⟩
  let P : EuclideanSpace ℝ (Fin 3) → Circle × ℂ := fun u => (Circle.exp (u 0), ⟨u 1, u 2⟩)
  have hP : Continuous P := by
    have : Continuous fun u : EuclideanSpace ℝ (Fin 3) => (⟨u 1, u 2⟩ : ℂ) := by
      convert (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 3) =>
        ((u 1 : ℝ) : ℂ) + ((u 2 : ℝ) : ℂ) * Complex.I) using 1
      exact funext fun u => Complex.ext (by simp) (by simp)
    exact (Circle.exp.continuous.comp (by fun_prop)).prodMk this
  have hPi : ∀ p : EuclideanSpace ℝ (Fin 3), Set.InjOn P (ball p 1) := fun p x hx y hy e => by
    obtain ⟨e0, e1⟩ := Prod.ext_iff.1 e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e0
    have hb : ∀ z ∈ ball p 1, |z 0 - p 0| < 1 := fun z hz => by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hz)
      simpa using PiLp.norm_apply_le (z - p) 0
    have hx' := abs_lt.1 (hb x hx)
    have hy' := abs_lt.1 (hb y hy)
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by
      have : |(m : ℝ)| < 1 := abs_lt.2 ⟨by nlinarith [Real.two_le_pi],
        by nlinarith [Real.two_le_pi]⟩
      exact_mod_cast this)
    obtain ⟨e1, e2⟩ := Complex.ext_iff.1 e1
    ext i
    fin_cases i
    · simpa using hm
    · exact e1
    · exact e2
  let D (g : Circle × ℂ → SphereThree) : Set (EuclideanSpace ℝ (Fin 3)) :=
    {u | g (P u) ≠ northPole}
  have hDo : ∀ {g : Circle × ℂ → SphereThree}, Continuous g → IsOpen (D g) := fun hg =>
    isOpen_ne_fun (hg.comp hP) continuous_const
  have hDc : ∀ {g : Circle × ℂ → SphereThree}, Continuous g →
      ContinuousOn (fun u => ofSphereThree (g (P u))) (D g) := fun hg =>
    continuousOn_ofSphereThree.comp (hg.comp hP).continuousOn fun _ hu => hu
  have hDi : ∀ {g : Circle × ℂ → SphereThree}, Function.Injective g → ∀ p,
      Set.InjOn (fun u => ofSphereThree (g (P u))) (D g ∩ ball p 1) := fun hg p x hx y hy e => by
    have := congrArg toSphereThree e
    simp only [toSphereThree_ofSphereThree hx.1, toSphereThree_ofSphereThree hy.1] at this
    exact hPi p hx.2 hy.2 (hg this)
  have hc := h.continuous.comp hf.continuous
  have hi : Function.Injective (h ∘ f) := h.injective.comp hf.injective
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ((hDo hc).inter isOpen_ball) v
    ⟨hv, mem_ball_self (zero_lt_one' ℝ)⟩
  -- a nearby point that `f` does not send to the north pole
  obtain ⟨q, hq, hfq⟩ : ∃ q ∈ ball v r, f (P q) ≠ northPole := by
    by_contra hn
    push Not at hn
    have hmem : v + EuclideanSpace.single 1 (r / 2) ∈ ball v r := by
      simp [dist_eq_norm, abs_of_pos hr, hr]
    have := hf.injective ((hn _ hmem).trans (hn v (mem_ball_self hr)).symm)
    simpa [P, hr.ne'] using congrArg (fun u => u.re) (congrArg Prod.snd this)
  have hy : toSphereThree (ofSphereThree (f (P q))) = f (P q) := toSphereThree_ofSphereThree hfq
  let H := chartExpression fun z : (Set.univ : Set SphereThree) => h z
  have hH : ∀ x, H x = ofSphereThree (h (toSphereThree x)) := fun x => by simp [H, chartExpression]
  let E : Set (EuclideanSpace ℝ (Fin 3)) := {x | h (toSphereThree x) ≠ northPole}
  have hE : E ∈ 𝓝 (ofSphereThree (f (P q))) :=
    (isOpen_ne_fun (h.continuous.comp continuous_toSphereThree) continuous_const).mem_nhds (by
      show h (toSphereThree (ofSphereThree (f (P q)))) ≠ northPole
      rw [hy]
      exact (hball hq).1)
  have hHc : ContinuousOn H E := by
    rw [show H = fun x => ofSphereThree (h (toSphereThree x)) from funext hH]
    exact continuousOn_ofSphereThree.comp
      (h.continuous.comp continuous_toSphereThree).continuousOn fun _ hx => hx
  have hHi : Set.InjOn H E := fun x hx y hy' e => by
    rw [hH, hH] at e
    have := congrArg toSphereThree e
    rw [toSphereThree_ofSphereThree hx, toSphereThree_ofSphereThree hy'] at this
    exact toSphereThree_injective (h.injective this)
  have hcomp : IsOrientationPreservingAt (H ∘ fun u => ofSphereThree (f (P u))) q :=
    IsOrientationPreservingAt.comp
      (hh.2.2 _ trivial (by show h _ ≠ northPole; rw [hy]; exact (hball hq).1)) (hfo q hfq)
      ((hDc hf.continuous).continuousAt ((hDo hf.continuous).mem_nhds hfq))
      (by filter_upwards [eventually_mem_nhds_iff.2 hE] with y hy using hHc.continuousAt hy)
      (eventually_nhdsWithin_iff.2 (by
        filter_upwards [hE] with y hy' hne using hHi.ne hy' (mem_of_mem_nhds hE) hne))
  refine isOrientationPreservingAt_iff.2 ((hasLocalClass_iff_of_isPreconnected isOpen_ball
    (convex_ball v r).isPreconnected ((hDc hc).mono fun u hu => (hball hu).1)
    ((hDi hi v).mono hball) hq (mem_ball_self hr)).1
    ((isOrientationPreservingAt_iff.1 hcomp).congr ?_))
  filter_upwards [(hDo hf.continuous).mem_nhds hfq] with x hx
  simp [hH, toSphereThree_ofSphereThree hx, P]

end Canon

end
