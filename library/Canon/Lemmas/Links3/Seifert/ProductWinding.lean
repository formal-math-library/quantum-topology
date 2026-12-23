/-
The product fibration of the 2-sphere and the circle: its invariants and the loops off a fibre.
-/
import Canon.Lemmas.FurtherTheory.FibredTube.Orientation
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.HeegaardFloer.SphereCircleModel
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold3.SeifertInvariants.Neg
import Canon.Lemmas.FurtherNotions.SphereCircle
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold3.SeifertInvariants
import Canon.Published3.Seifert.Group
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.VecNotation

/-!
# The complement of a fibre of the product of the 2-sphere and the circle

The product fibration of `S² × S¹` has the invariants `(0; o, 0)` for both orientations.  The
complement of a fibre is the product of a plane and the circle, so a loop there is determined, up to
homotopy, by the winding number of its second coordinate, and so is a loop in `S² × S¹`.

## Main definitions and results

* `Published3.SphereProduct.tube x`: a fibred solid torus round the fibre `{x} × S¹`.
* `Published3.SphereProduct.hasInvariants`: the invariants.
* `Published3.SphereProduct.complWinding`, `Published3.SphereProduct.winding`: the winding number,
  an isomorphism from the group of the complement and from that of the manifold to the integers.
* `Published3.SphereProduct.groupEquiv`: the invariants present the group of the integers.
-/

open Manifold3 Metric FurtherNotions.SphereCircle
open scoped Manifold unitInterval

noncomputable section

namespace Published3.SphereProduct

attribute [local instance] HeegaardFloer.SphereCircleModel.chartedSpace
  HeegaardFloer.SphereCircleModel.isManifold

/-- The trivially fibred solid torus over a disc round the point `x` of the 2-sphere. -/
def tube (x : S2) : fibration.FibredTube where
  toFun := tubeMap x
  p := 0
  α := 1
  isClosedEmbedding := isClosedEmbedding_tubeMap x
  isCoprime := isCoprime_one_right
  α_pos := one_pos
  comap_fibres := comap_tubeMap x
  mem_range_of_rel := mem_range_tubeMap_of_rel x
  range_mem_nhdsSet := range_tubeMap_mem_nhdsSet x

/-- The core of the tube is the fibre over `x`. -/
theorem core_tube (x : S2) : (tube x).core = {y | y.1 = x} := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (congrArg (planeMap x) ha).trans (planeMap_zero x)
  · rintro rfl
    exact ⟨(⟨0, by simp⟩, y.2), rfl, Prod.ext (planeMap_zero y.1) rfl⟩

/-! ### No fibre is exceptional -/

/-- A point of the circle has arbitrarily small connected neighbourhoods. -/
theorem exists_arc {c : Circle} {J : Set Circle} (hJ : J ∈ nhds c) :
    ∃ A ∈ nhds c, IsPreconnected A ∧ A ⊆ J := by
  have hval : Continuous fun θ : Circle => (θ : ℂ) := by
    first | exact continuous_subtype_val | fun_prop
  have h : Continuous fun t : ℝ => c * Circle.exp t :=
    continuous_const.mul Circle.exp.continuous
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((h.tendsto' 0 c (by simp)).eventually_mem hJ)
  have h1 := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto
  rw [Complex.arg_one] at h1
  have h2 : Continuous fun u : Circle => ((u * c⁻¹ : Circle) : ℂ) :=
    hval.comp (continuous_id.mul continuous_const)
  have h3 := h1.comp (h2.tendsto' c 1 (by simp))
  refine ⟨(fun t : ℝ => c * Circle.exp t) '' ball 0 δ, ?_,
    (convex_ball (0 : ℝ) δ).isPreconnected.image _ h.continuousOn, ?_⟩
  · filter_upwards [h3.eventually_mem (ball_mem_nhds 0 hδ)] with u hu
    refine ⟨Complex.arg ((u * c⁻¹ : Circle) : ℂ), hu, ?_⟩
    show c * Circle.exp (Complex.arg ((u * c⁻¹ : Circle) : ℂ)) = u
    rw [Circle.exp_arg, mul_comm, inv_mul_cancel_right]
  · rintro _ ⟨t, ht, rfl⟩
    exact hb t ht

/-- Every fibred tube of the product fibration has the multiplicity 1: near the core, a short arc
of a fibre would otherwise join two different sheets of the tube. -/
theorem multiplicity_eq_one (W : fibration.FibredTube) : W.α = 1 := by
  classical
  have hval : Continuous fun θ : Circle => (θ : ℂ) := by
    first | exact continuous_subtype_val | fun_prop
  have hrel : ∀ a b : closedBall (0 : ℂ) 1 × Circle,
      fibration.fibres (W.toFun a) (W.toFun b) ↔ ∃ θ : Circle,
        (b.1 : ℂ) = ((θ ^ W.p : Circle) : ℂ) * (a.1 : ℂ) ∧ b.2 = θ ^ (W.α : ℤ) * a.2 := by
    intro a b
    have h : fibration.fibres (W.toFun a) (W.toFun b) ↔
        fibredSolidTorus W.p (W.α : ℤ) a b := by
      rw [← W.comap_fibres]; rfl
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨θ, h1, h2⟩
      exact ⟨θ, by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
    · rintro ⟨θ, h1, h2⟩
      exact ⟨θ, by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
  have hcoe : ∀ (θ : Circle) (n : ℤ), ((θ ^ n : Circle) : ℂ) = (θ : ℂ) ^ n := fun θ n =>
    map_zpow ({ toFun := fun θ => (θ : ℂ), map_one' := rfl, map_mul' := fun _ _ => rfl } :
      Circle →* ℂ) θ n
  have hα : (W.α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 W.α_pos.ne'
  have hα' : (W.α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 W.α_pos.ne'
  -- a root of unity `ζ` of order `α`
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (W.α : ℝ) * x = 2 * Real.pi :=
    ⟨(W.α : ℝ)⁻¹ * (2 * Real.pi), mul_inv_cancel_left₀ hα' _⟩
  have hxC : (W.α : ℂ) * (x : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast hx
  have hxI : (x : ℂ) * Complex.I ≠ 0 := fun h =>
    Complex.two_pi_I_ne_zero (by rw [← hxC, mul_assoc, h, mul_zero])
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, ∀ n : ℤ,
      ((ζ ^ n : Circle) : ℂ) = Complex.exp ((n : ℂ) * ((x : ℂ) * Complex.I)) :=
    ⟨Circle.exp x, fun n => by rw [hcoe, Circle.coe_exp, Complex.exp_int_mul]⟩
  have hζ1 : ζ ^ (W.α : ℤ) = 1 := Circle.ext (by
    rw [hζ, Circle.coe_one]
    exact Complex.exp_eq_one_iff.2
      ⟨1, by rw [Int.cast_natCast, Int.cast_one, one_mul, ← mul_assoc, hxC]⟩)
  -- a neighbourhood of a point of the core
  obtain ⟨q, hq1, hq2⟩ : ∃ q : closedBall (0 : ℂ) 1 × Circle, (q.1 : ℂ) = 0 ∧ q.2 = 1 :=
    ⟨(⟨0, by simp⟩, 1), rfl, rfl⟩
  have hO : (fun a : closedBall (0 : ℂ) 1 × Circle => (a.2 : ℂ)) ⁻¹' Complex.slitPlane ∈
      nhds q :=
    (hval.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Complex.isOpen_slitPlane.mem_nhds (by simp [hq2, Complex.one_mem_slitPlane]))
  have hN : W.toFun '' ((fun a : closedBall (0 : ℂ) 1 × Circle => (a.2 : ℂ)) ⁻¹'
      Complex.slitPlane) ∈ nhds (W.toFun q) := by
    rw [← W.isClosedEmbedding.isEmbedding.map_nhds_of_mem q
      (mem_nhdsSet_iff_forall.1 W.range_mem_nhdsSet (W.toFun q) ⟨q, hq1, rfl⟩)]
    exact Filter.image_mem_map hO
  obtain ⟨D, hD, J, hJ, hDJ⟩ := mem_nhds_prod_iff.1
    (show _ ∈ nhds ((W.toFun q).1, (W.toFun q).2) from hN)
  obtain ⟨A, hA, hAp, hAJ⟩ := exists_arc hJ
  have hDA : D ×ˢ A ∈ nhds (W.toFun q) := prod_mem_nhds hD hA
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((W.isClosedEmbedding.continuous.tendsto q).eventually_mem hDA)
  have hnear : ∀ a : closedBall (0 : ℂ) 1 × Circle, ‖(a.1 : ℂ)‖ < ε → a.2 = 1 →
      W.toFun a ∈ D ×ˢ A := fun a h1 h2 => hball a (by
    rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rwa [Subtype.dist_eq, hq1, dist_zero_right]
    · rwa [h2, hq2, dist_self])
  -- two points of one fibre near the core
  obtain ⟨z, hz0, hzε, hz1⟩ : ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ ‖z‖ ≤ 1 := by
    have hs : 0 < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
    have hn : ‖((min (ε / 2) 1 : ℝ) : ℂ)‖ = min (ε / 2) 1 :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg hs.le)
    exact ⟨((min (ε / 2) 1 : ℝ) : ℂ), Complex.ofReal_ne_zero.2 hs.ne',
      hn.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε)),
      hn.trans_le (min_le_right _ _)⟩
  have hnz : ‖((ζ ^ W.p : Circle) : ℂ) * z‖ = ‖z‖ := by
    rw [norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨a, ha1, ha2⟩ : ∃ a : closedBall (0 : ℂ) 1 × Circle, (a.1 : ℂ) = z ∧ a.2 = 1 :=
    ⟨(⟨z, mem_closedBall_zero_iff.2 hz1⟩, 1), rfl, rfl⟩
  obtain ⟨b, hb1, hb2⟩ : ∃ b : closedBall (0 : ℂ) 1 × Circle,
      (b.1 : ℂ) = ((ζ ^ W.p : Circle) : ℂ) * z ∧ b.2 = 1 :=
    ⟨(⟨((ζ ^ W.p : Circle) : ℂ) * z, mem_closedBall_zero_iff.2 (hnz.trans_le hz1)⟩, 1), rfl, rfl⟩
  have haN := hnear a (by rwa [ha1]) ha2
  have hbN := hnear b (by rwa [hb1, hnz]) hb2
  have hab : (W.toFun a).1 = (W.toFun b).1 := fibres_iff.1
    ((hrel a b).2 ⟨ζ, by rw [hb1, ha1], by rw [hb2, ha2, mul_one, hζ1]⟩)
  -- the short arc of the fibre between them
  obtain ⟨T, hTp, hTO, hT1, haT, hbT⟩ : ∃ T : Set (S2 × Circle), IsPreconnected T ∧
      T ⊆ W.toFun '' ((fun a : closedBall (0 : ℂ) 1 × Circle => (a.2 : ℂ)) ⁻¹'
        Complex.slitPlane) ∧
      (∀ y ∈ T, (W.toFun a).1 = y.1) ∧ W.toFun a ∈ T ∧ W.toFun b ∈ T :=
    ⟨{(W.toFun a).1} ×ˢ A, isPreconnected_singleton.prod hAp,
      (Set.prod_mono (Set.singleton_subset_iff.2 haN.1) hAJ).trans hDJ,
      fun y hy => (Set.mem_singleton_iff.1 hy.1).symm, ⟨Set.mem_singleton _, haN.2⟩,
      ⟨Set.mem_singleton_iff.2 hab.symm, hbN.2⟩⟩
  have hK : IsPreconnected (W.toFun ⁻¹' T) :=
    W.isClosedEmbedding.isEmbedding.isInducing.isPreconnected_image.1 (by
      rw [Set.image_preimage_eq_of_subset (hTO.trans (Set.image_subset_range _ _))]
      exact hTp)
  have hKO : ∀ k : closedBall (0 : ℂ) 1 × Circle, W.toFun k ∈ T →
      (k.2 : ℂ) ∈ Complex.slitPlane := by
    intro k hk
    obtain ⟨k', hk', h⟩ := hTO hk
    have e := W.isClosedEmbedding.injective h
    subst e
    exact hk'
  -- the sheet of the tube, a continuous function with finitely many values on the arc
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (W.α : ℂ) * c = (W.p : ℂ) :=
    ⟨(W.α : ℂ)⁻¹ * (W.p : ℂ), mul_inv_cancel_left₀ hα _⟩
  let g : closedBall (0 : ℂ) 1 × Circle → ℂ := fun k =>
    (k.1 : ℂ) * Complex.exp (-c * ((Complex.arg (k.2 : ℂ) : ℂ) * Complex.I))
  have hgc : ContinuousOn g (W.toFun ⁻¹' T) := by
    intro k hk
    have h1 : ContinuousAt (fun k : closedBall (0 : ℂ) 1 × Circle => Complex.arg (k.2 : ℂ)) k :=
      Filter.Tendsto.comp (Complex.continuousAt_arg (hKO k hk))
        ((hval.comp continuous_snd).tendsto k)
    have h2 : ContinuousAt
        (fun k : closedBall (0 : ℂ) 1 × Circle => (Complex.arg (k.2 : ℂ) : ℂ)) k :=
      Filter.Tendsto.comp (Complex.continuous_ofReal.tendsto _) h1
    exact ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
      (continuousAt_const.mul (h2.mul continuousAt_const)).cexp).continuousWithinAt
  have hgK : ∀ k : closedBall (0 : ℂ) 1 × Circle, W.toFun k ∈ T → g k ^ W.α = z ^ W.α := by
    intro k hk
    obtain ⟨θ, h1, h2⟩ := (hrel a k).1 (fibres_iff.2 (hT1 _ hk))
    have hθ : (θ : ℂ) ≠ 0 := Circle.coe_ne_zero θ
    have hw : Complex.exp ((Complex.arg (k.2 : ℂ) : ℂ) * Complex.I) = (k.2 : ℂ) := by
      rw [← Circle.coe_exp, Circle.exp_arg]
    have he : (W.α : ℂ) * (-c * ((Complex.arg (k.2 : ℂ) : ℂ) * Complex.I)) =
        ((-W.p : ℤ) : ℂ) * ((Complex.arg (k.2 : ℂ) : ℂ) * Complex.I) := by
      rw [Int.cast_neg, ← hc]
      ring
    have h3 : Complex.exp (-c * ((Complex.arg (k.2 : ℂ) : ℂ) * Complex.I)) ^ W.α =
        (k.2 : ℂ) ^ (-W.p) := by
      rw [← Complex.exp_nat_mul, he, Complex.exp_int_mul, hw]
    calc g k ^ W.α = (k.1 : ℂ) ^ W.α * (k.2 : ℂ) ^ (-W.p) := (mul_pow _ _ _).trans (by rw [h3])
      _ = z ^ W.α := by
        rw [h1, h2, ha1, ha2, mul_one, hcoe, hcoe, mul_pow, ← zpow_natCast ((θ : ℂ) ^ W.p),
          ← zpow_mul, ← zpow_mul, mul_right_comm, ← zpow_add₀ hθ,
          show W.p * (W.α : ℤ) + (W.α : ℤ) * -W.p = 0 by ring, zpow_zero, one_mul]
  have hfin : (g '' (W.toFun ⁻¹' T)).Finite := by
    refine (Polynomial.nthRoots W.α (z ^ W.α)).toFinset.finite_toSet.subset ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots W.α_pos]
    exact hgK k hk
  have hg : g a = g b := by
    by_contra hne
    exact (hK.image g hgc).infinite_of_nontrivial
      ⟨g a, ⟨a, haT, rfl⟩, g b, ⟨b, hbT, rfl⟩, hne⟩ hfin
  -- so the two points agree, and `α` divides `p`
  have hg' : (a.1 : ℂ) * Complex.exp (-c * ((Complex.arg (a.2 : ℂ) : ℂ) * Complex.I)) =
      (b.1 : ℂ) * Complex.exp (-c * ((Complex.arg (b.2 : ℂ) : ℂ) * Complex.I)) := hg
  rw [ha1, hb1, ha2, hb2, Circle.coe_one, Complex.arg_one, Complex.ofReal_zero, zero_mul,
    mul_zero, Complex.exp_zero, mul_one, mul_one] at hg'
  have hζp : ((ζ ^ W.p : Circle) : ℂ) = 1 :=
    mul_right_cancel₀ hz0 (hg'.symm.trans (one_mul z).symm)
  rw [hζ] at hζp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hζp
  have hpC : (W.p : ℂ) = (n : ℂ) * (W.α : ℂ) :=
    mul_right_cancel₀ hxI (hn.trans (by rw [← hxC]; ring))
  have hpn : W.p = n * (W.α : ℤ) := by exact_mod_cast hpC
  have hu : IsUnit (W.α : ℤ) :=
    W.isCoprime.isUnit_of_dvd' ⟨n, hpn.trans (mul_comm _ _)⟩ dvd_rfl
  rcases Int.isUnit_iff.1 hu with h | h <;> omega

/-! ### The invariants -/

/-- The space of fibres is the 2-sphere. -/
def baseHomeomorph : Quotient fibration.fibres ≃ₜ S2 where
  toFun := Quotient.lift Prod.fst fun _ _ h => h
  invFun x := Quotient.mk _ (x, 1)
  left_inv q := by
    induction q using Quotient.ind
    exact Quotient.sound rfl
  right_inv _ := rfl
  continuous_toFun := continuous_fst.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.comp (by fun_prop)

/-- The open tube lies over the open disc. -/
theorem mem_openPart_tube {x : S2} {y : S2 × Circle} :
    y ∈ (tube x).openPart ↔ y.1 ∈ planeMap x '' ball 0 1 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1, mem_ball_zero_iff.2 ha, rfl⟩
  · rintro ⟨z, hz, h⟩
    exact ⟨(⟨z, ball_subset_closedBall hz⟩, y.2), mem_ball_zero_iff.1 hz, Prod.ext h rfl⟩

/-- The invariants, for an orientation for which one of the tubes is positive. -/
theorem hasInvariants_of_isPositive {o : Manifold.Orientation (𝓡 3) (S2 × Circle)} {x : S2}
    (h : (tube x).IsPositive o) : fibration.HasInvariants o ⟨0, true, 0, 0⟩ := by
  have hU : ∀ y : S2 × Circle, y ∈ (⋃ _ : Fin (0 + 1), (tube x).openPart)ᶜ ↔
      y.1 ∉ planeMap x '' ball 0 1 := fun y => by
    rw [Set.mem_compl_iff, Set.mem_iUnion, exists_const, mem_openPart_tube]
  refine ⟨?_, 0, fun _ => tube x, {y | y.2 = 1 ∧ y.1 ∉ planeMap x '' ball 0 1}, fun _ => 0,
    ⟨fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim, rfl, fun i => i.elim0,
      fun W hW => absurd (multiplicity_eq_one W) (by omega)⟩, fun _ => h,
    ⟨?_, fun y hy => (hU y).2 hy.2,
      fun y hy => ⟨(y.1, 1), ⟨⟨rfl, (hU y).1 hy⟩, rfl⟩, fun z hz => Prod.ext hz.2.symm hz.1.1⟩⟩,
    fun _ => ⟨⟨fun t => (t, 1), by fun_prop⟩, 1, 0, fun s t hst => congrArg Prod.fst hst, ?_, ?_,
      ?_, ?_, ?_⟩, rfl, rfl⟩
  · exact (Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)).of_homeomorph baseHomeomorph.symm
  · exact (isClosed_singleton.preimage continuous_snd).inter
      (((isOpenEmbedding_planeMap x).isOpenMap _ isOpen_ball).isClosed_compl.preimage
        continuous_fst)
  · ext y
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨⟨rfl, ?_⟩, (t, 1), rfl⟩
      rintro ⟨z, hz, h⟩
      rw [(isOpenEmbedding_planeMap x).injective h, mem_ball_zero_iff, Circle.norm_coe] at hz
      exact lt_irrefl _ hz
    · rintro ⟨⟨h1, -⟩, ⟨u, w⟩, rfl⟩
      exact ⟨u, congrArg (fun w => (tube x).boundaryPoint (u, w)) h1.symm⟩
  · simp only [zpow_one, zpow_zero]
    exact .refl _
  all_goals norm_num [tube]

/-- **The invariants of the product fibration**, the same for both orientations. -/
theorem hasInvariants (o : Manifold.Orientation (𝓡 3) (S2 × Circle)) :
    fibration.HasInvariants o ⟨0, true, 0, 0⟩ := by
  obtain ⟨x⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  by_cases h : (tube x).IsPositive o
  · exact hasInvariants_of_isPositive h
  · have h1 := (hasInvariants_of_isPositive
      ((FurtherTheory.FibredTube.isPositive_neg_iff _).2 h)).neg
    rwa [Manifold.Orientation.neg_neg] at h1

/-! ### Loops -/

/-- The 2-sphere without a point is simply connected. -/
theorem simplyConnectedSpace_compl (x : S2) : SimplyConnectedSpace ↥({x}ᶜ : Set S2) :=
  ((Homeomorph.setCongr (stereographic'_source (n := 2) x).symm).trans
    ((stereographic' 2 x).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target x)).trans
        (Homeomorph.Set.univ _)))).toHomotopyEquiv.simplyConnectedSpace

section Loops

variable {S : SeifertFibration (S2 × Circle)} {V : S.FibredTube} {x : S2}

/-- The complement of a fibre over a point is the product of the circle and a sphere without a
point. -/
def complHomeomorph (h : V.core = {y | y.1 = x}) : ↥V.coreᶜ ≃ₜ Circle × ↥({x}ᶜ : Set S2) where
  toFun y := (y.1.2, ⟨y.1.1, fun hy => y.2 (h.superset hy)⟩)
  invFun y := ⟨(y.2.1, y.1), fun hy => y.2.2 (h.subset hy)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The winding number of the second coordinate along the loops in the complement of a fibre. -/
def complWinding (h : V.core = {y | y.1 = x}) (y : ↥V.coreᶜ) :
    FundamentalGroup ↥V.coreᶜ y ≃* Multiplicative ℤ :=
  have := simplyConnectedSpace_compl x
  FundamentalGroup.homeoCircleProdEquiv (complHomeomorph h) y

/-- The winding number of the second coordinate along the loops in the manifold. -/
def winding (y : S2 × Circle) : FundamentalGroup (S2 × Circle) y ≃* Multiplicative ℤ :=
  have : SimplyConnectedSpace S2 := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  FundamentalGroup.homeoCircleProdEquiv (Homeomorph.prodComm S2 Circle) y

/-- A loop in the complement of a fibre whose second coordinate has the angle `b`. -/
theorem complWinding_mk (h : V.core = {y | y.1 = x}) {y : ↥V.coreᶜ} (γ : Path y y) (b : C(I, ℝ))
    (hb : ∀ t, (γ t : S2 × Circle).2 = Circle.exp (b t)) (k : ℤ)
    (hk : b 1 = b 0 + k * (2 * Real.pi)) :
    complWinding h y (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k :=
  (Circle.fundamentalGroupEquiv_apply_eq_iff
    (γ.map (f := fun y : ↥V.coreᶜ => y.1.2) (by fun_prop)) b (fun t => (hb t).symm) k).2 hk

/-- The winding number of a loop in the complement is that of the loop in the manifold. -/
theorem winding_map (h : V.core = {y | y.1 = x}) (y : ↥V.coreᶜ) (g : FundamentalGroup ↥V.coreᶜ y) :
    winding y (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ y g) =
      complWinding h y g := by
  induction g using Quotient.ind
  rfl

end Loops

/-! ### The presentation -/

open Seifert

/-- The relators of the invariants of the product fibration are trivial in the integers. -/
theorem lift_relator {w : FreeGroup (Option (Generator 0 0 true))}
    (hw : w ∈ seifertRelators true 0 0 (r := 0) ![]) :
    FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ)) w = 1 := by
  rcases hw with rfl | ⟨i | i | i, -⟩ | ⟨i, -⟩
  · simp [orbifoldWord]
  all_goals exact i.elim0

/-- The invariants of the product fibration present the group of the integers, with the fibre as its
generator. -/
def groupEquiv : SeifertGroup true 0 0 (r := 0) ![] ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (PresentedGroup.toGroup fun _ hw => lift_relator hw)
    (zpowersHom _ (PresentedGroup.of none))
    (PresentedGroup.ext fun x => by
      rcases x with _ | i | i | i
      · simp
      all_goals exact i.elim0)
    (MonoidHom.ext_mint (by simp))

/-- The fibre is the generator. -/
theorem groupEquiv_of : groupEquiv (PresentedGroup.of none) = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of (x := none) fun _ hw => lift_relator hw

end Published3.SphereProduct
