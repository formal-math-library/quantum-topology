/-
The threefold covering of the complement of the trefoil by the roots of a cubic polynomial.
-/
import Canon.Lemmas.Covering.PullbackAlong
import Canon.Lemmas.Covering.PullbackPieces
import Canon.Models.Trefoil.S3.Covering
import Canon.Models.Trefoil.S3.Loops
import Canon.Models.Trefoil.S3.Monodromy
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The threefold covering of the complement of the trefoil

On the 3-sphere `|a|² + |b|² = 1` the trefoil is the set where the polynomial
`t³ - 3 a t + 2 √k b`, `k = 1 / √2`, has a repeated root.  Over its complement the three roots form
a covering.  It is connected, and it is not regular: round one core circle of the sphere one root
stays and the other two are exchanged.

## Main definitions

* `FurtherNotions.TrefoilCover.Space`: pairs of a point off the trefoil and a root at it.
* `FurtherNotions.TrefoilCover.proj`: the point of such a pair.
-/

open Set Topology TrefoilComplement TrefoilComplement.Loops
open scoped unitInterval

noncomputable section

namespace FurtherNotions.TrefoilCover

/-- The trefoil of the 3-sphere. -/
abbrev knot : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := range TrefoilKnotTube.trefoil

/-- The pairs of a point off the trefoil and a root of its cubic polynomial. -/
abbrev Space : Type := {z : ↥knotᶜ × ↥E // iota z.1 = rootCover z.2}

/-- The point off the trefoil of such a pair. -/
def proj (z : Space) : ↥knotᶜ := z.1.1

/-- The root of such a pair. -/
def root (z : Space) : ℂ := z.1.2.1.2

/-- The root is a root of the polynomial of the point. -/
theorem cubic_root (z : Space) : cubic (coordA (proj z).1) (coordB (proj z).1) (root z) = 0 := by
  have h : (iota z.1.1).1 = z.1.2.1.1.1 := congrArg Subtype.val z.2
  have h' : cubic z.1.2.1.1.1.1 z.1.2.1.1.1.2 z.1.2.1.2 = 0 := z.1.2.2
  rw [← h] at h'
  exact h'

/-- The pair of a point and a root. -/
def mk (x : ↥knotᶜ) (t : ℂ) (h : cubic (coordA x.1) (coordB x.1) t = 0) : Space :=
  ⟨(x, ⟨(iota x, t), h⟩), rfl⟩

/-- A pair is determined by its point and its root. -/
theorem ext {z w : Space} (h : proj z = proj w) (h' : root z = root w) : z = w := by
  obtain ⟨⟨x, ⟨⟨d, t⟩, ht⟩⟩, hz⟩ := z
  obtain ⟨⟨y, ⟨⟨d', t'⟩, ht'⟩⟩, hw⟩ := w
  change x = y at h
  change t = t' at h'
  change iota x = d at hz
  change iota y = d' at hw
  subst h h' hz hw
  rfl

/-- The roots form a covering of the complement of the trefoil. -/
theorem isCoveringMap_proj : IsCoveringMap proj :=
  Covering.isCoveringMap_rootCover.pullback_fst iota.continuous

/-- The projection is continuous. -/
theorem continuous_proj : Continuous proj := isCoveringMap_proj.continuous

/-- Over each point off the trefoil there is a root. -/
theorem surjective_proj : Function.Surjective proj := fun x => by
  let P : Polynomial ℂ := .X ^ 3 - .C (3 * coordA x.1) * .X + .C (2 * mu * coordB x.1)
  have hP : P.degree = 3 := by
    simp only [P]
    compute_degree!
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root P (by rw [hP]; decide)
  exact ⟨mk x t (by simpa [P, cubic] using ht), rfl⟩

/-- Over each point off the trefoil there are finitely many roots. -/
theorem finite_fibre (x : ↥knotᶜ) : (proj ⁻¹' {x}).Finite := by
  refine Finite.of_finite_image (f := fun z => (coordA (proj z).1, root z))
    ((Covering.finite_rootMap_fibre (coordA x.1, coordB x.1)).subset ?_) fun z hz w hw h => ?_
  · rintro _ ⟨z, rfl, rfl⟩
    exact (Covering.rootMap_eq_iff _ _ _).2 (cubic_root z)
  · exact ext (hz.trans hw.symm) (Prod.ext_iff.1 h).2

/-- The roots over the point `(1, 0)` are `0` and the square roots of `3`. -/
theorem exists_root_iff {t : ℂ} :
    (∃ z, proj z = xk ∧ root z = t) ↔ t = 0 ∨ t = (√3 : ℝ) ∨ t = -((√3 : ℝ) : ℂ) := by
  have hA : coordA xk.1 = 1 := coordA_mk _ _ _
  have hB : coordB xk.1 = 0 := coordB_mk _ _ _
  rw [← cubic_one_zero_eq_zero_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := cubic_root z
    rwa [hz, hA, hB] at h
  · exact fun ht => ⟨mk xk t (by rwa [hA, hB]), rfl, rfl⟩

/-- There are three roots over the point `(1, 0)`. -/
theorem ncard_fibre_xk : (proj ⁻¹' {xk}).ncard = 3 := by
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hinj : InjOn root (proj ⁻¹' {xk}) := fun z hz w hw h => ext (hz.trans hw.symm) h
  have him : root '' (proj ⁻¹' {xk}) = {0, ((√3 : ℝ) : ℂ), -((√3 : ℝ) : ℂ)} := by
    ext t
    exact exists_root_iff
  rw [← hinj.ncard_image, him]
  exact ncard_eq_three.2 ⟨_, _, _, h3.symm, (neg_ne_zero.2 h3).symm, self_ne_neg.2 h3, rfl⟩

/-- The covering space is path connected, as the complement of the trefoil is: over the circle
`a = 0` the roots form one circle. -/
theorem pathConnectedSpace [PathConnectedSpace ↥knotᶜ] : PathConnectedSpace Space := by
  let r : ℝ := (2 * mu) ^ (3⁻¹ : ℝ)
  have hmu := mu_pos
  have hr : 0 < r := by positivity
  have hr3 : r ^ 3 = 2 * mu := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hr3' : (r : ℂ) ^ 3 = 2 * mu := mod_cast hr3
  have hn : ∀ w : Circle, ‖((0 : ℂ), -(w : ℂ) ^ 3).1‖ ^ 2 + ‖((0 : ℂ), -(w : ℂ) ^ 3).2‖ ^ 2 = 1 :=
    fun w => by simp [Circle.norm_coe]
  have hD : ∀ w : Circle, ((0 : ℂ), -(w : ℂ) ^ 3) ∈ D := fun w => by
    simp [D, k_pos.ne']
  have hc : ∀ w : Circle, cubic (coordA (toCompl _ (hn w) (hD w)).1)
      (coordB (toCompl _ (hn w) (hD w)).1) (r * w) = 0 := fun w => by
    rw [show coordA (toCompl _ (hn w) (hD w)).1 = 0 from coordA_mk _ _ _,
      show coordB (toCompl _ (hn w) (hD w)).1 = -(w : ℂ) ^ 3 from coordB_mk _ _ _, cubic, mul_pow,
      hr3']
    ring
  let F : Circle → Space := fun w => mk (toCompl _ (hn w) (hD w)) (r * w) (hc w)
  have hF : Continuous F := by
    have h1 : Continuous fun w : Circle => toCompl _ (hn w) (hD w) :=
      ((TrefoilKnotTube.continuous_pt.comp (by fun_prop : Continuous fun w : Circle =>
        ((0 : ℂ), -(w : ℂ) ^ 3))).subtype_mk _).subtype_mk _
    exact (h1.prodMk (((iota.continuous.comp h1).prodMk (by fun_prop)).subtype_mk _)).subtype_mk _
  have hT : (fun z : Space => z.1.1) ⁻¹' {x | coordA x.1 = 0} = range F := by
    ext z
    constructor
    · intro hz
      have hz0 : coordA (proj z).1 = 0 := hz
      have hb : ‖coordB (proj z).1‖ ^ 2 = 1 := by simpa [hz0] using norm_coordA_sq_add (proj z).1
      have ht : root z ^ 3 = -(r ^ 3 * coordB (proj z).1) := by
        have h := cubic_root z
        rw [hz0, cubic] at h
        rw [hr3']
        linear_combination h
      have hnorm : ‖root z‖ = r := by
        have h := congrArg norm ht
        rw [norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_real,
          (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hb, mul_one,
          Real.norm_of_nonneg hr.le] at h
        exact (pow_left_inj₀ (norm_nonneg _) hr.le three_ne_zero).1 h
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      let w : Circle := ⟨root z / r, mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, hnorm, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne'])⟩
      have hw : (r : ℂ) * w = root z := mul_div_cancel₀ _ hr0
      refine ⟨w, ext (Subtype.ext (Subtype.ext ?_)) hw⟩
      change TrefoilKnotTube.pt 0 (-(w : ℂ) ^ 3) = (proj z).1.1
      rw [← pt_coord (proj z).1, hz0]
      congr 1
      refine mul_left_cancel₀ (pow_ne_zero 3 hr0) ?_
      linear_combination -ht - (r ^ 2 * w ^ 2 + r * w * root z + root z ^ 2) * hw
    · rintro ⟨w, rfl⟩
      exact coordA_mk _ _ _
  have h := isPathConnected_preimage_fst_pullback Covering.isCoveringMap_rootCover iota.continuous
    (subset_univ {x : ↥knotᶜ | coordA x.1 = 0}) (hT ▸ isPathConnected_range hF) fun u _ =>
      ⟨yk, show coordA yk.1 = 0 from coordA_mk _ _ _,
        joinedIn_univ.2 (PathConnectedSpace.joined u yk)⟩
  exact pathConnectedSpace_iff_univ.2 h

/-- No map of the covering space over the complement takes the root `0` over `(1, 0)` to another
root: round the circle `b = 0` the root `0` stays and the others move. -/
theorem not_exists_deck {z w : Space} (hz : proj z = xk) (hz0 : root z = 0) (hw : proj w = xk)
    (hzw : w ≠ z) : ¬ ∃ f : C(Space, Space), proj ∘ f = proj ∧ f z = w := by
  rintro ⟨f, hf, rfl⟩
  have hA : ∀ v : Space, proj v = xk → rootCover v.1.2 = iota xk := fun v hv => by
    rw [← v.2]
    exact congrArg iota hv
  have he : z.1.2 = e0 := Subtype.ext (Prod.ext (hA z hz) hz0)
  have hne : (f z).1.2 ≠ e0 := fun h => hzw (ext (hw.trans hz.symm)
    ((congrArg (fun e : ↥E => e.1.2) h).trans hz0.symm))
  obtain ⟨Γ, h0, h1, hΓ⟩ := hX0
  obtain ⟨Δ, k0, k1, hΔ⟩ := hX _ (hA _ hw) hne
  let lift (Λ : C(I, ↥E)) (h : ∀ s, rootCover (Λ s) = pathX.map iota.continuous s) : C(I, Space) :=
    ⟨fun s => ⟨(pathX s, Λ s), (h s).symm⟩, by fun_prop⟩
  have hp : ∀ s, proj (f (lift Γ hΓ s)) = pathX s := fun s => congrFun hf _
  have hs : lift Γ hΓ 0 = z := ext (pathX.source.trans hz.symm)
    (congrArg (fun e : ↥E => e.1.2) (h0.trans he.symm))
  have ht : lift Γ hΓ 1 = z := ext (pathX.target.trans hz.symm)
    (congrArg (fun e : ↥E => e.1.2) (h1.trans he.symm))
  have hd : lift Δ hΔ 0 = f z := ext (pathX.source.trans hw.symm)
    (congrArg (fun e : ↥E => e.1.2) k0)
  have := Monodromy.lift_unique isCoveringMap_proj (f.comp (lift Γ hΓ)) (lift Δ hΔ)
    ((congrArg f hs).trans hd.symm) hp
  refine k1 ?_
  have h := DFunLike.congr_fun this 1
  exact (congrArg (fun v : Space => v.1.2) (h.symm.trans (congrArg f ht)))

end FurtherNotions.TrefoilCover

end
