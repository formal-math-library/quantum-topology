import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Morse representatives

Adding a linear form `a x + b y` to the height is realised by an ambient isotopy. The pairs
`(a, b)` for which the new height has a degenerate critical point on a given link are critical
values of a map from the plane to itself, hence form a null set by Sard's theorem in equal
dimensions. In particular every link type, and every knot type, has a Morse representative.
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace Canon.HeightShear

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The linear map that adds the linear form with coefficients `v` in the horizontal coordinates
to the height. -/
def shear (v : ℝ × ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2 + v.1 * x 0 + v.2 * x 1]
      map_add' := fun a b => by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c a => by ext j; fin_cases j <;> simp; ring }

lemma shear_apply (v : ℝ × ℝ) (x : Space) :
    shear v x = !₂[x 0, x 1, x 2 + v.1 * x 0 + v.2 * x 1] := rfl

lemma shear_shear (v w : ℝ × ℝ) (x : Space) : shear v (shear w x) = shear (v + w) x := by
  ext j; fin_cases j <;> simp [shear_apply]; ring

lemma shear_zero (x : Space) : shear 0 x = x := by
  ext j; fin_cases j <;> simp [shear_apply]

lemma shear_injective (v : ℝ × ℝ) : Function.Injective (shear v) :=
  Function.LeftInverse.injective (g := shear (-v)) fun x => by
    rw [shear_shear, neg_add_cancel, shear_zero]

/-- The shears of the height by the multiples of `v`, as an ambient isotopy. -/
def isotopy (v : ℝ × ℝ) : AmbientIsotopy where
  toFun t := shear (t • v)
  invFun t := shear (-(t • v))
  smooth := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [shear_apply, Function.uncurry_def] <;> fun_prop
  smooth_inv := contDiff_euclidean.2 fun j => by
    fin_cases j <;> simp [shear_apply, Function.uncurry_def] <;> fun_prop
  left_inv t x := by rw [shear_shear, neg_add_cancel, shear_zero]
  right_inv t x := by rw [shear_shear, add_neg_cancel, shear_zero]
  map_zero x := by rw [zero_smul, shear_zero]

/-- The link with the height sheared by `v`. -/
def shearLink (L : Link) (v : ℝ × ℝ) : Link where
  numComponents := L.numComponents
  curve i t := shear v (L.curve i t)
  smooth i := (shear v).contDiff.comp (L.smooth i)
  periodic i t := congrArg (shear v) (L.periodic i t)
  deriv_ne_zero i t h := by
    have hd := ((L.smooth i).differentiable (by simp) t).hasDerivAt
    have he := ((shear v).hasFDerivAt.comp_hasDerivAt t hd).deriv
    exact L.deriv_ne_zero i t (shear_injective v (by rw [map_zero]; exact he.symm.trans h))
  eq_imp i j s t h := L.eq_imp i j s t (shear_injective v h)

lemma isIsotopic_shearLink (L : Link) (v : ℝ × ℝ) : L.IsIsotopic (shearLink L v) :=
  ⟨Equiv.refl _, isotopy v, fun _ => .id, fun i t => by
    show shear ((1 : ℝ) • v) (L.curve i t) = shear v (L.curve i t)
    rw [one_smul]⟩

variable {p : ℝ → Space}

/-- Along a smooth curve `F` of vectors, the pairs `v` for which the linear form `(v, 1)`
vanishes to second order at a parameter where `F` is not `0` form a null set. -/
lemma volume_zeroForms {F : ℝ → Space} (hF : ContDiff ℝ ∞ F) :
    volume {v : ℝ × ℝ | ∃ s, F s ≠ 0 ∧
      F s 0 * v.1 + F s 1 * v.2 + F s 2 = 0 ∧
      deriv F s 0 * v.1 + deriv F s 1 * v.2 + deriv F s 2 = 0} = 0 := by
  classical
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hd : ∀ s (j : Fin 3), HasDerivAt (fun r => F r j) (deriv F s j) s :=
    fun s j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s
      ((hF.differentiable (by simp)) s).hasDerivAt
  let u : ℝ → ℝ := fun s => F s 0
  let w : ℝ → ℝ := fun s => F s 1
  let q : ℝ → ℝ := fun s => F s 2
  let D : ℝ → ℝ := fun s => u s ^ 2 + w s ^ 2
  let P₁ : ℝ → ℝ := fun s => -(q s * u s) / D s
  let P₂ : ℝ → ℝ := fun s => -(q s * w s) / D s
  let G : ℝ × ℝ → ℝ × ℝ := fun x => (P₁ x.1 + x.2 * -w x.1, P₂ x.1 + x.2 * u x.1)
  let B : Set (ℝ × ℝ) := {x | D x.1 ≠ 0 ∧ deriv F x.1 0 * (G x).1 +
    deriv F x.1 1 * (G x).2 + deriv F x.1 2 = 0}
  refine measure_mono_null (t := G '' B) ?_ ?_
  · rintro v ⟨s, h₀, h₁, h₂⟩
    have hD : D s ≠ 0 := fun h => by
      obtain ⟨h0, h0'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      simp only [sq_eq_zero_iff, u, w] at h0 h0'
      refine h₀ ?_
      rw [h0, h0'] at h₁
      ext j; fin_cases j <;> simp_all
    have hv : G (s, (-w s * v.1 + u s * v.2) / D s) = v := by
      change u s * v.1 + w s * v.2 + q s = 0 at h₁
      refine Prod.ext ?_ ?_
      · simp only [G, P₁, ← add_div, div_mul_eq_mul_div]
        rw [div_eq_iff hD]
        simp only [D]; linear_combination (-u s) * h₁
      · simp only [G, P₂, ← add_div, div_mul_eq_mul_div]
        rw [div_eq_iff hD]
        simp only [D]; linear_combination (-w s) * h₁
    exact ⟨_, ⟨hD, by rwa [hv]⟩, hv⟩
  · have hf : ∀ x ∈ B, ∃ f : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt G f x ∧
        ∃ h : ℝ × ℝ, h ≠ 0 ∧ f h = 0 := by
      rintro ⟨s, c⟩ ⟨hD, h₂⟩
      have hu : HasDerivAt u _ s := hd s 0
      have hw : HasDerivAt w _ s := hd s 1
      have hq : HasDerivAt q _ s := hd s 2
      have hD' : HasDerivAt D _ s := (hu.pow 2).add (hw.pow 2)
      obtain ⟨a₁, hP₁⟩ : ∃ a, HasDerivAt P₁ a s := ⟨_, ((hq.mul hu).neg).div hD' hD⟩
      obtain ⟨a₂, hP₂⟩ : ∃ a, HasDerivAt P₂ a s := ⟨_, ((hq.mul hw).neg).div hD' hD⟩
      have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, c) :=
        hasFDerivAt_fst
      have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, c) :=
        hasFDerivAt_snd
      have hG := ((hP₁.comp_hasFDerivAt (s, c) hfst).add
          (hsnd.mul (hw.neg.comp_hasFDerivAt (s, c) hfst))).prodMk
        ((hP₂.comp_hasFDerivAt (s, c) hfst).add
          (hsnd.mul (hu.comp_hasFDerivAt (s, c) hfst)))
      refine ⟨_, hG, ?_⟩
      have hev : (fun r => u r * P₁ r + w r * P₂ r + q r) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [hD'.continuousAt.eventually_ne hD] with r hr
        simp only [P₁, P₂, mul_div_assoc', ← add_div]
        rw [div_add' _ _ _ hr, div_eq_zero_iff]
        left
        simp only [D]; ring
      have hid := (((hu.mul hP₁).add (hw.mul hP₂)).add hq).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
      simp only [G] at h₂
      set A₁ := a₁ + c * -deriv F s 1 with hA₁
      set A₂ := a₂ + c * deriv F s 0 with hA₂
      have horth : u s * A₁ + w s * A₂ = 0 := by
        rw [hA₁, hA₂]; linear_combination hid - h₂
      refine ⟨(1, -((-w s * A₁ + u s * A₂) / D s)), by simp, ?_⟩
      refine Prod.ext ?_ ?_
      · simp [A₁, A₂]
        field_simp
        simp only [D, A₁, A₂] at horth ⊢; linear_combination u s * horth
      · simp [A₁, A₂]
        field_simp
        simp only [D, A₁, A₂] at horth ⊢; linear_combination w s * horth
    choose! f hf h hh hfh using hf
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (hf x hx).hasFDerivWithinAt) fun x hx => ?_
    show LinearMap.det (f x : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
    exact fun hker => hh x hx ((LinearMap.ker_eq_bot'.1 hker) _ (hfh x hx))

/-- The shears that give the height on a regular smooth curve a degenerate critical point form a
null set. -/
lemma volume_degenerate (hp : ContDiff ℝ ∞ p) (hreg : ∀ s, deriv p s ≠ 0) :
    volume {v : ℝ × ℝ | ∃ s,
      deriv p s 0 * v.1 + deriv p s 1 * v.2 + deriv p s 2 = 0 ∧
      deriv (deriv p) s 0 * v.1 + deriv (deriv p) s 1 * v.2 + deriv (deriv p) s 2 = 0} = 0 :=
  measure_mono_null (Set.ofPred_subset_ofPred.2 fun _ ⟨s, h⟩ => ⟨s, hreg s, h⟩)
    (volume_zeroForms (contDiff_infty_iff_deriv.1 hp).2)

lemma hasDerivAt_height_shear (hp : ContDiff ℝ ∞ p) (v : ℝ × ℝ) (s : ℝ) :
    HasDerivAt (Kontsevich.height ∘ fun t => shear v (p t))
      (deriv p s 0 * v.1 + deriv p s 1 * v.2 + deriv p s 2) s := by
  have hd : ∀ j : Fin 3, HasDerivAt (fun t => p t j) (deriv p s j) s := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s
      ((hp.differentiable (by simp)) s).hasDerivAt
  refine ((((hd 2).add ((hd 0).const_mul v.1)).add ((hd 1).const_mul v.2)).congr_deriv
    (by ring)).congr_of_eventuallyEq (.of_eq (funext fun t => ?_))
  simp [Kontsevich.height, shear_apply]

/-- The shears that do not make a link Morse form a null set. -/
theorem volume_not_isMorse_shearLink (L : Link) :
    volume {v | ¬(shearLink L v).IsMorse} = 0 := by
  refine measure_mono_null (t := ⋃ i, {v : ℝ × ℝ | ∃ s,
      deriv (L.curve i) s 0 * v.1 + deriv (L.curve i) s 1 * v.2 + deriv (L.curve i) s 2 = 0 ∧
      deriv (deriv (L.curve i)) s 0 * v.1 + deriv (deriv (L.curve i)) s 1 * v.2 +
        deriv (deriv (L.curve i)) s 2 = 0}) (fun v hv => ?_)
    (measure_iUnion_null fun i => volume_degenerate (L.smooth i) (L.deriv_ne_zero i))
  simp only [Link.IsMorse, mem_ofPred_eq, not_forall, not_not] at hv
  obtain ⟨i, s, h₁, h₂⟩ := hv
  refine mem_iUnion.2 ⟨i, s, (hasDerivAt_height_shear (L.smooth i) v s).deriv ▸ h₁, ?_⟩
  have hd : ∀ (r : ℝ) (j : Fin 3),
      HasDerivAt (fun t => deriv (L.curve i) t j) (deriv (deriv (L.curve i)) r j) r :=
    fun r j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt r
      (((contDiff_infty_iff_deriv.1 (L.smooth i)).2.differentiable (by simp)) r).hasDerivAt
  rw [show deriv (Kontsevich.height ∘ (shearLink L v).curve i) = fun t =>
      deriv (L.curve i) t 0 * v.1 + deriv (L.curve i) t 1 * v.2 + deriv (L.curve i) t 2 from
    funext fun t => (hasDerivAt_height_shear (L.smooth i) v t).deriv] at h₂
  exact ((((hd s 0).mul_const v.1).add ((hd s 1).mul_const v.2)).add (hd s 2)).deriv.symm.trans h₂

/-- Every non-empty open set of shears contains one that makes a link Morse. -/
theorem exists_mem_isMorse_shearLink (L : Link) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ v ∈ U, (shearLink L v).IsMorse := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  by_contra h
  simp only [not_exists, not_and] at h
  exact (hU.measure_pos volume hne).ne'
    (measure_mono_null (fun v hv => h v hv) (volume_not_isMorse_shearLink L))

/-- Every link is isotopic to a Morse link. -/
theorem _root_.Canon.Link.exists_isIsotopic_isMorse (L : Link) :
    ∃ L' : Link, L.IsIsotopic L' ∧ L'.IsMorse :=
  let ⟨v, _, hv⟩ := exists_mem_isMorse_shearLink L isOpen_univ univ_nonempty
  ⟨shearLink L v, isIsotopic_shearLink L v, hv⟩

/-- Every knot type has a Morse representative. -/
theorem _root_.Canon.KnotType.exists_isMorse_type_eq (k : KnotType) :
    ∃ K : Knot, K.1.IsMorse ∧ K.type = k :=
  Quotient.inductionOn k fun K =>
    let ⟨v, _, hv⟩ := exists_mem_isMorse_shearLink K.1 isOpen_univ univ_nonempty
    ⟨⟨shearLink K.1 v, K.2⟩, hv,
      (Knot.type_eq_iff.2 (isIsotopic_shearLink K.1 v)).symm⟩

end Canon.HeightShear
