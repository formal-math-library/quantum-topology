/-
The families over the triangle between two that are tamed together.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.Supplements.StructureJoinings.Between

/-!
# Families between two tamed families over the triangle

Let at every point of a complex manifold one form tame all the members of two families over the
triangle, the tangent vectors of three subsets being isotropic.  The families whose deviations from
`i` are the combinations of theirs are tamed by the same forms, and depend smoothly on the weight.

## Main definitions

* `RefinedNotions.AreTamedTogether`: two families tamed by the same forms.
* `RefinedNotions.mixedFamily`: the families between two others.

## Main results

* `RefinedNotions.isTamedBy_betweenMap`: the structures between two others at one point.
* `RefinedNotions.AreTamedTogether.contDiffOn_coefficients`: smoothness in the weight.
* `RefinedNotions.AreTamedTogether.isTamedTriangleFamily`: the families are tamed.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis FloerAnalysis.Scaling
open FloerAnalysis.Orientation Supplements.StructureJoinings
open FarFloer.Signs (IsTamedTriangleFamily IsSmoothTriangleFamily)

noncomputable section

namespace RefinedNotions

variable {d : ℕ}

section Pointwise

variable {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} {A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {t : ℝ}

/-- **The structures between two that one form tames** are tamed by it. -/
theorem isTamedBy_betweenMap (h : IsTamedBy β A) (h' : IsTamedBy β A') (ht : t ∈ Icc (0 : ℝ) 1) :
    (t, A, A') ∈ betweenDomain d ∧ IsTamedBy β (betweenMap (t, A, A')) := by
  obtain ⟨hs, hI, hp⟩ := h.form.symmetricForm_spec
  have hpos : ∀ {M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTamedBy β M → ∀ v, v ≠ 0 →
      0 < symmetricForm β (Complex.I • v) (M v) := fun hM v hv => by
    rw [symmetricForm_apply, h.form.map_smul_I]
    exact hM.pos v hv
  have hu := (h.isUnit ht).1
  have hu' := (h'.isUnit ht).1
  have hsum : t • deviation A' + (1 - t) • deviation A =
      ∑ b : Bool, (cond b t (1 - t)) • cond b (deviation A') (deviation A) := by
    rw [Fintype.sum_bool]
    rfl
  have hlt : ∀ a, a ≠ 0 → symmetricForm β ((t • deviation A' + (1 - t) • deviation A) a)
      ((t • deviation A' + (1 - t) • deviation A) a) < symmetricForm β a a := fun a ha => by
    rw [hsum]
    refine combination_lt _ hs Finset.univ hp (fun b _ => ?_)
      (by rw [Fintype.sum_bool]; exact (add_sub_cancel t 1).le) (fun b _ a ha => ?_) ha
    · cases b
      exacts [sub_nonneg.2 ht.2, ht.1]
    · cases b
      exacts [deviation_lt _ hs hI hp h.sq (hpos h) ha, deviation_lt _ hs hI hp h'.sq (hpos h') ha]
  have h1 := isUnit_one_add_of_lt _ hlt
  refine ⟨⟨⟨hu, hu'⟩, h1⟩, h.form, ofDeviation_mul_self h1, fun v hv => ?_⟩
  have hanti : mulI (Fin d → ℂ) * (t • deviation A' + (1 - t) • deviation A) =
      -((t • deviation A' + (1 - t) • deviation A) * mulI (Fin d → ℂ)) := by
    rw [hsum]
    refine combination_anticomm Finset.univ fun b _ => ?_
    cases b
    exacts [mulI_mul_deviation h.sq hu, mulI_mul_deviation h'.sq hu']
  have := ofDeviation_pos _ hs hI hanti hlt hv
  rwa [symmetricForm_apply, h.form.map_smul_I] at this

/-- Passing to the structures between two others commutes with conjugation by a unit that commutes
with `i`. -/
theorem betweenMap_conj (u : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)
    (hu : u.1 * mulI (Fin d → ℂ) = mulI (Fin d → ℂ) * u.1)
    (h : (t, A, A') ∈ betweenDomain d) :
    (t, u.1 * A * u⁻¹.1, u.1 * A' * u⁻¹.1) ∈ betweenDomain d ∧
      betweenMap (t, u.1 * A * u⁻¹.1, u.1 * A' * u⁻¹.1) = u.1 * betweenMap (t, A, A') * u⁻¹.1 := by
  obtain ⟨⟨hA, hA'⟩, h1⟩ := h
  have hadd : ∀ {M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsUnit (M + mulI (Fin d → ℂ)) →
      IsUnit (u.1 * M * u⁻¹.1 + mulI (Fin d → ℂ)) := fun hM => by
    rw [← conj_mulI u hu, ← add_mul, ← mul_add]
    exact (u.isUnit.mul hM).mul u⁻¹.isUnit
  have hsum : t • deviation (u.1 * A' * u⁻¹.1) + (1 - t) • deviation (u.1 * A * u⁻¹.1) =
      u.1 * (t • deviation A' + (1 - t) • deviation A) * u⁻¹.1 := by
    rw [deviation_conj u hu hA, deviation_conj u hu hA']
    refine ContinuousLinearMap.ext fun v => ?_
    show t • u.1 (deviation A' (u⁻¹.1 v)) + (1 - t) • u.1 (deviation A (u⁻¹.1 v)) =
      u.1 (t • deviation A' (u⁻¹.1 v) + (1 - t) • deviation A (u⁻¹.1 v))
    rw [map_add, map_smul, map_smul]
  refine ⟨⟨⟨hadd hA, hadd hA'⟩, ?_⟩, ?_⟩
  · show IsUnit (1 + (_ + _))
    rw [hsum, show (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = u.1 * 1 * u⁻¹.1 by rw [mul_one, u.mul_inv],
      ← add_mul, ← mul_add]
    exact (u.isUnit.mul h1).mul u⁻¹.isUnit
  · show ofDeviation (_ + _) = _
    rw [hsum, ofDeviation_conj u hu h1]
    rfl

end Pointwise

section Family

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- In the three ends of the disc the family `K` is the three paths `L`. -/
def IsPathsInEnds (R : ℝ) (L : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ z ∈ puncturedTriangle, (z ∈ incomingEnd R → K z = L 0 (stripCoordinate z)) ∧
    (Complex.I * z ∈ incomingEnd R → K z = L 1 (stripCoordinate (Complex.I * z))) ∧
    (z ∈ outgoingEnd R → K z = L 2 (stripCoordinate z))

/-- The families between `K` and `K'`: up to the time zero it is `K` and from the time one on `K'`,
and between these the deviation from `i` is a combination of theirs. -/
def mixedFamily (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (t : ℝ) :
    EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X :=
  if t ≤ 0 then K else if 1 ≤ t then K' else fun z q =>
    betweenMap (t.smoothTransition, modelMap (K z q), modelMap (K' z q))

/-- Up to the time zero one has the first family. -/
theorem mixedFamily_of_nonpos {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {t : ℝ} (ht : t ≤ 0) :
    mixedFamily K K' t = K :=
  if_pos ht

/-- From the time one on one has the second family. -/
theorem mixedFamily_of_one_le {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {t : ℝ} (ht : 1 ≤ t) :
    mixedFamily K K' t = K' :=
  (if_neg (zero_lt_one.trans_le ht).not_ge).trans (if_pos ht)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Two smooth families over the triangle are *tamed together* for three subsets when they are paths
in the ends, and at every point one form tames the members of both, the tangent vectors of the
subsets being isotropic. -/
structure AreTamedTogether (Tα Tβ Tγ : Set X) (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) :
    Prop where
  /-- The first family is smooth. -/
  left : IsSmoothTriangleFamily K
  /-- The second family is smooth. -/
  right : IsSmoothTriangleFamily K'
  /-- The families in the ends. -/
  ends : ∃ R L L', IsPathsInEnds R L K ∧ IsPathsInEnds R L' K'
  /-- The forms. -/
  tamed : ∀ q : X, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
    (∀ z ∈ puncturedTriangle,
      IsTamedBy β (modelMap (K z q)) ∧ IsTamedBy β (modelMap (K' z q))) ∧
    ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
      ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0

namespace AreTamedTogether

variable {Tα Tβ Tγ : Set X} {K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  (h : AreTamedTogether Tα Tβ Tγ K K') {t : ℝ} {z : ℂ}
include h

/-- The first family is tamed together with itself. -/
theorem refl : AreTamedTogether Tα Tβ Tγ K K := by
  obtain ⟨R, L, -, hL, -⟩ := h.ends
  exact ⟨h.left, h.left, ⟨R, L, L, hL, hL⟩, fun q => (h.tamed q).imp fun β hβ =>
    ⟨fun z hz => ⟨(hβ.1 z hz).1, (hβ.1 z hz).1⟩, hβ.2⟩⟩

/-- On the triangle the families between are given by the combinations at all times. -/
theorem mixedFamily_apply (hz : z ∈ puncturedTriangle) (q : X) :
    mixedFamily K K' t z q =
      betweenMap (t.smoothTransition, modelMap (K z q), modelMap (K' z q)) := by
  obtain ⟨β, hβ, -⟩ := h.tamed q
  obtain ⟨h₀, h₁⟩ := hβ z hz
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  rcases le_or_gt t 0 with ht | ht
  · rw [mixedFamily_of_nonpos ht, Real.smoothTransition.zero_of_nonpos ht]
    show _ = ofDeviation ((0 : ℝ) • _ + (1 - 0 : ℝ) • deviation (modelMap (K z q)))
    rw [zero_smul, zero_add, sub_zero, one_smul, ofDeviation_deviation h₀.sq (h₀.isUnit h0).1]
  rcases le_or_gt 1 t with ht' | ht'
  · rw [mixedFamily_of_one_le ht', Real.smoothTransition.one_of_one_le ht']
    show _ = ofDeviation ((1 : ℝ) • deviation (modelMap (K' z q)) + (1 - 1 : ℝ) • _)
    rw [sub_self, zero_smul, add_zero, one_smul, ofDeviation_deviation h₁.sq (h₁.isUnit h0).1]
  · have e : mixedFamily K K' t = fun z q =>
        betweenMap (t.smoothTransition, modelMap (K z q), modelMap (K' z q)) :=
      (if_neg ht.not_ge).trans (if_neg ht'.not_ge)
    rw [e]

/-- Between the first family and itself there is no other. -/
theorem mixedFamily_self (hz : z ∈ puncturedTriangle) : mixedFamily K K t z = K z := by
  funext q
  obtain ⟨β, hβ, -⟩ := h.tamed q
  obtain ⟨h₀, -⟩ := hβ z hz
  rw [h.refl.mixedFamily_apply hz]
  show ofDeviation (_ • deviation (modelMap (K z q)) + _ • deviation (modelMap (K z q))) = _
  rw [← add_smul, add_sub_cancel, one_smul,
    ofDeviation_deviation h₀.sq (h₀.isUnit (left_mem_Icc.2 zero_le_one)).1]

/-- At every point one form tames all the families between. -/
theorem exists_form (q : X) : ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
    (∀ t, ∀ z ∈ puncturedTriangle, IsTamedBy β (modelMap (mixedFamily K K' t z q))) ∧
    ∀ T ∈ ({Tα, Tβ, Tγ} : Set (Set X)), q ∈ T →
      ∀ u ∈ tangentVectors T q, ∀ w ∈ tangentVectors T q, β u w = 0 := by
  obtain ⟨β, hβ, hiso⟩ := h.tamed q
  refine ⟨β, fun t z hz => ?_, hiso⟩
  rw [h.mixedFamily_apply hz]
  exact (isTamedBy_betweenMap (hβ z hz).1 (hβ z hz).2
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩).2

/-- The members of the families between are almost complex structures. -/
theorem sq (t : ℝ) {z : ℂ} (hz : z ∈ puncturedTriangle) (q : X)
    (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q) :
    mixedFamily K K' t z q (mixedFamily K K' t z q w) = -w := by
  obtain ⟨β, hβ, -⟩ := h.exists_form q
  exact DFunLike.congr_fun (hβ t z hz).sq w

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- In a chart the coefficients of the two families can be combined with any weight. -/
theorem mem_betweenDomain {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ puncturedTriangle) (x₀ : X)
    {y : Fin d → ℂ} (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    (s, coefficients (fun _ => K z) x₀ (0, y), coefficients (fun _ => K' z) x₀ (0, y)) ∈
      betweenDomain d := by
  obtain ⟨u, hu, hcoef⟩ := exists_chartUnit x₀ hy
  obtain ⟨β, hβ, -⟩ := h.tamed ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
  rw [hcoef, hcoef]
  exact (betweenMap_conj u hu (isTamedBy_betweenMap (hβ z hz).1 (hβ z hz).2 hs).1).1

/-- In a chart the coefficients of the families between are the combinations. -/
theorem coefficients_eq (hz : z ∈ puncturedTriangle) (x₀ : X) {y : Fin d → ℂ}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) :
    coefficients (fun _ => mixedFamily K K' t z) x₀ (0, y) =
      betweenMap (t.smoothTransition, coefficients (fun _ => K z) x₀ (0, y),
        coefficients (fun _ => K' z) x₀ (0, y)) := by
  obtain ⟨u, hu, hcoef⟩ := exists_chartUnit x₀ hy
  obtain ⟨β, hβ, -⟩ := h.tamed ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)
  have hb := betweenMap_conj u hu (isTamedBy_betweenMap (hβ z hz).1 (hβ z hz).2
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩).1
  rw [hcoef, hcoef, hcoef]
  refine Eq.trans ?_ hb.2.symm
  exact congrArg (fun A => u.1 * A * u⁻¹.1) (h.mixedFamily_apply hz _)

/-- **Smoothness in the weight.**  The coefficients of the families between are smooth in the
weight, the point of the triangle and the coordinates together. -/
theorem contDiffOn_coefficients (x₀ : X) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × (Fin d → ℂ)) =>
        coefficients (fun _ => mixedFamily K K' q.1 q.2.1) x₀ (0, q.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  have hc : ∀ {M : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}, IsSmoothTriangleFamily M →
      ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × (Fin d → ℂ)) =>
        coefficients (fun _ => M q.2.1) x₀ (0, q.2.2))
      (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := fun hM =>
    (contDiffOn_coefficients_family hM x₀).comp contDiff_snd.contDiffOn fun q hq => hq.2
  refine (contDiffOn_betweenMap.comp (f := fun q : ℝ × (ℂ × (Fin d → ℂ)) =>
    (q.1.smoothTransition, coefficients (fun _ => K q.2.1) x₀ (0, q.2.2),
      coefficients (fun _ => K' q.2.1) x₀ (0, q.2.2)))
    ((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.prodMk
      ((hc h.left).prodMk (hc h.right))) fun q hq => h.mem_betweenDomain
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ hq.2.1 x₀ hq.2.2).congr
    fun q hq => h.coefficients_eq hq.2.1 x₀ hq.2.2

/-- Each of the families between is smooth. -/
theorem isSmoothTriangleFamily (t : ℝ) : IsSmoothTriangleFamily (mixedFamily K K' t) :=
  contMDiffOn_of_coefficients_param fun x₀ => (h.contDiffOn_coefficients x₀).comp
    (f := fun q : ℂ × (Fin d → ℂ) => (t, q)) (contDiff_const.prodMk contDiff_id).contDiffOn
    fun _ hq => ⟨mem_univ _, hq⟩

/-- **The families between are tamed.** -/
theorem isTamedTriangleFamily (t : ℝ) :
    IsTamedTriangleFamily Tα Tβ Tγ (mixedFamily K K' t) := by
  obtain ⟨R, L, L', hL, hL'⟩ := h.ends
  let P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun k s q =>
    betweenMap (t.smoothTransition, modelMap (L k s q), modelMap (L' k s q))
  have key : ∀ {z : ℂ} (k : Fin 3) (s : ℝ), z ∈ puncturedTriangle → K z = L k s → K' z = L' k s →
      mixedFamily K K' t z = P k s := fun k s hz e e' => funext fun q => by
    rw [h.mixedFamily_apply hz, e, e']
  refine FarFloer.Signs.isTamedTriangleFamily_of_ends (Jab := P 0) (Jbc := P 1) (Jac := P 2)
    (T := R) (fun z hz hR => key 0 _ hz ((hL z hz).1 hR) ((hL' z hz).1 hR))
    (fun z hz hR => key 1 _ hz ((hL z hz).2.1 hR) ((hL' z hz).2.1 hR))
    (fun z hz hR => key 2 _ hz ((hL z hz).2.2 hR) ((hL' z hz).2.2 hR))
    (h.isSmoothTriangleFamily t) (fun _ hz => h.sq t hz) fun q => ?_
  obtain ⟨β, hβ, hiso⟩ := h.exists_form q
  exact ⟨β, (hβ 0 0 ⟨by simp, by simp [eq_comm]⟩).form, fun z hz => (hβ t z hz).pos, hiso⟩

end AreTamedTogether

end Family

end RefinedNotions
