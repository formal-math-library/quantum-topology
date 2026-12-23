import Canon.Subfactor.Factor
import Canon.Lemmas.VonNeumann.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The reduction of a factor by a projection of its commutant

Let `N` be a factor on `H` and `e` a nonzero projection of its commutant. An operator living on
the range of `e` that commutes with the compressions `e x' e` of the commutant is of the form
`a e` with `a` in `N`: the commutant of the reduced algebra `e N' e` lies in the induced algebra
`N e` (Dixmier, *Les algèbres d'opérateurs dans l'espace hilbertien*, I.2.1).

* `VonNeumannAlgebra.IsFactorB.topologicalClosure_span_commutant_apply_eq_top`: the vectors
  `x' (e η)`, with `x'` in the commutant of the factor `N`, span a dense subspace;
* `VonNeumannAlgebra.IsFactorB.exists_mem_mul_eq_of_commute_compression`: an operator `w` with
  `e w = w = w e` commuting with all `e x' e` is `a e` for some `a` in `N`.

The proof writes `w` as a combination of four operators `u` with `u* u = e`; for such `u` the
assignment `x' (e η) ↦ x' (u η)` preserves inner products of finite sums, so it extends to a
bounded operator, which commutes with the commutant of `N` and hence lies in `N`.
-/

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a factor `N` and a nonzero operator `e` of its commutant, the vectors `x' (e η)` with
`x'` in the commutant of `N` span a dense subspace. -/
theorem IsFactorB.topologicalClosure_span_commutant_apply_eq_top {N : VonNeumannAlgebra H}
    (hN : N.IsFactorB) {e : H →L[ℂ] H} (heN : e ∈ N.commutant) (he0 : e ≠ 0) :
    (Submodule.span ℂ {x : H | ∃ x' ∈ N.commutant, ∃ η, x = x' (e η)}).topologicalClosure = ⊤ := by
  set D₀ := Submodule.span ℂ {x : H | ∃ x' ∈ N.commutant, ∃ η, x = x' (e η)} with hD₀
  set D := D₀.topologicalClosure with hD
  have hDc : IsClosed (D : Set H) := D₀.isClosed_topologicalClosure
  have : CompleteSpace D := hDc.completeSpace_coe
  set P := D.starProjection with hP
  have hPproj : IsStarProjection P := isStarProjection_starProjection
  -- an operator mapping the generators into their span leaves `D` invariant
  have hinv : ∀ y : H →L[ℂ] H, (∀ x' ∈ N.commutant, ∀ η, y (x' (e η)) ∈ D₀) →
      ∀ x ∈ D, y x ∈ D := by
    intro y hy x hx
    have h1 : ∀ x ∈ D₀, y x ∈ D₀ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x', hx', η, rfl⟩ := hx
        exact hy x' hx' η
      | zero => simp
      | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    have h2 : Set.MapsTo y (D₀ : Set H) (D₀ : Set H) := fun x hx => h1 x hx
    have h3 := h2.closure y.continuous
    rw [hD, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact h3 (by rwa [hD, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx)
  have hmem : ∀ (S : VonNeumannAlgebra H),
      (∀ y ∈ S.commutant, ∀ x' ∈ N.commutant, ∀ η, y (x' (e η)) ∈ D₀) → P ∈ S := by
    intro S hS
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hPproj S]
    intro y hy
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    rw [Submodule.mem_comap]
    rw [hP, Submodule.range_starProjection] at hx ⊢
    exact hinv y (hS y hy) x hx
  have hPN : P ∈ N := hmem N fun y hy x' hx' η =>
    Submodule.subset_span ⟨y * x', mul_mem hy hx', η, rfl⟩
  have hPN' : P ∈ N.commutant := by
    refine hmem N.commutant fun y hy x' hx' η => ?_
    rw [commutant_commutant] at hy
    refine Submodule.subset_span ⟨x', hx', y η, ?_⟩
    have h1 : y * x' = x' * y := mem_commutant_iff.mp hx' y hy
    have h2 : y * e = e * y := mem_commutant_iff.mp heN y hy
    calc y (x' (e η)) = (y * x' * e) η := rfl
      _ = (x' * (e * y)) η := by rw [h1, mul_assoc, h2]
      _ = x' (e (y η)) := rfl
  obtain ⟨c, hc⟩ := hN P hPN hPN'
  obtain ⟨η, hη⟩ : ∃ η, e η ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (ContinuousLinearMap.ext fun η => by simpa using h η)
  have heD : e η ∈ D :=
    D₀.le_topologicalClosure (Submodule.subset_span ⟨1, one_mem _, η, rfl⟩)
  have hc1 : c = 1 := by
    have h := Submodule.starProjection_eq_self_iff.mpr heD
    rw [← hP, hc] at h
    have h' : (c - 1) • e η = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      simpa using h
    rcases smul_eq_zero.mp h' with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hη
  rw [eq_top_iff]
  intro x _
  have hx : P x = x := by rw [hc, hc1, one_smul]; rfl
  rw [← hx, hP]
  exact Submodule.starProjection_apply_mem _ _

/-- The linear map `f ↦ ∑ x', x' (w (f x'))` on the finitely supported families of vectors indexed
by the commutant of `N`. -/
private noncomputable def commutantSum (N : VonNeumannAlgebra H) (w : H →L[ℂ] H) :
    (N.commutant →₀ H) →ₗ[ℂ] H :=
  Finsupp.lsum ℂ fun x' : N.commutant => ((x' : H →L[ℂ] H) * w : H →L[ℂ] H).toLinearMap

/-- The value of `commutantSum N w` at a family with a single nonzero entry. -/
private theorem commutantSum_single (N : VonNeumannAlgebra H) (w : H →L[ℂ] H) (x' : N.commutant)
    (η : H) : commutantSum N w (Finsupp.single x' η) = (x' : H →L[ℂ] H) (w η) := by
  simp [commutantSum]

/-- If `u* u = e` and `u` commutes with the compressions `e x' e`, the sums `∑ x' (u η)` have the
same inner products as the sums `∑ x' (e η)`. -/
private theorem inner_commutantSum {N : VonNeumannAlgebra H} {e u : H →L[ℂ] H}
    (he : IsStarProjection e) (heu : e * u = u) (huu : star u * u = e)
    (hcomm : ∀ x' ∈ N.commutant, u * (e * x' * e) = e * x' * e * u) (f g : N.commutant →₀ H) :
    ⟪commutantSum N u f, commutantSum N u g⟫_ℂ = ⟪commutantSum N e f, commutantSum N e g⟫_ℂ := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | single x' η =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | single y' ζ =>
      rw [commutantSum_single, commutantSum_single, commutantSum_single, commutantSum_single]
      have hinner : ∀ a b : H →L[ℂ] H, ⟪a η, b ζ⟫_ℂ = ⟪η, (star a * b) ζ⟫_ℂ := fun a b => by
        rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
          ContinuousLinearMap.adjoint_inner_right]
      have hz : star (x' : H →L[ℂ] H) * y' ∈ N.commutant := mul_mem (star_mem x'.2) y'.2
      have hes : star e = e := he.isSelfAdjoint.star_eq
      have hus : star u * e = star u := by
        have h := congrArg star heu
        rwa [star_mul, hes] at h
      have key : star ((x' : H →L[ℂ] H) * u) * ((y' : H →L[ℂ] H) * u) =
          star ((x' : H →L[ℂ] H) * e) * ((y' : H →L[ℂ] H) * e) := by
        calc star ((x' : H →L[ℂ] H) * u) * ((y' : H →L[ℂ] H) * u)
            = star u * e * (star (x' : H →L[ℂ] H) * y') * (e * u) := by
              rw [hus, heu, star_mul]; simp only [mul_assoc]
          _ = star u * (e * (star (x' : H →L[ℂ] H) * y') * e * u) := by simp only [mul_assoc]
          _ = star u * u * (e * (star (x' : H →L[ℂ] H) * y') * e) := by
              rw [← hcomm _ hz, ← mul_assoc]
          _ = star ((x' : H →L[ℂ] H) * e) * ((y' : H →L[ℂ] H) * e) := by
              rw [huu, star_mul, hes]
              simp only [← mul_assoc, he.isIdempotentElem.eq]
      change ⟪((x' : H →L[ℂ] H) * u) η, ((y' : H →L[ℂ] H) * u) ζ⟫_ℂ =
        ⟪((x' : H →L[ℂ] H) * e) η, ((y' : H →L[ℂ] H) * e) ζ⟫_ℂ
      rw [hinner, hinner, key]

/-- The case of an operator `u` with `u* u = e` in the reduction lemma. -/
private theorem exists_mem_mul_eq_of_star_mul_self {N : VonNeumannAlgebra H} {e u : H →L[ℂ] H}
    (hdense : (Submodule.span ℂ
      {x : H | ∃ x' ∈ N.commutant, ∃ η, x = x' (e η)}).topologicalClosure = ⊤)
    (he : IsStarProjection e) (heu : e * u = u) (huu : star u * u = e)
    (hcomm : ∀ x' ∈ N.commutant, u * (e * x' * e) = e * x' * e * u) :
    ∃ a ∈ N, a * e = u := by
  have hnorm : ∀ f, ‖commutantSum N u f‖ = ‖commutantSum N e f‖ := by
    intro f
    have h : ‖commutantSum N u f‖ ^ 2 = ‖commutantSum N e f‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        inner_commutantSum he heu huu hcomm]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hd : DenseRange (commutantSum N e) := by
    rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top,
      eq_top_iff, ← hdense]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨x', hx', η, rfl⟩
    exact ⟨Finsupp.single ⟨x', hx'⟩ η, commutantSum_single N e _ η⟩
  have hb : ∃ C, ∀ f, ‖commutantSum N u f‖ ≤ C * ‖commutantSum N e f‖ :=
    ⟨1, fun f => by rw [one_mul, hnorm]⟩
  set a := (commutantSum N u).extendOfNorm (commutantSum N e) with ha
  have hext : ∀ f, a (commutantSum N e f) = commutantSum N u f :=
    LinearMap.extendOfNorm_eq hd hb
  refine ⟨a, ?_, ?_⟩
  · rw [← N.commutant_commutant, mem_commutant_iff]
    intro y' hy'
    have hy : ∀ f, a (y' (commutantSum N e f)) = y' (commutantSum N u f) := by
      intro f
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | single x' η =>
        have h := hext (Finsupp.single ⟨y' * x', mul_mem hy' x'.2⟩ η)
        rw [commutantSum_single, commutantSum_single] at h
        rw [commutantSum_single, commutantSum_single]
        exact h
    refine ContinuousLinearMap.coeFn_injective (Continuous.ext_on hd
      (y' * a).continuous (a * y').continuous ?_)
    rintro _ ⟨f, rfl⟩
    change y' (a (commutantSum N e f)) = a (y' (commutantSum N e f))
    rw [hext, hy]
  · ext η
    have h := hext (Finsupp.single 1 η)
    rw [commutantSum_single, commutantSum_single] at h
    simpa using h

/-- The operators `w` with `e w = w = w e` that commute with the compressions `e x' e` of the
commutant of `N`, as a subspace of the bounded operators. -/
private def compressionCentralizer (N : VonNeumannAlgebra H) (e : H →L[ℂ] H) :
    Submodule ℂ (H →L[ℂ] H) where
  carrier := {w | e * w = w ∧ w * e = w ∧ ∀ x' ∈ N.commutant, w * (e * x' * e) = e * x' * e * w}
  add_mem' := by
    rintro a b ⟨ha₁, ha₂, ha₃⟩ ⟨hb₁, hb₂, hb₃⟩
    refine ⟨by rw [mul_add, ha₁, hb₁], by rw [add_mul, ha₂, hb₂], fun x' hx' => ?_⟩
    rw [add_mul, mul_add, ha₃ x' hx', hb₃ x' hx']
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨ha₁, ha₂, ha₃⟩
    refine ⟨by rw [mul_smul_comm, ha₁], by rw [smul_mul_assoc, ha₂], fun x' hx' => ?_⟩
    rw [smul_mul_assoc, mul_smul_comm, ha₃ x' hx']

/-- Membership in `compressionCentralizer N e`, spelled out. -/
private theorem mem_compressionCentralizer {N : VonNeumannAlgebra H} {e w : H →L[ℂ] H} :
    w ∈ compressionCentralizer N e ↔
      e * w = w ∧ w * e = w ∧ ∀ x' ∈ N.commutant, w * (e * x' * e) = e * x' * e * w :=
  Iff.rfl

/-- For a projection `e`, the subspace `compressionCentralizer N e` is closed under adjoints. -/
private theorem star_mem_compressionCentralizer {N : VonNeumannAlgebra H} {e w : H →L[ℂ] H}
    (he : IsStarProjection e) (hw : w ∈ compressionCentralizer N e) :
    star w ∈ compressionCentralizer N e := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  have hes : star e = e := he.isSelfAdjoint.star_eq
  refine ⟨?_, ?_, fun x' hx' => ?_⟩
  · have h := congrArg star h₂
    rwa [star_mul, hes] at h
  · have h := congrArg star h₁
    rwa [star_mul, hes] at h
  · have h := congrArg star (h₃ (star x') (star_mem hx'))
    simp only [star_mul, star_star, hes] at h
    simpa only [mul_assoc] using h.symm

/-- The case of a self-adjoint contraction `w` in the reduction lemma: `w` is the half sum of
`w + i s` and `w - i s` with `s` the square root of `e - w²`. -/
private theorem exists_mem_mul_eq_of_norm_le_one {N : VonNeumannAlgebra H} {e w : H →L[ℂ] H}
    (hdense : (Submodule.span ℂ
      {x : H | ∃ x' ∈ N.commutant, ∃ η, x = x' (e η)}).topologicalClosure = ⊤)
    (he : IsStarProjection e) (hw : w ∈ compressionCentralizer N e) (hws : star w = w)
    (hw1 : ‖w‖ ≤ 1) : ∃ a ∈ N, a * e = w := by
  obtain ⟨hew, hwe, hcomm⟩ := mem_compressionCentralizer.mp hw
  have hes : star e = e := he.isSelfAdjoint.star_eq
  have hee : e * e = e := he.isIdempotentElem.eq
  have hpos : 0 ≤ e - w * w := by
    have h1 : star w * w ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg w)).mp (by
        rw [CStarRing.norm_star_mul_self]
        exact mul_le_one₀ hw1 (norm_nonneg _) hw1)
    have h2 := star_left_conjugate_nonneg (sub_nonneg.mpr h1) e
    have h3 : star e * (1 - star w * w) * e = e - w * w := by
      rw [hes, hws, mul_sub, sub_mul, mul_one, hee, ← mul_assoc, hew, mul_assoc, hwe]
    rwa [h3] at h2
  set s := CFC.sqrt (e - w * w) with hs
  have hss : s * s = e - w * w := CFC.sqrt_mul_sqrt_self _ hpos
  have hsstar : star s = s := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hscomm : ∀ b : H →L[ℂ] H, (e - w * w) * b = b * (e - w * w) → s * b = b * s :=
    fun b hb => (Commute.cfcₙ_nnreal (show Commute (e - w * w) b from hb) NNReal.sqrt).eq
  have hse : s * e = s := by
    have h : star (s * (1 - e)) * (s * (1 - e)) = 0 := by
      calc star (s * (1 - e)) * (s * (1 - e)) = (1 - e) * (s * s) * (1 - e) := by
            rw [star_mul, star_sub, star_one, hes, hsstar]; simp only [mul_assoc]
        _ = 0 := by
            have h0 : (1 - e) * (e - w * w) = 0 := by
              rw [sub_mul, one_mul, mul_sub, hee, ← mul_assoc, hew, sub_self]
            rw [hss, h0, zero_mul]
    have h' := (CStarRing.star_mul_self_eq_zero_iff _).mp h
    rw [mul_sub, mul_one, sub_eq_zero] at h'
    exact h'.symm
  have hes' : e * s = s := by
    have h := congrArg star hse
    rwa [star_mul, hes, hsstar] at h
  have hsw : s * w = w * s := hscomm w (by
    rw [sub_mul, mul_sub, hew, hwe, mul_assoc])
  have hsmem : s ∈ compressionCentralizer N e := by
    refine ⟨hes', hse, fun x' hx' => hscomm _ ?_⟩
    have h := hcomm x' hx'
    calc (e - w * w) * (e * x' * e) = e * x' * e - w * (w * (e * x' * e)) := by
          rw [sub_mul, mul_assoc w w, ← mul_assoc e (e * x') e, ← mul_assoc e e x', hee]
      _ = e * x' * e - e * x' * e * w * w := by rw [h, ← mul_assoc, h]
      _ = e * x' * e * (e - w * w) := by
          rw [mul_sub, mul_assoc (e * x') e e, hee, mul_assoc (e * x' * e) w w]
  have key : ∀ u : H →L[ℂ] H, u ∈ compressionCentralizer N e → star u * u = e →
      ∃ a ∈ N, a * e = u := fun u hu huu =>
    exists_mem_mul_eq_of_star_mul_self hdense he hu.1 huu hu.2.2
  obtain ⟨a₁, ha₁, h₁⟩ := key (w + Complex.I • s)
    (add_mem hw (Submodule.smul_mem _ _ hsmem)) (by
      rw [star_add, star_smul, hws, hsstar, Complex.star_def, Complex.conj_I, add_mul, mul_add,
        mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul,
        hsw, hss]
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
      abel)
  obtain ⟨a₂, ha₂, h₂⟩ := key (w - Complex.I • s)
    (sub_mem hw (Submodule.smul_mem _ _ hsmem)) (by
      rw [star_sub, star_smul, hws, hsstar, Complex.star_def, Complex.conj_I, sub_mul, mul_sub,
        mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_smul,
        hsw, hss]
      simp only [neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
      abel)
  refine ⟨(1 / 2 : ℂ) • (a₁ + a₂), N.smul_mem _ (add_mem ha₁ ha₂), ?_⟩
  rw [smul_mul_assoc, add_mul, h₁, h₂, add_add_sub_cancel, ← two_smul ℂ w, smul_smul]
  norm_num

/-- The case of a self-adjoint `w` in the reduction lemma. -/
private theorem exists_mem_mul_eq_of_star_eq {N : VonNeumannAlgebra H} {e w : H →L[ℂ] H}
    (hdense : (Submodule.span ℂ
      {x : H | ∃ x' ∈ N.commutant, ∃ η, x = x' (e η)}).topologicalClosure = ⊤)
    (he : IsStarProjection e) (hw : w ∈ compressionCentralizer N e) (hws : star w = w) :
    ∃ a ∈ N, a * e = w := by
  have hc : 0 < ‖w‖ + 1 := by positivity
  obtain ⟨a, ha, h⟩ := exists_mem_mul_eq_of_norm_le_one hdense he
    (w := (((‖w‖ + 1)⁻¹ : ℝ) : ℂ) • w) (Submodule.smul_mem _ _ hw)
    (by rw [star_smul, hws, Complex.star_def, Complex.conj_ofReal])
    (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
        inv_mul_le_iff₀ hc]
      linarith)
  refine ⟨((‖w‖ + 1 : ℝ) : ℂ) • a, N.smul_mem _ ha, ?_⟩
  rw [smul_mul_assoc, h, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne',
    Complex.ofReal_one, one_smul]

/-- **Reduction by a projection of the commutant.** Let `N` be a factor on `H` and `e` a nonzero
projection of its commutant. An operator `w` with `e w = w = w e` that commutes with all the
compressions `e x' e`, `x'` in the commutant of `N`, is of the form `a e` with `a` in `N`. -/
theorem IsFactorB.exists_mem_mul_eq_of_commute_compression {N : VonNeumannAlgebra H}
    (hN : N.IsFactorB) {e w : H →L[ℂ] H} (he : IsStarProjection e) (heN : e ∈ N.commutant)
    (he0 : e ≠ 0) (hew : e * w = w) (hwe : w * e = w)
    (hcomm : ∀ x' ∈ N.commutant, w * (e * x' * e) = e * x' * e * w) :
    ∃ a ∈ N, a * e = w := by
  have hdense := hN.topologicalClosure_span_commutant_apply_eq_top heN he0
  have hw : w ∈ compressionCentralizer N e := ⟨hew, hwe, hcomm⟩
  have hws := star_mem_compressionCentralizer he hw
  obtain ⟨a₁, ha₁, h₁⟩ := exists_mem_mul_eq_of_star_eq hdense he (add_mem hw hws)
    (by rw [star_add, star_star, add_comm])
  obtain ⟨a₂, ha₂, h₂⟩ := exists_mem_mul_eq_of_star_eq hdense he
    (Submodule.smul_mem _ Complex.I (sub_mem hw hws))
    (by rw [star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I, neg_smul,
      ← smul_neg, neg_sub])
  refine ⟨(1 / 2 : ℂ) • (a₁ - Complex.I • a₂),
    N.smul_mem _ (sub_mem ha₁ (N.smul_mem _ ha₂)), ?_⟩
  rw [smul_mul_assoc, sub_mul, smul_mul_assoc, h₁, h₂, smul_smul, Complex.I_mul_I, neg_one_smul,
    sub_neg_eq_add, add_add_sub_cancel, ← two_smul ℂ w, smul_smul]
  norm_num

end VonNeumannAlgebra
