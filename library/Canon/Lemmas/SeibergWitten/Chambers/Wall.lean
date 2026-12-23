/-
The wall and the two chambers of a three-manifold with first Betti number one.
-/
import Canon.Lemmas.Manifold.Integral.FrameVolumeIntegrable
import Canon.Lemmas.SeibergWitten.Chambers.HarmonicLine
import Canon.Lemmas.SeibergWitten.HalfTurnWallClass
import Canon.Lemmas.SeibergWitten.Invariance.WallPath
import Canon.SeibergWitten.Invariant
import Canon.SeibergWitten.SmallPerturbation

/-!
# The wall and the chambers when the first Betti number is one

The harmonic one-forms are then a line, spanned by the harmonic part `h` of the angular form of a
map to the circle whose class is positive on the class `t` of infinite order.  The wall is the
affine hyperplane of the closed forms `η` on which the pairing of `area - η` with `h` vanishes,
and the positive chamber of `t` is the half-space in which the pairing is negative.

## Main results

* `SeibergWitten.Chambers.mem_restrictedPerturbations_iff`: the wall.
* `SeibergWitten.Chambers.sameComponent_iff`: the two half-spaces.
* `SeibergWitten.Chambers.mem_positiveChamber_iff`: the positive chamber.
* `SeibergWitten.Chambers.exists_perturbationPath_of_mem_positiveChamber`: paths in it.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FrameHodge Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {u : (x : M) → TangentSpace I x} {k : ℕ}

/-- A class of infinite order has the data of the line of harmonic forms: a spanning harmonic
form which is, up to an exact form, the angular form of a map of class positive on it. -/
structure ChamberLine (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) where
  /-- The harmonic form. -/
  form : M → Fin 3 → ℝ
  /-- The map to the circle. -/
  map : M → ℂ
  /-- Its class. -/
  cls : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ
  harmonic : form ∈ harmonicForms he
  ne_zero : form ≠ 0
  spans : ∀ b ∈ harmonicForms he, ∃ c : ℝ, b = c • form
  contMDiff_map : ContMDiff I 𝓘(ℝ, ℂ) ∞ map
  isWindingHom : IsWindingHom map cls
  cls_pos : 0 < cls t
  angular : ∀ (G : M → ℂ) (β : (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) →+ ℤ),
    ContMDiff I 𝓘(ℝ, ℂ) ∞ G → IsWindingHom G β →
      ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧ ∀ x i,
        angularForm I G x (fun _ => e i x) = (β t : ℝ) / cls t * form x i + frameDeriv e i g x

/-- The line exists. -/
theorem nonempty_chamberLine [ConnectedSpace M]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hb : bettiNumber 1 M = 1)
    {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)} (ht : ¬ IsOfFinAddOrder t) :
    Nonempty (ChamberLine he t) := by
  obtain ⟨h, F, α, -, hh, hne, hsp, hF, hw, hpos, -, -, hang⟩ := exists_harmonicLine he hb ht
  exact ⟨⟨h, F, α, hh, hne, hsp, hF, hw, hpos, hang⟩⟩

namespace Chambers

variable {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

omit [BoundarylessManifold I M] [T2Space M] in
/-- The pairing of two forms read in the frame is integrable. -/
theorem integrable_sum_mul_harmonic {κ : M → Fin 3 → ℝ} {h : M → Fin 3 → ℝ}
    (hκ : MemLp κ 2 (frameVolume e)) (hh : h ∈ harmonicForms he) :
    Integrable (fun x => ∑ i, κ x i * h x i) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 hκ i).integrable_mul
    (((continuous_apply i).comp (contMDiff_and_signature_eq_zero hh).1.continuous
      ).memLp_of_hasCompactSupport (p := 2) (HasCompactSupport.of_compactSpace _))

omit [T2Space M] [CompactSpace M] in
/-- The components of a closed two-form are square integrable. -/
theorem memLp_apply_frame {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) :
    MemLp (fun x i => η x ![e (i + 1) x, e (i + 2) x]) 2 (frameVolume e) :=
  memLp_pi_iff.2 fun _ => (hη.1 _ _).memLp

omit [T2Space M] in
/-- The square norm of a harmonic form which is not zero is positive. -/
theorem integral_sum_sq_pos (L : ChamberLine he t) :
    0 < ∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hs := (contMDiff_and_signature_eq_zero L.harmonic).1
  refine lt_of_le_of_ne (integral_nonneg fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    fun h0 => L.ne_zero ?_
  have hz := eq_zero_of_integral_inner_self he (d := fun x => imQCLM (L.form x))
    (contMDiff_imQCLM hs).continuous (by
      rw [h0]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show inner ℝ (imQCLM (L.form x)) (imQCLM (L.form x)) = _
      simp only [inner_eq_coord, reCoord_imQCLM, imCoord_imQCLM, mul_zero, zero_add])
  exact funext fun x => funext fun i => by simpa using congrArg (imCoord i) (hz x)

/-- The form with components a harmonic form is closed. -/
theorem frameTwoForm_mem_closedTwoForms {h : M → Fin 3 → ℝ} (hh : h ∈ harmonicForms he) (k : ℕ) :
    frameTwoForm he h ∈ closedTwoForms he k := by
  have hs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => h x i :=
    contMDiff_pi_space.1 (contMDiff_and_signature_eq_zero hh).1
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm he
    (fun m => memFrameL2Sobolev_of_contMDiff he k (hs m)) i l, fun g hg _ => ?_⟩
  simp only [frameTwoForm_apply_succ]
  refine integral_sum_frameDeriv_mul_eq_zero he hg (κ := fun i x => h x i) hs fun x => ?_
  have hx := ((mem_harmonicForms he).1 hh).2.2 x
  rwa [codifferential, neg_eq_zero] at hx

omit [T2Space M] in
/-- The wall coordinate splits off the pairing with the perturbation. -/
theorem wallCoord_eq_sub (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : η ∈ closedTwoForms he k)
    {h : M → Fin 3 → ℝ} (hh : h ∈ harmonicForms he) :
    wallCoord he u η h =
      ∫ x, ∑ i, areaComponent e (direction he u) (i + 1) (i + 2) x * h x i ∂frameVolume e -
        ∫ x, ∑ i, η x ![e (i + 1) x, e (i + 2) x] * h x i ∂frameVolume e := by
  have hA : MemLp (fun x (i : Fin 3) => areaComponent e (direction he u) (i + 1) (i + 2) x) 2
      (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    exact memLp_pi_iff.2 fun i =>
      (contMDiff_areaComponent he (contMDiff_direction he u hu hu0) _ _).continuous
        |>.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wallCoord, ← integral_sub (integrable_sum_mul_harmonic hA hh)
    (integrable_sum_mul_harmonic (memLp_apply_frame hη) hh)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [wallForm, sub_mul, Finset.sum_sub_distrib])

variable (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
  (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) (L : ChamberLine he t)

include hu hu0

omit [T2Space M] in
/-- The wall coordinate of an affine combination. -/
theorem wallCoord_combination {η η' ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) (hη' : η' ∈ closedTwoForms he k)
    (hζ : ζ ∈ closedTwoForms he k) {a b c : ℝ} (hab : a + b = 1) :
    wallCoord he u (a • η + b • η' + c • ζ) L.form =
      a * wallCoord he u η L.form + b * wallCoord he u η' L.form -
        c * ∫ x, ∑ i, ζ x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e := by
  have h12 := smul_add_smul_mem_closedTwoForms a b hη hη'
  have h123 : a • η + b • η' + c • ζ ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 1 c h12 hζ
  rw [wallCoord_eq_sub hu hu0 h123 L.harmonic, wallCoord_eq_sub hu hu0 hη L.harmonic,
    wallCoord_eq_sub hu hu0 hη' L.harmonic]
  have i1 := (integrable_sum_mul_harmonic (memLp_apply_frame hη) L.harmonic).const_mul a
  have i2 := (integrable_sum_mul_harmonic (memLp_apply_frame hη') L.harmonic).const_mul b
  have i3 := (integrable_sum_mul_harmonic (memLp_apply_frame hζ) L.harmonic).const_mul c
  have hfun : (fun x => ∑ i, (a • η + b • η' + c • ζ) x ![e (i + 1) x, e (i + 2) x] * L.form x i)
      = fun x => a * ∑ i, η x ![e (i + 1) x, e (i + 2) x] * L.form x i +
        b * ∑ i, η' x ![e (i + 1) x, e (i + 2) x] * L.form x i +
          c * ∑ i, ζ x ![e (i + 1) x, e (i + 2) x] * L.form x i := by
    funext x
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have i12 : Integrable (fun x => a * ∑ i, η x ![e (i + 1) x, e (i + 2) x] * L.form x i +
      b * ∑ i, η' x ![e (i + 1) x, e (i + 2) x] * L.form x i) (frameVolume e) := i1.add i2
  rw [hfun, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul]
  obtain rfl : b = 1 - a := by linarith
  ring

/-- **The wall is a hyperplane.** -/
theorem mem_restrictedPerturbations_iff {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms he k) :
    η ∈ restrictedPerturbations he u k ↔ wallCoord he u η L.form ≠ 0 := by
  refine (and_iff_right hη).trans (not_congr ((exists_reducible_iff_wallCoord he hu hu0 hη).trans
    ⟨fun hall => hall _ L.harmonic, fun h0 b hb => ?_⟩))
  obtain ⟨c, rfl⟩ := L.spans b hb
  have hfun : (fun x => ∑ i, wallForm he u η x i * (c • L.form) x i) =
      fun x => c * ∑ i, wallForm he u η x i * L.form x i := by
    funext x
    simp only [Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  rw [wallCoord, hfun, integral_const_mul]
  exact mul_eq_zero_of_right _ h0

/-- **The two half-spaces.** -/
theorem sameComponent_iff (η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    chamber.SameComponent he u k η η' ↔ η ∈ closedTwoForms he k ∧ η' ∈ closedTwoForms he k ∧
      0 < wallCoord he u η L.form * wallCoord he u η' L.form := by
  have h := sameComponent_iff_of_wall_eq_affine (he := he) (u := u) (k := k) (η := η) (η' := η')
    (fun ξ => wallCoord he u ξ L.form) 0 (fun b c hb hc s => by
      have h1 := wallCoord_combination hu hu0 L hb hc hc (a := 1 - s) (b := s) (c := 0) (by ring)
      simpa using h1) fun b hb => mem_restrictedPerturbations_iff hu hu0 L hb
  simpa using h

omit hu hu0 in
/-- The pairing of a closed form dual to `r t` with the harmonic form. -/
theorem integral_form_mul_of_isPeriodDual (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {μ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hμ : μ ∈ closedTwoForms he k) {r : ℝ}
    (hd : IsPeriodDual I o μ r t) :
    ∫ x, ∑ i, μ x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e = r * L.cls t := by
  obtain ⟨g, hg, hge⟩ := L.angular _ _ L.contMDiff_map L.isWindingHom
  have hne : (L.cls t : ℝ) ≠ 0 := by exact_mod_cast L.cls_pos.ne'
  obtain ⟨i2, h2⟩ := hμ.2 g hg (HasCompactSupport.of_compactSpace _)
  have i1 := integrable_sum_mul_harmonic (memLp_apply_frame hμ) L.harmonic
  have hfun : (fun x => ∑ i, angularForm I L.map x (fun _ => e i x) *
      μ x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      ∑ i, μ x ![e (i + 1) x, e (i + 2) x] * L.form x i +
        ∑ i, frameDeriv e i g x * μ x ![e (i + 1) x, e (i + 2) x] := by
    funext x
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hge x i, div_self hne]
    ring
  have h := hd.2.2.2 L.map L.cls L.contMDiff_map L.isWindingHom.2.1 L.isWindingHom
  rw [integral_wedgeOne_eq_integral_frameVolume I o he ho _ _ (by rw [hfun]; exact i1.add i2),
    hfun, integral_add i1 i2, h2, add_zero] at h
  exact h

omit hu hu0 in
/-- The form with the components of the harmonic form is dual to a positive multiple of `t`. -/
theorem isPeriodDual_frameTwoForm (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    IsPeriodDual I o (frameTwoForm he L.form)
      ((∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e) / L.cls t) t := by
  refine ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin.symm, fun G β hG _ hβ => ?_⟩
  obtain ⟨g, hg, hge⟩ := L.angular G β hG hβ
  have hμ := frameTwoForm_mem_closedTwoForms L.harmonic 0
  obtain ⟨i2, h2⟩ := hμ.2 g hg (HasCompactSupport.of_compactSpace _)
  simp only [frameTwoForm_apply_succ] at i2 h2
  have hs := (contMDiff_and_signature_eq_zero L.harmonic).1
  have i1 := (integrable_sum_mul_harmonic (κ := L.form) (by
    have := isLocallyFiniteMeasure_frameVolume he
    exact hs.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    L.harmonic).const_mul ((β t : ℝ) / L.cls t)
  have hfun : (fun x => ∑ i, angularForm I G x (fun _ => e i x) *
      frameTwoForm he L.form x ![e (i + 1) x, e (i + 2) x]) = fun x =>
      (β t : ℝ) / L.cls t * ∑ i, L.form x i * L.form x i +
        ∑ i, frameDeriv e i g x * L.form x i := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hge x i, frameTwoForm_apply_succ]
    ring
  rw [integral_wedgeOne_eq_integral_frameVolume I o he ho _ _ (by rw [hfun]; exact i1.add i2),
    hfun, integral_add i1 i2, h2, add_zero, integral_const_mul]
  ring

/-- **The positive chamber is a half-space.** -/
theorem mem_positiveChamber_iff (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} :
    η ∈ IsChamberInvariant.positiveChamber o he u k t ↔
      η ∈ closedTwoForms he k ∧ wallCoord he u η L.form < 0 := by
  have hN := integral_sum_sq_pos L
  have hα : (0 : ℝ) < L.cls t := by exact_mod_cast L.cls_pos
  constructor
  · rintro ⟨μ, η₀, r, hr, hμ, hd, hη₀, hwall, -, hη, hiff⟩
    have hs := (sameComponent_iff hu hu0 L _ _).1 (hiff.2 rfl)
    have h0 : wallCoord he u η₀ L.form = 0 :=
      not_not.1 ((not_congr (mem_restrictedPerturbations_iff hu hu0 L hη₀)).1 hwall)
    have hval : wallCoord he u (η₀ + μ) L.form = -(r * L.cls t) := by
      have h1 := wallCoord_combination hu hu0 L hη₀ hη₀ hμ (a := 1) (b := 0) (c := 1) (by ring)
      rw [one_smul, zero_smul, add_zero, one_smul, h0,
        integral_form_mul_of_isPeriodDual L o ho hμ hd] at h1
      linarith [h1]
    refine ⟨hη.1, ?_⟩
    have h2 := hs.2.2
    rw [hval] at h2
    nlinarith [mul_pos hr hα]
  · rintro ⟨hη, hneg⟩
    set A := frameTwoForm he (fun x i => areaComponent e (direction he u) (i + 1) (i + 2) x)
    have hA : A ∈ closedTwoForms he k := frameTwoForm_areaComponent_mem_closedTwoForms he hu hu0 k
    have hμ := frameTwoForm_mem_closedTwoForms L.harmonic k
    have h0 : wallCoord he u A L.form = 0 := by
      simp [wallCoord, wallForm, A, frameTwoForm_apply_succ]
    have hval : wallCoord he u (A + frameTwoForm he L.form) L.form =
        -∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e := by
      have h1 := wallCoord_combination hu hu0 L hA hA hμ (a := 1) (b := 0) (c := 1) (by ring)
      simp only [one_smul, zero_smul, add_zero, h0, frameTwoForm_apply_succ] at h1
      linarith [h1]
    have hAμ : A + frameTwoForm he L.form ∈ closedTwoForms he k := by
      simpa using smul_add_smul_mem_closedTwoForms 1 1 hA hμ
    refine ⟨frameTwoForm he L.form, A, _, div_pos hN hα, hμ,
      isPeriodDual_frameTwoForm L o ho, hA, ?_, ?_, ?_, iff_of_true ?_ rfl⟩
    · rw [mem_restrictedPerturbations_iff hu hu0 L hA, not_not, h0]
    · rw [mem_restrictedPerturbations_iff hu hu0 L hAμ, hval]
      exact neg_ne_zero.2 hN.ne'
    · exact (mem_restrictedPerturbations_iff hu hu0 L hη).2 hneg.ne
    · refine (sameComponent_iff hu hu0 L _ _).2 ⟨hAμ, hη, ?_⟩
      rw [hval]
      exact mul_pos_of_neg_of_neg (by linarith) hneg

/-- **A path in the positive chamber.** -/
theorem exists_perturbationPath_of_wallCoord_mul_pos
    {η₀ η₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (h₀ : η₀ ∈ closedTwoForms he k)
    (h₁ : η₁ ∈ closedTwoForms he k)
    (hpos : 0 < wallCoord he u η₀ L.form * wallCoord he u η₁ L.form) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, ζ ∈ closedTwoForms he k ∧
      ∀ s : ℝ, (1 - s) • η₀ + s • η₁ + (s * (1 - s)) • ζ ∈ restrictedPerturbations he u k := by
  set a := wallCoord he u η₀ L.form
  set b := wallCoord he u η₁ L.form
  set N := ∫ x, ∑ i, L.form x i * L.form x i ∂frameVolume e
  have hN : 0 < N := integral_sum_sq_pos L
  set ζ := frameTwoForm he (((a + b) / N) • L.form)
  have hζ : ζ ∈ closedTwoForms he k :=
    frameTwoForm_mem_closedTwoForms (Submodule.smul_mem _ _ L.harmonic) k
  have hζN : ∫ x, ∑ i, ζ x ![e (i + 1) x, e (i + 2) x] * L.form x i ∂frameVolume e = a + b := by
    have hfun : (fun x => ∑ i, ζ x ![e (i + 1) x, e (i + 2) x] * L.form x i) =
        fun x => (a + b) / N * ∑ i, L.form x i * L.form x i := by
      funext x
      simp only [ζ, frameTwoForm_apply_succ, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hfun, integral_const_mul, div_mul_cancel₀ _ hN.ne']
  refine ⟨ζ, hζ, fun s => ?_⟩
  have hmem : (1 - s) • η₀ + s • η₁ + (s * (1 - s)) • ζ ∈ closedTwoForms he k := by
    simpa using smul_add_smul_mem_closedTwoForms 1 (s * (1 - s))
      (smul_add_smul_mem_closedTwoForms (1 - s) s h₀ h₁) hζ
  rw [mem_restrictedPerturbations_iff hu hu0 L hmem,
    wallCoord_combination hu hu0 L h₀ h₁ hζ (by ring), hζN]
  have hq : (1 - s) * a + s * b - s * (1 - s) * (a + b) = (1 - s) ^ 2 * a + s ^ 2 * b := by ring
  rw [hq]
  intro h0
  rcases mul_pos_iff.1 hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases eq_or_ne s 0 with rfl | hs
    · norm_num at h0
      linarith
    · nlinarith [mul_nonneg (sq_nonneg (1 - s)) ha.le, mul_pos (sq_pos_of_ne_zero hs) hb]
  · rcases eq_or_ne s 0 with rfl | hs
    · norm_num at h0
      linarith
    · nlinarith [mul_nonpos_iff.2 (Or.inl ⟨sq_nonneg (1 - s), ha.le⟩),
        mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hs) hb]

include L in
/-- **A path between two perturbations of the positive chamber.** -/
theorem exists_perturbationPath_of_mem_positiveChamber (o : Manifold.Orientation I M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {η₀ η₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ IsChamberInvariant.positiveChamber o he u k t)
    (h₁ : η₁ ∈ IsChamberInvariant.positiveChamber o he u k t) :
    ∃ ζ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ, ζ ∈ closedTwoForms he k ∧
      ∀ s : ℝ, (1 - s) • η₀ + s • η₁ + (s * (1 - s)) • ζ ∈ restrictedPerturbations he u k := by
  obtain ⟨hc₀, hn₀⟩ := (mem_positiveChamber_iff hu hu0 L o ho).1 h₀
  obtain ⟨hc₁, hn₁⟩ := (mem_positiveChamber_iff hu hu0 L o ho).1 h₁
  exact exists_perturbationPath_of_wallCoord_mul_pos hu hu0 L hc₀ hc₁
    (mul_pos_of_neg_of_neg hn₀ hn₁)

end Chambers

end SeibergWitten
