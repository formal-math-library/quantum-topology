/-
Surgeries on the binding along thin tubes.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeChange
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTheory
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.FibredStructures
import Canon.Lemmas.RefinedNotions.ClosedTwist.TubeLifts
import Canon.Lemmas.RefinedNotions.ClosedTwist.TurnedDual
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinSides
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SharedSurgery
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.HomologySums

/-!
# Surgeries along thin tubes of a binding

The tube of a surgery on a binding can be thinned, and turned about its core with the pages.  The
fibred manifold and its canonical structure stay: the two fibrations are homotopic, and only one
structure with the value of the canonical one on the fibre has a group that is not zero.

## Main results

* `RefinedNotions.ClosedTwist.canonicalClass_dualSurgery`: the canonical structure.
* `RefinedNotions.ClosedTwist.exists_thinSurgery`: the surgery along a thin tube.
-/

noncomputable section

open Set Function FloerAnalysis HeegaardFloer Manifold3 FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality FurtherProofs.MonopoleKnot
open FloerAnalysis.Surgery FloerAnalysis.SpinAdmissible StatementNotions
open scoped Manifold ContDiff Real Topology ComplexConjugate

namespace RefinedNotions.ClosedTwist

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ ρ₁ : X.carrier → ℂ}

/-- **The generator of the plus group** at a vertex of the hat groups. -/
theorem exists_floerVertex_isPlusGenerator {S : BindingSurgery X K ρ} (h : HasCyclicPlusGroup S) :
    ∃ (n : FloerVertex (reversed S.result) .hat S.canonicalClass) (a : n.floerGroup),
      IsPlusGenerator n.path (n.diagram.spinGenerators S.canonicalClass) a ∧ a ≠ 0 :=
  exists_floerVertex (Y := reversed S.result) S.canonicalClass fun D hD hadm =>
    holdsForGenericPath_exists_isPlusGenerator h D hD hadm

/-- **The canonical structure** of a surgery along a thinned tube, turned with the pages, is that of
the surgery along the tube. -/
theorem canonicalClass_dualSurgery (S : BindingSurgery X K ρ) (h : HasCyclicPlusGroup S)
    {E : DualTube X S.result S.tube.1}
    (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1)) {g : ℕ} (hg : 2 ≤ g)
    (hS : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0) {c : Circle}
    (hρ : ∀ x, ρ₁ x = c * ρ x) {T₁ : Knot.Tube K} (E₁ : DualTube X S.result T₁)
    (he : E₁.toBase = E.toBase)
    (hB₁ : IsSupportingOpenBook.IsOpenBook X.orientation K ρ₁)
    (hT₁ : T₁.PreservesOrientation X.orientation) (hπ₁ : IsPageFramed K ρ₁ T₁)
    (hw₁ : X.basepoint ∉ T₁.closedTube) (u : CrossField E₁ ρ₁)
    (h₁ : HasCyclicPlusGroup (dualSurgery E₁ hB₁ hT₁ hπ₁ hw₁ u))
    (hS₁ : Surface.IsOfType ↥{y | dualAngle E₁ ρ₁ y = 1} g 0 0) :
    S.canonicalClass = (dualSurgery E₁ hB₁ hT₁ hπ₁ hw₁ u).canonicalClass := by
  let S₁ := dualSurgery E₁ hB₁ hT₁ hπ₁ hw₁ u
  by_contra hne
  obtain ⟨n, a, -, ha⟩ := exists_floerVertex_isPlusGenerator h
  have hf := S.isExtended.1
  have hf1 : ∀ y, ‖S.fibration y‖ = 1 := fun y => (S.isExtended.2.1 y).1
  have hf₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (dualAngle E₁ ρ₁) := S₁.isExtended.1
  have hf₁1 : ∀ y, ‖dualAngle E₁ ρ₁ y‖ = 1 := fun y => (S₁.isExtended.2.1 y).1
  -- the two fibrations are homotopic
  obtain ⟨v, hv, -, hvq⟩ := exists_continuous_angle_of_eq_one E.tube
    (q := fun y => dualAngle E₁ ρ₁ y * conj (c * S.fibration y))
    (hf₁.continuous.mul (Complex.continuous_conj.comp (continuous_const.mul hf.continuous)))
    (fun y => by simp [hf1, hf₁1, Circle.norm_coe]) fun y hy => by
      have hy' : E.toBase y ∉ S.tube.1.closedTube := mt (E.toBase_mem_closedTube_iff y).1 hy
      have h1 : y ∉ range (E₁.knot 0) := fun h => hy' (DualTube.range_subset_closedTube _
        (he ▸ (E₁.toBase_mem_core_iff y).2 h))
      rw [dualAngle_of_notMem E₁ h1, he, hρ, ← S.isExtended.2.2 _ hy' y (hE y hy'),
        Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, hf1, Circle.norm_coe]
      norm_num
  have hs : FurtherProofs.InstantonKnot.SameClassOn univ S.fibration (dualAngle E₁ ρ₁) := by
    refine ⟨fun y => v y + (c : ℂ).arg, (hv.add continuous_const).continuousOn, fun y _ => ?_⟩
    have h1 : ((c : ℂ) * S.fibration y) * conj (c * S.fibration y) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, hf1, Circle.norm_coe]
      norm_num
    have h2 : Complex.exp ((c : ℂ).arg * Complex.I) = c := by
      simpa [Circle.norm_coe] using Complex.norm_mul_exp_arg_mul_I (c : ℂ)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2, ← hvq]
    linear_combination -dualAngle E₁ ρ₁ y * h1
  have ht := hasChernValue_of_sameClassOn (hasChernValue_canonicalClass S hS) ⟨hf₁, hf₁1⟩ hs
  have h2 : Subsingleton (FloerLimit (reversed S.result) .hat S.canonicalClass) :=
    subsingleton_floerLimit_of_ne_canonicalClass hB₁ h₁ hg hS₁ ht hne
  exact ha ((bijective_floerLimit_of n).1 (Subsingleton.elim _ _))

/-- **Two identifications of one surgery** carry the same classes to each other. -/
theorem goesTo_congr {H : ClassTheory} {X₀ : BasedThreeManifold} {K' : Knot.Link (𝓡 3) X.carrier 1}
    {T : Knot.Tube K} {T' : Knot.Tube K'} {E : DualTube X X₀ T} {E' : DualTube X X₀ T'}
    {W : BasedSide X} (hWo : IsOpen W.carrier) (hW : Disjoint T'.closedTube (closure W.carrier))
    (he : ∀ y, E.toBase y ∈ closure W.carrier → E'.toBase y = E.toBase y)
    {k : (reversed X₀).SpinClass} {s : (reversed X).SpinClass} {a : H.Class k} {b : H.Class s}
    (h : H.GoesTo E W a b) : H.GoesTo E' W a b := by
  have he' : ∀ y, E'.toBase y ∈ closure W.carrier → E.toBase y = E'.toBase y := fun y hy => by
    have h1 : E.toBase (E.toBase.symm (E'.toBase y)) = E'.toBase y := E.toBase.apply_symm_apply _
    have h2 := E'.toBase.injective ((he _ (h1.symm ▸ hy)).trans h1)
    exact (congrArg E.toBase h2).symm.trans h1
  have hp : E'.toBase ⁻¹' W.carrier = E.toBase ⁻¹' W.carrier := by
    refine Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · exact mem_preimage.2 ((he' y (subset_closure hy)).symm ▸ hy)
    · exact mem_preimage.2 ((he y (subset_closure hy)).symm ▸ hy)
  refine ⟨h.eq_zero, fun {F i₀ i} hi {W₀} hW₀ {P Q} hPQ hWi hQ {z₀} hz₀ =>
    h.map_eq (fun x => ?_) (hW₀.trans hp) hPQ hWi hQ hz₀⟩
  have h1 : i₀ x ∈ frontier W₀.carrier := hz₀.isSmoothEmbedding.2.1 ▸ mem_range_self x
  rw [hW₀, DualTube.frontier_preimage E' hWo hW] at h1
  exact (he' _ (frontier_subset_closure h1)).trans (hi x)

/-- **The identification of a surgery** is one off the tube. -/
theorem toBase_eq_of_isReading (S : BindingSurgery X K ρ) {E E' : DualTube X S.result S.tube.1}
    (hE : ∀ y, E.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E.toBase y, 1))
    (hE' : ∀ y, E'.toBase y ∉ S.tube.1.closedTube →
      S.cobordism.bordism.outEnd y = S.cylinder (E'.toBase y, 1)) {y : S.result.carrier}
    (hy : E.toBase y ∉ S.tube.1.closedTube) : E'.toBase y = E.toBase y := by
  have h1 : E'.toBase (E'.toBase.symm (E.toBase y)) = E.toBase y := E'.toBase.apply_symm_apply _
  have h2 := (hE' _ (h1.symm ▸ hy)).trans
    ((congrArg (fun x => S.cylinder (x, 1)) h1).trans (hE y hy).symm)
  obtain ⟨i, V, hi⟩ := exists_isExteriorMap S.isTwoHandle
  exact (congrArg E'.toBase (hi.injective_outEnd h2)).symm.trans h1

/-- **Surgeries along thin tubes** have the values of all surgeries on the binding, also for the
fibration turned by a constant. -/
theorem exists_thinSurgery (S : BindingSurgery X K ρ) {g : ℕ} (hg : 2 ≤ g)
    (hS : Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0) {c : Circle}
    (hρ : ∀ x, ρ₁ x = c * ρ x)
    (hB₁ : IsSupportingOpenBook.IsOpenBook X.orientation K ρ₁)
    (hP₁ : Surface.IsOfType ↥({x | ρ₁ x = 1} \ range (K 0)) g 0 1)
    (h : HasCyclicPlusGroup S) (h₁ : ∀ S₁ : BindingSurgery X K ρ₁, HasCyclicPlusGroup S₁)
    {U : Set X.carrier} (hU : IsOpen U) (hKU : range (K 0) ⊆ U) :
    ∃ S₁ : BindingSurgery X K ρ₁, range (S₁.tube.1 0) ⊆ U ∧
      ∀ {H : ContactClasses} {α}, H.HasValue S₁ α → H.HasValue S α := by
  obtain ⟨E₀, hE₀⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  have hT := S.isTwoHandle.1
  have hw := S.isTwoHandle.2.1
  -- the thin tube
  obtain ⟨s, hs, hsU⟩ := Export.SphereGluing.exists_squeeze_subset S.tube.1 (O := fun _ => U)
    (fun _ => hU) fun i t => Subsingleton.elim i 0 ▸ hKU (mem_range_self t)
  have hs0 := hs 0
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, Circle.exp γ = c⁻¹ := ⟨_, Circle.exp_arg _⟩
  obtain ⟨L, T, hTp, hTo⟩ := exists_turnedTube S.tube.1 0 (Circle.exp γ) (s := s 0 + 1)
    (by linarith)
  let T₁ : Knot.Tube K := T.copy K fun i t => by
    obtain rfl := Subsingleton.elim i 0
    rw [← T.core, hTp, ← S.tube.1.core]
    simp
  have hT₁ : ∀ t w, T₁ 0 (t, w) =
      S.tube.1 0 (t, Circle.exp γ * Knot.radialShrink (s 0 + 1) w) := fun t w => by
    have h1 : T₁ 0 (t, w) = _ := hTp (t, w)
    simpa using h1
  obtain ⟨E₁, he, -⟩ := exists_turnedDual E₀ γ (by linarith) hT₁
  have hπ₁ : IsPageFramed K ρ₁ T₁ := fun i t w hw0 => by
    obtain rfl := Subsingleton.elim i 0
    have h1 : 0 < (√(1 + (s 0 + 1) * Complex.normSq w))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [Complex.normSq_nonneg w]))
    have h2 : (c : ℂ) * Complex.exp (γ * Complex.I) = 1 := by
      rw [← Circle.coe_exp, hγ, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    have h3 : (√(1 + (s 0 + 1) * Complex.normSq w) : ℂ) ≠ 0 := by
      exact_mod_cast (inv_pos.1 h1).ne'
    have h4 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hw0
    have h5 : (Circle.exp γ : ℂ) * Knot.radialShrink (s 0 + 1) w ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _) (smul_ne_zero h1.ne' hw0)
    rw [hρ, hT₁, S.tube.2 0 t _ h5,
      norm_mul, Circle.norm_coe, one_mul, Knot.radialShrink, norm_smul, Real.norm_of_nonneg h1.le,
      Complex.real_smul]
    push_cast
    field_simp
    linear_combination h2
  have hw₁ : X.basepoint ∉ T₁.closedTube := fun h => by
    obtain ⟨p, -, hp⟩ := (Knot.Tube.mem_closedTube_iff_one _).1 h
    rw [← hp, hT₁] at hw
    refine hw ((apply_mem_closedTube_iff _).2 ?_)
    have h1 := Knot.mul_normSq_radialShrink_lt (s := s 0 + 1) (by linarith) p.2
    rw [Complex.normSq_eq_norm_sq] at h1
    rw [norm_mul, Circle.norm_coe, one_mul]
    nlinarith [norm_nonneg (Knot.radialShrink (s 0 + 1) p.2)]
  obtain ⟨u⟩ := nonempty_crossField E₁ hB₁ hπ₁
  refine ⟨dualSurgery E₁ hB₁ (hTo hT) hπ₁ hw₁ u, ?_, ?_⟩
  · rintro _ ⟨⟨t, w⟩, rfl⟩
    have h1 := hsU 0 (t, Circle.exp γ * Knot.radialShrink 1 w)
    have h2 : Knot.radialShrink (s 0) (Circle.exp γ * Knot.radialShrink 1 w) =
        Circle.exp γ * Knot.radialShrink (s 0 + 1) w := by
      rw [← Knot.radialShrink_radialShrink hs0 one_pos.le, Knot.radialShrink, map_mul,
        Complex.normSq_eq_norm_sq (Circle.exp γ : ℂ), Circle.norm_coe, one_pow, one_mul,
        ← mul_smul_comm]
      rfl
    rw [Knot.Tube.squeeze_apply, h2] at h1
    exact (hT₁ t w).symm ▸ h1
  · intro H α hv E hE k hk s' a b ha hb W hW
    have hcan := canonicalClass_dualSurgery S h hE₀ hg hS hρ E₁ he hB₁ (hTo hT) hπ₁ hw₁ u (h₁ _)
      (isOfType_fibration hB₁ hP₁ (dualSurgery E₁ hB₁ (hTo hT) hπ₁ hw₁ u))
    have h2 := hv E₁ (fun y hy => (traceBordism_outEnd _ E₁ y).trans
      (traceOut_of_notMem_closedTube _ E₁ fun h => hy ((E₁.toBase_mem_closedTube_iff y).2 h)))
      (hk.trans hcan) ha hb W (hW.of_turned (by linarith) hT₁ hw)
    obtain ⟨f, -, hWT⟩ := hW
    obtain ⟨hWo, hWd⟩ := isOpen_and_disjoint_of_isBelow hw hWT
    refine goesTo_congr hWo hWd (fun y hy => ?_) h2
    rw [he] at hy ⊢
    exact toBase_eq_of_isReading S hE₀ hE fun h => disjoint_left.1 hWd h hy

end RefinedNotions.ClosedTwist
