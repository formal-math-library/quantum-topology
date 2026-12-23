/-
The clocks in the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.PairAction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Canon.Lemmas.SeibergWitten.VortexSurface.ClockVariation

/-!
# The clocks in the linearised equations

The means of the curvature against fixed forms are further conditions on the solutions of the
monopole equations.  They are affine and do not see gauge transformations, so linearised they are
the same for all equations and at all paths.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_bordered_eq`
-/

open Filter Manifold MeasureTheory Module MonopoleFloer Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs

namespace InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem eq_of_apply_zero {p q : ℕ} (hp : p = 0)
    {K : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} {K' : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    (h : ∀ x, K (x, 0) = K' (x, 0)) :
    (K.IsInvertible ↔ K'.IsInvertible) ∧ ∀ σ : BorderFunction E F, σ K = σ K' := by
  subst hp
  obtain rfl : K = K' := ContinuousLinearMap.ext fun ⟨x, y⟩ => by
    obtain rfl : y = 0 := Subsingleton.elim _ _
    exact h x
  exact ⟨Iff.rfl, fun _ => rfl⟩

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- The conditions of an operator without parameters. -/
private abbrev basisForms (L : Unit × E →L[ℝ] F × Φ) : E →L[ℝ] Fin (finrank ℝ Φ) → ℝ :=
  (finBasis ℝ Φ).equivFunL.toContinuousLinearMap ∘L .snd ℝ F Φ ∘L L ∘L .inr ℝ Unit E

/-- Operators without parameters have conditions only. -/
private theorem bordered_eq_withForms (L : Unit × E →L[ℝ] F × Φ) :
    (L.IsInvertible ↔ (withForms (.fst ℝ F Φ ∘L L ∘L .inr ℝ Unit E) (basisForms L)).IsInvertible) ∧
      ∀ σ : BorderFunction E F, σ (bordered L) =
        σ (withForms (.fst ℝ F Φ ∘L L ∘L .inr ℝ Unit E) (basisForms L)) := by
  have h1 := eq_of_apply_zero (p := finrank ℝ Unit) finrank_zero_of_subsingleton (K := bordered L)
    (K' := withForms (.fst ℝ F Φ ∘L L ∘L .inr ℝ Unit E) (basisForms L)) fun x => by
      simp only [bordered, ContinuousLinearMap.comp_apply]
      exact Prod.ext (congrArg (fun u : Unit => (L (u, x)).1) (Subsingleton.elim _ _))
        (congrArg (fun u : Unit => (finBasis ℝ Φ).equivFunL (L (u, x)).2) (Subsingleton.elim _ _))
  have h2 : bordered L = (((ContinuousLinearEquiv.refl ℝ F).prodCongr (finBasis ℝ Φ).equivFunL :
      (F × Φ) ≃L[ℝ] _) : _ →L[ℝ] _) ∘L L ∘L (((ContinuousLinearEquiv.prodComm ℝ E _).trans
        ((finBasis ℝ Unit).equivFunL.symm.prodCongr (.refl ℝ E)) : _ ≃L[ℝ] Unit × E) :
          _ →L[ℝ] _) := rfl
  refine ⟨Iff.trans ?_ h1.1, h1.2⟩
  rw [h2, ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]

end InstantonKnot

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum}

/-- The clocks are affine. -/
private theorem hasDerivAt_curvatureMean {b : ℝ → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
    {η : D.Slice → Fin 3 → ℝ} (hη : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ η)
    {z κ : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) (hκ : IsSmoothFamily κ) :
    HasDerivAt (fun s : ℝ => curvatureMean D.isLocalFrameOn D.field b η (z + s • κ))
      (curvatureMean D.isLocalFrameOn D.field b η κ - curvatureMean D.isLocalFrameOn D.field b η 0)
      0 := by
  let V (t : ℝ) (y : D.Slice) : SpinorPair := WithLp.toLp 2 ((2⁻¹ : ℝ) • imQ ((κ t).1 y), 0)
  have h1 (s t : ℝ) (y : D.Slice) : s • (κ t).1 y = (2 : ℝ) • imPart (s • V t y).fst := by
    ext k
    fin_cases k <;> simp [V, imPart, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h2 := curvatureMean_sub D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hb hbc hη
    (z := 0) (z' := κ) (V := V) ⟨contMDiff_const, contMDiff_const⟩ hκ fun t y => by
      have h3 := h1 1 t y
      rw [one_smul, one_smul] at h3
      exact (sub_zero _).trans h3
  have h3 (s : ℝ) : curvatureMean D.isLocalFrameOn D.field b η (z + s • κ) =
      s * (curvatureMean D.isLocalFrameOn D.field b η κ -
        curvatureMean D.isLocalFrameOn D.field b η 0) +
          curvatureMean D.isLocalFrameOn D.field b η z := by
    have h4 := curvatureMean_sub D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hb hbc hη
      (z := z) (z' := z + s • κ) (V := fun t y => s • V t y) hz
      (isSmoothFamily_add hz (isSmoothFamily_smul hκ (f := fun _ => s) contDiff_const))
        fun t y => (add_sub_cancel_left _ _).trans (h1 s t y)
    simp only [real_inner_smul_right, integral_const_mul] at h4
    rw [h2, ← h4, sub_add_cancel]
  simp only [h3]
  exact (((hasDerivAt_id (0 : ℝ)).mul_const _).add_const _).congr_deriv (one_mul _)

section Clocks

variable {m : ℕ} {b : Fin m → ℝ → ℝ} {η : Fin m → D.Slice → Fin 3 → ℝ}
  (hb : ∀ i, Continuous (b i)) (hbc : ∀ i, HasCompactSupport (b i))
  (hη : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η i))
include hb hbc hη

/-- The derivatives of the clocks at smooth fields. -/
private theorem snd_linearization_apply {P : Problem D.spinc.theory Unit (Fin m → ℝ)}
    {k : Fin m → ℝ} (hP : ∀ v i, P.condition () v i =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 - k i)
    {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z)
    {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ)}
    (hL : P.IsLinearization ((), D.pathEquiv (0, z)) L) {J : D.spinc.pairs.jets}
    {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice}
    (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) : (L ((), J)).2 = fun i =>
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) κ -
        curvatureMean D.isLocalFrameOn D.field (b i) (η i) 0 := by
  refine funext fun i => (hasDerivAt_pi.1 (hL () J _ hJ).2 i).unique ?_
  have h1 := hasDerivAt_curvatureMean (hb i) (hbc i) (hη i) hz (isSmooth_path.1 hJ.isSmooth).2
  refine (h1.sub_const (k i)).congr_of_eventuallyEq (.of_forall fun s => (hP _ i).trans ?_)
  refine congrArg (fun z => curvatureMean D.isLocalFrameOn D.field (b i) (η i) z - k i) ?_
  have h2 := congrArg D.pathEquiv.symm (pathEquiv_add_smul (D := D) 0 c z κ s)
  rw [D.pathEquiv.symm_apply_apply] at h2
  exact congrArg Prod.snd h2

/-- The clocks see only the forms. -/
private theorem snd_linearization_eq {P P' : Problem D.spinc.theory Unit (Fin m → ℝ)}
    {k k' : Fin m → ℝ} (hP : ∀ v i, P.condition () v i =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 - k i)
    (hP' : ∀ v i, P'.condition () v i =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 - k' i)
    {z z' : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) (hz' : IsSmoothFamily z')
    {L L' : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ)}
    (hL : P.IsLinearization ((), D.pathEquiv (0, z)) L)
    (hL' : P'.IsLinearization ((), D.pathEquiv (0, z')) L')
    (g : boundedGaugeGroup D.metric.cylinder) (J : D.spinc.pairs.jets) :
    (L ((), turnJets D.spinc g J)).2 = (L' ((), J)).2 := by
  refine MetricBundle.jets_induction
    (P := fun J => (L ((), turnJets D.spinc g J)).2 = (L' ((), J)).2)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
  obtain ⟨⟨c, κ⟩, rfl⟩ := D.pathEquiv.surjective w
  obtain ⟨⟨c', κ'⟩, h1⟩ := D.pathEquiv.surjective
    fun p => turnPair (g.1 p) (D.pathEquiv (c, κ) p)
  have h2 := isJet_turnJets g hJ
  rw [← h1] at h2
  have h3 (t : ℝ) : (κ' t).1 = (κ t).1 := funext fun y => funext fun i => by
    have h4 := congrArg (fun p : PairSpace => p.fst i.succ) (congrFun h1 (t, y))
    exact (div_left_inj' two_ne_zero).1 h4
  rw [snd_linearization_apply hb hbc hη hP hz hL h2,
    snd_linearization_apply hb hbc hη hP' hz' hL' hJ]
  simp only [curvatureMean, h3]

/-- **The clocks are the same forms** in all linearised equations, and gauge transformations keep
them. -/
theorem exists_forall_bordered_eq : ∃ (n : ℕ) (ℓ : D.spinc.pairs.jets →L[ℝ] Fin n → ℝ),
    (∀ g J, ℓ (turnJets D.spinc g J) = ℓ J) ∧
    ∀ {P : Problem D.spinc.theory Unit (Fin m → ℝ)} {k : Fin m → ℝ}, (∀ v i, P.condition () v i =
      curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 - k i) →
    ∀ {z : ℝ → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
    ∀ {L : Unit × D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ)},
      P.IsLinearization ((), D.pathEquiv (0, z)) L →
      let K := withForms (.fst ℝ _ (Fin m → ℝ) ∘L L ∘L .inr ℝ Unit _) ℓ
      (L.IsInvertible ↔ K.IsInvertible) ∧ ∀ σ : BorderFunction _ _, σ (bordered L) = σ K := by
  by_cases h : ∃ (P : Problem D.spinc.theory Unit (Fin m → ℝ)) (k : Fin m → ℝ)
      (z : ℝ → MonopoleFloer.Field D.Slice) (L : Unit × D.spinc.pairs.jets →L[ℝ]
        Lp PairSpace 2 D.metric.cylinder.volume × (Fin m → ℝ)), (∀ v i, P.condition () v i =
          curvatureMean D.isLocalFrameOn D.field (b i) (η i) (D.pathEquiv.symm v).2 - k i) ∧
        IsSmoothFamily z ∧ P.IsLinearization ((), D.pathEquiv (0, z)) L
  · obtain ⟨P, k, z, L, hP, hz, hL⟩ := h
    refine ⟨_, basisForms L, fun g J => congrArg (finBasis ℝ (Fin m → ℝ)).equivFunL
      (snd_linearization_eq hb hbc hη hP hP hz hz hL hL g J),
      fun {P' k'} hP' {z'} hz' {L'} hL' => ?_⟩
    have h1 : basisForms L' = basisForms L := ContinuousLinearMap.ext fun J => by
      obtain ⟨J, rfl⟩ := (turnJets D.spinc 1).surjective J
      exact congrArg (finBasis ℝ (Fin m → ℝ)).equivFunL
        ((snd_linearization_eq hb hbc hη hP' hP hz' hz hL' hL 1 J).trans
          (snd_linearization_eq hb hbc hη hP hP hz hz hL hL 1 J).symm)
    rw [← h1]
    exact bordered_eq_withForms L'
  · exact ⟨0, 0, fun _ _ => rfl, fun {P k} hP {z} hz {L} hL => (h ⟨P, k, z, L, hP, hz, hL⟩).elim⟩

end Clocks

end MonopoleKnot.SliceDatum

end FurtherProofs
