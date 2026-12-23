/-
The isometries of the square integrable sections of isometric copies.
-/
import Canon.Lemmas.Manifold.CoordinateMapVolume
import Canon.Lemmas.MonopoleFloer.Copies.Path
import Canon.Lemmas.MonopoleFloer.Copies.Sections
import Canon.Lemmas.MonopoleFloer.Levels.SliceIsometries

/-!
# Paths of isometric copies and their sections

The copies of a datum along an isotopy come from isometries.  So the square integrable sections at
the time zero correspond to those at all times, by isometries which depend continuously on the time.

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.isIsometry_of_diffeomorph`: diffeomorphisms which rotate the
  frames.
* `FurtherProofs.MonopoleKnot.DataPath.IsCopied.exists_sectionIso`: **the isometries of the
  sections.**
* `FurtherProofs.MonopoleKnot.DataPath.IsCopied.exists_sectionIso_over`: the same for other data
  with these frames.
-/

open scoped ContDiff Matrix Quaternion
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot UniformSpace

/-- A diffeomorphism which rotates the frames is an isometry. -/
theorem PairIso.isIsometry_of_diffeomorph {D D' : SliceDatum} {F : PairIso D.Slice D'.Slice}
    {f : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Slice} (hf : F.map = f.toEquiv)
    {R : D'.Slice → Matrix (Fin 3) (Fin 3) ℝ} (hR : ∀ y, R y * (R y)ᵀ = 1)
    (hd : ∀ y i, mfderiv (𝓡 3) (𝓡 3) f y (D'.frame i y) = ∑ k, R y i k • D.frame k (f y))
    (ha : ∀ y a, F.form y a = R y *ᵥ a) (hn : ∀ y p, ‖F.spinor y p‖ = ‖p‖) : F.IsIsometry := by
  refine ⟨hf ▸ f.contMDiff, hf ▸ f.symm.contMDiff, hf ▸ ?_, fun y p => ?_⟩
  · have h1 (y : D.Slice) : |(R (f.symm y)).det| = 1 := by
      have := congrArg Matrix.det (hR (f.symm y))
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      exact (abs_eq_iff_mul_self_eq.2 (this.trans (one_mul 1).symm)).trans abs_one
    rw [← frameVolume_matrix_smul_of_abs_det_eq_one D.isLocalFrameOn h1]
    refine measurePreserving_of_diffeomorph fun y i => (hd y i).trans ?_
    rw [f.symm_apply_apply]
  · have h1 : (F.value y p).fst = rotQ (R y) p.fst :=
      (congrArg (fun a => reQL p.fst + imQ a) (ha y _)).trans (rotQ_eq_reQL_add_rotImL _ _).symm
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, h1, norm_rotQ (hR y)]
    exact congrArg (‖p.fst‖ ^ 2 + · ^ 2) (hn y p.snd)

namespace DataPath.IsCopied

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Values which correspond to each other are smooth in the time. -/
private theorem contMDiff_value_path {F : ℝ → PairIso Y Y}
    (hm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (F p.1).map p.2)
    (hs : ∀ x, IsSmoothField x → IsSmoothFamily fun s => (F s).pair x) {v : Y → SpinorPair}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ v) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞
      fun p : ℝ × Y => (F p.1).value p.2 (v ((F p.1).map p.2)) := by
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℍ[ℝ]) ∞ fun y => E (v y) :=
    E.toContinuousLinearMap.contMDiff.comp hv
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (E (v y)).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h1
  let x : MonopoleFloer.Field Y := (fun y => imVecCLM (E (v y)).1, fun y => (E (v y)).2)
  have h3 := hs x ⟨imVecCLM.contMDiff.comp h2,
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h1⟩
  have h4 := hs 0 ⟨contMDiff_const, contMDiff_const⟩
  refine (E.symm.toContinuousLinearMap.contMDiff.comp (((reQL.contMDiff.comp (h2.comp hm)).add
    (imQCLM.contMDiff.comp (h3.1.sub h4.1))).prodMk_space (h3.2.sub h4.2))).congr fun p => ?_
  have h5 : (F p.1).variation x = (F p.1).pair x - (F p.1).pair 0 :=
    eq_sub_of_add_eq' (by rw [← PairIso.pair_add, zero_add])
  exact congrArg (fun z : MonopoleFloer.Field Y => E.symm (reQL (E (v ((F p.1).map p.2))).1 +
    imQCLM (z.1 p.2), z.2 p.2)) h5

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {Φ : ℝ → Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}

/-- The isometries of the copies are strongly continuous. -/
private theorem continuous_sectionIso {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : DataPath Y V} {W : Type*} [TopologicalSpace W] {γ : W → V} (hγ : Continuous γ) {r : V}
    {σ : W → ℝ} (hσ : Continuous σ) {F : ℝ → PairIso Y Y}
    (hm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (F p.1).map p.2)
    (hs : ∀ x, IsSmoothField x → IsSmoothFamily fun s => (F s).pair x)
    {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame (Q.datum r).isLocalFrameOn (Q.datum r).field q)
    {q' : W → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq' : ∀ t, IsTame (Q.datum (γ t)).isLocalFrameOn (Q.datum (γ t)).field (q' t))
    (hg : ∀ t, (F (σ t)).CarriesGradient (Q.isLocalFrameOn r) (Q.datum r).field q
      (Q.isLocalFrameOn (γ t)) (Q.datum (γ t)).field (q' t))
    (hF : ∀ t, PairIso.IsIsometry (D := (Q.datum r).perturb hq)
      (D' := (Q.datum (γ t)).perturb (hq' t)) (F (σ t))) :
    let L (t : W) : Completion (SmoothSection (Q.datum r).pairs) ≃ₗᵢ[ℝ]
        Completion (SmoothSection (Q.datum (γ t)).pairs) :=
      PairIso.sectionIso (D := (Q.datum r).perturb hq) (D' := (Q.datum (γ t)).perturb (hq' t))
        (hg t) (hF t)
    (∀ x, Continuous fun t => Q.sliceChange (γ t) r (L t x)) ∧
      ∀ x, Continuous fun t => (L t).symm (Q.sliceChange r (γ t) x) := by
  refine continuous_isometry hγ fun v => ?_
  have h10 := contMDiff_value_path hm hs v.contMDiff
  have h11 (s : ℝ) : ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun y : Y => (s, y) :=
    contMDiff_const.prodMk contMDiff_id
  refine ⟨fun t => .mk _ _ (h10.comp (h11 (σ t))), h10.continuous.comp
    ((hσ.comp continuous_fst).prodMk continuous_snd), fun t => ?_⟩
  exact PairIso.sectionIso_coe (D := (Q.datum r).perturb hq) (D' := (Q.datum (γ t)).perturb (hq' t))
    (hg t) (hF t) fun y => rfl

/-- **The family of copies.**  The rotations `R` are those of the frames, and the spinors follow
them by parallel transport of the direction, up to the phase `ξ`.  The isometries of the square
integrable sections depend continuously on the time. -/
theorem exists_sectionIso (h : P.IsCopied Φ) (h1 : ∀ y, P.direction y ⬝ᵥ P.direction y = 1)
    {ξ : ℝ → Y → ℝ} (hξ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × Y => ξ p.1 p.2)
    (hξ0 : ∀ y, ξ 0 y = 0) : ∃ (F : ℝ → PairIso Y Y)
    (hg : ∀ s, (F s).CarriesGradient (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation
      (P.isLocalFrameOn s) (P.datum s).field (P.datum s).perturbation)
    (hF : ∀ s, PairIso.IsIsometry (D := P.datum 0) (D' := P.datum s) (F s))
    (R : ℝ → Y → Matrix (Fin 3) (Fin 3) ℝ), (∀ s, (F s).map = (Φ s).symm.toEquiv) ∧
      (∀ s y i, mfderiv (𝓡 3) (𝓡 3) (Φ s).symm y (P.frame s i y) =
        ∑ k, R s y i k • P.frame 0 k ((Φ s).symm y)) ∧
      (∀ s y a, (F s).form y a = R s y *ᵥ a) ∧
      (∀ s y p, (F s).spinor (Φ s y) p = rotQ (R s (Φ s y))
        (p * ((Real.cos (ξ s y) + Real.sin (ξ s y) * imQ (P.direction y)) *
          turnAlong (fun r => (R r (Φ r y))ᵀ *ᵥ P.direction (Φ r y)) s))) ∧
      (∀ x, (F 0).pair x = x) ∧ (∀ x, IsSmoothField x → IsSmoothFamily fun s => (F s).pair x) ∧
      (∀ x, Continuous fun s => P.sliceChange s 0 (PairIso.sectionIso (D := P.datum 0)
        (D' := P.datum s) (hg s) (hF s) x)) ∧
      (∀ x, Continuous fun s => (PairIso.sectionIso (D := P.datum 0) (D' := P.datum s) (hg s)
        (hF s)).symm (P.sliceChange 0 s x)) ∧
      (∀ s y, R s y * (R s y)ᵀ = 1 ∧ (R s y).det = 1) ∧ ∀ s y p, ‖(F s).spinor y p‖ = ‖p‖ := by
  have hu : SeibergWitten.direction (P.isLocalFrameOn 0) (P.datum 0).field = P.direction :=
    funext fun y => (direction_datum 0 y).trans (by
      have h2 : ∑ j, P.direction y j ^ 2 = 1 :=
        (Finset.sum_congr rfl fun j _ => sq (P.direction y j)).trans (h1 y)
      rw [h2, Real.sqrt_one, inv_one, one_smul])
  obtain ⟨F, R, ⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩ := h.exists_pairIso_rotation hξ hξ0
  have h0 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Y => (F p.1).map p.2 := by
    simp only [h1]
    exact fun p => contMDiffAt_symm_family h.contMDiff BoundarylessManifold.isInteriorPoint
  have hF (s : ℝ) : PairIso.IsIsometry (D := P.datum 0) (D' := P.datum s) (F s) :=
    PairIso.isIsometry_of_diffeomorph (D := P.datum 0) (D' := P.datum s) (f := (Φ s).symm) (h1 s)
      (fun y => (h6 s y).1) (h7 s) (h8 s) (h4 s)
  obtain ⟨h10, h11⟩ := continuous_sectionIso (γ := fun s => s) continuous_id continuous_id h0 h5
    (P.datum 0).isTame (fun s => (P.datum s).isTame) h2 hF
  exact ⟨F, h2, hF, R, h1, h7, h8, hu ▸ h9, h3, h5, h10, h11, h6, h4⟩

/-- **The copies of other data.**  The data `Q` have the frames and the directions of the copies,
but maybe other one-forms. -/
theorem exists_sectionIso_over (h : P.IsCopied Φ) {F : ℝ → PairIso Y Y}
    (hg : ∀ s, (F s).CarriesGradient (P.isLocalFrameOn 0) (P.datum 0).field (P.datum 0).perturbation
      (P.isLocalFrameOn s) (P.datum s).field (P.datum s).perturbation)
    (hF : ∀ s, PairIso.IsIsometry (D := P.datum 0) (D' := P.datum s) (F s))
    (hm : ∀ s, (F s).map = (Φ s).symm.toEquiv)
    (hs : ∀ x, IsSmoothField x → IsSmoothFamily fun s => (F s).pair x)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : DataPath Y V}
    (hd : Q.direction = P.direction) {γ : unitInterval → V} (hγ : Continuous γ)
    (hf : ∀ v : unitInterval, Q.frame (γ v) = P.frame v) :
    ∃ (hq : ∀ v : unitInterval, IsTame (Q.datum (γ v)).isLocalFrameOn (Q.datum (γ v)).field
        fun _ => (P.form v, 0))
      (hg' : ∀ v : unitInterval, (F v).CarriesGradient (Q.isLocalFrameOn (γ 0))
        (Q.datum (γ 0)).field (fun _ => (P.form 0, 0)) (Q.isLocalFrameOn (γ v))
          (Q.datum (γ v)).field fun _ => (P.form v, 0))
      (hF' : ∀ v : unitInterval, PairIso.IsIsometry (D := (Q.datum (γ 0)).perturb (hq 0))
        (D' := (Q.datum (γ v)).perturb (hq v)) (F v)),
      let L (v : unitInterval) : Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃ₗᵢ[ℝ]
          Completion (SmoothSection (Q.datum (γ v)).pairs) :=
        PairIso.sectionIso (D := (Q.datum (γ 0)).perturb (hq 0))
          (D' := (Q.datum (γ v)).perturb (hq v)) (hg' v) (hF' v)
      (∀ x, Continuous fun v => Q.sliceChange (γ v) (γ 0) (L v x)) ∧
        ∀ x, Continuous fun v => (L v).symm (Q.sliceChange (γ 0) (γ v) x) := by
  have h1 {φ : ∀ e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ → (Y → Fin 3 → ℝ) → Prop}
      (v : unitInterval) (h2 : φ (P.frame v) (P.isLocalFrameOn v) P.direction) :
      φ (Q.frame (γ v)) (Q.isLocalFrameOn (γ v)) Q.direction := by
    rw [hd]
    convert h2
    exact hf v
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hq (v : unitInterval) : IsTame (Q.datum (γ v)).isLocalFrameOn (Q.datum (γ v)).field
      fun _ => (P.form v, 0) :=
    h1 (φ := fun e he m => IsTame he (fun y => ∑ k, m y k • e k y) fun _ => (P.form v, 0)) v
      (P.datum v).isTame
  have hg' (v : unitInterval) : (F v).CarriesGradient (Q.isLocalFrameOn (γ 0))
      (Q.datum (γ 0)).field (fun _ => (P.form 0, 0)) (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field
        fun _ => (P.form v, 0) :=
    h1 (φ := fun e he m => (F v).CarriesGradient he (fun y => ∑ k, m y k • e k y)
        (fun _ => (P.form 0, 0)) (Q.isLocalFrameOn (γ v)) (Q.datum (γ v)).field
          fun _ => (P.form v, 0)) 0
      (h1 (φ := fun e he m => (F v).CarriesGradient (P.isLocalFrameOn 0) (P.datum 0).field
        (fun _ => (P.form 0, 0)) he (fun y => ∑ k, m y k • e k y) fun _ => (P.form v, 0)) v (hg v))
  have hF' (v : unitInterval) : PairIso.IsIsometry (D := (Q.datum (γ 0)).perturb (hq 0))
      (D' := (Q.datum (γ v)).perturb (hq v)) (F v) := by
    refine ⟨(hF v).1, (hF v).2, ?_, (hF v).4⟩
    show MeasureTheory.MeasurePreserving (F v).map (frameVolume (Q.frame (γ v)))
      (frameVolume (Q.frame (γ 0)))
    rw [hf v, hf 0]
    exact (hF v).3
  refine ⟨hq, hg', hF', ?_⟩
  refine continuous_sectionIso hγ continuous_subtype_val ?_ hs (hq 0) hq hg' hF'
  simp only [hm]
  exact fun p => contMDiffAt_symm_family h.contMDiff BoundarylessManifold.isInteriorPoint

end DataPath.IsCopied

end FurtherProofs.MonopoleKnot
