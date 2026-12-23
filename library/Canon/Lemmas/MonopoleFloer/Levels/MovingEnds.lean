/-
Static ends of coupled operators whose terms move, along a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FieldChange
import Canon.Lemmas.MonopoleFloer.Levels.NearTimes
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.MovedPaths

/-!
# Static ends whose terms move, along a path of data

An operator over a slice is coupled to another one, and before this its term moves. If the data of
the slice move as well, then the limits depend continuously on the data and on the terms: the
couplings stay the same fields, and their adjoints only see the volume of the slice.

## Main definition

* `FurtherProofs.MonopoleKnot.DataPath.partPath`: terms whose parts of order zero move.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.continuous_movedPath`: **the limits of coupled operators**
  whose terms move.
* `FurtherProofs.MonopoleKnot.DataPath.continuous_partPath`: their terms, if the parts of order
  zero move.
-/

open Manifold MeasureTheory UniformSpace
open ContinuousLinearMap (adjoint)
open FarTopology.InstantonClosed (FrameFields)
open scoped ContDiff RealInnerProductSpace

open private sliceChange_sectionEquiv from Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem continuous_moved {W : Type*} [TopologicalSpace W] {H S₀ K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup S₀]
    [InnerProductSpace ℝ S₀] [CompleteSpace S₀] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {S : W → Type} [∀ w, NormedAddCommGroup (S w)] [∀ w, InnerProductSpace ℝ (S w)]
    [∀ w, CompleteSpace (S w)] {A : ∀ w, S w ≃L[ℝ] K} {Z : ∀ w, S₀ →L[ℝ] S w} {Z₁ : S₀ →L[ℝ] K}
    (h₁ : ∀ w x, A w (Z w x) = Z₁ x) {Z' : W → K →L[ℝ] S₀} (hZ' : Continuous Z')
    (h₂ : ∀ w x, adjoint (Z w) x = Z' w (A w x)) {γ₀ γ₁ : ∀ w, S w →L[ℝ] S w}
    {γ : ∀ w, Path (γ₀ w) (γ₁ w)} (hγ : ∀ w z, adjoint (γ w z) = γ w z)
    (hγc : Continuous fun p : W × unitInterval => (A p.1).arrowCongr (A p.1) (γ p.1 p.2))
    (e : CoupledEnd H S₀) (κ : ℝ) :
    Continuous fun p : W × unitInterval => (pairEquiv (.refl ℝ H) (A p.1)).arrowCongr
      (pairEquiv (.refl ℝ H) (A p.1)) ((e.moved (Z p.1) (γ p.1)).path κ p.2) := by
  -- the limits without the second coupling
  have h3 := continuous_movedPath_family (A := A)
    (s := fun w => CoupledEnd.moved { e with n' := 0 } (Z w) (γ w)) (β := e.β₁) (n := Z₁ ∘L e.n)
    (n' := 0) (fun _ => rfl) (hγc.congr fun p => congrArg _ (hγ p.1 p.2).symm)
    (fun w => ContinuousLinearMap.ext fun x => h₁ w (e.n x)) (fun w => by
      change 0 ∘L _ = adjoint (Z w ∘L 0)
      simp) κ
  -- the second coupling
  let ι : H →L[ℝ] WithLp 2 (H × K) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H K).symm.toContinuousLinearMap ∘L .inl ℝ H K
  let π : WithLp 2 (H × K) →L[ℝ] K :=
    .snd ℝ H K ∘L (WithLp.prodContinuousLinearEquiv 2 ℝ H K).toContinuousLinearMap
  have h4 : Continuous fun p : W × unitInterval => (max 0 (2 * (p.2 : ℝ) - 1) * κ) •
      (ι ∘L (-adjoint e.n' ∘L Z' p.1) ∘L π) := by
    fun_prop
  refine (h3.add h4).congr fun p => ContinuousLinearMap.ext fun x => ?_
  obtain ⟨w, z⟩ := p
  let B := pairEquiv (.refl ℝ H) (A w)
  change B ((CoupledEnd.moved { e with n' := 0 } (Z w) (γ w)).path κ z (B.symm x)) +
    (max 0 (2 * (z : ℝ) - 1) * κ) • ι (-adjoint e.n' (Z' w (π x))) =
      B ((e.moved (Z w) (γ w)).path κ z (B.symm x))
  rw [MovedEnd.path, MovedEnd.path, Path.trans_apply, Path.trans_apply]
  split_ifs with hz
  · rw [max_eq_left (by linarith), zero_mul, zero_smul, add_zero]
    rfl
  · rw [max_eq_right (by linarith)]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change e.β₁ x.fst + ((2 * z - 1) * κ : ℝ) • -adjoint (Z w ∘L (0 : H →L[ℝ] S₀))
        ((A w).symm x.snd) + ((2 * z - 1) * κ : ℝ) • (-adjoint e.n' (Z' w x.snd)) =
          e.β₁ x.fst + ((2 * z - 1) * κ : ℝ) • -adjoint (Z w ∘L e.n') ((A w).symm x.snd)
      rw [ContinuousLinearMap.adjoint_comp (Z w) e.n', ContinuousLinearMap.comp_apply, h₂,
        (A w).apply_symm_apply]
      simp
    · exact (congrArg (_ + ·) (smul_zero _)).trans (add_zero _)

private theorem continuous_comp_const {W E F G : Type*} [TopologicalSpace W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : W → F →L[ℝ] G} (hf : Continuous f) (g : E →L[ℝ] F) :
    Continuous fun w => f w ∘L g :=
  hf.clm_comp continuous_const

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {W : Type*} [TopologicalSpace W]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Adjoint

/-- The ratio of the volumes of the slice at `s` and at `t`. -/
private def volumeRatio (t s : V) : C(Y, ℝ) :=
  ⟨frameRatio (P.isLocalFrameOn t) (P.frame s),
    (contMDiff_frameRatio (P.isLocalFrameOn t) (P.isLocalFrameOn s)).continuous⟩

omit [ConnectedSpace Y] in
private theorem continuous_volumeRatio (t : V) : Continuous (P.volumeRatio t) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun p : V × Y =>
      (frameMatrix (P.isLocalFrameOn t) (P.frame p.1) p.2).det :=
    Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (P.contMDiff_frameMatrix t i j).continuous)
  exact h1.abs.inv₀ fun p => abs_ne_zero.2
    (isUnit_det_frameMatrix (P.isLocalFrameOn t) (P.isLocalFrameOn p.1) p.2).ne_zero

private theorem continuous_functionTerm (t : V) :
    Continuous fun ϕ : C(Y, ℝ) => P.functionTerm ϕ t :=
  let F : C(Y, SpinorPair →L[ℝ] SpinorPair) →L[ℝ] (P.datum t).ZeroTerm := (P.datum t).fieldTerm
  have h : Continuous fun ϕ : C(Y, ℝ) => ϕ • (1 : C(Y, SpinorPair →L[ℝ] SpinorPair)) :=
    ContinuousMap.continuous_postcomp
      ⟨fun c : ℝ => c • (1 : SpinorPair →L[ℝ] SpinorPair), by fun_prop⟩
  F.continuous.comp h

/-- The inner products of sections for two metrics. -/
private theorem inner_sliceChange (t s : V) (x y : Completion (SmoothSection (P.datum t).pairs)) :
    ⟪P.sliceChange t s x, P.sliceChange t s y⟫ = ⟪P.functionTerm (P.volumeRatio t s) t x, y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x y =>
    obtain ⟨v, rfl⟩ := (P.datum t).sectionEquiv.surjective x
    obtain ⟨w, rfl⟩ := (P.datum t).sectionEquiv.surjective y
    let v₁ : FrameFields (P.datum s).isLocalFrameOn SpinorPair := .mk _ ⇑v v.contMDiff
    let w₁ : FrameFields (P.datum s).isLocalFrameOn SpinorPair := .mk _ ⇑w w.contMDiff
    let v₂ : FrameFields (P.datum t).isLocalFrameOn SpinorPair := .mk _
      (fun y => frameRatio (P.isLocalFrameOn t) (P.frame s) y • v y)
      ((contMDiff_frameRatio (P.isLocalFrameOn t) (P.isLocalFrameOn s)).smul v.contMDiff)
    have h1 : P.functionTerm (P.volumeRatio t s) t ((P.datum t).sectionEquiv v) =
        ((P.datum t).sectionEquiv v₂ : Completion (SmoothSection (P.datum t).pairs)) :=
      SliceDatum.fieldTerm_coe (D := P.datum t) fun _ => rfl
    rw [sliceChange_sectionEquiv P (v := v) (w := v₁) rfl,
      sliceChange_sectionEquiv P (v := w) (w := w₁) rfl, h1, Completion.inner_coe,
      Completion.inner_coe, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
      FrameFields.inner_def, FrameFields.inner_def]
    exact (integral_frameVolume_eq_integral_frameRatio_smul (P.datum t).isLocalFrameOn
      (P.datum s).isLocalFrameOn _).trans
        (integral_congr_ae (.of_forall fun _ => (real_inner_smul_left _ _ _).symm))

/-- The adjoint of the change of the metric. -/
private theorem adjoint_sliceChange (t s : V) (x : Completion (SmoothSection (P.datum s).pairs)) :
    adjoint (P.sliceChange t s).toContinuousLinearMap x =
      P.functionTerm (P.volumeRatio t s) t (P.sliceChange s t x) := by
  refine ext_inner_right ℝ fun y => ?_
  have h1 : P.sliceChange t s (P.sliceChange s t x) = x :=
    (P.sliceChange_sliceChange s t s x).trans ((P.sliceChange s s).injective
      (P.sliceChange_sliceChange s s s x))
  rw [ContinuousLinearMap.adjoint_inner_left, ← P.inner_sliceChange, h1]
  rfl

end Adjoint

/-- **The limits of coupled operators** whose terms move, along a path of data. -/
theorem continuous_movedPath {s : W → V} (hs : Continuous s) (t v₀ : V)
    {γ₀ γ₁ : ∀ w, (P.datum (s w)).ZeroTerm} {γ : ∀ w, Path (γ₀ w) (γ₁ w)}
    (hγs : ∀ w z, adjoint (γ w z) = γ w z)
    (hγ : Continuous fun p : W × unitInterval =>
      (P.sliceChange (s p.1) t).arrowCongr (P.sliceChange (s p.1) t) (γ p.1 p.2))
    (e : CoupledEnd H (Completion (SmoothSection (P.datum v₀).pairs))) (κ : ℝ) :
    Continuous fun p : W × unitInterval =>
      (pairEquiv (.refl ℝ H) (P.sliceChange (s p.1) t)).arrowCongr
        (pairEquiv (.refl ℝ H) (P.sliceChange (s p.1) t))
          ((e.moved (P.sliceChange v₀ (s p.1)).toContinuousLinearMap (γ p.1)).path κ p.2) := by
  have h1 : Continuous fun w => P.functionTerm (P.volumeRatio v₀ (s w)) v₀ :=
    (P.continuous_functionTerm v₀).comp ((P.continuous_volumeRatio v₀).comp hs)
  let C : Completion (SmoothSection (P.datum t).pairs) →L[ℝ]
      Completion (SmoothSection (P.datum v₀).pairs) := (P.sliceChange t v₀).toContinuousLinearMap
  have h2 := continuous_comp_const h1 C
  have h3 (w : W) (x : Completion (SmoothSection (P.datum (s w)).pairs)) :
      adjoint (P.sliceChange v₀ (s w)).toContinuousLinearMap x =
        P.functionTerm (P.volumeRatio v₀ (s w)) v₀ (C (P.sliceChange (s w) t x)) :=
    (P.adjoint_sliceChange v₀ (s w) x).trans
      (congrArg (P.functionTerm (P.volumeRatio v₀ (s w)) v₀)
        (P.sliceChange_sliceChange (s w) t v₀ x).symm)
  exact continuous_moved (S := fun w => Completion (SmoothSection (P.datum (s w)).pairs))
    (A := fun w => P.sliceChange (s w) t)
    (Z := fun w => (P.sliceChange v₀ (s w)).toContinuousLinearMap)
    (Z₁ := (P.sliceChange v₀ t).toContinuousLinearMap)
    (fun w => P.sliceChange_sliceChange v₀ (s w) t) h2 h3 hγs hγ e κ

/-- The terms of order zero over the datum `s` whose parts move along the path `T`. -/
def partPath {s : V} (β : (P.datum s).ZeroTerm) {T₀ T₁ : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (T : Path T₀ T₁) : Path (β - (P.datum s).fieldTerm T₀) (β - (P.datum s).fieldTerm T₁) :=
  T.map (continuous_const.sub (P.datum s).fieldTerm.continuous)

private theorem continuous_arrowCongr_sub {K E X : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {S : W → Type*}
    [∀ w, NormedAddCommGroup (S w)] [∀ w, NormedSpace ℝ (S w)] {A : ∀ w, S w ≃L[ℝ] K}
    {β : ∀ w, S w →L[ℝ] S w} (hβ : Continuous fun w => (A w).arrowCongr (A w) (β w))
    {F : ∀ w, E →L[ℝ] S w →L[ℝ] S w} {F' : E →L[ℝ] K →L[ℝ] K}
    (h : ∀ w a v, F' a (A w v) = A w (F w a v)) {T : W × X → E} (hT : Continuous T) :
    Continuous fun p : W × X => (A p.1).arrowCongr (A p.1) (β p.1 - F p.1 (T p)) := by
  refine ((hβ.comp continuous_fst).sub (F'.continuous.comp hT)).congr fun p =>
    ContinuousLinearMap.ext fun v => ?_
  have h1 := h p.1 (T p) ((A p.1).symm v)
  rw [(A p.1).apply_symm_apply] at h1
  simp [h1]

/-- **The terms depend continuously on the data** if this is so for their parts of order zero. -/
theorem continuous_partPath {s : W → V} (t : V) {β : ∀ w, (P.datum (s w)).ZeroTerm}
    (hβ : Continuous fun w => (P.sliceChange (s w) t).arrowCongr (P.sliceChange (s w) t) (β w))
    {T₀ T₁ : W → C(Y, SpinorPair →L[ℝ] SpinorPair)} {T : ∀ w, Path (T₀ w) (T₁ w)}
    (hT : Continuous fun p : W × unitInterval => T p.1 p.2) :
    Continuous fun p : W × unitInterval =>
      (P.sliceChange (s p.1) t).arrowCongr (P.sliceChange (s p.1) t)
        (P.partPath (β p.1) (T p.1) p.2) :=
by
  have h1 := continuous_arrowCongr_sub (A := fun w => P.sliceChange (s w) t) hβ (X := unitInterval)
    (F := fun w => (P.datum (s w)).fieldTerm) (F' := (P.datum t).fieldTerm)
    (T := fun p => T p.1 p.2)
  exact h1 (fun w a v => P.fieldTerm_sliceChange (s w) t a v) hT

end DataPath

end FurtherProofs.MonopoleKnot
