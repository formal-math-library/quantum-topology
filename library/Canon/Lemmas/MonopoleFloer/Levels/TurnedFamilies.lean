/-
Turned linearised monopole equations for families of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFields

/-!
# Turned equations for families of data

The one-forms over the slices of a family of data are turned from a direction `v` towards a
direction `w`, and both may move.  The part of order zero of the turned equations depends
continuously on the data and on the turn.  It does not change where nothing moves.  At a pair it is
nearly the part at the pair with the turned spinor, whatever the size of this spinor is.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_turnedPart`: **families of data.**
* `FurtherProofs.MonopoleKnot.DataPath.turnedPart_congr`: data which agree near a point.
* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_turnedPart_sub_le`: **large spinors.**
-/

open Manifold MonopoleFloer Set
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion Topology
open private isFrameIdentification_ofSet from Canon.Lemmas.MonopoleFloer.Levels.CutCommutators
open private contMDiff_sliceTerm_datum from Canon.Lemmas.MonopoleFloer.Levels.CarriedFamilies
open private exists_formMul_eq from Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

/-- Turns are smooth functions of a product of two vectors. -/
private theorem exists_turnPath_eq : ∃ (Φ : ℝ × ℍ[ℝ] → ℍ[ℝ]) (O : Set (ℝ × ℍ[ℝ])), IsOpen O ∧
    ContDiffOn ℝ ∞ Φ O ∧ (∀ v w r, VortexSurface.turnPath v w r = Φ (r, imQ w * imQ v)) ∧
      ∀ v w, 0 < 1 + w ⬝ᵥ v → ∀ r ∈ Icc (0 : ℝ) 1, (r, imQ w * imQ v) ∈ O := by
  let z : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun p => 1 - p.1 • p.2
  have hz : ContDiff ℝ ∞ z := by fun_prop
  refine ⟨fun p => ‖z p‖⁻¹ • z p, {p | z p ≠ 0}, isOpen_ne_fun hz.continuous continuous_const,
    fun p hp => (((hz.contDiffAt.norm ℝ hp).inv (norm_ne_zero_iff.2 hp)).smul
      hz.contDiffAt).contDiffWithinAt, fun v w r => rfl, fun v w h r hr h0 => ?_⟩
  have h1 := norm_turnPath h hr
  rw [VortexSurface.turnPath, show (1 : ℍ[ℝ]) - r • (imQ w * imQ v) = 0 from h0, norm_zero,
    inv_zero, zero_smul, norm_zero] at h1
  exact zero_ne_one h1

/-- Affine functions of smooth functions. -/
private theorem contDiffOn_affine {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {Φ : E → F}
    {O : Set E} (hΦ : ContDiffOn ℝ ∞ Φ O) {M : F →L[ℝ] G} {b : G} {A : F → G}
    (hA : ∀ q, A q = M q + b) : ContDiffOn ℝ ∞ (fun p => A (Φ p)) O := by
  simp only [hA]
  exact (M.contDiff.comp_contDiffOn hΦ).add contDiffOn_const

/-- Products of continuous families. -/
private theorem continuous_turned {R Z : Type*} [NormedRing R] [TopologicalSpace Z]
    {a a' t T : Z → R} {b : Fin 4 → Z → R} (ha : Continuous a) (ha' : Continuous a')
    (ht : Continuous t) (hT : Continuous T) (hb : ∀ k, Continuous (b k)) (S : Fin 4 → R) :
    Continuous fun z => a' z * (∑ k, S k * b k z + (T z * a z - a z * T z) + t z * a z) :=
  ha'.mul (((continuous_finsetSum _ fun k _ => continuous_const.mul (hb k)).add
    ((hT.mul ha).sub (ha.mul hT))).add (ht.mul ha))

section Part

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {y : Y}

private theorem sliceTerm_congr (h : ∀ J, linearizationSymbol he u y ((2 : ℝ) • 0) 0 J =
    linearizationSymbol he' u' y ((2 : ℝ) • 0) 0 J) : sliceTerm u 0 he y = sliceTerm u' 0 he' y :=
  congrArg (fun L => tripleValue ∘L LinearMap.toContinuousLinearMap
    (L ∘ₗ LinearMap.inl ℝ _ _) ∘L valueTriple) (LinearMap.ext h)

/-- The commutators depend on the data near the point. -/
private theorem valueCommutator_congr {O : Set Y} (hO : IsOpen O) (hy : y ∈ O)
    (h : ∀ k, e k y = e' k y) (hu : sliceTerm u 0 he y = sliceTerm u' 0 he' y)
    {A A' : ℝ → Y → SpinorPair →L[ℝ] SpinorPair} (hA : ∀ t, ∀ z ∈ O, A t z = A' t z) :
    valueCommutator he u 1 A 0 y = valueCommutator he' u' 1 A' 0 y := by
  have h1 (k : Fin 4) : VortexSurface.pathDeriv e A 0 y (VortexSurface.unit k) =
      VortexSurface.pathDeriv e' A' 0 y (VortexSurface.unit k) := by
    refine (congrFun (VortexSurface.pathDeriv_congr (g := A') ?_) _).trans ?_
    · exact (continuous_snd.tendsto ((0 : ℝ), y)).eventually
        ((hO.mem_nhds hy : ∀ᶠ z in 𝓝 y, z ∈ O)) |>.mono fun p hp => hA _ _ hp
    · simp only [VortexSurface.pathDeriv, frameDeriv, h]
  simp only [valueCommutator, h1, hA 0 y hy, hu]

/-- The terms of order zero at turned values. -/
private theorem formMul_fieldTerm_formMul (s : ℝ) (n : Fin 3 → ℝ) (a φ q : ℍ[ℝ]) (W : SpinorPair) :
    formMul (star q) (VortexSurface.fieldTerm s n a φ (formMul q W)) =
      VortexSurface.fieldTerm s n a (q * φ) W := by
  refine VortexLine.pair_ext ?_ ?_
  · change (W.snd * star (φ * imQ n) + 0) * star q = W.snd * star (q * φ * imQ n) + 0
    simp only [star_mul, add_zero, mul_assoc]
  · change W.fst * q * (φ * imQ n) + _ = W.fst * (q * φ * imQ n) + _
    simp only [mul_assoc]
    rfl

end Part

private theorem turnedPart_eq_add {D : SliceDatum} (v w : D.Slice → Fin 3 → ℝ)
    (T : D.Slice → SpinorPair →L[ℝ] SpinorPair) (r : ℝ) (y : D.Slice) (W : SpinorPair) :
    D.turnedPart v w T r y W = D.turnedPart v w (fun _ => 0) r y W +
      formMul (star (VortexSurface.turnPath (v y) (w y) r))
        (T y (formMul (VortexSurface.turnPath (v y) (w y) r) W)) := by
  have h1 (A B M T : SpinorPair →L[ℝ] SpinorPair) : (A ∘L (B + T ∘L M)) W =
      (A ∘L (B + 0 ∘L M)) W + A (T (M W)) := by
    simp only [ContinuousLinearMap.comp_apply, add_apply, map_add, zero_apply, add_zero]
  exact h1 _ _ _ _

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

private theorem turnedPart_eq {s : V} {v w : Y → Fin 3 → ℝ} {T : Y → SpinorPair →L[ℝ] SpinorPair}
    {r : ℝ} {y : Y} {A : ℝ → Y → SpinorPair →L[ℝ] SpinorPair} {q : ℍ[ℝ]}
    (hA : turnForms (fun _ => v) w r = A) (hq : VortexSurface.turnPath (v y) (w y) r = q) :
    (P.datum s).turnedPart v w T r y = formMul (star q) ∘L
      (valueCommutator (P.isLocalFrameOn s) (P.datum s).field 1 A 0 y + T y ∘L A 0 y) := by
  subst hA hq
  rfl

section Turn

variable {X : Type*} [TopologicalSpace X] {γ : X → V} (hγ : Continuous γ)
include hγ

omit [ConnectedSpace Y] in
/-- Functions of a moving field, which depend on a further parameter. -/
private theorem continuous_comp_family {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {Ψ : ℝ × F → G} {O : Set (ℝ × F)} (hO : IsOpen O)
    (hΨ : ContDiffOn ℝ ∞ Ψ O) {q : V → Y → F}
    (hq : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, F) ∞ fun p : V × Y => q p.1 p.2)
    (h : ∀ x y, ∀ r ∈ Icc (0 : ℝ) 1, (r, q (γ x) y) ∈ O) :
    (Continuous fun p : (X × unitInterval) × Y => Ψ (p.1.2, q (γ p.1.1) p.2)) ∧
    ∀ k, Continuous fun p : (X × unitInterval) × Y => VortexSurface.pathDeriv (P.frame (γ p.1.1))
      (fun _ y => Ψ (p.1.2, q (γ p.1.1) y)) 0 p.2 (VortexSurface.unit k) := by
  have h1 : Continuous fun p : (X × unitInterval) × Y => (γ p.1.1, p.2) := by fun_prop
  have h2 : Continuous fun p : (X × unitInterval) × Y => ((p.1.2 : ℝ), q (γ p.1.1) p.2) :=
    (by fun_prop : Continuous fun p : (X × unitInterval) × Y => (p.1.2 : ℝ)).prodMk
      (hq.continuous.comp h1)
  have h3 (p : (X × unitInterval) × Y) : ((p.1.2 : ℝ), q (γ p.1.1) p.2) ∈ O := h _ _ _ p.1.2.2
  refine ⟨hΨ.continuousOn.comp_continuous h2 h3, fun k => ?_⟩
  have h4 : Continuous fun p : V × Y =>
      VortexSurface.pathDeriv (P.frame p.1) (fun _ => q p.1) 0 p.2 (VortexSurface.unit k) := by
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [pathDeriv_unit_zero, deriv_const]
      exact continuous_const
    · simp only [pathDeriv_unit_succ]
      exact (contMDiff_frameDeriv_family' (P.isLocalFrameOn 0) (P.contMDiff_frameMatrix 0) k
        hq).continuous
  have h5 : ContinuousOn (fderiv ℝ Ψ) O := hΨ.continuousOn_fderiv_of_isOpen hO (by simp)
  refine ((h5.comp_continuous h2 h3).clm_apply
    ((continuous_const (y := (0 : ℝ))).prodMk (h4.comp h1))).congr fun p => ?_
  have h6 : HasFDerivAt (fun x => Ψ (p.1.2, x)) (fderiv ℝ Ψ _ ∘L .inr ℝ ℝ F)
      (q (γ p.1.1) p.2) :=
    ((hΨ.contDiffAt (hO.mem_nhds (h3 p))).differentiableAt (by simp)).hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right _ _)
  have h7 := VortexSurface.pathDeriv_comp (e := P.frame (γ p.1.1)) (g := fun x => Ψ (p.1.2, x))
    (t := 0) (y := p.2) (f := fun _ => q (γ p.1.1))
    ((hq.comp (contMDiff_const.prodMk contMDiff_snd)).mdifferentiableAt (by simp))
    h6.differentiableAt (VortexSurface.unit k)
  rw [h7, h6.fderiv]
  rfl

variable {v w : V → Y → Fin 3 → ℝ}
  (hv : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => v p.1 p.2)
  (hw : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => w p.1 p.2)
  (h : ∀ x y, 0 < 1 + w (γ x) y ⬝ᵥ v (γ x) y)
include hv hw h

private theorem continuous_turnedPart {T : X → Y → SpinorPair →L[ℝ] SpinorPair}
    (hT : Continuous fun p : X × Y => T p.1 p.2) : Continuous fun p : (X × unitInterval) × Y =>
      (P.datum (γ p.1.1)).turnedPart (v (γ p.1.1)) (w (γ p.1.1)) (T p.1.1) p.1.2 p.2 := by
  obtain ⟨Φ, O, hO, hΦ, h1, h2⟩ := exists_turnPath_eq
  obtain ⟨M, hM⟩ := exists_formMul_eq
  have hq : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : V × Y => imQ (w p.1 p.2) * imQ (v p.1 p.2) :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (imQCLM.contMDiff.comp hw)
      (imQCLM.contMDiff.comp hv)
  have h3 (x : X) (y : Y) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (r, imQ (w (γ x) y) * imQ (v (γ x) y)) ∈ O := h2 _ _ (h x y) r hr
  obtain ⟨h4, h5⟩ := P.continuous_comp_family hγ hO (contDiffOn_affine hΦ hM)
    (q := fun s y => imQ (w s y) * imQ (v s y)) hq h3
  obtain ⟨h6, -⟩ := P.continuous_comp_family hγ hO (contDiffOn_affine hΦ
    (M := M ∘L starQuaternionCLM) (A := fun q => formMul (star q)) fun q => hM (star q))
    (q := fun s y => imQ (w s y) * imQ (v s y)) hq h3
  have h7 : Continuous fun p : (X × unitInterval) × Y => (γ p.1.1, p.2) := by fun_prop
  have h8 : Continuous fun p : (X × unitInterval) × Y => (p.1.1, p.2) := by fun_prop
  refine (continuous_turned h4 h6 (hT.comp h8) ((contMDiff_sliceTerm_datum P).continuous.comp h7) h5
    fun k => symbolBilin 1 (VortexSurface.unit k)).congr fun p => ?_
  have h9 : turnForms (fun _ => v (γ p.1.1)) (w (γ p.1.1)) p.1.2 =
      fun _ y => formMul (Φ (p.1.2, imQ (w (γ p.1.1) y) * imQ (v (γ p.1.1) y))) :=
    funext₂ fun _ _ => congrArg formMul (h1 _ _ _)
  exact (P.turnedPart_eq h9 (h1 _ _ _)).symm

/-- **The turned part of order zero** depends continuously on the data and the turn. -/
theorem exists_turnedPart (T : C(X, C(Y, SpinorPair →L[ℝ] SpinorPair))) :
    ∃ T' : C(X × unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair)), ∀ x r y,
      T' (x, r) y = (P.datum (γ x)).turnedPart (v (γ x)) (w (γ x)) (T x) r y :=
  ⟨ContinuousMap.curry ⟨_, P.continuous_turnedPart hγ hv hw h (T := fun x => T x)
    (by fun_prop)⟩, fun _ _ _ => rfl⟩

end Turn

/-- Nothing is turned at the beginning. -/
theorem turnedPart_zero (s : V) (v w : Y → Fin 3 → ℝ) (T : Y → SpinorPair →L[ℝ] SpinorPair)
    (y : Y) : (P.datum s).turnedPart v w T 0 y = T y := by
  have h1 : turnForms (fun _ => v) w 0 = fun _ (_ : Y) => .id ℝ SpinorPair :=
    funext₂ fun t y => (congrArg formMul (turnPath_zero _ _)).trans
      (ContinuousLinearMap.ext fun V => VortexLine.pair_ext (mul_one _) rfl)
  have h2 : formMul (star 1) = .id ℝ SpinorPair :=
    ContinuousLinearMap.ext fun V => VortexLine.pair_ext
      ((congrArg _ (star_one _)).trans (mul_one _)) rfl
  have h3 : valueCommutator (P.isLocalFrameOn s) (P.datum s).field 1
      (fun _ (_ : Y) => .id ℝ SpinorPair) 0 y = 0 := congrFun (congrFun valueCommutator_id 0) y
  refine (P.turnedPart_eq h1 (turnPath_zero _ _)).trans ?_
  rw [h3, h2]
  exact zero_add (T y)

/-- **The turned part of order zero** depends on the data near the point. -/
theorem turnedPart_congr {O : Set Y} (hO : IsOpen O) {s t : V}
    (h : ∀ y ∈ O, ∀ k, P.frame s k y = P.frame t k y) {v v' w w' : Y → Fin 3 → ℝ}
    (hv : ∀ y ∈ O, v y = v' y) (hw : ∀ y ∈ O, w y = w' y)
    {T T' : Y → SpinorPair →L[ℝ] SpinorPair} {y : Y} (hy : y ∈ O) (hT : T y = T' y) (r : ℝ) :
    (P.datum s).turnedPart v w T r y = (P.datum t).turnedPart v' w' T' r y := by
  have h1 : sliceTerm (P.datum s).field 0 (P.isLocalFrameOn s) y =
      sliceTerm (P.datum t).field 0 (P.isLocalFrameOn t) y := sliceTerm_congr fun J =>
    SeibergWitten.Cylinder.linearizationSymbol_of_identification
      (he := (P.datum t).isLocalFrameOn) (he' := (P.datum s).isLocalFrameOn)
      (isFrameIdentification_ofSet (hO := hO) fun y hy k => (h y hy k).symm)
      ⟨(P.datum t).contMDiff_field, (P.datum t).field_ne_zero⟩
      (fun y _ => (P.direction_datum s y).trans (P.direction_datum t y).symm) hy _ _ J
  have h2 (τ : ℝ) (z : Y) (hz : z ∈ O) : turnForms (fun _ => v) w r τ z =
      turnForms (fun _ => v') w' r τ z :=
    congrArg₂ (fun v w => formMul (VortexSurface.turnPath v w r)) (hv z hz) (hw z hz)
  refine (P.turnedPart_eq rfl rfl).trans (Eq.trans ?_ (P.turnedPart_eq rfl rfl).symm)
  rw [valueCommutator_congr hO hy (h y hy) h1 h2, h2 _ y hy, hv y hy, hw y hy, hT]

private theorem exists_forall_norm_le {W : Type*} [TopologicalSpace W] [CompactSpace W]
    {F : Type*} [NormedAddCommGroup F] {f : W → F} (hf : Continuous f) : ∃ C : ℝ, ∀ w, ‖f w‖ ≤ C :=
  (isCompact_univ.exists_bound_of_continuousOn hf.continuousOn).imp fun _ h w => h w (mem_univ w)

/-- **Turned equations at a pair** are nearly the equations at the pair with the turned spinor. -/
theorem exists_norm_turnedPart_sub_le {S : Set V} (hS : IsCompact S) {v w : V → Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => v p.1 p.2)
    (hw : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : V × Y => w p.1 p.2)
    (h : ∀ s ∈ S, ∀ y, 0 < 1 + w s y ⬝ᵥ v s y) : ∃ C : ℝ, ∀ s ∈ S, ∀ (r : unitInterval) (y : Y)
      {T : Y → SpinorPair →L[ℝ] SpinorPair} {n : Fin 3 → ℝ} {a φ : ℍ[ℝ]},
      (∀ W, T y W = VortexSurface.fieldTerm 1 n a φ W) → ∀ W,
        ‖(P.datum s).turnedPart (v s) (w s) T r y W -
          VortexSurface.fieldTerm 1 n a (VortexSurface.turnPath (v s y) (w s y) r * φ) W‖ ≤
            C * ‖W‖ := by
  have := isCompact_iff_compactSpace.1 hS
  obtain ⟨C, hC⟩ := exists_forall_norm_le (P.continuous_turnedPart (X := S) continuous_subtype_val
    hv hw (fun s => h s s.2) (T := fun _ _ => 0) continuous_const)
  refine ⟨C, fun s hs r y T n a φ hT W => ?_⟩
  have h1 : (P.datum s).turnedPart (v s) (w s) T r y W - VortexSurface.fieldTerm 1 n a
      (VortexSurface.turnPath (v s y) (w s y) r * φ) W =
        (P.datum s).turnedPart (v s) (w s) (fun _ => 0) r y W := by
    refine sub_eq_of_eq_add ((turnedPart_eq_add (D := P.datum s) (v s) (w s) T r y W).trans
      (congrArg (HAdd.hAdd _) ?_))
    exact (congrArg (formMul _) (hT _)).trans (formMul_fieldTerm_formMul 1 n a φ _ W)
  rw [h1]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hC ((⟨s, hs⟩, r), y)) W

end FurtherProofs.MonopoleKnot.DataPath
