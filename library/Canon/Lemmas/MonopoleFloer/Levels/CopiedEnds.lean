/-
Ends of coupled operators which are carried along copies of a slice.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovedTurns
import Canon.Lemmas.MonopoleFloer.Levels.MovingEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedFamilies
import Canon.Lemmas.SeibergWitten.VortexSurface.TwoTurns
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Ends which are carried along copies of a slice

The data of a slice move along a path of copies.  In each of them the one-forms are turned twice,
from a direction `k` to `f` and from `f` to `n`.  So the end of a coupled operator over the first
slice is carried to the others.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_carriedEnds`: **the carried ends.**
-/

open Manifold MeasureTheory MonopoleFloer Set
open FurtherProofs.InstantonKnot SeibergWitten SeibergWitten.VortexSurface UniformSpace
open ContinuousLinearMap (adjoint)
open scoped ContDiff Manifold Quaternion
open private exists_turnPath_eq from Canon.Lemmas.MonopoleFloer.Levels.TurnedFamilies
open private exists_formMul_eq from Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
open private mul_eq_one_of_formMul from Canon.Lemmas.MonopoleFloer.Levels.TurnedFields

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

section Turns

/-- Two turns of the one-forms, one after the other. -/
private def twoTurns (k f n : Fin 3 → ℝ) (r : ℝ) : ℍ[ℝ] :=
  VortexSurface.turnPath f n r * VortexSurface.turnPath k f r

private theorem norm_twoTurns {k f n : Fin 3 → ℝ} (h : 0 < 1 + f ⬝ᵥ k) (h' : 0 < 1 + n ⬝ᵥ f) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : ‖twoTurns k f n r‖ = 1 := by
  rw [twoTurns, norm_mul, norm_turnPath h hr, norm_turnPath h' hr, one_mul]

/-- Two turns are continuous. -/
private theorem continuous_twoTurns {X : Type*} [TopologicalSpace X] {k f n : X → Fin 3 → ℝ}
    (hk : Continuous k) (hf : Continuous f) (hn : Continuous n) (h : ∀ x, 0 < 1 + f x ⬝ᵥ k x)
    (h' : ∀ x, 0 < 1 + n x ⬝ᵥ f x) {r : X → ℝ} (hrc : Continuous r)
    (hr : ∀ x, r x ∈ Icc (0 : ℝ) 1) : Continuous fun x => twoTurns (k x) (f x) (n x) (r x) := by
  obtain ⟨Φ, O, hO, hΦ, h1, h2⟩ := exists_turnPath_eq
  have h3 {v w : X → Fin 3 → ℝ} (hv : Continuous v) (hw : Continuous w)
      (h : ∀ x, 0 < 1 + w x ⬝ᵥ v x) :
      Continuous fun x => VortexSurface.turnPath (v x) (w x) (r x) := by
    simp only [h1]
    exact hΦ.continuousOn.comp_continuous (hrc.prodMk
      ((imQCLM.continuous.comp hw).mul (imQCLM.continuous.comp hv))) fun x => h2 _ _ (h x) _ (hr x)
  exact (h3 hf hn h').mul (h3 hk hf h)

private theorem continuous_formMul : Continuous formMul := by
  obtain ⟨M, hM⟩ := exists_formMul_eq
  exact (M.continuous.add continuous_const).congr fun q => (hM q).symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

private theorem contMDiff_turnPath {v w : Y → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) (h : ∀ y, 0 < 1 + w y ⬝ᵥ v y) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => VortexSurface.turnPath (v y) (w y) r := by
  obtain ⟨Φ, O, hO, hΦ, h1, h2⟩ := exists_turnPath_eq
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ fun y => (r, imQ (w y) * imQ (v y)) :=
    contMDiff_const.prodMk_space (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (imQCLM.contMDiff.comp hw) (imQCLM.contMDiff.comp hv))
  simp only [h1]
  exact fun y => (hΦ.contDiffAt (hO.mem_nhds (h2 _ _ (h y) r hr))).contMDiffAt.comp y (h3 y)

variable {k f n : ℝ → Y → Fin 3 → ℝ}
  (hk : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => k p.1 p.2)
  (hf : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
  (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => n p.1 p.2)
  (hkf : ∀ (v : unitInterval) y, 0 < 1 + f v y ⬝ᵥ k v y)
  (hfn : ∀ (v : unitInterval) y, 0 < 1 + n v y ⬝ᵥ f v y)
include hk hf hn hkf hfn

private theorem contMDiff_twoTurns (v θ : unitInterval) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => twoTurns (k v y) (f v y) (n v y) θ := by
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun y : Y => ((v : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  exact contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (contMDiff_turnPath (hf.comp h1) (hn.comp h1) (hfn v) θ.2)
    (contMDiff_turnPath (hk.comp h1) (hf.comp h1) (hkf v) θ.2)

/-- The multiplications of the one-forms after both turns. -/
private theorem exists_multiplication :
    ∃ M M' : C(unitInterval × unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair)),
      (∀ v θ y, M (v, θ) y = formMul (twoTurns (k v y) (f v y) (n v y) θ)) ∧
        (∀ v θ y, M' (v, θ) y = formMul (star (twoTurns (k v y) (f v y) (n v y) θ))) ∧
          ∀ p, M' p * M p = 1 := by
  have h0 : Continuous fun p : (unitInterval × unitInterval) × Y => ((p.1.1 : ℝ), p.2) := by
    fun_prop
  have h1 : Continuous fun p : (unitInterval × unitInterval) × Y =>
      twoTurns (k p.1.1 p.2) (f p.1.1 p.2) (n p.1.1 p.2) p.1.2 :=
    continuous_twoTurns (hk.continuous.comp h0) (hf.continuous.comp h0) (hn.continuous.comp h0)
      (fun p => hkf p.1.1 p.2) (fun p => hfn p.1.1 p.2) (by fun_prop) fun p => p.1.2.2
  refine ⟨ContinuousMap.curry ⟨_, continuous_formMul.comp h1⟩,
    ContinuousMap.curry ⟨_, continuous_formMul.comp (continuous_star.comp h1)⟩, fun v θ y => rfl,
    fun v θ y => rfl, fun p => ?_⟩
  exact (mul_eq_one_of_formMul (fun y => norm_twoTurns (hkf p.1 y) (hfn p.1 y) p.2.2)
    (fun y => rfl) fun y => rfl).2

end Turns

/-- A left inverse of an equivalence is its inverse. -/
private theorem symm_eq_of_comp {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {N : S ≃L[ℝ] S}
    {A B : S →L[ℝ] S} (h : (N : S →L[ℝ] S) = A) (h' : B ∘L A = .id ℝ S) :
    (N.symm : S →L[ℝ] S) = B := by
  subst h
  refine ContinuousLinearMap.ext fun x => ?_
  have h5 := DFunLike.congr_fun h' (N.symm x)
  simpa using h5.symm

/-- Multiplications of the one-forms have multiplications as inverses. -/
private theorem SliceDatum.exists_formTurn {D : SliceDatum} {β : D.ZeroTerm}
    (hβ : (D.line (.const ℝ β)).IsInvertible) {q : D.Slice → ℍ[ℝ]}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) (hq1 : ∀ y, ‖q y‖ = 1)
    {M M' T T' : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)} (hM : ∀ y, M y = formMul (q y))
    (hMM : M' * M = 1) (hT : ∀ y, T' y = D.formPart q T y) :
    ∃ N : Completion (SmoothSection D.pairs) ≃L[ℝ] Completion (SmoothSection D.pairs),
      TakesOperator (-D.green β) (-D.green β) N (β - D.fieldTerm T') (β - D.fieldTerm T) ∧
        (N : D.ZeroTerm) = D.fieldTerm M ∧ (N.symm : D.ZeroTerm) = D.fieldTerm M' := by
  obtain ⟨N, h1, h2⟩ := exists_takesOperator_formPart hβ hq hq1 hM hT
  exact ⟨N, h2, h1, symm_eq_of_comp h1 ((fieldTerm_mul M' M).symm.trans
    ((congrArg D.fieldTerm hMM).trans fieldTerm_one))⟩

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : DataPath Y V) {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The operators which turn the one-forms. -/
private theorem exists_turns {γ : unitInterval → V} {β : ∀ v, (Q.datum (γ v)).ZeroTerm}
    (hi : ∀ v, ((Q.datum (γ v)).line (.const ℝ (β v))).IsInvertible)
    {q : unitInterval → unitInterval → Y → ℍ[ℝ]}
    (hq : ∀ v θ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (q v θ)) (hq1 : ∀ v θ y, ‖q v θ y‖ = 1)
    {T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))}
    {M M' T' : C(unitInterval × unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))}
    (hM : ∀ v θ y, M (v, θ) y = formMul (q v θ y)) (hMM : ∀ p, M' p * M p = 1)
    (hT' : ∀ v θ y, T' (v, θ) y = (Q.datum (γ v)).formPart (q v θ) (T v) y) :
    ∃ N : ∀ v, unitInterval → Completion (SmoothSection (Q.datum (γ v)).pairs) ≃L[ℝ]
        Completion (SmoothSection (Q.datum (γ v)).pairs),
      ∀ v θ, TakesOperator (-(Q.datum (γ v)).green (β v)) (-(Q.datum (γ v)).green (β v)) (N v θ)
        (β v - (Q.datum (γ v)).fieldTerm (T' (v, θ))) (β v - (Q.datum (γ v)).fieldTerm (T v)) ∧
      (N v θ : (Q.datum (γ v)).ZeroTerm) = (Q.datum (γ v)).fieldTerm (M (v, θ)) ∧
      ((N v θ).symm : (Q.datum (γ v)).ZeroTerm) = (Q.datum (γ v)).fieldTerm (M' (v, θ)) := by
  have h1 (v θ : unitInterval) := SliceDatum.exists_formTurn (D := Q.datum (γ v)) (hi v) (hq v θ)
    (hq1 v θ) (hM v θ) (hMM (v, θ)) (hT' v θ)
  choose N h1 using h1
  exact ⟨N, h1⟩

/-- The carried ends if these operators are given. -/
private theorem exists_ends {γ : unitInterval → V} (t : V) {β : ∀ v, (Q.datum (γ v)).ZeroTerm}
    (hβ : Continuous fun v =>
      (Q.sliceChange (γ v) t).arrowCongr (Q.sliceChange (γ v) t) (β v))
    {T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))}
    {M M' T' : C(unitInterval × unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))}
    (hT0 : ∀ v, T' (v, 0) = T v) (hs : ∀ v θ : unitInterval,
      adjoint (β v - (Q.datum (γ v)).fieldTerm (T' (v, θ))) =
        β v - (Q.datum (γ v)).fieldTerm (T' (v, θ)))
    {N : ∀ v, unitInterval → Completion (SmoothSection (Q.datum (γ v)).pairs) ≃L[ℝ]
        Completion (SmoothSection (Q.datum (γ v)).pairs)}
    (hN : ∀ v θ, TakesOperator (-(Q.datum (γ v)).green (β v))
      (-(Q.datum (γ v)).green (β v)) (N v θ) (β v - (Q.datum (γ v)).fieldTerm (T' (v, θ)))
        (β v - (Q.datum (γ v)).fieldTerm (T v)) ∧
      (N v θ : (Q.datum (γ v)).ZeroTerm) = (Q.datum (γ v)).fieldTerm (M (v, θ)) ∧
      ((N v θ).symm : (Q.datum (γ v)).ZeroTerm) = (Q.datum (γ v)).fieldTerm (M' (v, θ)))
    (hn : ∀ v y W, ‖M (v, 1) y W‖ = ‖W‖)
    {L : ∀ v, Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃ₗᵢ[ℝ]
      Completion (SmoothSection (Q.datum (γ v)).pairs)} (hL₀ : ∀ x, L 0 x = x)
    (hL : ∀ v, TakesOperator (-(Q.datum (γ 0)).green (β 0))
      (-(Q.datum (γ v)).green (β v)) (L v).toContinuousLinearEquiv
        (β 0 - (Q.datum (γ 0)).fieldTerm (T 0)) (β v - (Q.datum (γ v)).fieldTerm (T v)))
    (hLc : ∀ x, Continuous fun v => Q.sliceChange (γ v) t (L v x))
    (hLc' : ∀ x, Continuous fun v => (L v).symm (Q.sliceChange t (γ v) x))
    {a : MovedEnd H (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    (ha : ∀ θ : unitInterval, a.terms θ = β 0 - (Q.datum (γ 0)).fieldTerm (T' (0, θ))) :
    ∃ (U : ∀ v, unitInterval → Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
        Completion (SmoothSection (Q.datum (γ v)).pairs))
      (e : ∀ v, MovedEnd H (Completion (SmoothSection (Q.datum (γ v)).pairs))),
      e 0 = a ∧ (∀ v, CarriesEnd (-(Q.datum (γ 0)).green (β 0))
        (-(Q.datum (γ v)).green (β v)) (U v) (e 0) (e v)) ∧
      (∀ x, Continuous fun v => Q.sliceChange (γ v) t (U v 1 x)) ∧
      (∀ x, Continuous fun v => (U v 1).symm (Q.sliceChange t (γ v) x)) ∧
      (Continuous fun y : unitInterval × unitInterval => (Q.sliceChange (γ y.1) t).arrowCongr
        (Q.sliceChange (γ y.1) t) (adjoint ((e y.1).terms y.2))) ∧
      (∀ v, (e v).start = β v - (Q.datum (γ v)).fieldTerm (T v)) ∧
      (∀ v θ, (e v).terms θ = β v - (Q.datum (γ v)).fieldTerm (T' (v, θ))) ∧
      ∀ v x, U v 1 x = (Q.datum (γ v)).fieldTerm (M' (v, 1))
        (L v ((Q.datum (γ 0)).fieldTerm (M (0, 1)) x)) := by
  let P (v : unitInterval) : Path (T v) (T' (v, 1)) :=
    ⟨⟨fun θ => T' (v, θ), by fun_prop⟩, hT0 v, rfl⟩
  have h1 := Q.continuous_partPath t hβ (T := P) T'.continuous
  have h2 (v θ : unitInterval) := (hN v θ).1
  have h3 (v : unitInterval) (x) : ‖N v 1 x‖ = ‖x‖ := by
    have h3 := DFunLike.congr_fun (hN v 1).2.1 x
    exact (congrArg norm h3).trans (SliceDatum.norm_fieldTerm (hn v) x)
  have h4 (v : unitInterval) (x) : (Q.datum t).fieldTerm (M (v, 1)) (Q.sliceChange (γ v) t x) =
      Q.sliceChange (γ v) t (N v 1 x) :=
    (Q.fieldTerm_sliceChange (γ v) t _ x).trans
      (congrArg _ (DFunLike.congr_fun (hN v 1).2.1 x).symm)
  have h5 (v : unitInterval) (x) : (Q.datum t).fieldTerm (M' (v, 1)) (Q.sliceChange (γ v) t x) =
      Q.sliceChange (γ v) t ((N v 1).symm x) :=
    (Q.fieldTerm_sliceChange (γ v) t _ x).trans
      (congrArg _ (DFunLike.congr_fun (hN v 1).2.2 x).symm)
  have h6 : Continuous fun v : unitInterval => (v, (1 : unitInterval)) := by fun_prop
  have h7 := (Q.datum t).fieldTerm.continuous.comp (M.continuous.comp h6)
  have h8 := (Q.datum t).fieldTerm.continuous.comp (M'.continuous.comp h6)
  have h9 (k) : Continuous fun v => (L v).symm ((Q.sliceChange (γ v) t).symm k) :=
    (hLc' k).congr fun v => congrArg (L v).symm
      (DFunLike.congr_fun (Q.symm_sliceChange t (γ v)) k).symm
  have h10 (v : unitInterval) : β v - (Q.datum (γ v)).fieldTerm (T' (v, 0)) =
      β v - (Q.datum (γ v)).fieldTerm (T v) :=
    congrArg (fun T => β v - (Q.datum (γ v)).fieldTerm T) (hT0 v)
  have h11 := exists_carriesEnd (S := fun v =>
    Completion (SmoothSection (Q.datum (γ v)).pairs)) (G := fun v => -(Q.datum (γ v)).green (β v))
    (A := fun v => Q.sliceChange (γ v) t)
    (b := fun v θ => β v - (Q.datum (γ v)).fieldTerm (T' (v, θ))) hs h10 h1 (N := N) h2
    h3 h4 h7 h5 h8 hL₀ hL hLc h9 ha
  obtain ⟨U, e, k1, k2, k3, k4, k5, k6, k7, k8⟩ := h11
  refine ⟨U, e, k1, k2, k3, fun k => (k4 k).congr fun v => congrArg (U v 1).symm
    (DFunLike.congr_fun (Q.symm_sliceChange t (γ v)) k), k5, k6, k7, fun v x => ?_⟩
  have k9 := DFunLike.congr_fun (hN 0 1).2.1 x
  exact (k8 v x).trans ((DFunLike.congr_fun (hN v 1).2.2 _).trans
    (congrArg (fun x => (Q.datum (γ v)).fieldTerm (M' (v, 1)) (L v x)) k9))

/-- The parts of order zero along a path of data. -/
private theorem exists_part {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) {k f n : ℝ → Y → Fin 3 → ℝ}
    (hk : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => k p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => n p.1 p.2)
    {c : ℝ} (hc : 0 < c) (hkf : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, c ≤ 1 + f v y ⬝ᵥ k v y)
    (hfn : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, c ≤ 1 + n v y ⬝ᵥ f v y)
    (T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))) :
    ∃ T' : C(unitInterval × unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair)),
      ∀ (v θ : unitInterval) y, T' (v, θ) y = (Q.datum (γ v)).formPart
        (fun y => twoTurns (k v y) (f v y) (n v y) θ) (T v) y := by
  have h1 := (Q.comp hγ).exists_formPart_turnPath (X := unitInterval) (γ := fun v => (v : ℝ))
    continuous_subtype_val hk hf hn hc (fun v => hkf v v.2) (fun v => hfn v v.2) T
  exact h1

/-- Nothing is turned at the beginning. -/
private theorem formPart_twoTurns_zero (s : V) (k f n : Y → Fin 3 → ℝ)
    (T : Y → SpinorPair →L[ℝ] SpinorPair) (y : Y) :
    (Q.datum s).formPart (fun y => twoTurns (k y) (f y) (n y) 0) T y = T y := by
  have h1 : (fun y => twoTurns (k y) (f y) (n y) 0) =
      fun y => VortexSurface.turnPath (k y) (n y) 0 := funext fun y => by
    rw [twoTurns, turnPath_zero, turnPath_zero, turnPath_zero, one_mul]
  exact (congrArg (fun q => (Q.datum s).formPart q T y) h1).trans (Q.turnedPart_zero s k n T y)

/-- At the ends of the path the two turns are one. -/
private theorem formPart_twoTurns (s : V) {k f n : Y → Fin 3 → ℝ} (h : ∀ y, k y = n y ∨ f y = n y)
    (h1 : ∀ y, 0 < 1 + n y ⬝ᵥ f y) (T : Y → SpinorPair →L[ℝ] SpinorPair) (θ : unitInterval)
    (y : Y) :
    (Q.datum s).formPart (fun y => twoTurns (k y) (f y) (n y) θ) T y =
      (Q.datum s).turnedPart k n T θ y := by
  have h2 : (fun y => twoTurns (k y) (f y) (n y) θ) =
      fun y => VortexSurface.turnPath (k y) (n y) θ :=
    funext fun y => turnPath_mul_turnPath (h y) (h1 y) θ.2
  exact (congrArg (fun q => (Q.datum s).formPart q T y) h2).trans
    (congrFun (SliceDatum.turnedPart_eq_formPart (D := Q.datum s) k n T θ) y).symm

/-- **Ends which are carried along copies** `L v` of the slices, while the one-forms are turned from
`k v` by `f v` to `n v`. -/
theorem exists_carriedEnds {γ : ℝ → V} (hγ : ContDiff ℝ ∞ γ) (t : V)
    {β : ∀ v : unitInterval, (Q.datum (γ v)).ZeroTerm} (hβ : Continuous fun v : unitInterval =>
      (Q.sliceChange (γ v) t).arrowCongr (Q.sliceChange (γ v) t) (β v))
    (hi : ∀ v : unitInterval, ((Q.datum (γ v)).line (.const ℝ (β v))).IsInvertible)
    (hs : ∀ v : unitInterval, (β v).toLinearMap.IsSymmetric) {k f n : ℝ → Y → Fin 3 → ℝ}
    (hk : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => k p.1 p.2)
    (hf : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => f p.1 p.2)
    (hn : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => n p.1 p.2)
    {c : ℝ} (hc : 0 < c) (hkf : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, c ≤ 1 + f v y ⬝ᵥ k v y)
    (hfn : ∀ v ∈ Icc (0 : ℝ) 1, ∀ y, c ≤ 1 + n v y ⬝ᵥ f v y)
    (h₀₁ : ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ y, k v y = n v y ∨ f v y = n v y)
    {T : C(unitInterval, C(Y, SpinorPair →L[ℝ] SpinorPair))} (hT : ∀ v : unitInterval,
      adjoint (β v - (Q.datum (γ v)).fieldTerm (T v)) = β v - (Q.datum (γ v)).fieldTerm (T v))
    {L : ∀ v : unitInterval, Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃ₗᵢ[ℝ]
      Completion (SmoothSection (Q.datum (γ v)).pairs)} (hL₀ : ∀ x, L 0 x = x)
    (hL : ∀ v : unitInterval, TakesOperator (-(Q.datum (γ 0)).green (β 0))
      (-(Q.datum (γ v)).green (β v)) (L v).toContinuousLinearEquiv
        (β 0 - (Q.datum (γ 0)).fieldTerm (T 0)) (β v - (Q.datum (γ v)).fieldTerm (T v)))
    (hLc : ∀ x, Continuous fun v : unitInterval => Q.sliceChange (γ v) t (L v x))
    (hLc' : ∀ x, Continuous fun v : unitInterval => (L v).symm (Q.sliceChange t (γ v) x))
    {a : MovedEnd H (Completion (SmoothSection (Q.datum (γ 0)).pairs))}
    (ha : ∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
      a.terms θ = β 0 - (Q.datum (γ 0)).fieldTerm T' ∧
        ∀ y, T' y = (Q.datum (γ 0)).turnedPart (k 0) (n 0) (T 0) θ y) :
    ∃ (U : ∀ v : unitInterval, unitInterval → Completion (SmoothSection (Q.datum (γ 0)).pairs) ≃L[ℝ]
        Completion (SmoothSection (Q.datum (γ v)).pairs))
      (e : ∀ v : unitInterval, MovedEnd H (Completion (SmoothSection (Q.datum (γ v)).pairs))),
      e 0 = a ∧ (∀ v : unitInterval, CarriesEnd (-(Q.datum (γ 0)).green (β 0))
        (-(Q.datum (γ v)).green (β v)) (U v) (e 0) (e v)) ∧
      (∀ x, Continuous fun v : unitInterval => Q.sliceChange (γ v) t (U v 1 x)) ∧
      (∀ x, Continuous fun v : unitInterval => (U v 1).symm (Q.sliceChange t (γ v) x)) ∧
      (Continuous fun y : unitInterval × unitInterval => (Q.sliceChange (γ y.1) t).arrowCongr
        (Q.sliceChange (γ y.1) t) (adjoint ((e y.1).terms y.2))) ∧
      (∀ v : unitInterval, (e v).start = β v - (Q.datum (γ v)).fieldTerm (T v)) ∧
      (∀ θ : unitInterval, ∃ T' : C(Y, SpinorPair →L[ℝ] SpinorPair),
        (e 1).terms θ = β 1 - (Q.datum (γ 1)).fieldTerm T' ∧
          ∀ y, T' y = (Q.datum (γ 1)).turnedPart (k 1) (n 1) (T 1) θ y) ∧
      ∀ v : unitInterval, ∃ M₀ M₁ : C(Y, SpinorPair →L[ℝ] SpinorPair),
        (∀ y, M₀ y = formMul (VortexSurface.turnPath (k 0 y) (n 0 y) 1)) ∧
        (∀ y, M₁ y = formMul (star (VortexSurface.turnPath (f v y) (n v y) 1 *
          VortexSurface.turnPath (k v y) (f v y) 1))) ∧
        ∀ x, U v 1 x = (Q.datum (γ v)).fieldTerm M₁ (L v ((Q.datum (γ 0)).fieldTerm M₀ x)) := by
  have h1 (v : unitInterval) (y : Y) : 0 < 1 + f v y ⬝ᵥ k v y := hc.trans_le (hkf v v.2 y)
  have h2 (v : unitInterval) (y : Y) : 0 < 1 + n v y ⬝ᵥ f v y := hc.trans_le (hfn v v.2 y)
  have hq := contMDiff_twoTurns hk hf hn h1 h2
  have hq1 (v θ : unitInterval) (y : Y) : ‖twoTurns (k v y) (f v y) (n v y) θ‖ = 1 :=
    norm_twoTurns (h1 v y) (h2 v y) θ.2
  refine (Q.exists_part hγ hk hf hn hc hkf hfn T).elim fun T' hT' => ?_
  refine (exists_multiplication hk hf hn h1 h2).elim fun M hM => hM.elim fun M' hM => ?_
  refine (Q.exists_turns hi hq hq1 hM.1 hM.2.2 hT').elim fun N hN => ?_
  have h3 (v : unitInterval) : T' (v, 0) = T v := ContinuousMap.ext fun y =>
    (hT' v 0 y).trans (Q.formPart_twoTurns_zero (γ v) (k v) (f v) (n v) (T v) y)
  have h4 (v θ : unitInterval) := SliceDatum.adjoint_formPart (D := Q.datum (γ v)) (hi v) (hs v)
    (hq v θ) (hq1 v θ) (hT' v θ) (hT v)
  have h5 (v : unitInterval) (y : Y) (W : SpinorPair) : ‖M (v, 1) y W‖ = ‖W‖ := by
    rw [hM.1, norm_formMul (hq1 v 1 y)]
  have h6 (v : unitInterval) (hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1) (θ : unitInterval) (y : Y) :
      T' (v, θ) y = (Q.datum (γ v)).turnedPart (k v) (n v) (T v) θ y :=
    (hT' v θ y).trans (Q.formPart_twoTurns (γ v) (h₀₁ v hv) (h2 v) (T v) θ y)
  have h7 (θ : unitInterval) : a.terms θ =
      β 0 - (Q.datum (γ (0 : unitInterval))).fieldTerm (T' (0, θ)) := by
    obtain ⟨T₁, e1, e2⟩ := ha θ
    have e3 : T₁ = T' (0, θ) := ContinuousMap.ext fun y => (e2 y).trans (h6 0 (.inl rfl) θ y).symm
    exact e3 ▸ e1
  have h8 (y : Y) : M (0, 1) y = formMul (VortexSurface.turnPath (k 0 y) (n 0 y) 1) :=
    (hM.1 0 1 y).trans (congrArg formMul (turnPath_mul_turnPath (h₀₁ 0 (.inl rfl) y) (h2 0 y)
      (right_mem_Icc.2 zero_le_one)))
  refine (Q.exists_ends t hβ h3 h4 hN h5 hL₀ hL hLc hLc' h7).elim fun U h => h.elim fun e h => ?_
  exact ⟨U, e, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun θ => ⟨T' (1, θ), h.2.2.2.2.2.2.1 1 θ, h6 1 (.inr rfl) θ⟩,
    fun v => ⟨M (0, 1), M' (v, 1), h8, hM.2.1 v 1, h.2.2.2.2.2.2.2 v⟩⟩

end DataPath

end FurtherProofs.MonopoleKnot
