/-
The couplings of ends which are carried along copies.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TurnedFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedLegs
import Canon.Lemmas.SeibergWitten.VortexSurface.CopiedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.TwoTurns

/-!
# Couplings which are carried along copies

An end is carried along isometric copies of a slice, in coordinates which have been turned before
and are turned back afterwards.  Then its coupling is carried by an isometry of the square
integrable sections, and this takes test fields to the carried ones.

## Main results

* `FurtherProofs.MonopoleKnot.PairIso.compLpL_turnBack`: **test fields.**
* `FurtherProofs.MonopoleKnot.DataPath.exists_isometry_of_carriesEnd`: **couplings.**
-/

open MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot SeibergWitten Set UniformSpace
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold

open private contMDiff_turnPath from Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
open private exists_formMul_eq from Canon.Lemmas.SeibergWitten.VortexSurface.FormTurns
open private mul_eq_one_of_formMul from Canon.Lemmas.MonopoleFloer.Levels.TurnedFields

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

/-- The multiplications which turn one-forms back depend smoothly on the point. -/
private theorem exists_formMul_star {D : SliceDatum} {k n : D.Slice → Fin 3 → ℝ}
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (hkn : ∀ y, 0 < 1 + n y ⬝ᵥ k y) : ∃ A : C(D.Slice, SpinorPair →L[ℝ] SpinorPair),
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair →L[ℝ] SpinorPair) ∞ A ∧
        ∀ y, A y = formMul (star (VortexSurface.turnPath (k y) (n y) 1)) := by
  obtain ⟨M, hM⟩ := exists_formMul_eq
  have h1 := (contMDiff_turnPath (v := fun _ => k) (hk.comp contMDiff_snd) hn fun _ => hkn).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  have h2 := (M.contMDiff.comp (starQuaternionCLM.contMDiff.comp h1)).add
    (contMDiff_const (c := formMul 0))
  exact ⟨⟨_, h2.continuous⟩, h2, fun y => (hM _).symm⟩

namespace PairIso

variable {D D' : SliceDatum} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {q' : MonopoleFloer.Field D'.Slice → MonopoleFloer.Field D'.Slice}
  (hq : IsTame D.isLocalFrameOn D.field q) (hq' : IsTame D'.isLocalFrameOn D'.field q')
  {F : PairIso D.Slice D'.Slice}
  (h : F.CarriesGradient D.isLocalFrameOn D.field q D'.isLocalFrameOn D'.field q')
  (hF : IsIsometry (D := D.perturb hq) (D' := D'.perturb hq') F) {k n : D.Slice → Fin 3 → ℝ}
  (hk : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
  (hkn : ∀ y, 0 < 1 + n y ⬝ᵥ k y) {k' f' n' : D'.Slice → Fin 3 → ℝ}
  (hk' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k') (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n')
  (hkn' : ∀ y, 0 < 1 + n' y ⬝ᵥ k' y) (hfn' : ∀ y, 0 < 1 + n' y ⬝ᵥ f' y)
  (h' : ∀ y, k' y = n' y ∨ f' y = n' y) {M : C(D.Slice, SpinorPair →L[ℝ] SpinorPair)}
  (hM : ∀ y, M y = formMul (VortexSurface.turnPath (k y) (n y) 1))
  {M' : C(D'.Slice, SpinorPair →L[ℝ] SpinorPair)} (hM' : ∀ y, M' y = formMul (star
    (VortexSurface.turnPath (f' y) (n' y) 1 * VortexSurface.turnPath (k' y) (f' y) 1)))
include hk hn hkn hk' hn' hkn' hfn' h' hM hM'

/-- **Test fields** in turned coordinates correspond to each other. -/
theorem compLpL_turnBack {U : Completion (SmoothSection D.pairs) →L[ℝ]
      Completion (SmoothSection D'.pairs)}
    (hU : ∀ x, U x = D'.fieldTerm M' (sectionIso (D := D.perturb hq) (D' := D'.perturb hq') h hF
      (D.fieldTerm M x)))
    {V : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) :
    U.compLpL 2 volume (D.oppositePath 1 (turnBack (fun _ => k) n 1 V)) =
      D'.oppositePath 1 (turnBack (fun _ => k') n' 1 fun t y => F.value y (V t (F.map y))) := by
  refine (exists_formMul_star hk hn hkn).elim fun A hA =>
    (exists_formMul_star hk' hn' hkn').elim fun A' hA' => ?_
  have h1 : M * A = 1 :=
    (mul_eq_one_of_formMul (fun y => norm_turnPath (hkn y) (by simp)) hM hA.2).1
  have h2 (y) : M' y = formMul (star (VortexSurface.turnPath (k' y) (n' y) 1)) := by
    rw [hM', turnPath_mul_turnPath (h' y) (hfn' y) (by simp)]
  have h3 : M' = A' := ContinuousMap.ext fun y => (h2 y).trans (hA'.2 y).symm
  have h4 (x) : D.fieldTerm M (D.fieldTerm A x) = x :=
    (DFunLike.congr_fun (SliceDatum.fieldTerm_mul M A) x).symm.trans
      (h1 ▸ DFunLike.congr_fun SliceDatum.fieldTerm_one x)
  exact compLpL_oppositePath (D := D.perturb hq) (D' := D'.perturb hq') h hF hV hA.1 (h3 ▸ hA'.1)
    hA.2 h2 fun x => (hU _).trans (congrArg (fun x => D'.fieldTerm M' (sectionIso
      (D := D.perturb hq) (D' := D'.perturb hq') h hF x)) (h4 x))

end PairIso

/-- **The coupling of an end** which is carried along a copy. -/
theorem DataPath.exists_isometry_of_carriesEnd {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Q : DataPath Y W}
    {a b : W} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : IsTame (Q.datum a).isLocalFrameOn (Q.datum a).field q)
    (hq' : IsTame (Q.datum b).isLocalFrameOn (Q.datum b).field q') {F : PairIso Y Y}
    (h : F.CarriesGradient (Q.isLocalFrameOn a) (Q.datum a).field q (Q.isLocalFrameOn b)
      (Q.datum b).field q')
    (hF : PairIso.IsIsometry (D := (Q.datum a).perturb hq) (D' := (Q.datum b).perturb hq') F)
    {k n k' f' n' : Y → Fin 3 → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hkn : ∀ y, 0 < 1 + n y ⬝ᵥ k y)
    (hk' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ k') (hn' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n')
    (hkn' : ∀ y, 0 < 1 + n' y ⬝ᵥ k' y) (hfn' : ∀ y, 0 < 1 + n' y ⬝ᵥ f' y)
    (h' : ∀ y, k' y = n' y ∨ f' y = n' y) {M M' : C(Y, SpinorPair →L[ℝ] SpinorPair)}
    (hM : ∀ y, M y = formMul (VortexSurface.turnPath (k y) (n y) 1))
    (hM' : ∀ y, M' y = formMul (star
      (VortexSurface.turnPath (f' y) (n' y) 1 * VortexSurface.turnPath (k' y) (f' y) 1)))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : PathOperator (Completion (SmoothSection (Q.datum a).pairs))}
    {G' : PathOperator (Completion (SmoothSection (Q.datum b).pairs))}
    {U : unitInterval → Completion (SmoothSection (Q.datum a).pairs) ≃L[ℝ]
      Completion (SmoothSection (Q.datum b).pairs)}
    {s : MovedEnd H (Completion (SmoothSection (Q.datum a).pairs))}
    {t : MovedEnd H (Completion (SmoothSection (Q.datum b).pairs))} (hst : CarriesEnd G G' U s t)
    (hU : ∀ x, U 1 x = (Q.datum b).fieldTerm M' (PairIso.sectionIso (D := (Q.datum a).perturb hq)
      (D' := (Q.datum b).perturb hq') h hF ((Q.datum a).fieldTerm M x)))
    {T : FrameTurn Y} (hT : ∀ V r, T.pair V r = fun y => F.value y (V r (F.map y))) :
    ∃ I : Completion (SmoothSection (Q.datum a).pairs) ≃ₗᵢ[ℝ]
        Completion (SmoothSection (Q.datum b).pairs),
      (∀ V, IsTestField univ V → I.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        ((Q.datum a).oppositePath 1 (turnBack (fun _ => k) n 1 V)) =
          (Q.datum b).oppositePath 1 (turnBack (fun _ => k') n' 1 (T.pair V))) ∧
      t.n = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L s.n ∧
      t.n' = I.toContinuousLinearEquiv.toContinuousLinearMap ∘L s.n' := by
  refine ⟨⟨(U 1).toLinearEquiv, hst.norm_apply⟩, fun V hV => ?_, hst.n_eq, hst.n'_eq⟩
  exact (PairIso.compLpL_turnBack (D := Q.datum a) (D' := Q.datum b) hq hq' h hF hk hn hkn hk' hn'
    hkn' hfn' h' hM hM' (U := (U 1).toContinuousLinearMap) hU hV).trans (congrArg (fun V =>
      (Q.datum b).oppositePath 1 (turnBack (fun _ => k') n' 1 V)) (funext (hT V)).symm)

end FurtherProofs.MonopoleKnot
