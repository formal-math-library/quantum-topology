/-
The monopoles of a datum pulled back along an identification of pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Data

/-!
# The monopoles of a datum pulled back

Composition with the identification is a bijection between the monopoles of the datum pulled back
and those of the datum.  It carries degrees to degrees, so it carries centres to centres and
shifts the classes against centres by half their difference.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.Data.zeroEquiv`: the bijection.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.relClass_zeroEquiv`: the classes.
* `SeibergWitten.TorsionSide.EndMatching.isCentre_homologyEquiv`: the centres.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide

open Cylinder

variable {E M : TorusManifold} {G : EndMatching E M}
  {L : Fin M.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)} (hL : G.IsLinear L)
  {n : ℕ} {b : Basis (Fin n) ℤ M.H} (d : M.Data b)

namespace TorusManifold.Data

/-- The degree of a field of the datum pulled back. -/
theorem degree_pullback {u : E.Field}
    (hu : IsEndField (d.pullback G hL).isFrame (d.pullback G hL).endField u) (l : Fin n) :
    (d.pullback G hL).degree u l = d.degree (pushField G.diffeo u) l :=
  d.degree_pullFrame G.preserves hu l

/-- The monopoles of all fields correspond. -/
def solutionEquiv :
    EndSolution (d.pullback G hL).isFrame (d.pullback G hL).endField (d.pullback G hL).form
        (d.pullback G hL).reference ≃
      EndSolution d.isFrame d.endField d.form d.reference where
  toFun p := ⟨(pushField G.diffeo p.1.1, p.1.2 ∘ G.diffeo.symm),
    d.isEndField_pushField p.2.1, d.isEndMonopole_pushField p.2.1 p.2.2⟩
  invFun q := ⟨(pushField G.diffeo.symm q.1.1, q.1.2 ∘ G.diffeo),
    isEndField_pushField_symm (d.mfderiv_pullFrame G.diffeo) q.2.1,
    isEndMonopole_pushField_symm (d.mfderiv_pullFrame G.diffeo) ⟨_, q.2.1⟩
      (fun x i j => (d.pullForm_apply G.diffeo _ x i j).trans
        (by rw [pushField_pushField_symm]))
      d.contMDiff_reference q.2.2⟩
  left_inv p := Subtype.ext (Prod.ext (pushField_symm_pushField p.1.1)
    (funext fun x => congrArg p.1.2 (G.diffeo.symm_apply_apply x)))
  right_inv q := Subtype.ext (Prod.ext (pushField_pushField_symm q.1.1)
    (funext fun y => congrArg q.1.2 (G.diffeo.apply_symm_apply y)))

/-- Conjugate monopoles correspond. -/
theorem isConjugate_solutionEquiv (p q : EndSolution (d.pullback G hL).isFrame
    (d.pullback G hL).endField (d.pullback G hL).form (d.pullback G hL).reference) :
    IsConjugate (d.pullback G hL).isFrame p.1 q.1 ↔
      IsConjugate d.isFrame (d.solutionEquiv hL p).1 (d.solutionEquiv hL q).1 := by
  constructor
  · exact fun h => isConjugate_pushField_symm (F := G.diffeo.symm) (he' := d.isFrame)
      (mfderiv_symm_of_diffeomorph (d.mfderiv_pullFrame G.diffeo)) h
  · intro h
    have h' : IsConjugate (d.pullback G hL).isFrame
        ((d.solutionEquiv hL).symm (d.solutionEquiv hL p)).1
        ((d.solutionEquiv hL).symm (d.solutionEquiv hL q)).1 :=
      isConjugate_pushField_symm (d.mfderiv_pullFrame G.diffeo) h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'

/-- **The monopoles correspond.** -/
def zeroEquiv : (d.pullback G hL).Zero ≃ d.Zero :=
  Quot.congr (d.solutionEquiv hL) (d.isConjugate_solutionEquiv hL)

/-- **The classes correspond**, shifted by half the difference of the centres. -/
theorem relClass_zeroEquiv {mE : E.H} (hE : E.IsCentre mE) {mM s : M.H} (hM : M.IsCentre mM)
    (hs : G.homologyEquiv mE = mM + 2 • s) (z : (d.pullback G hL).Zero) :
    d.relClass mM (d.zeroEquiv hL z) = s + G.homologyEquiv ((d.pullback G hL).relClass mE z) := by
  refine b.ext_elem fun l => ?_
  show b.coord l (d.relClass mM (d.zeroEquiv hL z)) = b.coord l (_ + _)
  rw [map_add]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add]
  have hu := (d.pullback G hL).isEndField_zeroField z
  have h1 := hM.coord_fieldClass d (d.isEndField_zeroField (d.zeroEquiv hL z)) l
  have h2 : (b.coord l (G.homologyEquiv ((d.pullback G hL).relClass mE z)) : ℝ) =
      (d.pullback G hL).degree ((d.pullback G hL).zeroField z) l -
        (b.coord l (G.homologyEquiv mE) : ℝ) / 2 := hE.coord_fieldClass (d.pullback G hL) hu l
  have h3 : d.degree (d.zeroField (d.zeroEquiv hL z)) l =
      d.degree (pushField G.diffeo ((d.pullback G hL).zeroField z)) l := by
    have he : d.zeroEquiv hL z = Quot.mk _ (d.solutionEquiv hL (Quot.out z)) := by
      conv_lhs => rw [← Quot.out_eq z]
      rfl
    rw [he, d.degree_zeroField]
    rfl
  rw [show d.relClass mM (d.zeroEquiv hL z) =
    d.fieldClass mM (d.zeroField (d.zeroEquiv hL z)) from rfl, h1, h2, h3,
    d.degree_pullback hL hu, hs, map_add, map_nsmul, Int.cast_add, nsmul_eq_mul, Int.cast_mul]
  push_cast
  ring

end TorusManifold.Data

include hL in
/-- **Centres correspond.** -/
theorem EndMatching.isCentre_homologyEquiv {m : E.H} (hm : E.IsCentre m) :
    M.IsCentre (G.homologyEquiv m) := by
  intro k c d u hu l
  obtain ⟨t, ht⟩ := hm _ (d.pullback G hL) (TorusManifold.pushField G.diffeo.symm u)
    (TorusManifold.isEndField_pushField_symm (d.mfderiv_pullFrame G.diffeo) hu) l
  rw [d.degree_pullback hL
    (TorusManifold.isEndField_pushField_symm (d.mfderiv_pullFrame G.diffeo) hu),
    TorusManifold.pushField_pushField_symm] at ht
  exact ⟨t, ht⟩

end SeibergWitten.TorsionSide

end
