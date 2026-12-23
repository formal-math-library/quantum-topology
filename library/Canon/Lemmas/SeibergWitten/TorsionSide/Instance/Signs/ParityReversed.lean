/-
Parities of fields along orientation reversing diffeomorphisms.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural
import Canon.Lemmas.SeibergWitten.TurnDefect.OrientationReversal
import Canon.Lemmas.SeibergWitten.TurnDefect.SimplyConnectedKernel

/-!
# The parity along a reversing diffeomorphism

A diffeomorphism which reverses the orientation carries the opposite of a positive frame to a
positive frame, so the parity of the image of a field is that of the field in the opposite frame.
On a simply connected manifold the kernel on forms and functions is a line, so this is minus the
parity.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.closedParity_pushField_reversing`: minus the parity.
-/

open scoped Manifold ContDiff
open Set Function Manifold Module
open SeibergWitten.Cylinder (scaledFrame)

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {Y Y' : TorusManifold}

/-- The opposite frame has the opposite orientation. -/
private theorem orientation_scaledFrame_neg {e : Fin 3 → Y.Field}
    (he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) E₃ ∞ (scaledFrame (-1) e) univ) {m : ℕ} (σ : Fin 3 ≃ Fin m)
    (x : Y.carrier) :
    ((he'.toBasisAt (mem_univ x)).reindex σ).orientation =
      -((he.toBasisAt (mem_univ x)).reindex σ).orientation := by
  refine (Basis.orientation_ne_iff_eq_neg _ _).1 fun h => ?_
  have h1 := det_frameMatrix_pos_of_orientation_eq he he' σ x h.symm
  have hm : frameMatrix he (scaledFrame (-1) e) x = (-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    show he.coeff j x ((-1 : ℝ) • e i x) = _
    rw [map_smul, he.coeff_self (mem_univ x) j i, Matrix.smul_apply, Matrix.one_apply]
  rw [hm, Matrix.det_smul, Matrix.det_one] at h1
  norm_num at h1

/-- **Along a reversing diffeomorphism of a simply connected manifold the parity changes.** -/
theorem closedParity_pushField_reversing [CompactSpace Y.carrier] [SimplyConnectedSpace Y.carrier]
    {e : Fin 3 → Y.Field} (he : IsLocalFrameOn (𝓡 3) E₃ ∞ e univ)
    (hpos : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = Y.orientation.toFun x)
    (Ψ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (hΨ : Y.orientation.Preserves (-Y'.orientation) Ψ) {X : Y.Field}
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier))
    (hX0 : ∀ x, X x ≠ 0) : Y'.closedParity (pushField Ψ X) = -Y.closedParity X := by
  have hcpt : CompactSpace Y'.carrier := Ψ.toHomeomorph.compactSpace
  have hn : IsLocalFrameOn (𝓡 3) E₃ ∞ (scaledFrame (-1) e) univ :=
    Cylinder.isLocalFrameOn_scaledFrame he (by norm_num)
  have hu : ∀ {Z : TorusManifold} {f : Fin 3 → Z.Field}
      (h : IsLocalFrameOn (𝓡 3) E₃ ∞ f univ),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, f 0 x⟩ : TangentBundle (𝓡 3) Z.carrier)) ∧
        ∀ x, f 0 x ≠ 0 :=
    fun h => ⟨contMDiff_totalSpace_of_isLocalFrameOn h 0,
      fun x => (h.linearIndependent (mem_univ x)).ne_zero 0⟩
  have hf := isLocalFrameOn_pushFrame Ψ hn
  have hfo : ∀ y, ((hf.toBasisAt (mem_univ y)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        Y'.orientation.toFun y := fun y => by
    have h1 := orientation_pushFrame (o := -Y.orientation) (o' := Y'.orientation)
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin Ψ (fun x => ?_) hn hf
      (fun x => ?_) y
    · exact h1
    · obtain ⟨A, hA, hAo⟩ := hΨ x
      refine ⟨A, hA, ?_⟩
      refine (congrArg (_root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (Ψ x))
        (finCongr A.finrank_eq)) (_root_.Orientation.map_neg A (Y.orientation.toFun x))).trans ?_
      refine (_root_.Orientation.reindex_neg _ _).trans ((congrArg Neg.neg hAo).trans ?_)
      exact neg_neg (Y'.orientation.toFun (Ψ x))
    · rw [orientation_scaledFrame_neg he hn _ x, hpos x]
      rfl
  have hdir : ∀ x, direction he X x = -direction hn X x := fun x => by
    funext i
    simp only [direction, Cylinder.coeff_scaledFrame (he := he) (by norm_num : (-1 : ℝ) ≠ 0),
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  rw [closedParity_eq_turnParity he hpos (hu he) hX hX0,
    closedParity_eq_turnParity hf hfo (hu hf) (contMDiff_pushField Ψ hX)
      (pushField_ne_zero Ψ hX0),
    ← turnParity_eq_of_diffeomorph finrank_euclideanSpace_fin hf hn
      (fun x i => (pushFrame_apply Ψ (scaledFrame (-1) e) i x).symm) (hu hf) (hu hn) _
      (fun y => dotProduct_direction_self hf _ (pushField_ne_zero Ψ hX0 y))
      (contMDiff_direction hn X hX hX0)
      (fun x => direction_eq_of_diffeomorph
        (fun x i => (pushFrame_apply Ψ (scaledFrame (-1) e) i x).symm)
        (fun z => (pushField_apply Ψ X z).symm) x),
    turnParity_neg_frame finrank_euclideanSpace_fin he hn (hu he) (hu hn)
      (contMDiff_direction hn X hX hX0) (fun x => dotProduct_direction_self hn X (hX0 x)),
    finrank_formKernel_eq_one finrank_euclideanSpace_fin he (hu he), Nat.cast_one,
    Int.negOnePow_one, neg_one_mul,
    turnParity_neg_field finrank_euclideanSpace_fin he (hu he) (contMDiff_direction hn X hX hX0)
      (contMDiff_direction he X hX hX0) hdir]

end SeibergWitten.TorsionSide.TorusManifold

end
