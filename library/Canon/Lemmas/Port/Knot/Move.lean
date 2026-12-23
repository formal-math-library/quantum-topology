import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Moving a link by an ambient isotopy

An ambient isotopy carries a link to a link isotopic to it. A one-parameter group of
diffeomorphisms, for instance of translations, rotations or shears, is an ambient isotopy.
-/

noncomputable section

open scoped ContDiff

namespace Port

namespace AmbientIsotopy

lemma smooth_at (ψ : AmbientIsotopy) (t : ℝ) : ContDiff ℝ ∞ (ψ.toFun t) :=
  ψ.smooth.comp (contDiff_const.prodMk contDiff_id)

lemma smooth_inv_at (ψ : AmbientIsotopy) (t : ℝ) : ContDiff ℝ ∞ (ψ.invFun t) :=
  ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)

lemma injective_at (ψ : AmbientIsotopy) (t : ℝ) : Function.Injective (ψ.toFun t) :=
  Function.LeftInverse.injective (ψ.left_inv t)

/-- The isotopy built from a one-parameter group of diffeomorphisms. -/
def ofFlow (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (h0 : ∀ x, f 0 x = x)
    (hadd : ∀ s t x, f s (f t x) = f (s + t) x) : AmbientIsotopy where
  toFun := f
  invFun t := f (-t)
  smooth := hf
  smooth_inv := hf.comp (contDiff_fst.neg.prodMk contDiff_snd)
  left_inv t x := by rw [hadd, neg_add_cancel, h0]
  right_inv t x := by rw [hadd, add_neg_cancel, h0]
  map_zero := h0

end AmbientIsotopy

namespace Link

/-- The image of a link under the end of an ambient isotopy. -/
def move (L : Link) (ψ : AmbientIsotopy) : Link where
  numComponents := L.numComponents
  curve i t := ψ.toFun 1 (L.curve i t)
  smooth i := (ψ.smooth_at 1).comp (L.smooth i)
  periodic i t := congrArg (ψ.toFun 1) (L.periodic i t)
  deriv_ne_zero i t := by
    intro h
    refine L.deriv_ne_zero i t ?_
    have hd : DifferentiableAt ℝ (fun u => ψ.toFun 1 (L.curve i u)) t :=
      ((ψ.smooth_at 1).comp (L.smooth i)).differentiable (by simp) t
    have hc := (((ψ.smooth_inv_at 1).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt
    rw [h, map_zero] at hc
    simpa [Function.comp_def, ψ.left_inv] using hc.deriv
  eq_imp i j s t h := L.eq_imp i j s t (ψ.injective_at 1 h)

/-- A moved link is isotopic to the link itself. -/
lemma isIsotopic_move (L : Link) (ψ : AmbientIsotopy) : L.IsIsotopic (L.move ψ) :=
  ⟨Equiv.refl _, ψ, fun _ => .id, fun _ _ => rfl⟩

end Link

namespace Knot

/-- The image of a knot under the end of an ambient isotopy. -/
def move (K : Knot) (ψ : AmbientIsotopy) : Knot := ⟨K.1.move ψ, K.2⟩

/-- A moved knot is isotopic to the knot itself. -/
lemma isIsotopic_move (K : Knot) (ψ : AmbientIsotopy) : K.1.IsIsotopic (K.move ψ).1 :=
  K.1.isIsotopic_move ψ

end Knot

end Port
