/-
The connections which correspond to each other for isomorphisms of pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedPairs

/-!
# The base of an isomorphism of pairs

Isomorphisms of pairs which carry gradients also carry the connections.  So they are determined by
what they do to the variations, also if other one-forms perturb the equations.

## Main result

* `FurtherProofs.MonopoleKnot.PairIso.CarriesGradient.eq_of_variation`
-/

open Manifold MonopoleFloer SeibergWitten SeibergWitten.LargeField Set
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot.PairIso.CarriesGradient

variable {Y Y' : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q r : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {e' : Fin 3 → (x : Y') → TangentSpace (𝓡 3) x}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (x : Y') → TangentSpace (𝓡 3) x}
  {q' r' : MonopoleFloer.Field Y' → MonopoleFloer.Field Y'} {F F' : PairIso Y Y'}

/-- The Dirac operators of constant spinors correspond to each other. -/
private theorem dirac_base (h : F.CarriesGradient he u q he' u' q') (hq : ∀ x, (q x).2 = 0)
    (hq' : ∀ x, (q' x).2 = 0) (p : ℍ[ℝ]) (y : Y') :
    dirac he' u' y (F.base y) (F.spinor y p) (fun i => frameDeriv e' i (fun y => F.spinor y p) y) =
      F.spinor y (dirac he u (F.map y) 0 p fun i => frameDeriv e i (fun _ => p) (F.map y)) := by
  have h3 := congrFun (congrArg Prod.snd (h.gradient_pair (0, fun _ => p)
    ⟨contMDiff_const, contMDiff_const⟩)) y
  have h4 : -dirac he' u' y (F.form y 0 + F.base y) (F.spinor y p + 0)
      (fun i => frameDeriv e' i (fun y => F.spinor y p + 0) y) +
        (q' (F.pair (0, fun _ => p))).2 y = F.spinor y (-dirac he u (F.map y) 0 p
          (fun i => frameDeriv e i (fun _ => p) (F.map y)) + (q (0, fun _ => p)).2 (F.map y)) := h3
  simpa [hq, hq'] using h4

/-- **The variations determine an isomorphism** of pairs which carries gradients. -/
theorem eq_of_variation (h : F.CarriesGradient he u q he' u' q')
    (h' : F'.CarriesGradient he u r he' u' r') (hq : ∀ x, (q x).2 = 0) (hq' : ∀ x, (q' x).2 = 0)
    (hr : ∀ x, (r x).2 = 0) (hr' : ∀ x, (r' x).2 = 0) (hu' : ∀ x, u' x ≠ 0) (hm : F.map = F'.map)
    (hf : F.form = F'.form) (hs : F.spinor = F'.spinor) : F = F' := by
  obtain ⟨m, f, s, b⟩ := F
  obtain ⟨m', f', s', b'⟩ := F'
  dsimp only at hm hf hs
  subst hm hf hs
  congr 1
  funext y
  have h1 : dirac he' u' y (b y) (s y 1) (fun i => frameDeriv e' i (fun y => s y 1) y) =
      dirac he' u' y (b' y) (s y 1) fun i => frameDeriv e' i (fun y => s y 1) y :=
    (h.dirac_base hq hq' 1 y).trans (h'.dirac_base hr hr' 1 y).symm
  rw [← add_sub_cancel (b' y) (b y), dirac_add_form, sub_eq_self, smul_eq_zero_iff_right
    (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_eq_zero, mul_eq_zero] at h1
  have h2 : imQ (direction he' u' y) ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [norm_imQ (dotProduct_direction_self he' u' (hu' y))])
  have h3 := congrArg imVec
    ((h1.resolve_right h2).resolve_right ((s y).map_ne_zero_iff.2 one_ne_zero))
  exact sub_eq_zero.1 ((imVec_imQ _).symm.trans (h3.trans (map_zero imVecCLM)))

end FurtherProofs.MonopoleKnot.PairIso.CarriesGradient
