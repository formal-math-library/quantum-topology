/-
Loops in the thickened twice-punctured disc under self-maps that are joined to the identity.
-/
import Canon.Lemmas.Skein.TwicePuncturedDisc.PlaneShrink
import Mathlib.Topology.Homotopy.Basic

/-!
# Loops under self-maps of the thickened disc

A self-map of the thickened twice-punctured disc that is joined to the identity through maps of
the thickened disc into itself moves every loop within its free homotopy class.  Two such maps
are treated here, for loops given as continuous maps of the circle:

* `Skein.TwicePuncturedDisc.homotopic_of_eq_ofPlaneMap`, `homotopic_ofPlaneMap_comp`: the map
  `(x, t) ↦ (G (1, x), w t)`, where `G (u, ·)`, for `u` in `[0, 1]`, is a continuous family of
  maps of the plane that send the interior of the disc into itself and start from the identity.
  The homotopy moves the point of the plane along the family and the height along the segment
  from the new height to the old one; the change of heights `w` need not be continuous, since
  the image of the loop is given as a loop.
* `Skein.TwicePuncturedDisc.homotopic_of_eq_addHeight`, `homotopic_addHeight_comp`: the change of
  all heights by a constant, in any thickened space.

The file also records that two compact sets of a thickened space are separated in height by a
translation: `Skein.TwicePuncturedDisc.exists_forall_lt_add_height`.
-/

open scoped Manifold ContDiff
open Set Real Function TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- A point of the interior of the twice-punctured disc, read as a point of the plane and sent
back by `toDisc`, is the point itself. -/
theorem toDisc_coe (x : Opens.interior twicePuncturedDisc) :
    toDisc (x : EuclideanSpace ℝ (Fin 2)) = x :=
  Subtype.ext (coe_toDisc x.2)

/-- A continuous map into the plane with values in the interior of the twice-punctured disc is
continuous as a map into that interior. -/
theorem continuous_toDisc_comp {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 2)} (hf : Continuous f)
    (hmem : ∀ x, f x ∈ Opens.interior twicePuncturedDisc) :
    Continuous fun x => toDisc (f x) := by
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ fun x => toDisc (f x)) = f := funext fun x => coe_toDisc (hmem x)
  rw [e]
  exact hf

/-! ### Moving the point of the plane -/

/-- **A loop and its image under a self-map joined to the identity are homotopic.**  Let
`G (u, ·)`, for `u` in `[0, 1]`, be a continuous family of maps of the plane which send the
interior of the twice-punctured disc into itself, starting from the identity, and let `j` be
the map `(x, t) ↦ (G (1, x), w t)` of the thickened disc.  A loop `c'` which is, point by point,
the image under `j` of a loop `c` is freely homotopic to `c`. -/
theorem homotopic_of_eq_ofPlaneMap
    {G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {w : ℝ → ℝ}
    (hG : Continuous G) (hG0 : ∀ p, G (0, p) = p)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Opens.interior twicePuncturedDisc,
      G (u, p) ∈ Opens.interior twicePuncturedDisc)
    {c c' : C(Circle, Opens.interior twicePuncturedDisc × ℝ)}
    (h : ∀ z, c' z = ofPlaneMap (fun p => G (1, p)) w (c z)) : c'.Homotopic c := by
  set P : unitInterval × Circle → EuclideanSpace ℝ (Fin 2) :=
    fun q => G (1 - (q.1 : ℝ), ((c q.2).1 : EuclideanSpace ℝ (Fin 2))) with hP
  have hPc : Continuous P :=
    hG.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_fst.comp (c.continuous.comp continuous_snd))))
  have hPmem : ∀ q, P q ∈ Opens.interior twicePuncturedDisc := fun q =>
    hmem _ ⟨by linarith [q.1.2.2], by linarith [q.1.2.1]⟩ _ (c q.2).1.2
  refine ⟨{ toFun := fun q =>
              (toDisc (P q), (q.1 : ℝ) * (c q.2).2 + (1 - (q.1 : ℝ)) * (c' q.2).2)
            continuous_toFun := ?_
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_ }⟩
  · refine (continuous_toDisc_comp hPc hPmem).prodMk ?_
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_snd.comp (c.continuous.comp continuous_snd))).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_snd.comp (c'.continuous.comp continuous_snd)))
  · rw [h z]
    refine Prod.ext ?_ ?_
    · simp [hP, ofPlaneMap]
    · simp [ofPlaneMap]
  · refine Prod.ext ?_ ?_
    · simp [hP, hG0, toDisc_coe]
    · simp

/-- The image of a loop `c` of the thickened twice-punctured disc under a continuous self-map
`(x, t) ↦ (G (1, x), w t)`, where the family `G (u, ·)`, for `u` in `[0, 1]`, of maps of the
plane sends the interior of the disc into itself and starts from the identity, is freely
homotopic to `c`. -/
theorem homotopic_ofPlaneMap_comp
    {G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {w : ℝ → ℝ}
    (hG : Continuous G) (hG0 : ∀ p, G (0, p) = p)
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ Opens.interior twicePuncturedDisc,
      G (u, p) ∈ Opens.interior twicePuncturedDisc)
    (hj : Continuous (ofPlaneMap (fun p => G (1, p)) w))
    (c : C(Circle, Opens.interior twicePuncturedDisc × ℝ)) :
    ((⟨ofPlaneMap (fun p => G (1, p)) w, hj⟩ : C(_, _)).comp c).Homotopic c :=
  homotopic_of_eq_ofPlaneMap hG hG0 hmem fun _ => rfl

/-! ### Moving the heights -/

variable {F : Type*} [TopologicalSpace F]

/-- **A loop and its translate in the height are homotopic.**  A loop `c'` of a thickened space
`F × ℝ` which is, point by point, a loop `c` with the constant `a` added to its heights is
freely homotopic to `c`. -/
theorem homotopic_of_eq_addHeight {a : ℝ} {c c' : C(Circle, F × ℝ)}
    (h : ∀ z, c' z = ((c z).1, (c z).2 + a)) : c'.Homotopic c :=
  ⟨{ toFun := fun q => ((c q.2).1, (c q.2).2 + (1 - (q.1 : ℝ)) * a)
     continuous_toFun :=
      (continuous_fst.comp (c.continuous.comp continuous_snd)).prodMk
        ((continuous_snd.comp (c.continuous.comp continuous_snd)).add
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const))
     map_zero_left := fun z => by rw [h z]; simp
     map_one_left := fun z => by simp }⟩

/-- The loop obtained from a loop `c` of a thickened space by adding the constant `a` to all its
heights is freely homotopic to `c`. -/
theorem homotopic_addHeight_comp (a : ℝ) (c : C(Circle, F × ℝ)) :
    ((⟨Prod.map id (fun t => t + a), by fun_prop⟩ : C(F × ℝ, F × ℝ)).comp c).Homotopic c :=
  homotopic_of_eq_addHeight fun _ => rfl

/-- Two compact sets of a thickened space are separated in height by a translation: for some
`a`, every point of the first set, raised by `a`, is higher than every point of the second. -/
theorem exists_forall_lt_add_height {K L : Set (F × ℝ)} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ a : ℝ, ∀ p ∈ K, ∀ q ∈ L, q.2 < p.2 + a := by
  obtain ⟨m, hm⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨M, hM⟩ := (hL.image continuous_snd).bddAbove
  refine ⟨M - m + 1, fun p hp q hq => ?_⟩
  have h1 : m ≤ p.2 := hm ⟨p, hp, rfl⟩
  have h2 : q.2 ≤ M := hM ⟨q, hq, rfl⟩
  linarith

end Skein.TwicePuncturedDisc
