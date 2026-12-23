import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.MapImage

/-!
# Framed tangles carried by a family of maps of space

A family of maps of space that carry the underlying tangle of a framed tangle
(`TangleB.IsCarriedBy`), together with a family of fields along the images that stay nowhere
tangent and keep the value `(0, -1, 0)` at the end points, is a fixed-end isotopy of framed
tangles (`FramedTangleB.exists_fixedEndIsotopic_of_isCarriedBy`).
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-- **A family of maps that carry a framed tangle, with a family of framings, is a fixed-end
isotopy.**  Let `H u` be a jointly smooth family of maps of `ℝ³` that is the identity on `T`
for `u = 0` and carries the underlying tangle of `T` for all `u ∈ [0, 1]`, and let `A i u`,
`C j u` be jointly smooth families of fields along the arcs and the closed curves, periodic
along the closed curves, that are the framing of `T` for `u = 0`, are nowhere tangent to the
image of `T` under `H u`, and are `(0, -1, 0)` at the end points of the arcs.  Then `T` is
fixed-end isotopic to the image of its underlying tangle under `H 1` with the framing `A i 1`,
`C j 1`. -/
theorem exists_fixedEndIsotopic_of_isCarriedBy (T : FramedTangleB a c)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2)
    (h0 : ∀ p ∈ T.carrier, H 0 p = p)
    (hc : ∀ u ∈ Icc (0 : ℝ) 1, T.toTangleB.IsCarriedBy (H u))
    {A : Fin a → ℝ → ℝ → ℝ × ℝ × ℝ} {C : Fin c → ℝ → ℝ → ℝ × ℝ × ℝ}
    (hA : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => A i p.1 p.2)
    (hC : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => C j p.1 p.2)
    (hCper : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (C j u) 1)
    (hA0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, A i 0 t = T.arcFrame i t)
    (hC0 : ∀ j t, C j 0 t = T.circleFrame j t)
    (hAz : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, A i u 0 = (0, -1, 0))
    (hAo : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, A i u 1 = (0, -1, 0))
    (hAnt : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      A i u t ≠ r • fderiv ℝ (H u) (T.arc i t) (deriv (T.arc i) t))
    (hCnt : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t r : ℝ,
      C j u t ≠ r • fderiv ℝ (H u) (T.circle j t) (deriv (T.circle j) t)) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = (hc 1 ⟨zero_le_one, le_rfl⟩).image ∧
      (∀ i t, T'.arcFrame i t = A i 1 t) ∧ (∀ j t, T'.circleFrame j t = C j 1 t) ∧
      T.FixedEndIsotopic T' := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  -- the framed tangle at the stage `u`
  let G : ∀ u, u ∈ Icc (0 : ℝ) 1 → FramedTangleB a c := fun u hu =>
    { toTangleB := (hc u hu).image
      arcFrame := fun i t => A i u t
      circleFrame := fun j t => C j u t
      arcFrame_not_tangent := fun i t ht r => by
        rw [(hc u hu).deriv_image_arc]
        exact hAnt i u hu t ht r
      arcFrame_zero := fun i => hAz i u hu
      arcFrame_one := fun i => hAo i u hu
      arcFrame_contDiff := fun i => (hA i).comp (contDiff_const.prodMk contDiff_id)
      circleFrame_not_tangent := fun j t r => by
        rw [(hc u hu).deriv_image_circle]
        exact hCnt j u hu t r
      circleFrame_periodic := fun j => hCper j u hu
      circleFrame_contDiff := fun j => (hC j).comp (contDiff_const.prodMk contDiff_id) }
  refine ⟨G 1 ⟨zero_le_one, le_rfl⟩, rfl, fun i t => rfl, fun j t => rfl,
    fun s => G _ (hσ s), ⟨TangleB.IsSmoothFamily.of_forall (fun s => rfl) (fun s => rfl)
      (fun i => ?_) (fun j => ?_), fun i => ?_, fun j => ?_⟩,
    TangleB.HasFixedEnds.of_forall (fun s i => ?_) (fun s i => ?_), ?_, ?_⟩
  · exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((T.arc_contDiff i).comp contDiff_snd))
  · exact hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((T.circle_contDiff j).comp contDiff_snd))
  · exact (hA i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · exact (hC j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · show H _ (T.arc i 0) = H _ (T.arc i 0)
    rw [(hc _ (hσ s)).arc_zero, (hc _ (hσ 0)).arc_zero]
  · show H _ (T.arc i 1) = H _ (T.arc i 1)
    rw [(hc _ (hσ s)).arc_one, (hc _ (hσ 0)).arc_one]
  · refine isReparam_of_eqOn rfl rfl (fun i t ht => ?_) (fun j t => ?_) (fun i t ht => ?_)
      (fun j t => ?_)
    · show H (Real.smoothTransition 0) (T.arc i t) = T.arc i t
      rw [Real.smoothTransition.zero]
      exact h0 _ (Or.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    · show H (Real.smoothTransition 0) (T.circle j t) = T.circle j t
      rw [Real.smoothTransition.zero]
      exact h0 _ (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))
    · show A i (Real.smoothTransition 0) t = T.arcFrame i t
      rw [Real.smoothTransition.zero]
      exact hA0 i t ht
    · show C j (Real.smoothTransition 0) t = T.circleFrame j t
      rw [Real.smoothTransition.zero]
      exact hC0 j t
  · refine isReparam_of_eqOn rfl rfl (fun i t ht => ?_) (fun j t => ?_) (fun i t ht => ?_)
      (fun j t => ?_)
    · show H 1 (T.arc i t) = H (Real.smoothTransition 1) (T.arc i t)
      rw [Real.smoothTransition.one]
    · show H 1 (T.circle j t) = H (Real.smoothTransition 1) (T.circle j t)
      rw [Real.smoothTransition.one]
    · show A i 1 t = A i (Real.smoothTransition 1) t
      rw [Real.smoothTransition.one]
    · show C j 1 t = C j (Real.smoothTransition 1) t
      rw [Real.smoothTransition.one]

end FramedTangleB
