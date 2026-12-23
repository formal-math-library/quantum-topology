import Canon.Lemmas.Skein.SLnCut.PushedPair
import Canon.Lemmas.Skein.SLnCut.Plug
import Canon.Lemmas.Skein.Wall.CupBox

/-!
# The box of an exchange

Two crossings `(0, y, h)`, `(0, y', h)` of the wall in the coordinates of a wall chart are in the
image of the box at the places `-1` and `1` of a wall disc.  With the heights changed by
`z ↦ h + g z` the images of level legs there are raised straight crossings.

## Main definitions

* `Skein.SLnCut.exchangeDisc`: the wall disc.
* `Skein.SLnCut.exchangeHeight`: the change of heights.

## Main results

* `Skein.SLnCut.isOrientedWallDisc_exchangeDisc`, `Skein.SLnCut.isHeightChange_exchangeHeight`.
* `Skein.SLnCut.pieceCurve_levelTangle`: level legs in the box are raised crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle WebPicture

/-- The wall disc of the exchange of the crossings `p` and `q` at the scale `lam`. -/
def exchangeDisc {S : Type*} [TopologicalSpace S]
    (ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))) (p q : Coords) (lam : ℝ) :
    EuclideanSpace ℝ (Fin 2) → S :=
  ch.symm ∘ fun x => !₂[lam * x 0, (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * x 1]

/-- The change of heights of an exchange at the height `h`. -/
def exchangeHeight (g : ℝ → ℝ) (h z : ℝ) : ℝ :=
  h + g z

/-- The change of heights of an exchange is a change of heights. -/
theorem isHeightChange_exchangeHeight {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgpos : ∀ z, 0 < deriv g z) (h : ℝ) : IsHeightChange (exchangeHeight g h) :=
  ⟨contDiff_const.add hg, fun z => by
    show 0 < deriv (fun z => h + g z) z
    rw [deriv_const_add]
    exact hgpos z⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {p q : Coords} {lam : ℝ} {g : ℝ → ℝ} {h : ℝ}

/-- The disc of an exchange is an oriented wall disc. -/
theorem isOrientedWallDisc_exchangeDisc (hψ : IsWallChart o A ch ψ) (hlam : 0 < lam)
    (hpq : p 1 < q 1) : IsOrientedWallDisc o A (exchangeDisc ch p q lam) := by
  have h := hψ.isOrientedWallDisc_box (xa := -lam)
    (G := fun t => (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * t)
    (contDiff_const.add (contDiff_const.mul contDiff_id)) fun t => by
      have hd : HasDerivAt (fun t => (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * t) ((q 1 - p 1) / 2) t :=
          by
        simpa using ((hasDerivAt_id t).const_mul ((q 1 - p 1) / 2)).const_add ((p 1 + q 1) / 2)
      rw [neg_neg, hd.deriv]
      exact mul_pos hlam (half_pos (sub_pos.2 hpq))
  simpa [exchangeDisc] using h

/-- A point of the box in the coordinates of the chart. -/
theorem map_exchangeDisc_apply (hψ : IsWallChart o A ch ψ) (x : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) : Prod.map (exchangeDisc ch p q lam) (exchangeHeight g h) (x, z) =
      ψ !₂[lam * x 0, (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * x 1, h + g z] := by
  refine Prod.ext ?_ ?_
  · rw [hψ.isFibreChart.proj]
    simp [exchangeDisc]
  · rw [hψ.height]
    simp [exchangeHeight]

/-- The differential of the box, composed with a multiple of the half-plane, at an upward
vector. -/
theorem tangentMap_exchangeBox (hψ : IsWallChart o A ch ψ) (hlam : 0 < lam) (hpq : p 1 < q 1)
    (hg : ContDiff ℝ ∞ g) (ε : ℝ) {y : ModelVec} (hy : 0 ≤ y.1 0) :
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1))
          (exchangeHeight g h))
        (⟨modelPoint y, ((0, 1) : ModelVec)⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) =
      coordFrame ψ
        !₂[lam * (ε * y.1 0), (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * (ε * y.1 1), h + g y.2]
        (deriv g y.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hval : (modelPoint y).1.1 = y.1 := congrArg Prod.fst (coe_modelPoint hy)
  refine tangentBundle_ext ?_ ?_
  · show Prod.map (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1))
      (exchangeHeight g h) (modelPoint y) = ψ _
    have e1 : Prod.map (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1))
        (exchangeHeight g h) (modelPoint y) =
        Prod.map (exchangeDisc ch p q lam) (exchangeHeight g h) (ε • y.1, y.2) :=
      Prod.ext (congrArg (fun v => exchangeDisc ch p q lam (ε • v)) hval) rfl
    rw [e1, map_exchangeDisc_apply hψ]
    simp
  · have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2)
        (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1)) (modelPoint y).1 := by
      refine MDifferentiableAt.comp (g := exchangeDisc ch p q lam)
        (f := fun x : EuclideanHalfSpace 2 => ε • x.1) _
        ((isOrientedWallDisc_exchangeDisc hψ hlam hpq).1.mdifferentiableAt (by simp)) ?_
      exact (((contDiff_id.const_smul ε : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => ε • v)
        ).contMDiff.mdifferentiableAt (by simp)).comp (g := fun v : EuclideanSpace ℝ (Fin 2) =>
            ε • v)
          _ (((𝓡∂ 2).contMDiff (n := ∞)).mdifferentiableAt (by simp))
    have hf : DifferentiableAt ℝ (exchangeHeight g h) y.2 :=
      ((contDiff_const.add hg).differentiable (by simp)) y.2
    refine Eq.trans ?_ (coordFrame_single_two hψ _ _).symm
    show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) _ (modelPoint y) ((0, 1) : ModelVec)
      = _
    rw [mfderiv_prodMap hd (show MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (exchangeHeight g h)
        (modelPoint y).2
      from hf.mdifferentiableAt)]
    refine Prod.ext ?_ ?_
    · show mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1))
        (modelPoint y).1 0 = 0
      exact map_zero _
    · show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (exchangeHeight g h) y.2 (1 : ℝ) = deriv g y.2
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv).trans (deriv_const_add h)

variable {n k : ℕ} {side : Fin k → Bool} {line h' : Fin k → ℝ} {st : Fin k → Fin n}

/-- **Level legs in the box are raised crossings**: on the side `ε = ±1` the leg through the place
of the crossing `r` is the crossing of the speed `m` raised by its height. -/
theorem pieceCurve_levelTangle (hψ : IsWallChart o A ch ψ) (hlam : 0 < lam) (hpq : p 1 < q 1)
    (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε : |ε| = 1) {m : ℝ} (hm : m ≠ 0) (i : Fin k) {r : Coords}
    (hr0 : r 0 = 0) (hr1 : r 1 = (p 1 + q 1) / 2 + (q 1 - p 1) / 2 * (ε * line i))
    (hr2 : r 2 = h) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    pieceCurve (fun x : EuclideanHalfSpace 2 => exchangeDisc ch p q lam (ε • x.1))
        (exchangeHeight g h) (levelTangle side line line h' st) (.inl i) τ =
      raisedStrand ψ r m lam g (h' i) (ε * (4 * depth (side i) τ) * lam / m) := by
  have hd := depth_mem (b := side i) hτ
  set d := 4 * depth (side i) τ with hdd
  have hd0 : 0 ≤ d := mul_nonneg (by norm_num) hd.1
  have hcurve : (levelTangle side line line h' st).curve (.inl i) τ =
      (⟨modelPoint (stagePoint (fun _ => line i) (fun _ => h' i) (line i) d), ((0, 1) : ModelVec)⟩ :
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) := rfl
  have hy : stageY (fun _ => line i) (line i) d = line i := by simp [stageY]
  have hprof : h' i * raiseProfile (ε * d * lam / m * m / lam) = stageH (fun _ => h' i) d := by
    rw [div_mul_cancel₀ _ hm, mul_div_cancel_right₀ _ hlam.ne', raiseProfile_eq_stageH, abs_mul,
      hε, one_mul, abs_of_nonneg hd0]
    simp [stageH]
  show tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) _ _ = _
  rw [hcurve, tangentMap_exchangeBox hψ hlam hpq hg ε (by simp [stagePoint, hd0]), raisedStrand,
    hprof]
  congr 1
  ext l
  fin_cases l
  · simp [stagePoint, hr0, div_mul_cancel₀ _ hm]
    ring
  · simp [stagePoint, hr1, hy]
  · simp [stagePoint, hr2]

end Skein.SLnCut
