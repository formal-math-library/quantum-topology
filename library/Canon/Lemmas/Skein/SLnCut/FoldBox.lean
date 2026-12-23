/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.CoordFrame
import Canon.Lemmas.Skein.SLnCut.FoldPicture
import Canon.Lemmas.Skein.Cut.Local
import Canon.Lemmas.Skein.Wall.CupBox
import Canon.Lemmas.Skein.MarkedLinkMap

/-!
# Two webs with the standard curves of a fold in a box at the wall

Two webs which are, in a box around a point of the wall, the two standard curves of a fold with
upward framing and which agree elsewhere are a fold in standard form seen in the cut surface.

## Main definitions

* `Skein.SLnCut.upRays`: oriented framed points with upward framing, in a chart.
* `Skein.SLnCut.foldRegion`, `Skein.SLnCut.foldRays`: the box and a curve put into it.

## Main results

* `Skein.SLnCut.exists_isFoldPair`: the two webs are a fold in standard form.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WebPicture StatedSLnSkein

/-- The linear part of the coordinates of a box. -/
def foldLin (a b c : ℝ) : Coords →L[ℝ] Coords :=
  LinearMap.toContinuousLinearMap
    { toFun := fun m => !₂[a * m 0, b * m 1, c * m 2]
      map_add' := fun m m' => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r m => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- The coordinates of a box are its centre plus the linear part. -/
theorem foldBox_eq_add (z : Coords) (a b c : ℝ) (m : Coords) :
    foldBox z a b c m = z + foldLin a b c m := by
  ext i
  fin_cases i <;> simp [foldBox, foldLin]

section Rays

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The oriented framed points at the point with the coordinates `q` of a curve with the velocity
with the coordinates `v` and upward framing. -/
def upRays (ψ : Coords → S × ℝ) (q v : Coords) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨ψ q, a • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v,
    b • ((0, 1) : ModelVec) + c • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q v⟩}

/-- The rays with upward framing at a point are based at that point. -/
theorem fst_of_mem_upRays {ψ : Coords → S × ℝ} {q v : Coords}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (h : x ∈ upRays ψ q v) : x.1 = ψ q := by
  obtain ⟨a, b, c, -, -, rfl⟩ := h
  rfl

/-- The box with the centre `z` and the half-sides `3 a`, `3 b`, `3 c`. -/
def foldRegion (ψ : Coords → S × ℝ) (z : Coords) (a b c : ℝ) : Set (S × ℝ) :=
  ψ '' (foldBox z a b c '' foldCube)

/-- The part in the box of the curve `M` put into it and directed by `r`, with upward framing. -/
def foldRays (ψ : Coords → S × ℝ) (z : Coords) (a b c r : ℝ) (M : ℝ → Coords) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  ⋃ u ∈ {u | M u ∈ foldCube}, upRays ψ (foldBox z a b c (M u)) (r • foldLin a b c (deriv M u))

end Rays

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {z : Coords} {a b c : ℝ}

omit [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- The half-boxes over the box. -/
theorem map_halfBox_apply (hψ : IsWallChart o A ch ψ) (hz : z 0 = 0)
    {ψd : EuclideanSpace ℝ (Fin 2) → S}
    (hψd : ψd = ch.symm ∘ fun x => !₂[a * x 0, z 1 + b * x 1]) {f : ℝ → ℝ}
    (hf : f = fun t => z 2 + c * t) {ψ' : EuclideanHalfSpace 2 → S₀} {ε : ℝ}
    (hlift : ∀ x, pr (ψ' x) = ψd (ε • x.1)) (y : EuclideanHalfSpace 2 × ℝ) :
    Prod.map pr id (Prod.map ψ' f y) =
      ψ (foldBox z a b c (sideCoords ε (y.1.1, y.2))) := by
  refine Prod.ext ?_ ?_
  · show pr (ψ' y.1) = _
    rw [hlift, hψ.isFibreChart.proj, hψd]
    simp [foldBox, hz, sideCoords_apply]
  · show f y.2 = _
    rw [hψ.height, hf]
    simp [foldBox, sideCoords_apply]

variable {M : ℝ → Coords}

omit [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- The image of upward framed points of a half-box. -/
theorem image_upPairs_halfBox (hψ : IsWallChart o A ch ψ) (hc : 0 < c) {ε : ℝ}
    {H : EuclideanHalfSpace 2 × ℝ → S × ℝ}
    (hH : H = fun y => ψ (foldBox z a b c (sideCoords ε (y.1.1, y.2)))) {p : ModelVec}
    (hp : 0 ≤ p.1 0) (w : ModelVec) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) H '' upPairs p w =
      upRays ψ (foldBox z a b c (sideCoords ε p)) (foldLin a b c (sideCoords ε w)) := by
  set T : ModelVec →L[ℝ] Coords := (foldLin a b c).comp (sideCoords ε) with hT
  have hH' : H = (ψ ∘ fun x => z + T x) ∘ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) := by
    funext y
    rw [hH]
    exact congrArg ψ (foldBox_eq_add _ _ _ _ _)
  have hco : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p) = p := coe_modelPoint hp
  set q := foldBox z a b c (sideCoords ε p) with hq
  have hq' : z + T p = q := (foldBox_eq_add _ _ _ _ _).symm
  have hd : HasMFDerivAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) H (modelPoint p)
      (((show Coords →L[ℝ] ModelVec from mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q).comp
        T).comp (ContinuousLinearMap.id ℝ ModelVec)) := by
    rw [hH']
    refine HasMFDerivAt.comp (g := ψ ∘ fun x => z + T x) _ ?_
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).hasMFDerivAt
    rw [hco]
    refine HasMFDerivAt.comp (g := ψ) p ?_ ((T.hasFDerivAt.const_add z).hasMFDerivAt)
    rw [hq']
    exact (hψ.isFibreChart.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hval : H (modelPoint p) = ψ q := by
    rw [hH', ← hq']
    show ψ (z + T (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint p))) = _
    rw [hco]
  have hlin : ∀ u : ModelVec,
      @Eq ModelVec (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) H (modelPoint p) u)
        (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (T u)) := fun u => by
    rw [hd.mfderiv]
    rfl
  have hup : ∀ r s : ℝ, @Eq ModelVec
      (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (T (r • ((0, 1) : ModelVec) + s • w)))
      ((r * c) • ((0, 1) : ModelVec) + s • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (T w)) := by
    intro r s
    have e2 : T ((0, 1) : ModelVec) = c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [hT, foldLin, sideCoords_apply]
    set L : Coords →L[ℝ] ModelVec := mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q
    show L (T (r • ((0, 1) : ModelVec) + s • w)) = (r * c) • ((0, 1) : ModelVec) + s • L (T w)
    have h2 : L (c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = c • ((0, 1) : ModelVec) :=
      (fibreVec_single_two hψ q c).trans (by simp)
    rw [map_add, map_smul, map_smul, e2, map_add, map_smul L r, map_smul L s, h2, mul_smul]
  have key : ∀ α r s : ℝ, tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) H
      (⟨modelPoint p, α • w, r • ((0, 1) : ModelVec) + s • w⟩ :
        TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) =
      ⟨ψ q, α • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (T w),
        (r * c) • ((0, 1) : ModelVec) + s • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q (T w)⟩ := by
    intro α r s
    refine tangentPair_ext hval ?_ ((hlin _).trans (hup r s))
    refine (hlin (α • w)).trans ?_
    rw [map_smul]
    exact map_smul (mfderiv 𝓘(ℝ, Coords) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ q) α (T w)
  ext x
  constructor
  · rintro ⟨_, ⟨α, r, s, hα, hr, rfl⟩, rfl⟩
    exact ⟨α, r * c, s, hα, mul_pos hr hc, key α r s⟩
  · rintro ⟨α, r, s, hα, hr, rfl⟩
    refine ⟨_, ⟨α, r / c, s, hα, div_pos hr hc, rfl⟩, (key α _ s).trans ?_⟩
    rw [div_mul_cancel₀ r hc.ne']
    rfl

variable [T2Space S₀]

/-- **A fold in standard form in a box.**  Two webs with the standard curves in the box, equal
elsewhere, with no other crossing at the heights of the box, are a fold pair. -/
theorem exists_isFoldPair (hj : IsCutMap pr A) (ho : o₀.Preserves o pr)
    (hψ : IsWallChart o A ch ψ) (hz : z 0 = 0) (hab : 0 < a * b) (hc : 0 < c) (d : Bool)
    {Vp Vm : FramedWeb (𝓡∂ 2) S n}
    (hLp : (Vp.lifts pr).Nonempty) (hLm : (Vm.lifts pr).Nonempty)
    (hP : Vp.frames ∩ pairsOver (foldRegion ψ z a b c) =
      foldRays ψ z a b c (bif d then -1 else 1) foldCap)
    (hM : Vm.frames ∩ pairsOver (foldRegion ψ z a b c) =
      foldRays ψ z a b c (bif d then -1 else 1) foldTurn)
    (hout : Vp.frames \ pairsOver (foldRegion ψ z a b c) =
      Vm.frames \ pairsOver (foldRegion ψ z a b c))
    (hv : Vp.vertices = Vm.vertices) (hvB : Disjoint Vm.vertices (foldRegion ψ z a b c))
    (hst : Vp.states = Vm.states)
    (hcons : ∀ q ∈ Vm.crossings A, |q.2 - z 2| ≤ 3 * c → q ∈ foldRegion ψ z a b c) :
    ∃ ψd ψp ψm f, IsFoldPair pr A o₀ ψd ψp ψm f d Vp Vm := by
  set ψd : EuclideanSpace ℝ (Fin 2) → S := ch.symm ∘ fun x => !₂[a * x 0, z 1 + b * x 1]
    with hψd
  set f : ℝ → ℝ := fun t => z 2 + c * t with hf
  have hfi : IsHeightChange f := ⟨contDiff_const.add (contDiff_const.mul contDiff_id), fun t => by
    rw [((hasDerivAt_id' t).const_mul c |>.const_add (z 2)).deriv, mul_one]
    exact hc⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hab.ne'
  have hb : b ≠ 0 := right_ne_zero_of_mul hab.ne'
  have hinj : ∀ {m m' : Coords}, ψ (foldBox z a b c m) = ψ (foldBox z a b c m') → m = m' :=
    fun h => foldBox_injective ha hb hc.ne' (hψ.isFibreChart.injective h)
  have hdisc : IsOrientedWallDisc o A ψd := by
    have h := hψ.isOrientedWallDisc_box (xa := -a) (G := fun t => z 1 + b * t)
      (contDiff_const.add (contDiff_const.mul contDiff_id)) fun t => by
        rw [neg_neg, ((hasDerivAt_id' t).const_mul b |>.const_add (z 1)).deriv, mul_one]
        exact hab
    simpa [hψd] using h
  obtain ⟨ψp, ψm, hdp, hdm, hp, hm, hne, hcov⟩ := hj.exists_halfDisc_lifts ho hdisc
  set P : S₀ × ℝ → S × ℝ := Prod.map pr id
  set Box := foldRegion ψ z a b c
  have hPd : ∀ p, Function.Injective
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P p) := fun p =>
    injective_mfderiv_prodMap_id_real (hj.contMDiff.mdifferentiableAt (by simp))
      (hj.injective_mfderiv p.1)
  -- one half
  have side : ∀ (ε : ℝ) (ψ' : EuclideanHalfSpace 2 → S₀), |ε| = 1 → IsOrientedHalfDisc o₀ ψ' →
      (∀ x, pr (ψ' x) = ψd (ε • x.1)) →
      P '' (Prod.map ψ' f '' standardHalfBall) ⊆ Box ∧
      ∀ (r : ℝ) (M : ℝ → Coords), Differentiable ℝ M → ∀ D : Set (TangentPair _ (S × ℝ)),
        D ∩ pairsOver Box = foldRays ψ z a b c r M →
        tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P ⁻¹' D ∩
            pairsOver (Prod.map ψ' f '' standardHalfBall) =
          tangentPairMap (Prod.map ψ' f) '' sidePairs ε r M := by
    intro ε ψ' hε1 hd' hlift
    have hε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε1, one_mul]
    have hPy := map_halfBox_apply hψ hz hψd hf hlift
    have hfun : P ∘ Prod.map ψ' f =
        fun y => ψ (foldBox z a b c (sideCoords ε (y.1.1, y.2))) := funext hPy
    have hcomp : ∀ y : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ),
        tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ' f) y) =
        tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (P ∘ Prod.map ψ' f) y := by
      rintro ⟨x, v, w⟩
      have hd₂ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (Prod.map ψ' f) x := (Skein.contMDiff_wallChart hd' hfi).mdifferentiableAt (by simp)
      have hd₁ : MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P
          (Prod.map ψ' f x) :=
        ((hj.contMDiff.prodMap contMDiff_id).mdifferentiableAt (by simp))
      refine tangentPair_ext rfl ?_ ?_ <;>
      · show _ = mfderiv _ _ (P ∘ Prod.map ψ' f) x _
        rw [mfderiv_comp x hd₁ hd₂]
        rfl
    refine ⟨?_, fun r M hM D hD => ?_⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, (sideCoords_mem_foldCube hε1 y).2 hy, rfl⟩, (hPy y).symm⟩
    have himg : ∀ u, 0 ≤ ε * M u 0 →
        tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (P ∘ Prod.map ψ' f) ''
          upPairs (sideVec ε (M u)) (r • deriv (fun u => sideVec ε (M u)) u) =
        upRays ψ (foldBox z a b c (M u)) (r • foldLin a b c (deriv M u)) := fun u hu => by
      have hw : deriv (fun u => sideVec ε (M u)) u = sideVec ε (deriv M u) :=
        ((sideVec ε).hasFDerivAt.comp_hasDerivAt u (hM u).hasDerivAt).deriv
      rw [image_upPairs_halfBox hψ hc hfun (by simpa [sideVec_apply] using hu), hw, map_smul,
        sideCoords_sideVec hε, sideCoords_sideVec hε, map_smul]
    ext x
    constructor
    · rintro ⟨hxD, y₀, hy₀, hx0⟩
      have h1 : (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P x).1 =
          ψ (foldBox z a b c (sideCoords ε (y₀.1.1, y₀.2))) := by
        show P x.1 = _
        rw [← hx0]
        exact hPy y₀
      have hmem : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P x ∈
          foldRays ψ z a b c r M := hD.subset
        ⟨hxD, _, ⟨_, (sideCoords_mem_foldCube hε1 y₀).2 hy₀, rfl⟩, h1.symm⟩
      obtain ⟨u, hu, hux⟩ := mem_iUnion₂.1 hmem
      have hMu : sideCoords ε (y₀.1.1, y₀.2) = M u :=
        hinj (h1.symm.trans (fst_of_mem_upRays hux))
      have hu0 : 0 ≤ ε * M u 0 := by
        rw [← hMu]
        simpa [sideCoords_apply, ← mul_assoc, hε] using y₀.1.2
      obtain ⟨y, hy, hye⟩ := (himg u hu0).superset hux
      refine ⟨y, mem_iUnion₂.2 ⟨u, ⟨hu, hu0⟩, hy⟩, ?_⟩
      have hy1 : y.1 = y₀ := by
        rw [fst_of_mem_upPairs hy, ← hMu, sideVec_sideCoords hε]
        exact modelPoint_coe y₀
      rw [← hcomp] at hye
      obtain ⟨yp, yv, yw⟩ := y
      obtain ⟨xp, xv, xw⟩ := x
      obtain rfl : yp = y₀ := hy1
      obtain rfl : Prod.map ψ' f yp = xp := hx0
      exact tangentPairMap_injective (hPd _) hye
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, ⟨hu, hu0⟩, hy⟩ := mem_iUnion₂.1 hy
      have h2 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (P ∘ Prod.map ψ' f) y ∈
          foldRays ψ z a b c r M :=
        mem_iUnion₂.2 ⟨u, hu, (himg u hu0).subset (mem_image_of_mem _ hy)⟩
      rw [← hcomp] at h2
      refine ⟨(hD.superset h2).1, _, ?_, congrArg (Prod.map ψ' f) (fst_of_mem_upPairs hy).symm⟩
      rwa [modelPoint_mem_standardHalfBall_iff (by simpa [sideVec_apply] using hu0) hε1,
        sideCoords_sideVec hε]
  have hp1 : ∀ x, pr (ψp x) = ψd ((1 : ℝ) • x.1) := fun x => by rw [one_smul, hp]
  have hm1 : ∀ x, pr (ψm x) = ψd ((-1 : ℝ) • x.1) := fun x => by rw [neg_one_smul, hm]
  obtain ⟨hPsub, hPside⟩ := side 1 ψp abs_one hdp hp1
  obtain ⟨hMsub, hMside⟩ := side (-1) ψm (by norm_num) hdm hm1
  -- what lies over the box lies in one of the half-boxes
  have hover : ∀ p, P p ∈ Box ↔
      p ∈ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall := by
    refine fun p => ⟨?_, fun hpB => hpB.elim (fun h => hPsub (mem_image_of_mem _ h))
      fun h => hMsub (mem_image_of_mem _ h)⟩
    rintro ⟨_, ⟨m, hm', rfl⟩, he⟩
    have hpe : pr p.1 = ψd !₂[m 0, m 1] := by
      rw [show pr p.1 = (ψ (foldBox z a b c m)).1 from (congrArg Prod.fst he).symm,
        hψ.isFibreChart.proj, hψd]
      simp [foldBox, hz]
    have hh : p.2 = f (m 2) := by
      rw [show p.2 = (ψ (foldBox z a b c m)).2 from (congrArg Prod.snd he).symm, hψ.height]
      rfl
    have h2 := hm' 2
    rcases hcov p.1 _ hpe with ⟨hx, hw⟩ | ⟨hx, hw⟩
    · refine .inl ⟨(⟨_, hx⟩, m 2), ⟨fun l => ?_, abs_le.1 h2⟩, Prod.ext hw.symm hh.symm⟩
      fin_cases l
      exacts [hm' 0, hm' 1]
    · refine .inr ⟨(⟨_, hx⟩, m 2), ⟨fun l => ?_, abs_le.1 h2⟩, Prod.ext hw.symm hh.symm⟩
      fin_cases l
      exacts [by simpa using hm' 0, by simpa using hm' 1]
  have hdcap : Differentiable ℝ foldCap := contDiff_foldCap.differentiable (by simp)
  have hdturn : Differentiable ℝ foldTurn := contDiff_foldTurn.differentiable (by simp)
  refine ⟨ψd, ψp, ψm, f, ⟨⟨fun y => (hdisc.2.2.2 _).2 rfl, hdp, hdm, hfi, hp, hm, hne⟩, hLp, hLm,
    ?_, ?_, fun i j => ?_, ?_, ?_, hv, fun p hp' hB => ?_, hst, fun q hq _ hh => ?_⟩⟩
  · rw [hPside _ _ hdcap _ hP, sidePairs_foldCap_one, image_empty]
  · rw [hMside _ _ hdcap _ hP, sidePairs_foldCap_neg_one]
  · rw [hPside _ _ hdturn _ hM, sidePairs_foldTurn_one d i j]
  · rw [hMside _ _ hdturn _ hM, sidePairs_foldTurn_neg_one]
  · ext x
    simp only [Set.mem_sdiff, mem_preimage, pairsOver, mem_ofPred_eq, ← hover]
    exact ⟨fun h => ⟨(hout.subset ⟨h.1, h.2⟩).1, h.2⟩, fun h => ⟨(hout.superset ⟨h.1, h.2⟩).1, h.2⟩⟩
  · exact Set.disjoint_left.1 hvB hp' ((hover p).2 hB)
  · obtain ⟨t, ht, he⟩ := hh
    have hqB := hcons q hq (by
      rw [← he, hf, add_sub_cancel_left, abs_mul, abs_of_pos hc, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hc.le)
    obtain ⟨⟨x, hx, hxq⟩, hqA⟩ := hq
    obtain ⟨u, -, hux⟩ := mem_iUnion₂.1 (hM.subset ⟨hx, show x.1 ∈ Box from hxq ▸ hqB⟩)
    have hqe : q = ψ (foldBox z a b c (foldTurn u)) := hxq.symm.trans (fst_of_mem_upRays hux)
    rw [hqe, hψ.mem_wall_iff _ (hψ.isFibreChart.proj_mem_source _),
      hψ.isFibreChart.chart_proj] at hqA
    have h0 : foldTurn u 0 = 0 := by simpa [foldBox, hz, ha] using hqA
    have habs := abs_foldTime_of_foldTurn_zero h0
    have hq' : q = (ψd !₂[0, foldTurn u 1], f (foldTurn u 2)) := by
      rw [hqe]
      refine Prod.ext ?_ ?_
      · rw [hψ.isFibreChart.proj, hψd]
        simp [foldBox, hz, h0]
      · rw [hψ.height]
        rfl
    have h1 : smoothTransition (5 / 2 : ℝ) = 1 :=
      smoothTransition.one_of_one_le (by norm_num)
    rcases abs_choice (foldTime u) with e | e <;> rw [e] at habs
    · refine .inl (hq'.trans ?_)
      rw [foldTurn, turnModel_eq_of_ge (by linarith), show 4 - foldTime u = 5 / 2 by linarith, h1]
      simp
    · refine .inr (hq'.trans ?_)
      rw [foldTurn, turnModel_eq_of_le (by linarith), show 4 + foldTime u = 5 / 2 by linarith, h1]
      simp

end Skein.SLnCut
