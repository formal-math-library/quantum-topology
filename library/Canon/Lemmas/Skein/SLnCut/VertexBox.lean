/-
Two webs with the standard curves of a vertex in a box at the wall.
-/
import Canon.Lemmas.Skein.SLnCut.FoldBox
import Canon.Lemmas.Skein.SLnCut.VertexPicture

/-!
# Two webs with the standard curves of a vertex in a box at the wall

Two webs which are, in a box around a point of the wall, the two standard families of edges of a
vertex with upward framing and which agree elsewhere are a vertex in standard form seen in the cut
surface.

## Main definitions

* `Skein.SLnCut.boxRays`: a family of curves put into a box.

## Main results

* `Skein.SLnCut.preimage_boxRays_halfBox`: such a family seen in one half-box.
* `Skein.SLnCut.exists_isVertexPair`: the two webs are a vertex in standard form.
-/

open scoped Manifold ContDiff Topology
open Set Filter Real Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WebPicture StatedSLnSkein

/-- The parts in the box of the curves `M i`, run through at the times in `K`, put into it and
directed by `r`, with upward framing. -/
def boxRays {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {ι : Type*}
    (ψ : Coords → S × ℝ) (z : Coords) (a b c r : ℝ) (K : Set ℝ) (M : ι → ℝ → Coords) :
    Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  ⋃ i, ⋃ u ∈ {u ∈ K | M i u ∈ foldCube},
    upRays ψ (foldBox z a b c (M i u)) (r • foldLin a b c (deriv (M i) u))

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o₀ : Manifold.Orientation (𝓡∂ 2) S₀}
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {z : Coords} {a b c : ℝ}

/-- A half-box over a box meets only this box, and there shows the half of the curves in it. -/
theorem preimage_boxRays_halfBox (hj : IsCutMap pr A) (hψ : IsWallChart o A ch ψ) (hz : z 0 = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) {ψd : EuclideanSpace ℝ (Fin 2) → S}
    (hψd : ψd = ch.symm ∘ fun x => !₂[a * x 0, z 1 + b * x 1]) {f : ℝ → ℝ}
    (hf : f = fun t => z 2 + c * t) {ε : ℝ} (hε1 : |ε| = 1)
    {ψ' : EuclideanHalfSpace 2 → S₀} (hd' : IsOrientedHalfDisc o₀ ψ')
    (hlift : ∀ x, pr (ψ' x) = ψd (ε • x.1)) :
    Prod.map pr id '' (Prod.map ψ' f '' standardHalfBall) ⊆ foldRegion ψ z a b c ∧
      ∀ {ι : Type} (r : ℝ) (K : Set ℝ) (M : ι → ℝ → Coords), (∀ i, Differentiable ℝ (M i)) →
        ∀ D : Set (TangentPair _ (S × ℝ)),
          D ∩ pairsOver (foldRegion ψ z a b c) = boxRays ψ z a b c r K M →
          tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map pr id) ⁻¹' D ∩
              pairsOver (Prod.map ψ' f '' standardHalfBall) =
            tangentPairMap (Prod.map ψ' f) '' sideRays ε r K M := by
  set P : S₀ × ℝ → S × ℝ := Prod.map pr id
  have hfi : IsHeightChange f := ⟨hf ▸ contDiff_const.add (contDiff_const.mul contDiff_id),
    fun t => by
      rw [hf, ((hasDerivAt_id' t).const_mul c |>.const_add (z 2)).deriv, mul_one]
      exact hc⟩
  have hinj : ∀ {m m' : Coords}, ψ (foldBox z a b c m) = ψ (foldBox z a b c m') → m = m' :=
    fun h => foldBox_injective ha hb hc.ne' (hψ.isFibreChart.injective h)
  have hPd : ∀ p, Function.Injective
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P p) := fun p =>
    injective_mfderiv_prodMap_id_real (hj.contMDiff.mdifferentiableAt (by simp))
      (hj.injective_mfderiv p.1)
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
  refine ⟨?_, fun r K M hM D hD => ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, (sideCoords_mem_foldCube hε1 y).2 hy, rfl⟩, (hPy y).symm⟩
  have himg : ∀ i u, 0 ≤ ε * M i u 0 →
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (P ∘ Prod.map ψ' f) ''
        upPairs (sideVec ε (M i u)) (r • deriv (fun u => sideVec ε (M i u)) u) =
      upRays ψ (foldBox z a b c (M i u)) (r • foldLin a b c (deriv (M i) u)) := fun i u hu => by
    have hw : deriv (fun u => sideVec ε (M i u)) u = sideVec ε (deriv (M i) u) :=
      ((sideVec ε).hasFDerivAt.comp_hasDerivAt u (hM i u).hasDerivAt).deriv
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
        boxRays ψ z a b c r K M := hD.subset
      ⟨hxD, _, ⟨_, (sideCoords_mem_foldCube hε1 y₀).2 hy₀, rfl⟩, h1.symm⟩
    obtain ⟨i, hux⟩ := mem_iUnion.1 hmem
    obtain ⟨u, hu, hux⟩ := mem_iUnion₂.1 hux
    have hMu : sideCoords ε (y₀.1.1, y₀.2) = M i u :=
      hinj (h1.symm.trans (fst_of_mem_upRays hux))
    have hu0 : 0 ≤ ε * M i u 0 := by
      rw [← hMu]
      simpa [sideCoords_apply, ← mul_assoc, hε] using y₀.1.2
    obtain ⟨y, hy, hye⟩ := (himg i u hu0).superset hux
    refine ⟨y, mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨u, ⟨hu.1, hu.2, hu0⟩, hy⟩⟩, ?_⟩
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
    obtain ⟨i, hy⟩ := mem_iUnion.1 hy
    obtain ⟨u, ⟨huK, hu, hu0⟩, hy⟩ := mem_iUnion₂.1 hy
    have h2 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (P ∘ Prod.map ψ' f) y ∈
        boxRays ψ z a b c r K M :=
      mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨u, ⟨huK, hu⟩, (himg i u hu0).subset (mem_image_of_mem _ hy)⟩⟩
    rw [← hcomp] at h2
    refine ⟨(hD.superset h2).1, _, ?_, congrArg (Prod.map ψ' f) (fst_of_mem_upPairs hy).symm⟩
    rwa [modelPoint_mem_standardHalfBall_iff (by simpa [sideVec_apply] using hu0) hε1,
      sideCoords_sideVec hε]

omit [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀] in
/-- A point over the box is in one of the half-boxes over its halves. -/
theorem mem_halfBoxes_of_map_mem (hψ : IsWallChart o A ch ψ) (hz : z 0 = 0)
    {ψd : EuclideanSpace ℝ (Fin 2) → S}
    (hψd : ψd = ch.symm ∘ fun x => !₂[a * x 0, z 1 + b * x 1]) {f : ℝ → ℝ}
    (hf : f = fun t => z 2 + c * t) {ψp ψm : EuclideanHalfSpace 2 → S₀}
    (hcov : ∀ (p : S₀) (x : EuclideanSpace ℝ (Fin 2)), pr p = ψd x →
      (∃ hx : 0 ≤ x 0, p = ψp ⟨x, hx⟩) ∨ ∃ hx : 0 ≤ (-x) 0, p = ψm ⟨-x, hx⟩)
    {p : S₀ × ℝ} (hp : Prod.map pr id p ∈ foldRegion ψ z a b c) :
    p ∈ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall := by
  obtain ⟨_, ⟨m, hm', rfl⟩, he⟩ := hp
  have hpe : pr p.1 = ψd !₂[m 0, m 1] := by
    rw [show pr p.1 = (ψ (foldBox z a b c m)).1 from (congrArg Prod.fst he).symm,
      hψ.isFibreChart.proj, hψd]
    simp [foldBox, hz]
  have hh : p.2 = f (m 2) := by
    rw [show p.2 = (ψ (foldBox z a b c m)).2 from (congrArg Prod.snd he).symm, hψ.height, hf]
    rfl
  have h2 := hm' 2
  rcases hcov p.1 _ hpe with ⟨hx, hw⟩ | ⟨hx, hw⟩
  · refine .inl ⟨(⟨_, hx⟩, m 2), ⟨fun l => ?_, abs_le.1 h2⟩, Prod.ext hw.symm hh.symm⟩
    fin_cases l
    exacts [hm' 0, hm' 1]
  · refine .inr ⟨(⟨_, hx⟩, m 2), ⟨fun l => ?_, abs_le.1 h2⟩, Prod.ext hw.symm hh.symm⟩
    fin_cases l
    exacts [by simpa using hm' 0, by simpa using hm' 1]

variable [T2Space S₀]

/-- **A vertex in standard form in a box.**  Two webs with the standard edges of a vertex in the
box, equal elsewhere, with no other crossing at the heights of the box, are a vertex pair; `d` is
the time end of the edges at the vertex. -/
theorem exists_isVertexPair (hj : IsCutMap pr A) (ho : o₀.Preserves o pr)
    (hψ : IsWallChart o A ch ψ) (hz : z 0 = 0) (hab : 0 < a * b) (hc : 0 < c) (d : Bool)
    {Vp Vm : FramedWeb (𝓡∂ 2) S n}
    (hLp : (Vp.lifts pr).Nonempty) (hLm : (Vm.lifts pr).Nonempty)
    (hP : Vp.frames ∩ pairsOver (foldRegion ψ z a b c) =
      boxRays ψ z a b c (bif d then -1 else 1) (Ici 1) (vertexFront : Fin n → ℝ → Coords))
    (hM : Vm.frames ∩ pairsOver (foldRegion ψ z a b c) =
      boxRays ψ z a b c (bif d then -1 else 1) (Ici (-1)) (vertexBehind : Fin n → ℝ → Coords))
    (hout : Vp.frames \ pairsOver (foldRegion ψ z a b c) =
      Vm.frames \ pairsOver (foldRegion ψ z a b c))
    (hvP : Vp.vertices ∩ foldRegion ψ z a b c =
      {ψ (foldBox z a b c (EuclideanSpace.single 0 1))})
    (hvM : Vm.vertices ∩ foldRegion ψ z a b c =
      {ψ (foldBox z a b c (EuclideanSpace.single 0 (-1)))})
    (hvout : Vp.vertices \ foldRegion ψ z a b c = Vm.vertices \ foldRegion ψ z a b c)
    (hst : Vp.states = Vm.states)
    (hcons : ∀ q ∈ Vm.crossings A, |q.2 - z 2| ≤ 3 * c → q ∈ foldRegion ψ z a b c) :
    ∃ ψd ψp ψm f, IsVertexPair pr A o₀ ψd ψp ψm f (!d) Vp Vm := by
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
  have hp1 : ∀ x, pr (ψp x) = ψd ((1 : ℝ) • x.1) := fun x => by rw [one_smul, hp]
  have hm1 : ∀ x, pr (ψm x) = ψd ((-1 : ℝ) • x.1) := fun x => by rw [neg_one_smul, hm]
  obtain ⟨hPsub, hPside⟩ := preimage_boxRays_halfBox hj hψ hz ha hb hc hψd hf abs_one hdp hp1
  obtain ⟨hMsub, hMside⟩ :=
    preimage_boxRays_halfBox hj hψ hz ha hb hc hψd hf (show |(-1 : ℝ)| = 1 by norm_num) hdm hm1
  have hsingle : ∀ s : ℝ, EuclideanSpace.single (0 : Fin 3) s = (!₂[s, 0, 0] : Coords) :=
    fun s => by
    ext i
    fin_cases i <;> simp
  rw [hsingle] at hvP hvM
  -- what lies over the box lies in one of the half-boxes
  have hover : ∀ p, Prod.map pr id p ∈ foldRegion ψ z a b c ↔
      p ∈ Prod.map ψp f '' standardHalfBall ∪ Prod.map ψm f '' standardHalfBall :=
    fun p => ⟨mem_halfBoxes_of_map_mem hψ hz hψd hf hcov, fun hpB => hpB.elim
      (fun h => hPsub (mem_image_of_mem _ h)) fun h => hMsub (mem_image_of_mem _ h)⟩
  -- the vertex over the box
  have hvert : ∀ (ε s : ℝ) (ψ' : EuclideanHalfSpace 2 → S₀), |ε| = 1 →
      (∀ x, pr (ψ' x) = ψd (ε • x.1)) → ∀ p ∈ Prod.map ψ' f '' standardHalfBall,
      (Prod.map pr id p = ψ (foldBox z a b c !₂[s, 0, 0]) ↔
        0 ≤ ε * s ∧ p = Prod.map ψ' f (halfPoint (ε * s) 0, 0)) := by
    rintro ε s ψ' hε1 hlift _ ⟨y, -, rfl⟩
    have hε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε1, one_mul]
    rw [map_halfBox_apply hψ hz hψd hf hlift]
    constructor
    · intro he
      have hy : (y.1.1, y.2) = sideVec ε (!₂[s, 0, 0] : Coords) := by
        rw [← hinj he, sideVec_sideCoords hε]
      have h0 : 0 ≤ ε * s := by
        have := y.1.2
        rwa [show y.1.1 = (sideVec ε (!₂[s, 0, 0] : Coords)).1 from congrArg Prod.fst hy,
          sideVec_apply] at this
      refine ⟨h0, congrArg (Prod.map ψ' f) ?_⟩
      refine ((modelPoint_coe y).symm.trans (congrArg modelPoint hy)).trans ?_
      simp [sideVec_apply, halfPoint, modelPoint]
    · rintro ⟨h0, he⟩
      have h := map_halfBox_apply hψ hz hψd hf hlift y
      refine h.symm.trans ?_
      rw [he, map_halfBox_apply hψ hz hψd hf hlift,
        show ((halfPoint (ε * s) 0).1, (0 : ℝ)) = sideVec ε (!₂[s, 0, 0] : Coords) from ?_,
        sideCoords_sideVec hε]
      refine (coe_modelPoint (x := (!₂[ε * s, 0], 0)) h0).trans ?_
      simp [sideVec_apply]
  have hvin : ∀ (ε s : ℝ) (ψ' : EuclideanHalfSpace 2 → S₀) (V : FramedWeb (𝓡∂ 2) S n),
      |ε| = 1 → (∀ x, pr (ψ' x) = ψd (ε • x.1)) →
      (∀ p ∈ Prod.map ψ' f '' standardHalfBall, Prod.map pr id p ∈ foldRegion ψ z a b c) →
      V.vertices ∩ foldRegion ψ z a b c = {ψ (foldBox z a b c !₂[s, 0, 0])} → |s| ≤ 3 →
      Prod.map pr (id : ℝ → ℝ) ⁻¹' V.vertices ∩ Prod.map ψ' f '' standardHalfBall =
        {p | 0 ≤ ε * s ∧ p = Prod.map ψ' f (halfPoint (ε * s) 0, 0)} := by
    intro ε s ψ' V hε1 hlift hsub hV hs
    ext p
    constructor
    · rintro ⟨hp, hpB⟩
      exact (hvert ε s ψ' hε1 hlift p hpB).1 (hV.subset ⟨hp, hsub p hpB⟩)
    · rintro ⟨h0, rfl⟩
      have hmem : (halfPoint (ε * s) 0, (0 : ℝ)) ∈ standardHalfBall := by
        refine modelPoint_mem_standardHalfBall (x := (!₂[ε * s, 0], 0)) ⟨h0, fun l => ?_, by simp⟩
        fin_cases l <;> simp [abs_mul, hε1, hs]
      exact ⟨(hV.superset ((hvert ε s ψ' hε1 hlift _ (mem_image_of_mem _ hmem)).2 ⟨h0, rfl⟩)).1,
        mem_image_of_mem _ hmem⟩
  have hsubP : ∀ p ∈ Prod.map ψp f '' standardHalfBall,
      Prod.map pr id p ∈ foldRegion ψ z a b c := fun p hp => (hover p).2 (.inl hp)
  have hsubM : ∀ p ∈ Prod.map ψm f '' standardHalfBall,
      Prod.map pr id p ∈ foldRegion ψ z a b c := fun p hp => (hover p).2 (.inr hp)
  have hdf : ∀ i : Fin n, Differentiable ℝ (vertexFront i) := fun i =>
    (contDiff_vertexFront i).differentiable (by simp)
  have hdb : ∀ i : Fin n, Differentiable ℝ (vertexBehind i) := fun i =>
    (contDiff_vertexBehind i).differentiable (by simp)
  have hr : (bif d then (-1 : ℝ) else 1) = bif !d then 1 else -1 := by cases d <;> rfl
  rw [hr] at hP hM
  refine ⟨ψd, ψp, ψm, f, ⟨⟨fun y => (hdisc.2.2.2 _).2 rfl, hdp, hdm, hfi, hp, hm, hne⟩, hLp, hLm,
    ?_, ?_, ?_, fun st => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hst, fun q hq _ hh => ?_⟩⟩
  · rw [hPside _ _ _ hdf _ hP, sideRays_vertexFront_one]
  · rw [hMside _ _ _ hdf _ hP, sideRays_vertexFront_neg_one, image_empty]
  · rw [hPside _ _ _ hdb _ hM, sideRays_vertexBehind_one]
  · rw [hMside _ _ _ hdb _ hM, sideRays_vertexBehind_neg_one n (!d) st]
  · ext x
    simp only [Set.mem_sdiff, mem_preimage, pairsOver, mem_ofPred_eq, ← hover]
    exact ⟨fun h => ⟨(hout.subset ⟨h.1, h.2⟩).1, h.2⟩,
      fun h => ⟨(hout.superset ⟨h.1, h.2⟩).1, h.2⟩⟩
  · rw [hvin 1 1 ψp Vp abs_one hp1 hsubP hvP (by norm_num)]
    simp
  · rw [hvin (-1) 1 ψm Vp (by norm_num) hm1 hsubM hvP (by norm_num)]
    norm_num
  · rw [hvin 1 (-1) ψp Vm abs_one hp1 hsubP hvM (by norm_num)]
    norm_num
  · rw [hvin (-1) (-1) ψm Vm (by norm_num) hm1 hsubM hvM (by norm_num)]
    norm_num
  · ext p
    simp only [Set.mem_sdiff, mem_preimage, ← hover]
    exact ⟨fun h => ⟨(hvout.subset ⟨h.1, h.2⟩).1, h.2⟩,
      fun h => ⟨(hvout.superset ⟨h.1, h.2⟩).1, h.2⟩⟩
  · obtain ⟨t, ht, he⟩ := hh
    have hqB := hcons q hq (by
      rw [← he, hf, add_sub_cancel_left, abs_mul, abs_of_pos hc, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hc.le)
    obtain ⟨⟨x, hx, hxq⟩, hqA⟩ := hq
    obtain ⟨i, hux⟩ := mem_iUnion.1 (hM.subset ⟨hx, show x.1 ∈ foldRegion ψ z a b c from hxq ▸ hqB⟩)
    obtain ⟨u, ⟨-, -⟩, hux⟩ := mem_iUnion₂.1 hux
    have hqe : q = ψ (foldBox z a b c (vertexBehind i u)) :=
      hxq.symm.trans (fst_of_mem_upRays hux)
    rw [hqe, hψ.mem_wall_iff _ (hψ.isFibreChart.proj_mem_source _),
      hψ.isFibreChart.chart_proj] at hqA
    obtain rfl : u = 0 := by simpa [foldBox, hz, ha, vertexBehind] using hqA
    refine ⟨i, hqe.trans (Prod.ext ?_ ?_)⟩
    · rw [hψ.isFibreChart.proj, hψd]
      simp [foldBox, hz, vertexBehind, fan_of_one_le le_rfl]
    · rw [hψ.height, hf]
      simp [foldBox, vertexBehind, fan_of_one_le le_rfl,
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 by norm_num)]

end Skein.SLnCut
