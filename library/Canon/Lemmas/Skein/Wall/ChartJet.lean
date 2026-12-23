/-
The jets of a family of germs of tangles along an arc of a core, read in a wall chart.
-/
import Canon.Lemmas.Skein.Wall.Tangency
import Canon.Lemmas.Skein.Wall.OffWall

/-!
# The jets of a family of germs in a wall chart

Let `G u`, `B u` be a smooth family of germs of tangles in a thickened surface `S × ℝ` and let an
arc of one core stay, at all times, over the domain of a wall chart `ψ`.  Read in the chart, the
band map `(u, s, t) ↦ ψ⁻¹ (band (s, t))` of this component is smooth near the arc of the core,
so that its two partial derivatives along the arc exist and depend continuously on the time and
the parameter: the *velocity of the core* (the derivative in `s`) and the *transversal
derivative* (the derivative in `t` at `t = 0`).  Since a germ is immersed along its cores and a
chart is a local diffeomorphism, the two are linearly independent.

## Main results

* `Skein.KRel.IsTangleGermFamily.contMDiffAt_elim`: the band map of a component is jointly
  smooth in the time and the variables of the strip along the interior of the core.
* `Skein.KRel.IsWallChart.contDiffAt_fibreInv_elim`: so is the band map read in a wall chart.
* `Skein.KRel.IsWallChart.injective_fderiv_fibreInv_elim`: at a fixed time, the differential of
  the band map read in a wall chart is injective along the interior of the core.
* `Skein.KRel.IsTangleGermFamily.exists_chart_jets`: the transversal derivative and the velocity
  of the core along an arc over a wall chart, jointly continuous and linearly independent.
-/

open scoped Manifold ContDiff Topology
open Set Function

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n m : ℕ}
  {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {G : ℝ → Fin n → ℝ × ℝ → S × ℝ} {B : ℝ → Fin m → ℝ × ℝ → S × ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The band map of a component of a family of germs of tangles is jointly smooth in the time and
the two variables of the strip at the points of the core whose parameter is not an end. -/
theorem IsTangleGermFamily.contMDiffAt_elim (hG : IsTangleGermFamily I X G B)
    (k : Fin n ⊕ Fin m) {u s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => Sum.elim (G q.1) (B q.1) k q.2) (u, s, 0) := by
  rcases k with i | j
  · exact (hG.1 i).contMDiffAt
  · rw [coreDom_inr, interior_Icc] at hs
    have hnhds : (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∈
        𝓝 ((u, s, 0) : ℝ × ℝ × ℝ) :=
      prod_mem_nhds Filter.univ_mem (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem)
    exact (hG.2.1 j).contMDiffAt hnhds

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The band map of a component of a germ of a tangle is smooth at the points of the core whose
parameter is not an end. -/
theorem IsTangleGerm.contMDiffAt_elim {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim c a k) (s, 0) := by
  rcases k with i | j
  · exact (hg.closed.1 i).contMDiffAt
  · rw [coreDom_inr, interior_Icc] at hs
    exact (hg.contMDiffOn j).contMDiffAt
      (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The differential of the band map of a component of a germ of a tangle is injective at the
points of the core whose parameter is not an end. -/
theorem IsTangleGerm.injective_mfderiv_elim {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k)) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) (Sum.elim c a k) (s, 0)) := by
  rcases k with i | j
  · exact hg.closed.2.2.1 i s
  · rw [coreDom_inr, interior_Icc] at hs
    have h := hg.injective_mfderivWithin j s ⟨hs.1.le, hs.2.le⟩
    rwa [mfderivWithin_of_mem_nhds
      (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem)] at h

/-- **The band maps are smooth in a wall chart.**  The point of the wall chart which is carried
to the point `(s, t)` of the band of a component of a family of germs of tangles is a smooth
function of the time and of `(s, t)` near the points of the core which lie over the domain of
the base chart and whose parameter is not an end. -/
theorem IsWallChart.contDiffAt_fibreInv_elim (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X G B) {k : Fin n ⊕ Fin m} {u s : ℝ}
    (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core (G u) (B u) k s).1 ∈ e.source) :
    ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim (G q.1) (B q.1) k q.2)) (u, s, 0) := by
  rw [core_eq_elim] at hsrc
  exact contMDiffAt_iff_contDiffAt.1
    (ContMDiffAt.comp (g := Fibred.fibreInv ψ) (u, s, 0)
      (hψ.isFibreChart.contMDiffAt_fibreInv (hψ.mem_range_iff.2 hsrc))
      (hG.contMDiffAt_elim k hs))

/-- **The band maps are immersed along the cores, in the coordinates of a wall chart.**  At a
point of the core of a component of a germ of a tangle which lies over the domain of the base
chart and whose parameter is not an end, the differential of the band map read in the wall
chart is injective. -/
theorem IsWallChart.injective_fderiv_fibreInv_elim (hψ : IsWallChart o W e ψ)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ interior (coreDom (n := n) (m := m) k))
    (hsrc : (core c a k s).1 ∈ e.source) :
    Injective (fderiv ℝ (fun y : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim c a k y)) (s, 0)) := by
  have hF := hψ.isFibreChart
  rw [core_eq_elim] at hsrc
  have hr : Sum.elim c a k (s, 0) ∈ range ψ := hψ.mem_range_iff.2 hsrc
  have hb := hg.contMDiffAt_elim k hs
  have hev : Sum.elim c a k =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)]
      ψ ∘ fun y => Fibred.fibreInv ψ (Sum.elim c a k y) := by
    filter_upwards [hb.continuousAt.preimage_mem_nhds (hF.isOpen_range.mem_nhds hr)] with y hy
    exact (hF.apply_fibreInv hy).symm
  have hBd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun y => Fibred.fibreInv ψ (Sum.elim c a k y)) (s, 0) :=
    (ContMDiffAt.comp (g := Fibred.fibreInv ψ) (s, 0) (hF.contMDiffAt_fibreInv hr)
      hb).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ψ
      (Fibred.fibreInv ψ (Sum.elim c a k (s, 0))) :=
    hF.contMDiff.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp (s, 0) hψd hBd
  have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
  rw [mfderiv_eq_fderiv] at hcomp
  have hinj := hg.injective_mfderiv_elim k hs
  rw [h1, hcomp] at hinj
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ψ
    (Fibred.fibreInv ψ (Sum.elim c a k (s, 0)))) hinj

/-- The transversal derivative and the velocity of the core of a family of germs,
read in a wall chart along an arc of one core which stays over the chart, exist, are jointly
continuous in the time and the parameter, and are linearly independent. -/
theorem IsTangleGermFamily.exists_chart_jets (hψ : IsWallChart o W e ψ)
    (hG : IsTangleGermFamily I X G B) {k₀ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ}
    (h12 : Icc s₁ s₂ ⊆ interior (coreDom (n := n) (m := m) k₀))
    (hsrc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, (core (G u) (B u) k₀ s).1 ∈ e.source) :
    ∃ J v : ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn (fun q : ℝ × ℝ => J q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc s₁ s₂) ∧
      ContinuousOn (fun q : ℝ × ℝ => v q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc s₁ s₂) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂,
        HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim (G u) (B u) k₀ (s, t))) (J u s) 0 ∧
        HasDerivAt (fun s' => Fibred.fibreInv ψ (core (G u) (B u) k₀ s')) (v u s) s ∧
        LinearIndependent ℝ ![v u s, J u s] := by
  -- the band map of the component, read in the chart
  set Φ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun q => Fibred.fibreInv ψ (Sum.elim (G q.1) (B q.1) k₀ q.2) with hΦ
  have hsm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₁ s₂, ContDiffAt ℝ ∞ Φ (u, s, 0) :=
    fun u hu s hs => hψ.contDiffAt_fibreInv_elim hG (h12 hs) (hsrc u hu s hs)
  have hcont : ∀ w : ℝ × ℝ × ℝ, ContinuousOn
      (fun q : ℝ × ℝ => fderiv ℝ Φ (q.1, q.2, 0) w) (Icc (0 : ℝ) 1 ×ˢ Icc s₁ s₂) := by
    intro w q hq
    have h1 : ContinuousAt (fderiv ℝ Φ) (q.1, q.2, 0) :=
      ((hsm q.1 hq.1 q.2 hq.2).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ => ((q.1, q.2, 0) : ℝ × ℝ × ℝ)) q :=
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt
    have h3 : ContinuousAt (fun q : ℝ × ℝ => fderiv ℝ Φ (q.1, q.2, 0)) q :=
      ContinuousAt.comp (g := fderiv ℝ Φ) h1 h2
    exact (h3.clm_apply continuousAt_const).continuousWithinAt
  refine ⟨fun u s => fderiv ℝ Φ (u, s, 0) (0, 0, 1), fun u s => fderiv ℝ Φ (u, s, 0) (0, 1, 0),
    hcont (0, 0, 1), hcont (0, 1, 0), fun u hu s hs => ?_⟩
  have hd : HasFDerivAt Φ (fderiv ℝ Φ (u, s, 0)) (u, s, 0) :=
    ((hsm u hu s hs).differentiableAt (by simp)).hasFDerivAt
  -- the two curves through the point
  have ht : HasDerivAt (fun t : ℝ => ((u, s, t) : ℝ × ℝ × ℝ)) (0, 0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) u).prodMk ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0))
  have hs' : HasDerivAt (fun s' : ℝ => ((u, s', 0) : ℝ × ℝ × ℝ)) (0, 1, 0) s :=
    (hasDerivAt_const s u).prodMk ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ)))
  have hJ : HasDerivAt (fun t => Fibred.fibreInv ψ (Sum.elim (G u) (B u) k₀ (s, t)))
      (fderiv ℝ Φ (u, s, 0) (0, 0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => ((u, s, t) : ℝ × ℝ × ℝ))
      (l := Φ) hd ht
  have hv : HasDerivAt (fun s' => Fibred.fibreInv ψ (core (G u) (B u) k₀ s'))
      (fderiv ℝ Φ (u, s, 0) (0, 1, 0)) s := by
    have h := HasFDerivAt.comp_hasDerivAt (x := s)
      (f := fun s' : ℝ => ((u, s', 0) : ℝ × ℝ × ℝ)) (l := Φ) hd hs'
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => ?_)
    simp only [hΦ, core_eq_elim, Function.comp_apply]
  refine ⟨hJ, hv, ?_⟩
  -- independence: the differential at the fixed time is injective
  have hinj := hψ.injective_fderiv_fibreInv_elim (hG.isTangleGerm hu) (h12 hs) (hsrc u hu s hs)
  have hι : HasFDerivAt (fun y : ℝ × ℝ => ((u, y) : ℝ × ℝ × ℝ))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (s, 0) :=
    (hasFDerivAt_const u ((s, 0) : ℝ × ℝ)).prodMk (hasFDerivAt_id ((s, 0) : ℝ × ℝ))
  have hφ : HasFDerivAt (fun y : ℝ × ℝ => Fibred.fibreInv ψ (Sum.elim (G u) (B u) k₀ y))
      ((fderiv ℝ Φ (u, s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (s, 0) :=
    HasFDerivAt.comp (x := ((s, 0) : ℝ × ℝ)) (f := fun y : ℝ × ℝ => ((u, y) : ℝ × ℝ × ℝ))
      (g := Φ) hd hι
  rw [hφ.fderiv] at hinj
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  have h0 : (fderiv ℝ Φ (u, s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (x, y) =
      (fderiv ℝ Φ (u, s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) (0, 0) := by
    have e1 : ((0 : ℝ), x, y) =
        x • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      simp
    have e2 : ((0 : ℝ), ((0 : ℝ), (0 : ℝ))) = (0 : ℝ × ℝ × ℝ) := rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [e1, e2, map_add, map_smul, map_smul, map_zero]
    exact hxy
  have h1 := hinj h0
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

end Skein.KRel
