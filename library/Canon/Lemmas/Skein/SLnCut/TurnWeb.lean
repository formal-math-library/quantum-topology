import Canon.Lemmas.Skein.SLnCut.LiftsTransverseDefs
import Canon.Lemmas.Skein.SLnCut.SweepDefs
import Canon.Lemmas.Skein.SLnCut.FramingTurn
import Canon.Lemmas.Skein.SLnCut.Turning

/-!
# Turned webs

A drawing of a web is turned in a chart by functions `β`, `θ` of compact support off the ends.
The turned drawing is a web whose oriented framed points are the turned ones of the old drawing,
families of drawings and parameters give families of turned drawings, and at the crossings where
`β = 1` the turned framing is upward vertical up to multiples of the velocity.

## Main definitions

* `Skein.SLnCut.IsTurnableDrawing ψ β θ c e`.

## Main results

* `Skein.SLnCut.continuousOn_velocity`: velocities are continuous in families.
* `Skein.SLnCut.IsTurnableDrawing.isWebParam`, `webFrames_turn`: the turned web.
* `Skein.SLnCut.deformation_turn`: families of turned webs.
* `Skein.SLnCut.deformation_turn_self`: a web is deformed to the turned one.
* `Skein.SLnCut.IsTurnableDrawing.isTransverseDrawing`: the turned drawing is transverse.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

section Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- The velocities of a smooth family of curves are continuous jointly in the parameter and the
time. -/
theorem continuousOn_velocity {F : ℝ × ℝ → TangentBundle J M} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p => (F p).proj) (univ ×ˢ s)) :
    ContinuousOn (fun p : ℝ × ℝ => (⟨(F p).proj, curveVelocity (fun t => F (p.1, t)) s p.2⟩ :
      TangentBundle J M)) (univ ×ˢ s) := by
  have hs' : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (univ ×ˢ s) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_univ.prod hs)
  have h1 : Continuous fun p : ℝ × ℝ =>
      (⟨p, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := ((0 : ℝ), (1 : ℝ)))))
  refine ((hF.continuousOn_tangentMapWithin (by simp) hs').comp h1.continuousOn
    fun p hp => hp).congr fun p hp => ?_
  refine tangentBundle_ext rfl ?_
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J (fun p => (F p).proj) (univ ×ˢ s) (p.1, p.2) :=
    (hF p hp).mdifferentiableWithinAt (by simp)
  have hi : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => (p.1, t)) s p.2
      (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
    (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := (hd.hasMFDerivWithinAt.comp p.2 hi fun t ht => ⟨mem_univ _, ht⟩).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hs p.2 hp.2))
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h2

end Velocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {n nC nE : ℕ}

/-- The drawing can be turned by `β` and `θ` in the chart `ψ`: all its framed points can, and the
functions vanish at the ends. -/
structure IsTurnableDrawing (ψ : Coords → S × ℝ) (β θ : Coords → ℝ)
    (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- Circles can be turned. -/
  circle : ∀ i t, IsTurnable ψ β θ (c i t).proj (curveVelocity (c i) univ t) (c i t).2
  /-- Edges can be turned. -/
  edge : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
    IsTurnable ψ β θ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) (e j t).2
  /-- Ends are not turned. -/
  ends : ∀ x q, ψ q = (endFrame e x).proj → β q = 0 ∧ θ q = 0

variable {o : Manifold.Orientation I S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {β θ : Coords → ℝ} {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A curve with a turnable framing stays a framed curve. -/
theorem isFramedCurve_turnCurve [T2Space S] (hψ : IsWallChart o A ch ψ)
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hF : IsFramedCurve F s) (hβ : Continuous β)
    (hθ : Continuous θ) {K : Set Coords} (hK : IsCompact K) (hK0 : ∀ q ∉ K, β q = 0 ∧ θ q = 0)
    (hv : ∀ t ∈ s, ∀ q ∈ K, ψ q = (F t).proj →
      fibreCoord ψ (F t).proj (curveVelocity F s t) 0 ≠ 0)
    (h : ∀ t ∈ s, IsTurnable ψ β θ (F t).proj (curveVelocity F s t) (F t).2) :
    IsFramedCurve (turnCurve ψ β θ F s) s := by
  refine ⟨hF.1, fun t ht => ?_, fun t ht => ?_⟩
  · exact continuousWithinAt_turn hψ.isFibreChart (B := fun _ => β) (Θ := fun _ => θ)
      (hβ.comp continuous_snd) (hθ.comp continuous_snd) hK (fun _ => hK0)
      ((hF.1.continuousOn_tangentMapWithin (by simp)
        (uniqueMDiffOn_iff_uniqueDiffOn.2 hs)).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
          (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).continuousOn
        (fun r hr => hr) t ht)
      (hF.2.1 t ht) (hv t ht)
  · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hvel : @Eq (E × ℝ) (curveVelocity (turnCurve ψ β θ F s) s t) (curveVelocity F s t) :=
      curveVelocity_congr ht fun r _ => rfl
    refine LinearIndependent.pair_iff.1
      (linearIndependent_turnFraming hψ.isFibreChart (h t ht) (hF.2.2 t ht)) a b ?_
    exact (congrArg (fun w : E × ℝ => a • w + b • (show E × ℝ from
      turnFraming ψ β θ (F t).proj (curveVelocity F s t) (F t).2)) hvel).symm.trans hab

/-- An end is not changed by turning. -/
theorem endFrame_turn (hψ : IsWallChart o A ch ψ)
    (h : ∀ x q, ψ q = (endFrame e x).proj → β q = 0 ∧ θ q = 0) (x : Fin nE × Bool) :
    endFrame (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) x = endFrame e x :=
  tangentBundle_ext rfl (turnFraming_eq_self hψ.isFibreChart _ _ (h x))

/-- The turned drawing is a web if its circles and edges are framed curves. -/
theorem IsTurnableDrawing.isWebParam_of_isFramedCurve (hψ : IsWallChart o A ch ψ)
    (h : IsTurnableDrawing ψ β θ c e) (hp : IsWebParam n c e)
    (hC : ∀ i, IsFramedCurve (turnCurve ψ β θ (c i) univ) univ)
    (hE : ∀ j, IsFramedCurve (turnCurve ψ β θ (e j) (Icc 0 1)) (Icc 0 1)) :
    IsWebParam n (fun i => turnCurve ψ β θ (c i) univ)
      fun j => turnCurve ψ β θ (e j) (Icc 0 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hp
  have hef := endFrame_turn hψ h.ends
  have hfrm : ∀ x, @Eq (E × ℝ) (endFraming (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) x)
      (endFraming e x) := fun x =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) (hef x)
  have hvel : ∀ x, @Eq (E × ℝ) (endVelocity (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) x)
      (endVelocity e x) := fun x =>
    curveVelocity_congr (by cases x.2 <;> simp [endTime]) fun r _ => rfl
  refine ⟨fun i => ⟨hC i, fun t => ?_, (h1 i).2.2⟩, fun j => ⟨hE j, (h2 j).2⟩, h3, h4, h5,
    fun x hx => ?_, h7, fun x hx => ?_⟩
  · refine tangentBundle_ext (show (c i (t + 1)).proj = (c i t).proj by rw [(h1 i).2.1 t]) ?_
    show turnFraming ψ β θ (c i (t + 1)).proj (curveVelocity (c i) univ (t + 1)) (c i (t + 1)).2 =
      turnFraming ψ β θ (c i t).proj (curveVelocity (c i) univ t) (c i t).2
    have hv := curveVelocity_add_one (h1 i).1 (h1 i).2.1 t
    revert hv
    generalize curveVelocity (c i) univ (t + 1) = w
    revert w
    rw [(h1 i).2.1 t]
    intro w hw
    subst hw
    rfl
  · rw [hfrm]
    exact h6 x hx
  · obtain ⟨k1, k2⟩ := h8 x hx
    refine ⟨k1, fun y hy => ?_⟩
    obtain ⟨m1, m2, m3⟩ := k2 y hy
    refine ⟨m1, by rw [hef, hef]; exact m2, ?_⟩
    rw [hfrm, hvel, hvel]
    exact m3

/-- **The turned drawing is a web.** -/
theorem IsTurnableDrawing.isWebParam [T2Space S] (hψ : IsWallChart o A ch ψ)
    (h : IsTurnableDrawing ψ β θ c e) (hp : IsWebParam n c e) (hβ : Continuous β)
    (hθ : Continuous θ) {K : Set Coords} (hK : IsCompact K) (hK0 : ∀ q ∉ K, β q = 0 ∧ θ q = 0)
    (hvC : ∀ i t, ∀ q ∈ K, ψ q = (c i t).proj →
      fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t) 0 ≠ 0)
    (hvE : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, ψ q = (e j t).proj →
      fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) 0 ≠ 0) :
    IsWebParam n (fun i => turnCurve ψ β θ (c i) univ)
      fun j => turnCurve ψ β θ (e j) (Icc 0 1) :=
  h.isWebParam_of_isFramedCurve hψ hp
    (fun i => isFramedCurve_turnCurve hψ uniqueDiffOn_univ (hp.1 i).1 hβ hθ hK hK0
      (fun t _ => hvC i t) fun t _ => h.circle i t)
    fun j => isFramedCurve_turnCurve hψ (uniqueDiffOn_Icc zero_lt_one) (hp.2.1 j).1 hβ hθ hK hK0
      (hvE j) (h.edge j)

/-- The turned web has the turned framed points. -/
theorem IsTurnableDrawing.webFrames_turn (hψ : IsWallChart o A ch ψ)
    (h : IsTurnableDrawing ψ β θ c e) :
    webFrames (fun i => turnCurve ψ β θ (c i) univ) (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) =
      turnPair ψ β θ '' webFrames c e := by
  rw [webFrames, webFrames, image_union, image_iUnion, image_iUnion]
  exact congrArg₂ (· ∪ ·)
    (iUnion_congr fun i => framedPoints_turnCurve hψ.isFibreChart fun t _ => h.circle i t)
    (iUnion_congr fun j => framedPoints_turnCurve hψ.isFibreChart fun t ht => h.edge j t ht)

/-- A family of drawings turned by a family of functions of a common compact support is a family
of drawings, once its parameter is kept in `[0, 1]`. -/
theorem continuous_turnFamily [T2Space S] (hψ : IsWallChart o A ch ψ)
    {C : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (D p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    {B Θ : ℝ → Coords → ℝ} (hB : Continuous fun w : ℝ × Coords => B w.1 w.2)
    (hΘ : Continuous fun w : ℝ × Coords => Θ w.1 w.2) {K : Set Coords} (hK : IsCompact K)
    (hK0 : ∀ u q, q ∉ K → B u q = 0 ∧ Θ u q = 0)
    (hvC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∀ q ∈ K, ψ q = (C u i t).proj →
      fibreCoord ψ (C u i t).proj (curveVelocity (C u i) univ t) 0 ≠ 0)
    (hvE : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, ψ q = (D u j t).proj →
      fibreCoord ψ (D u j t).proj (curveVelocity (D u j) (Icc 0 1) t) 0 ≠ 0) :
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (turnCurve ψ (B (Real.smoothTransition p.1))
          (Θ (Real.smoothTransition p.1)) (C (Real.smoothTransition p.1) i) univ p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => turnCurve ψ (B (Real.smoothTransition p.1))
          (Θ (Real.smoothTransition p.1)) (C (Real.smoothTransition p.1) i) univ p.2) ∧
    ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => (turnCurve ψ (B (Real.smoothTransition p.1))
          (Θ (Real.smoothTransition p.1)) (D (Real.smoothTransition p.1) j) (Icc 0 1) p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => turnCurve ψ (B (Real.smoothTransition p.1))
          (Θ (Real.smoothTransition p.1)) (D (Real.smoothTransition p.1) j) (Icc 0 1) p.2)
        (univ ×ˢ Icc 0 1) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  have hmaps : MapsTo (fun p : ℝ × ℝ => ((σ p.1, p.2) : ℝ × ℝ)) (univ ×ˢ Icc (0 : ℝ) 1)
      (univ ×ˢ Icc (0 : ℝ) 1) := fun p hp => ⟨mem_univ _, hp.2⟩
  have hB' : Continuous fun w : (ℝ × ℝ) × Coords => B (σ w.1.1) w.2 :=
    hB.comp ((Real.smoothTransition.continuous.comp
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  have hΘ' : Continuous fun w : (ℝ × ℝ) × Coords => Θ (σ w.1.1) w.2 :=
    hΘ.comp ((Real.smoothTransition.continuous.comp
      (continuous_fst.comp continuous_fst)).prodMk continuous_snd)
  refine ⟨fun i => ⟨(hc i).1.comp hmap, ?_⟩, fun j => ⟨(he j).1.comp hmap.contMDiffOn hmaps, ?_⟩⟩
  · rw [← continuousOn_univ]
    intro p _
    exact continuousWithinAt_turn hψ.isFibreChart (B := fun z : ℝ × ℝ => B (σ z.1))
      (Θ := fun z : ℝ × ℝ => Θ (σ z.1)) hB' hΘ' hK (fun z => hK0 (σ z.1))
      (((continuousOn_velocity (F := fun p : ℝ × ℝ => C p.1 i p.2) uniqueDiffOn_univ
        (hc i).1.contMDiffOn).comp_continuous hmap.continuous
          fun z => ⟨mem_univ _, mem_univ _⟩).continuousWithinAt)
      ((hc i).2.comp hmap.continuous).continuousWithinAt
      (hvC _ (hσ p.1) i p.2)
  · intro p hp
    exact continuousWithinAt_turn hψ.isFibreChart (B := fun z : ℝ × ℝ => B (σ z.1))
      (Θ := fun z : ℝ × ℝ => Θ (σ z.1)) hB' hΘ' hK (fun z => hK0 (σ z.1))
      (((continuousOn_velocity (F := fun p : ℝ × ℝ => D p.1 j p.2)
        (uniqueDiffOn_Icc zero_lt_one) (he j).1).comp hmap.continuous.continuousOn hmaps) p hp)
      (((he j).2.comp hmap.continuous.continuousOn hmaps) p hp)
      (hvE _ (hσ p.1) j p.2 hp.2)

/-- **Families of turned webs.**  A family of drawings and a family of turning functions of a
common compact support, turnable at all times of `[0, 1]`, give a deformation between the webs
turned at the two ends. -/
theorem deformation_turn [T2Space S] (hψ : IsWallChart o A ch ψ)
    {C : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {D : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => C p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (D p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => D p.1 j p.2) (univ ×ˢ Icc 0 1))
    (hce : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (C u) (D u))
    {B Θ : ℝ → Coords → ℝ} (hB : Continuous fun w : ℝ × Coords => B w.1 w.2)
    (hΘ : Continuous fun w : ℝ × Coords => Θ w.1 w.2) {K : Set Coords} (hK : IsCompact K)
    (hK0 : ∀ u q, q ∉ K → B u q = 0 ∧ Θ u q = 0)
    (hturn : ∀ u ∈ Icc (0 : ℝ) 1, IsTurnableDrawing ψ (B u) (Θ u) (C u) (D u))
    (hvC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, ∀ q ∈ K, ψ q = (C u i t).proj →
      fibreCoord ψ (C u i t).proj (curveVelocity (C u i) univ t) 0 ≠ 0)
    (hvE : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, ψ q = (D u j t).proj →
      fibreCoord ψ (D u j t).proj (curveVelocity (D u j) (Icc 0 1) t) 0 ≠ 0)
    {W W' : FramedWeb I S n}
    (hf : W.frames = turnPair ψ (B 0) (Θ 0) '' webFrames (C 0) (D 0))
    (hv : W.vertices = webVertices (D 0)) (hs : W.states = webStates (D 0) s)
    (hf' : W'.frames = turnPair ψ (B 1) (Θ 1) '' webFrames (C 1) (D 1))
    (hv' : W'.vertices = webVertices (D 1)) (hs' : W'.states = webStates (D 1) s) :
    W.Deformation W' := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨hC, hD⟩ := continuous_turnFamily hψ hc he hB hΘ hK hK0 hvC hvE
  refine ⟨nC, nE, fun u i => turnCurve ψ (B (σ u)) (Θ (σ u)) (C (σ u) i) univ,
    fun u j => turnCurve ψ (B (σ u)) (Θ (σ u)) (D (σ u) j) (Icc 0 1), s, hC, hD,
    fun u _ => (hturn _ (hσ u)).isWebParam hψ (hce _ (hσ u))
      (hB.comp (continuous_const.prodMk continuous_id))
      (hΘ.comp (continuous_const.prodMk continuous_id)) hK (hK0 _) (hvC _ (hσ u))
      (hvE _ (hσ u)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
  · rw [hf, (hturn 0 (by norm_num)).webFrames_turn hψ]
  · exact hv
  · exact hs
  · rw [hf', (hturn 1 (by norm_num)).webFrames_turn hψ]
  · exact hv'
  · exact hs'

/-- Turning by zero changes no framed point. -/
theorem turnPair_zero (hψ : IsWallChart o A ch ψ)
    (x : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    turnPair ψ (fun _ => 0) (fun _ => 0) x = x :=
  tangentPair_ext rfl rfl (turnFraming_eq_self hψ.isFibreChart _ _ fun _ _ => ⟨rfl, rfl⟩)

/-- **A web is deformed to the turned web**, if the turning can be scaled down. -/
theorem deformation_turn_self [T2Space S] (hψ : IsWallChart o A ch ψ) {W : FramedWeb I S n}
    {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e) (hfr : W.frames = webFrames c e)
    (hvx : W.vertices = webVertices e) (hst : W.states = webStates e s)
    (hβ : Continuous β) (hθ : Continuous θ) (hβ1 : ∀ q, β q ∈ Icc (0 : ℝ) 1)
    {K : Set Coords} (hK : IsCompact K) (hK0 : ∀ q ∉ K, β q = 0 ∧ θ q = 0)
    (h : IsTurnableDrawing ψ β θ c e)
    (hvC : ∀ i t, ∀ q ∈ K, ψ q = (c i t).proj →
      fibreCoord ψ (c i t).proj (curveVelocity (c i) univ t) 0 ≠ 0)
    (hvE : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ K, ψ q = (e j t).proj →
      fibreCoord ψ (e j t).proj (curveVelocity (e j) (Icc 0 1) t) 0 ≠ 0) :
    ∃ W' : FramedWeb I S n, W.Deformation W' ∧
      W'.frames = turnPair ψ β θ '' W.frames ∧ W'.vertices = W.vertices ∧ W'.states = W.states := by
  have key : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTurnableDrawing ψ (fun q => u * β q) (fun q => u * θ q) c e := by
    intro u hu
    have hT : ∀ (x : S × ℝ) (v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x), IsTurnable ψ β θ x v f →
        IsTurnable ψ (fun q => u * β q) (fun q => u * θ q) x v f := by
      intro x v f hx q hq hne
      obtain ⟨h1, h2⟩ := hx q hq (hne.imp right_ne_zero_of_mul right_ne_zero_of_mul)
      refine ⟨h1, fun h3 => ?_⟩
      have hb : β q = 1 := le_antisymm (hβ1 q).2 (by
        have := mul_le_of_le_one_left (hβ1 q).1 hu.2
        linarith)
      have hu1 : u = 1 := by simpa [hb] using h3
      subst hu1
      simpa using h2 hb
    exact ⟨fun i t => hT _ _ _ (h.circle i t), fun j t ht => hT _ _ _ (h.edge j t ht),
      fun x q hq => by simp [h.ends x q hq]⟩
  refine ⟨⟨_, _, _, nC, nE, _, _, s, h.isWebParam hψ hp hβ hθ hK hK0 hvC hvE, rfl, rfl, rfl⟩,
    ?_, ?_, hvx.symm, hst.symm⟩
  · refine deformation_turn hψ (C := fun _ => c) (D := fun _ => e) (s := s)
      (B := fun u q => u * β q) (Θ := fun u q => u * θ q)
      (fun i => ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff,
        (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩)
      (fun j => ⟨(hp.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2,
        (hp.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2⟩)
      (fun _ _ => hp) (continuous_fst.mul (hβ.comp continuous_snd))
      (continuous_fst.mul (hθ.comp continuous_snd)) hK
      (fun u q hq => by simp [hK0 q hq]) key (fun _ _ => hvC) (fun _ _ => hvE)
      ?_ hvx hst ?_ rfl rfl
    · simp only [zero_mul]
      rw [hfr]
      conv_rhs => rw [funext (turnPair_zero (I := I) hψ), image_id']
    · simp only [one_mul]
      exact h.webFrames_turn hψ
  · rw [hfr]
    exact h.webFrames_turn hψ

/-- The chart carries the unit vector of the height axis to the upward vertical vector. -/
theorem fibreVec_single_two (hψ : IsWallChart o A ch ψ) (q : Coords) (r : ℝ) :
    @Eq (E × ℝ) (fibreVec (I.prod 𝓘(ℝ, ℝ)) ψ q (r • EuclideanSpace.single (2 : Fin 3) 1))
      ((0 : E), r) := by
  have hg : HasFDerivAt (fun u : ℝ => q + u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const _).const_add q |>.congr_fderiv (by ext; simp)
  have h1 := mfderiv_comp_of_eq (x := (0 : ℝ))
    (hψ.isFibreChart.contMDiff.mdifferentiableAt (by simp) (x := q))
    hg.differentiableAt.mdifferentiableAt (by simp)
  have h2 : ψ ∘ (fun u : ℝ => q + u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      fun u => ((ψ q).1, (ψ q).2 + u) := by
    funext u
    refine Prod.ext ?_ ?_
    · show (ψ _).1 = (ψ q).1
      rw [hψ.isFibreChart.proj, hψ.isFibreChart.proj]
      simp
    · show (ψ _).2 = (ψ q).2 + u
      rw [hψ.height, hψ.height]
      simp
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun u : ℝ => ((ψ q).1, (ψ q).2 + u)) 0
      (ContinuousLinearMap.prod (0 : ℝ →L[ℝ] E) (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const _ _).prodMk
      (((hasFDerivAt_id (0 : ℝ)).const_add ((ψ q).2)).hasMFDerivAt)
  rw [h2, h3.mfderiv, mfderiv_eq_fderiv, hg.fderiv] at h1
  set L : Coords →L[ℝ] E × ℝ := mfderiv 𝓘(ℝ, Coords) (I.prod 𝓘(ℝ, ℝ)) ψ q
  have hq : q + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = q := by simp
  rw [hq] at h1
  have h4 := congrArg (fun T : ℝ →L[ℝ] E × ℝ => T r) h1
  show L (r • EuclideanSpace.single 2 1) = _
  exact h4.symm

/-- A framing turned to the upward direction is upward vertical up to the velocity. -/
theorem exists_eq_of_isTurnable (hψ : IsWallChart o A ch ψ) {x : S × ℝ}
    {v f : TangentSpace (I.prod 𝓘(ℝ, ℝ)) x} (h : IsTurnable ψ β θ x v f) {q : Coords}
    (hq : ψ q = x) (h1 : β q = 1) :
    ∃ a r : ℝ, 0 < r ∧ @Eq (E × ℝ) (turnFraming ψ β θ x v f)
      (a • (show E × ℝ from v) + ((0 : E), r)) := by
  subst hq
  obtain ⟨hv, hpos⟩ := h q rfl (Or.inl (by rw [h1]; norm_num))
  set vc := fibreCoord ψ (ψ q) v
  set w := turnCoord (β q) (θ q) vc (fibreCoord ψ (ψ q) f)
  set r := (turnLin (β q) (θ q) (planePart vc (fibreCoord ψ (ψ q) f))).2
  refine ⟨w 0 / vc 0, r, hpos h1, ?_⟩
  have hp : planePart vc (w - r • EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
    have h2 := planePart_turnCoord (β q) (θ q) vc (fibreCoord ψ (ψ q) f)
    have h3 : (turnLin (β q) (θ q) (planePart vc (fibreCoord ψ (ψ q) f))).1 = 0 := by
      simp [turnLin, h1]
    simp only [planePart, Prod.ext_iff] at h2
    simp only [planePart, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Prod.mk_eq_zero]
    constructor
    · simpa [w, h3] using h2.1.trans h3
    · have := h2.2
      simp only [w, r, planePart] at this ⊢
      simp
      linarith
  have hw := (planePart_eq_zero_iff hv).1 hp
  have hw' : w = (w 0 / vc 0) • vc + r • EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [eq_add_of_sub_eq hw]
    simp [hv]
  have h5 := turnFraming_of_mem (β := β) (θ := θ) (mem_range_self (f := ψ) q) v f
  rw [hψ.isFibreChart.fibreInv_apply] at h5
  refine h5.trans ?_
  show fibreVec (I.prod 𝓘(ℝ, ℝ)) ψ q w = _
  set L : Coords →L[ℝ] E × ℝ := mfderiv 𝓘(ℝ, Coords) (I.prod 𝓘(ℝ, ℝ)) ψ q
  refine ((congrArg L hw').trans ((map_add L _ _).trans
    (congrArg₂ (· + ·) (map_smul L (w 0 / vc 0) vc) rfl))).trans ?_
  exact congrArg₂ (fun y z : E × ℝ => (w 0 / vc 0) • y + z)
    (mfderiv_fibreCoord hψ.isFibreChart q v) (fibreVec_single_two hψ q r)

/-- **The turned drawing is transverse**, if `β = 1` at the crossings. -/
theorem IsTurnableDrawing.isTransverseDrawing (hψ : IsWallChart o A ch ψ)
    (h : IsTurnableDrawing ψ β θ c e) (hT : IsTransversePosition A c e)
    (hone : ∀ p ∈ Sigma.fst '' webFrames c e, p.1 ∈ A → ∃ q, ψ q = p ∧ β q = 1) :
    IsTransverseDrawing A (fun i => turnCurve ψ β θ (c i) univ)
      fun j => turnCurve ψ β θ (e j) (Icc 0 1) := by
  have hmem : Sigma.fst '' webFrames (fun i => turnCurve ψ β θ (c i) univ)
      (fun j => turnCurve ψ β θ (e j) (Icc 0 1)) = Sigma.fst '' webFrames c e := by
    rw [h.webFrames_turn hψ, image_image]
    rfl
  refine ⟨fun x => ?_, fun i t ht => ⟨hT.circle i t ht, ?_⟩,
    fun j t ht hA => ⟨hT.edge j t ht hA, ?_⟩, ?_⟩
  · rw [endFrame_turn hψ h.ends]
    exact hT.end_notMem x
  · obtain ⟨q, hq, h1⟩ := hone (c i t).proj ⟨_, Or.inl (mem_iUnion.2
      ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩ ht
    obtain ⟨a, r, hr, he⟩ := exists_eq_of_isTurnable hψ (h.circle i t) hq h1
    exact ⟨a, r, hr, he.trans (congrArg (fun w : E × ℝ => a • w + ((0 : E), r))
      (curveVelocity_congr (mem_univ t) fun _ _ => rfl).symm)⟩
  · obtain ⟨q, hq, h1⟩ := hone (e j t).proj ⟨_, Or.inr (mem_iUnion.2
      ⟨j, t, Ioo_subset_Icc_self ht, 1, 1, 0, one_pos, one_pos, rfl⟩), rfl⟩ hA
    obtain ⟨a, r, hr, he⟩ :=
      exists_eq_of_isTurnable hψ (h.edge j t (Ioo_subset_Icc_self ht)) hq h1
    exact ⟨a, r, hr, he.trans (congrArg (fun w : E × ℝ => a • w + ((0 : E), r))
      (curveVelocity_congr (Ioo_subset_Icc_self ht) fun _ _ => rfl).symm)⟩
  · rw [hmem]
    exact hT.heights

end Skein.SLnCut
