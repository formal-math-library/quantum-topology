/-
Lemmas only: the crossings of a path have local terms.
-/
import Canon.Lemmas.SkeinCount.Invariance.SolidTorus
import Canon.Lemmas.SkeinCount.Walls.Elliptic
import Canon.Lemmas.SkeinCount.Walls.FramingChange
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic

/-!
# The local terms of all crossings

## Main results

* `SkeinsOnBranes.WeightedScheme.exists_hasLocalTermWith_of_isCrossing`: each of the four kinds of
  crossings has a local term, for any exponents of the framing variable.
* `SkeinsOnBranes.RadialBraneFamily.not_isReturnCrossing`: radial branes have no return crossings.

This file contains lemmas only.
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- In an adapted chart the vector field has no zeros. -/
theorem BraneFamily.IsAdaptedChart.mem_offReturn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M] {B : BraneFamily σ IM M}
    {s : ℝ} {U : Set X} {Φ : X → Fin 3 → ℂ} (h : B.IsAdaptedChart s U Φ) {x : X} (hx : x ∈ U)
    (hL : x ∈ B.offReturnAt s) : (x, s) ∈ B.offReturn := by
  obtain ⟨⟨m, rfl⟩, hw⟩ := hL
  obtain ⟨r, hr, hξ⟩ := h.2.2.2.2.2.1 m hx
  refine ⟨m, rfl, fun h0 => hr ?_, hw⟩
  have h1 : (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
      (B.vectorField s m)) = 0 := by
    rw [h0]
    exact map_zero (mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m)
  have h2 := congrFun (hξ.symm.trans h1) 2
  simpa using h2

/-- The chain of a radial brane does not come back, so there are no return crossings. -/
theorem RadialBraneFamily.not_isReturnCrossing {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
    {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (B : RadialBraneFamily σ IM M) {P Ω : Type*} {time : P → ℝ} {curve : Ω → NodalMap E X}
    {γ : ℝ → P} {t : ℝ} {c : Ω} : ¬ IsReturnCrossing B.toBraneFamily time curve γ t c := by
  rintro ⟨-, p, hp, w, hw, hpw, -, htr, -⟩
  exact B.chainMap_notMem _ w hw (hpw ▸ htr.1 hp)

namespace WeightedScheme

variable [T2Space X] {B : BraneFamily σ ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)} {S : WeightedScheme B}
  {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point} {k : S.Param → S.Point → ℤ}

/-- **The local term of a crossing**, of any kind and for any exponents. -/
theorem exists_hasLocalTermWith_of_isCrossing (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (hk : S.IsExponent k) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hc : c ∈ S.moduli (γ t₀))
    (h : S.IsCrossing γ t₀ c)
    (hw : (S.curve c).nodes = ∅ → ∃ w, S.HasLocalWeight γ (Icc 0 1 \ {t₀}) t₀ c w) :
    ∃ P, S.HasLocalTermWith k γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P := by
  have hfin := (S.finite_nodalOver_crossing ht₀ h).1.insert c
  rcases h with h | h | h | h
  · obtain ⟨P, hP⟩ := exists_hasLocalTerm_hyperbolicCrossing hdim hγ ht₀ h
    exact hP.hasLocalTermWith hγ hfin (hk.near _ c hc h.1 fun p hp =>
      NodalMap.IsTransverseOff.mem_offReturn h.2.2.1 (notMem_empty p) hp)
  · obtain ⟨P, hP⟩ := exists_hasLocalTerm_ellipticCrossing hdim hγ ht₀ h
    refine hP.hasLocalTermWith hγ hfin (hk.near _ c hc h.1.1 fun q hq => ?_)
    obtain ⟨-, p, -, hpL, htr, -, _, _, _, _, T, _, _, _, U, Φ, -, -, -, -, -, -, hT, hΦ, hU, -⟩ :=
      h
    by_cases hqp : q = p
    · exact hqp ▸ (hΦ.1 t₀ hT.2.1).mem_offReturn (hU p (Sym2.mem_mk_left _ _)) hpL
    · exact htr.mem_offReturn hqp hq
  · obtain ⟨P, hP⟩ := exists_hasLocalTerm_framingChange hdim hγ ht₀ h (hw h.1.1)
    refine hP.hasLocalTermWith hγ hfin (hk.near _ c hc h.1.1 fun q hq => ?_)
    obtain ⟨-, p, -, ⟨htr, -, hpL⟩, -, _, _, _, T, _, U, Φ, -, -, -, -, hT, hΦ, hU, -⟩ := h
    by_cases hqp : q = p
    · exact hqp ▸ (hΦ.1 t₀ hT.2.1).mem_offReturn hU hpL
    · exact htr.mem_offReturn hqp hq
  · obtain ⟨w, hw⟩ := hw h.1.1
    obtain ⟨K, hK⟩ := hk.crossing (γ t₀) c hc h
    obtain ⟨L₀, hL₀⟩ : ∃ L, (S.curve c).HasLink B (S.time (γ t₀)) L := by
      obtain ⟨he, p, -, w, -, -, -, htr, -, hind, -⟩ := h
      obtain ⟨n, b, hb⟩ := (S.curve c).exists_isBoundaryBand he htr.1 fun q hq => by
        by_cases hqp : q = p
        · exact hqp ▸ fun m hm => (hind m hm).1
        · exact (htr.2.1 q ⟨hq, hqp⟩).2
      exact ⟨_, n, b, hb.1, hb, rfl⟩
    rw [S.nodalOver_returnCrossing h, insert_empty_eq]
    exact ⟨_, hw.hasLocalTermWith hγ ((hK.and
      (S.hasCurveTopology.eventually_hasLink h.1.1 hL₀)).mono
      fun x hx l hl hxl he htr => ⟨hx.1 l hl hxl he htr, hx.2⟩)⟩

end WeightedScheme

end SkeinsOnBranes

end
