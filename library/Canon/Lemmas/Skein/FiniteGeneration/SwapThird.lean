/-
The third system of curves of the strip swap is a result of the swap.
-/
import Canon.Lemmas.Skein.FiniteGeneration.SwapSmoothing
import Canon.Lemmas.Skein.FiniteGeneration.SwapStrip
import Canon.Lemmas.Skein.FiniteGeneration.SwapCount
import Canon.Lemmas.Skein.FiniteGeneration.LocalResolution

/-!
# The third system of curves of the strip swap

The third system of curves of the strip swap is the smoothing of the crossing of the two
connectors of the stack by the two turn-backs: its points are the points of the stack off the
standard ball of the chart at the crossing, and the points of the two arcs of the `0`-smoothing
in this ball.  A core system with regular shadows which has these points, and whose crossings
are crossings of the stack other than the crossing of the connectors, is a result of the swap
(`Skein.StripSwap.IsSwapOf`): the turn-backs lie over the rectangle of the chart off its middle
line, so that over the middle line the system has the points of the stack except for the two
points of the connectors over their crossing.

## Main results

* `Skein.StripSwap.isCompact_rect`: the rectangle of the chart is compact.
* `Skein.StripSwap.Setup.continuous_crossChart`: the chart at the crossing is continuous.
* `Skein.StripSwap.Setup.isSwapOf_of_points`: the third system of curves is a result of the
  swap.
-/

open Set Function Filter

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.StripSwap

open Skein.Fibred

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

omit [ChartedSpace H F] in
/-- The rectangle of a chart onto the plane is compact. -/
theorem isCompact_rect {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (he : e.target = univ) (d : ℝ) : IsCompact (rect e d) := by
  have hsymm : Continuous e.symm := by
    rw [← continuousOn_univ, ← he]
    exact e.continuousOn_symm
  have hvec : Continuous fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2)) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
      · simpa using (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    exact h.continuous
  have heq : rect e d = (fun p : ℝ × ℝ => e.symm !₂[p.1, p.2]) '' (Icc 0 1 ×ˢ Icc (-d) d) := by
    ext y
    constructor
    · rintro ⟨v, ⟨h0, h1, h2⟩, rfl⟩
      refine ⟨(v 0, v 1), ⟨⟨h0, h1⟩, abs_le.1 h2⟩, ?_⟩
      have hv : (!₂[v 0, v 1] : EuclideanSpace ℝ (Fin 2)) = v := by
        ext i
        fin_cases i <;> simp
      show e.symm !₂[v 0, v 1] = e.symm v
      rw [hv]
    · rintro ⟨p, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
      exact ⟨!₂[p.1, p.2], ⟨by simpa using h0, by simpa using h1, by simpa using abs_le.2 h2⟩,
        rfl⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image (hsymm.comp hvec)

variable [IsManifold I ∞ F] {o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
  {K : ℝ → F × ℝ} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {P : Profile}
  {ι : Type*} {h : ι → ℝ → ℝ} {sa sb : ℝ}

namespace Setup

variable (hS : Setup o K e P h sa sb)

include hS

/-- The chart at the crossing of the connectors is continuous. -/
theorem continuous_crossChart (τ : ℝ) : Continuous (crossChart e P τ) := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 1 :=
    contDiff_euclidean.1 contDiff_id 1
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    contDiff_euclidean.1 contDiff_id 2
  have hq : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[P.x₀ + P.c * P.Λ * (q 0 + τ * q 1), P.c * (τ * q 1 - q 0),
        hill (τ * q 1) - hill (q 0) + q 2] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_vec3 (contDiff_const.add (contDiff_const.mul (h0.add (contDiff_const.mul h1))))
      (contDiff_const.mul ((contDiff_const.mul h1).sub h0))
      (((contDiff_hill.comp (contDiff_const.mul h1)).sub (contDiff_hill.comp h0)).add h2)
  exact (hS.contMDiff_thick_comp hq).continuous

/-- **The third system of curves of the strip swap is a result of the swap.**  Let `c` be a core
system with regular shadows whose points are the points of the stack off the standard ball of
the chart at the crossing of the connectors together with the points of the two arcs of the
`0`-smoothing in this ball, and whose crossings are crossings of the stack other than the
crossing of the connectors.  Then `c` runs along `K` off the rectangle, crosses the middle line
of the rectangle transversally, has its crossings in the rectangle off the middle line, and has
fewer points than `K` over the sets which meet the rectangle in the middle line only and contain
the two points of the strands on it. -/
theorem isSwapOf_of_points [Finite ι] [T2Space F] {n : ℕ} {c : Fin n → ℝ → F × ℝ}
    (hc : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) c) (hreg : IsRegularOver o Prod.fst c univ)
    (hpts : ∀ x, (∃ i s, c i s = x) ↔
      ((∃ i s, stack K e P sa sb i s = x) ∧ x ∉ crossChart e P 1 '' standardBall) ∨
        x ∈ crossChart e P 1 '' (zeroArcs ∩ standardBall))
    (hcross : crossingSet Prod.fst c ⊆
      crossingSet Prod.fst (stack K e P sa sb) \ {e.symm !₂[P.x₀, 0]}) :
    IsSwapOf o K e P.d c := by
  have he := hS.chart.target_eq
  have hstack := hS.isCoreSystem_stack
  -- the turn-backs lie over the rectangle, off its middle line
  have hT : ∀ x ∈ crossChart e P 1 '' (zeroArcs ∩ standardBall),
      x.1 ∈ rect e P.d ∧ ∀ ξ : ℝ, x.1 ≠ e.symm !₂[ξ, 0] := by
    rintro x ⟨q, hq, rfl⟩
    refine ⟨crossChart_fst_mem_rect hq.2, fun ξ hξ => ?_⟩
    obtain ⟨ξ', t, hx, -, -, -, ht⟩ := exists_of_mem_zeroArcs (e := e) (P := P) hq
    exact ht (eq_of_symm_eq he (hx.symm.trans hξ)).2
  have hB : IsClosed (crossChart e P 1 '' standardBall) :=
    (isCompact_standardBall.image (hS.continuous_crossChart 1)).isClosed
  have hBrect : ∀ x ∈ crossChart e P 1 '' standardBall, x.1 ∈ rect e P.d := by
    rintro x ⟨q, hq, rfl⟩
    exact crossChart_fst_mem_rect hq
  have hW : IsOpen {x : F × ℝ | x.1 ∉ rect e P.d} :=
    (isCompact_rect he P.d).isClosed.isOpen_compl.preimage continuous_fst
  -- off the rectangle, and off the ball, the points of `c` are points of the stack
  have hoff : ∀ x ∈ {x : F × ℝ | x.1 ∉ rect e P.d}, (∃ j s, c j s = x) →
      ∃ i s, stack K e P sa sb i s = x := by
    intro x hx hcx
    rcases (hpts x).1 hcx with ⟨hst, -⟩ | hx'
    · exact hst
    · exact absurd (hT x hx').1 hx
  have hoffB : ∀ x ∈ (crossChart e P 1 '' standardBall)ᶜ, (∃ j s, c j s = x) →
      ∃ i s, stack K e P sa sb i s = x := by
    intro x hx hcx
    rcases (hpts x).1 hcx with ⟨hst, -⟩ | ⟨q, hq, rfl⟩
    · exact hst
    · exact absurd (mem_image_of_mem _ hq.2) hx
  refine ⟨hc, hreg, fun i s hx => ?_, fun f i s hx hf => ?_, fun i s ξ h0 h1 hx => ?_,
    fun y hy => ?_, fun Γ hΓ h0 h1 hfin => ?_⟩
  · -- shadow
    obtain ⟨j, s', hj⟩ := hoff (c i s) hx ⟨i, s, rfl⟩
    rw [← hj] at hx ⊢
    exact hS.shadow_stack j hx
  · -- transfer
    refine hstack.deriv_comp_ne_zero_of_forall hc hW hoff (j := i) (s₀ := s) hx
      (f := fun x => f x.1) fun j s' hj => ?_
    refine hS.transfer_stack j f (by rw [hj]; exact hx) fun s'' hs'' => hf s'' ?_
    rw [hs'', hj]
  · -- transverse
    have hxB : c i s ∈ (crossChart e P 1 '' standardBall)ᶜ := by
      rcases (hpts (c i s)).1 ⟨i, s, rfl⟩ with ⟨-, hnot⟩ | hx'
      · exact hnot
      · exact absurd hx ((hT _ hx').2 ξ)
    refine hstack.deriv_comp_ne_zero_of_forall hc hB.isOpen_compl hoffB (j := i) (s₀ := s) hxB
      (f := fun x => e x.1 1) fun j s' hj => ?_
    exact hS.transverse_stack j h0 h1 (by rw [hj]; exact hx)
  · -- crossing
    obtain ⟨hy1, hy2⟩ := hcross hy
    rcases hS.crossingSet_stack hy1 with hy0 | ⟨ξ, t, hyeq, hξ0, hξ1, ht, ht0⟩
    · exact absurd hy0 hy2
    · exact ⟨ξ, t, hyeq, hξ0.le, hξ1.le, ht, ht0⟩
  · -- hits
    refine hS.ncard_lt_of_forall (S := {x | ∃ i s, c i s = x}) h0 h1 hfin (K 0) ?_
    intro x hxS hxΓ
    left
    -- a point over `Γ` and over the rectangle lies over the middle line
    have hmid : x.1 ∈ rect e P.d → ∃ ξ : ℝ, x.1 = e.symm !₂[ξ, 0] := by
      intro hxr
      obtain ⟨v, hv, hveq⟩ := hΓ ⟨hxΓ, hxr⟩
      have hv' : v 1 = 0 := hv
      refine ⟨v 0, ?_⟩
      rw [← hveq]
      congr 1
      ext i
      fin_cases i
      · simp
      · simpa using hv'
    rcases (hpts x).1 hxS with ⟨⟨i, s, hs⟩, hnot⟩ | hx'
    · rcases (hS.mem_range_stack_iff i x).1 ⟨s, hs⟩ with hσ | ⟨t, ht, rfl⟩
      · exact ⟨i, hσ⟩
      · exfalso
        obtain ⟨ξ, hξ⟩ := hmid (by rw [thick_fst]; exact conn_mem_rect e P i ht)
        rw [thick_fst] at hξ
        have ht0 : t = 0 := (eq_of_symm_eq he hξ).2
        apply hnot
        rw [ht0]
        exact conn_mem_ball i (by rw [abs_zero]; linarith [P.c_pos])
    · exfalso
      obtain ⟨ξ, hξ⟩ := hmid (hT x hx').1
      exact (hT x hx').2 ξ hξ

end Setup

end Skein.StripSwap
