/-
Sections of the spinor line bundle with simple zeros along holomorphic graphs in a tube.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetSection

/-!
# Sections along graphs in a tube

In a tube about a closed orbit the graph of a function of the time and the angle has complex tangent
planes if the function is a solution of a linear equation. Then the graph is locally the set of
simple zeros of a section of the spinor line bundle.

## Main results

* `SeibergWitten.VortexSurface.exists_isSectionAt_of_graph`: the section.
-/

open Complex Filter Set Topology
open scoped ContDiff Manifold Quaternion

namespace SeibergWitten.VortexSurface

open VortexEnd VortexLine

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {k : ι → ℕ} {C : Set (ℝ × Y)} {i : ι}

/-- **Graphs in a tube** with complex tangent planes are the simple zeros of local sections. -/
theorem exists_isSectionAt_of_graph (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius →
      v (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0]) {ζ : ℝ × ℝ → ℂ}
    (hp : ∀ s t, ζ (s, t + (T i).period) = ζ (s, t)) {q : ℝ × ℝ}
    (hζ : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ ζ x ∧ fderiv ℝ ζ x (0, 1) =
      flow ((T i).rotation x.2) ((T i).shear x.2) (ζ x) + I * fderiv ℝ ζ x (1, 0))
    (hr : ‖ζ q‖ < (T i).radius) (hC : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (q.1, q.2, ζ q),
      (x.1, T i x.2) ∈ C ↔ x.2.2 = ζ (x.1, x.2.1))
    (hk : ∀ i' t, k i' ≠ 0 → T i (q.2, ζ q) ≠ T i' (t, 0)) :
    ∃ τ, IsSectionAt he u v T k C τ (q.1, T i (q.2, ζ q)) := by
  let f (x : ℝ × ℝ × ℂ) : ℂ := x.2.2 - ζ (x.1, x.2.1)
  let τ (s : ℝ) : Y → ℍ[ℝ] := (T i).extend fun p => orbitSpinor (f (s, p))
  have hτ {x : ℝ × ℝ × ℂ} (hx : ‖x.2.2‖ < (T i).radius) : τ x.1 (T i x.2) = orbitSpinor (f x) :=
    (T i).extend_apply (fun t z => by simp only [f, hp]) hx
  have h0 (z : ℂ) : orbitSpinor z = 0 ↔ z = 0 := by
    rw [← norm_eq_zero, norm_orbitSpinor, norm_eq_zero]
  have hq : Tendsto (fun x : ℝ × ℝ × ℂ => (x.1, x.2.1)) (𝓝 (q.1, q.2, ζ q)) (𝓝 q) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto (q.1, q.2, ζ q)
  have hr' : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (q.1, q.2, ζ q), ‖x.2.2‖ < (T i).radius :=
    (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt_const hr
  have key : ∀ᶠ p in 𝓝 (q.1, T i (q.2, ζ q)),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => τ q.1 q.2) p ∧
      imQ (v p.2) * τ p.1 p.2 = τ p.1 p.2 * imQ (direction he u p.2) ∧ (τ p.1 p.2 = 0 ↔ p ∈ C) ∧
      (p ∈ C → (∀ b, defect e v τ p.1 p.2 b = 0) ∧ ∃ b, pathDeriv e τ p.1 p.2 b ≠ 0) := by
    filter_upwards [eventually_exists_tube (he := he) (T i) hr (r := q.1)
      (((hq.eventually hζ).and hC).and (eventually_eventually_nhds.2 hr'))]
      with ⟨r, y⟩ ⟨p, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5, h6⟩
    obtain rfl : T i p = y := h6
    have h7 : ContDiffAt ℝ ∞ f (r, p) := (contDiff_snd.comp contDiff_snd).contDiffAt.sub
      (ContDiffAt.comp (g := ζ) (f := fun x : ℝ × ℝ × ℂ => (x.1, x.2.1)) (r, p) h1
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt)
    have h8 : (fun x : ℝ × ℝ × ℂ => τ x.1 (T i x.2)) =ᶠ[𝓝 (r, p)] fun x => orbitSpinor (f x) :=
      h4.mono fun x hx => hτ hx
    have h9 : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ × ℂ => τ x.1 (T i x.2)) (r, p) :=
      (contDiff_orbitSpinor.contDiffAt.comp _ h7).congr_of_eventuallyEq h8
    have h10 : τ r (T i p) = orbitSpinor (f (r, p)) := hτ (x := (r, p)) h5
    refine ⟨contMDiffAt_path_of_tube (he := he) (T i) (q := (r, p)) h5 h9, ?_, ?_, fun h11 => ?_⟩
    · show imQ (v (T i p)) * τ r (T i p) = τ r (T i p) * imQ (direction he u (T i p))
      rw [h10, (hT p h5).1, (hT p h5).2, imQ_mul_orbitSpinor]
    · show τ r (T i p) = 0 ↔ _
      rw [h10, h3, h0, sub_eq_zero]
    · set c := fderiv ℝ ζ (r, p.1) (1, 0)
      have h12 (b : ℍ[ℝ]) : pathDeriv e τ r (T i p) b =
          orbitSpinor (⟨b.imJ, b.imK⟩ - (b.re + b.imI * I) * c) := by
        refine (pathDeriv_tube (he := he) (T i) (q := (r, p)) h5
          (h9.differentiableAt (by simp)) b).trans ?_
        have h13 : HasFDerivAt f _ (r, p) := (hasFDerivAt_snd.comp (r, p) hasFDerivAt_snd).sub
          (HasFDerivAt.comp (g := ζ) (f := fun x : ℝ × ℝ × ℂ => (x.1, x.2.1)) (r, p)
            (h1.differentiableAt (by simp)).hasFDerivAt
            (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp (r, p) hasFDerivAt_snd)))
        have h14 : ((b.re, b.imI) : ℝ × ℝ) = b.re • (1, 0) + b.imI • (0, 1) := by simp
        rw [h8.fderiv_eq, (fderiv_orbitSpinor h13.differentiableAt).2, h13.fderiv]
        have h15 : (b.imI • (T i).field 0 p + (0, ⟨b.imJ, b.imK⟩) : ℝ × ℂ) = (b.imI,
            b.imI • flow ((T i).rotation p.1) ((T i).shear p.1) p.2 + ⟨b.imJ, b.imK⟩) := by
          simp [LinearTube.field]
        rw [h15]
        refine congrArg orbitSpinor ?_
        change b.imI • flow ((T i).rotation p.1) ((T i).shear p.1) p.2 + ⟨b.imJ, b.imK⟩ -
          fderiv ℝ ζ (r, p.1) (b.re, b.imI) = _
        rw [h14, map_add, map_smul, map_smul, h2, ← h3.1 h11]
        simp only [real_smul]
        ring
      constructor
      · intro b
        change defect e v τ r (T i p) b = 0
        rw [defect, h12, h12, (hT p h5).1]
        ext <;> simp [orbitSpinor_components, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        · ring
        · ring
      · refine ⟨⟨0, 0, 1, 0⟩, fun h => ?_⟩
        have h16 := (h0 _).1 ((h12 _).symm.trans h)
        simpa using congrArg re h16
  have h2 : ∀ᶠ p in 𝓝 (q.1, T i (q.2, ζ q)), ∀ i' t, k i' ≠ 0 → p.2 ≠ T i' (t, 0) :=
    eventually_notMem_core hk
  refine ⟨τ, key.mono fun p hp => hp.1, key.mono fun p hp => hp.2.1, ?_,
    key.mono fun p hp h => (hp.2.2.2 h).1, fun h => (key.self_of_nhds.2.2.2 h).2,
    fun i' t hk' ht => absurd ht (hk i' t hk')⟩
  filter_upwards [key, h2] with p h3 h4
  rw [h3.2.2.1, or_iff_left]
  exact fun ⟨i', t, hk', ht⟩ => h4 i' t hk' ht

end SeibergWitten.VortexSurface
