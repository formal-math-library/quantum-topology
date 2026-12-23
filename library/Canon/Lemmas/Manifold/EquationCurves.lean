/-
Local equations along the curves of a field which scales them.
-/
import Canon.Lemmas.Manifold.EquationFields
import Canon.Lemmas.Manifold.EquationTime

/-!
# Local equations along curves

Let a field multiply the local equations of a submanifold of codimension two by factors.  A family
of curves in the direction of this field keeps the submanifold, and carries its local equations to
local equations, up to factors and conjugation.

## Main results

* `Manifold.IsEquationSystem.isConformalAt_of_curves`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P]
  {S : Set M} {ι : Type*} {U : ι → Set M} {f : ι → M → ℂ} {X : (x : M) → TangentSpace I x}
  {Φ : ℝ × P → M} {g : P → ℝ}

/-- **Curves in the direction of a field which scales local equations** carry local equations to
local equations. -/
theorem IsEquationSystem.isConformalAt_of_curves (h : IsEquationSystem I S U f) (hS : IsClosed S)
    (hU : S ⊆ ⋃ i, U i) (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ Φ) (hg : ContMDiff J 𝓘(ℝ, ℝ) ∞ g)
    (hX : ∀ p i, Φ p ∈ U i → IsScaledAt X (f i) (Φ p))
    (hd : ∀ p : ℝ × P, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t => Φ (t, p.2)) p.1
      ((1 : ℝ →L[ℝ] ℝ).smulRight (g p.2 • X (Φ p)))) (t : ℝ) (q : P) :
    (Φ (t, q) ∈ S ↔ Φ (0, q) ∈ S) ∧ ∀ i k, Φ (t, q) ∈ U i → Φ (0, q) ∈ U k →
      IsConformalAt J (fun y => f i (Φ (t, y))) (fun y => f k (Φ (0, y))) q := by
  have hline : ∀ q, Continuous fun t => Φ (t, q) := fun q =>
    hΦ.continuous.comp (Continuous.prodMk_left q)
  have hslice : ∀ t, ContMDiff J I ∞ fun y => Φ (t, y) := fun t =>
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  have hfs : ∀ {i} {x : M}, x ∈ U i → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (f i) x := fun {i x} hx =>
    (h.contMDiffOn i).contMDiffAt ((h.isOpen i).mem_nhds hx)
  -- the equations at near times
  have hnear : ∀ {i t q}, Φ (t, q) ∈ U i → ∀ᶠ s in 𝓝 t,
      IsConformalAt J (fun y => f i (Φ (s, y))) (fun y => f i (Φ (t, y))) q := fun {i t q} hx => by
    obtain ⟨k, hk⟩ := hX (t, q) i hx
    have h1 := (hΦ.continuous.continuousAt (x := (t, q))).eventually
      (hk.and ((h.isOpen i).mem_nhds hx))
    refine eventually_isConformalAt_of_hasDerivAt (F := fun p => f i (Φ p))
      (h := fun p => (g p.2 : ℂ) * k (Φ p)) ?_ ?_
    · filter_upwards [h1] with p hp
      exact contMDiffAt_complex_mul (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p
        ((hg.comp contMDiff_snd).contMDiffAt)) (hp.1.1.comp p (hΦ p))
    · filter_upwards [h1] with p hp
      have h2 := ((hfs hp.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 (hd p)
      have h3 : ∀ (L : E →L[ℝ] ℂ) (v : E) (a b : ℂ) (r : ℝ), L v = a * b →
          L ((1 : ℝ) • r • v) = (1 : ℝ) • (r * a * b) := fun L v a b r hv => by
        rw [one_smul, one_smul, map_smul, hv, Complex.real_smul, mul_assoc]
      exact hasDerivAt_iff_hasFDerivAt.2 (h2.hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext_ring (h3 _ _ _ _ _ hp.1.2)))
  have hSΦ : ∀ q t, Φ (t, q) ∈ S ↔ Φ (0, q) ∈ S := fun q t => by
    have hcl : IsClopen {t | Φ (t, q) ∈ S} := by
      refine ⟨hS.preimage (hline q), isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hU ht)
      filter_upwards [hnear hi, (hline q).continuousAt.eventually ((h.isOpen i).mem_nhds hi)] with
        s hs hsi
      exact (h.eq_zero_iff hsi).1 (hs.eq_zero_iff.2 ((h.eq_zero_iff hi).2 ht))
    rcases isClopen_iff.1 hcl with h1 | h1
    · exact iff_of_false (fun h2 => (h1 ▸ h2 : t ∈ (∅ : Set ℝ)))
        fun h2 => (h1 ▸ h2 : (0 : ℝ) ∈ (∅ : Set ℝ))
    · exact iff_of_true (h1 ▸ mem_univ t : t ∈ {t | Φ (t, q) ∈ S})
        (h1 ▸ mem_univ 0 : (0 : ℝ) ∈ {t | Φ (t, q) ∈ S})
  refine ⟨hSΦ q t, fun i j hi hj => ?_⟩
  by_cases hq : Φ (0, q) ∈ S
  · -- the times at which the equations agree up to factors with those at the time zero
    have hcl : IsClopen {t | ∀ i, Φ (t, q) ∈ U i →
        IsConformalAt J (fun y => f i (Φ (t, y))) (fun y => f j (Φ (0, y))) q} := by
      have h1 : ∀ t, ∀ᶠ s in 𝓝 t, (∀ i, Φ (s, q) ∈ U i →
          IsConformalAt J (fun y => f i (Φ (s, y))) (fun y => f j (Φ (0, y))) q) ↔
          ∀ i, Φ (t, q) ∈ U i →
            IsConformalAt J (fun y => f i (Φ (t, y))) (fun y => f j (Φ (0, y))) q := fun t => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hU ((hSΦ q t).2 hq))
        filter_upwards [hnear hk, (hline q).continuousAt.eventually ((h.isOpen k).mem_nhds hk)] with
          s hs hsk
        exact ⟨fun h2 i hi => ((h.isConformalAt hi hk).comp (hslice t)).trans
            (hs.symm.trans (h2 k hsk)),
          fun h2 i hi => ((h.isConformalAt hi hsk).comp (hslice s)).trans (hs.trans (h2 k hk))⟩
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_),
        isOpen_iff_mem_nhds.2 fun t ht => (h1 t).mono fun s hs => hs.2 ht⟩
      exact (h1 t).mono fun s hs hs' => ht (hs.1 hs')
    have h2 := hcl.eq_univ ⟨0, fun i hi => (h.isConformalAt hi hj).comp (hslice 0)⟩
    exact (h2.ge (mem_univ t)) i hi
  · have hev : ∀ {i t}, Φ (t, q) ∈ U i → ∀ᶠ y in 𝓝 q,
        ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun y => f i (Φ (t, y))) y := fun {i t} hi => by
      filter_upwards [(hslice t).continuous.continuousAt.eventually ((h.isOpen i).mem_nhds hi)] with
        y hy using (hfs hy).comp y (hslice t y)
    exact .of_ne_zero (hev hi) (hev hj) (fun h1 => hq ((hSΦ q t).1 ((h.eq_zero_iff hi).1 h1)))
      fun h1 => hq ((h.eq_zero_iff hj).1 h1)

end Manifold
