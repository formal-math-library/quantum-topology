/-
A band moving transversally among fixed bands is a move with finitely many hits.
-/
import Canon.Lemmas.Skein.Transparency.HitSet
import Canon.Lemmas.Skein.Transparency.MovingBand

/-!
# The hits of a transversal motion

If the core of a moving band crosses the fixed cores transversally only, it hits them finitely
often, so the motion is a move of a band (`Skein.IsBandMove`) with the finite set of its hits.

## Main results

* `Skein.IsTransverseHit.injective_coprod`: transversality as an injective joint differential.
* `Skein.exists_isBandMove`: the move of a transversal motion.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}

omit [IsManifold I ∞ M] [T2Space M] in
/-- In dimension three a transverse hit has injective joint differential. -/
theorem IsTransverseHit.injective_coprod (hE : Module.finrank ℝ E = 3) {F : ℝ → ℝ × ℝ → M}
    {c : ℝ × ℝ → M} {q : ℝ × ℝ} {r : ℝ} (h : IsTransverseHit I F c q r) :
    Injective ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (coreMap F) q : ℝ × ℝ →L[ℝ] E).coprod
      (-(mfderiv 𝓘(ℝ, ℝ) I (fun x => c (x, 0)) r : ℝ →L[ℝ] E))) := by
  refine Transparency.injective_coprod_neg_of_sup_range_eq_top hE _ _ (eq_top_iff.2 fun v _ => ?_)
  obtain ⟨a, d, hv⟩ := h v
  exact Submodule.mem_sup.2 ⟨_, ⟨a, rfl⟩, _, ⟨d, rfl⟩, hv⟩

omit [IsManifold I ∞ M] in
/-- **The move of a transversal motion.**  A band `F u`, `u ∈ [0, 1]`, of germs of bands whose
core meets the fixed cores only those allowed and only transversally, with band germs at both
ends, is a move with some finite set of hits. -/
theorem exists_isBandMove (hE : Module.finrank ℝ E = 3) {b : Fin n → ℝ × ℝ → M} {i₀ : Fin n}
    {F : ℝ → ℝ × ℝ → M} {Q : Fin n → Prop}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => F p.1 p.2)
    (hper : ∀ u s t, F u (s + 1, t) = F u (s, t))
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I fun _ : Fin 1 => F u)
    (hstart : IsBandGerm I (update b i₀ (F 0))) (hstop : IsBandGerm I (update b i₀ (F 1)))
    (hallowed : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s i r, i ≠ i₀ → coreMap F (u, s) = b i (r, 0) → Q i)
    (htr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ i r, i ≠ i₀ →
      coreMap F (u, s) = b i (r, 0) → IsTransverseHit I F (b i) (u, s) r) :
    ∃ S : Finset (ℝ × ℝ), IsBandMove I b i₀ F Q S := by
  classical
  have hfix : ∀ {i : Fin n}, i ≠ i₀ → update b i₀ (F 0) i = b i := fun hi => update_of_ne hi _ _
  have hfin : {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧
      ∃ i, i ≠ i₀ ∧ ∃ r, coreMap F p = b i (r, 0)}.Finite := by
    have hi : ∀ i ∈ ({i₀}ᶜ : Set (Fin n)), (Prod.fst '' {p ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
        Icc (0 : ℝ) 1 | coreMap F p.1 = b i (p.2, 0)}).Finite := fun i (hi : i ≠ i₀) => by
      have hbi : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun x => b i (x, 0) := by
        have h := hstart.1 i
        rw [hfix hi] at h
        exact h.comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
      exact (Transparency.finite_meetings (contMDiff_coreMap hF) hbi
        ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc) fun p hp he =>
          (htr p.1.1 hp.1.1 p.1.2 hp.1.2 i p.2 hi he).injective_coprod hE).image _
    refine ((Set.toFinite ({i₀}ᶜ : Set (Fin n))).biUnion hi).subset ?_
    rintro p ⟨hu, hs, i, hi₀, r, hr⟩
    refine mem_biUnion (show i ∈ ({i₀}ᶜ : Set (Fin n)) from hi₀)
      ⟨(p, Int.fract r), ⟨⟨⟨hu, Ico_subset_Icc_self hs⟩, Int.fract_nonneg r,
        (Int.fract_lt_one r).le⟩, ?_⟩, rfl⟩
    have hpi : ∀ s t, b i (s + 1, t) = b i (s, t) := fun s t => by
      simpa [hfix hi₀] using hstart.2.1 i s t
    show coreMap F p = b i (Int.fract r, 0)
    have e := apply_add_int_of_periodic hpi ⌊r⌋ (Int.fract r) 0
    rw [Int.fract_add_floor] at e
    rw [hr, e]
  exact ⟨hfin.toFinset,
    { smooth := hF
      periodic := hper
      germ := hgerm
      start := hstart
      stop := hstop
      mem_iff := fun p => hfin.mem_toFinset
      allowed := hallowed
      transverse := fun u hu s hs i r hi he => htr u hu s (Ico_subset_Icc_self hs) i r hi he }⟩

end Skein
