/-
Germs of diffeomorphisms at the centre of a disc come from the disc.
-/
import Canon.Lemmas.Manifold.DiscPush

/-!
# Germs at the centre of a disc

A diffeomorphism that fixes the centre of a disc and preserves the orientation there agrees near
the centre with a diffeomorphism of the disc with compact support.

## Main results

* `Manifold.exists_diffeomorph_eventually_eq`.
-/

open Set Function Filter Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

/-- **Germs at the centre of a disc come from the disc.** -/
theorem exists_diffeomorph_eventually_eq {o : Orientation J M} {q : E → M}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, E) J ∞ q) (hqi : Injective q) {d : M → M}
    (hd : ContMDiff J J ∞ d) (ho : o.PreservesAt o d (q 0)) (h0 : d (q 0) = q 0) :
    ∃ (Φ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) (C : Set E), IsCompact C ∧ (∀ z ∉ C, Φ z = z) ∧
      ∀ᶠ z in 𝓝 0, q (Φ z) = d (q z) := by
  obtain ⟨oE, hqo⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp) hq o
  set ψ : E → E := fun z => invFun q (d (q z)) with hψ
  set W : Set E := (d ∘ q) ⁻¹' range q
  have hW : IsOpen W :=
    hq.isOpenMap.isOpen_range.preimage (hd.continuous.comp hq.contMDiff.continuous)
  have h0W : (0 : E) ∈ W := ⟨0, h0.symm⟩
  have hqψ : ∀ z ∈ W, q (ψ z) = d (q z) := fun z hz => invFun_eq hz
  have hψ0 : ψ 0 = 0 := hqi ((hqψ 0 h0W).trans h0)
  have hinv : ∀ z, ContMDiffAt J 𝓘(ℝ, E) ∞ (invFun q) (q z) := fun z => by
    refine (hq z).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hq z).localInverse_eventuallyEq_right] with y hy
    exact hqi ((invFun_eq (f := q) ⟨_, hy⟩).trans hy.symm)
  have hψs : ∀ z ∈ W, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ z := fun z hz => by
    have h1 := hinv (ψ z)
    rw [hqψ z hz] at h1
    exact h1.comp z ((hd.comp hq.contMDiff).contMDiffAt)
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCW, hχ0⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : E))) hW (singleton_subset_iff.2 h0W)
  set g : E → E := fun z => χ z • ψ z with hgdef
  have hg : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact hχ.contDiffAt.smul (contMDiffAt_iff_contDiffAt.1 (hψs x hx))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hx (hCW h)] with y hy
      simp [g, hχ0 y hy]
  have hgψ : g =ᶠ[𝓝 0] ψ := by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) 0 rfl] with y hy
    simp [g, hy]
  have h1 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o (q ∘ ψ) 0 := by
    refine (ho.comp (hqo 0) (hd.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hW.mem_nhds h0W] with w hw using (hqψ w hw).symm
  have h2 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt (Orientation.ofModel 𝓘(ℝ, E) oE) g 0 := by
    have h3 := (hqo (ψ 0)).of_comp_left h1 ((hq.contMDiff _).mdifferentiableAt (by simp))
      ((hψs 0 h0W).mdifferentiableAt (by simp))
    exact Orientation.PreservesAt.congr_of_eventuallyEq h3 hgψ.symm
  obtain ⟨Φ, ⟨Ψ, -, -, -, -, h4, K, hK, -, hid⟩, hΦ⟩ := exists_isPush_comp_eventuallyEq
    (o := Orientation.ofModel 𝓘(ℝ, E) oE) (W := univ) isOpen_univ isPreconnected_univ
    contMDiff_id hg.contMDiff (Orientation.preservesAt_id _ _) h2 trivial trivial
  refine ⟨Φ, K, hK, fun z hz => (h4 z).symm.trans (hid 1 z hz), ?_⟩
  filter_upwards [hΦ, hgψ, hW.mem_nhds h0W] with z hz hz' hzW
  rw [← hqψ z hzW, ← hz', ← hz, id]

end Manifold
