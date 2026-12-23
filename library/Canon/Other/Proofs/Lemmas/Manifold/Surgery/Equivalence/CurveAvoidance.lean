import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Sphere
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Surgery on the sphere off given curves

A result of surgery on the three-sphere is surgery on a link in space such that finitely many
given curves of the result come from curves in space off the link: the new cores are displaced
from the curves, and a point over none of them is turned to the north pole.

## Main results

* `Canon.IsSurgeryEquivalent.exists_isSurgeryGluing_avoiding`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

/-- Countably many smooth curves do not fill a three-manifold. -/
theorem exists_notMem_range_curves {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    {ι : Type*} [Countable ι] {c : ι → ℝ → M} (hc : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c j)) :
    ∃ x, ∀ j t, c j t ≠ x := by
  classical
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (Classical.arbitrary M)
  let f : ι → ℝ → EuclideanSpace ℝ (Fin 3) := fun j t => φ (c j t)
  let S : ι → Set ℝ := fun j => c j ⁻¹' φ.source
  have hdim : dimH (⋃ j, f j '' S j) < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun j => ?_)
      (show (1 : ENNReal) < finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)
    refine (dimH_image_le_of_locally_lipschitzOn fun t ht => ?_).trans
      ((dimH_mono (subset_univ _)).trans (Real.dimH_univ_eq_finrank ℝ).le) |>.trans (by simp)
    have hf : ContDiffAt ℝ 1 (f j) t :=
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffOn_chart.contMDiffAt
        (φ.open_source.mem_nhds ht)).comp t (hc j t))).of_le (by simp)
    obtain ⟨C, u, hu, hC⟩ := hf.exists_lipschitzOnWith
    exact ⟨C, u, mem_nhdsWithin_of_mem_nhds hu, hC⟩
  obtain ⟨y, hy, hyt⟩ := (dense_compl_of_dimH_lt_finrank hdim).exists_mem_open φ.open_target
    ⟨_, φ.map_source (mem_chart_source _ _)⟩
  refine ⟨φ.symm y, fun j t e => hy (mem_iUnion.2 ⟨j, t, ?_, ?_⟩)⟩
  · show c j t ∈ φ.source
    rw [e]; exact φ.map_target hyt
  · show φ (c j t) = y
    rw [e, φ.right_inv hyt]

open SphereThree

/-- A result of surgery on the three-sphere is surgery on a link in space, off which given
curves come from space. -/
theorem IsSurgeryEquivalent.exists_isSurgeryGluing_avoiding {N : ClosedOrientedManifold 3}
    (hN : IsSurgeryEquivalent orientedSphereThree N) {m : ℕ} {c : Fin m → ℝ → N.carrier}
    (hc : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c j)) :
    ∃ (K : Link) (T : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → N.carrier) (σ : Fin K.numComponents → ℝ × ℂ → N.carrier),
      K.IsSurgeryGluing N.orientation T ψ σ ∧
        ∀ j t, ∃ x ∉ K.image, ψ (toSphereThree x) = c j t := by
  obtain ⟨n, τ, σ, ψ, g⟩ := hN
  have : Nonempty orientedSphereThree.carrier := ⟨northPole⟩
  have : Nonempty N.carrier := ⟨ψ northPole⟩
  -- the new cores leave the curves
  obtain ⟨f, hfb, hfl, hfo, hfd⟩ := g.target_tubes.exists_displacement_of_avoiding N.orientation
    (X := ⋃ j, range (c j)) fun i => by
      obtain ⟨a, ha0, ha⟩ := g.target_tubes.exists_disc_avoiding_curves hc i
      exact ⟨a, ha0, fun s hm => by
        obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
        exact ha s j t e.symm⟩
  rw [← tubeCores_comp] at hfd
  have g₁ := g.comp_diffeomorphism (P := N.carrier) hfb hfl hfo
  set σ₁ := fun i => f ∘ σ i
  set ψ₁ := f ∘ ψ
  -- a point over neither is turned to the north pole
  obtain ⟨y, hy⟩ := exists_notMem_range_curves
    (c := Sum.elim c fun i t => σ₁ i (t, 0)) (by
      rintro (j | i)
      · exact hc j
      · exact (g₁.target_tubes.isLocalDiffeomorph i).contMDiff.comp
          (contMDiff_id.prodMk_space contMDiff_const))
  have hyσ : y ∉ tubeCores σ₁ := fun hm => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
    exact hy (.inr i) t e
  obtain ⟨p, hp, hpy⟩ := g₁.image_compl.ge hyσ
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨h, hh, hhp⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    (F := orientedSphereThree.carrier) isOpen_univ isPreconnected_univ
    (mem_univ p) (mem_univ (northPole : SphereThree))
  obtain ⟨hd, hhd⟩ := hh.exists_diffeomorph
  have hhb : Bijective h := hhd ▸ hd.bijective
  have hhl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h := hhd ▸ hd.isLocalDiffeomorph
  have g₂ := (g₁.symm.comp_diffeomorphism (P := orientedSphereThree.carrier) hhb hhl
    hh.isCompactlyIsotopicToId.isOrientationPreserving).symm
  set F := h ∘ invFunOn ψ₁ (tubeCores τ)ᶜ
  set ψ₂ := invFunOn F (tubeCores σ₁)ᶜ
  have hF : ∀ z ∉ tubeCores σ₁, F z ∉ tubeCores fun i => h ∘ τ i := fun z hz hm => by
    rw [tubeCores_comp] at hm
    obtain ⟨w, hw, hwz⟩ := hm
    exact (g₁.invFunOn_spec hz).1 (hhb.injective hwz ▸ hw)
  have hψF : ∀ z ∉ tubeCores σ₁, ψ₂ (F z) = z := fun z hz =>
    InjOn.leftInvOn_invFunOn (g₁.symm.comp_diffeomorphism (P := orientedSphereThree.carrier) hhb hhl
      hh.isCompactlyIsotopicToId.isOrientationPreserving).injOn hz
  have hFy : F y = northPole := by
    show h (invFunOn ψ₁ (tubeCores τ)ᶜ y) = _
    rw [← hpy, g₁.injOn.leftInvOn_invFunOn hp, hhp]
  have hnorth : northPole ∉ tubeCores fun i => h ∘ τ i := hFy ▸ hF y hyσ
  obtain ⟨δ, hδ, hin⟩ := g₂.source_tubes.exists_shrink_subset
    (isOpen_compl_singleton (x := (northPole : orientedSphereThree.carrier)))
    fun z hz e => hnorth ((mem_singleton_iff.1 e) ▸ hz)
  obtain ⟨K, T, σ', hgl, hK⟩ := (g₂.shrink hδ).exists_isSurgeryGluing fun i q => hin i q
  refine ⟨K, T, ψ₂, σ', hgl, fun j t => ?_⟩
  have hct : c j t ∉ tubeCores σ₁ := fun hm =>
    disjoint_left.1 hfd hm (mem_iUnion.2 ⟨j, t, rfl⟩)
  have hne : F (c j t) ≠ northPole := fun e => hy (.inl j) t (by
    have := hψF _ hct
    rw [e, ← hFy, hψF y hyσ] at this
    exact this.symm)
  refine ⟨ofSphereThree (F (c j t)), fun hm => ?_, ?_⟩
  · have hsph : F (c j t) ∈ K.sphereImage := ⟨_, hm, toSphereThree_ofSphereThree hne⟩
    exact hF _ hct ((tubeCores_squeeze (τ := fun i => h ∘ τ i) δ).le (hK.le hsph))
  · rw [toSphereThree_ofSphereThree hne, hψF _ hct]

end Canon

end
