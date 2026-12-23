import Canon.Lemmas.Skein.SLnCut.SweepDefs
import Canon.Lemmas.Skein.SLnCut.Transverse

/-!
# Transverse position does not depend on the parametrisation

Two parametrisations of one web, with the same oriented framed points and vertices, are in
transverse position to a wall off the boundary together.

## Main results

* `Skein.IsTransversePosition.congr_param`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE nC' nE' : ℕ} {A : Set S}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A parametrisation with the same oriented framed points and vertices is in transverse position
too. -/
theorem IsTransversePosition.congr_param (h : IsTransversePosition A c e)
    (hb : Disjoint A (I.boundary S)) (hp : IsWebParam n c e) (hp' : IsWebParam n c' e')
    (hf : webFrames c' e' = webFrames c e) (hv : webVertices e' = webVertices e) :
    IsTransversePosition A c' e' := by
  have hend : ∀ x, (endFrame e' x).proj.1 ∉ A := by
    intro x hA
    have hi : (endFrame e' x).proj.1 ∈ I.interior S :=
      (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hbd =>
        Set.disjoint_left.1 hb hA hbd
    obtain ⟨-, y, hy⟩ : (endFrame e' x).proj ∈ webVertices e := hv ▸ ⟨hi, x, rfl⟩
    exact h.end_notMem y (by rw [hy]; exact hA)
  -- the directions over the wall are transverse
  have hdir : ∀ x ∈ webFrames c e, x.1.1 ∈ A → ∃ U ∈ 𝓝 x.1.1, ∃ φ : S → ℝ,
      ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧ A ∩ U = {z ∈ U | φ z = 0} ∧
      mfderiv I 𝓘(ℝ) φ x.1.1 (show E × ℝ from x.2.1).1 ≠ 0 := by
    have key : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) (t α : ℝ),
        IsFramedCurve F s → s ∈ 𝓝 t → IsTransverseAtB I A (fun r => (F r).proj.1) t → 0 < α →
        ∃ U ∈ 𝓝 (F t).proj.1, ∃ φ : S → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧
          A ∩ U = {z ∈ U | φ z = 0} ∧
          mfderiv I 𝓘(ℝ) φ (F t).proj.1 (α • (show E × ℝ from curveVelocity F s t)).1 ≠ 0 := by
      rintro F s t α hF hs ⟨U, hU, φ, hφ, hAU, d, hd0, hd⟩ hα
      refine ⟨U, hU, φ, hφ, hAU, fun h0 => mul_ne_zero hα.ne' hd0 ?_⟩
      have he := (hasDerivAt_comp_velocity hs
        ((hφ.contMDiffAt hU).mdifferentiableAt (by simp)) hF.1).unique hd
      rw [← he]
      exact ((map_smul (mfderiv I 𝓘(ℝ) φ (F t).proj.1) α _).symm.trans h0 :)
    intro x hx hA
    rcases hx with hx | hx <;> obtain ⟨i, t, ht, α, β, γ, hα, -, rfl⟩ := mem_iUnion.1 hx
    · exact key (c i) univ t α (hp.1 i).1 Filter.univ_mem (h.circle i t hA) hα
    · have ht' : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 fun h0 => h.end_notMem (i, false) (by subst h0; exact hA),
          lt_of_le_of_ne ht.2 fun h1 => h.end_notMem (i, true) (by subst h1; exact hA)⟩
      exact key (e i) (Icc 0 1) t α (hp.2.1 i).1 (Icc_mem_nhds ht'.1 ht'.2) (h.edge i t ht' hA) hα
  have htr : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ) (t : ℝ),
      IsFramedCurve F s → s ∈ 𝓝 t → (F t).proj.1 ∈ A →
      (⟨(F t).proj, curveVelocity F s t, (F t).2⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈
        webFrames c' e' → IsTransverseAtB I A (fun r => (F r).proj.1) t := by
    intro F s t hF hs hA hx
    obtain ⟨U, hU, φ, hφ, hAU, hne⟩ := hdir _ (hf ▸ hx) hA
    exact ⟨U, hU, φ, hφ, hAU, _, hne,
      hasDerivAt_comp_velocity hs ((hφ.contMDiffAt hU).mdifferentiableAt (by simp)) hF.1⟩
  refine ⟨hend, fun i t hA => htr _ _ _ (hp'.1 i).1 Filter.univ_mem hA
      (.inl (mem_iUnion.2 ⟨i, t, trivial, 1, 1, 0, one_pos, one_pos, by simp⟩)),
    fun j t ht hA => htr _ _ _ (hp'.2.1 j).1 (Icc_mem_nhds ht.1 ht.2) hA
      (.inr (mem_iUnion.2 ⟨j, t, Ioo_subset_Icc_self ht, 1, 1, 0, one_pos, one_pos, by simp⟩)),
    by rw [hf]; exact h.heights⟩

end Skein
