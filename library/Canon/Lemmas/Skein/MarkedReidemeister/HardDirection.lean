/-
Ambient isotopic framed links have diagrams related by isotopies and moves, with the same Tait
numbers.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.TaitInvariance
import Canon.Lemmas.Skein.MarkedReidemeister.Flip.Main
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Skein.SameBands.Cores

/-!
# From an ambient isotopy to isotopies and moves of the diagrams

Let `p : M → F` be the projection of a smooth `I`-bundle with zero section, let the marked
diagrams `D₁`, `D₂` on `F` be realised by the framed links `L₁`, `L₂`, and let `L₁` and `L₂` be
ambient isotopic.  Then `D₁` and `D₂` are related by isotopies of `F` and the moves `R̄₁`, `R̄₂`,
`R̄₃`, and corresponding components have the same Tait number
(`Diagram.MarkedDiagram.exists_moveEquivalentVia_of_ambientIsotopic`).

The diffeotopy carries the bands of `L₁` to bands with the underlying set `L₂`, its cores moving
through a family of core systems; the two families of bands with the same underlying set have
the same bands (`Skein.IsTwistedBandFamily.exists_equiv_band_eq`), and their cores are joined by
a family of core systems (`Skein.IsTwistedBandFamily.exists_isCoreFamily_of_band_eq`); along a
family of core systems the marked shadows change by isotopies and moves, up to opposite corners
(`Diagram.MarkedDiagram.exists_moveChain_of_isCoreFamily`), and opposite corners are exchanged
by second moves
(`Diagram.MarkedDiagram.FlipEquivalent.moveEquivalentVia`).  The Tait numbers are those of the
bands (`Diagram.MarkedDiagram.tait_eq_of_image_eq`).
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Diagram.MarkedDiagram

open Skein Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {n n' : ℕ}

/-- **Ambient isotopic framed links have equivalent diagrams.**  Let `p : M → F` be the
projection of a smooth `I`-bundle with zero section.  If the framed links `L₁`, `L₂` realise the
marked diagrams `D₁`, `D₂` and are ambient isotopic, then a sequence of isotopies and moves
carries `D₁` to `D₂`, and corresponding components have the same Tait number. -/
theorem exists_moveEquivalentVia_of_ambientIsotopic (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (o : Manifold.Orientation I M) {p : M → F} {sec : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p sec)
    {D₁ : MarkedDiagram J F n} {D₂ : MarkedDiagram J F n'} {L₁ L₂ : Set M}
    (h₁ : D₁.IsRealization o p L₁) (h₂ : D₂.IsRealization o p L₂)
    (h : Skein.AmbientIsotopic I L₁ L₂) :
    ∃ e : Fin n ≃ Fin n', D₁.MoveEquivalentVia e D₂ ∧ ∀ i, D₁.tait i = D₂.tait (e i) := by
  obtain ⟨-, b₁, hb₁, rfl⟩ := isRealization_iff.1 h₁
  obtain ⟨-, b₂, hb₂, rfl⟩ := isRealization_iff.1 h₂
  obtain ⟨Φ, hΦ1, hΦ0, -, himg⟩ := h
  -- the image of the first family of bands
  obtain ⟨hc, hCΦ⟩ := exists_isCoreFamily_of_diffeotopy hb₁.1 Φ hΦ1
  have hset : bandSet (fun i q => (Φ (1, b₁ i q)).2) = bandSet b₂ := by
    rw [← himg]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨b₁ i (s, t), ⟨i, s, t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, rfl⟩
  obtain ⟨e, he⟩ := hc.exists_equiv_band_eq hb₂.1 hset
  -- its cores are joined to the cores of the second family
  obtain ⟨ε, C, hC, hC0, hC1⟩ :=
    hc.exists_isCoreFamily_of_band_eq o hE (hb₂.1.comp_equiv e) he
  have hb₂' : IsRealizationBand ((D₂.reindex e).reorient ε) o p
      fun i q => b₂ (e i) (PlaneDiagram.flipParam (ε i) q.1, q.2) := hb₂.reorient_reindex e ε
  obtain ⟨C'', hC'', hC''0, hC''1⟩ := IsCoreFamily.trans hCΦ hC (by
    funext i s
    simp only [hC0])
  have h2π : (2 * Real.pi) ≠ 0 := by positivity
  have hfam : IsCoreFamily2π I fun u i s => C'' u i (s / (2 * Real.pi)) := by
    have e1 : (fun u i s => C'' u i (2 * Real.pi * s / (2 * Real.pi))) = C'' := by
      funext u i s
      rw [mul_div_cancel_left₀ _ h2π]
    show IsCoreFamily I fun u i s => C'' u i (2 * Real.pi * s / (2 * Real.pi))
    rw [e1]
    exact hC''
  have hsh₁ : D₁.IsMarkedShadow o p fun i s => C'' 0 i (s / (2 * Real.pi)) := by
    have e1 : (fun i s => C'' 0 i (s / (2 * Real.pi))) = fun i s => b₁ i (s, 0) := by
      funext i s
      rw [hC''0]
      show (Φ (0, b₁ i (2 * Real.pi * (s / (2 * Real.pi)), 0))).2 = b₁ i (s, 0)
      rw [mul_div_cancel₀ _ h2π, hΦ0]
    rw [e1]
    exact hb₁.isMarkedShadow
  have hsh₂ : ((D₂.reindex e).reorient ε).IsMarkedShadow o p
      fun i s => C'' 1 i (s / (2 * Real.pi)) := by
    have e1 : (fun i s => C'' 1 i (s / (2 * Real.pi))) =
        fun i s => b₂ (e i) (PlaneDiagram.flipParam (ε i) s, 0) := by
      funext i s
      rw [hC''1]
      show C 1 i (2 * Real.pi * (s / (2 * Real.pi))) = _
      rw [mul_div_cancel₀ _ h2π, hC1]
    rw [e1]
    exact hb₂'.isMarkedShadow
  -- the chain of isotopies and moves
  obtain ⟨D', hchain, hflip⟩ := exists_moveChain_of_isCoreFamily hE hE' o hps hfam hsh₁ hsh₂
  have hm : D₁.MoveEquivalentVia (Equiv.refl (Fin n)) ((D₂.reindex e).reorient ε) := by
    have h3 := hchain.moveEquivalentVia.trans' hflip.moveEquivalentVia
    rwa [Equiv.trans_refl] at h3
  have hiso : ((D₂.reindex e).reorient ε).IsotopicVia e D₂ :=
    (isotopicVia_reindex' D₂ e).of_reorient ε
  refine ⟨e, ?_, fun i => ?_⟩
  · have h3 := MoveEquivalentVia.isotopy hm hiso
    rwa [Equiv.refl_trans] at h3
  · refine tait_eq_of_image_eq hE hE' o hps hb₁ hb₂ Φ hΦ1 hΦ0 ?_
    rw [← band_comp (fun x => (Φ (1, x)).2) b₁ i]
    exact he i

end Diagram.MarkedDiagram
