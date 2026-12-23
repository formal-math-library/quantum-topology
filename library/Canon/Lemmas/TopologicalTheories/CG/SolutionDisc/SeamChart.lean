/-
A flat chart of a surface at a seam between a product collar and a boundary chart.
-/
import Canon.Lemmas.TopManifold.FaceGluing

/-!
# Flat charts at a seam

A space is covered by two closed pieces.  In the first the seam has a product collar in which a
set is a product; in the second the set has a chart into the half-space with the seam as its face.
Then the set has a flat chart at the seam.

Route: the collar takes any prescribed values on the seam, so those of the chart, and two charts
with the same values on a face glue.

## Main results

* `FarTopology.CG.hasFlatChartAt_seam`.
-/

open Set Topology Function TopManifold
open scoped NNReal

noncomputable section

namespace FarTopology.CG

variable {X A B N : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace N]

/-- The values of a boundary chart on a face, as a chart of the face. -/
theorem exists_faceChart [Nonempty N] {g : N → B} (hg : IsEmbedding g)
    (Φ : OpenPartialHomeomorph B (ℝ≥0 × (Fin 3 → ℝ)))
    (hface : ∀ b ∈ Φ.source, (Φ b).1 = 0 ↔ b ∈ range g) :
    ∃ χ : OpenPartialHomeomorph N (Fin 3 → ℝ), χ.source = g ⁻¹' Φ.source ∧
      ∀ n ∈ g ⁻¹' Φ.source, Φ (g n) = (0, χ n) := by
  have h0 : ∀ n ∈ g ⁻¹' Φ.source, Φ (g n) = (0, (Φ (g n)).2) := fun n hn =>
    Prod.ext ((hface _ hn).2 (mem_range_self n)) rfl
  have hinv : ∀ u, (0, u) ∈ Φ.target → g (invFun g (Φ.symm (0, u))) = Φ.symm (0, u) := fun u hu =>
    invFun_eq ((hface _ (Φ.map_target hu)).1 (by rw [Φ.right_inv hu]))
  refine ⟨{ toFun := fun n => (Φ (g n)).2
            invFun := fun u => invFun g (Φ.symm (0, u))
            source := g ⁻¹' Φ.source
            target := (fun u => ((0 : ℝ≥0), u)) ⁻¹' Φ.target
            map_source' := fun n hn => by
              show (0, _) ∈ Φ.target
              exact h0 n hn ▸ Φ.map_source hn
            map_target' := fun u hu => by
              show g _ ∈ Φ.source
              exact (hinv u hu).symm ▸ Φ.map_target hu
            left_inv' := fun n hn => by
              show invFun g (Φ.symm (0, (Φ (g n)).2)) = n
              rw [← h0 n hn, Φ.left_inv hn]
              exact leftInverse_invFun hg.injective n
            right_inv' := fun u hu => by
              show (Φ (g (invFun g _))).2 = u
              rw [hinv u hu, Φ.right_inv hu]
            open_source := Φ.open_source.preimage hg.continuous
            open_target := Φ.open_target.preimage (by fun_prop)
            continuousOn_toFun := continuous_snd.comp_continuousOn
              (Φ.continuousOn.comp hg.continuous.continuousOn fun n hn => hn)
            continuousOn_invFun := by
              rw [hg.isInducing.continuousOn_iff]
              exact (Φ.continuousOn_symm.comp (Continuous.continuousOn
                (by fun_prop : Continuous fun u : Fin 3 → ℝ =>
                    ((0 : ℝ≥0), u))) fun u hu => hu).congr
                  fun u hu => hinv u hu }, rfl, h0⟩

/-- **Flatness at a seam.** -/
theorem hasFlatChartAt_seam {l : A → X} {r : B → X} (hl : IsClosedEmbedding l)
    (hr : IsClosedEmbedding r) (hcov : range l ∪ range r = univ)
    {Ψ : ℝ≥0 × N → A} (hΨ : IsOpenEmbedding Ψ) {g : N → B} (hg : IsEmbedding g)
    (hseam : ∀ n, l (Ψ (0, n)) = r (g n)) (hl0 : ∀ p, l (Ψ p) ∈ range r → p.1 = 0)
    (Φ : OpenPartialHomeomorph B (ℝ≥0 × (Fin 3 → ℝ)))
    (hface : ∀ b ∈ Φ.source, (Φ b).1 = 0 ↔ b ∈ range g)
    {E : Set X} (hΨE : ∀ p, l (Ψ p) ∈ E ↔ r (g p.2) ∈ E)
    (hΦE : ∀ b ∈ Φ.source, r b ∈ E ↔ OnAxis (Φ b).2) {n₀ : N} (hn₀ : g n₀ ∈ Φ.source) :
    HasFlatChartAt 4 2 E (r (g n₀)) := by
  classical
  have : Nonempty X := ⟨r (g n₀)⟩
  have : Nonempty N := ⟨n₀⟩
  have : Nonempty (ℝ≥0 × N) := ⟨(0, n₀)⟩
  obtain ⟨χ, hχs, hχ⟩ := exists_faceChart hg Φ hface
  set P := hΨ.toOpenPartialHomeomorph Ψ
  have hP : ∀ p, P.symm (Ψ p) = p := fun p => hΨ.toOpenPartialHomeomorph_left_inv
  let m₁ : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ {q : ℝ × (Fin 3 → ℝ) | q.1 ≤ 0} :=
    { toFun := fun q => ⟨(-(q.1 : ℝ), q.2), by simp⟩
      invFun := fun q => (⟨-q.1.1, neg_nonneg.2 q.2⟩, q.1.2)
      left_inv := fun q => Prod.ext (NNReal.eq (neg_neg _)) rfl
      right_inv := fun q => Subtype.ext (Prod.ext (neg_neg _) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let m₂ : ℝ≥0 × (Fin 3 → ℝ) ≃ₜ {q : ℝ × (Fin 3 → ℝ) | 0 ≤ q.1} :=
    { toFun := fun q => ⟨((q.1 : ℝ), q.2), q.1.2⟩
      invFun := fun q => (⟨q.1.1, q.2⟩, q.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set ιl := hl.isEmbedding.toHomeomorph
  set ιr := hr.isEmbedding.toHomeomorph
  set p₁ := (ιl.symm.toOpenPartialHomeomorph.trans
    (P.symm.trans ((OpenPartialHomeomorph.refl ℝ≥0).prod χ))).transHomeomorph m₁
  set p₂ := (ιr.symm.toOpenPartialHomeomorph.trans Φ).transHomeomorph m₂
  have hsrc₁ : ∀ a : range l, a ∈ p₁.source → ∃ p, l (Ψ p) = a.1 ∧ g p.2 ∈ Φ.source ∧
      (p₁ a).1 = (-(p.1 : ℝ), χ p.2) := by
    intro a ha
    obtain ⟨-, ha'⟩ := ha
    obtain ⟨hP', hχ'⟩ := ha'
    obtain ⟨p, hp⟩ : ιl.symm a ∈ range Ψ := by simpa [P] using hP'
    have hps : P.symm (ιl.symm a) = p := by rw [← hp, hP]
    have hval : (p₁ a).1 = (-((P.symm (ιl.symm a)).1 : ℝ), χ (P.symm (ιl.symm a)).2) := rfl
    refine ⟨p, ?_, ?_, by rw [hval, hps]⟩
    · rw [hp]; exact congrArg Subtype.val (ιl.apply_symm_apply a)
    · have h : (P.symm (ιl.symm a)).2 ∈ χ.source := hχ'.2
      rw [hps, hχs] at h
      exact h
  have hsrc₂ : ∀ b : range r, b ∈ p₂.source → ∃ x, r x = b.1 ∧ x ∈ Φ.source ∧
      (p₂ b).1 = ((Φ x).1.toReal, (Φ x).2) := fun b hb =>
    ⟨ιr.symm b, congrArg Subtype.val (ιr.apply_symm_apply b), hb.2, rfl⟩
  obtain ⟨G, hGs, hG₁, hG₂⟩ := exists_glued_openPartialHomeomorph_of_eqOn
    (Y := ℝ × (Fin 3 → ℝ)) hl.isClosed_range hr.isClosed_range hcov
    (isClosed_le continuous_fst continuous_const) (isClosed_le continuous_const continuous_fst)
    (eq_univ_of_forall fun q => le_total q.1 0) p₁ p₂
    (fun a b hab ha hb => by
      obtain ⟨p, hp, hps, hv⟩ := hsrc₁ a ha
      obtain ⟨x, hx, -, hv'⟩ := hsrc₂ b hb
      have hrx : l (Ψ p) = r x := (hp.trans hab).trans hx.symm
      have hp0 : p.1 = 0 := hl0 p ⟨x, hrx.symm⟩
      have hxg : x = g p.2 := hr.injective (hrx.symm.trans (by rw [← hseam, ← hp0]))
      rw [hv, hv', hp0, hxg, hχ p.2 hps, NNReal.coe_zero, neg_zero])
    (fun a ha hm => by
      obtain ⟨p, hp, -, hv⟩ := hsrc₁ a ha
      have hm' : (0 : ℝ) ≤ (p₁ a).1.1 := hm
      rw [hv] at hm'
      have hp0 : p.1 = 0 := le_antisymm (by exact_mod_cast (by linarith : (p.1 : ℝ) ≤ 0))
        zero_le
      exact ⟨g p.2, by rw [← hseam, ← hp, ← hp0]⟩)
    (fun b hb hm => by
      obtain ⟨x, hx, hxs, hv⟩ := hsrc₂ b hb
      have hm' : (p₂ b).1.1 ≤ 0 := hm
      rw [hv] at hm'
      obtain ⟨n, rfl⟩ := (hface x hxs).1 (le_antisymm (by exact_mod_cast hm') zero_le)
      exact ⟨Ψ (0, n), by rw [hseam, hx]⟩)
  have hG : r (g n₀) ∈ G.source := by
    refine (hGs _).2 ⟨fun h => ?_, fun h => ?_⟩
    · have hy' : ιl.symm ⟨r (g n₀), h⟩ = Ψ (0, n₀) := by
        rw [ιl.symm_apply_eq]
        exact Subtype.ext (hseam n₀).symm
      refine ⟨trivial, ?_, trivial, ?_⟩
      · show ιl.symm ⟨r (g n₀), h⟩ ∈ P.target
        simp [hy', P]
      · show (P.symm (ιl.symm ⟨r (g n₀), h⟩)).2 ∈ χ.source
        rw [hy', hP, hχs]
        exact hn₀
    · refine ⟨trivial, ?_⟩
      show ιr.symm ⟨_, h⟩ ∈ Φ.source
      rwa [show ιr.symm ⟨r (g n₀), h⟩ = g n₀ from (ιr.symm_apply_eq).2 (Subtype.ext rfl)]
  refine ⟨G.transHomeomorph fullSplit.symm, hG,
    image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
  show _ ↔ fullSplit.symm (G x) ∈ coordPlane 4 2
  rw [mem_coordPlane_iff_onAxis, Homeomorph.apply_symm_apply]
  obtain ⟨h₁, h₂⟩ := (hGs x).1 hx
  rcases (hcov.symm ▸ mem_univ x : x ∈ range l ∪ range r) with hA | hA
  · obtain ⟨p, hp, hps, hv⟩ := hsrc₁ ⟨x, hA⟩ (h₁ hA)
    rw [hG₁ ⟨x, hA⟩ hx, hv, ← show l (Ψ p) = x from hp, hΨE, hΦE _ hps, hχ _ hps]
  · obtain ⟨z, hz, hzs, hv⟩ := hsrc₂ ⟨x, hA⟩ (h₂ hA)
    rw [hG₂ ⟨x, hA⟩ hx, hv, ← show r z = x from hz]
    exact hΦE z hzs

end FarTopology.CG
