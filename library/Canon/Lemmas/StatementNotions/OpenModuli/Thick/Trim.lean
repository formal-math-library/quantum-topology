/-
Isotopies that leave some components alone.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyTransport

/-!
# Isotopies that leave some components alone

A diffeomorphism isotopic to the identity may be replaced by the identity on a union of components.

## Main results

* `StatementNotions.OpenModuli.exists_trim`
-/

open Set Function Topology Manifold HigherBord
open StableMappingClass.EarleEells StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K D : Set M}
  {n : ℕ}

/-- A family that preserves the components can be replaced by the identity on some of them. -/
theorem exists_trim_move (hD : IsClopen D) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : Move I P M) (hF : ∀ p x, F.toFun (p, x) ∈ connectedComponent x) :
    ∃ G : Move I P M, ∀ p x, (x ∈ D → G.toFun (p, x) = x) ∧
      (x ∉ D → G.toFun (p, x) = F.toFun (p, x)) := by
  classical
  have hmem : ∀ {x y}, y ∈ connectedComponent x → (y ∈ D ↔ x ∈ D) := fun {x y} h =>
    ⟨fun hy => hD.connectedComponent_subset hy (connectedComponent_eq h ▸ mem_connectedComponent),
      fun hx => hD.connectedComponent_subset hx h⟩
  have hF' : ∀ p x, F.invFun (p, x) ∈ D ↔ x ∈ D := fun p x => by
    have h := hmem (hF p (F.invFun (p, x)))
    rw [F.right_inv] at h
    exact h.symm
  have hsm : ∀ f : P × M → M, ContMDiff (𝓘(ℝ, P).prod I) I ∞ f →
      ContMDiff (𝓘(ℝ, P).prod I) I ∞ fun q => if q.2 ∈ D then q.2 else f q := fun f hf q => by
    by_cases hq : q.2 ∈ D
    · refine contMDiff_snd.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hD.2.preimage continuous_snd).mem_nhds hq] with q' hq' using if_pos hq'
    · refine hf.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hD.compl.2.preimage continuous_snd).mem_nhds hq] with q' hq' using if_neg hq'
  obtain ⟨C, hC, hFC⟩ := F.exists_support
  refine ⟨⟨fun q => if q.2 ∈ D then q.2 else F.toFun q,
    fun q => if q.2 ∈ D then q.2 else F.invFun q, hsm _ F.contMDiff_toFun, hsm _ F.contMDiff_invFun,
    fun p x => ?_, fun p x => ?_, C, hC, fun p x hx => ?_⟩,
    fun p x => ⟨fun h => if_pos h, fun h => if_neg h⟩⟩
  · by_cases hx : x ∈ D
    · simp only [if_pos hx]
    · simp only [if_neg hx, if_neg ((hmem (hF p x)).not.2 hx), F.left_inv]
  · by_cases hx : x ∈ D
    · simp only [if_pos hx]
    · simp only [if_neg hx, if_neg ((hF' p x).not.2 hx), F.right_inv]
  · show (if x ∈ D then x else F.toFun (p, x)) = x
    rw [hFC p x hx, ite_self]

/-- Diffeomorphisms isotopic to the identity preserve the components. -/
theorem apply_mem_connectedComponent {φ : Equiv.Perm M} (hφ : φ ∈ isotopyGroup I K) (x : M) :
    φ x ∈ connectedComponent x := by
  obtain ⟨F, h0, h1, -⟩ := hφ
  exact h1 x ▸ toFun_mem_connectedComponent F h0 1 x

/-- A diffeomorphism isotopic to the identity can be replaced by the identity on some components. -/
theorem exists_mem_isotopyGroup_union (hD : IsClopen D) {φ : Equiv.Perm M}
    (hφ : φ ∈ isotopyGroup I K) :
    ∃ ψ ∈ isotopyGroup I (K ∪ D), ∀ x, (x ∈ D → ψ x = x) ∧ (x ∉ D → ψ x = φ x) := by
  obtain ⟨F, h0, h1, hK⟩ := hφ
  obtain ⟨G, hG⟩ := exists_trim_move hD F fun t x => toFun_mem_connectedComponent F h0 t x
  refine ⟨_, mem_isotopyGroup G (fun t x hx => ?_) (v₀ := 0) (fun x => ?_) 1, fun x =>
    ⟨(hG 1 x).1, fun hx => ((hG 1 x).2 hx).trans (h1 x)⟩⟩
  · by_cases hxD : x ∈ D
    · exact (hG t x).1 hxD
    · exact ((hG t x).2 hxD).trans (hK t x (hx.resolve_right hxD))
  · by_cases hxD : x ∈ D
    · exact (hG 0 x).1 hxD
    · exact ((hG 0 x).2 hxD).trans (h0 x)

/-- **A family of diffeomorphisms isotopic to the identity** can be replaced by the identity on some
components. -/
theorem exists_trim (hD : IsClopen D) {φ : ExtSimplex n → isotopyGroup I K}
    (hφ : (smoothIsotopyGroup I K).IsSimplex φ) :
    ∃ φ' : ExtSimplex n → isotopyGroup I (K ∪ D), (smoothIsotopyGroup I (K ∪ D)).IsSimplex φ' ∧
      ∀ b x, (x ∈ D → (φ' b).1 x = x) ∧ (x ∉ D → (φ' b).1 x = (φ b).1 x) := by
  choose φ' hmem hφ' using fun b => exists_mem_isotopyGroup_union hD (φ b).2
  obtain ⟨F, hF⟩ := hφ
  obtain ⟨G, hG⟩ := exists_trim_move hD F fun v x => by
    rw [hF]
    exact apply_mem_connectedComponent (φ (simplexPoint v)).2 x
  refine ⟨fun b => ⟨φ' b, hmem b⟩, ⟨G, fun v x => ?_⟩, hφ'⟩
  show _ = φ' _ x
  by_cases hx : x ∈ D
  · rw [(hG v x).1 hx, (hφ' _ x).1 hx]
  · rw [(hG v x).2 hx, (hφ' _ x).2 hx, hF]

end StatementNotions.OpenModuli
