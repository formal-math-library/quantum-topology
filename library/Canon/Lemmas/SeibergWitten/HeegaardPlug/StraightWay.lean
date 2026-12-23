/-
The way from the field of a turned handle to a static field, through fields with turned handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantFamily

/-!
# The straight way

The lines that lead a point to a handle change when the point moves once about its curve. We go
from the one static field to the other one in two ways: through the field of the plug, and by a full
turn of the handle. Both ways run through fields whose lines are turned about the axes of the
handles, and these fields form a convex class. So a square of such fields joins the two ways.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsStraightWay`: the square between the two ways.
* `SeibergWitten.HeegaardPlug.AlignedField.HasVariants`: fields with turned handles are those of
  variants.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.HasTurnedHandles.exists_combination`: combinations of
  smooth families.
* `SeibergWitten.HeegaardPlug.AlignedField.HasVariants.exists_isStraightWay`: **the square exists.**
-/

open Filter Manifold Set Topology
open FurtherProofs.MonopoleKnot (IsSmoothFunctionFamily)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The straight way.** The fields `K' (u, 1)` are those of the way `K (u, 1)`, and from `6` to
`7` they lead on to the field `G₀`, with which they agree near `L`. The fields `K' (u, 0)` lead from
`G₁` to the field `G`, and from there to `G₀`. -/
structure IsStraightWay (G G₀ G₁ : ExactField o) (L : Set M) (K K' : ℝ × ℝ → ExactField o) :
    Prop where
  frame_eq (p : ℝ × ℝ) : (K' p).frame = G₁.frame
  field_eq (u : ℝ) (hu : u ≤ 6) : (K' (u, 1)).field = (K (u, 1)).field
  field_last (u : ℝ) (hu : 6 ≤ u) : let t := Real.smoothTransition (u - 6)
    (K' (u, 1)).field = (1 - t) • (K (6, 1)).field + t • G₀.field
  eventually_field_eq : ∀ᶠ z in 𝓝ˢ L, ∀ u ≥ 6, (K' (u, 1)).field z = G₀.field z
  field_start (v : ℝ) : (K' (0, v)).field = G₁.field
  field_finish (v : ℝ) : (K' (7, v)).field = G₀.field
  field_official (u : ℝ) : let s := Real.smoothTransition u
    let t := Real.smoothTransition (u - 6)
    (K' (u, 0)).field = (1 - t) • ((1 - s) • G₁.field + s • G.field) + t • G₀.field

/-- The field of a combination of one-forms. -/
theorem ExactField.field_eq_add {G G' G'' : ExactField o} (hG : G.frame = G''.frame)
    (hG' : G'.frame = G''.frame) {s : ℝ} (h : G''.form = (1 - s) • G.form + s • G'.form) :
    G''.field = (1 - s) • G.field + s • G'.field := by
  funext x k
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    G''.field_apply, G.field_apply, G'.field_apply, hG, hG', h,
    extDeriv_add (G.isSmoothForm.const_smul _) (G'.isSmoothForm.const_smul _),
    Manifold.extDeriv_smul, Manifold.extDeriv_smul]
  rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The fields of a smooth family with turned handles are those of a family of variants. -/
def AlignedField.HasVariants (N : AlignedField F A H P ν ε δ μ B) (l C E μ' : ℝ) : Prop :=
  ∀ (t : ℝ × ℝ → ℝ) (K₀ : ℝ × ℝ → ExactField o), ContDiff ℝ ∞ t →
    (IsSmoothFunctionFamily fun p x k => (K₀ p).form x fun _ => N.frame k x) →
    (∀ p, t p ∈ Icc (0 : ℝ) 1 ∧ N.HasTurnedHandles l C (t p) (K₀ p)) →
    ∃ K, F.IsVariantFamily A E μ' K ∧ ∀ p, (K p).frame = N.frame ∧ (K p).field = (K₀ p).field

variable {N : AlignedField F A H P ν ε δ μ B} {l C : ℝ}

/-- Smooth families with turned handles have smooth combinations. -/
theorem AlignedField.HasTurnedHandles.exists_combination {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {G G' : V → ExactField o} {t t' s : V → ℝ}
    (hG : ∀ p, N.HasTurnedHandles l C (t p) (G p))
    (hG' : ∀ p, N.HasTurnedHandles l C (t' p) (G' p))
    (hGs : IsSmoothFunctionFamily fun p x k => (G p).form x fun _ => N.frame k x)
    (hGs' : IsSmoothFunctionFamily fun p x k => (G' p).form x fun _ => N.frame k x)
    (hs : ContDiff ℝ ∞ s) (hs1 : ∀ p, s p ∈ Icc (0 : ℝ) 1) :
    ∃ G'' : V → ExactField o,
      (∀ p, N.HasTurnedHandles l C ((1 - s p) * t p + s p * t' p) (G'' p)) ∧
      (IsSmoothFunctionFamily fun p x k => (G'' p).form x fun _ => N.frame k x) ∧
      ∀ p, (G'' p).form = (1 - s p) • (G p).form + s p • (G' p).form ∧
        (G'' p).field = (1 - s p) • (G p).field + s p • (G' p).field := by
  choose G'' hf h using fun p => exists_exactField N.isPositiveFrame
    (((G p).isSmoothForm.const_smul (1 - s p)).add ((G' p).isSmoothForm.const_smul (s p)))
  refine ⟨G'', fun p => (hG p).combination (hG' p) (hs1 p) (hf p) (h p), ?_, fun p => ⟨h p,
    ExactField.field_eq_add ((hG p).frame_eq.trans (hf p).symm)
      ((hG' p).frame_eq.trans (hf p).symm) (h p)⟩⟩
  have h1 : ContMDiff (𝓘(ℝ, V).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : V × M => s p.1 :=
    hs.contMDiff.comp contMDiff_fst
  refine ((((contMDiff_const (c := (1 : ℝ))).sub h1).smul hGs).add (h1.smul hGs')).congr fun p => ?_
  exact funext fun k => congrArg (fun α => α p.2 fun _ => N.frame k p.2) (h p.1)

/-- **The straight way exists**, if the way `K (u, 1)` runs through fields with turned handles. -/
theorem AlignedField.HasVariants.exists_isStraightWay {E μ' : ℝ} (hN : N.HasVariants l C E μ')
    {F' G₀ G₁ : ExactField o} (hF' : N.HasTurnedHandles l C 0 F')
    (hG₀ : N.HasTurnedHandles l C 1 G₀) (hG₁ : N.HasTurnedHandles l C 1 G₁) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ u, τ u ∈ Icc (0 : ℝ) 1) {G : ℝ → ExactField o}
    (hG : ∀ u, N.HasTurnedHandles l C (τ u) (G u))
    (hGs : IsSmoothFunctionFamily fun u x k => (G u).form x fun _ => N.frame k x)
    (h0 : (G 0).field = G₁.field) (h6 : ∀ u ≥ 6, (G u).field = (G 6).field)
    {K : ℝ × ℝ → ExactField o} (hK : ∀ u ≤ 6, (G u).field = (K (u, 1)).field) {L : Set M}
    (hL : ∀ᶠ z in 𝓝ˢ L, (G 6).field z = G₀.field z) :
    ∃ K', F.IsVariantFamily A E μ' K' ∧ IsStraightWay F' G₀ G₁ L K K' := by
  set q := Real.smoothTransition
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hq1 (t : ℝ) : q t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hconst {G : ExactField o} : IsSmoothFunctionFamily
      fun (_ : ℝ × ℝ) x k => G.form x fun _ => N.frame k x :=
    contMDiff_pi_space.2 fun k =>
      (VortexSurface.contMDiff_apply_frame N.isFrame G.isSmoothForm k).comp contMDiff_snd
  have hGs' : IsSmoothFunctionFamily
      fun (p : ℝ × ℝ) x k => (G p.1).form x fun _ => N.frame k x :=
    hGs.comp ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨K₁, h1, h1s, h1f⟩ := HasTurnedHandles.exists_combination (fun _ : ℝ × ℝ => hG₁)
    (fun _ => hF') hconst hconst (hq.comp contDiff_fst) fun p => hq1 p.1
  obtain ⟨K₂, h2, h2s, h2f⟩ := HasTurnedHandles.exists_combination h1
    (fun p : ℝ × ℝ => hG p.1) h1s hGs' (hq.comp contDiff_snd) fun p => hq1 p.2
  obtain ⟨K₃, h3, h3s, h3f⟩ := HasTurnedHandles.exists_combination h2 (fun _ => hG₀) h2s hconst
    (hq.comp (contDiff_fst.sub contDiff_const)) fun p => hq1 (p.1 - 6)
  have hc {s t t' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (ht' : t' ∈ Icc (0 : ℝ) 1) : (1 - s) * t + s * t' ∈ Icc (0 : ℝ) 1 :=
    convex_Icc 0 1 ht ht' (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨K', hK', h4⟩ := hN _ K₃ (by fun_prop) h3s fun p =>
    ⟨hc (hq1 _) (hc (hq1 _) (hc (hq1 _) h1' ⟨le_rfl, zero_le_one⟩) (hτ1 _)) h1', h3 p⟩
  have hq0 {u : ℝ} (hu : u ≤ 6) : q (u - 6) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have h5 (u v : ℝ) : (K' (u, v)).field = (1 - q (u - 6)) • ((1 - q v) • ((1 - q u) • G₁.field +
      q u • F'.field) + q v • (G u).field) + q (u - 6) • G₀.field := by
    rw [(h4 _).2, (h3f _).2, (h2f _).2, (h1f _).2]
    rfl
  have hq' : q 0 = 0 := Real.smoothTransition.zero
  have hq'' : q 1 = 1 := Real.smoothTransition.one
  refine ⟨K', hK', fun p => (h4 p).1.trans hG₁.frame_eq.symm, fun u hu => ?_, fun u hu => ?_, ?_,
    fun v => ?_, fun v => ?_, fun u => ?_⟩
  · rw [h5, hq0 hu, hq'', ← hK u hu]
    simp
  · rw [h5, hq'', h6 u hu, ← hK 6 le_rfl]
    simp [q]
  · filter_upwards [hL] with z hz u hu
    rw [h5, hq'', h6 u hu]
    simp [hz, ← add_smul]
  · rw [h5, hq0 (by norm_num), h0, hq']
    simp [← add_smul]
  · rw [h5, show (7 : ℝ) - 6 = 1 by norm_num, hq'']
    simp
  · intro s t
    rw [h5, hq']
    simp [s, t, q]

end SeibergWitten.HeegaardPlug
