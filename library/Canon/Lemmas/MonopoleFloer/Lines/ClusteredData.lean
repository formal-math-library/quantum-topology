/-
The complexes of perturbations that are near a one-form with labelled clusters.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Admissible
import Canon.Lemmas.MonopoleFloer.Levels.ClassComplex
import Canon.Lemmas.MonopoleFloer.Levels.Clusters
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Lines.ClusterClasses
import Canon.Lemmas.MonopoleFloer.Reducible.ExactConstant

/-!
# Complexes with labelled clusters

The monopoles for a one-form may be degenerate and lie in clusters. There are admissible
perturbations that tend to the one-form. Their complexes consist of clusters with the same labels,
and if there are no labels then all levels are large.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsToForm`: the perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasClusters.isClustered`: the clusters of the complex.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_forall_lt`: no labels.
-/

open Filter FloerAnalysis Manifold MonopoleFloer Set Topology
open SeibergWitten (imQCLM)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

section

variable {D : SliceDatum} {w : D.Slice → Fin 3 → ℝ}
  {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}

/-- **Admissible perturbations** that tend to a one-form. -/
theorem exists_tendsToForm (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) :
    ∃ q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice,
      (∀ i, IsTame D.isLocalFrameOn D.field (q i)) ∧
      (∀ i, IsAdmissiblePerturbation D.isLocalFrameOn D.field (q i)) ∧ D.TendsToForm q w := by
  obtain ⟨ξ, hξ, hc⟩ := hw.exists_exactPerturbation_eq
  obtain ⟨E, _, _, _, Q, hQ⟩ := exists_tameFamily_isAdmissiblePerturbation D.contMDiff_field
    D.field_ne_zero hw hξ fun a _ => (congrFun hc _).symm
  choose ε hε h using fun i : ℕ => hQ (1 / (i + 1)) Nat.one_div_pos_of_nat
  exact ⟨fun i => (fun _ => (w, 0)) + Q.map (ε i), fun i => isTame_add D.contMDiff_field
    D.field_ne_zero hw (Q.isTame (ε i)), h, E, _, _, ‹_›, Q, ε, squeeze_zero_norm
      (fun i => (hε i).le) tendsto_one_div_add_atTop_nhds_zero_nat, fun n x => rfl⟩

/-- Perturbations that tend to the one-form of the datum are small changes in the end. -/
theorem TendsToForm.eventually_isSmallChange (h : D.TendsToForm q w)
    (hw : D.perturbation = fun _ => (w, 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, D.IsSmallChange δ (q i) := by
  obtain ⟨E, _, _, _, Q, ε, hε, h⟩ := h
  refine ((isSmallChange_perturbation hδ).eventually (Q := Q) hε D.isTame).mono fun i hi => ?_
  convert hi using 1
  rw [hw]
  exact funext (h i)

end

/-- The value of a pair in other degrees. -/
theorem value_sub (D : SliceDatum) (x : MonopoleFloer.Field D.Slice) (j k : ℤ) :
    D.value x (j - k) = D.value x j - 2 * Real.pi ^ 2 * k := by
  simp only [value]
  push_cast
  ring

/-- **The clusters of a complex** of the datum. -/
theorem HasClusters.isClustered {Λ : Type} {A : Λ → ℝ} {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {l : D.CriticalClass → Λ}
    {deg : D.CriticalClass → ℤ} (h : D.HasClusters lab a l deg) {e : D.OrientationData}
    {p : D.Slice} {τ : {τ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p τ}}
    {κ b η η' : ℝ} {N : ℕ} {d : Λ → ZMod N}
    (hd : ∀ m, ∀ x ∈ lab m, IsSmoothField x → (m.degree : ZMod N) = d m.label)
    (hl : ∀ {c : D.CriticalClass} {x : MonopoleFloer.Field D.Slice} {k : ℤ}, c.IsRepresentedBy x →
      D.HasDegree x k → let s := κ * D.value x k + b
        A (l c) ≤ a ∧ |s - A (l c)| ≤ 2 * η ∨ a < A (l c) ∧ a + 2 * η < s) {S : Set ℤ}
    (hS : ∀ k ∈ S, |κ * (2 * Real.pi ^ 2 * k)| ≤ η) (hη : 3 * η ≤ η') {K : LevelComplex N ℤ}
    {i : K.Generator ≃ D.CriticalClass} (hK : D.IsComplex e τ κ b K i) [Finite D.CriticalClass]
    (hδ : IsClusterMap A a l deg l deg (-1) (D.differential e)) :
    LevelComplex.IsClustered A d S a η' (K.rename i) l deg where
  degree_eq {c} hc := by
    obtain ⟨x, hx, m, hm⟩ := h.exists_mem hc
    obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps hx.isMonopole.smooth)
    obtain ⟨h1, h2⟩ := h.eq_of_mem hx hk hm
    rw [hK.rename.degree_eq hx hk, h1, h2, ← hd m x hm hx.isMonopole.smooth]
    push_cast
    ring
  abs_level_sub_le {c} hc k hk _ := by
    obtain ⟨x, hx⟩ := c.exists_isRepresentedBy
    obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps hx.isMonopole.smooth)
    have h1 := ((hl hx hj).resolve_right fun h => h.1.not_ge hc).2
    have h2 := hS k hk
    rw [hK.rename.level_eq hx hj k, value_sub, mul_sub]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  lt_level {c} hc k hk _ := by
    obtain ⟨x, hx⟩ := c.exists_isRepresentedBy
    obtain ⟨j, hj⟩ := exists_hasFlow (zeroPart_mem_symmOps hx.isMonopole.smooth)
    have h1 := (hl hx hj).resolve_left fun h => hc.not_ge h.1
    have h2 := hS k hk
    have h3 := (abs_nonneg _).trans h2
    rw [hK.rename.level_eq hx hj k, value_sub, mul_sub]
    rw [abs_le] at h2
    linarith
  isClusterMap := hK.differential_eq ▸ hδ

variable {Λ : Type*} {A : Λ → ℝ} {D : SliceDatum}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ}

theorem HasClusters.of_forall {l : D.CriticalClass → Λ} {deg : D.CriticalClass → ℤ} {a' : ℝ}
    (h : D.HasClusters lab a l deg) (ha : ∀ m, A m ≤ a' → A m ≤ a) : D.HasClusters lab a' l deg :=
  ⟨fun hc => h.exists_mem (ha _ hc), h.eq_of_mem⟩

theorem IsClusterLabelling.mono {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ}
    {a' η η' E E' : ℝ} (h : D.IsClusterLabelling lab w κ b a η E) (ha : a' ≤ a) (hη : η ≤ η')
    (hE : E' ≤ E) : D.IsClusterLabelling lab w κ b a' η' E' where
  __ := h
  keepsLabels ht B n := ⟨(h.keepsLabels ht B n).exists_mem, fun h1 h2 h3 =>
    (h.keepsLabels ht B n).exists_le h1 h2 fun s t hst => (h3 s t hst).trans hE⟩
  exists_mem ht _ _ _ hx hT hTx hk hl := h.exists_mem ht hx hT hTx hk (hl.trans ha)
  abs_level_sub_le ht _ _ _ hx hT hTx hk _ hm := (h.abs_level_sub_le ht hx hT hTx hk hm).trans hη

/-- **Without labels** all levels are large. -/
theorem IsClusterLabelling.exists_forall_lt [IsEmpty Λ] {w : D.Slice → Fin 3 → ℝ} {κ b η E : ℝ}
    (h : D.IsClusterLabelling lab (fun _ => w) κ (fun _ => b) a η E)
    (hw : D.perturbation = fun _ => (w, 0)) (hκ : 0 < κ) {η' : ℝ} (hη' : 0 < η') :
    ∃ δ > 0, ∀ q (hq : IsTame D.isLocalFrameOn D.field q), D.IsSmallChange δ q → ∀ x,
      IsStationary D.isLocalFrameOn D.field q x → ∀ k, (D.perturb hq).HasDegree x k →
        a - η' < κ * (D.perturb hq).value x k + b := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_isSmallChange hw (η := min 1 (η' / κ)) (by positivity)
  refine ⟨δ, hδ, fun q hq hqδ x hx k hk => ?_⟩
  obtain ⟨x₀, hx₀, -, T, hT, hTx, m, hm, h2⟩ := h1 q hq hqδ x hx k hk
  have h3 {q} (hq : IsTame D.isLocalFrameOn D.field q) (h : D.perturbation = q) :
      (D.perturb hq).value x₀ m = D.value x₀ m := by
    subst h
    rfl
  have h4 := h.exists_mem (t := 0) ⟨le_rfl, zero_le_one⟩ (hw ▸ hx₀) hT
    (hTx.trans (min_le_left _ _)) hm
  rw [h3 (h.isTame 0) hw] at h4
  by_contra! h5
  have h6 := (abs_le.1 (h2.trans (min_le_right _ _))).1
  have h7 : κ * D.value x₀ m ≤ κ * (D.perturb hq).value x k + η' := by
    have h8 := mul_le_mul_of_nonneg_left h6 hκ.le
    rw [mul_neg, mul_div_cancel₀ _ hκ.ne', mul_sub] at h8
    linarith
  obtain ⟨l, -⟩ := h4 (by linarith)
  exact isEmptyElim l.label

end FurtherProofs.MonopoleKnot.SliceDatum
