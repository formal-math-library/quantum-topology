import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Retractions onto fibrewise submanifolds

A fibrewise submanifold on whose tangent spaces a linear form is not zero has, near each compact
part, a retraction which is smooth along fibres and keeps the value of the form. Retractions given
by sections near points are patched one after the other: the next section is applied to an
interpolation of the point and its present image.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.exists_retraction`
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {d : ℕ} {S : Set (E × P)}

/-- A fibrewise smooth cutoff supported in a neighbourhood and equal to one near the point. -/
theorem exists_cutoff {p : E × P} {W : Set (E × P)} (hW : W ∈ 𝓝 p) :
    ∃ (φ : E × P → ℝ) (N : Set (E × P)), IsSmoothAlongFibres φ univ ∧ IsOpen N ∧ p ∈ N ∧
      tsupport φ ⊆ W ∧ ∀ x ∈ N, φ x = 1 := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  let b : ContDiffBump p.1 :=
    { rIn := ε / 3, rOut := ε / 2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let χ : P → ℝ := fun s ↦ 1 - Real.smoothTransition (6 / ε * dist s p.2 - 2)
  have hχ : Continuous χ := continuous_const.sub
    (Real.smoothTransition.continuous.comp
      ((continuous_const.mul (continuous_id.dist continuous_const)).sub continuous_const))
  have hg : ContDiff ℝ ∞ fun x : E × ℝ ↦ b x.1 * x.2 :=
    (b.contDiff.comp contDiff_fst).mul contDiff_snd
  refine ⟨fun x ↦ b x.1 * χ x.2, Metric.ball p (ε / 3),
    IsSmoothAlongFibres.of_contDiff_param hg hχ univ, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), ?_, fun x hx ↦ ?_⟩
  · refine (closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hεW)
    rw [Function.mem_support, mul_ne_zero_iff] at hx
    rw [Metric.mem_closedBall, Prod.dist_eq]
    refine max_le ?_ ?_
    · by_contra h
      exact hx.1 (b.zero_of_le_dist (le_of_not_ge h))
    · by_contra h
      refine hx.2 ?_
      have h' : 6 / ε * (ε / 2) ≤ 6 / ε * dist x.2 p.2 :=
        mul_le_mul_of_nonneg_left (le_of_not_ge h) (by positivity)
      have h₃ : 6 / ε * (ε / 2) = 3 := by field_simp; ring
      simp only [χ]
      rw [Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
    have h' : 6 / ε * dist x.2 p.2 ≤ 6 / ε * (ε / 3) :=
      mul_le_mul_of_nonneg_left hx.2.le (by positivity)
    have h₃ : 6 / ε * (ε / 3) = 2 := by field_simp; ring
    simp only [χ]
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall.2 hx.1.le),
      Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp

/-- A retraction keeping `τ`, defined on the open set `U`. -/
def IsRetractionPreserving (S : Set (E × P)) (τ : E →L[ℝ] ℝ) (U : Set (E × P))
    (r : E × P → E) : Prop :=
  IsOpen U ∧ IsSmoothAlongFibres r U ∧ (∀ x ∈ U, (r x, x.2) ∈ S ∧ τ (r x) = τ x.1) ∧
    ∀ x ∈ U, x ∈ S → r x = x.1

omit [FiniteDimensional ℝ E] in
/-- A retraction is extended over the points where a cutoff inside the domain of a section is
one. It changes only inside the support of the cutoff, and there keeps the value of each form
kept both by the projection and, where it was defined, by the retraction. -/
theorem IsRetractionPreserving.exists_extend {τ : E →L[ℝ] ℝ} {U : Set (E × P)} {r : E × P → E}
    (hr : IsRetractionPreserving S τ U r) {T : Submodule ℝ E} {π : E →L[ℝ] T}
    (hπ : ∀ e, τ (π e : E) = τ e) {O : Set (T × P)} (hO : IsOpen O) {W : Set (E × P)}
    (hW : IsOpen W) {σ : T × P → E} (hσ : IsSmoothAlongFibres σ O)
    (hval : ∀ x ∈ O, (σ x, x.2) ∈ S ∧ π (σ x) = x.1)
    (huniq : ∀ q ∈ W, q ∈ S → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1)
    {φ : E × P → ℝ} (hφ : IsSmoothAlongFibres φ univ) {N : Set (E × P)} (hN : IsOpen N)
    (hφW : tsupport φ ⊆ W) (hφN : ∀ x ∈ N, φ x = 1) :
    ∃ U' r', IsRetractionPreserving S τ U' r' ∧ U ∩ S ⊆ U' ∧ N ∩ S ⊆ U' ∧
      (∀ x ∉ tsupport φ, (x ∈ U' ↔ x ∈ U) ∧ r' x = r x) ∧
      ∀ x ∈ U', x ∈ tsupport φ → ∀ τ' : E →L[ℝ] ℝ, (∀ e, τ' (π e : E) = τ' e) →
        (x ∈ U → τ' (r x) = τ' x.1) → τ' (r' x) = τ' x.1 := by
  obtain ⟨hU, hrs, hrS, hrid⟩ := hr
  classical
  let mix : E × P → E := fun x ↦ (1 - φ x) • r x + φ x • x.1
  let r' : E × P → E := fun x ↦ if x ∈ tsupport φ then σ (π (mix x), x.2) else r x
  have hmix : IsSmoothAlongFibres mix U := by
    have hg : ContDiff ℝ ∞ fun y : ℝ × E × E ↦ (1 - y.1) • y.2.1 + y.1 • y.2.2 := by fun_prop
    exact IsSmoothAlongFibres.comp_contDiff (f := fun x ↦ (φ x, r x, x.1)) hg
      (isSmoothAlongFibres_iff_forall.2 fun j ↦
        ((hφ.mono (subset_univ U)).contDiffAlongFibres j).prodMk
          ((hrs.contDiffAlongFibres j).prodMk
            ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).contDiffAlongFibres j))) hU
  have hτσ : ∀ x, (π (mix x), x.2) ∈ O → τ (σ (π (mix x), x.2)) = τ (mix x) := fun x hx ↦ by
    rw [← hπ (σ (π (mix x), x.2)), (hval _ hx).2, hπ]
  have hmixτ : ∀ x ∈ U, τ (mix x) = τ x.1 := fun x hx ↦ by
    simp only [mix, map_add, map_smul, (hrS x hx).2, smul_eq_mul]
    ring
  have hnot : ∀ x ∉ tsupport φ, mix x = r x := fun x hx ↦ by
    simp [mix, image_eq_zero_of_notMem_tsupport hx]
  let A : Set (E × P) := U ∩ (tsupport φ)ᶜ
  let B : Set (E × P) :=
    (U ∩ (fun x ↦ (r x, x.2)) ⁻¹' W) ∩ (U ∩ (fun x ↦ (π (mix x), x.2)) ⁻¹' O)
  let C : Set (E × P) := N ∩ (fun x ↦ (π x.1, x.2)) ⁻¹' O
  have hA : IsOpen A := hU.inter (isClosed_tsupport φ).isOpen_compl
  have hB : IsOpen B :=
    ((hrs.continuousOn.prodMk continuous_snd.continuousOn).isOpen_inter_preimage hU hW).inter
      (((π.continuous.comp_continuousOn hmix.continuousOn).prodMk
        continuous_snd.continuousOn).isOpen_inter_preimage hU hO)
  have hC : IsOpen C := hN.inter (hO.preimage (by fun_prop))
  have hB' : ∀ x ∈ B, r' x = σ (π (mix x), x.2) := fun x hx ↦ by
    by_cases h : x ∈ tsupport φ
    · exact if_pos h
    · rw [show r' x = r x from if_neg h, hnot x h]
      exact (huniq _ hx.1.2 (hrS x hx.1.1).1).2.symm
  have hC' : ∀ x ∈ C, r' x = σ (π x.1, x.2) := fun x hx ↦ by
    have h : x ∈ tsupport φ := subset_tsupport _ (by simp [Function.mem_support, hφN x hx.1])
    rw [show r' x = σ (π (mix x), x.2) from if_pos h]
    simp [mix, hφN x hx.1]
  have hNW : ∀ x ∈ N, x ∈ W := fun x hx ↦
    hφW (subset_tsupport _ (by simp [Function.mem_support, hφN x hx]))
  refine ⟨A ∪ B ∪ C, r', ⟨(hA.union hB).union hC, ?_, ?_, ?_⟩, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hx ↦ ⟨?_, if_neg hx⟩, fun x hxU' hx τ' hπ' hτ' ↦ ?_⟩
  · refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
    rcases hq with (hq | hq) | hq
    · exact ⟨A, hA, hq, (hrs.mono inter_subset_left).congr hA fun x hx ↦ if_neg hx.2⟩
    · refine ⟨B, hB, hq, (hσ.comp ((hmix.comp_left π).mono fun x hx ↦ hx.2.1) hB hO
        fun x hx ↦ hx.2.2).congr hB hB'⟩
    · exact ⟨C, hC, hq, ((hσ.comp_right hO π).mono fun x hx ↦ hx.2).congr hC hC'⟩
  · rintro x ((hx | hx) | hx)
    · rw [show r' x = r x from if_neg hx.2]
      exact hrS x hx.1
    · rw [hB' x hx]
      exact ⟨(hval _ hx.2.2).1, (hτσ x hx.2.2).trans (hmixτ x hx.2.1)⟩
    · rw [hC' x hx]
      refine ⟨(hval _ hx.2).1, ?_⟩
      rw [← hπ (σ (π x.1, x.2)), (hval _ hx.2).2, hπ]
  · rintro x ((hx | hx) | hx) hxS
    · rw [show r' x = r x from if_neg hx.2]
      exact hrid x hx.1 hxS
    · have hxr : r x = x.1 := hrid x hx.1.1 hxS
      have hm : mix x = x.1 := by simp [mix, hxr, ← add_smul]
      rw [hB' x hx, hm]
      refine (huniq x ?_ hxS).2
      simpa [hxr] using hx.1.2
    · rw [hC' x hx]
      exact (huniq x (hNW x hx.1) hxS).2
  · obtain ⟨hxU, hxS⟩ := hx
    by_cases h : x ∈ tsupport φ
    · have hxr : r x = x.1 := hrid x hxU hxS
      have hm : mix x = x.1 := by simp [mix, hxr, ← add_smul]
      refine Or.inl (Or.inr ⟨⟨hxU, ?_⟩, hxU, ?_⟩)
      · simpa [hxr] using hφW h
      · show (π (mix x), x.2) ∈ O
        rw [hm]
        exact (huniq x (hφW h) hxS).1
    · exact Or.inl (Or.inl ⟨hxU, h⟩)
  · exact Or.inr ⟨hx.1, (huniq x (hNW x hx.1) hx.2).1⟩
  · refine ⟨?_, fun h ↦ Or.inl (Or.inl ⟨h, hx⟩)⟩
    rintro ((h | h) | h)
    · exact h.1
    · exact h.1.1
    · exact absurd (subset_tsupport _ (by simp [Function.mem_support, hφN x h.1])) hx
  · have hσ' : ∀ y, (y, x.2) ∈ O → τ' (σ (y, x.2)) = τ' y := fun y hy ↦ by
      rw [← hπ' (σ (y, x.2)), (hval _ hy).2]
    rcases hxU' with (h | h) | h
    · exact absurd hx h.2
    · rw [hB' x h, hσ' _ h.2.2, hπ', map_add, map_smul, map_smul, hτ' h.2.1, ← add_smul,
        sub_add_cancel, one_smul]
    · rw [hC' x h, hσ' _ h.2, hπ']

/-- Near a compact part of a fibrewise submanifold on whose tangent spaces a linear form is not
zero there is a retraction, smooth along fibres, keeping that form. -/
theorem IsFibrewiseSubmanifold.exists_retraction (hS : IsFibrewiseSubmanifold d S)
    {K : Set (E × P)} (hK : IsCompact K) (hKS : K ⊆ S) (τ : E →L[ℝ] ℝ)
    (hτ : ∀ p ∈ K,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), τ v ≠ 0) :
    ∃ (U : Set (E × P)) (r : E × P → E), IsRetractionPreserving S τ U r ∧ K ⊆ U := by
  have hloc : ∀ p : K, ∃ N : Set (E × P), IsOpen N ∧ p.1 ∈ N ∧ ∀ U r,
      IsRetractionPreserving S τ U r →
        ∃ U' r', IsRetractionPreserving S τ U' r' ∧ U ∩ S ⊆ U' ∧ N ∩ S ⊆ U' := by
    intro p
    obtain ⟨T, π, O, W, σ, -, -, hπτ, hO, hW, hpW, hσ, hval, huniq⟩ :=
      hS.exists_graph_preserving (hKS p.2) τ (hτ p p.2)
    obtain ⟨φ, N, hφ, hN, hpN, hφW, hφN⟩ := exists_cutoff (hW.mem_nhds hpW)
    exact ⟨N, hN, hpN, fun U r hr ↦ by
      obtain ⟨U', r', hr', hsub, hNU, -, -⟩ :=
        hr.exists_extend hπτ hO hW hσ hval huniq hφ hN hφW hφN
      exact ⟨U', r', hr', hsub, hNU⟩⟩
  choose N hN hpN hstep using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hN fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hpN _⟩
  suffices ∀ t : Finset K, ∃ U r, IsRetractionPreserving S τ U r ∧
      ∀ p ∈ t, N p ∩ S ⊆ U by
    obtain ⟨U, r, hr, hU⟩ := this t
    refine ⟨U, r, hr, fun x hx ↦ ?_⟩
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
    exact hU p hp ⟨hxp, hKS hx⟩
  intro t
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨∅, fun x ↦ x.1, ⟨isOpen_empty,
      (IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id), fun _ h ↦ h.elim,
      fun _ h ↦ h.elim⟩, by simp⟩
  | insert p t hp ih =>
    obtain ⟨U, r, hr, hU⟩ := ih
    obtain ⟨U', r', hr', hsub, hNp⟩ := hstep p U r hr
    refine ⟨U', r', hr', fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hNp
    · exact fun x hx ↦ hsub ⟨hU q hq hx, hx.2⟩

end Canon.Bordism
