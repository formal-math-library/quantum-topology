import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma

/-!
# Extending families of configurations

A continuous family of configurations in `ℝ^k`, given on a closed subset of a cube of dimension
`l < k`, extends over the whole cube. The proof approximates by a `C¹` family, which a small
translation of each point puts in general position, and corrects it near the closed subset.
-/

namespace Canon

namespace LinkHomology

open scoped unitInterval
open Set Metric Module

variable {l k : ℕ}

theorem exists_pos_forall_le {T ι : Type*} [TopologicalSpace T] [Finite ι] {K : Set T}
    (hK : IsCompact K) {f : ι → T → ℝ} (hf : ∀ i, Continuous (f i))
    (hpos : ∀ i, ∀ t ∈ K, 0 < f i t) : ∃ δ > 0, ∀ i, ∀ t ∈ K, δ ≤ f i t := by
  choose δ hδ hle using fun i => hK.exists_forall_le' (hf i).continuousOn (hpos i)
  cases nonempty_fintype ι
  by_cases hι : Nonempty ι
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty δ,
      (Finset.lt_inf'_iff _).2 fun i _ => hδ i,
      fun i t ht => (Finset.inf'_le _ (Finset.mem_univ i)).trans (hle i t ht)⟩
  · exact ⟨1, one_pos, fun i => absurd ⟨i⟩ hι⟩

/-- The restrictions to the cube of `C¹` functions. -/
def smoothSubalgebra (l : ℕ) : Subalgebra ℝ C(Fin l → I, ℝ) where
  carrier := {f | ∃ g : (Fin l → ℝ) → ℝ, ContDiff ℝ 1 g ∧ ∀ t, f t = g fun i => t i}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    exact ⟨_, hg.mul hg', fun t => by simp [h t, h' t]⟩
  one_mem' := ⟨_, contDiff_const, fun _ => rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    exact ⟨_, hg.add hg', fun t => by simp [h t, h' t]⟩
  zero_mem' := ⟨_, contDiff_const, fun _ => rfl⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun _ => rfl⟩

theorem smoothSubalgebra_separatesPoints : (smoothSubalgebra l).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  refine ⟨_, ⟨⟨fun t => (t i : ℝ), by fun_prop⟩,
    ⟨fun u => u i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩, rfl⟩, fun h => hi (Subtype.ext h)⟩

variable {A X : Type*} [Finite A] (s : A → X)

theorem exists_translation (hl : l < k) {G : A → (Fin l → ℝ) → Fin k → ℝ}
    (hG : ∀ a, ContDiff ℝ 1 (G a)) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : A → Fin k → ℝ, (∀ a, ‖c a‖ < ε) ∧
      ∀ a a', a ≠ a' → ∀ t : Fin l → I,
        G a (fun i => t i) + c a ≠ G a' (fun i => t i) + c a' := by
  classical
  cases nonempty_fintype A
  suffices ∀ S : Finset A, ∃ c : A → Fin k → ℝ, (∀ a, ‖c a‖ < ε) ∧
      ∀ a ∈ S, ∀ a' ∈ S, a ≠ a' → ∀ t : Fin l → I,
        G a (fun i => t i) + c a ≠ G a' (fun i => t i) + c a' by
    obtain ⟨c, hc, h⟩ := this Finset.univ
    exact ⟨c, hc, fun a a' => h a (Finset.mem_univ a) a' (Finset.mem_univ a')⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨0, fun _ => by simpa using hε, by simp⟩
  | insert a S haS ih =>
    obtain ⟨c, hc, hsep⟩ := ih
    let bad : A → Set (Fin k → ℝ) := fun a' =>
      (fun t : Fin l → I => G a' (fun i => t i) - G a (fun i => t i) + c a') '' univ
    have hbad : ∀ a', IsOpen (bad a')ᶜ ∧ Dense (bad a')ᶜ := by
      intro a'
      have hsmooth := (((hG a').sub (hG a)).add (contDiff_const (c := c a')))
      refine ⟨((isCompact_univ.image ?_).isClosed).isOpen_compl, ?_⟩
      · exact (((hG a').continuous.comp (by fun_prop)).sub
          ((hG a).continuous.comp (by fun_prop))).add continuous_const
      · refine (hsmooth.dense_compl_range_of_finrank_lt_finrank ?_).mono ?_
        · simpa using hl
        · exact compl_subset_compl.2 (image_subset_iff.2 fun t _ => ⟨fun i => (t i : ℝ), rfl⟩)
    have hdense : Dense (⋂ a' ∈ S, (bad a')ᶜ) := by
      exact dense_biInter_of_isOpen (fun a' _ => (hbad a').1) S.countable_toSet
        fun a' _ => (hbad a').2
    obtain ⟨d, hd, hdε⟩ := hdense.exists_mem_open isOpen_ball ⟨c a, mem_ball_self (half_pos
      (sub_pos.2 (hc a)))⟩
    refine ⟨Function.update c a d, fun b => ?_, ?_⟩
    · rcases eq_or_ne b a with rfl | hb
      · rw [Function.update_self]
        have := norm_le_norm_add_norm_sub' d (c b)
        rw [mem_ball, dist_eq_norm] at hdε
        linarith [hc b]
      · rw [Function.update_of_ne hb]; exact hc b
    · have key : ∀ a' ∈ S, ∀ t : Fin l → I,
          G a (fun i => t i) + d ≠ G a' (fun i => t i) + c a' := fun a' ha' t h =>
        (mem_iInter₂.1 hd a' ha') ⟨t, mem_univ t, by
          show G a' (fun i => t i) - G a (fun i => t i) + c a' = d
          rw [sub_add_eq_add_sub, ← h, add_sub_cancel_left]⟩
      intro b hb b' hb' hne t
      simp only [Finset.mem_insert] at hb hb'
      rcases hb with rfl | hb <;> rcases hb' with rfl | hb'
      · exact absurd rfl hne
      · rw [Function.update_self, Function.update_of_ne hne.symm]; exact key b' hb' t
      · rw [Function.update_self, Function.update_of_ne hne]; exact fun h => key b hb t h.symm
      · rw [Function.update_of_ne (fun h : b = a => haS (h ▸ hb)),
          Function.update_of_ne (fun h : b' = a => haS (h ▸ hb'))]
        exact hsep b hb b' hb' hne t

/-- A continuous family of points of the open unit cube of dimension `k`, distinct within each
fibre of `s`, defined on a closed subset of a cube of dimension less than `k`, extends to the
whole cube. -/
theorem exists_configuration_extension (hl : l < k) {K : Set (Fin l → I)} (hK : IsClosed K)
    (f : C(K, A → Fin k → ℝ)) (hmem : ∀ t a i, f t a i ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ t a a', a ≠ a' → s a = s a' → f t a ≠ f t a') :
    ∃ g : C(Fin l → I, A → Fin k → ℝ), (∀ t a i, g t a i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t a a', a ≠ a' → s a = s a' → g t a ≠ g t a') ∧ ∀ t : K, g t = f t := by
  classical
  obtain ⟨F₀, hF₀⟩ := ContinuousMap.exists_restrict_eq hK f
  have hF₀K : ∀ t : K, F₀ t = f t := fun t => DFunLike.congr_fun hF₀ t
  cases nonempty_fintype A
  obtain ⟨η₀, hη₀, hηle⟩ := exists_pos_forall_le hK.isCompact
    (f := fun (q : A × Fin k) t => min (F₀ t q.1 q.2) (1 - F₀ t q.1 q.2))
    (fun q => by fun_prop) fun q t ht => by
      rw [hF₀K ⟨t, ht⟩]
      exact lt_min (hmem _ _ _).1 (sub_pos.2 (hmem _ _ _).2)
  obtain ⟨η, hη, hη1, hηη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ η ≤ η₀ :=
    ⟨min η₀ (1 / 2), lt_min hη₀ (by norm_num), min_le_right _ _, min_le_left _ _⟩
  have hη01 : η ≤ 1 - η := by linarith
  let F : C(Fin l → I, A → Fin k → ℝ) :=
    ⟨fun t a i => projIcc η (1 - η) hη01 (F₀ t a i), by fun_prop⟩
  have hFK : ∀ t : K, F t = f t := fun t => by
    funext a i
    have h := hηle (a, i) t t.2
    simp only [hF₀K, le_min_iff] at h
    show (projIcc η (1 - η) hη01 (F₀ t a i) : ℝ) = _
    rw [hF₀K, projIcc_of_mem _ ⟨by linarith [h.1], by linarith [h.2]⟩]
  have hFrange : ∀ t a i, η ≤ F t a i ∧ F t a i ≤ 1 - η := fun t a i =>
    (projIcc η (1 - η) hη01 (F₀ t a i)).2
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le hK.isCompact
    (f := fun (q : {q : A × A // q.1 ≠ q.2 ∧ s q.1 = s q.2}) t => dist (F t q.1.1) (F t q.1.2))
    (fun q => by fun_prop) fun q t ht => dist_pos.2 <| by
      simpa only [hFK ⟨t, ht⟩] using hinj ⟨t, ht⟩ _ _ q.2.1 q.2.2
  obtain ⟨ε, hε, hεδ, hεη⟩ : ∃ ε : ℝ, 0 < ε ∧ 8 * ε ≤ δ ∧ 2 * ε ≤ η :=
    ⟨min (δ / 8) (η / 2), lt_min (by linarith) (by linarith),
      by linarith [min_le_left (δ / 8) (η / 2)], by linarith [min_le_right (δ / 8) (η / 2)]⟩
  choose G₀ hG₀ using fun (q : A × Fin k) =>
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (smoothSubalgebra l) smoothSubalgebra_separatesPoints (fun t => F t q.1 q.2)
      (by fun_prop) (ε / 2) (half_pos hε)
  choose G hGsmooth hGeq using fun q => (G₀ q).2
  obtain ⟨c, hc, hcsep⟩ := exists_translation (G := fun a u i => G (a, i) u) hl
    (fun a => contDiff_pi.2 fun i => hGsmooth (a, i)) (half_pos hε)
  let g₀ : C(Fin l → I, A → Fin k → ℝ) :=
    ⟨fun t a i => G (a, i) (fun j => t j) + c a i,
      continuous_pi fun a => continuous_pi fun i =>
        ((hGsmooth (a, i)).continuous.comp (by fun_prop)).add continuous_const⟩
  have hnear : ∀ t a i, |g₀ t a i - F t a i| ≤ ε := fun t a i => by
    have h1 := hG₀ (a, i) t
    rw [Real.norm_eq_abs, hGeq (a, i) t] at h1
    have h2 : |c a i| < ε / 2 := lt_of_le_of_lt (norm_le_pi_norm (c a) i) (hc a)
    show |G (a, i) (fun j => t j) + c a i - F t a i| ≤ ε
    rw [abs_le]
    constructor <;> linarith [abs_lt.1 h1, abs_lt.1 h2]
  let W := {t | ∀ q : {q : A × A // q.1 ≠ q.2 ∧ s q.1 = s q.2},
    δ / 2 < dist (F t q.1.1) (F t q.1.2)}
  have hW : IsOpen W := by
    rw [show W = ⋂ q : {q : A × A // q.1 ≠ q.2 ∧ s q.1 = s q.2},
      {t | δ / 2 < dist (F t q.1.1) (F t q.1.2)} from Set.ext fun t => by simp [W]]
    exact isOpen_iInter_of_finite fun q => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨φ, hφ0, hφ1, hφmem⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl hK
    (disjoint_left.2 fun t ht htK => ht fun q => by linarith [hδle q t htK])
  let g : C(Fin l → I, A → Fin k → ℝ) :=
    ⟨fun t a i => (1 - φ t) * g₀ t a i + φ t * F t a i, by fun_prop⟩
  have hgnear : ∀ t a i, |g t a i - F t a i| ≤ ε := fun t a i => by
    show |(1 - φ t) * g₀ t a i + φ t * F t a i - F t a i| ≤ ε
    rw [show (1 - φ t) * g₀ t a i + φ t * F t a i - F t a i
      = (1 - φ t) * (g₀ t a i - F t a i) by ring, abs_mul,
      abs_of_nonneg (by linarith [(hφmem t).2] : (0 : ℝ) ≤ 1 - φ t)]
    calc (1 - φ t) * |g₀ t a i - F t a i| ≤ 1 * |g₀ t a i - F t a i| :=
          mul_le_mul_of_nonneg_right (by linarith [(hφmem t).1]) (abs_nonneg _)
      _ ≤ ε := by simpa using hnear t a i
  refine ⟨g, fun t a i => ?_, fun t a a' hne hs h => ?_, fun t => ?_⟩
  · have := abs_le.1 (hgnear t a i)
    have := hFrange t a i
    constructor <;> linarith
  · by_cases ht : t ∈ W
    · have h1 : dist (F t a) (F t a') ≤ 2 * ε := (dist_pi_le_iff (by linarith)).2 fun i => by
        have e1 := abs_le.1 (hgnear t a i)
        have e2 := abs_le.1 (hgnear t a' i)
        rw [h] at e1
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
      linarith [ht ⟨(a, a'), hne, hs⟩]
    · refine hcsep a a' hne t ?_
      funext i
      simpa [g, hφ0 ht, g₀] using congrFun h i
  · funext a i
    simp [g, hφ1 t.2, hFK]

end LinkHomology

end Canon
