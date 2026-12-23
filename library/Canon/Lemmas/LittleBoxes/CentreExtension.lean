import Canon.Lemmas.LittleBoxes.LipschitzApprox
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.MulAction

/-!
# Extending families of pairwise distinct points by general position

Let `K` be a compact metric space of Hausdorff dimension less than `k` and `T ⊆ K` a closed
subset.  A continuous family, parametrised by `T`, of finitely many points of `ℝ^k` in which
prescribed pairs of points stay distinct extends to such a family over all of `K`
(`LittleBoxes.exists_extension_ne`).

The proof is a general-position argument: extend the family continuously (Tietze), keep it
near `T`, and replace it away from `T` by a Lipschitz approximation translated by a generic
vector; the vectors to avoid form a Lipschitz image of `K`, which has Hausdorff dimension
less than `k` and hence dense complement.
-/

open Set Metric Module

namespace LittleBoxes

variable {K : Type*} [MetricSpace K]

/-- Finitely many Lipschitz images of a compact metric space of Hausdorff dimension less than
`k` miss vectors of `ℝ^k` of arbitrarily small norm. -/
theorem exists_small_notMem_range {k : ℕ} {ι : Type*} [Finite ι] (f : ι → K → Fin k → ℝ)
    (hf : ∀ i, ∃ L, LipschitzWith L (f i)) (hdim : dimH (univ : Set K) < k) {ε : ℝ}
    (hε : 0 < ε) : ∃ v : Fin k → ℝ, ‖v‖ < ε ∧ ∀ i x, f i x ≠ v := by
  have hS : dimH (⋃ i, range (f i)) < (finrank ℝ (Fin k → ℝ) : ENNReal) := by
    rw [dimH_iUnion, finrank_fin_fun]
    refine lt_of_le_of_lt (iSup_le fun i => ?_) hdim
    obtain ⟨L, hL⟩ := hf i
    rw [← image_univ]
    exact hL.dimH_image_le univ
  obtain ⟨v, hv, hv'⟩ := (dense_compl_of_dimH_lt_finrank hS).exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hε⟩
  refine ⟨v, by simpa using hv', fun i x h => hv ?_⟩
  exact mem_iUnion.2 ⟨i, x, h⟩

/-- A finite family of positive numbers has a positive lower bound. -/
theorem exists_pos_forall_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i => (h.false i).elim⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- A continuous function that is positive on a compact set is bounded below there by a positive
constant. -/
theorem exists_pos_forall_le_of_isCompact {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) {g : X → ℝ} (hg : Continuous g) (hpos : ∀ x ∈ S, 0 < g x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ g x := by
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn h hg.continuousOn
    exact ⟨g x, hpos x hx, fun y hy => hmin hy⟩

/-- **Centre extension lemma.** Let `K` be a compact metric space of Hausdorff dimension less
than `k`, let `T ⊆ K` be closed, and let `r` be a relation on a finite set `A` relating only
distinct elements.  A family `c y : A → ℝ^k` of points, continuous in `y ∈ T`, such that
`c y a ≠ c y b` whenever `r a b`, extends to a continuous family over `K` with the same
property. -/
theorem exists_extension_ne [CompactSpace K] {k : ℕ} {A : Type*} [Finite A] (r : A → A → Prop)
    (hr : ∀ a b, r a b → a ≠ b) (hdim : dimH (univ : Set K) < k) {T : Set K} (hT : IsClosed T)
    (c : K → A → Fin k → ℝ) (hc : ContinuousOn c T)
    (hne : ∀ y ∈ T, ∀ a b, r a b → c y a ≠ c y b) :
    ∃ C : K → A → Fin k → ℝ, Continuous C ∧ (∀ y ∈ T, C y = c y) ∧
      ∀ x a b, r a b → C x a ≠ C x b := by
  classical
  cases nonempty_fintype A
  -- Step 1: a continuous extension `C₀` of `c`.
  obtain ⟨C₀, hC₀⟩ := ContinuousMap.exists_restrict_eq hT
    (⟨T.domRestrict c, continuousOn_iff_continuous_domRestrict.1 hc⟩ : C(T, A → Fin k → ℝ))
  have hC₀T : ∀ y ∈ T, C₀ y = c y := fun y hy => DFunLike.congr_fun hC₀ ⟨y, hy⟩
  -- Step 2: the open set `U` where `C₀` keeps the prescribed pairs distinct, and a cutoff.
  set U : Set K := {x | ∀ a b, r a b → C₀ x a ≠ C₀ x b} with hU
  have hUopen : IsOpen U := by
    have : U = ⋂ a, ⋂ b, ⋂ (_ : r a b), {x | C₀ x a ≠ C₀ x b} := by
      ext x; simp [hU]
    rw [this]
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    by_cases hab : r a b
    · simp only [hab, iInter_true]
      exact isOpen_ne_fun (by fun_prop) (by fun_prop)
    · simp [hab]
  have hTU : T ⊆ U := fun y hy a b hab => by rw [hC₀T y hy]; exact hne y hy a b hab
  obtain ⟨θ₀, hθ₀T, hθ₀U, hθ₀I⟩ := exists_continuous_zero_one_of_isClosed hT hUopen.isClosed_compl
    (disjoint_compl_right.mono_left hTU)
  -- the compact set `K'` on which `C₀` is still good, with a uniform bound `δ`
  set K' : Set K := {x | θ₀ x ≤ 1 / 2} with hK'
  have hK'c : IsCompact K' := (isClosed_le θ₀.continuous continuous_const).isCompact
  have hK'U : K' ⊆ U := fun x hx => by
    by_contra hxU
    have h1 : θ₀ x = 1 := hθ₀U hxU
    have h2 : θ₀ x ≤ 1 / 2 := hx
    rw [h1] at h2
    norm_num at h2
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K', ∀ a b, r a b → δ ≤ ‖C₀ x a - C₀ x b‖ := by
    have h : ∀ p : A × A, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K', r p.1 p.2 → δ ≤ ‖C₀ x p.1 - C₀ x p.2‖ := by
      intro p
      by_cases hp : r p.1 p.2
      · obtain ⟨δ, hδ, hδ'⟩ := exists_pos_forall_le_of_isCompact hK'c
          (g := fun x => ‖C₀ x p.1 - C₀ x p.2‖) (by fun_prop)
          (fun x hx => norm_pos_iff.2 (sub_ne_zero.2 (hK'U hx _ _ hp)))
        exact ⟨δ, hδ, fun x hx _ => hδ' x hx⟩
      · exact ⟨1, one_pos, fun x _ h => (hp h).elim⟩
    choose δ' hδ'pos hδ' using h
    obtain ⟨δ, hδ, hδle⟩ := exists_pos_forall_le_of_finite δ' hδ'pos
    exact ⟨δ, hδ, fun x hx a b hab => (hδle (a, b)).trans (hδ' (a, b) x hx hab)⟩
  obtain ⟨δ, hδ, hδK'⟩ := hδ
  -- Step 3: a Lipschitz approximation `C₁` of `C₀`.
  obtain ⟨C₁, ⟨L, hL⟩, hC₁⟩ := exists_lipschitz_approx_pi_pi (fun x => C₀ x) C₀.continuous
    (ε := δ / 8) (by positivity)
  -- Step 4: a generic small translation `w a = lam a • v`.
  set n : ℕ := Fintype.card A with hn
  let e : A ≃ Fin n := Fintype.equivFin A
  let lam : A → ℝ := fun a => ((e a : ℕ) : ℝ)
  have hlam : ∀ a b, a ≠ b → lam a - lam b ≠ 0 := fun a b hab h => by
    apply hab
    have h' : ((e a : ℕ) : ℝ) = ((e b : ℕ) : ℝ) := sub_eq_zero.1 h
    exact e.injective (Fin.ext (by exact_mod_cast h'))
  have hlam_le : ∀ a, |lam a| ≤ n := fun a => by
    have : ((e a : ℕ) : ℝ) ≤ n := by exact_mod_cast (e a).2.le
    rw [abs_of_nonneg (by positivity)]
    exact this
  obtain ⟨v, hv, hvne⟩ := exists_small_notMem_range
    (fun (p : A × A) (x : K) => (lam p.1 - lam p.2)⁻¹ • (C₁ x p.2 - C₁ x p.1))
    (fun p => by
      refine ⟨‖(lam p.1 - lam p.2)⁻¹‖₊ * (L + L), ?_⟩
      have h1 : LipschitzWith L (fun x => C₁ x p.2) := by
        simpa [Function.comp_def] using (LipschitzWith.eval p.2).comp hL
      have h2 : LipschitzWith L (fun x => C₁ x p.1) := by
        simpa [Function.comp_def] using (LipschitzWith.eval p.1).comp hL
      exact (lipschitzWith_smul _).comp (h1.sub h2))
    hdim (ε := δ / (8 * (n + 1))) (by positivity)
  set w : A → Fin k → ℝ := fun a => lam a • v with hw
  have hwnorm : ‖w‖ ≤ δ / 8 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    rw [hw, norm_smul, Real.norm_eq_abs]
    calc |lam a| * ‖v‖ ≤ n * (δ / (8 * (n + 1))) := by
          gcongr
          · exact hlam_le a
    _ ≤ δ / 8 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  -- Step 5: the cutoff `θ` and the extension `G`.
  set θ : K → ℝ := fun x => min 1 (2 * θ₀ x) with hθ
  have hθc : Continuous θ := by fun_prop
  have hθT : ∀ y ∈ T, θ y = 0 := fun y hy => by
    have : θ₀ y = 0 := hθ₀T hy
    simp [hθ, this]
  have hθ01 : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x => by
    have := (hθ₀I x).1
    exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hθK' : ∀ x, θ x = 1 ∨ x ∈ K' := fun x => by
    by_cases h : 1 ≤ 2 * θ₀ x
    · left; simp [hθ, h]
    · right
      simp only [not_le] at h
      show θ₀ x ≤ 1 / 2
      linarith
  have hC₁c : Continuous C₁ := hL.continuous
  refine ⟨fun x => C₀ x + θ x • (C₁ x + w - C₀ x), by fun_prop, fun y hy => ?_, fun x a b hab => ?_⟩
  · simp [hθT y hy, hC₀T y hy]
  · rcases hθK' x with h1 | hxK'
    · -- the generic region
      simp only [h1, one_smul, add_sub_cancel]
      intro h
      have hab' : lam a - lam b ≠ 0 := hlam a b (hr a b hab)
      apply hvne (a, b) x
      have h' : C₁ x a + lam a • v = C₁ x b + lam b • v := by
        simpa [hw] using h
      have h'' : (lam a - lam b) • v = C₁ x b - C₁ x a := by
        rw [sub_smul]
        rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
        rw [add_comm, h', add_comm]
      show (lam a - lam b)⁻¹ • (C₁ x b - C₁ x a) = v
      rw [← h'', smul_smul, inv_mul_cancel₀ hab', one_smul]
    · -- the collar region, where `C₀` dominates
      intro h
      have hd := hδK' x hxK' a b hab
      have hz : ‖C₁ x + w - C₀ x‖ ≤ δ / 4 := by
        calc ‖C₁ x + w - C₀ x‖ = ‖(C₁ x - C₀ x) + w‖ := by congr 1; abel
        _ ≤ ‖C₁ x - C₀ x‖ + ‖w‖ := norm_add_le _ _
        _ ≤ δ / 8 + δ / 8 := add_le_add (hC₁ x).le hwnorm
        _ = δ / 4 := by ring
      set z : A → Fin k → ℝ := C₁ x + w - C₀ x with hzdef
      have hza : ‖z a‖ ≤ δ / 4 := (norm_le_pi_norm z a).trans hz
      have hzb : ‖z b‖ ≤ δ / 4 := (norm_le_pi_norm z b).trans hz
      have h' : C₀ x a - C₀ x b = θ x • (z b - z a) := by
        have h2 : C₀ x a + θ x • z a = C₀ x b + θ x • z b := h
        rw [smul_sub]
        exact sub_eq_sub_iff_add_eq_add.2 (by rw [h2, add_comm])
      have : ‖C₀ x a - C₀ x b‖ ≤ δ / 2 := by
        rw [h', norm_smul, Real.norm_eq_abs, abs_of_nonneg (hθ01 x).1]
        calc θ x * ‖z b - z a‖ ≤ 1 * (‖z b‖ + ‖z a‖) := by
              gcongr
              · exact (hθ01 x).2
              · exact norm_sub_le _ _
        _ ≤ δ / 2 := by linarith
      linarith

end LittleBoxes
