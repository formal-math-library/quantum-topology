/-
Bounds on all derivatives of the Christoffel symbols, uniform in a family of flows.
-/
import Canon.Lemmas.Riemannian.FlowLimit.Bootstrap

/-!
# The bootstrap, uniformly in a family

For a family of data `SmoothLimit.BootstrapData` on intervals of bounded length with a common
beginning and one open set, with the
sizes of their bilinear expressions bounded uniformly in the family:

* `SmoothLimit.norm_sub_le_of_hasDerivAt_interior`: a bound of a derivative at the interior of an
  interval bounds the increments up to the ends.
* `SmoothLimit.BootstrapData.exists_bound_uniform`: if all space derivatives of `Γ` at one time,
  `G` and every `A m` are bounded on a compact set uniformly in the family, then so are all space
  derivatives of the three.

This is the form of the bootstrap that compactness theorems for sequences of flows need.
-/

open Set Filter Topology
open scoped ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

/-- On an interval, a bound of the derivative at the interior points bounds the increments of a
continuous function up to the end points. -/
theorem norm_sub_le_of_hasDerivAt_interior {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f f' : ℝ → X} {b T C : ℝ} (hbT : b < T)
    (hc : ContinuousOn f (Icc b T)) (hd : ∀ t ∈ Ioo b T, HasDerivAt f (f' t) t)
    (hC : ∀ t ∈ Ioo b T, ‖f' t‖ ≤ C) {s t : ℝ} (hs : s ∈ Icc b T) (ht : t ∈ Icc b T) :
    ‖f t - f s‖ ≤ C * |t - s| := by
  have hC0 : 0 ≤ C :=
    (norm_nonneg _).trans (hC _ (show (b + T) / 2 ∈ Ioo b T from ⟨by linarith, by linarith⟩))
  have hl : LipschitzOnWith C.toNNReal f (Ioo b T) :=
    (convex_Ioo b T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) fun r hr => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0]
        exact hC r hr
  have hl' := LipschitzOnWith.closure (by rwa [closure_Ioo hbT.ne]) hl
  rw [closure_Ioo hbT.ne] at hl'
  simpa [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ hC0] using hl'.dist_le_mul t ht s hs

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set E}
  {Z : ℕ → Type*} [∀ m, NormedAddCommGroup (Z m)] [∀ m, NormedSpace ℝ (Z m)]

/-- Bounds of each order up to `j` give a single nonnegative one. -/
theorem exists_bound_le {ι : Type*} {f : ℕ → ι → ℝ} {j : ℕ}
    (h : ∀ i ≤ j, ∃ C, ∀ x, f i x ≤ C) : ∃ C, 0 ≤ C ∧ ∀ i ≤ j, ∀ x, f i x ≤ C := by
  choose! C hC using h
  exact ⟨∑ i ∈ Finset.range (j + 1), |C i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun i hi x => (hC i hi x).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_range_succ_iff.2 hi)))⟩

/-- **The bootstrap, uniformly in a family.**  If on a compact set the space derivatives of `Γ` at
one time, `G`, and each `A m` are bounded uniformly in the family, so are all space derivatives of
`Γ`, `G` and `A m`. -/
theorem BootstrapData.exists_bound_uniform {ι : Type*} {b L : ℝ} {T : ι → ℝ} {Γ : ι → ℝ → E → V}
    {G : ι → ℝ → E → W} {A : ι → (m : ℕ) → ℝ → E → Z m}
    (D : ∀ i, BootstrapData U b (T i) (Γ i) (G i) (A i))
    (hB : ∃ N, ∀ i, ‖(D i).B‖ ≤ N) (hLG : ∃ N, ∀ i, ‖(D i).LG‖ ≤ N)
    (hJL : ∀ m, ∃ N, ∀ i, ‖(D i).J m‖ ≤ N ∧ ‖(D i).L m‖ ≤ N)
    {K : Set E} (hKU : K ⊆ U) {t₀ : ℝ} (ht₀ : ∀ i, t₀ ∈ Icc b (T i))
    (hbT : ∀ i, b < T i) (hlen : ∀ i, T i - b ≤ L)
    (hc : ∀ i j, ∀ y ∈ K, ContinuousOn (fun t => iteratedFDeriv ℝ j (Γ i t) y) (Icc b (T i)))
    (h₀ : ∀ j, ∃ C, ∀ i, ∀ y ∈ K, ‖iteratedFDeriv ℝ j (Γ i t₀) y‖ ≤ C)
    (hG : ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖G i t y‖ ≤ C)
    (hA : ∀ m, 1 ≤ m → ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖A i m t y‖ ≤ C) (j : ℕ) :
    (∃ C, ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ j (Γ i t) y‖ ≤ C) ∧
      (∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ j (G i t) y‖ ≤ C) ∧
      ∀ m, 1 ≤ m → ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ j (A i m t) y‖ ≤ C := by
  obtain ⟨NB, hNB⟩ := hB
  obtain ⟨NG, hNG⟩ := hLG
  choose NJ hNJ using hJL
  -- bounds for `G` and `A 1` up to an order give one for `Γ` in that order
  have hΓ : ∀ k, (∀ l ≤ k, ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K,
        ‖iteratedFDeriv ℝ l (G i t) y‖ ≤ C) →
      (∀ l ≤ k, ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ l (A i 1 t) y‖ ≤ C) →
      ∃ C, ∀ i, ∀ t ∈ Icc b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ k (Γ i t) y‖ ≤ C := by
    intro k hg ha
    obtain ⟨CG, hCG0, hCG⟩ := exists_bound_le
      (f := fun l (x : {x : ι × ℝ × E // x.2.1 ∈ Ioo b (T x.1) ∧ x.2.2 ∈ K}) =>
        ‖iteratedFDeriv ℝ l (G x.1.1 x.1.2.1) x.1.2.2‖) fun l hl => (hg l hl).imp fun C hC x =>
        hC _ _ x.2.1 _ x.2.2
    obtain ⟨CA, hCA0, hCA⟩ := exists_bound_le
      (f := fun l (x : {x : ι × ℝ × E // x.2.1 ∈ Ioo b (T x.1) ∧ x.2.2 ∈ K}) =>
        ‖iteratedFDeriv ℝ l (A x.1.1 1 x.1.2.1) x.1.2.2‖) fun l hl => (ha l hl).imp fun C hC x =>
        hC _ _ x.2.1 _ x.2.2
    obtain ⟨C₀, hC₀⟩ := h₀ k
    refine ⟨C₀ + |NB| * 2 ^ k * (CG * CA) * L, fun i t ht y hy => ?_⟩
    have hd : ∀ s ∈ Ioo b (T i),
        ‖iteratedFDeriv ℝ k (fun z => (D i).B (G i s z) (A i 1 s z)) y‖ ≤
          |NB| * 2 ^ k * (CG * CA) := fun s hs =>
      (norm_iteratedFDeriv_bilin_le (D i).isOpen (D i).B ((D i).smoothG s hs)
        ((D i).smoothA 1 le_rfl s hs) (hKU hy) (a := CG) (b := CA)
        (fun l hl => hCG l hl ⟨(i, s, y), hs, hy⟩)
        (fun l hl => hCA l hl ⟨(i, s, y), hs, hy⟩)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ((hNB i).trans (le_abs_self _))
          (by positivity)) (by positivity))
    have h := norm_sub_le_of_hasDerivAt_interior (hbT i) (hc i k y hy)
      (fun s hs => (D i).hasDerivAt_iteratedFDeriv hs (hKU hy) k) hd (ht₀ i) ht
    have habs : |t - t₀| ≤ L := abs_sub_le_iff.2
      ⟨by linarith [ht.2, (ht₀ i).1, hlen i], by linarith [ht.1, (ht₀ i).2, hlen i]⟩
    calc ‖iteratedFDeriv ℝ k (Γ i t) y‖
        ≤ ‖iteratedFDeriv ℝ k (Γ i t₀) y‖ + ‖iteratedFDeriv ℝ k (Γ i t) y -
            iteratedFDeriv ℝ k (Γ i t₀) y‖ := norm_le_insert' _ _
      _ ≤ _ := add_le_add (hC₀ i y hy)
          (h.trans (mul_le_mul_of_nonneg_left habs (by positivity)))
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with - | j
    · refine ⟨hΓ 0 ?_ ?_, hG.imp fun C hC i t ht y hy => by simpa using hC i t ht y hy,
        fun m hm => (hA m hm).imp fun C hC i t ht y hy => by simpa using hC i t ht y hy⟩
      · exact fun l hl => by
          obtain rfl := Nat.le_zero.1 hl
          exact hG.imp fun C hC i t ht y hy => by simpa using hC i t ht y hy
      · exact fun l hl => by
          obtain rfl := Nat.le_zero.1 hl
          exact (hA 1 le_rfl).imp fun C hC i t ht y hy => by simpa using hC i t ht y hy
    have hlow : ∀ l ≤ j, _ := fun l hl => ih l (Nat.lt_succ_of_le hl)
    obtain ⟨cΓ, hcΓ0, hcΓ⟩ := exists_bound_le
      (f := fun l (x : {x : ι × ℝ × E // x.2.1 ∈ Ioo b (T x.1) ∧ x.2.2 ∈ K}) =>
        ‖iteratedFDeriv ℝ l (Γ x.1.1 x.1.2.1) x.1.2.2‖) fun l hl => (hlow l hl).1.imp
          fun C hC x => hC _ _ (Ioo_subset_Icc_self x.2.1) _ x.2.2
    obtain ⟨cG, hcG0, hcG⟩ := exists_bound_le
      (f := fun l (x : {x : ι × ℝ × E // x.2.1 ∈ Ioo b (T x.1) ∧ x.2.2 ∈ K}) =>
        ‖iteratedFDeriv ℝ l (G x.1.1 x.1.2.1) x.1.2.2‖) fun l hl => (hlow l hl).2.1.imp
          fun C hC x => hC _ _ x.2.1 _ x.2.2
    have hcA : ∀ m, 1 ≤ m → ∃ C, 0 ≤ C ∧ ∀ l ≤ j,
        ∀ x : {x : ι × ℝ × E // x.2.1 ∈ Ioo b (T x.1) ∧ x.2.2 ∈ K},
          ‖iteratedFDeriv ℝ l (A x.1.1 m x.1.2.1) x.1.2.2‖ ≤ C := fun m hm =>
      exists_bound_le fun l hl => ((hlow l hl).2.2 m hm).imp fun C hC x =>
        hC _ _ x.2.1 _ x.2.2
    have nG : ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ (j + 1) (G i t) y‖ ≤ C := by
      refine ⟨|NG| * 2 ^ j * (cΓ * cG), fun i t ht y hy => ?_⟩
      rw [norm_iteratedFDeriv_succ_eq (D i).isOpen ((D i).spaceG t ht) (hKU hy)]
      exact (norm_iteratedFDeriv_bilin_le (D i).isOpen (D i).LG ((D i).smoothΓ_at ht)
        ((D i).smoothG t ht) (hKU hy) (fun l hl => hcΓ l hl ⟨(i, t, y), ht, hy⟩)
        (fun l hl => hcG l hl ⟨(i, t, y), ht, hy⟩)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((hNG i).trans (le_abs_self _)) (by positivity))
          (by positivity))
    have nA : ∀ m, 1 ≤ m →
        ∃ C, ∀ i, ∀ t ∈ Ioo b (T i), ∀ y ∈ K, ‖iteratedFDeriv ℝ (j + 1) (A i m t) y‖ ≤ C := by
      intro m hm
      obtain ⟨c₁, hc₁0, hc₁⟩ := hcA (m + 1) (by omega)
      obtain ⟨c₂, hc₂0, hc₂⟩ := hcA m hm
      refine ⟨|NJ m| * c₁ + |NJ m| * 2 ^ j * (cΓ * c₂), fun i t ht y hy => ?_⟩
      have hyU := hKU hy
      have hU := (D i).isOpen
      have h1 : ContDiffOn ℝ ∞ (fun z => (D i).J m (A i (m + 1) t z)) U :=
        ((D i).J m).contDiff.comp_contDiffOn ((D i).smoothA (m + 1) (by omega) t ht)
      have h2 : ContDiffOn ℝ ∞ (fun z => (D i).L m (Γ i t z) (A i m t z)) U :=
        ((D i).L m).isBoundedBilinearMap.contDiff.comp₂_contDiffOn ((D i).smoothΓ_at ht)
          ((D i).smoothA m hm t ht)
      rw [norm_iteratedFDeriv_succ_eq hU ((D i).spaceA m hm t ht) hyU,
        ← iteratedFDerivWithin_of_isOpen j hU hyU,
        fun_iteratedFDerivWithin_add_apply
          ((h1.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt hyU)
          ((h2.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt hyU) hU.uniqueDiffOn hyU,
        iteratedFDerivWithin_of_isOpen j hU hyU, iteratedFDerivWithin_of_isOpen j hU hyU]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (((D i).J m).norm_iteratedFDeriv_comp_left
          (((D i).smoothA (m + 1) (by omega) t ht).contDiffAt (hU.mem_nhds hyU))
          (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul ((hNJ m i).1.trans (le_abs_self _))
            (hc₁ j le_rfl ⟨(i, t, y), ht, hy⟩) (norm_nonneg _) (abs_nonneg _))
      · exact (norm_iteratedFDeriv_bilin_le hU ((D i).L m) ((D i).smoothΓ_at ht)
          ((D i).smoothA m hm t ht) hyU (fun l hl => hcΓ l hl ⟨(i, t, y), ht, hy⟩)
          (fun l hl => hc₂ l hl ⟨(i, t, y), ht, hy⟩)).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((hNJ m i).2.trans (le_abs_self _)) (by positivity))
            (by positivity))
    refine ⟨hΓ (j + 1) (fun l hl => ?_) (fun l hl => ?_), nG, nA⟩
    · rcases hl.lt_or_eq with h | rfl
      exacts [(ih l h).2.1, nG]
    · rcases hl.lt_or_eq with h | rfl
      exacts [(ih l h).2.2 1 le_rfl, nA 1 le_rfl]

end SmoothLimit
