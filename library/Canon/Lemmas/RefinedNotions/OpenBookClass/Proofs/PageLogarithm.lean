/-
Logarithms on a page.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.PageLoop

/-!
# Logarithms on a page

A nowhere vanishing function on a closed page has a continuous logarithm if it has one along the
loops dual to strips that cut the page into a disc.

## Main results

* `RefinedNotions.OpenBookClass.hasLogOn_page`: the logarithm.
-/

open Set Function Filter Metric Topology FarFloer.Contact FurtherProofs.ContactClass
open ContinuousLog
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {κ : Type*} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {F : κ → ℝ × ℝ → M} {δ : ℝ}

/-- A logarithm on the page off the bands extends over the band of a strip if there is one along the
loop dual to the strip. -/
theorem exists_log_band [T2Space M] (hF : IsStripSystem π T δ F) {i : κ} {γ : ℝ → M}
    (hγ : IsPageLoop π L F i γ) {f : M → ℂ} (hf : ContinuousOn f (L.carrier ∪ {q | π q = -1}))
    (h0 : ∀ x ∈ L.carrier ∪ {q | π q = -1}, f x ≠ 0) {θ : ℝ → ℂ} (hθ : Continuous θ)
    (hθp : Periodic θ 1) (hθf : ∀ u, f (γ u) = Complex.exp (θ u)) {φ : M → ℂ}
    (hφ : ContinuousOn φ ((L.carrier ∪ {q | π q = -1}) \
      ⋃ k, F k '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))))
    (hφf : ∀ x ∈ (L.carrier ∪ {q | π q = -1}) \ ⋃ k, F k '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)),
      f x = Complex.exp (φ x)) :
    ∃ ψ : M → ℂ, ContinuousOn ψ (F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))) ∧
      (∀ x ∈ F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)), f x = Complex.exp (ψ x)) ∧
      ∀ x ∈ F i '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2)),
        x ∉ ⋃ k, F k '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)) → ψ x = φ x := by
  set S := L.carrier ∪ {q | π q = -1} with hS
  set R := Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) with hR
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have hRb : R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))
  have hFS : ∀ p ∈ R, F i p ∈ S := fun p hp => by
    by_cases h : p.1 = 0 ∨ p.1 = 1
    · exact Or.inl ((strip_mem_binding_iff hF i (hRb hp)).2 h)
    · push Not at h
      exact Or.inr (hF.mem_page i p ⟨⟨hp.1.1.lt_of_ne' h.1, hp.1.2.lt_of_ne h.2⟩, (hRb hp).2⟩).1
  have hFc : ContinuousOn (F i) R := (hF.continuousOn i).mono hRb
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨χ, hχ, hχf⟩ := hasLogOn_of_isCompact_convex hRc
    ((convex_Icc _ _).prod (convex_Icc _ _)) (hf.comp hFc hFS) fun p hp => h0 _ (hFS p hp)
  -- on the sides of the band
  have hside : ∀ e : ℝ, |e| = 1 / 2 → ∃ m : ℤ, ∀ s ∈ Icc (0 : ℝ) 1,
      φ (F i (s, e)) = χ (s, e) + m * c := fun e he => by
    have hm : MapsTo (fun s : ℝ => (s, e)) (Icc 0 1) R := fun s hs => ⟨hs, abs_le.1 he.le⟩
    have hD : MapsTo (fun s => F i (s, e)) (Icc 0 1)
        (S \ ⋃ k, F k '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))) := fun s hs => by
      refine ⟨hFS _ (hm hs), fun h => ?_⟩
      obtain ⟨k, p, hp, h1⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := hF.eq_of_apply_eq (i := k) (j := i)
        (hRb ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) (hRb (hm hs)) h1
      exact (abs_lt.2 hp.2).ne he
    exact exists_int_of_exp_eq isPreconnected_Icc
      (hφ.comp (hFc.comp (by fun_prop) hm) hD) (hχ.comp (by fun_prop) hm)
      (fun s hs => (hφf _ (hD hs)).symm.trans (hχf _ (hm hs))) (x₀ := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨m, hm⟩ := hside (-(1 / 2)) (by norm_num [abs_of_pos])
  obtain ⟨m', hm'⟩ := hside (1 / 2) (by norm_num [abs_of_pos])
  -- along the loop
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq (φ := θ) (ψ := fun u => χ (1 / 2, 2 * u - 1))
    (s := Icc (1 / 4) (3 / 4)) isPreconnected_Icc hθ.continuousOn (hχ.comp (by fun_prop)
      fun u hu => ⟨by norm_num, by constructor <;> linarith [hu.1, hu.2]⟩) (fun u hu => by
      rw [← hθf, hγ.apply_strip u hu]
      exact hχf _ ⟨by norm_num, by constructor <;> linarith [hu.1, hu.2]⟩)
    (x₀ := 1 / 2) (by norm_num)
  obtain ⟨l, hl⟩ := exists_int_of_exp_eq (φ := θ) (ψ := φ ∘ γ) (s := Icc (3 / 4) (5 / 4))
    isPreconnected_Icc hθ.continuousOn (hφ.comp hγ.contMDiff.continuous.continuousOn hγ.mem_disc)
    (fun u hu => (hθf u).symm.trans (hφf _ (hγ.mem_disc u hu))) (x₀ := 1) (by norm_num)
  have hmm : m * c = m' * c := by
    have h1 := hk (1 / 4) (by norm_num)
    have h2 := hk (3 / 4) (by norm_num)
    have h3 := hl (3 / 4) (by norm_num)
    have h4 := hl (1 / 4 + 1) (by norm_num)
    have h5 := hm (1 / 2) (by norm_num)
    have h6 := hm' (1 / 2) (by norm_num)
    rw [hθp, comp_apply, hγ.periodic, hγ.apply_strip _ (by norm_num)] at h4
    rw [comp_apply, hγ.apply_strip _ (by norm_num)] at h3
    norm_num at h1 h2 h3 h4 h5 h6
    linear_combination h1 - h2 + h3 - h4 - h5 + h6
  refine ⟨fun x => χ (invFunOn (F i) R x) + m * c, ?_, ?_, ?_⟩
  · exact (hχ.comp (Jordan.continuousOn_invFunOn hRc hFc ((hF.injOn i).mono hRb)) fun x hx =>
      invFunOn_mem hx).add continuousOn_const
  · rintro x hx
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, ← hχf _ (invFunOn_mem hx)]
    exact congrArg f (invFunOn_eq hx).symm
  · rintro _ ⟨p, hp, rfl⟩ hx
    have h1 : invFunOn (F i) R (F i p) = p := ((hF.injOn i).mono hRb).leftInvOn_invFunOn hp
    have h2 : |p.2| = 1 / 2 := (abs_le.2 hp.2).eq_of_not_lt fun h2 =>
      hx (mem_iUnion.2 ⟨i, p, ⟨hp.1, abs_lt.1 h2⟩, rfl⟩)
    show χ (invFunOn (F i) R (F i p)) + m * c = _
    rcases abs_choice p.2 with h3 | h3
    · have h4 := hm' p.1 hp.1
      rw [← h2, h3] at h4
      rw [h1, hmm]
      exact h4.symm
    · have h4 := hm p.1 hp.1
      rw [← h2, h3, neg_neg] at h4
      rw [h1]
      exact h4.symm

/-- **Logarithms on a page.**  A function without zeros on the closed page has a continuous
logarithm if it has one along the loops dual to the strips. -/
theorem hasLogOn_page [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} (hF : IsStripSystem π T δ F) {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) {γ : Fin d → ℝ → M}
    (hγ : ∀ i, IsPageLoop π L F i (γ i)) {f : M → ℂ}
    (hf : ContinuousOn f (L.carrier ∪ {q | π q = -1}))
    (h0 : ∀ x ∈ L.carrier ∪ {q | π q = -1}, f x ≠ 0)
    (hlog : ∀ i, ∃ θ : ℝ → ℂ, Continuous θ ∧ Periodic θ 1 ∧ ∀ u, f (γ i u) = Complex.exp (θ u)) :
    HasLogOn f (L.carrier ∪ {q | π q = -1}) := by
  classical
  set S := L.carrier ∪ {q | π q = -1} with hS
  let O : Fin d → Set M := fun k => F k '' (Icc 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2))
  let B : Fin d → Set M := fun k => F k '' (Icc 0 1 ×ˢ Icc (-(1 / 2)) (1 / 2))
  have hRb : Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))
  have hOB : ∀ k, O k ⊆ B k := fun k => image_mono (Set.prod_mono Subset.rfl Ioo_subset_Icc_self)
  -- a point of the page off the bands
  obtain ⟨w, hw, hwB⟩ : ∃ w, π w = -1 ∧ w ∉ L.carrier ∪ ⋃ k, B k := by
    rcases isEmpty_or_nonempty (Fin d) with h | ⟨⟨i⟩⟩
    · refine ⟨T ⟨0, hn⟩ (0, -1), by rw [hπ _ _ _ (by simp)]; simp, ?_⟩
      rintro (h1 | h1)
      · obtain ⟨k, s, hs⟩ := mem_iUnion.1 h1
        rw [← T.core] at hs
        simpa using (T.injective hs).2.1
      · exact h.elim (mem_iUnion.1 h1).choose
    · obtain ⟨h1, h2⟩ := hF.mem_page i (1 / 2, 3 / 4) (by norm_num)
      refine ⟨_, h1, fun h3 => h3.elim h2 fun h3 => ?_⟩
      obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 h3
      obtain ⟨-, rfl⟩ := hF.eq_of_apply_eq (i := k) (j := i) (hRb hp) (by norm_num) he
      norm_num at hp
  obtain ⟨G, hGc, hGi, hGK, -, -, -⟩ := exists_pageDisc o hn hsm hπ hF hQ (η := 1 / 2)
    (by constructor <;> norm_num) hw hwB
  have hGS : MapsTo G (closedBall 0 1) S := fun z hz => (hGK.le (mem_image_of_mem G hz)).1
  obtain ⟨φ, hφ, hφf⟩ : HasLogOn f (S \ ⋃ k, O k) := by
    rw [← show G '' closedBall 0 1 = S \ ⋃ k, O k from hGK]
    refine ((hasLogOn_of_isCompact_convex (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall _ _)
      (hf.comp hGc hGS) fun z hz => h0 _ (hGS hz)).comp (Jordan.continuousOn_invFunOn
        (isCompact_closedBall _ _) hGc hGi) fun x hx => invFunOn_mem hx).congr fun x hx =>
      congrArg f (invFunOn_eq hx).symm
  choose θ hθ hθp hθf using hlog
  choose ψ hψ hψf hψφ using fun i =>
    exists_log_band hF (hγ i) hf h0 (hθ i) (hθp i) (hθf i) hφ hφf
  -- the pieces fit together
  let Φ : M → ℂ := fun x => if h : ∃ k, x ∈ O k then ψ h.choose x else φ x
  have hΦD : ∀ x ∈ S \ ⋃ k, O k, Φ x = φ x := fun x hx => dif_neg fun h => hx.2 (mem_iUnion.2 h)
  have hΦB : ∀ i, ∀ x ∈ B i, Φ x = ψ i x := fun i x hx => by
    by_cases h : ∃ k, x ∈ O k
    · obtain ⟨p, hp, he⟩ := hx
      obtain ⟨q, hq, he'⟩ := hOB _ h.choose_spec
      have h1 := (hF.eq_of_apply_eq (hRb hq) (hRb hp) (he'.trans he.symm)).1
      exact (dif_pos h).trans (by rw [h1])
    · exact (dif_neg h).trans (hψφ i x hx fun h1 => h (mem_iUnion.1 h1)).symm
  have hcover : S ⊆ ⋃ k : Option (Fin d), k.elim (S \ ⋃ k, O k) B := fun x hx => by
    by_cases h : x ∈ ⋃ k, O k
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some k, hOB k hk⟩
    · exact mem_iUnion.2 ⟨none, hx, h⟩
  refine ⟨Φ, (LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _) ?_ ?_).mono hcover,
    fun x hx => ?_⟩
  · rintro (_ | k)
    · exact hGK ▸ ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hGc).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        ((hF.continuousOn k).mono hRb)).isClosed
  · rintro (_ | k)
    · exact hφ.congr hΦD
    · exact (hψ k).congr (hΦB k)
  · obtain ⟨_ | k, hk⟩ := mem_iUnion.1 (hcover hx)
    · rw [hΦD x hk, hφf x hk]
    · rw [hΦB k x hk, hψf k x hk]

end RefinedNotions.OpenBookClass
