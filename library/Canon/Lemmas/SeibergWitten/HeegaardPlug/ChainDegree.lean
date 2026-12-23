/-
The degrees of the ends of a chain of discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClearPairs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscLevel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelChain


/-!
# Degrees along a chain of discs

The paths of a sequence that follows a chain of holomorphic discs from the generator `q 0` to `q m`
lead to lower degrees: the difference is at least the sum of the indices of the discs, and `2` more
for each whole page beside a disc.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_sum_le`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

open PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [CompactSpace S] [RiemannSurface S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : Set S} {P : PathSequence o} {A' : ℕ → Set M}
  {D ε : ℝ}

omit [T2Space M] [CompactSpace M] [CompactSpace S] [RiemannSurface S] [Nonempty S] in
/-- Near a generator the spinors have no zeros off the discs about its points. -/
theorem IsPlugSequence.eventually_isClear_of_isNearLabel (h : IsPlugSequence F A' D P)
    (hε : (F 0).IsFine ε) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    (hA : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint A (chartDisc p ε)) :
    ∀ᶠ n in atTop, ∀ (x : SymmetricProductSpace S g) (k : ℕ) (t : ℝ),
      x ∈ (torus fun j => range (a j)) ∩ torus (fun j => range (b j)) →
        IsNearLabel P (F 0) ε x k n t → (F n).IsClear P.direction A (P.path n t) := by
  filter_upwards [h.eventually_isSmoothFamily] with n h2 x k t hx hn
  exact ((h.isThinning.isNearLabel_iff n).2 hn).isClear h2 (h.field_eq n)
    ((h.isThinning.isFine_iff n).2 hε) hA1 hA hx

/-- **Degrees along a chain of discs.** The numbers `E n r q z` are the degrees of the pairs `z`
when these are near the generator `q`: they agree with the degrees of the references `Ref`, up to a
function of the phases. If there are paths between references that follow the discs between the
generators in `Q`, and their degrees drop by the indices of the discs, the degrees drop along all
paths that follow such discs. -/
theorem exists_forall_sum_le (hD : IsPlugDiagram a b c T) (hF : IsThinning F)
    (hε : (F 0).IsFine ε) {d : M → Fin 3 → ℝ} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
    (hd1 : ∀ y, d y ⬝ᵥ d y = 1) (hA : IsClosed A) (hA1 : Disjoint A (c.symm '' closedBall 0 1))
    (hA2 : ∀ p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b, Disjoint A (chartDisc p ε))
    {Ref : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ → Prop}
    {E : ℕ → ℝ → SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ}
    {e : ℕ → ℝ → LogClasses A → ℤ}
    (hE : ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ q z w, (F n).IsClear d A z → (F n).IsClear d A w →
      (∀ δ, Ref n r q w δ → E n r q z = δ + e n r ((F n).phaseClass d A z w)) ∧
        ((F n).phaseClass d A z w = 1 → E n r q z = E n r q w))
    {Q : Set (SymmetricProductSpace S g)}
    (hQ : Q ⊆ (torus fun j => range (a j)) ∩ torus fun j => range (b j))
    (hpage : ∀ x ∈ Q, ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) < T → ∀ᶠ n in atTop, ∀ᶠ r in atTop, ∀ z,
      (F n).IsClear d A z → 2 ≤ E n r (x, k) z - E n r (x, k + 1) z)
    (hstart : ∀ y ∈ Q, ∀ x ∈ Q, ∀ u
      (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u)
      (μ : ℤ) (n l : ℕ), IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j)) (fun j => range (b j)) y x u
          μ →
        HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
          (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) n →
        ((l + n : ℕ) : ℝ) < T → u ∈ closure {v | HasStart F d A Ref (y, l) (x, l + n) μ v}) :
    ∃ R : ℕ → ℝ, ∀ (φ : ℕ → ℕ) (P : PathSequence o) (A' : ℕ → Set M) (D : ℝ), StrictMono φ →
      P.direction = d → (∀ n, R (φ n) ≤ P.strength n) → IsPlugSequence (fun n => F (φ n)) A' D P →
        ∀ (m : ℕ) s q N u (hc : IsLevelChain P (F 0) ε (m := m) s q N u), (∀ j, (q j).1 ∈ Q) →
          ((q (Fin.last m)).2 : ℝ) < T → ∀ (f : ℕ → ℤ),
            (∀ n, ∀ᶠ t in atBot, ∀ᶠ t' in atTop, f n = E (φ n) (P.strength n) (q 0) (P.path n t) -
              E (φ n) (P.strength n) (q (Fin.last m)) (P.path n t')) →
            ∀ μ ν : Fin m → ℤ,
              (∀ j, HasMaslovIndex SymmetricProductSpace.mk (fun j => range (a j))
                (fun j => range (b j)) (q j.castSucc).1 (q j.succ).1 (u j) (μ j)) →
              (∀ j, HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (a j))
                (fun j => range (b j)) (c.symm 0) (Quot.mk _ ⟨u j, (hc.isLevel j).isWhitneyDisk⟩)
                  (ν j)) →
              ∀ᶠ i in atTop, ∑ j, (μ j + 2 * ((q j.succ).2 - (q j.castSucc).2 - ν j)) ≤ f i ∧
                (m = 0 → f i = 0) := by
  have hA0 : c.symm 0 ∉ A := fun h => disjoint_left.1 hA1 h ⟨0, by simp, rfl⟩
  obtain ⟨R₁, hR₁⟩ := exists_forall_le_sub hD hF hd hd1 hA hA1 (disjoint_left.2 fun p hp hp' =>
    disjoint_left.1 (hA2 p hp') hp ⟨chartAt ℂ p p, mem_ball_self hε.pos,
      (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩) (A := A) (Ref := Ref) (E := E) (e := e) (by
    filter_upwards [hE] with n hn
    filter_upwards [hn] with r hr q w δ hq hw z hz using (hr q z w hz hw).1 δ hq)
  have := ((finite_generators hD.isCurveFamily_lower hD.isCurveFamily_upper hD.crosses).subset
    hQ).to_subtype
  obtain ⟨R₂, hR₂⟩ := exists_forall_eventually fun p : Q × {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} =>
    hpage p.1 p.1.2 p.2 p.2.2
  obtain ⟨R₃, hR₃⟩ := exists_forall_eventually fun _ : Unit => hE
  refine ⟨fun n => max (max (R₁ n) (R₂ n)) (max (R₃ n) 1), fun φ P A' D' hφ hPd hPR hP m s q N u hc
    hqQ hqT f hf μ ν hμ hν => ?_⟩
  have hPR₁ (n : ℕ) := max_le_iff.1 ((le_max_left _ _).trans (hPR n))
  have hPR₂ (n : ℕ) := max_le_iff.1 ((le_max_right _ _).trans (hPR n))
  -- the generators
  have hq (j) := hQ (hqQ j)
  choose ν' hν' hνq _ using fun j => (hc.isLevel j).exists_multiplicity
  replace hqT (j) : ((q j).2 : ℝ) < T := Fin.reverseInduction hqT (fun i hi =>
    (Nat.cast_le.2 ((Nat.le_add_right _ (ν' i)).trans (hνq i))).trans_lt hi) j
  obtain ⟨k, hk, hkn⟩ : ∃ k : Fin m → ℕ, (∀ j, k j ≤ (q j.succ).2 ∧ u j ∈ closure
      {v | HasStart F d A Ref (q j.castSucc) ((q j.succ).1, k j) (μ j) v}) ∧
        ∀ j, ν j = k j - (q j.castSucc).2 := by
    refine ⟨fun j => (q j.castSucc).2 + ν' j, fun j => ⟨hνq j, hstart _ (hqQ _) _ (hqQ _) _ _ _ _ _
      (hc.isLevel j).isHolomorphicDisk (hμ j) (hν' j) ((Nat.cast_le.2 (hνq j)).trans_lt (hqT _))⟩,
      fun j => ?_⟩
    have hz {a : Fin g → Circle → S} (ha : ∀ j, Disjoint (range (a j)) (c.symm '' closedBall 0 2))
        (j : Fin g) : c.symm 0 ∉ range (a j) := fun h => disjoint_left.1 (ha j) h ⟨0, by simp, rfl⟩
    rw [DiagramClasses.hasClassMultiplicity_unique (hz hD.disjoint_lower) (hz hD.disjoint_upper)
      (hν j) (hν' j)]
    push_cast
    ring
  obtain ⟨ρ, hρ⟩ := hc.exists_isNearLabel
  -- between the discs nothing changes
  let J (n : ℕ) (j : Fin (m + 1)) : Set ℝ := {t | (∀ i : Fin m, i.castSucc < j → s n i + ρ < t) ∧
    ∀ i : Fin m, j ≤ i.castSucc → t + ρ < s n i}
  have h1 : ∀ᶠ n in atTop, ∀ j, ∀ t ∈ J n j, (F (φ n)).IsClear d A (P.path n t) := by
    filter_upwards [hρ, hP.eventually_isClear_of_isNearLabel ((hF.isFine_iff _).2 hε) hA1 hA2]
      with n h1 h2 j t ht
    exact hPd ▸ h2 _ _ t (hq j) ((hF.isNearLabel_iff _).2 (h1 j t ht.1 ht.2))
  have hφ' := hφ.tendsto_atTop
  have h2 : ∀ᶠ n in atTop, ∀ j, ∃ e, ∀ t ∈ J n j,
      E (φ n) (P.strength n) (q j) (P.path n t) = e := by
    filter_upwards [h1, hφ'.eventually (hR₃ ()), hφ'.eventually (hF.eventually_isThin hD.lt),
      hP.eventually_isSmoothFamily] with n h1 h2 h3 h4 j
    obtain h5 | ⟨t₀, ht₀⟩ := (J n j).eq_empty_or_nonempty
    · exact ⟨0, fun t ht => absurd ht (h5 ▸ notMem_empty t)⟩
    have hJ : (J n j).OrdConnected := ⟨fun t ht t' ht' x hx =>
      ⟨fun i hi => (ht.1 i hi).trans_le hx.1, fun i hi => by linarith [ht'.2 i hi, hx.2]⟩⟩
    refine ⟨_, fun t ht => (h2 _ (hPR₂ n).1 (q j) _ _ (h1 j t ht) (h1 j t₀ ht₀)).2 ?_⟩
    exact phaseClass_eq_one h3 hA0 hd1 hd.continuous hA.isCompact h4.2.continuous
      fun t' ht' => h1 j t' (hJ.uIcc_subset ht₀ ht ht')
  -- the discs
  have h3 (i : Fin m) : ∃ m₀ : ℕ, ρ < m₀ ∧ ∀ᶠ n in atTop, μ i ≤
      E (φ n) (P.strength n) (q i.castSucc) (P.path n (s n i - m₀)) -
        E (φ n) (P.strength n) ((q i.succ).1, k i) (P.path n (s n i + m₀)) := by
    obtain ⟨B, B', hL, -⟩ := hc.exists_hasLimit i
    obtain ⟨m₀, hm⟩ := hR₁ φ (P.shift fun n => s n i) A' D' hφ hPd (fun n => (hPR₁ n).1)
      (hP.shift (fun n => by linarith [(hPR₂ n).2]) _) (q i.castSucc) ((q i.succ).1, k i) (μ i)
      (u i) (N i) B B' _ _ hL (hc.isLevel i) (hk i).2
    refine ⟨max m₀ (⌈ρ⌉₊ + 1), ?_, (hm (max m₀ (⌈ρ⌉₊ + 1)) (le_max_left _ _)).mono
      fun n hn => ?_⟩
    · push_cast
      exact lt_max_of_lt_right (by linarith [Nat.le_ceil ρ])
    · rw [sub_eq_neg_add (s n i), add_comm (s n i)]
      exact hn.2.2
  choose M hMρ hM using h3
  have h4 : ∀ᶠ n in atTop, ∀ i, s n i - M i ∈ J n i.castSucc ∧ s n i + M i ∈ J n i.succ := by
    have h4 : ∀ᶠ n in atTop, ∀ i j, i < j → ρ + M i + M j < s n j - s n i :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i < j
        · exact ((hc.tendsto_sub i j hij).eventually_gt_atTop _).mono fun n hn _ => hn
        · exact .of_forall fun n h => absurd h hij
    have hM0 (i) : (0 : ℝ) ≤ M i := (M i).cast_nonneg
    filter_upwards [h4] with n h4 i
    refine ⟨⟨fun j hj => ?_, fun j hj => ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
    · linarith [h4 j i (Fin.castSucc_lt_castSucc_iff.1 hj), hM0 j]
    · obtain rfl | hij := (Fin.castSucc_le_castSucc_iff.1 hj).eq_or_lt
      · linarith [hMρ i]
      · linarith [h4 i j hij, hM0 i, hM0 j]
    · obtain rfl | hij := (Fin.castSucc_lt_succ_iff.1 hj).eq_or_lt
      · linarith [hMρ j]
      · linarith [h4 j i hij, hM0 i, hM0 j]
    · linarith [h4 i j (Fin.succ_le_castSucc_iff.1 hj), hM0 j]
  -- the pages
  have h5 : ∀ᶠ n in atTop, ∀ i, ∀ z, (F (φ n)).IsClear d A z → 2 * ((q i.succ).2 - k i : ℤ) ≤
      E (φ n) (P.strength n) ((q i.succ).1, k i) z - E (φ n) (P.strength n) (q i.succ) z := by
    refine eventually_all.2 fun i => ?_
    have h5 : ∀ᶠ n in atTop, ∀ l < (q i.succ).2, ∀ z, (F (φ n)).IsClear d A z → 2 ≤
        E (φ n) (P.strength n) ((q i.succ).1, l) z -
          E (φ n) (P.strength n) ((q i.succ).1, l + 1) z :=
      (eventually_all_finite (finite_lt_nat _)).2 fun l hl =>
        (hφ'.eventually (hR₂ (⟨_, hqQ i.succ⟩, ⟨l, (Nat.cast_le.2 hl).trans_lt (hqT _)⟩))).mono
          fun n hn => hn _ (hPR₁ n).2
    filter_upwards [h5] with n hn z hz
    have key (l) (hl : k i ≤ l) : l ≤ (q i.succ).2 → 2 * (l - k i : ℤ) ≤
        E (φ n) (P.strength n) ((q i.succ).1, k i) z -
          E (φ n) (P.strength n) ((q i.succ).1, l) z := by
      induction l, hl using Nat.le_induction with
      | base => simp
      | succ l hl ih =>
        intro h
        have h6 := ih (by omega)
        have h7 := hn l h z hz
        push_cast
        linarith
    exact key _ (hk i).1 le_rfl
  filter_upwards [h1, h2, eventually_all.2 hM, h4, h5] with n h1 h2 h3 h4 h5
  choose e' he' using h2
  have h6 (i : Fin m) : μ i + 2 * ((q i.succ).2 - (q i.castSucc).2 - ν i) ≤
      e' i.castSucc - e' i.succ := by
    have h6 := h3 i
    have h7 := h5 i _ (h1 _ _ (h4 i).2)
    rw [he' _ _ (h4 i).1] at h6
    rw [he' _ _ (h4 i).2] at h7
    linarith [hkn i]
  have h7 : f n = e' 0 - e' (Fin.last m) := by
    obtain ⟨t, h7, ht⟩ := ((hf n).and (eventually_all.2 fun i : Fin m =>
      eventually_lt_atBot (s n i - ρ))).exists
    obtain ⟨t', h7, ht'⟩ := (h7.and (eventually_all.2 fun i : Fin m =>
      eventually_gt_atTop (s n i + ρ))).exists
    rw [h7, he' 0 t ⟨fun i hi => absurd hi (Fin.not_lt_zero _), fun i _ => by linarith [ht i]⟩,
      he' _ t' ⟨fun i _ => ht' i, fun i hi => absurd hi (Fin.castSucc_lt_last i).not_ge⟩]
  refine ⟨(Finset.sum_le_sum fun i _ => h6 i).trans_eq ?_, ?_⟩
  · have h8 := (Fin.sum_univ_succ e').symm.trans (Fin.sum_univ_castSucc e')
    rw [Finset.sum_sub_distrib]
    linarith
  · rintro rfl
    simp [h7]

end SeibergWitten.HeegaardPlug
