import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Mathlib.Topology.UrysohnsLemma

/-!
# Pushing compact maps off the boundary

A map from a compact space to a manifold with boundary can be changed away from a closed set that
it sends to the interior so that all its values are interior points, inside any open set that
holds its range: finitely many charts are used in turn, and in each the first coordinate is raised
by a small bump.

## Main results

* `Canon.exists_map_manifoldInterior`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] {K : Type*} [TopologicalSpace K]

/-- The point raised by `t` along the first coordinate of the half-space, not at all for negative
`t`. -/
def raiseHalfSpace (p : EuclideanHalfSpace n) (t : ℝ) : EuclideanHalfSpace n :=
  ⟨p.val + max t 0 • EuclideanSpace.single 0 1, by simpa using add_nonneg p.2 (le_max_right t 0)⟩

theorem raiseHalfSpace_zero (p : EuclideanHalfSpace n) : raiseHalfSpace p 0 = p := by
  simp [raiseHalfSpace]

theorem continuous_raiseHalfSpace :
    Continuous fun q : EuclideanHalfSpace n × ℝ ↦ raiseHalfSpace q.1 q.2 :=
  Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).add
    ((continuous_snd.max continuous_const).smul continuous_const)) _

theorem raiseHalfSpace_pos (p : EuclideanHalfSpace n) {t : ℝ} (ht : 0 < t) :
    0 < (raiseHalfSpace p t).val 0 := by
  simpa [raiseHalfSpace, max_eq_left ht.le] using add_pos_of_nonneg_of_pos p.2 ht

/-- One step of the push: the map is raised in one chart, on a closed set, by a multiple of a
bump so small that it keeps the given finitely many open conditions. -/
theorem exists_map_raised [CompactSpace K] (g : C(K, M))
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace n)) {D : Set K} (hD : IsClosed D)
    (hDe : MapsTo g D e.source) (φ : C(K, ℝ)) (hφ : EqOn φ 0 (interior D)ᶜ)
    {ι : Type*} [Finite ι] (E : ι → Set K) (U : ι → Set M)
    (hE : ∀ i, IsClosed (E i)) (hU : ∀ i, IsOpen (U i)) (hEU : ∀ i, MapsTo g (E i) (U i)) :
    ∃ g' : C(K, M), (∀ i, MapsTo g' (E i) (U i)) ∧ (∀ k, φ k = 0 → g' k = g k) ∧
      ∀ k, 0 < φ k → g' k ∈ manifoldInterior n M := by
  classical
  let R : ℝ × K → EuclideanHalfSpace n := fun q ↦ raiseHalfSpace (e (g q.2)) (q.1 * φ q.2)
  have hR0 : ∀ k, R (0, k) = e (g k) := fun k ↦ by simp [R, raiseHalfSpace_zero]
  have hR : ∀ k ∈ D, ContinuousAt R (0, k) := fun k hk ↦ by
    have h : ContinuousAt (fun q : ℝ × K ↦ e (g q.2)) (0, k) :=
      ContinuousAt.comp (g := fun x ↦ e x) (e.continuousAt (hDe hk))
        (g.continuous.comp continuous_snd).continuousAt
    exact continuous_raiseHalfSpace.continuousAt.comp
      (h.prodMk (continuous_fst.mul (φ.continuous.comp continuous_snd)).continuousAt)
  have hG : ∀ k ∈ D, ContinuousAt (fun q ↦ e.symm (R q)) (0, k) := fun k hk ↦ by
    refine ContinuousAt.comp (g := fun x ↦ e.symm x) ?_ (hR k hk)
    rw [hR0]
    exact e.continuousAt_symm (e.map_source (hDe hk))
  have h₁ : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ D, R (s, k) ∈ e.target := by
    refine hD.isCompact.eventually_forall_of_forall_eventually fun k hk ↦ ?_
    refine (hR k hk).eventually_mem (e.open_target.mem_nhds ?_)
    rw [hR0]
    exact e.map_source (hDe hk)
  have h₂ : ∀ i, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k ∈ D ∩ E i, e.symm (R (s, k)) ∈ U i := fun i ↦ by
    refine (hD.inter (hE i)).isCompact.eventually_forall_of_forall_eventually fun k hk ↦ ?_
    refine (hG k hk.1).eventually_mem ((hU i).mem_nhds ?_)
    rw [hR0, e.left_inv (hDe hk.1)]
    exact hEU i hk.2
  obtain ⟨s, ⟨hs₁, hs₂⟩, hs⟩ := (((h₁.and (eventually_all.2 h₂)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hφD : ∀ k, 0 < φ k → k ∈ D := fun k hk ↦ by
    by_contra hkD
    exact hk.ne' (hφ fun hi ↦ hkD (interior_subset hi))
  have hflat : ∀ k ∈ D, φ k = 0 → e.symm (R (s, k)) = g k := fun k hk h0 ↦ by
    simp [R, h0, raiseHalfSpace_zero, e.left_inv (hDe hk)]
  let f : K → M := fun k ↦ if k ∈ D then e.symm (R (s, k)) else g k
  have hf : Continuous f := by
    refine continuous_if (fun k hk ↦ ?_) ?_ g.continuous.continuousOn
    · exact hflat k (hD.frontier_subset hk) (hφ fun hi ↦ hk.2 hi)
    · rw [show closure {k | k ∈ D} = D from hD.closure_eq]
      have hRs : ContinuousOn (fun k ↦ R (s, k)) D :=
        continuous_raiseHalfSpace.comp_continuousOn
          ((e.continuousOn.comp g.continuous.continuousOn hDe).prodMk
            (continuous_const.mul φ.continuous).continuousOn)
      exact e.continuousOn_symm.comp hRs hs₁
  refine ⟨⟨f, hf⟩, fun i k hk ↦ ?_, fun k h0 ↦ ?_, fun k hk ↦ ?_⟩
  · by_cases hkD : k ∈ D
    · simpa [f, hkD] using hs₂ i k ⟨hkD, hk⟩
    · simpa [f, hkD] using hEU i hk
  · by_cases hkD : k ∈ D
    · simpa [f, hkD] using hflat k hkD h0
    · simp [f, hkD]
  · have hkD := hφD k hk
    have ht := hs₁ k hkD
    show f k ∈ _
    rw [show f k = e.symm (R (s, k)) from if_pos hkD,
      OpenPartialHomeomorph.mem_manifoldInterior_iff e (e.map_target ht), e.right_inv ht]
    exact mem_manifoldInterior_of_pos (raiseHalfSpace_pos _ (mul_pos hs hk))

/-- A map of a compact space into a manifold with boundary agrees on a closed set sent to the
interior with a map into the interior, which keeps to any open set holding the range. -/
theorem exists_map_manifoldInterior [CompactSpace K] [T2Space K]
    (hM : IsTopologicalManifoldWithBoundary n M) (g : C(K, M)) {L : Set K} (hL : IsClosed L)
    (hLg : MapsTo g L (manifoldInterior n M)) {V : Set M} (hV : IsOpen V) (hgV : ∀ k, g k ∈ V) :
    ∃ g' : C(K, M), EqOn g' g L ∧ ∀ k, g' k ∈ manifoldInterior n M ∩ V := by
  classical
  let B := g ⁻¹' manifoldBoundary n M
  have hB : IsCompact B := (isClosed_manifoldBoundary.preimage g.continuous).isCompact
  choose e he using hM.exists_chart
  have h₀ : ∀ k ∈ B, ∃ D : Set K, IsCompact D ∧ k ∈ interior D ∧
      D ⊆ g ⁻¹' (e (g k)).source ∩ Lᶜ := fun k hk ↦ by
    obtain ⟨D, hD, hkD, hsub⟩ := exists_compact_subset
      (((e (g k)).open_source.preimage g.continuous).inter hL.isOpen_compl)
      (show k ∈ g ⁻¹' (e (g k)).source ∩ Lᶜ from ⟨he _, fun hkL ↦ hk (hLg hkL)⟩)
    exact ⟨D, hD, hkD, hsub⟩
  choose D hD hkD hDsub using h₀
  have h₁ : ∀ k (hk : k ∈ B), ∃ C : Set K, IsCompact C ∧ k ∈ interior C ∧
      C ⊆ interior (D k hk) := fun k hk ↦ exists_compact_subset isOpen_interior (hkD k hk)
  choose C hC hkC hCD using h₁
  obtain ⟨T, hT⟩ := hB.elim_finite_subcover (fun k : B ↦ interior (C k k.2))
    (fun _ ↦ isOpen_interior) fun k hk ↦ mem_iUnion.2 ⟨⟨k, hk⟩, hkC k hk⟩
  suffices ∀ t : Finset B, t ⊆ T → ∃ g' : C(K, M), EqOn g' g L ∧ (∀ k, g' k ∈ V) ∧
      (∀ i ∈ T, MapsTo g' (D i.1 i.2) (e (g i.1)).source) ∧
      ∀ k, g' k ∈ manifoldBoundary n M → k ∈ B ∧ ∀ i ∈ t, k ∉ C i.1 i.2 by
    obtain ⟨g', hL', hV', -, hbd⟩ := this T subset_rfl
    refine ⟨g', hL', fun k ↦ ⟨not_not.1 fun hk ↦ ?_, hV' k⟩⟩
    obtain ⟨hkB, hnot⟩ := hbd k hk
    obtain ⟨i, hi, hki⟩ := mem_iUnion₂.1 (hT hkB)
    exact hnot i hi (interior_subset hki)
  intro t
  induction t using Finset.induction with
  | empty =>
    exact fun _ ↦ ⟨g, fun k _ ↦ rfl, hgV, fun i _ k hk ↦ (hDsub i.1 i.2 hk).1,
      fun k hk ↦ ⟨hk, by simp⟩⟩
  | insert j t hj ih =>
    intro ht
    obtain ⟨g', hL', hV', hsrc, hbd⟩ := ih ((Finset.subset_insert j t).trans ht)
    have hjT := ht (Finset.mem_insert_self j t)
    obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed
      (s := (interior (D j.1 j.2))ᶜ) isOpen_interior.isClosed_compl (hC j.1 j.2).isClosed
      (disjoint_compl_left.mono_right (hCD j.1 j.2))
    obtain ⟨g'', hkeep, hflat, hint⟩ := exists_map_raised g' (e (g j.1)) (hD j.1 j.2).isClosed
      (hsrc j hjT) φ hφ0
      (fun o : Option T ↦ o.elim univ fun i ↦ D i.1.1 i.1.2)
      (fun o : Option T ↦ o.elim V fun i ↦ (e (g i.1.1)).source)
      (by rintro (_ | i); exacts [isClosed_univ, (hD _ _).isClosed])
      (by rintro (_ | i); exacts [hV, (e _).open_source])
      (by rintro (_ | i); exacts [fun k _ ↦ hV' k, hsrc i.1 i.2])
    refine ⟨g'', fun k hk ↦ (hflat k ?_).trans (hL' hk), fun k ↦ hkeep none (mem_univ k),
      fun i hi ↦ hkeep (some ⟨i, hi⟩), fun k hk ↦ ?_⟩
    · exact hφ0 fun hkD ↦ (hDsub j.1 j.2 (interior_subset hkD)).2 hk
    · have h0 : φ k = 0 := le_antisymm (not_lt.1 fun h ↦ hk (hint k h)) (hφI k).1
      rw [hflat k h0] at hk
      obtain ⟨hkB, hnot⟩ := hbd k hk
      refine ⟨hkB, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact fun hkC ↦ one_ne_zero ((hφ1 hkC).symm.trans h0)
      · exact hnot i hi

end Canon
