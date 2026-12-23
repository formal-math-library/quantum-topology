import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube

/-!
# Systems of tubes in a three-manifold

Elementary properties of disjoint open tubes: their cores, shrinking them, carrying them by
injective local diffeomorphisms, and putting two disjoint systems together.

## Main results

* `Canon.IsTubeSystem.shrink`, `Canon.IsTubeSystem.comp`, `Canon.IsTubeSystem.append`
* `Canon.IsTubeSystem.exists_shrink_disjoint`: systems with disjoint cores can be shrunk to
  disjoint systems.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n m : ℕ}
  {τ : Fin n → ℝ × ℂ → M} {τ' : Fin m → ℝ × ℂ → M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The cores of carried tubes are the images of the cores. -/
theorem tubeCores_comp (f : M → N) (τ : Fin n → ℝ × ℂ → M) :
    tubeCores (fun i => f ∘ τ i) = f '' tubeCores τ := by
  simp only [tubeCores, image_iUnion, ← range_comp]
  rfl

namespace IsTubeSystem

/-- A tube is periodic under every integer. -/
theorem periodic_int (h : IsTubeSystem τ) (i : Fin n) (k : ℤ) (t : ℝ) (z : ℂ) :
    τ i (t + k, z) = τ i (t, z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, h.periodic, ih]
  | pred k ih =>
    rw [← ih, show t + ((-(k : ℤ) : ℤ) : ℝ) = t + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 by push_cast; ring,
      h.periodic]

/-- Points with the same parameters up to the period have the same image. -/
theorem congr_apply (h : IsTubeSystem τ) {i j : Fin n} {p q : ℝ × ℂ}
    (e : i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k) : τ i p = τ j q := by
  obtain ⟨rfl, hz, k, hk⟩ := e
  rw [show q = (p.1 + k, p.2) from Prod.ext hk hz.symm, h.periodic_int]

/-- A point of a tube is on the cores just when its disc coordinate vanishes. -/
theorem mem_tubeCores_iff (h : IsTubeSystem τ) {i : Fin n} {p : ℝ × ℂ} :
    τ i p ∈ tubeCores τ ↔ p.2 = 0 := by
  refine ⟨fun hm => ?_, fun hp => mem_iUnion.2 ⟨i, p.1, congrArg (τ i) (Prod.ext rfl hp.symm)⟩⟩
  obtain ⟨j, t, e⟩ := mem_iUnion.1 hm
  exact (h.eq_imp j i _ _ e).2.1.symm

/-- A compact set of parameters meets each period. -/
theorem image_Icc_prod (h : IsTubeSystem τ) (i : Fin n) (S : Set ℂ) :
    τ i '' (Icc 0 1 ×ˢ S) = τ i '' (univ ×ˢ S) := by
  refine (image_mono (prod_mono (subset_univ _) Subset.rfl)).antisymm ?_
  rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
  refine ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp⟩, ?_⟩
  exact h.congr_apply ⟨rfl, rfl, ⌊p.1⌋, (Int.fract_add_floor _).symm⟩

/-- Over a compact set of disc coordinates a tube is compact. -/
theorem isCompact_image (h : IsTubeSystem τ) (i : Fin n) {S : Set ℂ} (hS : IsCompact S) :
    IsCompact (τ i '' (univ ×ˢ S)) :=
  h.image_Icc_prod i S ▸
    (isCompact_Icc.prod hS).image (h.isLocalDiffeomorph i).contMDiff.continuous

/-- The cores are compact. -/
theorem isCompact_tubeCores (h : IsTubeSystem τ) : IsCompact (tubeCores τ) := by
  refine isCompact_iUnion fun i => ?_
  convert h.isCompact_image i (isCompact_singleton (x := (0 : ℂ))) using 1
  ext x
  simp

/-- The complement of the cores is open in a Hausdorff manifold. -/
theorem isOpen_compl_tubeCores [T2Space M] (h : IsTubeSystem τ) : IsOpen (tubeCores τ)ᶜ :=
  h.isCompact_tubeCores.isClosed.isOpen_compl

/-- Squeezed tubes are tubes. -/
theorem shrink (h : IsTubeSystem τ) {δ : ℝ} (hδ : 0 < δ) :
    IsTubeSystem fun i p => τ i (p.1, squeeze δ p.2) where
  isLocalDiffeomorph i p :=
    (isLocalDiffeomorphAt_squeeze hδ p).comp _ _ (h.isLocalDiffeomorph i _)
  periodic i t z := h.periodic i t _
  eq_imp i j p q e := by
    obtain ⟨hij, hz, hk⟩ := h.eq_imp i j _ _ e
    exact ⟨hij, squeeze_injective hz, hk⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Squeezing keeps the cores. -/
theorem _root_.Canon.tubeCores_squeeze (δ : ℝ) :
    tubeCores (fun i (p : ℝ × ℂ) => τ i (p.1, squeeze δ p.2)) = tubeCores τ := by
  simp [tubeCores, squeeze_zero]

/-- An injective local diffeomorphism of a set containing the tubes carries them to tubes. -/
theorem comp (h : IsTubeSystem τ) {f : M → N} {U : Set M} (hU : ∀ i p, τ i p ∈ U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hinj : InjOn f U) :
    IsTubeSystem fun i => f ∘ τ i where
  isLocalDiffeomorph i p := (h.isLocalDiffeomorph i p).comp _ _ (hf _ (hU i p))
  periodic i t z := congrArg f (h.periodic i t z)
  eq_imp i j p q e := h.eq_imp i j p q (hinj (hU i p) (hU j q) e)

/-- Two disjoint systems make one. -/
theorem append (h : IsTubeSystem τ) (h' : IsTubeSystem τ')
    (hd : ∀ i j, Disjoint (range (τ i)) (range (τ' j))) : IsTubeSystem (Fin.append τ τ') where
  isLocalDiffeomorph := Fin.addCases
    (fun i => by rw [Fin.append_left]; exact h.isLocalDiffeomorph i)
    (fun j => by rw [Fin.append_right]; exact h'.isLocalDiffeomorph j)
  periodic := Fin.addCases
    (fun i => by rw [Fin.append_left]; exact h.periodic i)
    (fun j => by rw [Fin.append_right]; exact h'.periodic j)
  eq_imp := by
    intro a b p q
    induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right] <;> intro e
    · exact ⟨congrArg _ (h.eq_imp _ _ p q e).1, (h.eq_imp _ _ p q e).2⟩
    · exact absurd ⟨q, e.symm⟩ (disjoint_left.1 (hd _ _) ⟨p, rfl⟩)
    · exact absurd ⟨p, e⟩ (disjoint_left.1 (hd _ _) ⟨q, rfl⟩)
    · exact ⟨congrArg _ (h'.eq_imp _ _ p q e).1, (h'.eq_imp _ _ p q e).2⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The cores of two systems put together. -/
theorem _root_.Canon.tubeCores_append :
    tubeCores (Fin.append τ τ') = tubeCores τ ∪ tubeCores τ' := by
  ext x
  simp only [tubeCores, mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    induction a using Fin.addCases with
    | left i => exact .inl ⟨i, by simpa only [Fin.append_left] using ha⟩
    | right j => exact .inr ⟨j, by simpa only [Fin.append_right] using ha⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd m i, by simpa only [Fin.append_left] using hi⟩
    · exact ⟨Fin.natAdd n j, by simpa only [Fin.append_right] using hj⟩

/-- An open set containing the cores contains a shrunk system. -/
theorem exists_shrink_subset (h : IsTubeSystem τ) {U : Set M} (hU : IsOpen U)
    (hc : tubeCores τ ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (p : ℝ × ℂ), τ i (p.1, squeeze δ p.2) ∈ U := by
  have key : ∀ i, ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ < δ → τ i (t, z) ∈ U := by
    intro i
    obtain ⟨V, W, -, hW, hV0, hW0, hVW⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℂ)))
      (hU.preimage (h.isLocalDiffeomorph i).contMDiff.continuous)
      (fun p ⟨_, hp⟩ => hc (h.mem_tubeCores_iff.2 hp))
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hW 0 (singleton_subset_iff.1 hW0)
    exact ⟨δ, hδ, fun t ht z hz => hVW ⟨hV0 ht, hball (by simpa using hz)⟩⟩
  choose δ hδ0 hδ using key
  obtain ⟨d, hd, hle⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ δ i := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ δ i := eventually_all.2 fun i =>
      (eventually_le_nhds (hδ0 i)).filter_mono nhdsWithin_le_nhds
    obtain ⟨d, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h2, h1⟩
  refine ⟨d, hd, fun i p => ?_⟩
  rw [← h.congr_apply (i := i) (j := i) (p := (Int.fract p.1, squeeze d p.2))
    (q := (p.1, squeeze d p.2)) ⟨rfl, rfl, ⌊p.1⌋, (Int.fract_add_floor p.1).symm⟩]
  exact hδ i _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _
    ((norm_squeeze_lt hd _).trans_le (hle i))

/-- Systems with disjoint cores shrink to disjoint systems. -/
theorem exists_shrink_disjoint [T2Space M] (h : IsTubeSystem τ) (h' : IsTubeSystem τ')
    (hd : Disjoint (tubeCores τ) (tubeCores τ')) :
    ∃ δ δ' : ℝ, 0 < δ ∧ 0 < δ' ∧ ∀ i j (p q : ℝ × ℂ),
      τ i (p.1, squeeze δ p.2) ≠ τ' j (q.1, squeeze δ' q.2) := by
  obtain ⟨U, V, hU, hV, hcU, hcV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact h.isCompact_tubeCores h'.isCompact_tubeCores hd
  obtain ⟨δ, hδ, hin⟩ := h.exists_shrink_subset hU hcU
  obtain ⟨δ', hδ', hin'⟩ := h'.exists_shrink_subset hV hcV
  exact ⟨δ, δ', hδ, hδ', fun i j p q e => disjoint_left.1 hUV (hin i p) (e ▸ hin' j q)⟩

end IsTubeSystem

end Canon
