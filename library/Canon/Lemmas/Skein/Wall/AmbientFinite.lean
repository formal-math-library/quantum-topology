/-
Finitely many interior diffeotopies with disjoint supports.
-/
import Canon.Lemmas.Skein.Wall.AmbientBridge

/-!
# Finitely many interior diffeotopies with disjoint supports

Ambient moves of a tangle are often made near finitely many points, one after the other, each in
its own neighbourhood.  This file composes finitely many interior diffeotopies
(`Skein.IsInteriorDiffeotopy`) whose supports are pairwise disjoint into one, and records what
the composite inherits: it is each of the given diffeotopies on its support, the identity
elsewhere, and it keeps every property of points which all the given diffeotopies keep.

## Main results

* `Skein.isInteriorDiffeotopy_id`: the constant family of the identity.
* `Skein.IsInteriorDiffeotopy.apply_mem_of_mem`: an interior diffeotopy which is the identity
  outside a set maps this set into itself.
* `Skein.exists_isInteriorDiffeotopy_of_pairwise_disjoint`: the composite of finitely many
  interior diffeotopies with pairwise disjoint supports.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M]

/-- The constant family of the identity map is an interior diffeotopy. -/
theorem isInteriorDiffeotopy_id : IsInteriorDiffeotopy J fun (_ : ℝ) (x : M) => x := by
  refine ⟨contMDiff_snd, rfl, fun _ _ => injective_id, fun _ _ x => ?_,
    fun _ _ x hx => absurd rfl hx⟩
  have h : mfderiv J J (fun x : M => x) x = ContinuousLinearMap.id ℝ (TangentSpace J x) :=
    mfderiv_id
  rw [h]
  exact injective_id

/-- An interior diffeotopy which is the identity outside a set `N` maps `N` into itself at the
times of `[0, 1]`. -/
theorem IsInteriorDiffeotopy.apply_mem_of_mem {Φ : ℝ → M → M} (hΦ : IsInteriorDiffeotopy J Φ)
    {N : Set M} (hsupp : ∀ u y, y ∉ N → Φ u y = y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {y : M}
    (hy : y ∈ N) : Φ u y ∈ N := by
  by_contra hz
  have h1 : Φ u (Φ u y) = Φ u y := hsupp u _ hz
  have h2 : Φ u y = y := hΦ.injective u hu h1
  exact hz (h2.symm ▸ hy)

/-- The composite of the interior diffeotopies with indices in a finite set, for supports which
are pairwise disjoint. -/
theorem exists_isInteriorDiffeotopy_of_finset {ι : Type*} {Θ : ι → ℝ → M → M}
    {N : ι → Set M} (hΘ : ∀ i, IsInteriorDiffeotopy J (Θ i))
    (hsupp : ∀ i u y, y ∉ N i → Θ i u y = y) (hdisj : Pairwise (Disjoint on N))
    (s : Finset ι) :
    ∃ Θ' : ℝ → M → M, IsInteriorDiffeotopy J Θ' ∧
      (∀ u y, (∀ i ∈ s, y ∉ N i) → Θ' u y = y) ∧
      (∀ i ∈ s, ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ N i, Θ' u y = Θ i u y) ∧
      (∀ P : M → Prop, (∀ i ∈ s, ∀ u y, P (Θ i u y) ↔ P y) → ∀ u y, P (Θ' u y) ↔ P y) ∧
      ∀ u y, (∀ i ∈ s, Θ i u y = y) → Θ' u y = y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ x => x, isInteriorDiffeotopy_id, fun _ _ _ => rfl,
      fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ _ _ => Iff.rfl, fun _ _ _ => rfl⟩
  | insert j t hj ih =>
    obtain ⟨Θt, h1, h2, h3, h4, h5⟩ := ih
    refine ⟨fun u => Θ j u ∘ Θt u, (hΘ j).comp h1, fun u y hy => ?_, fun i hi u hu y hyi => ?_,
      fun P hP u y => ?_, fun u y hy => ?_⟩
    · change Θ j u (Θt u y) = y
      rw [h2 u y fun i hi => hy i (Finset.mem_insert_of_mem hi)]
      exact hsupp j u y (hy j (Finset.mem_insert_self j t))
    · rcases Finset.mem_insert.1 hi with rfl | hit
      · change Θ i u (Θt u y) = Θ i u y
        rw [h2 u y fun i' hi' hyi' =>
          (hdisj (fun h : i' = i => hj (h ▸ hi'))).le_bot ⟨hyi', hyi⟩]
      · have hij : i ≠ j := fun h => hj (h ▸ hit)
        change Θ j u (Θt u y) = Θ i u y
        rw [h3 i hit u hu y hyi]
        exact hsupp j u _ fun hmem =>
          (hdisj hij).le_bot ⟨(hΘ i).apply_mem_of_mem (hsupp i) hu hyi, hmem⟩
    · change P (Θ j u (Θt u y)) ↔ P y
      rw [hP j (Finset.mem_insert_self j t)]
      exact h4 P (fun i hi => hP i (Finset.mem_insert_of_mem hi)) u y
    · change Θ j u (Θt u y) = y
      rw [h5 u y fun i hi => hy i (Finset.mem_insert_of_mem hi)]
      exact hy j (Finset.mem_insert_self j t)

/-- **Finitely many interior diffeotopies with pairwise disjoint supports compose to one.**
Let `Θ i`, for `i` in a finite set of indices, be interior diffeotopies, `Θ i` being the
identity outside the set `N i`, and let the sets `N i` be pairwise disjoint.  Then there is an
interior diffeotopy which is the identity outside the union of the `N i`, agrees with `Θ i` on
`N i` at the times of `[0, 1]`, keeps every property of points which all the `Θ i` keep, and
fixes the points which all the `Θ i` fix. -/
theorem exists_isInteriorDiffeotopy_of_pairwise_disjoint {ι : Type*} [Finite ι]
    {Θ : ι → ℝ → M → M} {N : ι → Set M} (hΘ : ∀ i, IsInteriorDiffeotopy J (Θ i))
    (hsupp : ∀ i u y, y ∉ N i → Θ i u y = y) (hdisj : Pairwise (Disjoint on N)) :
    ∃ Θ' : ℝ → M → M, IsInteriorDiffeotopy J Θ' ∧
      (∀ u y, (∀ i, y ∉ N i) → Θ' u y = y) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ N i, Θ' u y = Θ i u y) ∧
      (∀ P : M → Prop, (∀ i u y, P (Θ i u y) ↔ P y) → ∀ u y, P (Θ' u y) ↔ P y) ∧
      ∀ u y, (∀ i, Θ i u y = y) → Θ' u y = y := by
  cases nonempty_fintype ι
  obtain ⟨Θ', h1, h2, h3, h4, h5⟩ :=
    exists_isInteriorDiffeotopy_of_finset hΘ hsupp hdisj Finset.univ
  exact ⟨Θ', h1, fun u y hy => h2 u y fun i _ => hy i,
    fun i => h3 i (Finset.mem_univ i), fun P hP => h4 P fun i _ => hP i,
    fun u y hy => h5 u y fun i _ => hy i⟩

end Skein
