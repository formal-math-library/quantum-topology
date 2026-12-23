/-
The far ends of a row of neighbouring first segments.
-/
import Canon.Lemmas.Surface.FatGraph.NeighbourRow

/-!
# Heads of a row

In the subdivision of an immersed map the first segments of a row of neighbours with images of
two darts or more end at different vertices, each of them the interior of an edge: the row can be
folded.

* `Surface.FatGraph.FatMap.pow_row_injective`: the darts of a row differ.
* `Surface.FatGraph.FatMap.not_sameVertex_first_rev`: the ends are interior points.
* `Surface.FatGraph.FatMap.eq_of_sameVertex_row_heads`: they differ.
-/

noncomputable section

namespace Surface

namespace FatGraph

namespace FatMap

variable {G H : FatGraph} {g : FatMap G H} {a : G.Dart} {m : ℕ}

/-- The darts of a row differ. -/
theorem pow_row_injective (hf : ∀ i < m, g.Adjacent ((G.σ ^ i) a)) {i j : ℕ} (hi : i ≤ m)
    (hj : j ≤ m) (e : (G.σ ^ i) a = (G.σ ^ j) a) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (by rw [e]) (g.ne_of_lt (lt_first_pow hf h hj))
  · exact h
  · exact absurd (by rw [e]) (g.ne_of_lt (lt_first_pow hf h hi)).symm

/-- The end of the first of several segments is an interior point. -/
theorem strandRev_first_ne_zero {c : G.Dart} (h : 1 < (g.word c).length) :
    ((g.strandRev (g.first c)).2 : ℕ) ≠ 0 := by
  simp [strandRev, first]
  omega

/-- The first segment of a dart starts at another point than the first of several segments
ends at. -/
theorem not_sameVertex_first_rev {b c : G.Dart} (h : 1 < (g.word c).length) :
    ¬ g.subdivision.SameVertex (g.first b) (g.subdivision.τ (g.first c)) := by
  rw [g.subdivision_sameVertex]
  rintro (⟨-, h', -⟩ | ⟨h', -⟩)
  exacts [strandRev_first_ne_zero h h', h' rfl]

/-- Two segments of a row are not the halves of one edge. -/
theorem not_halves_of_isImmersed (him : g.IsImmersed)
    (hfa : ∀ i < m, g.Adjacent ((G.σ ^ i) a))
    (hla : ∀ i ≤ m, 1 < (g.word ((G.σ ^ i) a)).length)
    {p q : ℕ} (hq : q ≤ m) (hpq : p < q) (e : G.τ ((G.σ ^ q) a) = (G.σ ^ p) a) :
    (g.word ((G.σ ^ p) a)).length ≠ 2 := by
  intro e2
  have hrev : ∀ i, ((g.strandRev (g.first ((G.σ ^ i) a))).2 : ℕ) =
      (g.word ((G.σ ^ i) a)).length - 1 := fun i => by simp [strandRev, first]
  have hint : ∀ i ≤ m, ((g.strandRev (g.first ((G.σ ^ i) a))).2 : ℕ) ≠ 0 := fun i h =>
    strandRev_first_ne_zero (hla i h)
  have hlt := FatMap.lt_first_pow hfa hpq hq
  have hrevlt := g.lt_rev _ _ _ _ ((g.isRev_iff (g.first ((G.σ ^ p) a)) _).2 rfl)
    ((g.isRev_iff (g.first ((G.σ ^ q) a)) _).2 rfl) hlt
  refine him _ _ (hint q hq) ⟨?_, hrevlt, ?_⟩
  · refine (g.subdivision_sameVertex _ _).1 ((g.subdivision_sameVertex _ _).2
      (Or.inr ⟨hint q hq, Or.inr ⟨?_, ?_⟩⟩))
    · show G.τ ((G.σ ^ p) a) = G.τ (G.τ ((G.σ ^ q) a))
      rw [e]
    · rw [hrev, hrev, e2]
      show _ = (g.word (G.τ ((G.σ ^ q) a))).length
      have : (g.word ((G.σ ^ q) a)).length = 2 := by
        rw [← g.length_word_reverse ((G.σ ^ q) a), e, e2]
      rw [e, e2, this]
  · intro u hu l1 l2
    have hu' := (g.isRev_iff u _).2 rfl
    have m1 := g.lt_rev _ _ _ _ hu'
      ((g.isRev_iff (g.strandRev (g.first ((G.σ ^ p) a))) _).2
        (g.subdivision.τ_τ _)) l2
    have m2 := g.lt_rev _ _ _ _
      ((g.isRev_iff (g.strandRev (g.first ((G.σ ^ q) a))) _).2
        (g.subdivision.τ_τ _)) hu' l1
    obtain ⟨k, hk, hk'⟩ := FatMap.exists_eq_first_of_between (a := (G.σ ^ p) a) (q - p)
      (fun i hi => by
        rw [← Equiv.Perm.mul_apply, ← pow_add]; exact hfa _ (by omega))
      (g.strandRev u) m1 (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hpq.le]; exact m2)
    have hu2 : ((g.strandRev u).2 : ℕ) = 0 := by rw [hk']; rfl
    have := hu.1
    have := hla (k + p) (by omega)
    have e3 : (g.word u.1).length = (g.word ((G.σ ^ (k + p)) a)).length := by
      rw [pow_add, Equiv.Perm.mul_apply, show (G.σ ^ k) ((G.σ ^ p) a) = G.τ u.1 from
        (congrArg Sigma.fst hk').symm, g.length_word_reverse]
    simp only [strandRev] at hu2
    omega

/-- **The ends of a row of first segments differ.** -/
theorem eq_of_sameVertex_row_heads (him : g.IsImmersed)
    (hfa : ∀ i < m, g.Adjacent ((G.σ ^ i) a))
    (hla : ∀ i ≤ m, 1 < (g.word ((G.σ ^ i) a)).length)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (hs : g.subdivision.SameVertex (g.subdivision.τ (g.first ((G.σ ^ i) a)))
      (g.subdivision.τ (g.first ((G.σ ^ j) a)))) : i = j := by
  rw [g.subdivision_sameVertex] at hs
  by_contra hij
  rcases hs with ⟨h, -⟩ | ⟨-, h | ⟨h, h'⟩⟩
  · exact strandRev_first_ne_zero (hla i hi) h
  · exact hij (pow_row_injective hfa hi hj (congrArg G.τ (congrArg Sigma.fst h) |> fun e => by
      simpa [strandRev, first, G.τ_τ] using e))
  · -- the two pieces are halves of one edge, folded at its middle
    have h₁ : G.τ ((G.σ ^ j) a) = (G.σ ^ i) a := by
      simpa [strandRev, first, G.τ_τ] using h
    simp only [strandRev, first] at h'
    have := hla i hi
    have := hla j hj
    have := g.length_word_reverse ((G.σ ^ i) a)
    have hl := g.length_word_reverse ((G.σ ^ j) a)
    rw [h₁] at hl
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact not_halves_of_isImmersed him hfa hla hj hlt h₁ (by omega)
    · exact not_halves_of_isImmersed him hfa hla hi hlt (by rw [← h₁, G.τ_τ]) (by omega)

end FatMap

end FatGraph

end Surface

end
