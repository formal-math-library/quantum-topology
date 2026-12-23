/-
Laws of iterated connected sums.
-/
import Canon.Lemmas.TopManifold.ConnectedSum.Associative
import Canon.Lemmas.TopManifold.ConnectedSum.Congruence
import Canon.Lemmas.TopManifold.ConnectedSum.Exists
import Canon.TopManifold.PrimeDecomposition

/-!
# Laws of iterated connected sums

From dimension two on, the connected sum of a list of connected oriented manifolds can be bracketed
in every way and depends on the list up to permutation only, and it exists.

## Main results

* `TopManifold.isIteratedConnectedSum_append`: a sum of a list `L ++ L'` is a connected sum of a sum
  of `L` and a sum of `L'`.
* `TopManifold.IsIteratedConnectedSum.perm`: the order of the list does not matter.
* `TopManifold.exists_isIteratedConnectedSum`: every list has a sum.
-/

open Set Topology Metric

universe u

namespace TopManifold

variable {n : ℕ}

/-- An iterated connected sum of a list with at least two entries. -/
theorem isIteratedConnectedSum_cons {N P : OrientedManifold.{u} n}
    {L : List (OrientedManifold.{u} n)} (hL : L ≠ []) :
    IsIteratedConnectedSum (N :: L) P ↔ ∃ K, IsIteratedConnectedSum L K ∧ IsConnectedSum N K P := by
  cases L with
  | nil => exact absurd rfl hL
  | cons N' L => exact Iff.rfl

/-- From dimension two on, a connected sum of connected manifolds is connected. -/
theorem IsConnectedSum.connectedSpace (hn : 1 < n) {A B P : OrientedManifold.{u} n}
    (h : IsConnectedSum A B P) [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] :
    ConnectedSpace P.carrier :=
  let ⟨_, _, _, _, hd⟩ := h.exists_isSumBy
  hd.connectedSpace hn

/-- From dimension two on, an iterated connected sum of connected manifolds is connected. -/
theorem IsIteratedConnectedSum.connectedSpace (hn : 1 < n) :
    ∀ {L : List (OrientedManifold.{u} n)} {P : OrientedManifold.{u} n},
      IsIteratedConnectedSum L P → (∀ N ∈ L, ConnectedSpace N.carrier) → ConnectedSpace P.carrier
  | [], _, ⟨e⟩, _ => by
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < n + 1)) 0 zero_le_one)
    exact e.symm.surjective.connectedSpace e.symm.continuous
  | [N], _, ⟨f, _⟩, hL => by
    have := hL N List.mem_cons_self
    exact f.surjective.connectedSpace f.continuous
  | N :: _ :: _, _, ⟨_, hK, h⟩, hL => by
    have := hL N List.mem_cons_self
    have := hK.connectedSpace hn fun N' hN' => hL N' (List.mem_cons_of_mem _ hN')
    exact h.connectedSpace hn

variable [NeZero n]

/-- The iterated sum only depends on the oriented homeomorphism type. -/
theorem IsIteratedConnectedSum.congr {P P' : OrientedManifold.{u} n} :
    ∀ {L : List (OrientedManifold.{u} n)}, IsIteratedConnectedSum L P → P.Homeomorphic P' →
      IsIteratedConnectedSum L P'
  | [], ⟨e⟩, ⟨f, _⟩ => ⟨f.symm.trans e⟩
  | [_], h, h' => h.trans h'
  | _ :: _ :: _, ⟨K, hK, h⟩, h' => ⟨K, hK, h.congr_sum h'⟩

/-- **Brackets.**  From dimension two on, the connected sum of a list `L ++ L'` of connected
manifolds is the connected sum of a sum of `L` and a sum of `L'`. -/
theorem isIteratedConnectedSum_append (hn : 1 < n) {L L' : List (OrientedManifold.{u} n)}
    (hL : L ≠ []) (hL' : L' ≠ []) (hc : ∀ N ∈ L ++ L', ConnectedSpace N.carrier)
    {P : OrientedManifold.{u} n} :
    IsIteratedConnectedSum (L ++ L') P ↔
      ∃ A B, IsIteratedConnectedSum L A ∧ IsIteratedConnectedSum L' B ∧ IsConnectedSum A B P := by
  induction L generalizing P with
  | nil => exact absurd rfl hL
  | cons N L ih =>
    rw [List.cons_append, isIteratedConnectedSum_cons (by simp [hL'])]
    rcases L.eq_nil_or_concat with rfl | hcons
    · constructor
      · rintro ⟨K, hK, h⟩
        exact ⟨N, K, .refl N, hK, h⟩
      · rintro ⟨A, B, hA, hB, h⟩
        exact ⟨B, hB, h.congr_left (OrientedManifold.Homeomorphic.symm hA)⟩
    have hLne : L ≠ [] := by
      rintro rfl
      simp at hcons
    have hN : ConnectedSpace N.carrier := hc N (by simp)
    have hcL : ∀ N' ∈ L ++ L', ConnectedSpace N'.carrier := fun N' h =>
      hc N' (List.mem_cons_of_mem _ h)
    constructor
    · rintro ⟨K, hK, h⟩
      obtain ⟨A, B, hA, hB, hAB⟩ := (ih hLne hcL).1 hK
      have := hA.connectedSpace hn fun N' h => hcL N' (List.mem_append_left _ h)
      have := hB.connectedSpace hn fun N' h => hcL N' (List.mem_append_right _ h)
      obtain ⟨Q, hQ, hP⟩ := hAB.symm.exists_assoc hn h.symm
      exact ⟨Q, B, (isIteratedConnectedSum_cons hLne).2 ⟨A, hA, hQ.symm⟩, hB, hP.symm⟩
    · rintro ⟨A, B, hA, hB, h⟩
      obtain ⟨A', hA', hNA⟩ := (isIteratedConnectedSum_cons hLne).1 hA
      have := hA'.connectedSpace hn fun N' h => hcL N' (List.mem_append_left _ h)
      obtain ⟨Q, hQ, hP⟩ := hNA.exists_assoc hn h
      exact ⟨Q, (ih hLne hcL).2 ⟨A', B, hA', hB, hQ⟩, hP⟩

/-- **Order.**  From dimension two on, the connected sum of a list of connected manifolds does not
depend on the order of the list. -/
theorem IsIteratedConnectedSum.perm (hn : 1 < n) {L L' : List (OrientedManifold.{u} n)}
    (hp : L.Perm L') (hc : ∀ N ∈ L, ConnectedSpace N.carrier) {P : OrientedManifold.{u} n}
    (h : IsIteratedConnectedSum L P) : IsIteratedConnectedSum L' P := by
  induction hp generalizing P with
  | nil => exact h
  | @cons N L L' hp ih =>
    by_cases hL : L = []
    · subst hL
      rwa [hp.nil_eq] at h
    have hL' : L' ≠ [] := fun e => hL (List.perm_nil.1 (e ▸ hp))
    obtain ⟨K, hK, hP⟩ := (isIteratedConnectedSum_cons hL).1 h
    exact (isIteratedConnectedSum_cons hL').2
      ⟨K, ih (fun N' h => hc N' (List.mem_cons_of_mem _ h)) hK, hP⟩
  | swap N N' L =>
    have hN : ConnectedSpace N.carrier := hc N (by simp)
    have hN' : ConnectedSpace N'.carrier := hc N' (by simp)
    obtain ⟨K, hK, hP⟩ := h
    by_cases hL : L = []
    · subst hL
      exact ⟨N', .refl N', (hP.symm.congr_left (OrientedManifold.Homeomorphic.symm hK))⟩
    obtain ⟨K', hK', hK''⟩ := (isIteratedConnectedSum_cons hL).1 hK
    have := hK'.connectedSpace hn fun M h => hc M (by simp [h])
    obtain ⟨Q, hQ, hP'⟩ := hK''.exists_assoc hn hP.symm
    exact ⟨Q, (isIteratedConnectedSum_cons hL).2 ⟨K', hK', hQ.symm⟩, hP'⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    exact ih₂ (fun N hN => hc N (h₁.mem_iff.2 hN)) (ih₁ hc h)

/-- **Existence.**  Nonempty oriented manifolds of positive dimension have an iterated connected
sum. -/
theorem exists_isIteratedConnectedSum : ∀ {L : List (OrientedManifold.{0} n)}, L ≠ [] →
    (∀ N ∈ L, Nonempty N.carrier) → ∃ P : OrientedManifold.{0} n,
      Nonempty P.carrier ∧ IsIteratedConnectedSum L P
  | [], hL, _ => absurd rfl hL
  | [N], _, hI => ⟨N, hI N List.mem_cons_self, .refl N⟩
  | N :: N' :: L, _, hI => by
    have := hI N List.mem_cons_self
    obtain ⟨K, _, hK⟩ := exists_isIteratedConnectedSum (List.cons_ne_nil N' L)
      fun M hM => hI M (List.mem_cons_of_mem N hM)
    obtain ⟨P, hP⟩ := exists_isConnectedSum N K
    exact ⟨P, hP.nonempty, K, hK, hP⟩

end TopManifold
