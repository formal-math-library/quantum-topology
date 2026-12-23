/-
Balls that close up in a ring round an arc.
-/
import Canon.NormalSurfaces.BallJoins.Proofs.Joins
import Canon.NormalSurfaces.BallJoins.Proofs.Manifold
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Balls in a ring

Finitely many balls in a closed 3-manifold each have two discs in their spheres, which meet in one
arc common to all.  Two involutions pass to the other disc of a ball and to the same disc of the
next ball.  If they make one cycle of at least two balls, the balls make one ball.

## Main results

* `NormalSurfaces.exists_isBallPair_of_ring`: the ring is a ball.
-/

open Set Topology BallCut Function

namespace NormalSurfaces

variable {H : Type*} {flip next : H → H}

/-- Going round a cycle of two involutions without fixed points never comes back reversed. -/
theorem iterate_ne_flip (hflip : Involutive flip) (hnext : Involutive next)
    (hflip' : ∀ h, flip h ≠ h) (hnext' : ∀ h, next h ≠ h) (m : ℕ) (h : H) :
    (flip ∘ next)^[m] h ≠ flip h := by
  induction m using Nat.twoStepInduction generalizing h with
  | zero => exact (hflip' h).symm
  | one => exact fun e => hnext' h (hflip.injective e)
  | more m ih _ =>
    intro e
    rw [iterate_succ_apply'] at e
    have e' : (flip ∘ next)^[m + 1] h = next h := hnext.injective ((hflip.injective e).trans
      (hnext h).symm)
    rw [iterate_succ_apply] at e'
    exact ih ((flip ∘ next) h) (e'.trans (hflip (next h)).symm)

/-- Two balls of the cycle meet in the arc, and in a disc when they follow one another. -/
theorem inter_subset_of_links {M : Type*} {B D : H → Set M} {A : Set M} {u : ℕ → H} {n : ℕ}
    (hint : ∀ h k, k ≠ h → k ≠ flip h → B h ∩ B k ⊆
      A ∪ ⋃ x ∈ {x | (x = h ∨ x = flip h) ∧ (next x = k ∨ next x = flip k)}, D x)
    (hflip : Involutive flip) (hnext : Involutive next) (hn0 : 0 < n) (hper : u n = u 0)
    (hrev : ∀ i j, i ≤ j → u j ≠ flip (u i))
    (hinj : ∀ i j, i < n → j < n → u i = u j → i = j)
    (hnextu : ∀ k, next (u k) = flip (u (k + 1))) (hlink : ∀ k, D (u k) = D (flip (u (k + 1))))
    (i j : ℕ) (hij : i < j) (hj : j < n) : B (u i) ∩ B (u j) ⊆
      A ∪ (⋃ (_ : j = i + 1), D (u i)) ∪ ⋃ (_ : i = 0 ∧ j + 1 = n), D (u j) := by
  intro x hx
  have h1 : u j ≠ u i := fun e => hij.ne (hinj i j (hij.trans hj) hj e.symm)
  rcases hint (u i) (u j) h1 (hrev i j hij.le) hx with hxA | hxD
  · exact .inl (.inl hxA)
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop] at hxD
  obtain ⟨y, ⟨hy | hy, hyk⟩, hxy⟩ := hxD <;> subst hy
  · refine .inl (.inr (mem_iUnion.2 ⟨?_, hxy⟩))
    rw [hnextu] at hyk
    rcases hyk with e | e
    · exact absurd e.symm (hrev (i + 1) j hij)
    · exact (hinj (i + 1) j (lt_of_le_of_lt hij hj) hj (hflip.injective e)).symm
  · obtain ⟨l, hl, hl'⟩ : ∃ l, l < n ∧ (l + 1 = i ∨ i = 0 ∧ l + 1 = n) := by
      rcases i with - | i
      · exact ⟨n - 1, by omega, .inr ⟨rfl, by omega⟩⟩
      · exact ⟨i, by omega, .inl rfl⟩
    have hul : u i = u (l + 1) := by
      rcases hl' with e | ⟨rfl, e⟩
      · rw [e]
      · rw [e]
        exact hper.symm
    have hyl : next (flip (u i)) = u l := by rw [hul, ← hnextu, hnext]
    rw [hyl] at hyk
    have hlj : l = j := by
      rcases hyk with e | e
      · exact hinj l j hl hj e
      · rcases le_total j l with h | h
        · exact absurd e (hrev j l h)
        · exact absurd ((congrArg flip e).trans (hflip _)).symm (hrev l j h)
    subst hlj
    refine .inr (mem_iUnion.2 ⟨?_, ?_⟩)
    · rcases hl' with e | e
      · omega
      · exact e
    · rw [hlink, ← hul]
      exact hxy

/-- Balls along a path of discs, each meeting the earlier ones in its disc, make a ball. -/
theorem exists_isBallPair_chain {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) {B D C : H → Set M} {A : Set M}
    (hB : ∀ h, ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3)) (B h) R ∧ D h ⊆ R)
    (hBflip : ∀ h, B (flip h) = B h) (hD : ∀ h, IsBallPair (EuclideanSpace ℝ (Fin 2)) (D h) (C h))
    (hDB : ∀ h, D h ⊆ B h) (hAD : ∀ h, A ⊆ D h) {u : ℕ → H} {n : ℕ}
    (hlink : ∀ k, D (u k) = D (flip (u (k + 1))))
    (hmeet : ∀ i j, i < j → j < n → B (u i) ∩ B (u j) ⊆
      A ∪ (⋃ (_ : j = i + 1), D (u i)) ∪ ⋃ (_ : i = 0 ∧ j + 1 = n), D (u j)) :
    ∀ k, k + 1 < n → ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3))
      (⋃ i ∈ Finset.range (k + 1), B (u i)) R := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨R, hR, -⟩ := hB (u 0)
    exact ⟨R, by simpa using hR⟩
  | succ k ih =>
    intro hk
    obtain ⟨T, hT⟩ := ih (by omega)
    obtain ⟨R, hR, hRD⟩ := hB (flip (u (k + 1)))
    rw [hBflip] at hR
    have hKB : (⋃ i ∈ Finset.range (k + 1), B (u i)) ∩ B (u (k + 1)) = D (u k) := by
      refine subset_antisymm (fun x hx => ?_) fun x hx => ⟨mem_iUnion₂.2
        ⟨k, Finset.mem_range.2 k.lt_succ_self, hDB _ hx⟩, ?_⟩
      · obtain ⟨hx, hxk⟩ := hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
        have hik := Finset.mem_range.1 hi
        rcases hmeet i (k + 1) hik (by omega) ⟨hxi, hxk⟩ with (h | h) | h
        · exact hAD _ h
        · obtain ⟨e, h⟩ := mem_iUnion.1 h
          rwa [show i = k by omega] at h
        · obtain ⟨⟨-, e⟩, -⟩ := mem_iUnion.1 h
          omega
      · rw [← hBflip]
        exact hDB _ (hlink k ▸ hx)
    refine ⟨frontier ((⋃ i ∈ Finset.range (k + 1), B (u i)) ∪ B (u (k + 1))), ?_⟩
    rw [Finset.range_add_one (n := k + 1), Finset.set_biUnion_insert, union_comm]
    exact isBallPair_union_manifold hM hT hR (hD _) hKB (hlink k ▸ hRD)

/-- A cycle of two involutions which meets every class gives every ball. -/
theorem iUnion_eq_range_union {M : Type*} {B : H → Set M} (hflip : Involutive flip)
    (hnext : Involutive next) (hBflip : ∀ h, B (flip h) = B h)
    (hconn : ∀ S : Set H, S.Nonempty → (∀ h ∈ S, flip h ∈ S ∧ next h ∈ S) → S = univ)
    {u : ℕ → H} {n : ℕ} (hn0 : 0 < n) (hper : u n = u 0)
    (hnextu : ∀ k, next (u k) = flip (u (k + 1))) :
    (⋃ h, B h) = (⋃ i ∈ Finset.range (n - 1), B (u i)) ∪ B (u (n - 1)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨h, hxh⟩ := mem_iUnion.1 hx
    have hS := hconn {h | ∃ k < n, h = u k ∨ h = flip (u k)} ⟨u 0, 0, hn0, .inl rfl⟩ ?_
    · obtain ⟨k, hk, e⟩ := hS.superset (mem_univ h)
      have hxk : x ∈ B (u k) := by
        rcases e with rfl | rfl
        exacts [hxh, hBflip (u k) ▸ hxh]
      by_cases hk' : k = n - 1
      · exact .inr (hk' ▸ hxk)
      · exact .inl (mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), hxk⟩)
    rintro h ⟨k, hk, rfl | rfl⟩
    · refine ⟨⟨k, hk, .inr rfl⟩, ?_⟩
      rcases Nat.lt_or_ge (k + 1) n with e | e
      · exact ⟨k + 1, e, .inr (hnextu k)⟩
      · refine ⟨0, hn0, .inr ?_⟩
        rw [hnextu, show k + 1 = n by omega, hper]
    · refine ⟨⟨k, hk, .inl (hflip _)⟩, ?_⟩
      rcases k with - | k
      · refine ⟨n - 1, by omega, .inl ?_⟩
        rw [← hper, show n = n - 1 + 1 by omega, ← hnextu, hnext,
          Nat.add_sub_cancel]
      · exact ⟨k, by omega, .inl (by rw [← hnextu, hnext])⟩
  · rintro (hx | hx)
    · obtain ⟨i, -, hx⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨_, hx⟩
    · exact mem_iUnion.2 ⟨_, hx⟩

/-- **Balls that close up in a ring round an arc make a ball.** -/
theorem exists_isBallPair_of_ring {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsClosedManifold 3 M) [Finite H] [Nonempty H]
    (hflip : Involutive flip) (hnext : Involutive next) (hflip' : ∀ h, flip h ≠ h)
    (hnext' : ∀ h, next h ≠ h) (hne : ∀ h, next h ≠ flip h)
    (hconn : ∀ S : Set H, S.Nonempty → (∀ h ∈ S, flip h ∈ S ∧ next h ∈ S) → S = univ)
    {B D C : H → Set M} {A E : Set M} (hB : ∀ h, ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3)) (B h)
        R ∧ D h ⊆ R)
    (hBflip : ∀ h, B (flip h) = B h) (hD : ∀ h, IsBallPair (EuclideanSpace ℝ (Fin 2)) (D h) (C h))
    (hA : IsBallPair ℝ A E) (hAC : ∀ h, A ⊆ C h) (hDnext : ∀ h, D (next h) = D h)
    (hDB : ∀ h, D h ⊆ B h) (hDD : ∀ h, D h ∩ D (flip h) = A)
    (hint : ∀ h k, k ≠ h → k ≠ flip h → B h ∩ B k ⊆
      A ∪ ⋃ x ∈ {x | (x = h ∨ x = flip h) ∧ (next x = k ∨ next x = flip k)}, D x) :
    ∃ R, IsBallPair (EuclideanSpace ℝ (Fin 3)) (⋃ h, B h) R := by
  have : T2Space M := hM.2.1
  obtain ⟨h₀⟩ := ‹Nonempty H›
  set f := flip ∘ next with hf
  have hfinj : Injective f := hflip.injective.comp hnext.injective
  set n := minimalPeriod f h₀ with hn
  have hn0 : 0 < n := minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts h₀)
  have hper : f^[n] h₀ = h₀ := iterate_minimalPeriod
  have hn1 : n ≠ 1 := fun e => by
    rw [e] at hper
    exact hne h₀ (hflip.injective ((show flip (next h₀) = h₀ from hper).trans (hflip h₀).symm))
  set u : ℕ → H := fun k => f^[k] h₀ with hu
  have hrev : ∀ i j, i ≤ j → u j ≠ flip (u i) := fun i j hij => by
    simp only [hu]
    rw [← Nat.sub_add_cancel hij, iterate_add_apply]
    exact iterate_ne_flip hflip hnext hflip' hnext' _ _
  have hinj : ∀ i j, i < n → j < n → u i = u j → i = j := fun i j hi hj e =>
    iterate_injOn_Iio_minimalPeriod hi hj e
  have hnextu : ∀ k, next (u k) = flip (u (k + 1)) := fun k => by
    simp only [hu, iterate_succ_apply', hf, comp_apply, hflip (next _)]
  have hlink : ∀ k, D (u k) = D (flip (u (k + 1))) := fun k => by rw [← hnextu, hDnext]
  -- two balls of the cycle meet in the arc, and in a disc when they follow one another
  have hmeet := inter_subset_of_links hint hflip hnext hn0 hper hrev hinj hnextu hlink
  have hAD : ∀ h, A ⊆ D h := fun h => hDD h ▸ inter_subset_left
  have hAB : ∀ h, A ⊆ B h := fun h => (hAD h).trans (hDB h)
  -- the balls before the last make a ball
  have chain := exists_isBallPair_chain hM hB hBflip hD hDB hAD hlink hmeet
  -- the last closes the ring along two discs
  obtain ⟨T, hT⟩ := chain (n - 2) (by omega)
  rw [show n - 2 + 1 = n - 1 by omega] at hT
  obtain ⟨R, hR, hR₁⟩ := hB (u (n - 1))
  obtain ⟨R', hR', hR₂⟩ := hB (flip (u (n - 1)))
  rw [hBflip] at hR'
  have hlink' : D (u (n - 2)) = D (flip (u (n - 1))) := by
    rw [hlink, show n - 2 + 1 = n - 1 by omega]
  have hlast : (⋃ i ∈ Finset.range (n - 1), B (u i)) ∩ B (u (n - 1)) =
      D (u (n - 1)) ∪ D (flip (u (n - 1))) := by
    refine subset_antisymm (fun x hx => ?_) (union_subset (fun x hx => ⟨mem_iUnion₂.2
      ⟨0, Finset.mem_range.2 (by omega), ?_⟩, hDB _ hx⟩) fun x hx => ⟨mem_iUnion₂.2
      ⟨n - 2, Finset.mem_range.2 (by omega), hDB _ (hlink'.symm ▸ hx)⟩, ?_⟩)
    · obtain ⟨hx, hxl⟩ := hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      rcases hmeet i (n - 1) (Finset.mem_range.1 hi) (by omega) ⟨hxi, hxl⟩ with (h | h) | h
      · exact .inl (hAD _ h)
      · obtain ⟨e, h⟩ := mem_iUnion.1 h
        exact .inr (hlink'.subset (show i = n - 2 by omega ▸ h))
      · exact .inl (mem_iUnion.1 h).2
    · rw [← hBflip]
      refine hDB _ ?_
      rwa [hlink (n - 1), show n - 1 + 1 = n by omega, show u n = u 0 from hper] at hx
    · exact hBflip (u (n - 1)) ▸ hDB _ hx
  -- the spheres of the two descriptions of the last ball agree
  have hR₂' : D (flip (u (n - 1))) ⊆ R := fun x hx => by
    have h1 := inter_eq_frontier_of_isBallPair hM hR
    have h2 := inter_eq_frontier_of_isBallPair hM hR'
    have hxB : x ∈ B (u (n - 1)) := hBflip (u (n - 1)) ▸ hDB _ hx
    exact (h1.superset (h2.subset ⟨hxB, hR₂ hx⟩)).2
  have hdisc := isBallPair_disc_union (hD (u (n - 1))) (hD (flip (u (n - 1)))) hA (hDD _)
    (hAC _) (hAC _)
  have hball := isBallPair_union_manifold hM hT hR hdisc hlast (union_subset hR₁ hR₂')
  exact ⟨_, iUnion_eq_range_union hflip hnext hBflip hconn (u := u) hn0 hper hnextu ▸ hball⟩

end NormalSurfaces
