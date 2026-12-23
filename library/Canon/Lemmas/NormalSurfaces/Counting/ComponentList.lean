/-
The list of component types of a surface given by coordinates.
-/
import Canon.Lemmas.NormalSurfaces.OrbitCount.Sound
import Canon.Lemmas.NormalSurfaces.OrbitCount.System
import Canon.Lemmas.NormalSurfaces.OrbitCount.Tally

/-!
# The component types, computed by orbit counting

The orbit counting algorithm, run on the pairings and weights of a partial gluing with
coordinates until its bound is zero, leaves the components sorted by Euler characteristic and
orientability.

## Main definitions

* `OrbitCount.countingState`: the state after a number of steps.
* `OrbitCount.componentList`: the number of components and the list of types.

## Main results

* `OrbitCount.multiplicity_componentList`, `OrbitCount.fst_componentList`: the list is right
  once the bound is zero.
-/

namespace NormalSurfaces.OrbitCount

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ) (E : Finset (Edge n))

/-- The pairings of the system that join anything. -/
def properPairings : List Pairing :=
  (systemPairings G x).filter fun p => decide (0 < p.width)

/-- The algorithm after `m` steps on the system of the gluing and the coordinates. -/
def countingState (m : ℕ) : State ℤ :=
  State.step^[m]
    (State.start (total x) (properPairings G x)
      (blockWeights x fun q => eulerWeight G E q.1 q.2) [])

/-- The number of orbits found after `m` steps, and their types: the Euler characteristic and
whether orientable, with the multiplicities. -/
def componentList (m : ℕ) : ℕ × List ((ℤ × Bool) × ℕ) :=
  (((countingState G x E m).found.map Prod.fst).sum,
    componentTypes (countingState G x E m).found)

variable {G x E}

/-- A pairing of two runs that joins anything lies where they do. -/
theorem pairRuns_le {r s : ArcRun} {odd : Bool} {N : ℕ} (hr : r.start + r.size ≤ N)
    (hs : s.start + s.size ≤ N) (hw : 0 < (pairRuns r s odd).width) :
    (pairRuns r s odd).low + (pairRuns r s odd).width ≤ N ∧
      (pairRuns r s odd).high + (pairRuns r s odd).width ≤ N := by
  simp only [pairRuns, ArcRun.meetHigh, ArcRun.meetLow] at hw ⊢
  cases r.rev <;> cases s.rev <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The proper pairings of the system lie in the universe. -/
theorem properPairings_le {p : Pairing} (hp : p ∈ properPairings G x) :
    p.low + p.width ≤ total x ∧ p.high + p.width ≤ total x := by
  obtain ⟨hp, hw⟩ := List.mem_filter.1 hp
  simp only [systemPairings, List.mem_flatMap, List.mem_finRange, true_and] at hp
  obtain ⟨t, a, hp⟩ := hp
  unfold facePairings at hp
  rcases hf : G.pairing (t, a) with _ | ⟨f, σ⟩
  · simp [hf] at hp
  simp only [hf, cornerPairings, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    List.mem_filter] at hp
  obtain ⟨b, k, -, l, -, rfl⟩ := hp
  simp only [decide_eq_true_eq] at hw
  exact pairRuns_le (r := arcRun x t k b) (s := arcRun x f.1 l (σ b))
    (blockStart_add_le_total x (t, k)) (blockStart_add_le_total x (f.1, l)) hw

/-- Leaving out the empty pairings keeps the relation. -/
theorem initialGen_properPairings :
    InitialGen (total x) (properPairings G x) [] = systemEdge G x := by
  funext u v
  simp only [InitialGen, systemEdge, properPairings, List.mem_filter, decide_eq_true_eq]
  refine propext ⟨?_, fun ⟨p, hp, h⟩ => .inl ⟨p, ⟨hp, ?_⟩, h⟩⟩
  · rintro (⟨p, ⟨hp, -⟩, h⟩ | ⟨-, h, -⟩)
    · exact ⟨p, hp, h⟩
    · simp [valueAt] at h
  · obtain ⟨z, hz, -⟩ := h
    exact Nat.zero_lt_of_lt hz

/-- The Euler characteristic of a class is the sum over its pieces. -/
theorem sum_componentPieces_eq_componentEuler (p : Piece n) :
    ∑ q ∈ componentPieces G x p, eulerWeight G E q.1 q.2.1 = componentEuler G x E p := by
  unfold componentEuler componentPieces
  congr!

/-- **The types found are those of the classes**, once the bound is zero. -/
theorem multiplicity_componentList {m : ℕ} (hm : (countingState G x E m).bound = 0) (χ : ℤ)
    (o : Bool) :
    multiplicity (componentList G x E m).2 (χ, o) =
      Nat.card {c : Quot fun p q : {p : Piece n // p ∈ allPieces x} => SameComponent G x p.1 q.1 //
        ∃ p, c = Quot.mk _ p ∧ componentEuler G x E p.1 = χ ∧
          (o = true ↔ IsOrientableComponent G x p.1)} := by
  classical
  have h := State.expand_found_eq_census (fun p hp => properPairings_le hp)
    (blockWeights x fun q => eulerWeight G E q.1 q.2) (mark := [])
    (fun i _ => by simp [valueAt]) hm
  rw [componentList, multiplicity_componentTypes]
  change Multiset.count _ (expand (countingState G x E m).found) = _
  rw [show expand (countingState G x E m).found = _ from h]
  have hgen : InitialGen (total x) (properPairings G x) [] = systemEdge G x :=
    initialGen_properPairings
  rw [hgen, count_census_systemPairings (G := G) (x := x)
    (valueAt (blockWeights x fun q => eulerWeight G E q.1 q.2))
    (fun q => eulerWeight G E q.1 q.2.1)
    (fun q hq => valueAt_blockWeights x _ hq)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun c => exists_congr fun p => ?_)
  rw [sum_componentPieces_eq_componentEuler]
  cases o <;> simp [eq_comm]

/-- **The number found is the number of classes**, once the bound is zero. -/
theorem fst_componentList {m : ℕ} (hm : (countingState G x E m).bound = 0) :
    (componentList G x E m).1 =
      Nat.card (Quot fun p q : {p : Piece n // p ∈ allPieces x} => SameComponent G x p.1 q.1) := by
  classical
  have h := State.expand_found_eq_census (fun p hp => properPairings_le hp)
    (blockWeights x fun q => eulerWeight G E q.1 q.2) (mark := [])
    (fun i _ => by simp [valueAt]) hm
  have hgen : InitialGen (total x) (properPairings G x) [] = systemEdge G x :=
    initialGen_properPairings
  rw [componentList, sum_map_fst_eq_card]
  change Multiset.card (expand (countingState G x E m).found) = _
  rw [show expand (countingState G x E m).found = _ from h, hgen,
    census_systemPairings (G := G) (x := x)
      (valueAt (blockWeights x fun q => eulerWeight G E q.1 q.2))
      (fun q => eulerWeight G E q.1 q.2.1)
      (fun q hq => valueAt_blockWeights x _ hq),
    Multiset.card_map, Finset.card_val]
  symm
  refine Nat.card_eq_of_bijective
    (β := {c // c ∈ (allPieces x).image (componentPieces G x)})
    (Quot.lift (fun p => ⟨componentPieces G x p.1, Finset.mem_image_of_mem _ p.2⟩) ?_) ⟨?_, ?_⟩
    |>.trans (Nat.card_eq_finsetCard _)
  · intro p q hpq
    refine Subtype.ext (Finset.ext fun r => ?_)
    simp only [mem_componentPieces]
    exact and_congr_right fun _ =>
      ⟨fun h => .trans _ _ _ (.symm _ _ hpq) h, fun h => .trans _ _ _ hpq h⟩
  · intro c d
    induction c using Quot.ind with
    | mk p =>
      induction d using Quot.ind with
      | mk q =>
        intro e
        refine Quot.sound ?_
        have hq : q.1 ∈ componentPieces G x p.1 := by
          rw [show componentPieces G x p.1 = componentPieces G x q.1 from congrArg Subtype.val e]
          exact mem_componentPieces.2 ⟨q.2, .refl _⟩
        exact (mem_componentPieces.1 hq).2
  · rintro ⟨c, hc⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨Quot.mk _ ⟨p, hp⟩, rfl⟩

end NormalSurfaces.OrbitCount
