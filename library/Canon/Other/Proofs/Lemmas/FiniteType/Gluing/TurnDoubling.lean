import Canon.Other.Proofs.Lemmas.FiniteType.Associator.StrandCommute
import Canon.Other.Proofs.Lemmas.FiniteType.DoubledZigzag.Values
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.PartialFold

/-!
# Doubling a zigzag

Let three strands end in a turn, the middle one and an outer one joined, and read the regrouping
there on the joined strand and the third one: this gives a series on two strands for a cap and one
for a cup. Their product with the doubled value of a zigzag is the product of two zigzags side by
side. The proof inserts regroupings that are one at nested turns and drops capped pairs from
associators by pentagons.

## Main definitions

* `Canon.FiniteType.cupTurn`, `Canon.FiniteType.capTurn`: the regroupings read at a turn.
* `Canon.FiniteType.zigzagSeries`: the value of a zigzag on one upward strand.

## Main results

* `Canon.FiniteType.cupTurn_mul_capTurn_mul_pullStrands`
-/

noncomputable section

namespace Canon.FiniteType

open Gluing StrandBlocks HorizontalChordAlgebra ChordSeries

variable {R : Type*} [CommRing R] (Φ : FreeSeries R (Fin 2))

theorem isGluing_cupTurnPath :
    IsGluing (![[(0, false), (1, true)], [(2, true)]] : Fin 2 → List (Fin 3 × Bool)) :=
  fun s => by revert s; decide

theorem isGluing_capTurnPath :
    IsGluing (![[(1, true), (0, false)], [(2, true)]] : Fin 2 → List (Fin 3 × Bool)) :=
  fun s => by revert s; decide

theorem isGluing_zigzagPath :
    IsGluing (![[(0, true), (1, false), (2, true)]] : Fin 1 → List (Fin 3 × Bool)) :=
  fun s => by revert s; decide

/-- The regrouping at a cup of the first two of three strands, read on the joined strand and the
third. -/
def cupTurn : ChordSeries R 2 :=
  join isGluing_cupTurnPath (toChordSeries (assoc {0} {1} {2} Φ))

/-- The regrouping at a cap of the first two of three strands, read on the joined strand and the
third. -/
def capTurn : ChordSeries R 2 :=
  join isGluing_capTurnPath (toChordSeries (assoc {2} {1} {0} Φ))

/-- The zigzag: up the first strand, down the second and up the third, with a cap on the first two
above and a cup on the last two below. -/
def zigzagSeries : ChordSeries R 1 :=
  join isGluing_zigzagPath (toChordSeries (assoc {2} {1} {0} Φ))

variable {Φ}

/-- Joining moved strands is joining along the composed lists. -/
theorem join_extendStrands_of_comp {k l m : ℕ} {q : Fin l → List (Fin m × Bool)}
    {q' : Fin l → List (Fin k × Bool)} (hq : IsGluing q) (hq' : IsGluing q') (ι : Fin k ↪ Fin m)
    (h : ∀ c, Gluing.comp q (singlePieces ι) c = q' c)
    (x : ChordSeries R k) : join hq (extendStrands ι x) = join hq' x := by
  rw [← join_singlePieces, join_join]
  exact join_congr _ _ (funext h) x

/-- Pulling back an associator of three strands gives one of three blocks. -/
theorem pullStrands_assoc {n m : ℕ} (f : Fin n → Fin m) {i j k : Fin m}
    {A B C : Finset (Fin n)} (h : ∀ a, blockMap A B C a = blockMap {i} {j} {k} (f a))
    (Φ : FreeSeries R (Fin 2)) :
    pullStrands f (toChordSeries (assoc {i} {j} {k} Φ)) = toChordSeries (assoc A B C Φ) := by
  rw [pullStrands_toChordSeries f _ (fun _ => rfl), assoc, assoc, strandMapSeries_strandMapSeries]
  exact congrArg (fun g => toChordSeries (strandMapSeries g _)) (funext fun a => by simp [h a])

variable [Algebra ℚ R] (hΦ : IsDrinfeldSeries Φ)
include hΦ

/-- Nested caps: the regrouping at the inner cap read on the two sides is that at a cap on the
joined strand and a strand to its right. -/
theorem join_assoc_eq_capTurn
    (hq : IsGluing (![[(0, true)], [(1, true), (2, false)]] : Fin 2 → List (Fin 3 × Bool))) :
    join hq (toChordSeries (assoc {0} {1} {2} Φ)) = capTurn Φ := by
  let q₄ : Fin 2 → List (Fin 4 × Bool) := ![[(0, true), (3, false)], [(1, true), (2, false)]]
  have hq₄ : IsGluing q₄ := fun s => by revert s; decide
  let A : Finset (Fin 4) → Finset (Fin 4) → Finset (Fin 4) →
      gradedCompletion (degree R 4) := fun X Y Z => assoc X Y Z Φ
  let G : gradedCompletion (degree R 4) → ChordSeries R 2 := fun x =>
    join hq₄ (toChordSeries x)
  let ι₃ : Fin 3 ↪ Fin 4 := ⟨![0, 1, 2], by decide⟩
  let ι₂ : Fin 2 ↪ Fin 4 := ⟨![0, 1], by decide⟩
  let none₄ : Fin 0 ↪ Fin 4 := ⟨Fin.elim0, fun a => a.elim0⟩
  set ζ := join hq (toChordSeries (assoc {0} {1} {2} Φ))
  -- the pentagon
  have p := assoc_pentagon hΦ (A := ({3} : Finset (Fin 4))) (B := {0}) (C := {1}) (D := {2})
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hp : A {0} {1} {2} * A {3} {0, 1} {2} =
      A {3} {0} {1, 2} * (A {3, 0} {1} {2} * A {1} {0} {3}) := by
    have e : A {3} {0} {1} * A {1} {0} {3} = 1 :=
      assoc_mul_rev hΦ (by decide) (by decide) (by decide)
    calc _ = A {0} {1} {2} * A {3} ({0} ∪ {1}) {2} * (A {3} {0} {1} * A {1} {0} {3}) := by
          rw [e, mul_one]; rfl
      _ = A {3} {0} ({1} ∪ {2}) * A ({3} ∪ {0}) {1} {2} * A {1} {0} {3} := by
          rw [← mul_assoc]; exact congrArg (· * _) p
      _ = _ := by rw [mul_assoc]; rfl
  -- its left side
  have hfold : join (isGluing_foldTurn (s := ((1 : Fin 4), true)) (t := (2, false)) (by decide))
      (toChordSeries (A {0} {1} {2})) = extendStrands ι₂ ζ := by
    rw [show toChordSeries (A {0} {1} {2}) = extendStrands ι₃ (toChordSeries (assoc {0} {1} {2} Φ))
        from (DoubledZigzag.extendStrands_assoc Φ ι₃ (by decide)).symm,
      ← join_singlePieces ι₂, ChordSeries.join_join]
    exact join_extendStrands_of_comp _ _ ι₃ (by decide) _
  have hcomm : Commute (extendStrands ι₂ ζ) (toChordSeries (A {3} {0, 1} {2})) := by
    rw [show toChordSeries (A {3} {0, 1} {2}) =
      pullStrands (![1, 1, 2, 0] : Fin 4 → Fin 3) (toChordSeries (assoc {0} {1} {2} Φ)) from
      (pullStrands_assoc _ (by decide) Φ).symm]
    exact commute_extendStrands_pullStrands _ ι₂ 1 (by decide) ζ _
  have hrho : CongrMod (slideSubmodule 0 3 ⊔ slideSubmodule 1 2) (A {3} {0, 1} {2}) 1 := by
    rw [slideSubmodule_comm 0 3, slideSubmodule_comm 1 2]
    exact congrMod_strandMapSeries_one hΦ (a := 3) (b := 2) (a' := 0) (b' := 1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (i := 0) (j := 2) (l := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hleft : G (A {0} {1} {2} * A {3} {0, 1} {2}) = ζ := by
    simp only [G, map_mul]
    rw [← join_mul_foldTurn hq₄ (c := 1) (L₁ := []) (L₂ := []) (a := 1) (b := 2) rfl (by decide),
      hfold, hcomm.eq]
    have h := join_capCongr₂ hq₄ (c := 0) (c' := 1) (L₁ := []) (L₂ := []) (L₁' := [])
      (L₂' := []) (a := 0) (a' := 3) (b := 1) (b' := 2) rfl rfl (ι := none₄) (fun s => s.elim0)
      hrho 1 (extendStrands ι₂ ζ)
    rw [map_one, one_mul, map_one, one_mul] at h
    rw [h, one_mul, join_extendStrands_of_comp hq₄ (q' := ![[(0, true)], [(1, true)]])
      (fun s => by revert s; decide) ι₂ (by decide)]
    exact (join_eq_extendStrands _ (Function.Embedding.refl _) (by decide)
      (fun c hc => absurd rfl (hc c)) ζ).trans (extendStrands_refl ζ)
  -- its right side
  have erase : ∀ {a b : Fin 4} {c : Fin 2}, q₄ c = [] ++ (a, true) :: (b, false) :: [] →
      ∀ x y, CongrMod (slideSubmodule a b) x y → ∀ w, G (x * w) = G (y * w) := by
    intro a b c hc x y hxy w
    have h := join_capCongr hq₄ hc (ι := none₄) (fun s => s.elim0) (fun s => s.elim0) hxy 1
      (toChordSeries w)
    rw [map_one, one_mul, one_mul] at h
    simpa [G, map_mul] using h
  have h₁ : CongrMod (slideSubmodule 1 2) (A {3} {0} {1, 2}) 1 := by
    rw [← assoc_empty_right hΦ (A := ({3} : Finset (Fin 4))) (B := ({0} : Finset (Fin 4)))]
    exact congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
  have h₂ : CongrMod (slideSubmodule 0 3) (A {3, 0} {1} {2}) 1 := by
    rw [← assoc_empty_left hΦ (B := ({1} : Finset (Fin 4))) (C := ({2} : Finset (Fin 4)))]
    exact congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hright : G (A {3} {0} {1, 2} * (A {3, 0} {1} {2} * A {1} {0} {3})) = capTurn Φ := by
    rw [erase (c := 1) rfl _ _ h₁, one_mul, erase (c := 0) rfl _ _ h₂, one_mul]
    let ι : Fin 3 ↪ Fin 4 := ⟨![1, 0, 3], by decide⟩
    let π : Fin 3 ↪ Fin 3 := ⟨![2, 1, 0], by decide⟩
    have hq' : IsGluing (![[(1, true), (2, false)], [(0, true)]] :
        Fin 2 → List (Fin 3 × Bool)) := fun s => by revert s; decide
    simp only [G, capTurn, A]
    rw [show toChordSeries (assoc ({1} : Finset (Fin 4)) {0} {3} Φ) =
        extendStrands ι (toChordSeries (assoc {0} {1} {2} Φ)) from
        (DoubledZigzag.extendStrands_assoc Φ ι (by decide)).symm,
      show toChordSeries (assoc ({2} : Finset (Fin 3)) {1} {0} Φ) =
        extendStrands π (toChordSeries (assoc {0} {1} {2} Φ)) from
        (DoubledZigzag.extendStrands_assoc Φ π (by decide)).symm,
      join_extendStrands_of_comp hq₄ hq' ι (by decide),
      join_extendStrands_of_comp isGluing_capTurnPath hq' π
        (by decide)]
  rw [← hleft, ← hright, hp]

/-- Two zigzags side by side, from the regroupings between two nested caps and two nested
cups. -/
theorem join_nestedTurns {q : Fin 2 → List (Fin 6 × Bool)}
    (hq' : q = ![[(0, true), (3, false), (4, true)], [(1, true), (2, false), (5, true)]])
    (hq : IsGluing q) :
    join hq (toChordSeries (assoc {0} {1} {2} Φ * assoc {3} {2} {0, 1} Φ *
        assoc {4, 5} {2, 3} {0, 1} Φ * assoc {4, 5} {3} {2} Φ * assoc {3} {4} {5} Φ)) =
      extendStrands ⟨![0], fun a b _ => Subsingleton.elim a b⟩ (zigzagSeries Φ) *
        extendStrands ⟨![1], fun a b _ => Subsingleton.elim a b⟩ (zigzagSeries Φ) := by
  subst hq'
  let A : Finset (Fin 6) → Finset (Fin 6) → Finset (Fin 6) →
      gradedCompletion (degree R 6) := fun X Y Z => assoc X Y Z Φ
  let G : gradedCompletion (degree R 6) → ChordSeries R 2 := fun x => join hq (toChordSeries x)
  have hrev : ∀ X Y Z, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z → A X Y Z * A Z Y X = 1 :=
    fun X Y Z h => assoc_mul_rev hΦ h.1 h.2.1 h.2.2
  -- regrouping
  have p₁ : A {3} {2} {0, 1} * A {4, 5} {2, 3} {0, 1} * A {4, 5} {3} {2} =
      A {4, 5} {3} {0, 1, 2} * A {3, 4, 5} {2} {0, 1} := by
    have h := assoc_pentagon hΦ (A := ({4, 5} : Finset (Fin 6))) (B := {3}) (C := {2})
      (D := {0, 1}) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h
  have p₂ : A {0} {1} {2} * A {3, 4, 5} {2} {0, 1} =
      A {3, 4, 5} {1, 2} {0} * (A {3, 4, 5} {2} {1} * A {0} {1} {2, 3, 4, 5}) := by
    have h := assoc_pentagon hΦ (A := ({3, 4, 5} : Finset (Fin 6))) (B := {2}) (C := {1})
      (D := {0}) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc _ = A {0} {1} {2} * (A {3, 4, 5} {2} ({1} ∪ {0}) * A ({3, 4, 5} ∪ {2}) {1} {0}) *
          A {0} {1} {2, 3, 4, 5} := by
          rw [mul_assoc, mul_assoc (A {3, 4, 5} {2} ({1} ∪ {0})),
            show A ({3, 4, 5} ∪ {2}) {1} {0} * A {0} {1} {2, 3, 4, 5} = 1 from
              hrev ({3, 4, 5} ∪ {2}) {1} {0} (by decide), mul_one]
          rfl
      _ = A {0} {1} {2} * (A {2} {1} {0} * A {3, 4, 5} ({2} ∪ {1}) {0} * A {3, 4, 5} {2} {1}) *
          A {0} {1} {2, 3, 4, 5} := congrArg (fun z => _ * z * _) h.symm
      _ = _ := by
          simp only [← mul_assoc]
          rw [hrev _ _ _ (by decide), one_mul]
          rfl
  have p₃ : A {4, 5} {3} {0} * A {3} {4} {5} =
      A {0, 3} {4} {5} * (A {4} {3} {0} * A {5} {3, 4} {0}) := by
    have h := assoc_pentagon hΦ (A := ({5} : Finset (Fin 6))) (B := {4}) (C := {3})
      (D := {0}) (by decide) (by decide) (by decide) (by decide) (by decide)
    calc _ = A {0, 3} {4} {5} * (A {5} {4} ({3} ∪ {0}) * A ({5} ∪ {4}) {3} {0}) *
          A {3} {4} {5} := by
          rw [← mul_assoc (A {0, 3} {4} {5}),
            show A {0, 3} {4} {5} * A {5} {4} ({3} ∪ {0}) = 1 from
              hrev _ _ _ (by decide), one_mul]
          rfl
      _ = A {0, 3} {4} {5} * (A {4} {3} {0} * A {5} ({4} ∪ {3}) {0} * A {5} {4} {3}) *
          A {3} {4} {5} := congrArg (fun z => _ * z * _) h.symm
      _ = _ := by
          simp only [mul_assoc]
          rw [show A {5} {4} {3} * A {3} {4} {5} = 1 from hrev _ _ _ (by decide), mul_one]
          rfl
  have c₁ : Commute (A {0} {1} {2}) (A {4, 5} {3} {0, 1, 2}) :=
    commute_assoc_of_mem (S := {0, 1, 2}) (assoc_mem_seriesInside (by decide) (by decide)
      (by decide)) (.inr (.inr le_rfl)) (by decide) (by decide) (by decide)
  have c₂ : Commute (A {3} {4} {5}) (A {3, 4, 5} {2} {0, 1}) :=
    commute_assoc_of_mem (S := {3, 4, 5}) (assoc_mem_seriesInside (by decide) (by decide)
      (by decide)) (.inl le_rfl) (by decide) (by decide) (by decide)
  have c₃ : Commute (A {0} {1} {2}) (A {3} {4} {5}) :=
    commute_of_disjoint (S := {0, 1, 2}) (T := {3, 4, 5})
      (assoc_mem_seriesInside (by decide) (by decide) (by decide))
      (assoc_mem_seriesInside (by decide) (by decide) (by decide)) (by decide)
  have e : A {0} {1} {2} * A {3} {2} {0, 1} * A {4, 5} {2, 3} {0, 1} * A {4, 5} {3} {2} *
      A {3} {4} {5} = A {4, 5} {3} {0, 1, 2} * A {3} {4} {5} *
        (A {3, 4, 5} {1, 2} {0} * (A {3, 4, 5} {2} {1} * A {0} {1} {2, 3, 4, 5})) := by
    calc _ = A {0} {1} {2} * (A {3} {2} {0, 1} * A {4, 5} {2, 3} {0, 1} * A {4, 5} {3} {2}) *
          A {3} {4} {5} := by simp only [mul_assoc]
      _ = A {4, 5} {3} {0, 1, 2} * A {0} {1} {2} * (A {3} {4} {5} * A {3, 4, 5} {2} {0, 1}) := by
          rw [p₁, c₂.eq, ← c₁.eq]
          simp only [mul_assoc]
      _ = A {4, 5} {3} {0, 1, 2} * A {3} {4} {5} * (A {0} {1} {2} * A {3, 4, 5} {2} {0, 1}) := by
          rw [mul_assoc (A {4, 5} {3} {0, 1, 2}), ← mul_assoc (A {0} {1} {2}), c₃.eq]
          simp only [mul_assoc]
      _ = _ := by rw [p₂]
  -- the turns
  let none₆ : Fin 0 ↪ Fin 6 := ⟨Fin.elim0, fun a => a.elim0⟩
  have top : ∀ {a b : Fin 6} {c : Fin 2} {L₁ L₂ : List (Fin 6 × Bool)},
      (![[(0, true), (3, false), (4, true)], [(1, true), (2, false), (5, true)]] :
        Fin 2 → List (Fin 6 × Bool)) c = L₁ ++ (a, true) :: (b, false) :: L₂ →
      ∀ {x y}, CongrMod (slideSubmodule a b) x y → ∀ w, G (x * w) = G (y * w) := by
    intro a b c L₁ L₂ hc x y hxy w
    have h := join_capCongr hq hc (ι := none₆) (fun s => s.elim0) (fun s => s.elim0) hxy 1
      (toChordSeries w)
    rw [map_one, one_mul, one_mul] at h
    simpa [G, map_mul] using h
  have bottom : ∀ {a b : Fin 6} {c : Fin 2} {L₁ L₂ : List (Fin 6 × Bool)},
      (![[(0, true), (3, false), (4, true)], [(1, true), (2, false), (5, true)]] :
        Fin 2 → List (Fin 6 × Bool)) c = L₁ ++ (a, false) :: (b, true) :: L₂ →
      ∀ {x y}, CongrMod (slideSubmodule a b) x y →
        ∀ w, G (w * antipodeSeries x) = G (w * antipodeSeries y) := by
    intro a b c L₁ L₂ hc x y hxy w
    have h := join_cupCongr hq hc (ι := none₆) (fun s => s.elim0) (fun s => s.elim0) hxy
      (toChordSeries w) 1
    rw [map_one, mul_one, mul_one] at h
    simpa [G, map_mul] using h
  -- the bottom
  have b₁ : ∀ w, G (w * A {0} {1} {2, 3, 4, 5}) = G w := fun w => by
    have h₁ : CongrMod (slideSubmodule 3 4) (A {2, 3, 4, 5} {1} {0}) (A {2, 5} {1} {0}) :=
      congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₂ : CongrMod (slideSubmodule 2 5) (A {2, 5} {1} {0}) 1 := by
      rw [← assoc_empty_left hΦ (B := ({1} : Finset (Fin 6))) (C := ({0} : Finset (Fin 6)))]
      exact congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    have := (bottom (c := 0) (L₁ := [(0, true)]) (L₂ := []) rfl h₁ w).trans
      (bottom (c := 1) (L₁ := [(1, true)]) (L₂ := []) rfl h₂ w)
    rwa [antipodeSeries_one, mul_one, antipodeSeries_assoc hΦ (by decide) (by decide) (by decide)]
      at this
  have b₂ : ∀ w, G (w * A {3, 4, 5} {2} {1}) = G (w * A {5} {2} {1}) := fun w => by
    have h₁ : CongrMod (slideSubmodule 3 4) (A {1} {2} {3, 4, 5}) (A {1} {2} {5}) :=
      congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    have := bottom (c := 0) (L₁ := [(0, true)]) (L₂ := []) rfl h₁ w
    rwa [antipodeSeries_assoc hΦ (by decide) (by decide) (by decide),
      antipodeSeries_assoc hΦ (by decide) (by decide) (by decide)] at this
  have b₃ : ∀ w, G (w * (A {5} {3, 4} {0} * A {5} {2} {1})) = G (w * A {5} {2} {1}) := fun w => by
    have h₀ : CongrMod (slideSubmodule 3 4) (A {0} {3, 4} {5}) 1 := by
      rw [← assoc_empty_middle hΦ (A := ({0} : Finset (Fin 6))) (C := ({5} : Finset (Fin 6)))]
      exact congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    have := bottom (c := 0) (L₁ := [(0, true)]) (L₂ := []) rfl (h₀.mul_left (w := A {1} {2} {5})
      fun k _ hz => avoiding_mul_mem_relatorSpan (assoc_mem_seriesInside (S := avoiding 3 4)
        (by decide) (by decide) (by decide) k) hz) w
    rwa [antipodeSeries_mul, antipodeSeries_mul, antipodeSeries_one, one_mul,
      antipodeSeries_assoc hΦ (by decide) (by decide) (by decide),
      antipodeSeries_assoc hΦ (by decide) (by decide) (by decide)] at this
  -- the top
  have t₁ : ∀ w, G (A {4, 5} {3} {0, 1, 2} * A {3} {4} {5} * (A {3, 4, 5} {1, 2} {0} * w)) =
      G (A {4, 5} {3} {0} * A {3} {4} {5} * w) := fun w => by
    have h₁ : CongrMod (slideSubmodule 1 2) (A {4, 5} {3} {0, 1, 2}) (A {4, 5} {3} {0}) :=
      congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    have h₂ : CongrMod (slideSubmodule 1 2) (A {3, 4, 5} {1, 2} {0}) 1 := by
      rw [← assoc_empty_middle hΦ (A := ({3, 4, 5} : Finset (Fin 6)))
        (C := ({0} : Finset (Fin 6)))]
      exact congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hin : A {4, 5} {3} {0} * A {3} {4} {5} ∈ seriesInside (R := R) (avoiding 1 2) :=
      mul_mem (assoc_mem_seriesInside (by decide) (by decide) (by decide))
        (assoc_mem_seriesInside (by decide) (by decide) (by decide))
    rw [mul_assoc (A {4, 5} {3} {0, 1, 2}), top (c := 1) (L₁ := []) (L₂ := [(5, true)]) rfl h₁,
      ← mul_assoc (A {4, 5} {3} {0}), ← mul_assoc (A {4, 5} {3} {0} * A {3} {4} {5}),
      top (c := 1) (L₁ := []) (L₂ := [(5, true)]) rfl (h₂.mul_left
        fun k _ hz => avoiding_mul_mem_relatorSpan (hin k) hz), mul_one]
  have t₂ : ∀ w, G (A {0, 3} {4} {5} * w) = G w := fun w => by
    have h : CongrMod (slideSubmodule 0 3) (A {0, 3} {4} {5}) 1 := by
      rw [← assoc_empty_left hΦ (B := ({4} : Finset (Fin 6))) (C := ({5} : Finset (Fin 6)))]
      exact congrMod_assoc_erase Φ (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [top (c := 0) (L₁ := []) (L₂ := [(4, true)]) rfl h, one_mul]
  have hG : G (A {0} {1} {2} * A {3} {2} {0, 1} * A {4, 5} {2, 3} {0, 1} * A {4, 5} {3} {2} *
      A {3} {4} {5}) = G (A {4} {3} {0} * A {5} {2} {1}) := by
    rw [e, ← mul_assoc _ _ (A {3, 4, 5} {2} {1} * _), ← mul_assoc _ (A {3, 4, 5} {2} {1}), b₁,
      b₂, mul_assoc _ (A {3, 4, 5} {1, 2} {0}), t₁, p₃, mul_assoc (A {0, 3} {4} {5}), t₂,
      mul_assoc (A {4} {3} {0}), b₃]
  refine hG.trans ?_
  -- two zigzags
  let ι₀ : Fin 1 ↪ Fin 2 := ⟨![0], fun a b _ => Subsingleton.elim a b⟩
  let ι₁ : Fin 1 ↪ Fin 2 := ⟨![1], fun a b _ => Subsingleton.elim a b⟩
  let κ₀ : Fin 3 ↪ Fin 6 := ⟨![0, 3, 4], by decide⟩
  let κ₁ : Fin 3 ↪ Fin 6 := ⟨![1, 2, 5], by decide⟩
  let π : Fin 3 ↪ Fin 3 := ⟨![2, 1, 0], by decide⟩
  set Z := toChordSeries (assoc ({2} : Finset (Fin 3)) {1} {0} Φ) with hZ
  have hsingle : ∀ (κ : Fin 3 ↪ Fin 6),
      (∀ a i, blockMap {κ 2} {κ 1} {κ 0} a = some i ↔ (π.trans κ) i = a) →
      toChordSeries (A {κ 2} {κ 1} {κ 0}) = extendStrands κ Z := fun κ hκ => by
    rw [hZ, show toChordSeries (assoc ({2} : Finset (Fin 3)) {1} {0} Φ) =
      extendStrands π (toChordSeries (assoc {0} {1} {2} Φ)) from
        (DoubledZigzag.extendStrands_assoc Φ π (by decide)).symm,
      extendStrands_extendStrands π κ (π.trans κ) fun _ => rfl]
    exact (DoubledZigzag.extendStrands_assoc Φ (π.trans κ) hκ).symm
  have hzig : ∀ (ι : Fin 1 ↪ Fin 2) {q₁ : Fin 2 → List (Fin 3 × Bool)} (hq₁ : IsGluing q₁),
      (∀ c, Gluing.comp (singlePieces ι) ![[(0, true), (1, false), (2, true)]] c = q₁ c) →
      extendStrands ι (zigzagSeries Φ) = join hq₁ Z := by
    intro ι q₁ hq₁ h
    rw [← join_singlePieces, zigzagSeries, ChordSeries.join_join]
    exact join_congr _ _ (funext h) Z
  have hq₀ : IsGluing (![[(0, true), (1, false), (2, true)], []] :
      Fin 2 → List (Fin 3 × Bool)) := fun s => by revert s; decide
  have hq₁ : IsGluing (![[], [(0, true), (1, false), (2, true)]] :
      Fin 2 → List (Fin 3 × Bool)) := fun s => by revert s; decide
  rw [hzig ι₀ hq₀ (by decide), hzig ι₁ hq₁ (by decide),
    join_mul_join hq₀ hq₁ hq κ₀ κ₁ (by decide) (by decide)]
  simp only [G, map_mul]
  rw [← hsingle κ₀ (by decide), ← hsingle κ₁ (by decide)]
  rfl

/-- The regroupings at a cup and at a cap times the doubled zigzag are two zigzags side by
side. -/
theorem cupTurn_mul_capTurn_mul_pullStrands :
    cupTurn Φ * capTurn Φ * pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (zigzagSeries Φ) =
      extendStrands ⟨![0], fun a b _ => Subsingleton.elim a b⟩ (zigzagSeries Φ) *
        extendStrands ⟨![1], fun a b _ => Subsingleton.elim a b⟩ (zigzagSeries Φ) := by
  let q₆ : Fin 2 → List (Fin 6 × Bool) :=
    ![[(0, true), (3, false), (4, true)], [(1, true), (2, false), (5, true)]]
  have hq₆ : IsGluing q₆ := fun s => by revert s; decide
  let A : Finset (Fin 6) → Finset (Fin 6) → Finset (Fin 6) →
      gradedCompletion (degree R 6) := fun X Y Z => assoc X Y Z Φ
  let none₆ : Fin 0 ↪ Fin 6 := ⟨Fin.elim0, fun a => a.elim0⟩
  let κ₀ : Fin 2 ↪ Fin 6 := ⟨![0, 1], by decide⟩
  let κ₂ : Fin 2 ↪ Fin 6 := ⟨![4, 5], by decide⟩
  set X := toChordSeries (A {4, 5} {2, 3} {0, 1})
  -- the doubled zigzag
  have hpull : X = pullStrands (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3)
      (toChordSeries (assoc {2} {1} {0} Φ)) := (pullStrands_assoc _ (by decide) Φ).symm
  have hX : join hq₆ X = pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (zigzagSeries Φ) := by
    rw [hpull, zigzagSeries]
    exact (ChordSeries.pullStrands_join isGluing_zigzagPath (κ := ![0, 3, 4]) (μ := ![1, 2, 5])
      (f := ![0, 0, 1, 1, 2, 2]) (by decide) hq₆ _).symm
  -- the folded regroupings
  let ι₀ : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide⟩
  let ι₂ : Fin 3 ↪ Fin 6 := ⟨![3, 4, 5], by decide⟩
  have hfold₀ : join (isGluing_foldTurn (s := ((1 : Fin 6), true)) (t := (2, false)) (by decide))
      (toChordSeries (A {0} {1} {2})) = extendStrands κ₀ (capTurn Φ) := by
    have hq : IsGluing (![[(0, true)], [(1, true), (2, false)]] : Fin 2 → List (Fin 3 × Bool)) :=
      fun s => by revert s; decide
    rw [← join_assoc_eq_capTurn hΦ hq,
      show toChordSeries (A {0} {1} {2}) = extendStrands ι₀
        (toChordSeries (assoc {0} {1} {2} Φ)) from
        (DoubledZigzag.extendStrands_assoc Φ ι₀ (by decide)).symm,
      ← join_singlePieces κ₀, ChordSeries.join_join]
    exact join_extendStrands_of_comp _ _ _ (by decide) _
  have hfold₂ : join (isGluing_foldCup (a := (3 : Fin 6)) (b := 4) (by decide))
      (toChordSeries (A {3} {4} {5})) = extendStrands κ₂ (cupTurn Φ) := by
    rw [show toChordSeries (A {3} {4} {5}) = extendStrands ι₂
        (toChordSeries (assoc {0} {1} {2} Φ)) from
        (DoubledZigzag.extendStrands_assoc Φ ι₂ (by decide)).symm,
      ← join_singlePieces κ₂, cupTurn, ChordSeries.join_join]
    exact join_extendStrands_of_comp _ _ _ (by decide) _
  set e₀ := extendStrands κ₀ (capTurn Φ)
  set e₂ := extendStrands κ₂ (cupTurn Φ)
  -- nested turns
  have hrho₁ : CongrMod (slideSubmodule 0 3 ⊔ slideSubmodule 1 2) (A {3} {2} {0, 1}) 1 := by
    rw [slideSubmodule_comm 0 3, slideSubmodule_comm 1 2]
    exact congrMod_strandMapSeries_one hΦ (a := 3) (b := 2) (a' := 0) (b' := 1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have hrho₂ : CongrMod (slideSubmodule 3 4 ⊔ slideSubmodule 2 5) (A {2} {3} {4, 5}) 1 :=
    congrMod_strandMapSeries_one hΦ (a := 3) (b := 2) (a' := 4) (b' := 5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (i := 1) (j := 0) (l := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)
  have top : ∀ w, join hq₆ (toChordSeries (A {3} {2} {0, 1}) * w) = join hq₆ w := fun w => by
    have h := join_capCongr₂ hq₆ (c := 0) (c' := 1) (L₁ := []) (L₂ := [(4, true)]) (L₁' := [])
      (L₂' := [(5, true)]) (a := 0) (a' := 3) (b := 1) (b' := 2) rfl rfl (ι := none₆)
      (fun s => s.elim0) hrho₁ 1 w
    simpa using h
  have bottom : ∀ w, join hq₆ (w * toChordSeries (A {4, 5} {3} {2})) = join hq₆ w := fun w => by
    have h := join_cupCongr₂ hq₆ (c := 0) (c' := 1) (L₁ := [(0, true)]) (L₂ := [])
      (L₁' := [(1, true)]) (L₂' := []) (a := 3) (a' := 4) (b := 2) (b' := 5) rfl rfl
      (ι := none₆) (fun s => s.elim0) hrho₂ w 1
    rw [antipodeSeries_assoc hΦ (by decide) (by decide) (by decide)] at h
    simpa using h
  have c₁ : Commute e₀ (toChordSeries (A {3} {2} {0, 1})) := by
    rw [show toChordSeries (A {3} {2} {0, 1}) = pullStrands (![0, 0, 1, 2, 3, 3] : Fin 6 → Fin 4)
      (toChordSeries (assoc {2} {1} {0} Φ)) from (pullStrands_assoc _ (by decide) Φ).symm]
    exact commute_extendStrands_pullStrands _ κ₀ 0 (by decide) _ _
  have c₂ : Commute e₂ (toChordSeries (A {4, 5} {3} {2})) := by
    rw [show toChordSeries (A {4, 5} {3} {2}) = pullStrands (![3, 3, 0, 1, 2, 2] : Fin 6 → Fin 4)
      (toChordSeries (assoc {2} {1} {0} Φ)) from (pullStrands_assoc _ (by decide) Φ).symm]
    exact commute_extendStrands_pullStrands _ κ₂ 2 (by decide) _ _
  have c₃ : Commute e₀ X := hpull ▸ commute_extendStrands_pullStrands _ κ₀ 0 (by decide) _ _
  have c₄ : Commute e₂ X := hpull ▸ commute_extendStrands_pullStrands _ κ₂ 2 (by decide) _ _
  have c₅ : Commute e₀ e₂ := commute_extendStrands_of_disjoint _ _ (by decide) _ _
  have hfirst : ∀ s, ∃ L, q₆ (Function.Embedding.refl _ s) = (κ₀ s, true) :: L := fun s =>
    ⟨(![[(3, false), (4, true)], [(2, false), (5, true)]] : Fin 2 → List (Fin 6 × Bool)) s,
      by revert s; decide⟩
  have hlast : ∀ s, ∃ L, q₆ (Function.Embedding.refl _ s) = L ++ [(κ₂ s, true)] := fun s =>
    ⟨(![[(0, true), (3, false)], [(1, true), (2, false)]] : Fin 2 → List (Fin 6 × Bool)) s,
      by revert s; decide⟩
  -- both readings of the regroupings
  have h := join_nestedTurns hΦ (q := q₆) rfl hq₆
  simp only [map_mul] at h
  rw [mul_assoc (toChordSeries (assoc {0} {1} {2} Φ) * _ * _ : ChordSeries R 6)] at h
  rw [← h, mul_assoc _ (capTurn Φ),
    (show Commute (capTurn Φ) (pullStrands (fun _ : Fin 2 => (0 : Fin 1)) (zigzagSeries Φ)) by
      have := commute_extendStrands_pullStrands (R := R) (fun _ : Fin 2 => (0 : Fin 1))
        (Function.Embedding.refl _) 0 (fun _ => rfl) (capTurn Φ) (zigzagSeries Φ)
      rwa [extendStrands_refl] at this).eq, ← hX,
    ← extendStrands_refl (cupTurn Φ), ← extendStrands_refl (capTurn Φ),
    ← join_mul_extendStrands hq₆ κ₀ (Function.Embedding.refl _) hfirst,
    ← join_extendStrands_mul hq₆ κ₂ (Function.Embedding.refl _) hlast]
  symm
  calc join hq₆ (toChordSeries (A {0} {1} {2}) * toChordSeries (A {3} {2} {0, 1}) * X *
        (toChordSeries (A {4, 5} {3} {2}) * toChordSeries (A {3} {4} {5})))
      = join hq₆ (toChordSeries (A {3} {2} {0, 1}) * (e₀ * (X *
          (toChordSeries (A {4, 5} {3} {2}) * toChordSeries (A {3} {4} {5}))))) := by
        rw [mul_assoc (toChordSeries (A {0} {1} {2})), mul_assoc (toChordSeries (A {0} {1} {2})),
          ← join_mul_foldTurn hq₆ (c := 1) (L₁ := []) (L₂ := [(5, true)]) (a := 1) (b := 2) rfl
            (by decide), hfold₀]
        simp only [mul_assoc]
        rw [← mul_assoc e₀, c₁.eq, mul_assoc]
    _ = join hq₆ (e₀ * X * toChordSeries (A {4, 5} {3} {2}) *
          toChordSeries (A {3} {4} {5})) := by
        rw [top]
        simp only [mul_assoc]
    _ = join hq₆ (e₀ * X * e₂ * toChordSeries (A {4, 5} {3} {2})) := by
        rw [← join_mul_foldCup hq₆ (c := 0) (L₁ := [(0, true)]) (L₂ := []) (a := 3) (b := 4) rfl
          (by decide), hfold₂, mul_assoc, c₂.symm.eq, ← mul_assoc]
    _ = join hq₆ (e₀ * X * e₂) := bottom _
    _ = join hq₆ (e₂ * (X * e₀)) := by
        rw [c₃.eq, mul_assoc, c₅.eq, ← mul_assoc, ← c₄.eq, mul_assoc]

end Canon.FiniteType

end
