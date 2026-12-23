/-
Actions of the Temperley–Lieb algebra of diagrams with loop value two.
-/
import Canon.Lemmas.FoamCategories.Kirby.TLElements
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# Actions of the algebra of diagrams with loop value two

Elements of a ring satisfy the relations of the Temperley–Lieb algebra with loop value `2` if and
only if they carry an action of the algebra of diagrams.

## Main result

* `SharedLemmasB.TurnbackAction.tlElements_iff`.
-/

open FoamCat.Kirby TemperleyLiebB

namespace SharedLemmasB.TurnbackAction

/-- **Actions of diagrams.**  Elements of a ring satisfy the relations of the Temperley–Lieb algebra
with loop value `2` if and only if they are the images, under a homomorphism, of the diagrams with
one arc at the bottom and one at the top. -/
theorem tlElements_iff {A : Type*} [Ring A] {n : ℕ} {e : Fin n → A} :
    TLElements e ↔ ∃ φ : TL ℤ 2 (n + 1) →+* A,
      ∀ i : Fin n, φ (TL.gen ℤ 2 (i : ℕ) (Nat.succ_lt_succ i.2)) = e i := by
  constructor
  · intro he
    obtain ⟨φ, hφ⟩ := TL.exists_algHom_of_relations (k := ℤ) (δ := 2) (n := n + 1)
      (fun i => if hi : i < n then e ⟨i, hi⟩ else 0)
      (fun i hi => by
        rw [dif_pos (by omega : i < n), he.sq, two_smul, two_mul])
      (fun i j hi hj hij => by
        rw [dif_pos (by omega : i < n), dif_pos (by omega : j < n)]
        rcases hij with rfl | rfl
        · exact he.zigzag_left _ _ rfl
        · exact he.zigzag_right _ _ rfl)
      (fun i j hi hj hij => by
        rw [dif_pos (by omega : i < n), dif_pos (by omega : j < n)]
        exact he.comm _ _ hij)
    exact ⟨φ.toRingHom, fun i => (hφ i (Nat.succ_lt_succ i.2)).trans (dif_pos i.2)⟩
  · rintro ⟨φ, hφ⟩
    have h : ∀ i j : Fin n, (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 → e i * e j * e i = e i :=
      fun i j hij => by
        rw [← hφ i, ← hφ j, ← map_mul, ← map_mul, TL.gen_mul_gen_mul_gen _ _ _ _ hij]
    refine ⟨fun i => ?_, fun i j hij => h i j (Or.inl hij.symm),
      fun i j hij => h j i (Or.inr hij.symm), fun i j hij => ?_⟩
    · rw [← hφ i, ← map_mul, TL.gen_mul_self, Algebra.smul_def, map_ofNat, map_mul, map_ofNat]
    · rw [← hφ i, ← hφ j, ← map_mul, ← map_mul, TL.gen_mul_gen_comm _ _ _ hij]

end SharedLemmasB.TurnbackAction
