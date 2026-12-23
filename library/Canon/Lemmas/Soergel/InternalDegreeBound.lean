import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Tensor
import Canon.Soergel.ReducedHomology

/-!
# Lower bounds on the degrees of reduced homology

The Rouquier complex of a braid word vanishes in sufficiently negative internal degrees, so the
quantum degrees in which the reduced homology of the word is non-zero are bounded below.  Hence a
series in `q` formed from the ranks of its pieces is a Laurent series.

## Main results

* `Soergel.exists_rouquierEH_piece_eq_bot`: the internal degrees of the complex are bounded below.
* `Soergel.bddBelow_reducedPiece_ne_bot`: so are the quantum degrees of its reduced homology.
-/

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- Polynomials have no part of negative internal degree. -/
theorem regular_piece_eq_bot_of_neg {a : ℤ} (ha : a < 0) (b : ℤ) :
    (regular k n).piece a b = ⊥ := by
  change (if b = 0 then polyPiece k n a else ⊥) = ⊥
  rw [polyPiece_eq_bot_of_neg k n ha, ite_self]

/-- The bimodule `B i` starts in internal degree `-1`. -/
theorem soergel_piece_eq_bot_of_lt (i : Fin (n - 1)) {a : ℤ} (ha : a < -1) (b : ℤ) :
    (soergel k n i).piece a b = ⊥ := by
  change (if b = 0 then soergelPiece k n i (a + 1) else ⊥) = ⊥
  suffices h : soergelPiece k n i (a + 1) = ⊥ by rw [h, ite_self]
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨p, f, g, hf, hg, rfl⟩
  by_cases hp : p < 0
  · rw [polyPiece_eq_bot_of_neg k n hp] at hf
    rw [(Submodule.mem_bot k).mp hf, TensorProduct.zero_tmul]
  · rw [polyPiece_eq_bot_of_neg k n (by omega)] at hg
    rw [(Submodule.mem_bot k).mp hg, TensorProduct.tmul_zero]

/-- Bounds below on the internal degrees of two factors add up to one for their tensor product. -/
theorem tensor_piece_eq_bot_of_internal_lt (M N : BimoduleComplex k n) {c c' : ℤ}
    (hM : ∀ a b, a < c → M.piece a b = ⊥) (hN : ∀ a b, a < c' → N.piece a b = ⊥) {a : ℤ}
    (ha : a < c + c') (b : ℤ) : (M.tensor N).piece a b = ⊥ := by
  refine tensor_piece_eq_bot M N a b fun p q m m' hm hm' => ?_
  by_cases hp : p < c
  · rw [hM p q hp] at hm
    exact Or.inl hm
  · rw [hN (a - p) (b - q) (by omega)] at hm'
    exact Or.inr hm'

/-- The complex of one crossing vanishes in internal degrees below `-1`. -/
theorem crossing_piece_eq_bot (i : Fin (n - 1)) (s : Bool) {a : ℤ} (ha : a < -1) (b : ℤ) :
    (if s then positiveEH k n i else negativeEH k n i).piece a b = ⊥ := by
  cases s
  · change ((regular k n).piece (a - 1) (b - -1)).prod ((soergel k n i).piece a b) = ⊥
    rw [regular_piece_eq_bot_of_neg (by omega), soergel_piece_eq_bot_of_lt i ha,
      Submodule.prod_bot]
  · change ((soergel k n i).piece a b).prod ((regular k n).piece (a - -1) (b - 1)) = ⊥
    rw [regular_piece_eq_bot_of_neg (by omega), soergel_piece_eq_bot_of_lt i ha,
      Submodule.prod_bot]

/-- The internal degrees of the Rouquier complex of a braid word are bounded below. -/
theorem exists_rouquierEH_piece_eq_bot (w : List (Fin (n - 1) × Bool)) :
    ∃ c : ℤ, ∀ a b, a < c → (rouquierEH k n w).piece a b = ⊥ := by
  induction w with
  | nil => exact ⟨0, fun a b ha => regular_piece_eq_bot_of_neg ha b⟩
  | cons x w ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨-1 + c, fun a b ha => tensor_piece_eq_bot_of_internal_lt _ _
      (fun a b ha => crossing_piece_eq_bot x.1 x.2 ha b) hc ha b⟩

/-- A part at the base point whose internal degrees all lie below those of the complex is zero. -/
theorem basepointPiece_eq_bot_of_lt {M : BimoduleComplex k n} {c : ℤ}
    (hM : ∀ a b, a < c → M.piece a b = ⊥) (S : Finset (Fin n)) (r : Fin n) {a j b : ℤ}
    (h : a + 2 * j < c) : M.basepointPiece S r a j b = ⊥ := by
  have h' : M.koszulPiece S a j b = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun φ hφ => funext fun I => ?_
    have hI := ((M.mem_koszulPiece S).mp hφ I).1
    rw [hM _ b h] at hI
    exact hI
  have h0 : M.hochschildPiece S a j b = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨φ, hφ, rfl⟩
    change φ.1 ∈ M.koszulPiece S a j b at hφ
    rw [h', Submodule.mem_bot, Submodule.coe_eq_zero] at hφ
    subst hφ
    exact map_zero _
  refine (Submodule.eq_bot_iff _).mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  change v.1 ∈ (M.hochschildPiece S a j b).map
    (LinearMap.range (TwistedAction.hochschildX M S r)).mkQ at hv
  obtain ⟨u, hu, huv⟩ := hv
  rw [h0] at hu
  have hv0 : v = 0 := Subtype.ext (huv.symm.trans <| by
    rw [(Submodule.mem_bot k).mp hu]
    exact map_zero _)
  subst hv0
  exact map_zero _

/-- The quantum degrees in which the reduced homology of a braid word is non-zero are bounded
below. -/
theorem bddBelow_reducedPiece_ne_bot (w : List (Fin (n - 1) × Bool)) (r : Fin n) :
    BddBelow {q : ℤ | ∃ a t, reducedPiece k n w r a q t ≠ ⊥} := by
  obtain ⟨c, hc⟩ := exists_rouquierEH_piece_eq_bot (k := k) w
  refine ⟨c + n - 1, fun q ⟨a, t, hq⟩ => ?_⟩
  by_contra hlt
  exact hq <| by
    simp only [reducedPiece, iSup_eq_bot]
    exact fun a' j b _ hq' _ => basepointPiece_eq_bot_of_lt hc _ r (by omega)

end Soergel
