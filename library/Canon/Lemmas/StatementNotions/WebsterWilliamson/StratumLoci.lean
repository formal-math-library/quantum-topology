import Canon.Lemmas.StatementNotions.WebsterWilliamson.CoordinateLoci
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.Matrices
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas

/-!
# The strata in the spectrum of the coordinate ring of a closed braid

The space of a closed braid is an open subset of an affine space, and the entries below the diagonal
of the matrices of the crossings are coordinates on it. So the dimensions of the strata are known.

## Main results

* `WebsterWilliamson.topologicalKrullDim_stratum`
-/

open Matrix Soergel StatementNotions.WebsterWilliamson.Reduction

namespace WebsterWilliamson

open braidStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem card_letterBlocks (i : Fin (n - 1)) :
    Nat.card {x : Fin n × Fin n // letterBlocks i x.1 = letterBlocks i x.2} = n + 2 := by
  have h := (lo_lt_hi i).ne
  have h' : ({x | letterBlocks i x.1 = letterBlocks i x.2} : Finset (Fin n × Fin n)) =
      insert (lo n i, hi n i) (insert (hi n i, lo n i) Finset.univ.diag) := by
    ext ⟨p, q⟩
    simp only [letterBlocks, Finset.mem_insert, Finset.mem_diag, Prod.mk.injEq]
    grind
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h', Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.diag_card, Finset.card_univ, Fintype.card_fin] <;>
    simp [h, h.symm]

/-- The dimension of the space of a closed braid. -/
theorem card_place : Nat.card (Place w) = w.length * (n + 2) + n := by
  let p (a : Fin (w.length + 1)) (x : Fin n × Fin n) : Prop :=
    levelBlocks w a x.1 = levelBlocks w a x.2
  have h₁ (a : Fin w.length) : Nat.card {x // p a.castSucc x} = n + 2 := by
    simp only [p, levelBlocks, Fin.lastCases_castSucc]
    exact card_letterBlocks _
  have h₂ : Nat.card {x // p (Fin.last _) x} = n := by
    have h : ({x | x.1 = x.2} : Finset (Fin n × Fin n)) = Finset.univ.diag := by ext; simp
    simp only [p, levelBlocks, Fin.lastCases_last, id]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, h, Finset.diag_card, Finset.card_univ,
      Fintype.card_fin]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Nat.card_sigma, Fin.sum_univ_castSucc]
  simp_rw [h₁, h₂]
  simp

theorem levelBlocks_hi (a : Fin w.length) :
    levelBlocks w a.castSucc (hi n (w.get a).1) = levelBlocks w a.castSucc (lo n (w.get a).1) := by
  simp [levelBlocks, letterBlocks]

/-- The place of the entry below the diagonal of the matrix of a crossing. -/
def entryPlace (a : Fin w.length) : Place w :=
  ⟨(a.castSucc, hi n (w.get a).1, lo n (w.get a).1), levelBlocks_hi a⟩

theorem injective_entryPlace : Function.Injective (entryPlace (w := w)) := fun _ _ h ↦
  Fin.castSucc_injective _ congr(($h).1.1)

variable {k : Type} [Field k]

theorem entry_universalPoint (a : Fin w.length) :
    entry a (universalPoint w k) = coordinate k (entryPlace a) :=
  dif_pos (levelBlocks_hi a)

/-- Every stratum has a point with coordinates in `k`. -/
theorem exists_eval (J : Finset (Fin w.length)) : ∃ v : Place w → k,
    (∀ a, v (entryPlace a) = 0 ↔ a ∈ J) ∧ MvPolynomial.eval v (determinant w k) ≠ 0 := by
  classical
  let v (i : Place w) : k := if i.1.2.1 = i.1.2.2 then 1 else
    if ∃ a ∉ J, entryPlace a = i then 1 else 0
  refine ⟨v, fun a ↦ ?_, ?_⟩
  · have h : (entryPlace a).1.2.1 ≠ (entryPlace a).1.2.2 := (lo_lt_hi _).ne'
    simp [v, h, injective_entryPlace.eq_iff]
  · rw [← isUnit_iff_ne_zero, isUnit_map_determinant]
    intro a
    rw [det_of_isLowerTriangular]
    · simp [blockMatrix, v]
    · intro p q hpq
      have hpq : p < q := hpq
      have h (i : Place w) (hi : i.1.2 = (p, q)) : v i = 0 := by
        have h₁ : i.1.2.1 ≠ i.1.2.2 := by simpa [hi] using hpq.ne
        have h₂ : ¬ ∃ b ∉ J, entryPlace b = i := by
          rintro ⟨b, -, rfl⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
          exact hpq.not_gt (lo_lt_hi _)
        simp only [v, if_neg h₁, if_neg h₂]
      simp +contextual [blockMatrix, h]

/-- The dimension of a stratum. -/
theorem topologicalKrullDim_stratum (J : Finset (Fin w.length)) :
    topologicalKrullDim {P : PrimeSpectrum (CoordinateRing w k) //
      ∀ a, entry a (universalPoint w k) ∈ P.asIdeal ↔ a ∈ J} =
        (w.length * (n + 2) + n - J.card : ℕ) := by
  obtain ⟨v, hv, hdet⟩ := exists_eval (k := k) J
  have h := topologicalKrullDim_locus (A := CoordinateRing w k) hdet entryPlace _
    fun a ↦ (hv a).trans (Finset.mem_coe (s := J)).symm
  rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_image_of_injective _ injective_entryPlace,
    Set.ncard_coe_finset, card_place] at h
  refine Eq.trans (congrArg (fun s : Set (PrimeSpectrum (CoordinateRing w k)) ↦
    topologicalKrullDim s) (Set.ext fun P ↦ forall_congr' fun a ↦ ?_)) h
  rw [entry_universalPoint]
  rfl

end WebsterWilliamson
