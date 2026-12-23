/-
Normal multicurves of an ideal triangulation: the partner of a curve of a cut normal system in a
second one with the same numbers of points on the sides.
-/
import Canon.Lemmas.Surface.NormalCurve.Matching
import Canon.Lemmas.Surface.NormalCurve.Reverse
import Canon.Lemmas.Surface.NormalCurve.CutPoints

/-!
# The partner of a curve of a cut normal system

Two normal curve systems of an ideal triangulation with the same numbers of points on the sides
of the faces (Bonahon–Wong, *Quantum traces*, Proposition 29).  The first cut point of a curve of
the first system has a rank on its side; the point of the second system of the same rank on that
side is a cut point of a curve of the second system, which is run forwards if the point is the
start of a piece on that side and backwards if it is the end of one.

## Main results

* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutStructure_of_start`,
  `exists_isCutStructure_of_stop`: the cut structure, with forced pieces, of a curve of a cut
  normal system run forwards from the start of a piece, or backwards from the end of one.
* `Surface.IdealTriangulation.IsNormalSystem.exists_isCutStructure_rank_eq`: the partner curve.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

namespace IdealTriangulation

variable {lam : IdealTriangulation S F E}

variable {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S} {m : Fin n → ℕ}
  {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F} {a b : Fin n → ℤ → Fin 3}
  {y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {m' : Fin n' → ℕ} {t' : Fin n' → ℤ → ℝ}
  {f' : Fin n' → ℤ → F} {a' b' : Fin n' → ℤ → Fin 3} {y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A curve `γ' i'` of a cut normal system, run forwards from the start of its piece `j'`: the
cut structure shifted by `j'` has pieces paired as forced, and its piece `0` is the piece `j'`,
with the same face, the same starting side and the same starting point. -/
theorem IsNormalSystem.exists_isCutStructure_of_start (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (i' : Fin n') (j' : ℤ) :
    ∃ (t'' : ℤ → ℝ) (f'' : ℤ → F) (a'' b'' : ℤ → Fin 3) (y'' : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsCutStructure (fun s => γ' i' (1 * s)) (m' i') t'' f'' a'' b'' y'' ∧
      (∀ j, IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ' i)) (f'' j) k).ncard)
        (a'' j) (lam.sideRank (⋃ i, range (γ' i)) (f'' j) (a'' j) (y'' j (t'' j) (a'' j + 1)))
        (b'' j)
        (lam.sideRank (⋃ i, range (γ' i)) (f'' j) (b'' j)
          (y'' j (t'' (j + 1)) (b'' j + 1)))) ∧
      f'' 0 = f' i' j' ∧ a'' 0 = a' i' j' ∧ y'' 0 (t'' 0) = y' i' j' (t' i' j') := by
  refine ⟨fun j => t' i' (j + j'), fun j => f' i' (j + j'), fun j => a' i' (j + j'),
    fun j => b' i' (j + j'), fun j => y' i' (j + j'), ?_, fun j => ?_, ?_, ?_, ?_⟩
  · have h := (hcs' i').shift j'
    have hfun : (fun s => γ' i' (1 * s)) = γ' i' := funext fun s => by rw [one_mul]
    rw [hfun]
    exact h
  · have h := (hn'.isForcedPair hcs' i' (j + j')).1
    have hj : j + 1 + j' = j + j' + 1 := by ring
    simp only [hj]
    exact h
  · simp only [zero_add]
  · simp only [zero_add]
  · simp only [zero_add]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A curve `γ' i'` of a cut normal system, run backwards from the end of its piece `j'`: the
reversed cut structure, shifted by `-j' - 1`, has pieces paired as forced, and its piece `0` is
the piece `j'` run backwards: the same face, and it starts on the side and at the point at which
the piece `j'` ends. -/
theorem IsNormalSystem.exists_isCutStructure_of_stop (hn' : lam.IsNormalSystem γ')
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (i' : Fin n') (j' : ℤ) :
    ∃ (t'' : ℤ → ℝ) (f'' : ℤ → F) (a'' b'' : ℤ → Fin 3) (y'' : ℤ → ℝ → Fin 3 → ℝ),
      lam.IsCutStructure (fun s => γ' i' (-1 * s)) (m' i') t'' f'' a'' b'' y'' ∧
      (∀ j, IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ' i)) (f'' j) k).ncard)
        (a'' j) (lam.sideRank (⋃ i, range (γ' i)) (f'' j) (a'' j) (y'' j (t'' j) (a'' j + 1)))
        (b'' j)
        (lam.sideRank (⋃ i, range (γ' i)) (f'' j) (b'' j)
          (y'' j (t'' (j + 1)) (b'' j + 1)))) ∧
      f'' 0 = f' i' j' ∧ a'' 0 = b' i' j' ∧ y'' 0 (t'' 0) = y' i' j' (t' i' (j' + 1)) := by
  refine ⟨fun j => -t' i' (-(j + (-j' - 1))), fun j => f' i' (-(j + (-j' - 1)) - 1),
    fun j => b' i' (-(j + (-j' - 1)) - 1), fun j => a' i' (-(j + (-j' - 1)) - 1),
    fun j s => y' i' (-(j + (-j' - 1)) - 1) (-s), ?_, fun j => ?_, ?_, ?_, ?_⟩
  · have h := ((hcs' i').reverse).shift (-j' - 1)
    have hfun : (fun s => γ' i' (-1 * s)) = fun s => γ' i' (-s) :=
      funext fun s => by rw [neg_one_mul]
    rw [hfun]
    exact h
  · have h := (hn'.isForcedPair hcs' i' (-(j + (-j' - 1)) - 1)).2
    have h1 : -(j + (-j' - 1)) = -(j + (-j' - 1)) - 1 + 1 := by ring
    have h2 : -(j + 1 + (-j' - 1)) = -(j + (-j' - 1)) - 1 := by ring
    simp only [neg_neg, h2]
    rw [h1]
    simp only [add_sub_cancel_right]
    exact h
  · show f' i' (-(0 + (-j' - 1)) - 1) = f' i' j'
    congr 1
    ring
  · show b' i' (-(0 + (-j' - 1)) - 1) = b' i' j'
    congr 1
    ring
  · show y' i' (-(0 + (-j' - 1)) - 1) (- -t' i' (-(0 + (-j' - 1)))) = y' i' j' (t' i' (j' + 1))
    have h1 : -(0 + (-j' - 1)) - 1 = j' := by ring
    have h2 : -(0 + (-j' - 1)) = j' + 1 := by ring
    rw [h1, h2, neg_neg]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Two cut normal systems with the same numbers of points on the sides.  For
every curve `γ i` of the first there are a curve `γ' i'` of the second and a sign `ε` such that
`s ↦ γ' i' (ε * s)` has a cut structure, with pieces paired as forced, whose piece `0` starts
on the side of the face on which the piece `0` of `γ i` starts, at a point of the same rank. -/
theorem IsNormalSystem.exists_isCutStructure_rank_eq (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard =
      (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) (i : Fin n) :
    ∃ (i' : Fin n') (ε : ℝ) (t'' : ℤ → ℝ) (f'' : ℤ → F) (a'' b'' : ℤ → Fin 3)
      (y'' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsCutStructure (fun s => γ' i' (ε * s)) (m' i') t'' f'' a'' b'' y'' ∧
      (∀ j, IsForcedPair (fun k => (lam.sideParams (⋃ i, range (γ' i)) (f'' j) k).ncard)
        (a'' j) (lam.sideRank (⋃ i, range (γ' i)) (f'' j) (a'' j) (y'' j (t'' j) (a'' j + 1)))
        (b'' j)
        (lam.sideRank (⋃ i, range (γ' i)) (f'' j) (b'' j)
          (y'' j (t'' (j + 1)) (b'' j + 1)))) ∧
      f'' 0 = f i 0 ∧ a'' 0 = a i 0 ∧
      lam.sideRank (⋃ i, range (γ' i)) (f i 0) (a i 0) (y'' 0 (t'' 0) (a i 0 + 1)) =
        lam.sideRank (⋃ i, range (γ i)) (f i 0) (a i 0) (y i 0 (t i 0) (a i 0 + 1)) := by
  have hmem : y i 0 (t i 0) (a i 0 + 1) ∈ lam.sideParams (⋃ i, range (γ i)) (f i 0) (a i 0) :=
    ⟨γ i (t i 0), mem_iUnion.2 ⟨i, mem_range_self _⟩, (hcs i).isSidePoint_start 0⟩
  have hlt := sideRank_lt (IsNormalSystem.finite_sideParams hcs (f i 0) (a i 0)) hmem
  rw [hN] at hlt
  obtain ⟨τ', hτ', hrank⟩ :=
    exists_sideRank_eq (IsNormalSystem.finite_sideParams hcs' (f i 0) (a i 0)) hlt
  obtain ⟨i', j', ⟨hf, ha, hy⟩ | ⟨hf, hb, hy⟩⟩ :=
    IsNormalSystem.exists_piece_of_mem_sideParams hcs' hτ'
  · obtain ⟨t'', f'', a'', b'', y'', hcut, hF, h0f, h0a, h0y⟩ :=
      hn'.exists_isCutStructure_of_start hcs' i' j'
    refine ⟨i', 1, t'', f'', a'', b'', y'', Or.inl rfl, hcut, hF, h0f.trans hf, h0a.trans ha, ?_⟩
    rw [h0y, hy, hrank]
  · obtain ⟨t'', f'', a'', b'', y'', hcut, hF, h0f, h0a, h0y⟩ :=
      hn'.exists_isCutStructure_of_stop hcs' i' j'
    refine ⟨i', -1, t'', f'', a'', b'', y'', Or.inr rfl, hcut, hF, h0f.trans hf, h0a.trans hb, ?_⟩
    rw [h0y, hy, hrank]

end IdealTriangulation

end Surface
