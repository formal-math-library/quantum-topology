/-
The dual of the object of a reduced diagram is that of its rotated complement.
-/
import Canon.Lemmas.VerlindeSL.ComplementDual
import Canon.Skein.Hecke.RibbonCategory

/-!
# The dual diagram

For a diagram `λ` with fewer than `n` rows and at most `l - n` columns the rotated complement of
`λ` in the rectangle with `n` rows of length `λ_0` is again such a diagram, and in the ribbon
Verlinde category its object is the dual of the object of `λ`.

## Main results

* `YoungDiagram.rowLen_rotatedComplement`: the rows of the rotated complement.
* `VerlindeSL.Ver.nonempty_dual_iso_rotatedComplement`: the dual object.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl YoungDiagram

namespace YoungDiagram

/-- The rows of the rotated complement. -/
theorem rowLen_rotatedComplement (N : ℕ) (μ : YoungDiagram) (i : ℕ) :
    (μ.rotatedComplement N).rowLen i =
      if i < N then μ.rowLen 0 - μ.rowLen (N - 1 - i) else 0 := by
  have h : ∀ j, j < (μ.rotatedComplement N).rowLen i ↔
      j < if i < N then μ.rowLen 0 - μ.rowLen (N - 1 - i) else 0 := by
    intro j
    rw [← mem_iff_lt_rowLen, rotatedComplement, ← mem_cells]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_iff_lt_rowLen]
    split_ifs <;> omega
  exact le_antisymm (le_of_not_gt fun h1 => lt_irrefl _ ((h _).1 h1))
    (le_of_not_gt fun h1 => lt_irrefl _ ((h _).2 h1))

/-- The rotated complement in `N` rows of a diagram with fewer than `N` rows has fewer than `N`
rows and no longer first row. -/
theorem rotatedComplement_mem {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 < N) :
    (μ.rotatedComplement N).colLen 0 < N ∧ (μ.rotatedComplement N).rowLen 0 ≤ μ.rowLen 0 := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have h1 : (N - 1, 0) ∈ μ.rotatedComplement N := mem_iff_lt_colLen.2 (by omega)
    rw [mem_iff_lt_rowLen, rowLen_rotatedComplement, if_pos (by omega), Nat.sub_self] at h1
    omega
  · rw [rowLen_rotatedComplement]
    split_ifs <;> omega

end YoungDiagram

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1] [RightRigidCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

/-- **The dual of the object of `λ` is the object of its rotated complement.** -/
theorem Ver.nonempty_dual_iso_rotatedComplement (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l)
    (hnl : n < l) (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
    (hγ : (γ * q) ^ n * q = 1) {θ : 𝟭 (Ver q n).1 ≅ 𝟭 (Ver q n).1}
    (hθ : TensorCat.IsRibbon θ)
    (hθX : θ.hom.app (Ver.vectorObj q n) = (γ * q * (q : ℂ) ^ n) • 𝟙 (Ver.vectorObj q n))
    {μ : YoungDiagram} (h₁ : μ.colLen 0 < n) (h₂ : μ.rowLen 0 ≤ l - n) :
    Nonempty ((P.T _ (Alc.ofReduced μ h₁ h₂))ᘁ ≅
      P.T _ (Alc.ofReduced (μ.rotatedComplement n) (rotatedComplement_mem h₁).1
        ((rotatedComplement_mem h₁).2.trans h₂))) := by
  obtain ⟨j, κ, L, hκ, ⟨e⟩⟩ := Ver.exists_complement_dual hn hl hnl hP hidem γ hβ hγ hθ hθX
    _ (Alc.ofReduced μ h₁ h₂)
  obtain ⟨a⟩ := (Ver.nonempty_iso_iff_rowDiff_eq hn hl hnl hP hidem (μ := κ)
    (μ' := Alc.ofReduced (μ.rotatedComplement n) (rotatedComplement_mem h₁).1
      ((rotatedComplement_mem h₁).2.trans h₂))).2 (by
    funext i
    have hi := i.isLt
    have h3 := hκ i (by omega)
    have h4 := hκ (i + 1) (by omega)
    rw [Alc.ofReduced_val] at h3 h4
    have h5 := μ.rowLen_anti 0 (n - 1 - i) (Nat.zero_le _)
    have h6 := μ.rowLen_anti 0 (n - 1 - (i + 1)) (Nat.zero_le _)
    have h7 := μ.rowLen_anti (n - 1 - (i + 1)) (n - 1 - i) (by omega)
    simp only [Alc.rowDiff, Alc.ofReduced_val, rowLen_rotatedComplement]
    rw [if_pos (by omega), if_pos (by omega)]
    omega)
  exact ⟨e ≪≫ a⟩

end VerlindeSL
