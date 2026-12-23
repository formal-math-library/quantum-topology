/-
Stars made by a slide, and edges of two triangulations kept through slides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.StarSlide

/-!
# The star after a slide

When the chord of a slide replaces its path, the paths form a star: they are pairwise apart, and
the isotopy of the slide lowers each.  Edges with the same points in two triangulations, along a
homeomorphism, keep the same points in triangulations which have the points of these.

## Main results

* `isLowerArc_update`, `apart_update`: the star.
* `kept_of_samePoints`: the kept edges.
-/

open Set Function AbstractSimplicialComplex TriangulationB
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {X : Type*} [TopologicalSpace X] {k N : ℕ} {cen rad : Fin k → ℝ} {κ : X → ℂ} {o : X}
  {e' : Fin N → X} {α : Fin N → ℝ → X} {β : ℝ → X} {R : I → X → X} {l₀ : Fin N}

/-- The isotopy of the slide lowers the paths of the star. -/
theorem isLowerArc_update (hβ : IsLowerArc κ cen rad o (e' l₀) (R 1 ∘ β))
    (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (R 1 ∘ α l)) (l : Fin N) :
    IsLowerArc κ cen rad o (e' l) (R 1 ∘ update α l₀ β l) := by
  obtain rfl | hl := eq_or_ne l l₀
  · rw [update_self]
    exact hβ
  · rw [update_of_ne hl]
    exact hα l

/-- **The paths of the star are apart.** -/
theorem apart_update (hβ : IsLowerArc κ cen rad o (e' l₀) (R 1 ∘ β))
    (hα : ∀ l, IsLowerArc κ cen rad o (e' l) (R 1 ∘ α l))
    (he' : ∀ l, e' l ∈ rimPoints κ cen rad)
    (hoff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, β s ≠ α l t)
    (hapart : ∀ i j, i ≠ l₀ → j ≠ l₀ → i ≠ j →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s ≠ α j t)
    {i j : Fin N} (hij : i ≠ j) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : update α l₀ β i s ≠ update α l₀ β j t := by
  obtain rfl | hi := eq_or_ne i l₀
  · rw [update_self, update_of_ne hij.symm]
    exact hoff s hs j t ht
  rw [update_of_ne hi]
  obtain rfl | hj := eq_or_ne j l₀
  · rw [update_self]
    intro e
    rcases ht.1.eq_or_lt with rfl | h0
    · have : (R 1 ∘ α i) s = (R 1 ∘ α i) 0 := (congrArg (R 1) e).trans (hβ.left.trans
        (hα i).left.symm)
      exact hs.1.ne' ((hα i).injOn (Ioo_subset_Icc_self hs) (left_mem_Icc.2 zero_le_one) this)
    rcases ht.2.eq_or_lt with rfl | h1
    · refine ((hα i).inner s hs).1 ?_
      rw [comp_apply, e]
      show (R 1 ∘ β) 1 ∈ rimPoints κ cen rad
      rw [hβ.right]
      exact he' j
    · exact hoff t ⟨h0, h1⟩ i s (Ioo_subset_Icc_self hs) e.symm
  · rw [update_of_ne hj]
    exact hapart i j hi hj hij s hs t ht

variable {Y : Type*} [TopologicalSpace Y] {V : Type*} [LinearOrder V] {T T' : TriangulationB X}
  {T₂ T₂' : TriangulationB Y} {ρ : Fin T.numVertices → V} {ρ' : Fin T'.numVertices → V}
  {ρ₂ : Fin T₂.numVertices → V} {ρ₂' : Fin T₂'.numVertices → V} {E : Set (Finset V)}

/-- **Kept edges.**  The edges in `E` of `T` and `T₂` have the same points along `e`, in `A`, and
`T'` and `T₂'` have these points on them.  Then they have the same points along `e`, in `A`. -/
theorem kept_of_samePoints {e : X → Y} {A : Set Y} (h : SamePoints T T' ρ ρ' E)
    (h₂ : SamePoints T₂ T₂' ρ₂ ρ₂' E)
    (hkept : ∀ a b, ({a, b} : Finset V) ∈ E → ∃ i j i' j', ρ i = a ∧ ρ j = b ∧ ρ₂ i' = a ∧
      ρ₂ j' = b ∧ ({i, j} : Finset _) ∈ T.faces ∧ ({i', j'} : Finset _) ∈ T₂.faces ∧
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization),
        e (T.toHomeomorph ⟨_, hz⟩) = T₂.toHomeomorph ⟨_, hz'⟩ ∧
          T₂.toHomeomorph ⟨_, hz'⟩ ∈ A)
    {i j : Fin T'.numVertices} {i' j' : Fin T₂'.numVertices} (hi : ρ' i = ρ₂' i')
    (hj : ρ' j = ρ₂' j') (hE : ({ρ' i, ρ' j} : Finset V) ∈ E) (z : stdSimplex ℝ (Fin 2))
    (hz : (stdSimplex.map ![i, j] z : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization)
    (hz' : (stdSimplex.map ![i', j'] z : Fin T₂'.numVertices → ℝ) ∈ T₂'.complex.stdRealization) :
    e (T'.toHomeomorph ⟨_, hz⟩) = T₂'.toHomeomorph ⟨_, hz'⟩ ∧
      T₂'.toHomeomorph ⟨_, hz'⟩ ∈ A := by
  obtain ⟨a, b, a', b', ha, hb, ha', hb', hf, hf', hpt⟩ := hkept _ _ hE
  have hza := T.complex.map_mem_realization ![a, b] hf (fun l => by fin_cases l <;> simp) z
  have hza' := T₂.complex.map_mem_realization ![a', b'] hf' (fun l => by fin_cases l <;> simp) z
  obtain ⟨e₁, e₂⟩ := hpt z hza hza'
  rw [← h a b i j ha hb (by rwa [ha, hb]) z hza hz,
    ← h₂ a' b' i' j' (ha'.trans hi) (hb'.trans hj) (by rwa [ha', hb']) z hza' hz']
  exact ⟨e₁, e₂⟩

end ShortProofs.TuraevViroExtended
