/-
Normal multicurves of an ideal triangulation: the partner map of aligned curves is injective.
-/
import Canon.Lemmas.Surface.NormalCurve.Aligned
import Canon.Lemmas.Surface.NormalCurve.CutPoints

/-!
# The partner map of aligned curves is injective

For the uniqueness of the normal position of a multicurve with given numbers of points on the
edges (Bonahon–Wong, *Quantum traces*, Proposition 29): when every closed curve of a curve
system is aligned with a closed curve of a second one, two different curves have different
partners.

## Main results

* `Surface.IdealTriangulation.IsSidePoint.side_eq_side`: two sides through one point lie on the
  same edge.
* `Surface.IdealTriangulation.IsAligned.injective`: the partner map is injective.
-/

open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- Two sides of faces through one point of the surface lie on the same edge. -/
theorem IsSidePoint.side_eq_side {g g' : F} {k k' : Fin 3} {τ τ' : ℝ} {s : S}
    (h : lam.IsSidePoint g k τ s) (h' : lam.IsSidePoint g' k' τ' s) :
    lam.side g k = lam.side g' k' := by
  by_contra hne
  exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne)
    (mem_edgeSet_iff_isSidePoint.2 ⟨g, k, τ, rfl, h⟩)
    (mem_edgeSet_iff_isSidePoint.2 ⟨g', k', τ', rfl, h'⟩)

/-- Two points of `C` on one side of a face are equal when a point of the surface has, among
the points of `C'` on that side, the rank of each of them among the points of `C`. -/
theorem IsSidePoint.eq_of_sideRank_eq {C C' : Set S} {g g' : F} {k k' : Fin 3}
    {τ₁ τ₂ τ₁' τ₂' : ℝ} {p₁ p₂ x : S} (hgk : (g, k) = (g', k'))
    (hfin : (lam.sideParams C g k).Finite) (h₁ : lam.IsSidePoint g k τ₁ p₁)
    (h₂ : lam.IsSidePoint g' k' τ₂ p₂) (hp₁ : p₁ ∈ C) (hp₂ : p₂ ∈ C)
    (h₁' : lam.IsSidePoint g k τ₁' x) (h₂' : lam.IsSidePoint g' k' τ₂' x)
    (hr₁ : lam.sideRank C' g k τ₁' = lam.sideRank C g k τ₁)
    (hr₂ : lam.sideRank C' g' k' τ₂' = lam.sideRank C g' k' τ₂) : p₁ = p₂ := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgk
  have hτ' : τ₁' = τ₂' := h₁'.param_eq h₂'
  have hr : lam.sideRank C g k τ₁ = lam.sideRank C g k τ₂ := by rw [← hr₁, ← hr₂, hτ']
  have hτ : τ₁ = τ₂ := sideRank_injOn hfin ⟨p₁, hp₁, h₁⟩ ⟨p₂, hp₂, h₂⟩ hr
  subst hτ
  exact h₁.eq h₂

end IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}

namespace IdealTriangulation

variable {lam : IdealTriangulation S F E} {n n' : ℕ} {γ : Fin n → ℝ → S}
  {γ' : Fin n' → ℝ → S} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {σ : Fin n → Fin n'}
  {ε : Fin n → ℝ} {t'' : Fin n → ℤ → ℝ} {y'' : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- If every curve `γ i` of a curve system is aligned with the curve `γ' (σ i)` of a second
family of curves, run forwards or backwards, then `σ` is injective: the first cut point of the
partner of `γ i₂` is a cut point of the partner of `γ i₁`, on the starting side of a piece or on
the end side of the piece before it, so the cut points of `γ i₂` and of `γ i₁` with its rank on
that side are one point. -/
theorem IsAligned.injective (hγ : IsCurveSystem γ)
    (hfin : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).Finite)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hal : ∀ i, lam.IsAligned (⋃ i, range (γ i)) (⋃ i, range (γ' i)) (γ i)
      (fun s => γ' (σ i) (ε i * s)) (m i) (t i) (t'' i) (f i) (a i) (b i) (y i) (y'' i)) :
    Function.Injective σ := by
  intro i₁ i₂ hσ
  have hmem : ∀ i s, γ i s ∈ ⋃ i, range (γ i) := fun i s => mem_iUnion.2 ⟨i, s, rfl⟩
  -- the first cut point of the partner of `γ i₂` is a point of the partner of `γ i₁`
  have hX₂ : lam.IsSidePoint (f i₂ 0) (a i₂ 0) (y'' i₂ 0 (t'' i₂ 0) (a i₂ 0 + 1))
      ((fun s => γ' (σ i₁) (ε i₁ * s)) (ε i₁ * (ε i₂ * t'' i₂ 0))) := by
    have hX : γ' (σ i₂) (ε i₂ * t'' i₂ 0) = γ' (σ i₁) (ε i₁ * (ε i₁ * (ε i₂ * t'' i₂ 0))) := by
      rw [hσ]
      congr 1
      rcases hε i₁ with h | h <;> rw [h] <;> ring
    have h := (hal i₂).right.isSidePoint_start 0
    rw [hX] at h
    exact h
  -- at a cut time, between the pieces `j₀` and `j₀ + 1`
  obtain ⟨j, hj⟩ := ((hal i₁).right.mem_edgeSet_iff _).1
    ⟨_, mem_edgeSet_iff_isSidePoint.2 ⟨_, _, _, rfl, hX₂⟩⟩
  obtain ⟨j₀, rfl⟩ : ∃ j₀, j = j₀ + 1 := ⟨j - 1, by ring⟩
  rw [← hj] at hX₂
  have hstart := (hal i₁).right.isSidePoint_start (j₀ + 1)
  have hstop := (hal i₁).right.isSidePoint_stop j₀
  rcases lam.side_le_two (f i₁ j₀, b i₁ j₀) (f i₂ 0, a i₂ 0) (f i₁ (j₀ + 1), a i₁ (j₀ + 1))
    (hstop.side_eq_side hX₂) (hX₂.side_eq_side hstart) with h | h | h
  · exact (hγ.eq_imp _ _ _ _ (IsSidePoint.eq_of_sideRank_eq h (hfin _ _)
      ((hal i₁).left.isSidePoint_stop j₀) ((hal i₂).left.isSidePoint_start 0) (hmem _ _)
      (hmem _ _) hstop hX₂ ((hal i₁).sideRank_stop j₀) ((hal i₂).sideRank_start 0))).1
  · exact (hγ.eq_imp _ _ _ _ (IsSidePoint.eq_of_sideRank_eq h (hfin _ _)
      ((hal i₂).left.isSidePoint_start 0) ((hal i₁).left.isSidePoint_start (j₀ + 1)) (hmem _ _)
      (hmem _ _) hX₂ hstart ((hal i₂).sideRank_start 0)
      ((hal i₁).sideRank_start (j₀ + 1)))).1.symm
  · exact absurd h ((hal i₁).right.side_ne j₀)

end IdealTriangulation

end Surface
