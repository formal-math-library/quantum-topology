/-
Every isotopy class of smooth multicurves of a triangulated punctured surface has a member in
normal position.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.Transverse
import Canon.Lemmas.Surface.NormalCurveCores
import Canon.Lemmas.Surface.NormalCurveClass

/-!
# Existence of normal multicurves

On a triangulated punctured surface without boundary every isotopy class of smooth multicurves
has a member in normal position (Bonahon–Wong, *Quantum traces*, proof of Proposition 29): a
multicurve is first made transverse to the edges, and then its returning pieces are removed one
by one by U-turn moves, each of which lowers the number of points on the edges.  Every move
keeps the free homotopy classes of the curves, hence the isotopy class of the multicurve.

## Main statements

* `Surface.IdealTriangulation.exists_hasNoReturn_loopHomotopic`: an edge-transverse curve system
  is freely homotopic, curve by curve, to one without returning pieces.
* `Surface.IdealTriangulation.IsNormalCurve.exists_mem`: every isotopy class of smooth
  multicurves has a member in normal position.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- An edge-transverse curve system can be moved, each curve within its free homotopy class, to
an edge-transverse curve system without returning pieces. -/
theorem exists_hasNoReturn_loopHomotopic [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i)) :
    ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
      (∀ i, lam.HasNoReturn (γ' i)) ∧ ∀ i, LoopHomotopic (γ i) (γ' i) := by
  suffices H : ∀ (N : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ →
      (∀ i, lam.IsEdgeTransverse (γ i)) →
      ((⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e).ncard = N →
      ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
        (∀ i, lam.HasNoReturn (γ' i)) ∧ ∀ i, LoopHomotopic (γ i) (γ' i) from
    H _ γ hγ ht rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro γ hγ ht hN
    by_cases hr : ∀ i, lam.HasNoReturn (γ i)
    · exact ⟨γ, hγ, ht, hr, fun i =>
        LoopHomotopic.refl (hγ.contMDiff i).continuous (hγ.periodic i)⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hr
      obtain ⟨γ₁, hγ₁, ht₁, hH₁, hlt⟩ := exists_ssubset_of_not_hasNoReturn h hγ ht hi
      have hlt' := Set.ncard_lt_ncard hlt (finite_iUnion_range_inter_iUnion_edgeSet hγ ht)
      obtain ⟨γ₂, hγ₂, ht₂, hr₂, hH₂⟩ := ih _ (hN ▸ hlt') γ₁ hγ₁ ht₁ rfl
      exact ⟨γ₂, hγ₂, ht₂, hr₂, fun i => (hH₁ i).trans (hH₂ i)⟩

/-- **Existence of normal multicurves.**  On a triangulated surface without boundary every
isotopy class of smooth multicurves has a member in normal position. -/
theorem IsNormalCurve.exists_mem [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o)
    (c : SmoothMulticurveClass S) : ∃ C ∈ c, ∃ k, lam.IsNormalCurve C k := by
  obtain ⟨C₀, hC₀, rfl⟩ := c.exists_mk_eq
  obtain ⟨n, γ₀, hγ₀, rfl⟩ := hC₀.exists_isCurveSystem
  obtain ⟨γ₁, hγ₁, ht₁, hH₁⟩ := exists_isEdgeTransverse_loopHomotopic h hγ₀
  obtain ⟨γ₂, hγ₂, ht₂, hr₂, hH₂⟩ := exists_hasNoReturn_loopHomotopic h hγ₁ ht₁
  obtain ⟨hC₂, hiso⟩ := hγ₀.smoothIsotopic_of_homotopic o hγ₂ hC₀
    fun i => (hH₁ i).trans (hH₂ i)
  refine ⟨⋃ i, range (γ₂ i), (SmoothMulticurveClass.mem_mk_iff hC₀).2 ⟨hC₂, hiso.symm⟩,
    fun e => (((⋃ i, range (γ₂ i)) ∩ lam.edgeSet e).ncard : ℤ), n, γ₂, ?_, rfl, fun e => rfl⟩
  exact { hγ₂ with
    isEdgeTransverse := ht₂
    hasNoReturn := hr₂
    exists_mem_edgeSet := fun i => hγ₂.exists_mem_edgeSet o hC₂ i }

end IdealTriangulation

end Surface
