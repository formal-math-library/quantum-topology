/-
A bounding manifold as one side of a hypersurface in a closed manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.SeamClosed
import Canon.Lemmas.Supplements.FilledBordism.Walls
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar

/-!
# Bounding manifolds in closed manifolds

A bounding manifold is one side of its boundary in a closed manifold, its double.

## Main definitions and results

* `Supplements.IsSide`: the bounding manifold is one side of its boundary.
* `Supplements.exists_isSide`: every bounding manifold is one side of its boundary in a closed
  manifold.
-/

open Set Function BordismB BordismPresentation.Signature
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type} [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I ∞ P] {o : Manifold.Orientation I P}

/-- The bounding manifold `W` of `P` is the positive side of `P` in the oriented manifold `V`.  Its
inclusion is `k`, the map `κ` is a two-sided collar that extends the collar of `W`, and the function
`f` is the coordinate of this collar, cut off at `-1` and `1`. -/
structure IsSide (W : Bounding I P o) {V : Type} [TopologicalSpace V]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
    (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V) (k : W.carrier → V) (κ : ℝ × P → V)
    (f : V → ℝ) : Prop where
  contMDiff : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ k
  injective : Injective k
  preserves : W.orientation.Preserves oV k
  isLocalDiffeomorph_collar : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I) ((𝓡∂ 1).prod I) ∞ κ
  injective_collar : Injective κ
  reverses_collar : (-(Manifold.lineOrientation.prod o)).Preserves oV κ
  collar_apply q : κ (halfLineCoord q.1, q.2) = k (W.collar q)
  contMDiff_height : ContMDiff ((𝓡∂ 1).prod I) 𝓘(ℝ, ℝ) ∞ f
  height_collar p : f (κ p) = clampStep p.1
  mem_range_collar y : f y = 0 → y ∈ range κ
  range_eq : range k = {y | 0 ≤ f y}

/-- **A bounding manifold is one side of its boundary** in a closed manifold. -/
theorem exists_isSide [BoundarylessManifold I P] (W : Bounding I P o) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : CompactSpace V)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V)
      (_ : IsManifold ((𝓡∂ 1).prod I) ∞ V) (_ : BoundarylessManifold ((𝓡∂ 1).prod I) V)
      (oV : Manifold.Orientation ((𝓡∂ 1).prod I) V) (k : W.carrier → V) (κ : ℝ × P → V)
      (f : V → ℝ), IsSide W oV k κ f := by
  have : CompactSpace P := W.compactSpace_boundary
  have hc := W.isLocalDiffeomorph_collar
  have hci := W.injective_collar
  obtain ⟨V, _, _, _, _, _, _, oV, k', k, h⟩ :=
    W.exists_isSeamGluing W (.refl I P ∞) (Manifold.Orientation.preserves_diffeomorph_refl o)
  rw [show W.collar ∘ Prod.map id (Diffeomorph.refl I P ∞) = W.collar from rfl] at h
  obtain ⟨f, hf, hfκ, hU, hV⟩ := exists_seamFunction h hc hci hc hci
  have hd := isLocalDiffeomorph_seamBicollar h hc hci hc hci
  let κ := seamBicollar W.collar W.collar k' k
  have hκ : ∀ q, κ (halfLineCoord q.1, q.2) = k (W.collar q) := fun q => h.seamBicollar_coord q
  have hκ' : (fun q : EuclideanHalfSpace 1 × P => κ (q.1.1 0, q.2)) = k ∘ W.collar := funext hκ
  -- the collar preserves orientation
  have ho : (Manifold.lineOrientation.prod o).Preserves oV κ := fun p => by
    have h1 : (BordismB.halfLine.prod o).PreservesAt oV (k ∘ W.collar) (halfLineMk 1, p.2) :=
      Manifold.Orientation.PreservesAt.comp (h.2.2.2.2.1 _ (notMem_face_of_pos hci one_pos _)).2
        (W.reverses_collar _)
        ((h.2.2.2.2.1 _ (notMem_face_of_pos hci one_pos _)).1.mdifferentiableAt (by simp))
        ((hc _).mdifferentiableAt (by simp))
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) (U := univ ×ˢ {p.2}) (isPreconnected_univ.prod isPreconnected_singleton)
      (fun q _ => hd q) (x₀ := (1, p.2)) ⟨trivial, rfl⟩ ?_ ⟨trivial, rfl⟩
    refine (Manifold.Orientation.preservesAt_or_neg _ oV
      ((hd (1, p.2)).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_right fun h2 => ?_
    have h3 := Manifold.Orientation.PreservesAt.halfCollar (p := (halfLineMk 1, p.2))
      (β := κ) (by rwa [halfLineCoord_mk_of_nonneg zero_le_one])
      ((hd _).mdifferentiableAt (by simp))
    rw [hκ'] at h3
    exact h1.not_neg h3
  refine ⟨V, _, ‹_›, ‹_›, _, ‹_›, ‹_›, -oV, k, κ, f, h.contMDiff_right, h.2.1.2, fun w => ?_, hd,
    injective_seamBicollar h hci hci, Manifold.Orientation.preserves_neg_neg_iff.2 ho, hκ, hf, hfκ,
    fun y hy => (mem_range_or_of_seamFunction h hU hV y).resolve_right (by simp [hy]),
    (range_eq_of_seamFunction h hfκ hU hV).2⟩
  refine Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_
  rw [Manifold.Orientation.neg_neg]
  by_cases hw : w ∈ range W.collar
  · obtain ⟨q, rfl⟩ := hw
    have h1 := Manifold.Orientation.PreservesAt.halfCollar (ho (halfLineCoord q.1, q.2))
      ((hd _).mdifferentiableAt (by simp))
    rw [hκ'] at h1
    exact (W.reverses_collar q).of_comp_right h1
      ((h.contMDiff_right _).mdifferentiableAt (by simp)) ((hc _).mdifferentiableAt (by simp))
  · exact (h.2.2.2.2.1 w fun ⟨q, _, hq⟩ => hw ⟨q, hq⟩).2

end Supplements

end
