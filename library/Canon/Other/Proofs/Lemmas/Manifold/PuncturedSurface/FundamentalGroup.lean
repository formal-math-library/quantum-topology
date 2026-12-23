import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Abelianization
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturedSurface
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-!
# The fundamental group of a punctured closed surface by genus and number of punctures

The fundamental group of a smooth surface `F_{g,p}` is free of rank `2 g + p - 1` for `p ≥ 1`,
and the group of a product of `g` commutators for an oriented one without punctures.

## Main results

* `IsPuncturedClosedSurface.nonempty_mulEquiv_freeGroup`: with punctures the group is free.
* `IsPuncturedClosedSurface.nonempty_mulEquiv_orientableWord`: without it is a surface group.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- A free group whose abelianisation has finite rank `n` is free on `n` generators. -/
theorem nonempty_mulEquiv_freeGroup_of_rank {G : Type*} [Group G] [IsFreeGroup G] {n : ℕ}
    (h : Module.rank ℤ (Additive (Abelianization G)) = n) :
    Nonempty (G ≃* FreeGroup (Fin n)) := by
  let e : Additive (Abelianization G) ≃+ (IsFreeGroup.Generators G →₀ ℤ) :=
    (MulEquiv.toAdditive (IsFreeGroup.toFreeGroup G).abelianizationCongr).trans
      (FreeAbelianGroup.equivFinsupp _)
  rw [e.toIntLinearEquiv.rank_eq, rank_finsupp_self] at h
  obtain ⟨σ⟩ := Cardinal.eq.1 (show Cardinal.mk (IsFreeGroup.Generators G) =
    Cardinal.mk (ULift (Fin n)) by simpa using h)
  exact ⟨(IsFreeGroup.toFreeGroup G).trans
    (FreeGroup.freeGroupCongr (σ.trans Equiv.ulift))⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {g p : ℕ}

/-- The fundamental group of a smooth surface of genus `g` with `p ≥ 1` punctures is free on
`2 g + p - 1` generators. -/
theorem IsPuncturedClosedSurface.nonempty_mulEquiv_freeGroup
    (h : IsPuncturedClosedSurface g p F) (hp : 1 ≤ p) (x : F) :
    Nonempty (FundamentalGroup F x ≃* FreeGroup (Fin (2 * g + p - 1))) := by
  have := h.pathConnectedSpace x
  have := h.t2Space
  obtain ⟨S, _, hS, V, hV, ⟨f⟩⟩ := h
  have := hS.orientable.1.t2Space
  have := hS.compactSpace
  have : SecondCountableTopology S := hS.orientable.1.secondCountable
  choose e he using hS.mem_manifoldInterior
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := mem_range_self }
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have := hS.noncompactSpace_compl hne (f x)
  have : NoncompactSpace F := f.symm.isClosedEmbedding.noncompactSpace
  have : SecondCountableTopology F := f.isInducing.secondCountableTopology
  obtain ⟨r, C, hC, hrC, hr⟩ :=
    exists_homotopic_isCompact_of_finite (EuclideanSpace ℝ (Fin 2)) (S := S) V.finite_toSet
  have hfree : IsFreeGroup (FundamentalGroup F x) := by
    refine isFreeGroup_of_homotopic_isCompact (f.isCompact_preimage.2 hC)
      (r := (f.symm : C(_, F)).comp (r.comp (f : C(F, _))))
      (range_subset_iff.2 fun z => by simpa using hrC (mem_range_self (f z))) ?_ x
    have := (ContinuousMap.Homotopic.refl (f.symm : C(_, F))).comp
      (hr.comp (ContinuousMap.Homotopic.refl (f : C(F, _))))
    convert this using 1
    ext z
    simp
  have : PathConnectedSpace ↥((V : Set S)ᶜ) := f.surjective.pathConnectedSpace f.continuous
  obtain ⟨c⟩ := f.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv x
  have := IsFreeGroup.ofMulEquiv c
  obtain ⟨d⟩ := nonempty_mulEquiv_freeGroup_of_rank
    (G := FundamentalGroup ↥((V : Set S)ᶜ) (f.toHomotopyEquiv.toFun x))
    (hS.rank_abelianizedFundamentalGroup_compl hne _)
  exact ⟨(c.trans d).trans (FreeGroup.freeGroupCongr (finCongr (by rw [hV])))⟩

/-- The fundamental group of a smooth oriented closed surface of genus `g` is presented by a
product of `g` commutators. -/
theorem IsPuncturedClosedSurface.nonempty_mulEquiv_orientableWord
    (h : IsPuncturedClosedSurface g 0 F) (o : ManifoldOrientation (𝓡 2) F) (x : F) :
    Nonempty (FundamentalGroup F x ≃* PresentedGroup {SurfaceWord.orientableWord g}) := by
  have := h.pathConnectedSpace x
  have := h.t2Space
  obtain ⟨S, _, hS, V, hV, ⟨f⟩⟩ := h
  rw [Finset.card_eq_zero.1 hV] at f
  let f' : F ≃ₜ S := (f.trans (Homeomorph.setCongr (by simp))).trans (Homeomorph.Set.univ S)
  have := hS.compactSpace
  have : CompactSpace F := f'.symm.compactSpace
  obtain ⟨g', ⟨d⟩⟩ := (SurfaceCells.surfaceGroup_of_forall_mem_interior (I := 𝓡 2) (F := F)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) x).2 ⟨o⟩
  obtain ⟨c⟩ := f'.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv x
  obtain ⟨a⟩ := SurfaceWord.nonempty_addEquiv_abelianization_orientableWord g'
  obtain ⟨b⟩ := hS.firstHomology (f'.toHomotopyEquiv.toFun x)
  have hrank := ((MulEquiv.toAdditive (c.symm.trans d).abelianizationCongr).trans a).symm.trans b
  obtain rfl : g' = g := by
    have := hrank.toIntLinearEquiv.finrank_eq
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at this
    omega
  exact ⟨d⟩

end Canon

end
