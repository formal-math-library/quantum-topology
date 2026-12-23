/-
Compact manifolds with boundary in closed manifolds.
-/
import Canon.Lemmas.Manifold.ClosedModel
import Canon.Lemmas.Manifold.CollarSqueeze
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Manifold.ModelChangeEuclidean

/-!
# Compact manifolds with boundary in closed manifolds

A compact oriented manifold with boundary is squeezed along a collar into its interior, and a
compact part of the interior lies in a closed oriented manifold.

## Main results

* `Manifold.exists_closed_embedding`: the embedding.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-- **A compact oriented manifold with boundary is embedded in a closed oriented one.** -/
theorem exists_closed_embedding {m : ℕ} {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
    [IsManifold (𝓡∂ (m + 1)) ∞ W] [Nonempty W] (o : Orientation (𝓡∂ (m + 1)) W) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CompactSpace X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X) (_ : IsManifold (𝓡 (m + 1)) ∞ X)
      (oX : Orientation (𝓡 (m + 1)) X) (j : W → X),
        ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j ∧ Injective j ∧
        ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w →
          IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ j w ∧ o.PreservesAt oX j w := by
  classical
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.boundaryChartedSpace (m + 1) W
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.isManifold_boundary (m + 1) W
  have hbc : IsClosed ((𝓡∂ (m + 1)).boundary W) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := W) (n := ∞) (by simp)
  have : CompactSpace ((𝓡∂ (m + 1)).boundary W) := isCompact_iff_compactSpace.1 hbc.isCompact
  obtain ⟨c, hc, hco, hc0, hcint⟩ := exists_collar_boundary_halfSpace (m := m) (M := W)
  obtain ⟨Φ, hmono, hlow, hR⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hΦ0 : Φ 0 = 1 := by rw [hlow 0 zero_le_one, zero_add]
  have h0 : (0 : ℝ) ≤ Φ 0 := hΦ0.ge.trans' zero_le_one
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.trans (hmono.monotone ht)
  set S := collarTwist c Φ
  have hSs : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ S :=
    contMDiff_collarTwist hc hco.injective Φ.contMDiff.contDiff hnn hR
  have hSi : Injective S := injective_collarTwist hco.injective hnn hmono.injective.injOn
  have hzero : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint w → w ∉ c '' {q | halfLineCoord q.1 = 0} := by
    rintro _ hw ⟨⟨t, x⟩, ht, rfl⟩
    have ht' : t = halfLineMk 0 := by rw [← show halfLineCoord t = 0 from ht, halfLineMk_coord]
    rw [ht', hc0] at hw
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hw x.2
  have hSint : ∀ w, (𝓡∂ (m + 1)).IsInteriorPoint (S w) := fun w => by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    refine (range_collarTwist_of_strictMono hco.injective Φ hmono h0).le (mem_range_self w)
      ⟨(halfLineMk 0, ⟨S w, h⟩), ?_, hc0 ⟨S w, h⟩⟩
    show halfLineCoord (halfLineMk 0) < Φ 0
    rw [halfLineCoord_mk_of_nonneg le_rfl, hΦ0]
    exact one_pos
  -- the interior, charted over the Euclidean space
  let C : TopologicalSpace.Opens W := ⟨((𝓡∂ (m + 1)).boundary W)ᶜ, hbc.isOpen_compl⟩
  have hC : ∀ w : C, (𝓡∂ (m + 1)).IsInteriorPoint w := fun w =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      ((ModelWithCorners.isInteriorPoint_or_isBoundaryPoint _).resolve_right w.2)
  have : BoundarylessManifold (𝓡∂ (m + 1)) C := ⟨fun {w} => hC w⟩
  let e := OverEuclidean.diffeomorph (m + 1) C ∞
  let f : OverEuclidean (m + 1) C → W := fun a => (e.symm a).1
  have hf : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ f := fun a =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W (e.symm.isLocalDiffeomorph a)
      (isLocalDiffeomorph_subtype_val C _)
  have hfi : Injective f := Subtype.val_injective.comp e.symm.injective
  have hfr : range f = ((𝓡∂ (m + 1)).boundary W)ᶜ := by
    rw [show f = Subtype.val ∘ e.symm from rfl, range_comp,
      show range e.symm = univ from e.symm.surjective.range_eq, image_univ]
    exact Subtype.range_val
  have hf1 : ContMDiff (𝓡 (m + 1)) (𝓡∂ (m + 1)) 1 f := hf.contMDiff.of_le (by simp)
  obtain ⟨oA, hoA, -⟩ := Orientation.existsUnique_preserves o hf1 fun a =>
    ((hf a).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨a₀, -⟩ : S (Classical.arbitrary W) ∈ range f := by
    rw [hfr]
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hSint _)
  have : Nonempty (OverEuclidean (m + 1) C) := ⟨a₀⟩
  have : SecondCountableTopology (EuclideanHalfSpace (m + 1)) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin (m + 1)) // 0 ≤ x 0})
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace (m + 1)) W
  have : SecondCountableTopology (OverEuclidean (m + 1) C) :=
    inferInstanceAs (SecondCountableTopology C)
  obtain ⟨X, _, _, _, _, _, oX, G, ι, hG, hιd, hιi, hιo, hK⟩ := exists_closedModel hf hfi hoA hf hfi
    hoA (isCompact_range hSs.continuous) (by
      rw [union_self, hfr]
      rintro _ ⟨w, rfl⟩
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hSint w))
  -- the inverse of the embedding of the open part
  let G' : TopologicalSpace.Opens X := ⟨G, hG⟩
  let κ : G' → W := fun x => ι x
  have hκ : IsLocalDiffeomorph (𝓡 (m + 1)) (𝓡∂ (m + 1)) ∞ κ := fun x =>
    IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W (isLocalDiffeomorph_subtype_val G' x) (hιd x x.2)
  have hκi : Injective κ := fun x y h => Subtype.ext (hιi x.2 y.2 h)
  obtain ⟨x₀, hx₀, -⟩ := hK (mem_range_self (Classical.arbitrary W))
  have : Nonempty G' := ⟨⟨x₀, hx₀⟩⟩
  have hg : ∀ x, invFun κ (κ x) = x := leftInverse_invFun hκi
  have hSκ : ∀ w, κ (invFun κ (S w)) = S w := fun w => invFun_eq (by
    obtain ⟨x, hx, h⟩ := hK (mem_range_self w)
    exact ⟨⟨x, hx⟩, h⟩)
  have hgS : ContMDiff (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ fun w => invFun κ (S w) := fun w => by
    have h := contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hκ hg (invFun κ (S w))
    rw [hSκ] at h
    exact h.comp w (hSs w)
  refine ⟨X, _, ‹_›, ‹_›, _, ‹_›, oX, fun w => (invFun κ (S w)).1, contMDiff_subtype_val.comp hgS,
    fun w w' h => hSi ?_, fun w hw => ?_⟩
  · rw [← hSκ w, ← hSκ w', Subtype.ext h]
  · have hd : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ S w :=
      isLocalDiffeomorphAt_collarTwist_of_notMem_zero hc hco.injective Φ hmono h0 hR (hzero w hw)
    have ho : o.PreservesAt o S w :=
      o.preservesAt_collarTwist_of_notMem_zero hc hco.injective Φ hmono h0 hR (hzero w hw)
    have hjd : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ (fun w => (invFun κ (S w)).1) w :=
      IsLocalDiffeomorphAt.comp (𝓡 (m + 1)) X (isLocalDiffeomorphAt_of_comp_left hκi (hκ _)
        (isLocalDiffeomorphAt_congr_of_eventuallyEq hd
          (.of_forall fun w => (hSκ w).symm)))
        (isLocalDiffeomorph_subtype_val G' _)
    refine ⟨hjd, Orientation.PreservesAt.of_comp_left (g := ι) (hιo _ (invFun κ (S w)).2)
      (ho.congr_of_eventuallyEq (.of_forall fun w => (hSκ w).symm))
      ((hιd _ (invFun κ (S w)).2).mdifferentiableAt (by simp)) (hjd.mdifferentiableAt (by simp))⟩

end Manifold
