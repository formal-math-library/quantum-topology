/-
Paths of an injective set that are homotopic to paths beside a collared set.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceEdges
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Range
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Map

/-!
# The tree of the trace of a cut

An injective connected closed set which the collar of a cut keeps is cut by its trace.  When a
path of the set homotopic to one in the surface is homotopic to one in the trace, the tree of the
trace maps to the tree of the cut without folds, so injectively: a path of the set homotopic to one
off the band is homotopic to one of the set off the band.

## Main definitions

* `LowDimensionalTopology.Chambers.traceCut`: the cut in such a set.

## Main results

* `LowDimensionalTopology.Chambers.exists_trace_path`: the path off the band.
-/

noncomputable section

open Set Topology
open Canon (Piece TwoSidedCut IsPi1Injective)
open NormalSurfaces.TorusUniqueness (cutSet)
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {X : Type*} [TopologicalSpace X] (C : TwoSidedCut X) {F : Set X} (hF : IsClosed F)
  (hcF : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ F ↔ (s : X) ∈ F)

include hF hcF in
/-- The trace of a cut on a closed set which its collar keeps. -/
def traceCut : TwoSidedCut F where
  surface := Subtype.val ⁻¹' C.surface
  collar p := ⟨C.collar (⟨((p.1 : F) : X), p.1.2⟩, p.2), (hcF _ _).2 (p.1 : F).2⟩
  isCompact := hF.isClosedEmbedding_subtypeVal.isCompact_preimage C.isCompact
  isOpenEmbedding := by
    let e : (Subtype.val ⁻¹' C.surface : Set F) × ℝ ≃ₜ C.collar ⁻¹' F :=
      { toFun := fun p => ⟨(⟨((p.1 : F) : X), p.1.2⟩, p.2), (hcF _ _).2 (p.1 : F).2⟩
        invFun := fun q =>
          (⟨⟨((q : C.surface × ℝ).1 : X), (hcF _ _).1 q.2⟩, (q : C.surface × ℝ).1.2⟩,
            (q : C.surface × ℝ).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact (C.isOpenEmbedding.restrictPreimage F).comp e.isOpenEmbedding
  collar_zero s := Subtype.ext (C.collar_zero _)

variable [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hloc : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ (a : X) (l : Path a a), range l ⊆ N →
    l.Homotopic (Path.refl a))
  (hFi : IsPi1Injective F) [PathConnectedSpace F] [LocallyPathConnectedSpace F]
  (hedge : ∀ (u v : F) (d : Path u v) (w : Path (u : X) v), (∀ t, w t ∈ C.surface) →
    (d.map continuous_subtype_val).Homotopic w →
      ∃ r : Path u v, (∀ t, (r t : X) ∈ C.surface) ∧
        (r.map continuous_subtype_val).Homotopic w)
include hF hcF hloc hFi hedge

/-- **A path of the set homotopic to one off the band is homotopic to one of the set off the
band.** -/
theorem exists_trace_path {a b : F} (ha : (a : X) ∈ cutSet C.collar)
    (hb : (b : X) ∈ cutSet C.collar) (d : Path a b) (η : Path (a : X) b)
    (hη : ∀ t, η t ∈ C.surfaceᶜ) (hh : (d.map continuous_subtype_val).Homotopic η) :
    ∃ d' : Path a b, (∀ t, (d' t : X) ∈ cutSet C.collar) ∧
      (d'.map continuous_subtype_val).Homotopic η := by
  let T := traceCut C hF hcF
  let i : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hS : MapsTo i T.surface C.surface := fun z hz => hz
  have hc : MapsTo i T.surfaceᶜ C.surfaceᶜ := fun z hz => hz
  have hinj : ∀ {u v : F} (p q : Path u v),
      (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val) → p.Homotopic q :=
    fun p q => Canon.homotopic_of_isPi1Injective_range IsEmbedding.subtypeVal
      (by rw [Subtype.range_coe]; exact hFi) p q
  have hlocF : ∀ x : F, ∃ N ∈ 𝓝 x, ∀ (a : F) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x => by
    obtain ⟨N, hN, hl⟩ := hloc x
    refine ⟨Subtype.val ⁻¹' N, continuous_subtype_val.continuousAt.preimage_mem_nhds hN,
      fun c l hl' => hinj l _ ?_⟩
    exact hl _ (l.map continuous_subtype_val) (range_subset_iff.2 fun t => hl' (mem_range_self t))
  have hwall : ∀ e e' : Piece a T.surface, Piece.map i hS e = Piece.map i hS e' → e = e' := by
    intro e e' h
    obtain ⟨u, hu, p, rfl⟩ := e.exists_of
    obtain ⟨v, hv, q, rfl⟩ := e'.exists_of
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff] at h
    obtain ⟨w, hw, hq⟩ := h
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map] at hq
    have hd : ((p.symm.trans q).map continuous_subtype_val).Homotopic w := by
      refine Path.Homotopic.Quotient.eq.1 ?_
      rw [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      exact (congrArg (Quotient.trans (qmk (p.map continuous_subtype_val)).symm) hq).trans
        (by rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans])
    obtain ⟨r, hr, hrw⟩ := hedge u v (p.symm.trans q) w hw hd
    rw [← Piece.of_trans hu hv (qmk p) r hr]
    congr 1
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (hinj _ _ (Path.Homotopic.Quotient.eq.1 ?_))
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hrw]
    exact hq.symm
  have hca : a ∈ T.surfaceᶜ := cutSet_subset_compl C ha
  have hcb : b ∈ T.surfaceᶜ := cutSet_subset_compl C hb
  have key : Piece.map i hc (Piece.of (x₀ := a) hca (qmk (Path.refl a))) =
      Piece.map i hc (Piece.of hcb (qmk d)) := by
    rw [Piece.map_of, Piece.map_of, Piece.of_eq_of_iff]
    refine ⟨η, hη, ?_⟩
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (hh.trans ?_)
    rw [show (Path.refl a).map continuous_subtype_val = Path.refl (a : X) from Path.ext rfl]
    exact ⟨(Path.Homotopy.reflTrans η).symm⟩
  have huv := T.apply_eq_of_map_compl_eq C i hlocF hloc hS hc (fun _ _ => rfl) id
    (fun u v h => congrArg _ h) (fun e e' h _ => by rw [hwall e e' h]; exact ⟨rfl, rfl⟩) key
  obtain ⟨η', hη', hd⟩ := Piece.of_eq_of_iff.1 huv
  have hcut : ∀ {z : F}, (z : X) ∈ cutSet C.collar → z ∈ cutSet T.collar :=
    fun hz ⟨p, hp, e⟩ => hz ⟨_, hp, congrArg Subtype.val e⟩
  obtain ⟨d', hd', hh'⟩ := exists_pushed T η' hη' (hcut ha) (hcut hb)
  refine ⟨d', fun t => ?_, ?_⟩
  · rintro ⟨p, hp, e⟩
    have hs : (p.1 : X) ∈ F := (hcF p.1 p.2).1 (e ▸ (d' t).2)
    exact hd' t ⟨(⟨⟨p.1, hs⟩, p.1.2⟩, p.2), hp, Subtype.ext e⟩
  · refine ((hh'.map i).trans ?_).trans hh
    refine Path.Homotopic.map ?_ i
    rw [← Path.Homotopic.Quotient.eq, hd, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans]

end LowDimensionalTopology.Chambers

end
