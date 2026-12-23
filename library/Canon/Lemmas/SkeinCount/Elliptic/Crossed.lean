/-
The curves about an elliptic crossing, as a family.
-/
import Canon.Lemmas.SkeinCount.Elliptic.Classes
import Canon.Lemmas.SkeinCount.Elliptic.Isomorphic
import Canon.Lemmas.SkeinCount.Elliptic.Topology
import Canon.Lemmas.SkeinCount.Elliptic.Types
import Canon.Lemmas.SkeinCount.Magnetic.Topology
import Canon.Lemmas.SkeinCount.Walls.WallFamily

/-!
# The family of an elliptic crossing

## Main definition

* `SkeinsOnBranes.Elliptic.crossing`: a disc whose centre passes through the Lagrangian, with the
  annuli into which it is smoothed, as a family of stable maps.
-/

open Set
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Elliptic

open Wall

theorem nodes_placed_eq_empty_iff {q : ℝ ⊕ Ici (0 : ℝ)} : (placed q).nodes = ∅ ↔ q ≠ half 0 := by
  rcases q with t | g
  · exact iff_of_true rfl Sum.inl_ne_inr
  · refine (nodes_smoothed_eq_empty_iff (g := g)).trans (not_congr ?_)
    rw [half, Sum.inr.injEq, Subtype.ext_iff]
    show (g : ℝ) = 0 ↔ (g : ℝ) = max 0 0
    rw [max_self]

/-- The curves other than the disc through the Lagrangian are embedded and transverse. -/
theorem isEmbedded_curve {q : ℝ ⊕ Ici (0 : ℝ)} (h : q ≠ Sum.inl 0) (h' : q ≠ half 0) :
    (curve q).IsEmbedded ∧ (curve q).IsTransverse Flat.brane.toBraneFamily 0 := by
  rcases q with t | g
  · exact ⟨isEmbedded_disc t, isTransverse_disc (fun ht => h (congrArg Sum.inl ht)) 0⟩
  · have hg : 0 < (g : ℝ) := (mem_Ici.1 g.2).lt_of_ne' <| nodes_smoothed_eq_empty_iff.1 <|
      nodes_placed_eq_empty_iff.2 h'
    rw [show curve (Sum.inr g) = _ from smoothed_of_pos hg]
    exact ⟨isEmbedded_annulus (Real.exp_pos _), isTransverse_annulus (Real.exp_pos _) 0⟩

theorem placed_eq {q : ℝ ⊕ Ici (0 : ℝ)} {u : NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h : curve q = u) :
    placed q = magnet.lift u fun p => by subst h; exact curve_mem_space q p := by
  subst h
  rfl

theorem curve_half_zero :
    curve (half 0) = disc 0 {s(Disc.middle, Disc.middle)} isNodeSet_middle := by
  show smoothed (max 0 0) = _
  rw [max_self, smoothed_zero]

/-- The disc with a node has the disc for its normalisation. -/
theorem isomorphic_normalisation :
    (placed (Sum.inl 0)).Isomorphic (placed (half 0)).normalisation := by
  rw [placed_eq curve_half_zero]
  exact .refl (placed (Sum.inl 0))

/-- The only point of a disc that can be a node is its centre, for the parameter zero. -/
theorem eq_of_mem_nodes {t : ℝ} {u : Curve magnet.symplectic (range (magnet.brane.map 0))}
    {e : (placed (Sum.inl t)).carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier}
    (he : ∀ p, u.toFun (e p) = (placed (Sum.inl t)).toFun p) {q : Sym2 u.carrier}
    (hq : q ∈ u.nodes) : t = 0 ∧ q = Sym2.map e s(Disc.middle, Disc.middle) := by
  induction q with | _ a b
  obtain ⟨a, rfl⟩ : ∃ a', e a' = a := e.surjective a
  obtain ⟨b, rfl⟩ : ∃ b', e b' = b := e.surjective b
  obtain ⟨h1, -, h2, -⟩ := u.isNodeSet _ _ hq
  rw [he, he] at h1
  obtain rfl : a = b := (isEmbedded_disc t).2.1 (congrArg Subtype.val h1)
  have h3 : a ∈ (𝓡∂ 2).interior Surface :=
    (BorderedRiemannSurface.apply_mem_interior_iff e a).1 (h2 rfl)
  have h4 := u.mapsTo_elliptic _ hq
  rw [he] at h4
  obtain ⟨m, hm⟩ := h4
  have h5 : discMap t (val a) ∈ range Flat.real := ⟨m, congrArg Subtype.val hm⟩
  obtain rfl : a = Disc.middle := by
    by_contra h
    exact (interior_disc t h3 h).1 h5
  refine ⟨?_, rfl⟩
  by_contra ht
  exact ((isTransverse_disc ht 0).2.2 _ ⟨h3, notMem_empty _⟩).1 h5

/-- A map whose normalisation is one of the curves is one of them too. -/
theorem exists_isomorphic (u : Curve magnet.symplectic (range (magnet.brane.map 0)))
    (q : ℝ ⊕ Ici (0 : ℝ)) (h : (placed q).Isomorphic u.toNodalMap.normalisation) :
    (placed q).Isomorphic u.toNodalMap ∨
      q = Sum.inl 0 ∧ (placed (half 0)).Isomorphic u.toNodalMap := by
  by_cases hu : u.nodes = ∅
  · exact .inl (h.trans (NodalMap.isomorphic_normalisation hu).symm)
  rcases q with t | g
  · obtain ⟨e, he, heu, -⟩ := h
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hu
    obtain ⟨rfl, -⟩ := eq_of_mem_nodes heu hq
    refine .inr ⟨rfl, ?_⟩
    rw [placed_eq curve_half_zero]
    refine ⟨e, he, heu, ((congrArg (Sym2.map e '' ·) (Finset.coe_singleton _)).trans
      image_singleton).trans ?_⟩
    exact (Set.eq_singleton_iff_nonempty_unique_mem.2
      ⟨⟨q, hq⟩, fun q' hq' => (eq_of_mem_nodes heu hq').2⟩).symm
  · have hq : Sum.inr g ≠ half 0 := nodes_placed_eq_empty_iff.1 (h.nodes_eq_empty_iff.2 rfl)
    obtain ⟨h1, h2⟩ := isEmbedded_curve Sum.inr_ne_inl hq
    refine absurd (Curve.nodes_eq_empty h (MagneticTerm.isEmbedded_lift h1).2.1 fun p hp => ?_) hu
    exact ((MagneticTerm.isTransverseOff_lift h2).2.2 p ⟨hp, notMem_empty _⟩).1

/-- **The curves about an elliptic crossing.** -/
abbrev crossing : WallFamily magnet.brane curveClass where
  curve := placed
  eq_of_isomorphic q q' h := eq_of_isomorphic q q' (MagneticTerm.isomorphicWithNodes_lift_iff.1 h)
  hasCurveTopology := MagneticTerm.hasCurveTopology_lift curve_mem_space hasCurveTopology_curve
  isCurveAt := isCurveAt_placed
  nodes_eq_empty_iff _ := nodes_placed_eq_empty_iff
  isEmbedded _ h h' := (isEmbedded_curve h h').imp MagneticTerm.isEmbedded_lift
    MagneticTerm.isTransverseOff_lift
  isomorphic_normalisation := isomorphic_normalisation
  exists_isomorphic := exists_isomorphic
  topologicalType_inl t := (topologicalType_disc t).trans (topologicalType_disc 0).symm
  topologicalType_half _ := (topologicalType_smoothed _).trans (topologicalType_smoothed _).symm

end SkeinsOnBranes.Elliptic
