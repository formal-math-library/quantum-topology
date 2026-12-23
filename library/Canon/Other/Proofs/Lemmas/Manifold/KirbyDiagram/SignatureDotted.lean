import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LinkExteriorClasses
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Other.Proofs.Manifold.KirbyDiagram
import Mathlib.Analysis.Convex.Contractible

/-!
# The linking of the dotted components

Components that bound disjoint discs do not link, so the linking matrix of zero-framed dotted
components vanishes.

## Main results

* `Canon.Link.IsSpanningDiscs.linkingNumber_eq_zero`
* `Canon.SpatialFramedLink.linkingMatrix_eq_zero_of_isSpanningDiscs`
-/

noncomputable section

open Set Metric Function
open scoped Real

namespace Canon

/-- Components with disjoint spanning discs do not link. -/
theorem Link.IsSpanningDiscs.linkingNumber_eq_zero {L : Link} {S : Finset (Fin L.numComponents)}
    {Δ : Fin L.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)} (hΔ : L.IsSpanningDiscs S Δ)
    {i j : Fin L.numComponents} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    L.linkingNumber hij = 0 := by
  set G := L.sublink {j}
  have hG : ∀ l, G.curve l = L.curve j := fun l =>
    congrArg L.curve (Finset.mem_singleton.1 (({j} : Finset _).orderEmbOfFin_mem rfl l))
  set D := Δ i '' closedBall (0 : ℂ) 1
  have hγD : ∀ t, L.curve i t ∈ D := fun t => by
    obtain ⟨w, hw, he⟩ := (hΔ.boundary i hi).ge ⟨t, rfl⟩
    exact ⟨w, sphere_subset_closedBall hw, he⟩
  have hDG : D ⊆ G.complement := by
    rintro _ ⟨w, hw, rfl⟩ hm
    obtain ⟨l, s, hs⟩ := mem_iUnion.1 hm
    obtain ⟨w', hw', he⟩ := (hΔ.boundary j hj).ge ⟨s, rfl⟩
    rw [hG] at hs
    exact hij (hΔ.eq_imp i hi j hj w hw w' (sphere_subset_closedBall hw') (hs.symm.trans he.symm)).1
  have hd : ∀ l, AreDisjointLoops (L.curve i) (G.curve l) := fun l =>
    (hG l).symm ▸ L.areDisjointLoops hij
  have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : ContractibleSpace ↥(closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let E : ↥(closedBall (0 : ℂ) 1) ≃ ↥D := Equiv.Set.imageOfInjOn (Δ i) (closedBall (0 : ℂ) 1)
    fun w hw w' hw' he => (hΔ.eq_imp i hi i hi w hw w' hw' he).2
  have hE : Continuous E := continuous_induced_rng.2
    (show Continuous fun w : ↥(closedBall (0 : ℂ) 1) => Δ i w from
      (hΔ.smooth i hi).continuous.comp continuous_subtype_val)
  let Φ : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥D := hE.homeoOfEquivCompactToT2
  have : ContractibleSpace ↥D := Φ.symm.contractibleSpace
  obtain ⟨z, c, lC, hlC, hang⟩ := G.exists_conj_loop (L.smooth i).continuous (L.periodic i) hd
    ⟨L.curve i 0, hDG (hγD 0)⟩
  let incl : C(↥D, ↥G.complement) := ⟨inclusion hDG, continuous_inclusion hDG⟩
  have hz : (z : EuclideanSpace ℝ (Fin 3)) = L.curve i 0 := by simpa using hlC 0
  let z' : ↥D := ⟨z, hz ▸ hγD 0⟩
  let p : Path z' z' :=
    { toFun := fun t => ⟨lC t, (hlC t).symm ▸ hγD t⟩
      continuous_toFun := (continuous_subtype_val.comp lC.continuous).subtype_mk _
      source' := Subtype.ext (congrArg Subtype.val lC.source :)
      target' := Subtype.ext (congrArg Subtype.val lC.target :) }
  have h0 : lC.Homotopic (Path.refl z) :=
    (SimplyConnectedSpace.paths_homotopic p (Path.refl z')).map incl
  have h1 : ((c.trans lC).trans c.symm).Homotopic (Path.refl _) :=
    ((Path.Homotopic.hcomp (Path.Homotopic.hcomp (Path.Homotopic.refl c) h0)
      (Path.Homotopic.refl c.symm)).trans
        ((Path.Homotopic.hcomp ⟨Path.Homotopy.transRefl c⟩ (Path.Homotopic.refl c.symm)).trans
          ⟨(Path.Homotopy.reflTransSymm c).symm⟩))
  have hl : 0 < G.numComponents := by simp [G, Link.sublink]
  have h := hang ⟨0, hl⟩
  rw [Path.Homotopic.Quotient.eq.2 h1] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · simp only [Link.linkingNumber, Canon.linkingNumber, hG]
  · rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl _)) =
      (1 : FundamentalGroup ↥G.complement _) from rfl, map_one, map_one]
    rfl

/-- The linking matrix of zero-framed components with disjoint spanning discs is zero. -/
theorem SpatialFramedLink.linkingMatrix_eq_zero_of_isSpanningDiscs {F : SpatialFramedLink}
    {S : Finset (Fin F.numComponents)}
    {Δ : Fin F.numComponents → ℂ → EuclideanSpace ℝ (Fin 3)}
    (hΔ : F.toLink.IsSpanningDiscs S Δ) (h0 : ∀ i ∈ S, F.framingNumber i = 0)
    {i j : Fin F.numComponents} (hi : i ∈ S) (hj : j ∈ S) : F.linkingMatrix i j = 0 := by
  by_cases hij : i = j
  · subst hij
    exact (dif_pos rfl).trans (h0 i hi)
  · exact (dif_neg hij).trans (hΔ.linkingNumber_eq_zero hi hj hij)

end Canon

end
