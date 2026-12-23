import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.CutSystem
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Marking
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarMap

/-!
# Marked maps between two surfaces in one thickened graph

Two closed surfaces, each mapped to the shell of a thickened graph bijectively on fundamental
groups, are diffeomorphic so that the two maps agree on loops up to a change of base point, and
either has a cut system null-homotopic below height one.

## Main results

* `Canon.GraphThickening.EndModel.exists_markedMap`
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- A tie followed by the change of base point along its path changes nothing. -/
theorem equivOfPath_tieHom {X : Type*} [TopologicalSpace X] {x a : X} (w : Path x a)
    (z : FundamentalGroup X a) : FundamentalGroup.fundamentalGroupMulEquivOfPath w
      (AxisPunctures.tieHom (cls w) z) = z := by
  induction z using Path.Homotopic.Quotient.ind with | mk l => ?_
  change (cls w).symm.trans ((((cls w).trans (cls l)).trans (cls w).symm).trans (cls w)) = cls l
  simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (cls w).symm]

namespace GraphThickening

variable {X : Type} [TopologicalSpace X] {T : GraphThickening X} {E : Finset (Fin T.edgeCount)}

/-- Two surfaces read in the cut shell, with a marked map between them. -/
theorem EndModel.exists_markedMap
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (hE : 2 ≤ E.card) {S S' : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    [ConnectedSpace S'.carrier] (p : C(S.carrier, T.shell)) (p' : C(S'.carrier, T.shell))
    (hp : ∀ x, Bijective (FundamentalGroup.map p x))
    (hp' : ∀ x, Bijective (FundamentalGroup.map p' x)) (M : EndModel p E) (M' : EndModel p' E) :
    homTwoCard S.carrier = 2 ^ (2 * E.card) ∧ homTwoCard S'.carrier = 2 ^ (2 * E.card) ∧
    ∃ (b : Fin E.card → ℝ × ℝ → S.carrier) (φ : S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S'.carrier)
      (x : S.carrier) (q : Path (p x) (p' (φ x))),
      (∀ i, IsAnnularBand (𝓡 2) (b i)) ∧ Pairwise (Disjoint on fun i => range (b i)) ∧
      IsConnected (coreCompl b) ∧
      (∀ i, ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S.carrier),
        (∀ x, R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ = b i (x, 0)) ∧
        ((setInclusion T.shell_subset_height).comp (p.comp R)).Nullhomotopic) ∧
      ∀ a : Path x x, ((a.map p.continuous).trans q).Homotopic
        (q.trans (a.map (p'.comp (φ : C(S.carrier, S'.carrier))).continuous)) := by
  have hS := homTwoCard_eq_of_holeModel hmodel p hp
  have hS' := homTwoCard_eq_of_holeModel hmodel p' hp'
  obtain ⟨b, hb, hbd, hbc, hnull⟩ := (exists_cutSystem hmodel.1 p hp hS.le).2
  obtain ⟨q, θ, hθ, hB, η, hC⟩ := M.exists_marking M' hmodel (by omega) hS' (hp' _)
  have hcc := coreCompl_comp_equiv M'.band (M.edge.trans M'.edge.symm)
  obtain ⟨φ, w, hw⟩ := exists_diffeomorph_of_planarLoops
    (e' := fun i => M'.band (M'.edge.symm (M.edge i))) hE hS hS' M.isAnnularBand M.disjoint
    M.isConnected (fun i => M'.isAnnularBand _)
    (fun i j hij => M'.disjoint ((M.edge.trans M'.edge.symm).injective.ne hij))
    ((congrArg IsConnected hcc).mpr M'.isConnected) M.base.2
    ((Set.ext_iff.1 hcc _).2 M'.base.2) θ hB hC
  set Q := q.trans (w.map p'.continuous) with hQ
  refine ⟨hS, hS', b, φ, M.base, Q, hb, hbd, hbc, hnull, fun a => ?_⟩
  have h2 : FundamentalGroup.fundamentalGroupMulEquivOfPath Q
      (FundamentalGroup.map p (M.base : S.carrier) (FundamentalGroup.fromPath (cls a))) =
      FundamentalGroup.map p' (φ M.base) (FundamentalGroup.map
        (⟨φ, φ.continuous⟩ : C(S.carrier, S'.carrier)) _ (FundamentalGroup.fromPath (cls a))) := by
    rw [hQ, equivOfPath_trans, ← hθ, ← map_equivOfPath, hw, equivOfPath_tieHom]
  have h3 : (cls Q).symm.trans ((cls (a.map p.continuous)).trans (cls Q)) =
      cls (a.map (p'.comp (φ : C(S.carrier, S'.carrier))).continuous) := h2
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans (a.map _) Q,
    Path.Homotopic.Quotient.mk_trans Q, ← h3, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end GraphThickening

end Canon

end
