import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.CoreEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Rounding

/-!
# The edge of a moved part of a core

If the part of a core in the piece goes homeomorphically onto the meet of the side and a further
side, edge to edge and by moves within the piece, then the edge of this meet is connected and discs
of the piece retreat into it.

Route: a loop of the new edge that bounds a disc in the piece comes from one of the edge of the
part, which bounds one in the part and so, this edge being a surface, in that edge.

## Main results

* `Canon.Sutured.Frame.hasPlaneCharts_coreEdge`
* `Canon.Sutured.Frame.isConnected_discsRetreat_of_moved`
* `Canon.Sutured.isConnected_discsRetreat_preimage`, `Canon.Sutured.preimage_zeros_min`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {O : Set SphereThree} {P : Piece SphereThree}

/-- The edge of the part of a core in the piece is a surface. -/
theorem Frame.hasPlaneCharts_coreEdge (F : Frame O P) (i : Fin F.card) :
    HasPlaneCharts {x | min (P.height x) (F.core i x) = 0} := by
  have hcs := (F.isStage i).isCompactSide
  obtain ⟨Φ, X, τ, -, h, -, -, -⟩ := exists_isRaisingFlow P.isCompactSide.contMDiff hcs.contMDiff
    (contMDiff_const (c := (0 : ℝ))) P.isCompactSide.regular hcs.regular (F.core_transverse i)
    isCompact_empty (by simp) (by simp)
  have hδ : 0 < τ / 64 := by linarith [h.pos]
  obtain ⟨e, -⟩ := h.exists_edge_homeomorph hδ le_rfl
  obtain ⟨cs, -⟩ := exists_isSurfaceIn_zeros
    (contMDiff_roundedMeet P.isCompactSide.contMDiff hcs.contMDiff (τ / 64))
    fun x hx => h.roundedMeet_regular hδ le_rfl hx
  intro y
  obtain ⟨ψ, hψ⟩ := (hasPlaneCharts_of_chartedSpace_euclidean :
    HasPlaneCharts {x // roundedMeet (τ / 64) P.height (F.core i) x = 0}) (e y)
  exact ⟨e.toOpenPartialHomeomorph.trans ψ, by simpa using hψ⟩

/-- The edge of a moved part of a core is connected and discs of the piece retreat into it. -/
theorem Frame.isConnected_discsRetreat_of_moved (F : Frame O P) (i : Fin F.card)
    {g : SphereThree → ℝ}
    (Q : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} ≃ₜ {x | 0 ≤ P.height x ∧ 0 ≤ g x})
    {R : ℝ × SphereThree → SphereThree}
    (hR : ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}))
    (hRm : MapsTo R (Icc (0 : ℝ) 1 ×ˢ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}) P.side)
    (hR01 : ∀ x : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, R (0, x) = x ∧ R (1, x) = Q x)
    (hQ : ∀ x : {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x},
      min (P.height x) (F.core i x) = 0 ↔ min (P.height (Q x : SphereThree)) (g (Q x)) = 0) :
    IsConnected {x | min (P.height x) (g x) = 0} ∧
      Chartwise.DiscsRetreat P.side {x | min (P.height x) (g x) = 0} := by
  set E := {x | min (P.height x) (F.core i x) = 0}
  set E' := {x | min (P.height x) (g x) = 0}
  have hEA : E ⊆ {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x} := fun x hx =>
    ⟨hx.ge.trans (min_le_left _ _), hx.ge.trans (min_le_right _ _)⟩
  have hEB : E' ⊆ {x | 0 ≤ P.height x ∧ 0 ≤ g x} := fun x hx =>
    ⟨hx.ge.trans (min_le_left _ _), hx.ge.trans (min_le_right _ _)⟩
  let to' : C(E, E') := ⟨fun x => ⟨(Q ⟨x, hEA x.2⟩ : SphereThree), (hQ ⟨x, hEA x.2⟩).1 x.2⟩,
    by fun_prop⟩
  have hsymm : ∀ x : E', min (P.height (Q.symm ⟨x, hEB x.2⟩ : SphereThree))
      (F.core i (Q.symm ⟨x, hEB x.2⟩ : SphereThree)) = 0 := fun x => (hQ _).2 (by
    have := congrArg Subtype.val (Q.apply_symm_apply ⟨x, hEB x.2⟩)
    rw [this]
    exact x.2)
  let back : C(E', E) := ⟨fun x => ⟨(Q.symm ⟨x, hEB x.2⟩ : SphereThree), hsymm x⟩, by fun_prop⟩
  have hinv : ∀ x, to' (back x) = x := fun x => Subtype.ext (by simp [to', back])
  refine ⟨?_, .of_nullhomotopic fun γ γ' he hnull => ?_⟩
  · have : ConnectedSpace E := isConnected_iff_connectedSpace.1 (F.isConnected_coreEdge i)
    exact isConnected_iff_connectedSpace.2 ((Surjective.connectedSpace
      (f := to') (fun x => ⟨back x, hinv x⟩) to'.continuous))
  let γE : C(Circle, E) := back.comp γ
  let γA : C(Circle, {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}) := ⟨fun z => ⟨γE z, hEA (γE z).2⟩,
    (continuous_subtype_val.comp γE.continuous).subtype_mk _⟩
  let inc : C({x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}, P.side) :=
    ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hom : (inc.comp γA).Homotopic γ' := ⟨{
    toFun := fun q => ⟨R (q.1, γA q.2), hRm ⟨q.1.2, (γA q.2).2⟩⟩
    continuous_toFun := (hR.comp_continuous (by fun_prop)
      fun q => ⟨q.1.2, (γA q.2).2⟩).subtype_mk _
    map_zero_left := fun z => Subtype.ext (hR01 (γA z)).1
    map_one_left := fun z => Subtype.ext (by
      refine (hR01 (γA z)).2.trans ?_
      exact (congrArg Subtype.val (hinv (γ z))).trans (he z)) }⟩
  obtain ⟨c, hc⟩ := hnull
  have hA : γA.Nullhomotopic :=
    (F.discsRetreat i).nullhomotopic γA (inc.comp γA) (fun _ => rfl) ⟨c, hom.trans hc⟩
  have hE := (F.discsRetreat_coreEdge i (F.hasPlaneCharts_coreEdge i)).nullhomotopic γE γA
    (fun _ => rfl) hA
  rw [show γ = to'.comp γE from ContinuousMap.ext fun z => (hinv (γ z)).symm]
  exact hE.comp_right _

/-- A homeomorphism of the space that keeps the side of the piece pulls connected sets into which
its discs retreat back to such sets. -/
theorem isConnected_discsRetreat_preimage {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N} (T : N ≃ₜ N)
    (hT : MapsTo T P.side P.side) {S : Set N}
    (hS : IsConnected S ∧ Chartwise.DiscsRetreat P.side S) :
    IsConnected (T ⁻¹' S) ∧ Chartwise.DiscsRetreat P.side (T ⁻¹' S) := by
  exact ⟨congrFun T.image_symm S ▸ hS.1.image T.symm T.symm.continuous.continuousOn,
    fun f hf hfP hfS => hS.2.preimage T f hf (fun z hz => hT (hfP hz)) hfS⟩

/-- A map that keeps the sign of a function pulls the zeros of its minimum with another back to
those of the minimum with the composite. -/
theorem preimage_zeros_min {X : Type*} (T : X → X) {h g : X → ℝ}
    (hT : ∀ x, (0 < h (T x) ↔ 0 < h x) ∧ (h (T x) = 0 ↔ h x = 0)) :
    T ⁻¹' {x | min (h x) (g x) = 0} = {x | min (h x) (g (T x)) = 0} := by
  ext x
  have hneg : ∀ {a c : ℝ}, a < 0 → min a c ≠ 0 := fun ha he => ha.not_ge (he ▸ min_le_left _ _)
  have hpos : ∀ {a c : ℝ}, 0 < a → (min a c = 0 ↔ c = 0) := fun {a c} ha =>
    ⟨fun he => ((min_choice a c).resolve_left fun e => ha.ne' (e.symm.trans he)).symm.trans he,
      fun he => he.symm ▸ min_eq_right ha.le⟩
  show min (h (T x)) (g (T x)) = 0 ↔ min (h x) (g (T x)) = 0
  rcases lt_trichotomy (h x) 0 with h' | h' | h'
  · have hlt : h (T x) < 0 := lt_of_not_ge fun hge => hge.eq_or_lt.elim
      (fun he => h'.ne ((hT x).2.1 he.symm)) fun hp => ((hT x).1.1 hp).not_gt h'
    exact iff_of_false (hneg hlt) (hneg h')
  · rw [h', (hT x).2.2 h']
  · rw [hpos ((hT x).1.2 h'), hpos h']

end Canon.Sutured

end
