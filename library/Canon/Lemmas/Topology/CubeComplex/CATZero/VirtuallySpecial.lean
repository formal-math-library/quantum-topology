/-
Cubulated hyperbolic groups with separable quasiconvex subgroups are virtually special.
-/
import Canon.Lemmas.CubeComplex.HalfspaceSystem.Induction
import Canon.Lemmas.CubeComplex.HalfspaceSystem.SideStabiliser
import Canon.Lemmas.GroupTheory.Quasiconvex.Separable
import Canon.Lemmas.Topology.CubeComplex.CATZero.Action

/-!
# Separable quasiconvex subgroups give virtual specialness

The stabilisers of the hyperplanes of a proper cocompact cubical action of a word-hyperbolic
group, and the stabilisers of their sides, are quasiconvex. So when all quasiconvex subgroups are
separable, products of two of them are closed and the criterion of Haglund and Wise applies.

## Main results

* `CubeComplex.IsCATZero.exists_special_quotient_of_hasSeparableQuasiconvexSubgroups`
* `CubeComplex.IsCATZero.exists_special_quotient_of_forall_halfspaceSystem`
-/

noncomputable section

universe u v

open MulAction

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {G : Type v} [Group G]
  [MulAction G X]

/-- **Haglund–Wise.** A word-hyperbolic group with separable quasiconvex subgroups and a proper
cocompact cubical action on a CAT(0) cube complex has a subgroup of finite index that acts freely
with special quotient. -/
theorem IsCATZero.exists_special_quotient_of_hasSeparableQuasiconvexSubgroups (hK : K.IsCATZero)
    (h : K.IsCubicalAction G) [ProperlyDiscontinuousSMul G X]
    [CompactSpace (orbitRel.Quotient G X)] (hG : Group.IsWordHyperbolic G)
    (hqc : Group.HasSeparableQuasiconvexSubgroups G) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsCancelSMul H X ∧
      ∃ L : CubeComplex (orbitRel.Quotient H X), K.IsQuotientComplex H L ∧ L.IsSpecial := by
  let := h.vertexAction
  let := h.hyperplaneAction
  have := h.finite_orbits_vertices
  have := hqc.residuallyFinite hG
  have hG' := hG
  obtain ⟨S, hS, hSg, -⟩ := hG'
  have hstab : ∀ p : K.Hyperplane, (stabilizer G p).IsQuasiconvex S := fun p => by
    obtain ⟨a, rfl⟩ := Quotient.exists_rep p
    exact HalfspaceSystem.isQuasiconvex_stabilizer hG (fun g _ _ _ => h.smul_step hK g)
      (h.finite_next hK) h.finite_stabilizer_vertex
      ⟨K.originVertex a, K.originVertex a.reverse, hK.step_iff.2 ⟨a, rfl, rfl, rfl⟩⟩ hS hSg
  refine hK.exists_special_quotient_of_isSeparable h (fun p => hqc S hS hSg _ (hstab p))
    (fun p A hA => ?_) fun p q _ x hx =>
      hqc.exists_normal_forall_mul_ne hG hS hSg (hstab q) (hstab p) x hx
  obtain ⟨a, rfl⟩ := Quotient.exists_rep p
  exact HalfspaceSystem.isSeparable_side hG hqc (fun g _ _ _ => h.smul_step hK g)
    (h.finite_next hK) h.finite_stabilizer_vertex
    ⟨K.originVertex a, K.originVertex a.reverse, hK.step_iff.2 ⟨a, rfl, rfl, rfl⟩⟩ hA

/-- A CAT(0) cube complex has a vertex. -/
theorem IsCATZero.nonempty_vertices (hK : K.IsCATZero) : Nonempty (K.cell 0) := by
  have := hK.1
  obtain ⟨⟨n, e, t⟩, -, -⟩ := K.existsUnique_interior (Classical.arbitrary X)
  clear t
  induction n with
  | zero => exact ⟨e⟩
  | succ n ih => exact ih (K.exists_face e 0 true).choose

/-- If every word-hyperbolic group acting properly and cofinitely on a halfspace system has
separable quasiconvex subgroups, then cubulated word-hyperbolic groups are virtually special. -/
theorem IsCATZero.exists_special_quotient_of_forall_halfspaceSystem
    (hsys : ∀ (G V P : Type (max u v)) [Group G] [MulAction G V] [MulAction G P]
      (Y : HalfspaceSystem V P), Group.IsWordHyperbolic G →
      (∀ (g : G) {v p w}, Y.Step v p w → Y.Step (g • v) (g • p) (g • w)) →
      Nonempty V → Finite (orbitRel.Quotient G V) →
      (∀ v, {p | ∃ w, Y.Step v p w}.Finite) →
      (∀ v : V, (stabilizer G v : Set G).Finite) → (∀ p, ∃ v w, Y.Step v p w) →
      Group.HasSeparableQuasiconvexSubgroups G)
    (hK : K.IsCATZero) (h : K.IsCubicalAction G) [ProperlyDiscontinuousSMul G X]
    [CompactSpace (orbitRel.Quotient G X)] (hG : Group.IsWordHyperbolic G) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsCancelSMul H X ∧
      ∃ L : CubeComplex (orbitRel.Quotient H X), K.IsQuotientComplex H L ∧ L.IsSpecial := by
  refine hK.exists_special_quotient_of_hasSeparableQuasiconvexSubgroups h hG ?_
  let := h.vertexAction
  let := h.hyperplaneAction
  have := h.finite_orbits_vertices
  have := hK.nonempty_vertices
  let V := ULift.{v} (K.cell 0)
  let P := ULift.{v} K.Hyperplane
  let : MulAction (ULift.{u} G) V :=
    { smul := fun g x => ⟨g.down • x.down⟩
      one_smul := fun x => congrArg ULift.up (one_smul G x.down)
      mul_smul := fun g g' x => congrArg ULift.up (mul_smul g.down g'.down x.down) }
  let : MulAction (ULift.{u} G) P :=
    { smul := fun g x => ⟨g.down • x.down⟩
      one_smul := fun x => congrArg ULift.up (one_smul G x.down)
      mul_smul := fun g g' x => congrArg ULift.up (mul_smul g.down g'.down x.down) }
  let Y : HalfspaceSystem V P := hK.halfspaceSystem.comapEquiv Equiv.ulift Equiv.ulift
  have hG' : Group.IsWordHyperbolic (ULift.{u} G) := hG.of_mulEquiv MulEquiv.ulift.symm
  refine (hsys (ULift.{u} G) V P Y hG' (fun g a p b hs => ?_) inferInstance ?_ (fun x => ?_)
    (fun x => ?_) fun p => ?_).of_mulEquiv hG' MulEquiv.ulift
  · exact (HalfspaceSystem.step_comapEquiv _).2
      (h.smul_step hK g.down ((HalfspaceSystem.step_comapEquiv _).1 hs))
  · refine Finite.of_surjective (fun q : orbitRel.Quotient G (K.cell 0) =>
      (Quotient.mk'' (ULift.up q.out) : orbitRel.Quotient (ULift.{u} G) V)) fun q => ?_
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G (K.cell 0)) x.down)
    exact ⟨⟦x.down⟧, Quotient.sound' ⟨ULift.up g, congrArg ULift.up hg⟩⟩
  · refine ((h.finite_next hK x.down).preimage Equiv.ulift.injective.injOn).subset ?_
    rintro p ⟨w, hw⟩
    exact ⟨w.down, (HalfspaceSystem.step_comapEquiv _).1 hw⟩
  · refine ((h.finite_stabilizer_vertex x.down).preimage ULift.down_injective.injOn).subset ?_
    exact fun g hg => congrArg ULift.down hg
  · obtain ⟨a, ha⟩ := Quotient.exists_rep p.down
    exact ⟨⟨K.originVertex a⟩, ⟨K.originVertex a.reverse⟩,
      (HalfspaceSystem.step_comapEquiv _).2 (hK.step_iff.2 ⟨a, rfl, rfl, ha⟩)⟩

end CubeComplex
