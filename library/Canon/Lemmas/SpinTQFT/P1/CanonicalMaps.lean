/-
Disjoint unions and mapping cylinders of spin surfaces with p₁-structure.
-/
import Canon.Bordism.P1.Cylinder
import Canon.Lemmas.Bordism.P1.Coherence
import Canon.Lemmas.Bordism.SpinP1.Forget

/-!
# Disjoint unions and mapping cylinders of spin surfaces with `p₁`-structure

The `p₁`-structure of a disjoint union is the one given on both parts, so the canonical
diffeomorphisms of disjoint unions carry it along, and their mapping cylinders carry both
structures.

* `BordismB.SpinP1Surface.IsSum.p1Structure_eq`: the `p₁`-structure of a disjoint union.
* `BordismB.SpinP1Surface.IsSum.preserves_sumAssoc`, `preserves_sumComm`, `preserves_emptySum`,
  `preserves_sumEmpty`: the canonical diffeomorphisms.
* `BordismB.SpinP1Bordism.ofP1Cobordism`: a bordism from its parts.
* `BordismB.SpinP1Bordism.isMappingCylinder_mk`: mapping cylinders.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold.P1Lift

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {o : Orientation I M} {o' : Orientation I M'} {k : ℕ} (α : P1Lift o k) (β : P1Lift o' k)

/-- The `p₁`-structure of a disjoint union pulls back to the left part. -/
theorem isPullback_sum_inl : α.IsPullback (M' := M ⊕ M') Sum.inl (α.sum β) := fun x u =>
  congrArg (fun v : EuclideanSpace ℝ (Fin n) => α.toFun x (u.1, v))
    (BordismB.mfderiv_inl_apply (I := I) (M' := M') x u.2).symm

/-- The `p₁`-structure of a disjoint union pulls back to the right part. -/
theorem isPullback_sum_inr : β.IsPullback (M' := M ⊕ M') Sum.inr (α.sum β) := fun y u =>
  congrArg (fun v : EuclideanSpace ℝ (Fin n) => β.toFun y (u.1, v))
    (BordismB.mfderiv_inr_apply (I := I) (M := M) y u.2).symm

variable {α β}

/-- It is the only one. -/
theorem IsPullback.eq_sum {γ : P1Lift (o.sum o') k} (h : α.IsPullback (M' := M ⊕ M') Sum.inl γ)
    (h' : β.IsPullback (M' := M ⊕ M') Sum.inr γ) : γ = α.sum β :=
  (existsUnique_sum α β).unique ⟨h, h'⟩ ⟨isPullback_sum_inl α β, isPullback_sum_inr α β⟩

end Manifold.P1Lift

namespace BordismB

namespace SpinP1Surface

/-- The disjoint union of two surfaces, with given structures. -/
abbrev union (S S' : SpinP1Surface)
    (σ : Manifold.RigidSpinStructure (S.manifold.sum S'.manifold).orientation)
    (α : Manifold.P1Lift (S.manifold.sum S'.manifold).orientation 1) : SpinP1Surface :=
  ⟨S.manifold.sum S'.manifold, α, σ⟩

namespace IsSum

variable {S S' S'' : SpinP1Surface} {σ α σ' α' τ β τ' β'}

/-- The `p₁`-structure of a disjoint union is the one given on both parts. -/
theorem p1Structure_eq (h : S.IsSum S' σ α) : α = S.p1Structure.sum S'.p1Structure :=
  h.2.1.eq_sum h.2.2

/-- The associativity diffeomorphism carries the `p₁`-structures of disjoint unions. -/
theorem preserves_sumAssoc (h : S.IsSum S' σ α) (h' : S'.IsSum S'' σ' α')
    (k : (S.union S' σ α).IsSum S'' τ β) (k' : S.IsSum (S'.union S'' σ' α') τ' β') :
    ((S.union S' σ α).union S'' τ β).toP1Surface.Preserves
      (S.union (S'.union S'' σ' α') τ' β').toP1Surface
      (ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold) := by
  obtain rfl := h.p1Structure_eq
  obtain rfl := h'.p1Structure_eq
  obtain rfl := k.p1Structure_eq
  obtain rfl := k'.p1Structure_eq
  exact P1Surface.preserves_sumAssoc S.toP1Surface S'.toP1Surface S''.toP1Surface

/-- The exchange of the parts carries the `p₁`-structures of disjoint unions. -/
theorem preserves_sumComm (h : S.IsSum S' σ α) (h' : S'.IsSum S σ' α') :
    (S.union S' σ α).toP1Surface.Preserves (S'.union S σ' α').toP1Surface
      (ClosedOrientedManifold.sumComm S.manifold S'.manifold) := by
  obtain rfl := h.p1Structure_eq
  obtain rfl := h'.p1Structure_eq
  exact P1Surface.preserves_sumComm S.toP1Surface S'.toP1Surface

/-- Dropping an empty part on the right carries the `p₁`-structure. -/
theorem preserves_sumEmpty (h : S.IsSum empty σ α) :
    (S.union empty σ α).toP1Surface.Preserves S.toP1Surface
      (ClosedOrientedManifold.sumEmpty S.manifold) := by
  obtain rfl := h.p1Structure_eq
  exact P1Surface.preserves_sumEmpty S.toP1Surface

/-- Dropping an empty part on the left carries the `p₁`-structure. -/
theorem preserves_emptySum (h : empty.IsSum S σ α) :
    (empty.union S σ α).toP1Surface.Preserves S.toP1Surface
      (ClosedOrientedManifold.emptySum S.manifold) := by
  obtain rfl := h.p1Structure_eq
  exact P1Surface.preserves_emptySum S.toP1Surface

end IsSum

end SpinP1Surface

namespace SpinP1Bordism

variable {S T : SpinP1Surface}

/-- A bordism with `p₁`-structure, with a spin structure as well. -/
abbrev ofP1Cobordism (W : P1Cobordism S.toP1Surface T.toP1Surface)
    (q : Manifold.RigidSpinStructure W.bordism.orientation)
    (h₀ : W.bordism.IsSpinRestriction W.bordism.inCollar 1 q S.spin)
    (h₁ : W.bordism.IsSpinRestriction W.bordism.outCollar (-1) q T.spin) : SpinP1Bordism S T :=
  ⟨W.bordism, W.p1Structure, W.restrict_inCollar, W.restrict_outCollar, q, h₀, h₁⟩

/-- The cylinder with the product structures, its incoming end read through a diffeomorphism that
carries both structures. -/
theorem isMappingCylinder_mk {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    (hf : S.toP1Surface.Preserves T.toP1Surface f)
    {q : Manifold.RigidSpinStructure (cylinder T.manifold).orientation}
    (hq : IsProductSpin T.spin q) (h₀ h₁) :
    (ofP1Cobordism ((P1Cobordism.cylinder T.toP1Surface).relabelIn f hf) q h₀
      h₁).IsMappingCylinder f hf.orientation :=
  ⟨_, q, _, _, h₀, h₁, fun _ _ => rfl, hq, rfl⟩

end SpinP1Bordism

end BordismB
