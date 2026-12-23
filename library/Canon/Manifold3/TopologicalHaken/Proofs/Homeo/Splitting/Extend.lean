/-
A rigid splitting of a normal subgroup extends to an action of the group.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Correspondence

/-!
# Extending a rigid splitting to a larger group

An automorphism of a group with a rigid splitting moves its tree in only one way.  So, when the
group is a normal subgroup `P` of a group `O`, conjugation gives an action of `O` on the tree
that extends the action of `P` and keeps adjacency and small vertices.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidSplitting.equivariant_unique`.
* `LowDimensionalTopology.Splitting.IsRigidSplitting.extendedAction`.
-/

open SimpleGraph MulAction Canon.TreeSplitting

noncomputable section

namespace LowDimensionalTopology.Splitting

universe u

namespace IsRigidSplitting

section Unique

variable {O O' : Type u} [Group O] [Group O'] {V V' : Type} [MulAction O V] [MulAction O' V']
  {T : SimpleGraph V} {T' : SimpleGraph V'} {P : Subgroup O} {P' : Subgroup O'}
  {small : Set V} {small' : Set V'} {fibre : V → O} {fibre' : V' → O'}

/-- An equivariant isomorphism of the trees is determined by the isomorphism of the groups. -/
theorem equivariant_unique (h : IsRigidSplitting P T small fibre)
    (h' : IsRigidSplitting P' T' small' fibre') (e : O ≃* O') (he : ∀ g, g ∈ P ↔ e g ∈ P')
    {f f' : V → V'} (hf : ∀ g ∈ P, ∀ v, f (g • v) = e g • f v)
    (hf' : ∀ g ∈ P, ∀ v, f' (g • v) = e g • f' v)
    (hfi : Function.Injective f) (hfa : ∀ v w, T.Adj v w → T'.Adj (f v) (f w))
    (hfa' : ∀ v w, T.Adj v w → T'.Adj (f' v) (f' w)) : f = f' := by
  have hrig : ∀ v ∉ small, f v = f' v := fun v hv =>
    h.imageVertex_unique h' e he hv (fun g hg hgv => by rw [← hf g hg, hgv])
      fun g hg hgv => by rw [← hf' g hg, hgv]
  funext v
  by_cases hv : v ∈ small
  · obtain ⟨a, b, ha, hb, hab, hiff, -⟩ := h.small_nbrs v hv
    refine h'.small_eq (hfi.ne hab) (hfa v a ((hiff a).2 (Or.inl rfl)))
      (hfa v b ((hiff b).2 (Or.inr rfl))) ?_ ?_
    · rw [hrig a ha]; exact hfa' v a ((hiff a).2 (Or.inl rfl))
    · rw [hrig b hb]; exact hfa' v b ((hiff b).2 (Or.inr rfl))
  · exact hrig v hv

end Unique

section Small

variable {O : Type u} [Group O] {V : Type} [MulAction O V] {T : SimpleGraph V} {P : Subgroup O}
  [P.Normal] {small : Set V} {fibre : V → O}

/-- The group keeps the set of small vertices. -/
theorem smul_mem_small_iff (h : IsRigidSplitting P T small fibre) (g : O) {v : V} :
    g • v ∈ small ↔ v ∈ small := by
  have key : ∀ (k : O) (w : V), w ∉ small → k • w ∉ small := fun k w hw hs => by
    obtain ⟨a, b, hab⟩ := (h.rigid w hw).1
    have hmem : ∀ x : ↥(stabilizer O w ⊓ P), (k * x * k⁻¹) • k • w = k • w := fun x => by
      rw [mul_smul, mul_smul, inv_smul_smul, show (x : O) • w = w from x.2.1]
    have hc := (h.small_squares _ hs (k * a * k⁻¹) (‹P.Normal›.conj_mem _ a.2.2 k)
      (k * b * k⁻¹) (‹P.Normal›.conj_mem _ b.2.2 k) (hmem a) (hmem b)).eq
    refine hab (Subtype.ext ?_)
    refine mul_left_cancel (a := k) (mul_right_cancel (b := k⁻¹) ?_)
    simpa [mul_assoc] using hc
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · by_contra hv
    exact key g v hv hs
  · by_contra hv
    exact key g⁻¹ _ hv (by rwa [inv_smul_smul])

end Small

section Extend

variable {O : Type u} [Group O] {P : Subgroup O} [P.Normal] {V : Type} [MulAction ↥P V]
  {T : SimpleGraph V} {small : Set V} {fibre : V → ↥P}
  (h : IsRigidSplitting (⊤ : Subgroup ↥P) T small fibre)
include h

/-- The movement of the tree by an element of the larger group. -/
def extendedEquiv (g : O) : V ≃ V :=
  (h.exists_equivariant_equiv h (MulAut.conjNormal g) fun _ => by simp).choose

/-- The movement twists the action of the subgroup by conjugation. -/
theorem extendedEquiv_smul (g : O) (p : ↥P) (v : V) :
    h.extendedEquiv g (p • v) = MulAut.conjNormal g p • h.extendedEquiv g v :=
  (h.exists_equivariant_equiv h (MulAut.conjNormal g) fun _ => by simp).choose_spec.1 p v

/-- The movement keeps adjacency. -/
theorem adj_extendedEquiv_iff (g : O) (v w : V) :
    T.Adj (h.extendedEquiv g v) (h.extendedEquiv g w) ↔ T.Adj v w :=
  ((h.exists_equivariant_equiv h (MulAut.conjNormal g) fun _ => by simp).choose_spec.2.1 v w).symm

/-- The movement keeps small vertices. -/
theorem extendedEquiv_mem_small_iff (g : O) (v : V) : h.extendedEquiv g v ∈ small ↔ v ∈ small :=
  ((h.exists_equivariant_equiv h (MulAut.conjNormal g) fun _ => by simp).choose_spec.2.2 v).symm

/-- A map with the properties of the movement is the movement. -/
theorem extendedEquiv_eq (g : O) {f : V → V}
    (hf : ∀ (p : ↥P) v, f (p • v) = MulAut.conjNormal g p • f v)
    (hfa : ∀ v w, T.Adj v w → T.Adj (f v) (f w)) : ⇑(h.extendedEquiv g) = f :=
  h.equivariant_unique h (MulAut.conjNormal g) (fun _ => by simp)
    (fun p _ => h.extendedEquiv_smul g p) (fun p _ => hf p) (h.extendedEquiv g).injective
    (fun _ _ => (h.adj_extendedEquiv_iff g _ _).2) hfa

/-- The action of the larger group that extends the action of its normal subgroup. -/
@[implicit_reducible]
def extendedAction : MulAction O V where
  smul g v := h.extendedEquiv g v
  one_smul v := congrFun (h.extendedEquiv_eq 1 (f := id) (fun p w => by simp)
    fun _ _ hvw => hvw) v
  mul_smul g k v := congrFun (h.extendedEquiv_eq (g * k)
    (f := h.extendedEquiv g ∘ h.extendedEquiv k) (fun p w => by
      simp [extendedEquiv_smul, map_mul, MulAut.mul_apply])
    fun _ _ hvw => (h.adj_extendedEquiv_iff g _ _).2 ((h.adj_extendedEquiv_iff k _ _).2 hvw)) v

/-- The extended action restricts to the action of the subgroup. -/
theorem extendedAction_coe (p : ↥P) (v : V) :
    letI := h.extendedAction; (p : O) • v = p • v :=
  congrFun (h.extendedEquiv_eq (p : O) (f := fun w => p • w) (fun q w => by
    have e : MulAut.conjNormal (p : O) q = p * q * p⁻¹ := Subtype.ext (by simp)
    show p • q • w = MulAut.conjNormal (p : O) q • p • w
    rw [e, mul_smul, mul_smul, inv_smul_smul]) fun _ _ hvw => h.preservesAdj p hvw) v

/-- The extended action keeps adjacency. -/
theorem extendedAction_preservesAdj : letI := h.extendedAction; PreservesAdj O T :=
  fun g _ _ hvw => (h.adj_extendedEquiv_iff g _ _).2 hvw

/-- The extended action keeps small vertices. -/
theorem extendedAction_mem_small_iff (g : O) (v : V) :
    letI := h.extendedAction; g • v ∈ small ↔ v ∈ small :=
  h.extendedEquiv_mem_small_iff g v

end Extend

end IsRigidSplitting

end LowDimensionalTopology.Splitting
