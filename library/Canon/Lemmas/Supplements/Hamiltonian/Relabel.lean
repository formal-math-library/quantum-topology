/-
Composition of morphisms between three groups as gluing.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.Hamiltonian.PowerGluing
import Canon.Lemmas.FurtherNotions.Hamiltonian.Outer

/-!
# Composition as gluing

A morphism from `G₁` to `G₂` and a morphism from `G₂` to `G₃`, glued along `G₂`, give their
composite.

## Main definitions

* `Supplements.Hamiltonian.relabel`: a morphism with relabelled factors at both ends.

## Main results

* `Supplements.Hamiltonian.isGluingAlong_iff_isComposite`: gluing along the middle group is
  composition.
-/

noncomputable section

open TensorProduct HamiltonianAlgebra FurtherNotions.Hamiltonian

namespace Supplements.Hamiltonian

variable {ι κ ν ι' κ' ν' : Type} {a : ι → ComplexAlgebraicGroup} {b : κ → ComplexAlgebraicGroup}
  {c : ν → ComplexAlgebraicGroup} {symplectic : Prop}

/-- A morphism with the factors at both ends relabelled. -/
abbrev relabel (X : HamiltonianAlgebra (Sum.elim a b) symplectic) (f : ι' ≃ ι) (g : κ' ≃ κ) :
    HamiltonianAlgebra (Sum.elim (a ∘ f) (b ∘ g)) symplectic where
  carrier := X.carrier
  poisson := X.poisson
  action
    | .inl i => X.action (.inl (f i))
    | .inr k => X.action (.inr (g k))
  act_comm
    | .inl i, .inl j, h => X.act_comm (.inl (f i)) (.inl (f j)) (by simpa using h)
    | .inl i, .inr k, _ => X.act_comm (.inl (f i)) (.inr (g k)) Sum.inl_ne_inr
    | .inr k, .inl i, _ => X.act_comm (.inr (g k)) (.inl (f i)) Sum.inr_ne_inl
    | .inr k, .inr l, h => X.act_comm (.inr (g k)) (.inr (g l)) (by simpa using h)
  act_comoment
    | .inl i, .inl j, h => X.act_comoment (.inl (f i)) (.inl (f j)) (by simpa using h)
    | .inl i, .inr k, _ => X.act_comoment (.inl (f i)) (.inr (g k)) Sum.inl_ne_inr
    | .inr k, .inl i, _ => X.act_comoment (.inr (g k)) (.inl (f i)) Sum.inr_ne_inl
    | .inr k, .inr l, h => X.act_comoment (.inr (g k)) (.inr (g l)) (by simpa using h)
  isSymplectic := X.isSymplectic
  scaling := X.scaling
  scale_act
    | h, .inl i => X.scale_act h (.inl (f i))
    | h, .inr k => X.scale_act h (.inr (g k))
  scale_comoment
    | h, .inl i => X.scale_comoment h (.inl (f i))
    | h, .inr k => X.scale_comoment h (.inr (g k))

variable {X : HamiltonianAlgebra (Sum.elim a b) symplectic}
  {Y : HamiltonianAlgebra (Sum.elim b c) symplectic}
  {Z : HamiltonianAlgebra (Sum.elim a c) symplectic} {f : ι' ≃ ι} {k : ν' ≃ ν}

/-- Relabelling each end changes only the way in which the family of the groups is written. -/
theorem cast_eq_relabel {g : κ' ≃ κ}
    (h : (fun x ↦ Sum.elim a b (f.sumCongr g x)) = Sum.elim (a ∘ f) (b ∘ g)) :
    h ▸ X.reindex (f.sumCongr g) = relabel X f g := by
  refine eq_of_heq ((eqRec_heq (φ := fun F ↦ HamiltonianAlgebra F symplectic) h _).trans ?_)
  obtain ⟨A, P, a, h₁, h₂, h₃, s, h₄, h₅⟩ := X
  unfold reindex
  congr! 1
  refine Function.hfunext rfl ?_
  rintro (i | k) _ ⟨⟩ <;> rfl

private theorem composite_congr {X X' : HamiltonianAlgebra (Sum.elim a b) symplectic}
    {Y Y' : HamiltonianAlgebra (Sum.elim b c) symplectic}
    {Z Z' : HamiltonianAlgebra (Sum.elim a c) symplectic}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (h : (symplectic → X.IsSymplecticComposite Y Z) ∧
      (¬symplectic → IsComposite X.underlying Y.underlying Z.underlying)) :
    (symplectic → X'.IsSymplecticComposite Y' Z') ∧
      (¬symplectic → IsComposite X'.underlying Y'.underlying Z'.underlying) := by
  subst hX
  subst hY
  subst hZ
  exact h

/-- Relabelling the outer factors does not change the subquotients of a product. -/
theorem isSubquotient_relabel {I : Ideal (X.carrier ⊗[ℂ] Y.carrier)}
    {S M : Subalgebra ℂ (X.carrier ⊗[ℂ] Y.carrier)} {π : M →ₐ[ℂ] Z.carrier} :
    IsSubquotient (outer (relabel X f (.refl κ)).underlying (relabel Y (.refl κ) k).underlying)
      (relabel Z f k).underlying I S π ↔
        IsSubquotient (outer X.underlying Y.underlying) Z.underlying I S π := by
  refine ⟨fun h ↦ ⟨h.1, h.2, h.3, ?_, ?_⟩, fun h ↦ ⟨h.1, h.2, h.3, ?_, ?_⟩⟩
  · refine (f.sumCongr k).surjective.forall.2 ?_
    rintro (i | m)
    exacts [h.4 (.inl i), h.4 (.inr m)]
  · refine (f.sumCongr k).surjective.forall.2 ?_
    rintro (i | m)
    exacts [h.5 (.inl i), h.5 (.inr m)]
  · rintro (i | m)
    exacts [h.4 (.inl (f i)), h.4 (.inr (k m))]
  · rintro (i | m)
    exacts [h.5 (.inl (f i)), h.5 (.inr (k m))]

/-- Composites through the reduced zero locus do not depend on the labels of the outer factors. -/
theorem isReducedComposite_relabel :
    IsReducedComposite (relabel X f (.refl κ)).underlying (relabel Y (.refl κ) k).underlying
      (relabel Z f k).underlying ↔
        IsReducedComposite X.underlying Y.underlying Z.underlying := by
  constructor
  · rintro ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨π, h₁, h₂, h₃, f.surjective.forall.2 h₄, k.surjective.forall.2 h₅,
      f.surjective.forall.2 h₆, k.surjective.forall.2 h₇⟩
  · rintro ⟨π, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact ⟨π, h₁, h₂, h₃, fun i ↦ h₄ (f i), fun m ↦ h₅ (k m), fun i ↦ h₆ (f i),
      fun m ↦ h₇ (k m)⟩

set_option maxHeartbeats 1000000 in
/-- Symplectic composites do not depend on the labels of the outer factors. -/
theorem isSymplecticComposite_relabel :
    (relabel X f (.refl κ)).IsSymplecticComposite (relabel Y (.refl κ) k) (relabel Z f k) ↔
      X.IsSymplecticComposite Y Z := by
  unfold HamiltonianAlgebra.IsSymplecticComposite
  repeat' first
    | refine and_congr ?_ ?_
    | refine exists_congr fun _ ↦ ?_
    | exact Iff.rfl
    | exact ⟨fun h ↦ f.surjective.forall.2 h, fun h i ↦ h (f i)⟩
    | exact ⟨fun h ↦ k.surjective.forall.2 h, fun h m ↦ h (k m)⟩
    | refine forall_congr' fun _ ↦ ?_

/-- Composites do not depend on the labels of the outer factors. -/
theorem isComposite_relabel :
    IsComposite (relabel X f (.refl κ)).underlying (relabel Y (.refl κ) k).underlying
      (relabel Z f k).underlying ↔ IsComposite X.underlying Y.underlying Z.underlying := by
  rw [isComposite_iff, isComposite_iff]
  exact exists_congr fun _ ↦ isSubquotient_relabel

set_option maxHeartbeats 1000000 in
/-- **Composition is gluing**: a morphism from `G₁` to `G₂` and one from `G₂` to `G₃`, glued along
`G₂`, give their composite. -/
theorem isGluingAlong_iff_isComposite {G₁ G₂ G₃ : ComplexAlgebraicGroup}
    {X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₂) symplectic}
    {Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₂) fun _ : Unit ↦ G₃) symplectic}
    {Z : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G₁) fun _ : Unit ↦ G₃) symplectic} :
    X.IsGluingAlong Y Z (.inr ()) (.inl ()) HamiltonianWitness.squareEnds ↔
      (symplectic → X.IsSymplecticComposite Y Z) ∧
        (¬symplectic → IsComposite X.underlying Y.underlying Z.underlying) := by
  let f : {a : Unit ⊕ Unit // a ≠ .inr ()} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨.inl (), Sum.inl_ne_inr⟩, by
      rintro ⟨⟨⟩ | ⟨⟩, h⟩
      exacts [rfl, absurd rfl h], fun _ ↦ rfl⟩
  let k : {b : Unit ⊕ Unit // b ≠ .inl ()} ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨.inr (), Sum.inr_ne_inl⟩, by
      rintro ⟨⟨⟩ | ⟨⟩, h⟩
      exacts [absurd rfl h, rfl], fun _ ↦ rfl⟩
  have hX : factorLast (α := Unit ⊕ Unit) (.inr ()) = f.sumCongr (.refl Unit) := Equiv.ext (by
    rintro (⟨⟨⟩ | ⟨⟩, h⟩ | ⟨⟩)
    exacts [rfl, absurd rfl h, rfl])
  have hY : (Equiv.sumComm _ _).trans (factorLast (α := Unit ⊕ Unit) (.inl ())) =
      (Equiv.refl Unit).sumCongr k := Equiv.ext (by
    rintro (⟨⟩ | ⟨⟨⟩ | ⟨⟩, h⟩)
    exacts [rfl, absurd rfl h, rfl])
  have hZ : HamiltonianWitness.squareEnds = f.sumCongr k := rfl
  refine Iff.trans ?_ (and_congr (imp_congr_right fun _ ↦ isSymplecticComposite_relabel (f := f)
    (k := k)) (imp_congr_right fun _ ↦ isComposite_relabel (f := f) (k := k)))
  unfold IsGluingAlong
  rw [hX, hY, hZ]
  constructor
  · rintro ⟨A, G, B, hA, hB, hC, h⟩
    obtain rfl : G₂ = G := congrFun hA (.inr ())
    obtain rfl : (fun _ ↦ G₁) = A := funext fun a ↦ congrFun hA (.inl a)
    obtain rfl : (fun _ ↦ G₃) = B := funext fun a ↦ congrFun hB (.inr a)
    refine composite_congr ?_ ?_ ?_ h
    · exact cast_eq_relabel (X := X) (f := f) (g := .refl Unit) hA
    · exact cast_eq_relabel (X := Y) (f := .refl Unit) (g := k) hB
    · exact cast_eq_relabel (X := Z) (f := f) (g := k) hC
  · intro h
    refine ⟨fun _ ↦ G₁, G₂, fun _ ↦ G₃, funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl),
      funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl), funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl), ?_⟩
    refine composite_congr ?_ ?_ ?_ h
    · exact (cast_eq_relabel (X := X) (f := f) (g := .refl Unit) _).symm
    · exact (cast_eq_relabel (X := Y) (f := .refl Unit) (g := k) _).symm
    · exact (cast_eq_relabel (X := Z) (f := f) (g := k) _).symm

end Supplements.Hamiltonian

end
