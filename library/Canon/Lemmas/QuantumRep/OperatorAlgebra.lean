/-
The product of the operator space of a closed surface.
-/
import Canon.Lemmas.QuantumRep.RadicalIdeal

/-!
# The product of the operator space of a closed surface

The operator space of a surface stands for the algebra of endomorphisms of the state space, in
which the composite of two curve operators is the operator of the stacked link.  For a surface
without boundary and without marked points this product is recovered: the relations of the
operator space are the radical alone, a two-sided ideal of the skein algebra of the surface, so
the stacking product of the skein algebra descends to the operator space.

## Main results

* `QuantumRep.OperatorSpace.exists_mul`: there is a bilinear product on the operator space of a
  closed surface without marked points for which the product of the classes of two framed links
  is the class of the first stacked above the second; it is associative and the class of the
  empty link is a unit.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **The operator space of a closed surface is an algebra under stacking.**  Let `S` be a
surface without boundary, with no marked points.  There is a bilinear map `μ` on its operator
space such that `μ [L₁] [L₂]` is the class of the framed link `L₁` stacked above `L₂`; it is
associative, and the class of the empty link is a unit on both sides. -/
theorem OperatorSpace.exists_mul [IsEmpty (I.boundary S)] (o : Manifold.Orientation I S)
    (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) :
    ∃ μ : OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c d →ₗ[ℂ]
        OperatorSpace o (∅ : Set S) A c d,
      (∀ L₁ L₂ : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
        μ (OperatorSpace.mk o ∅ A c d L₁) (OperatorSpace.mk o ∅ A c d L₂) =
          OperatorSpace.mk o ∅ A c d (L₁.stack L₂)) ∧
      (∀ x y z, μ (μ x y) z = μ x (μ y z)) ∧
      (∀ x, μ (OperatorSpace.mk o ∅ A c d ∅) x = x) ∧
      ∀ x, μ x (OperatorSpace.mk o ∅ A c d ∅) = x := by
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))) with ho₃
  set Rel := relations o₃ A c d with hRel
  have hrad : Rel = radical o₃ A := relations_eq_radical o A c d
  -- the product of the skein algebra, followed by the quotient map
  let β : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] Skein.SkeinModule o₃ ℂ A →ₗ[ℂ]
      Skein.SkeinModule o₃ ℂ A ⧸ Rel :=
    (LinearMap.compr₂ (Skein.SkeinAlgebra.mul (o.restrictOpens (punctured (∅ : Set S))) ℂ A)
      Rel.mkQ)
  have hβ : ∀ x y, β x y = Rel.mkQ (x * y) := fun x y => rfl
  -- it vanishes when the second argument is a relation
  have h₂ : ∀ x, Rel ≤ LinearMap.ker (β x) := fun x y hy => by
    rw [LinearMap.mem_ker, hβ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hrad]
    exact mul_mem_radical_left x (hrad ▸ hy)
  let γ : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] (Skein.SkeinModule o₃ ℂ A ⧸ Rel) →ₗ[ℂ]
      Skein.SkeinModule o₃ ℂ A ⧸ Rel :=
    { toFun := fun x => Rel.liftQ (β x) (h₂ x)
      map_add' := fun x x' => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.add_apply, map_add]
      map_smul' := fun r x => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
          LinearMap.smul_apply, map_smul, RingHom.id_apply] }
  have hγ : ∀ x y, γ x (Rel.mkQ y) = Rel.mkQ (x * y) := fun x y => rfl
  -- it vanishes when the first argument is a relation
  have h₁ : Rel ≤ LinearMap.ker γ := fun x hx => by
    rw [LinearMap.mem_ker]
    refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    rw [LinearMap.comp_apply, hγ, LinearMap.comp_apply, LinearMap.zero_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hrad]
    exact mul_mem_radical_right y (hrad ▸ hx)
  have hμ : ∀ x y, Rel.liftQ γ h₁ (Rel.mkQ x) (Rel.mkQ y) = Rel.mkQ (x * y) := fun x y => rfl
  refine ⟨Rel.liftQ γ h₁, fun L₁ L₂ => ?_, fun x y z => ?_, fun x => ?_, fun x => ?_⟩
  · exact (hμ _ _).trans (congrArg Rel.mkQ (Skein.SkeinAlgebra.mk_mul_mk _ ℂ A L₁ L₂))
  · obtain ⟨x, rfl⟩ := Rel.mkQ_surjective x
    obtain ⟨y, rfl⟩ := Rel.mkQ_surjective y
    obtain ⟨z, rfl⟩ := Rel.mkQ_surjective z
    exact congrArg Rel.mkQ (mul_assoc x y z)
  · obtain ⟨x, rfl⟩ := Rel.mkQ_surjective x
    exact (hμ _ x).trans (congrArg Rel.mkQ (one_mul x))
  · obtain ⟨x, rfl⟩ := Rel.mkQ_surjective x
    exact (hμ x _).trans (congrArg Rel.mkQ (mul_one x))

end QuantumRep
