/-
The trace of composition with an endomorphism, and the two quantum traces of an isomorphism
with the double dual read as scalars in this way.
-/
import Canon.Lemmas.SquaredNorm.Fusion
import Canon.Lemmas.TensorCat.Component
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.SquaredNormValues
import Mathlib.LinearAlgebra.Trace

/-!
# The trace of composition with an endomorphism of the unit object

For an endomorphism `f` of an object `X` of a `k`-linear category, composition with `f` is a
linear map `g ↦ g ≫ f` of the space of endomorphisms of `X`, `Linear.rightComp k X f`, and its
trace is a scalar.  When the endomorphisms of `X` are the scalars it is the scalar of `f`
(`TensorCat.trace_rightComp_of_bijective_algebraMap`); in general, for an idempotent `p`
whose multiples are the only endomorphisms of the form `g ≫ p`, the trace for `c • p` is `c`
(`TensorCat.trace_rightComp_smul_of_idempotent`).  In a multifusion category the unit object
is a direct sum of simple objects `𝟙ᵢ`, the identities of the `𝟙ᵢ` are such idempotents, and
the trace reads an endomorphism of one summand as a scalar.

* `SquaredNorm.exists_rightTrace_leftTrace_eq_smul_of_iso`: for two two-sided duals of
  isomorphic split objects, the right traces of the identities differ by a nonzero scalar and
  the left traces by its inverse.
* `TensorCat.comp_quantumTraceB_of_whiskerRight_eq_id`,
  `TensorCat.quantumTraceB_mate_inv_comp_of_whiskerLeft_eq_id`: the quantum trace of
  `ψ : X ≅ Xᘁᘁ` is unchanged by an endomorphism of the unit object that acts on `X` from the
  left as the identity, and the quantum trace of the dual of `ψ⁻¹` by one that acts from the
  right as the identity.
* `TensorCat.trace_quantumTraceB_mul_eq_of_iso`: the product of the scalars of the two
  quantum traces is the same for isomorphic objects whose endomorphisms are the scalars and
  any isomorphisms with the double duals;
  `TensorCat.trace_quantumTraceB_mul_eq_of_exactPairing` computes it from any two-sided dual.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace SquaredNorm

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {X Y X₂ Y₂ : C} [ExactPairing X Y] [ExactPairing Y X] [ExactPairing X₂ Y₂]
  [ExactPairing Y₂ X₂]

/-- For a split object `X` and an object `X₂` isomorphic to it, with two-sided duals `Y` and
`Y₂`, the right trace of the identity of `X₂` is the right trace of the identity of `X`
divided by a nonzero scalar `c`, and the left trace is the left trace multiplied by `c`.  The
unit object need not be split. -/
theorem exists_rightTrace_leftTrace_eq_smul_of_iso (hX : IsSplit k X) (e : X ≅ X₂) :
    ∃ c : k, c ≠ 0 ∧
      Pivotal.rightTrace X₂ Y₂ (𝟙 X₂) = c⁻¹ • Pivotal.rightTrace X Y (𝟙 X) ∧
      Pivotal.leftTrace X₂ Y₂ (𝟙 X₂) = c • Pivotal.leftTrace X Y (𝟙 X) := by
  obtain ⟨c, hc⟩ := hX.exists_smul (twist X Y X₂ Y₂ e.hom ≫ e.inv)
  have ht : twist X Y X₂ Y₂ e.hom = c • e.hom := by
    calc twist X Y X₂ Y₂ e.hom = (twist X Y X₂ Y₂ e.hom ≫ e.inv) ≫ e.hom := by simp
      _ = c • e.hom := by rw [hc, Linear.smul_comp, Category.id_comp]
  have h2 : twist X Y X₂ Y₂ e.hom ≫ twist X₂ Y₂ X Y e.inv = 𝟙 X := by
    rw [← twist_comp, e.hom_inv_id, twist_id]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [ht, zero_smul, Limits.zero_comp] at h2
    exact hX.id_ne_zero h2.symm
  have ht' : e.hom ≫ twist X₂ Y₂ X Y e.inv = c⁻¹ • 𝟙 X := by
    rw [ht, Linear.smul_comp] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨c, hc0, ?_, ?_⟩
  · rw [← e.inv_hom_id, rightTrace_comp X Y X₂ Y₂ e.hom e.inv, ht', Pivotal.rightTrace_smul]
  · rw [← e.inv_hom_id, leftTrace_comp X Y X₂ Y₂ e.hom e.inv, hc, Pivotal.leftTrace_smul]

end SquaredNorm

namespace TensorCat

section CommonValue

variable {ι : Sort*} {α : Type*} [Zero α]

open Classical in
/-- The common value of a family, with default `0`, is the same for two families with the
same values. -/
theorem dite_range_eq_singleton_congr {f g : ι → α} (h : ∀ i, f i = g i) :
    (if h : ∃ c : α, Set.range f = {c} then h.choose else 0) =
      if h : ∃ c : α, Set.range g = {c} then h.choose else 0 := by
  obtain rfl : f = g := funext h
  rfl

end CommonValue

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An endomorphism of the unit object acts on the unit object from the left by itself. -/
theorem leftUnitor_conj_tensorUnit (f : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = f := by
  rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- An endomorphism of the unit object acts on the unit object from the right by itself. -/
theorem rightUnitor_conj_tensorUnit (f : 𝟙_ C ⟶ 𝟙_ C) :
    (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom = f := by
  rw [← unitors_equal, leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

/-- An endomorphism `p` of the unit object that acts on `X` from the left as the identity
fixes every morphism from the unit object to a tensor product `X ⊗ Y`. -/
theorem comp_eq_of_whiskerRight_eq_id {p : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (hp : p ▷ X = 𝟙 (𝟙_ C ⊗ X)) {Y : C} (g : 𝟙_ C ⟶ X ⊗ Y) : p ≫ g = g := by
  have h := leftUnitor_conj_naturality p g
  rw [leftUnitor_conj_tensorUnit, whiskerRight_tensor, hp] at h
  simpa using h

/-- An endomorphism `q` of the unit object that acts on `X` from the right as the identity
fixes every morphism from a tensor product `Y ⊗ X` to the unit object. -/
theorem comp_eq_of_whiskerLeft_eq_id {q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (hq : X ◁ q = 𝟙 (X ⊗ 𝟙_ C)) {Y : C} (g : Y ⊗ X ⟶ 𝟙_ C) : g ≫ q = g := by
  have h := rightUnitor_conj_naturality q g
  rw [rightUnitor_conj_tensorUnit, tensor_whiskerLeft, hq] at h
  simpa using h.symm

variable [RightRigidCategory C]

/-- The quantum trace of a morphism from `X` to its double dual is fixed by an endomorphism of
the unit object that acts on `X` from the left as the identity: the trace lies in the part of
the endomorphisms of the unit object cut out by such an idempotent. -/
theorem comp_quantumTraceB_of_whiskerRight_eq_id {p : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (hp : p ▷ X = 𝟙 (𝟙_ C ⊗ X)) (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    p ≫ quantumTraceB a = quantumTraceB a := by
  unfold quantumTraceB
  rw [← Category.assoc, comp_eq_of_whiskerRight_eq_id hp]

/-- The quantum trace of the dual of the inverse of `ψ : X ≅ Xᘁᘁ` is fixed by an endomorphism
of the unit object that acts on `X` from the right as the identity. -/
theorem quantumTraceB_mate_inv_comp_of_whiskerLeft_eq_id {q : 𝟙_ C ⟶ 𝟙_ C} {X : C}
    (hq : X ◁ q = 𝟙 (X ⊗ 𝟙_ C)) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    quantumTraceB (ψ.invᘁ) ≫ q = quantumTraceB (ψ.invᘁ) := by
  rw [quantumTrace_rightAdjointMate, Category.assoc, Category.assoc,
    comp_eq_of_whiskerLeft_eq_id hq]

end Unit

section Trace

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

variable {k} in
/-- Composition with a scalar multiple of an endomorphism. -/
theorem rightComp_smul {X : C} (a : k) (f : X ⟶ X) :
    Linear.rightComp k X (a • f) = a • Linear.rightComp k X f := by
  ext g
  simp

variable {k} in
/-- The trace of composition with a scalar multiple of an endomorphism. -/
theorem trace_rightComp_smul {X : C} (a : k) (f : X ⟶ X) :
    LinearMap.trace k (X ⟶ X) (Linear.rightComp k X (a • f)) =
      a * LinearMap.trace k (X ⟶ X) (Linear.rightComp k X f) := by
  rw [rightComp_smul, map_smul, smul_eq_mul]

/-- When the endomorphisms of `X` are the scalars, the trace of composition with an
endomorphism `f` is the scalar of `f`. -/
theorem trace_rightComp_of_bijective_algebraMap {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (f : X ⟶ X) :
    LinearMap.trace k (X ⟶ X) (Linear.rightComp k X f) = endScalar k f := by
  have hfin : Module.finrank k (X ⟶ X) = 1 := by
    have := (LinearEquiv.ofBijective (Algebra.linearMap k (End X)) hX).finrank_eq
    rw [Module.finrank_self] at this
    exact this.symm
  have hid : Linear.rightComp k X (𝟙 X) = LinearMap.id := by
    ext g
    simp
  have : Module.Finite k (X ⟶ X) := Module.finite_of_finrank_pos (hfin ▸ Nat.one_pos)
  conv_lhs => rw [← endScalar_smul_id_eq hX f]
  rw [trace_rightComp_smul, hid, LinearMap.trace_id, hfin, Nat.cast_one, mul_one]

variable {k} in
/-- Let `p` be an idempotent endomorphism of `X`, not zero, such that every endomorphism of
the form `g ≫ p` is a scalar multiple of `p`.  The trace of composition with `c • p` is
`c`. -/
theorem trace_rightComp_smul_of_idempotent {X : C} [Module.Finite k (X ⟶ X)] {p : X ⟶ X}
    (hp : p ≫ p = p) (hp0 : p ≠ 0) (h1 : ∀ g : X ⟶ X, ∃ a : k, g ≫ p = a • p) (c : k) :
    LinearMap.trace k (X ⟶ X) (Linear.rightComp k X (c • p)) = c := by
  have hproj : LinearMap.IsProj (Submodule.span k {p}) (Linear.rightComp k X p) := by
    refine ⟨fun g => ?_, fun g hg => ?_⟩
    · obtain ⟨a, ha⟩ := h1 g
      change g ≫ p ∈ Submodule.span k {p}
      rw [ha]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)
    · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hg
      change (b • p) ≫ p = b • p
      rw [Linear.smul_comp, hp]
  rw [trace_rightComp_smul, hproj.trace, finrank_span_singleton hp0, Nat.cast_one, mul_one]

end Trace

section Invariance

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

/-- **The product of the two scalars from any two-sided dual.**  Let `X` be an object whose
endomorphisms are the scalars, `ψ : X ≅ Xᘁᘁ` an isomorphism, and `Y₂` a two-sided dual of an
object `X₂` isomorphic to `X`.  The product of the scalars of the quantum trace of `ψ` and of
the quantum trace of the dual of `ψ⁻¹` is the product of the scalars of the right and of the
left trace of the identity of `X₂`; the scalar of an endomorphism of the unit object is the
trace of the composition with it.  The endomorphisms of the unit object need not be
scalars. -/
theorem trace_quantumTraceB_mul_eq_of_exactPairing {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) {X₂ : C} (Y₂ : C)
    [ExactPairing X₂ Y₂] [ExactPairing Y₂ X₂] (e : X ≅ X₂) :
    LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB ψ.hom)) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ.invᘁ))) =
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (Pivotal.rightTrace X₂ Y₂ (𝟙 X₂))) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (Pivotal.leftTrace X₂ Y₂ (𝟙 X₂))) := by
  obtain ⟨c, hc0, hr, hl⟩ :=
    @SquaredNorm.exists_rightTrace_leftTrace_eq_smul_of_iso k _ C _ _ _ _ _ _ X (Xᘁ : C) X₂ Y₂
      _ (exactPairingCongrRight ψ) _ _ (isSplit_of_bijective_algebraMap hX) e
  rw [hr, hl, trace_rightComp_smul, trace_rightComp_smul, ← quantumTrace_hom_eq_rightTrace,
    ← quantumTrace_mate_inv_eq_leftTrace, mul_mul_mul_comm, inv_mul_cancel₀ hc0, one_mul]

/-- **Independence of the choices.**  For isomorphic objects `X` and `X₂`, the endomorphisms
of `X` being the scalars, and any isomorphisms `ψ : X ≅ Xᘁᘁ` and `ψ₂ : X₂ ≅ X₂ᘁᘁ`, the product
of the scalars of the quantum trace of the isomorphism and of the quantum trace of the dual
of its inverse is the same. -/
theorem trace_quantumTraceB_mul_eq_of_iso {X X₂ : C}
    (hX : Function.Bijective (algebraMap k (End X))) (e : X ≅ X₂) (ψ : X ≅ ((Xᘁ : C)ᘁ : C))
    (ψ₂ : X₂ ≅ ((X₂ᘁ : C)ᘁ : C)) :
    LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB ψ₂.hom)) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ₂.invᘁ))) =
      LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C) (Linear.rightComp k (𝟙_ C) (quantumTraceB ψ.hom)) *
        LinearMap.trace k (𝟙_ C ⟶ 𝟙_ C)
          (Linear.rightComp k (𝟙_ C) (quantumTraceB (ψ.invᘁ))) := by
  rw [@trace_quantumTraceB_mul_eq_of_exactPairing k _ C _ _ _ _ _ _ _ X hX ψ X₂ (X₂ᘁ : C) _
      (exactPairingCongrRight ψ₂) e,
    ← quantumTrace_hom_eq_rightTrace, ← quantumTrace_mate_inv_eq_leftTrace]

end Invariance

end TensorCat
