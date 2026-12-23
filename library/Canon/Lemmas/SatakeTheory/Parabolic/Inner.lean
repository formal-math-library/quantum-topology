import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.Decomposition
import Canon.Lemmas.SatakeTheory.Parabolic.LieAlgebra

/-!
# Conjugation by a torus

A torus in an affine group acts on the group by conjugation.  A tangent vector of weight `α` for the
adjoint action vanishes on the functions of all degrees but `α`.  So for a root decomposition the
Lie algebras of the attractor of a cocharacter `l`, of its fixed subgroup and of the subgroup of
points with limit `1` are spanned by root vectors, and by the torus for the first two: those of the
roots on which `l` is non-negative, zero and positive.

## Main results

* `SatakeTheory.Parabolic.innerAction`: the action.
* `SatakeTheory.Parabolic.toSubmodule_idealLie_attractor`, `toSubmodule_idealLie_fixed`,
  `toSubmodule_idealLie_unipotent`: the three Lie algebras.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (φ : H →ₐc[k] AddMonoidAlgebra k X)

/-- A torus acts on the group by conjugation. -/
def innerAction : CharacterAction k H X where
  act t g := torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t * g *
    (torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) t)⁻¹
  map_act ψ t g := by rw [map_mul, map_mul, map_inv, pointsMap_torusPoint]
  act_mul t g g' := by group
  act_one g := by rw [torusPoint_one, one_mul, inv_one, mul_one]
  act_act t t' g := by rw [torusPoint_mul]; group

/-- A rational point of the torus acts on functions by conjugation. -/
theorem moveFunctions_innerAction (s : Multiplicative X →* k) :
    (innerAction φ).moveFunctions s = pointConjugation
      ((AddMonoidAlgebra.lift k k X s).comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) := by
  have h : constantPoint H
      ((AddMonoidAlgebra.lift k k X s).comp (φ : H →ₐ[k] AddMonoidAlgebra k X)) =
      torusPoint (φ : H →ₐ[k] AddMonoidAlgebra k X) ((algebraMap k H : k →* H).comp s) := by
    rw [constantPoint, torusPoint, ← AlgHom.comp_assoc]
    congr 2
    exact algHom_ext_single fun x => by simp [Algebra.ofId_apply]
  rw [pointConjugation_eq, h]
  rfl

variable {φ} [CharZero k] [Algebra.FiniteType k H] [Module.Free ℤ X]

/-- A tangent vector of a weight vanishes on the functions of all other degrees. -/
theorem toForm_eq_zero_of_weight {α x : X} {ξ : PointDerivation k H}
    (hξ : ∀ m : X →+ k, ⁅torusLie φ m, ξ⁆ = m α • ξ) (hx : x ≠ α) {a : H}
    (ha : a ∈ (innerAction φ).grading x) : PointDerivation.toForm k H ξ a = 0 := by
  by_contra h0
  refine hx (BorelTorus.eq_of_forall_character (k := k) fun s => ?_)
  have h1 : PointDerivation.adjoint ((AddMonoidAlgebra.lift k k X s).comp
      (φ : H →ₐ[k] AddMonoidAlgebra k X)) ξ = s (Multiplicative.ofAdd α) • ξ :=
    (convAction_adjointComodule_point _ ξ).symm.trans
      (BorelTorus.act_torusPoint (mem_weightSpace_adjointComodule_iff.2 hξ))
  have h2 := congrArg (PointDerivation.toForm k H · a) h1
  simp only [PointDerivation.adjoint_apply, ← moveFunctions_innerAction,
    (innerAction φ).moveFunctions_of_mem s ha, map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  exact mul_right_cancel₀ h0 h2

variable {ι Y : Type*} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y}
  (F : RootDecomposition φ R)

/-- The vectors of the torus vanish on the functions of non-zero degree. -/
theorem toForm_torusLie_eq_zero (m : X →+ k) {x : X} (hx : x ≠ 0) {a : H}
    (ha : a ∈ (innerAction φ).grading x) : PointDerivation.toForm k H (torusLie φ m) a = 0 :=
  toForm_eq_zero_of_weight (α := 0) (fun l => by rw [lie_torusLie_torusLie]; simp) hx ha

/-- The tangent vectors that vanish outside a set of degrees containing zero. -/
theorem forall_toForm_eq_zero_iff_mem_torusRootSpan {S : X → Prop} (h0 : S 0)
    {ξ : PointDerivation k H} :
    (∀ x, ¬ S x → ∀ a ∈ (innerAction φ).grading x, PointDerivation.toForm k H ξ a = 0) ↔
      ξ ∈ F.torusRootSpan {i | S (R.root i)} := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun h => ?_, fun h x hx a ha => ?_⟩
  · obtain ⟨m, c, rfl⟩ := F.exists_eq_add_sum ξ
    refine add_mem (F.torusLie_mem _ m) (sum_mem fun i _ => ?_)
    by_cases hi : S (R.root i)
    · exact Submodule.smul_mem _ _ (Submodule.mem_sup_right (F.rootVec_mem_rootSpan hi))
    suffices h' : c i • F.rootVec i = 0 by rw [h']; exact zero_mem _
    refine PointDerivation.ext fun a => LinearMap.congr_fun
      (linearMap_ext_grading (innerAction φ) (g := PointDerivation.toForm k H 0) fun x b hb => ?_) a
    by_cases hx : x = R.root i
    · subst hx
      have h1 := h _ hi b hb
      rw [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply,
        toForm_torusLie_eq_zero m (R.ne_zero i) hb, zero_add,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h1
      · rw [h1, map_zero, LinearMap.zero_apply]
      · intro j _ hj
        rw [map_smul, LinearMap.smul_apply, toForm_eq_zero_of_weight (fun l => F.lie_torus l j)
          (fun h => hj (R.root.injective h.symm)) hb, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, toForm_eq_zero_of_weight (fun l => F.lie_torus l i) hx hb]
      simp
  · have hle : F.torusRootSpan {i | S (R.root i)} ≤ LinearMap.ker
        ((LinearMap.applyₗ a : (H →ₗ[k] k) →ₗ[k] k) ∘ₗ PointDerivation.toForm k H) := by
      refine sup_le ?_ (Submodule.span_le.2 ?_)
      · rintro _ ⟨m, rfl⟩
        exact toForm_torusLie_eq_zero m (by rintro rfl; exact hx h0) ha
      · rintro _ ⟨i, hi, rfl⟩
        exact toForm_eq_zero_of_weight (fun l => F.lie_torus l i) (by rintro rfl; exact hx hi) ha
    exact hle h

/-- The tangent vectors that vanish outside a set of degrees not containing zero. -/
theorem forall_toForm_eq_zero_iff_mem_rootSpan {S : X → Prop} (h0 : ¬ S 0)
    {ξ : PointDerivation k H} :
    (∀ x, ¬ S x → ∀ a ∈ (innerAction φ).grading x, PointDerivation.toForm k H ξ a = 0) ↔
      ξ ∈ F.rootSpan {i | S (R.root i)} := by
  have hS : {i | S (R.root i) ∨ R.root i = 0} = {i | S (R.root i)} := by
    ext i
    simp [R.ne_zero i]
  have key := fun ξ => forall_toForm_eq_zero_iff_mem_torusRootSpan F
    (S := fun x => S x ∨ x = 0) (.inr rfl) (ξ := ξ)
  rw [hS] at key
  have hle : ∀ u ∈ F.rootSpan {i | S (R.root i)}, ∀ x, ¬ S x →
      ∀ a ∈ (innerAction φ).grading x, PointDerivation.toForm k H u a = 0 := by
    intro u hu x hx a ha
    have hle : F.rootSpan {i | S (R.root i)} ≤ LinearMap.ker
        ((LinearMap.applyₗ a : (H →ₗ[k] k) →ₗ[k] k) ∘ₗ PointDerivation.toForm k H) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      exact toForm_eq_zero_of_weight (fun l => F.lie_torus l i) (by rintro rfl; exact hx hi) ha
    exact hle hu
  refine ⟨fun h => ?_, fun h => hle ξ h⟩
  obtain ⟨_, ⟨m, rfl⟩, u, hu, rfl⟩ := Submodule.mem_sup.1
    ((key ξ).1 fun x hx => h x fun h' => hx (.inl h'))
  suffices hm : torusLieHom φ m = 0 by rwa [hm, zero_add]
  refine PointDerivation.ext fun a => LinearMap.congr_fun
    (linearMap_ext_grading (innerAction φ) (g := PointDerivation.toForm k H 0) fun x b hb => ?_) a
  rw [map_zero, LinearMap.zero_apply]
  by_cases hx : x = 0
  · subst hx
    have h1 := h 0 h0 b hb
    rwa [map_add, LinearMap.add_apply, hle u hu 0 h0 b hb, add_zero] at h1
  · exact toForm_torusLie_eq_zero m hx hb

variable (l : X →+ ℤ)

/-- The Lie algebra of the attractor of a cocharacter. -/
theorem toSubmodule_idealLie_attractor :
    (idealLie k (attractorIdeal (innerAction φ) l)).toSubmodule =
      F.torusRootSpan {i | 0 ≤ l (R.root i)} := by
  ext ξ
  rw [← forall_toForm_eq_zero_iff_mem_torusRootSpan F (S := fun x => 0 ≤ l x) (map_zero l).ge]
  simp only [not_le]
  exact mem_idealLie_attractorIdeal _ l

/-- The Lie algebra of the centraliser of a cocharacter. -/
theorem toSubmodule_idealLie_fixed :
    (idealLie k (fixedIdeal (innerAction φ) l)).toSubmodule =
      F.torusRootSpan {i | l (R.root i) = 0} := by
  ext ξ
  rw [← forall_toForm_eq_zero_iff_mem_torusRootSpan F (S := fun x => l x = 0) (map_zero l)]
  exact mem_idealLie_fixedIdeal _ l

/-- The Lie algebra of the subgroup of points with limit `1`. -/
theorem toSubmodule_idealLie_unipotent :
    (idealLie k (unipotentIdeal (innerAction φ) l)).toSubmodule =
      F.rootSpan {i | 0 < l (R.root i)} := by
  ext ξ
  rw [← forall_toForm_eq_zero_iff_mem_rootSpan F (S := fun x => 0 < l x) (by simp)]
  simp only [not_lt]
  exact mem_idealLie_unipotentIdeal _ l

end SatakeTheory.Parabolic
