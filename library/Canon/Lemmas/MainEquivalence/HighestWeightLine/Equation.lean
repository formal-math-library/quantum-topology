import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.MainEquivalence.HighestWeightLine.HighestMoment
import Canon.Lemmas.MainEquivalence.HighestWeightLine.SquareIn

/-!
# Kostant's equations over an algebra

Let `V` and `U` be irreducible representations of a reductive group and `f : U → V ⊗ V` a map that
sends the highest weight vector of `U` to the square of that of `V`.  Let `A` be an algebra over the
base field and `v` a vector of `A ⊗ V` whose square lies in the image of `f`.  This file has the
equations for the components of `v`.

## Main results

* `MainEquivalence.lift_momentQuadric_eq_zero`: the bilinear map of a nondegenerate trace form is
  zero on the image of `f`.
* `MainEquivalence.HasSquareIn.smul_component`: the equations.
-/

noncomputable section

universe u

open RootPairing HopfAlgebra LieModule CategoryTheory SatakeTheory TensorProduct
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] [Fintype ι] {R : RootDatum ι X Y} [R.IsReduced] {b : R.Base}
  {T : TriangularFrame φ b} (D : RootDecomposition φ R) {U V : FDComod k H}
  {f : U ⟶ V.tensorObj V} {ω ψ : X} {u₀ : U} {v₀ : V} {c : V →ₗ[k] k}
  {l : X →+ k}

section Component

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [R.IsReduced]

variable (T V) in
/-- A weight vector of the Lie algebra moves the components. -/
theorem component_comp_lieAction {β : X} {ξ : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l β • ξ) (μ : X) :
    (T.weightRep V).component μ ∘ₗ V.lieAction ξ =
      V.lieAction ξ ∘ₗ (T.weightRep V).component (μ - β) := by
  classical
  refine (T.weightRep V).hom_ext fun ν x hx => ?_
  have hξx : V.lieAction ξ x ∈ (T.weightRep V).wt (ν + β) :=
    V.mem_weightSpace_of_forall_torusLie fun l => by
      rw [TriangularFrame.lieAction_torusLie_apply V l (hξ l) hx, map_add]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, (T.weightRep V).component_apply_of_mem _ hξx,
    (T.weightRep V).component_apply_of_mem _ hx]
  by_cases h : ν + β = μ
  · rw [if_pos h, if_pos (eq_sub_of_add_eq h)]
  · rw [if_neg h, if_neg fun h' => h (eq_sub_iff_add_eq.1 h'), map_zero]

variable (T V) in
/-- The component of a weight that does not occur is zero. -/
theorem component_eq_zero {μ : X} (hμ : FDComod.weightSpace φ V μ = ⊥) :
    (T.weightRep V).component μ = 0 :=
  LinearMap.ext fun x => (Submodule.mem_bot k).1
    (hμ ▸ (T.weightRep V).component_mem μ x)

variable (T) in
/-- A linear form that is zero on the other weights is known by one component. -/
theorem comp_component (hc : ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace φ V μ, c x = 0) :
    c ∘ₗ (T.weightRep V).component ω = c := by
  classical
  refine (T.weightRep V).hom_ext fun μ x hx => ?_
  rw [LinearMap.comp_apply, (T.weightRep V).component_apply_of_mem _ hx]
  split_ifs with h
  · rfl
  · rw [map_zero, hc μ h x hx]

variable (T) in
/-- A linear form that is zero on the other weights, on the values of a weight vector. -/
theorem comp_lieAction_eq (hc : ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace φ V μ, c x = 0) {β : X}
    {ξ : PointDerivation k H} (hξ : ∀ l : X →+ k, ⁅torusLie φ l, ξ⁆ = l β • ξ) :
    c ∘ₗ V.lieAction ξ = (c ∘ₗ V.lieAction ξ) ∘ₗ (T.weightRep V).component (ω - β) := by
  conv_lhs => rw [← comp_component T hc]
  rw [LinearMap.comp_assoc, component_comp_lieAction T V hξ, LinearMap.comp_assoc]

end Component

section Square

variable [Simple V] (hv : (T.weightRep V).IsSingular ω v₀) (hc1 : c v₀ = 1)
  (hc : ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace φ V μ, c x = 0)

include hv hc1 in
/-- Higher weights do not occur. -/
theorem weightSpace_eq_bot {μ : X} (hμ : Base.WeightRep.height b ω ≤ Base.WeightRep.height b μ)
    (hne : μ ≠ ω) : FDComod.weightSpace φ V μ = ⊥ := by
  by_contra h
  have h0 : v₀ ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  exact absurd ((TriangularFrame.simple_iff_isSimple.1 ‹Simple V›).height_lt hv h0 h hne)
    (not_lt.2 hμ)

variable {M : FDComod k H} (hM : (traceForm k (PointDerivation k H) M).Nondegenerate)
  [FiniteDimensional k (PointDerivation k H)]

omit [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [R.IsReduced] [CharZero k] [Module.Free ℤ X] [Simple V] in
/-- The bilinear map of a nondegenerate invariant form commutes with the lowering operators. -/
theorem lift_momentQuadric_lieAction (m : k) {ξ : PointDerivation k H}
    (hξ : ∀ v : V, c ⁅ξ, v⁆ = 0) (u : U) :
    TensorProduct.lift (momentQuadric hM c m) (FDComod.Hom.toLinearMap f (U.lieAction ξ u)) =
      ⁅ξ, TensorProduct.lift (momentQuadric hM c m) (FDComod.Hom.toLinearMap f u)⁆ := by
  have h1 : FDComod.Hom.toLinearMap f (U.lieAction ξ u) =
      (V.tensorObj V).lieAction ξ (FDComod.Hom.toLinearMap f u) :=
    FDComod.lieAction_comm_of_mem_homSubmodule U (V.tensorObj V) f.2 ξ u
  rw [h1, FDComod.lieAction_tensorObj]
  generalize FDComod.Hom.toLinearMap f u = z
  change TensorProduct.lift (momentQuadric hM c m) (((V.lieAction ξ).rTensor V +
    (V.lieAction ξ).lTensor V) z) = _
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, lie_add]
  | tmul x y =>
    rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, lift.tmul,
      lift.tmul, lift.tmul]
    exact momentQuadric_lie hM c (traceForm_lieInvariant k _ _) hξ m x y

variable [Simple U] (hu : (T.weightRep U).IsSingular ψ u₀) (hu0 : u₀ ≠ 0)
  (hf : FDComod.Hom.toLinearMap f u₀ = v₀ ⊗ₜ[k] v₀)
  (hl : momentVector hM c v₀ = torusLie φ l)

include hv hc1 hc hu hu0 hf hl in
/-- **The bilinear map of a nondegenerate trace form is zero on the summand of highest weight.** -/
theorem lift_momentQuadric_eq_zero (u : U) :
    TensorProduct.lift (momentQuadric hM c (l ω)) (FDComod.Hom.toLinearMap f u) = 0 := by
  have hcf : ∀ (i : b.support) (v : V), c ⁅T.f i, v⁆ = 0 := fun i v => by
    have h := LinearMap.congr_fun (comp_lieAction_eq T hc (β := -R.root i) (ξ := T.f i) fun l => by
      rw [T.lie_torus_f, map_neg]) v
    rw [component_eq_zero T V (weightSpace_eq_bot hv hc1 (by
      rw [sub_neg_eq_add, Base.WeightRep.height_add_root]; omega)
      (by simpa using R.ne_zero i)), LinearMap.comp_zero] at h
    exact h
  have hu' : u ∈ (T.weightRep U).lowerSpan u₀ :=
    (TriangularFrame.simple_iff_isSimple.1 ‹Simple U›).lowerSpan_eq_top hu hu0 ▸ Submodule.mem_top
  refine (Submodule.span_le (p := LinearMap.ker (TensorProduct.lift (momentQuadric hM c (l ω)) ∘ₗ
    FDComod.Hom.toLinearMap f))).2 ?_ hu'
  rintro _ ⟨w, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
  induction w with
  | nil =>
    change TensorProduct.lift (momentQuadric hM c (l ω)) (FDComod.Hom.toLinearMap f u₀) = 0
    rw [hf, lift.tmul, momentQuadric_apply, hl, hc1, one_smul, sub_eq_zero]
    exact V.lieAction_torusLie_of_mem hv.mem l
  | cons i w ih =>
    refine (lift_momentQuadric_lieAction hM (l ω) (hcf i) _).trans ?_
    rw [ih, lie_zero]

variable {A : Type u} [CommRing A] [Algebra k A] {v : A ⊗[k] V}

include hv hc1 hc hu hu0 hf hl in
/-- **Kostant's equations**: the component of weight `μ` of a vector whose square lies in the
summand of highest weight. -/
theorem HasSquareIn.smul_component (hsq : HasSquareIn f v) (hcv : evalVectors V c v = 1) (μ : X) :
    (l ω - l μ) • ((T.weightRep V).component μ).baseChange A v =
      ∑ i, evalVectors V ((traceForm k (PointDerivation k H) M (D.rootVec i)
        (D.rootVec (R.reflectionPerm i i)))⁻¹ • c ∘ₗ V.lieAction (D.rootVec i)) v •
          (V.lieAction (D.rootVec (R.reflectionPerm i i))).baseChange A
            (((T.weightRep V).component (μ + R.root i)).baseChange A v) := by
  let a : ι → k := fun i => (traceForm k (PointDerivation k H) M (D.rootVec i)
    (D.rootVec (R.reflectionPerm i i)))⁻¹
  let c' : Option ι → V →ₗ[k] k := fun o => o.elim c fun i => a i • c ∘ₗ V.lieAction (D.rootVec i)
  let S : Option ι → V →ₗ[k] V := fun o => o.elim (V.lieAction (torusLie φ l) - l ω • LinearMap.id)
    fun i => V.lieAction (D.rootVec (R.reflectionPerm i i))
  have hsum : ∑ o, (c' o).smulRight (S o) = momentQuadric hM c (l ω) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    rw [momentQuadric_apply, momentVector_eq_sum D hc hM hc1 hv.mem, hl, Fintype.sum_option]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.smul_apply, add_lie, sum_lie, smul_lie]
    change c x • (⁅torusLie φ l, y⁆ - l ω • y) + ∑ i, (a i * c ⁅D.rootVec i, x⁆) •
      ⁅D.rootVec (R.reflectionPerm i i), y⁆ = _
    rw [smul_sub, smul_comm (c x), sub_add_eq_add_sub]
  have h := hsq.sum_smul_eq_zero Finset.univ c' S fun u => by
    rw [hsum, lift_momentQuadric_eq_zero hv hc1 hc hM hu hu0 hf hl]
  have hμ : (T.weightRep V).component μ ∘ₗ S none = (l μ - l ω) • (T.weightRep V).component μ := by
    classical
    refine (T.weightRep V).hom_ext fun ν x hx => ?_
    change (T.weightRep V).component μ (V.lieAction (torusLie φ l) x - l ω • x) = _
    rw [V.lieAction_torusLie_of_mem hx, ← sub_smul, map_smul, LinearMap.smul_apply,
      (T.weightRep V).component_apply_of_mem _ hx]
    split_ifs with hν
    · rw [hν]
    · rw [smul_zero, smul_zero]
  have h1 := congrArg (((T.weightRep V).component μ).baseChange A) h
  rw [Fintype.sum_option, map_add, map_sum, map_zero, map_smul, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, hμ, LinearMap.baseChange_smul, LinearMap.smul_apply,
    show evalVectors V (c' none) v = 1 from hcv, one_smul, ← neg_sub, neg_smul,
    neg_add_eq_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    show S (some i) = V.lieAction (D.rootVec (R.reflectionPerm i i)) from rfl,
    component_comp_lieAction T V (β := -R.root i) fun l => by
      rw [D.lie_torus, root_reflectionPerm, reflection_apply_self], sub_neg_eq_add,
    LinearMap.baseChange_comp, LinearMap.comp_apply]
  rfl

end Square

end MainEquivalence

end
