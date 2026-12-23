import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.Irreducible
import Canon.Lemmas.MainEquivalence.HighestWeightLine.MomentVector
import Canon.Lemmas.MainEquivalence.HighestWeightLine.RootForm

/-!
# The quadratic equations in root vectors

Let `v₀` be the highest weight vector, of weight `ω`, of an irreducible representation `V` of a
reductive group, `c` the coordinate of `v₀`, and `B` a nondegenerate trace form.  For a vector `v`
of `V` the vector `ζ` of the Lie algebra with `B ζ x = c (x v)` is `c (v)` times a vector `l` of the
torus plus the sum of `c (e_i v) / B_i` times the opposite root vectors.  The value of `l` at a
weight of `V` other than `ω` is not that at `ω`.

## Main results

* `MainEquivalence.exists_momentVector_eq_torusLie`: the vector `l` of the torus.
* `MainEquivalence.momentVector_eq_sum`: the expansion.
* `MainEquivalence.apply_ne_of_weightSpace_ne_bot`: the values at the other weights.
-/

noncomputable section

universe u

open RootPairing HopfAlgebra LieModule CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X}
  {ι Y : Type*} [AddCommGroup Y] {R : RootDatum ι X Y} (D : RootDecomposition φ R)

omit [CharZero k] [Module.Free ℤ X] in
include D in
/-- Linear maps on the Lie algebra that agree on the torus and on the root vectors are equal. -/
theorem _root_.HopfAlgebra.RootDecomposition.hom_ext {W : Type*} [AddCommGroup W] [Module k W]
    {f g : PointDerivation k H →ₗ[k] W} (ht : ∀ l, f (torusLie φ l) = g (torusLie φ l))
    (hr : ∀ i, f (D.rootVec i) = g (D.rootVec i)) : f = g := by
  rw [← LinearMap.eqLocus_eq_top, ← top_le_iff, ← D.span_eq_top]
  refine sup_le ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨l, rfl⟩
    exact ht l
  · rintro _ ⟨i, rfl⟩
    exact hr i

variable {V : FDComod k H} {ω : X} {v₀ : V} {c : V →ₗ[k] k}

section Form

variable (hc : ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace φ V μ, c x = 0)

omit [CharZero k] [Module.Free ℤ X] in
include hc in
/-- The coordinate of the highest weight vector on the values of the torus. -/
theorem apply_torusLie (l : X →+ k) (v : V) : c ⁅torusLie φ l, v⁆ = l ω * c v := by
  have hv : v ∈ ⨆ μ, FDComod.weightSpace φ V μ := FDComod.iSup_weightSpace φ V ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem μ w hw =>
    change c (V.lieAction (torusLie φ l) w) = _
    rw [V.lieAction_torusLie_of_mem hw, map_smul, smul_eq_mul]
    by_cases hμ : μ = ω
    · rw [hμ]
    · rw [hc μ hμ w hw, mul_zero, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add, map_add, map_add, hx, hy, mul_add]

/-- A root vector moves the weights by its root. -/
theorem rootVec_mem_weightSpace (i : ι) {μ : X} {v : V} (hv : v ∈ FDComod.weightSpace φ V μ) :
    V.lieAction (D.rootVec i) v ∈ FDComod.weightSpace φ V (μ + R.root i) :=
  V.mem_weightSpace_of_forall_torusLie fun l => by
    rw [TriangularFrame.lieAction_torusLie_apply V l (D.lie_torus l i) hv, map_add]

include hc in
/-- The coordinate of the highest weight vector kills the values of root vectors on it. -/
theorem apply_rootVec_highest (hv : v₀ ∈ FDComod.weightSpace φ V ω) (i : ι) :
    c ⁅D.rootVec i, v₀⁆ = 0 :=
  hc _ (by simpa using R.ne_zero i) _ (rootVec_mem_weightSpace D i hv)

variable {M : FDComod k H} (hM : (traceForm k (PointDerivation k H) M).Nondegenerate)
  [FiniteDimensional k (PointDerivation k H)] [Fintype ι] (hc1 : c v₀ = 1)
  (hv : v₀ ∈ FDComod.weightSpace φ V ω)

omit [CharZero k] [Module.Free ℤ X] [FiniteDimensional k (PointDerivation k H)] [Fintype ι] in
/-- Roots with one opposite are equal. -/
theorem _root_.RootPairing.eq_of_reflectionPerm_self_eq {i j : ι}
    (h : R.reflectionPerm i i = R.reflectionPerm j j) : i = j :=
  R.root.injective (neg_injective (by
    simpa only [root_reflectionPerm, reflection_apply_self] using congrArg R.root h))

include D hc hv in
/-- The vector of the highest weight vector lies in the torus. -/
theorem exists_momentVector_eq_torusLie :
    ∃ l : X →+ k, momentVector hM c v₀ = torusLie φ l := by
  obtain ⟨l, a, hl⟩ := D.exists_eq_add_sum (momentVector hM c v₀)
  have ha : a = 0 := by
    refine funext fun i => ?_
    obtain ⟨q, hq, hqi⟩ := D.exists_traceForm_rootVec_eq hM i
    have h := apply_momentVector hM c v₀ (D.rootVec (R.reflectionPerm i i))
    rw [apply_rootVec_highest D hc hv, hl, map_add, LinearMap.add_apply, traceForm_comm,
      D.traceForm_rootVec_torusLie, zero_add, map_sum, LinearMap.sum_apply,
      Finset.sum_eq_single i, map_smul, LinearMap.smul_apply, hqi, smul_eq_mul, mul_eq_zero] at h
    · exact h.resolve_right (by exact_mod_cast hq.ne')
    · intro j _ hj
      rw [map_smul, LinearMap.smul_apply, D.traceForm_rootVec_rootVec, smul_zero]
      exact fun h => hj (eq_of_reflectionPerm_self_eq h.symm)
    · simp
  refine ⟨l, ?_⟩
  rw [hl, ha]
  simp

include hc hc1 hv in
/-- **The expansion in root vectors.** -/
theorem momentVector_eq_sum (v : V) :
    momentVector hM c v = c v • momentVector hM c v₀ +
      ∑ i, ((traceForm k (PointDerivation k H) M (D.rootVec i)
        (D.rootVec (R.reflectionPerm i i)))⁻¹ * c ⁅D.rootVec i, v⁆) •
          D.rootVec (R.reflectionPerm i i) := by
  refine (LinearMap.BilinForm.toDual _ hM).injective (D.hom_ext (fun l => ?_) fun j => ?_)
  · simp only [LinearMap.BilinForm.toDual_def, apply_momentVector, map_add, map_smul, map_sum,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, D.traceForm_rootVec_torusLie,
      apply_torusLie hc, hc1, smul_eq_mul, mul_zero, mul_one, Finset.sum_const_zero, add_zero]
    exact mul_comm _ _
  · obtain ⟨q, hq, hqj⟩ := D.exists_traceForm_rootVec_eq hM j
    simp only [LinearMap.BilinForm.toDual_def, apply_momentVector, map_add, map_smul, map_sum,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      apply_rootVec_highest D hc hv, smul_zero, zero_add]
    rw [Finset.sum_eq_single j, traceForm_comm _ _ _ (D.rootVec (R.reflectionPerm j j)), hqj,
      smul_eq_mul, mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast hq.ne'), one_mul]
    · intro i _ hi
      rw [traceForm_comm _ _ _ (D.rootVec (R.reflectionPerm i i)),
        D.traceForm_rootVec_rootVec M fun h => hi (eq_of_reflectionPerm_self_eq h), smul_zero]
    · simp

variable {l : X →+ k} (hl : momentVector hM c v₀ = torusLie φ l)

omit [CharZero k] [Module.Free ℤ X] [Fintype ι] in
include hc hc1 hl in
/-- The value of the vector `l` of the torus at a root. -/
theorem apply_root_mul (i : ι) :
    l (R.root i) * traceForm k (PointDerivation k H) M (D.rootVec i)
      (D.rootVec (R.reflectionPerm i i)) = corootMap k R i ω := by
  have h := traceForm_lie_torusLie (φ := φ) (M := M) (e := D.rootVec i) (α := R.root i)
    (f := D.rootVec (R.reflectionPerm i i)) (fun l => by
      rw [D.lie_torus, root_reflectionPerm, reflection_apply_self]) l
  rw [D.lie_neg, traceForm_comm, ← hl, apply_momentVector, apply_torusLie hc, hc1, mul_one] at h
  exact h.symm

end Form

section Weights

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Fintype ι]
  [R.IsReduced] {b : R.Base} {T : TriangularFrame φ b} [Simple V]
  {M : FDComod k H} (hM : (traceForm k (PointDerivation k H) M).Nondegenerate)
  [FiniteDimensional k (PointDerivation k H)] {l : X →+ k}

open Base.WeightRep

omit [R.IsReduced] in
include D in
/-- **The vector `l` of the torus takes another value at the other weights.** -/
theorem apply_ne_of_weightSpace_ne_bot (hv : (T.weightRep V).IsSingular ω v₀) (hc1 : c v₀ = 1)
    (hc : ∀ μ, μ ≠ ω → ∀ x ∈ FDComod.weightSpace φ V μ, c x = 0)
    (hl : momentVector hM c v₀ = torusLie φ l) {μ : X} (hμ : μ ≠ ω)
    (hne : FDComod.weightSpace φ V μ ≠ ⊥) : l μ ≠ l ω := by
  classical
  have h0 : v₀ ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  set ρ := T.weightRep V
  have hq : ∀ i : b.support, ∃ r : ℚ, l (R.root i) = r ∧ 0 ≤ r ∧ (ρ.f i v₀ ≠ 0 → 0 < r) := by
    intro i
    obtain ⟨q, hq0, hq⟩ := D.exists_traceForm_rootVec_eq hM i
    obtain ⟨p, hp⟩ := ρ.opposite.exists_e_pow_eq_zero i v₀
    obtain ⟨m, hm, hfm⟩ := ρ.exists_nat_of_singular i hv.mem h0 (hv.e_eq_zero i) hp
    have h := apply_root_mul D hc hM hc1 hl i
    rw [hq, corootMap_apply, hm] at h
    refine ⟨m / q, ?_, by positivity, fun hf => div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero
      fun h0 => hf (by simpa [h0] using hfm))) hq0⟩
    have hqk : (q : k) ≠ 0 := by exact_mod_cast hq0.ne'
    rw [Rat.cast_div, eq_div_iff hqk, h]
    simp
  have key : ∀ w, ρ.lowerVec v₀ w ≠ 0 →
      ∃ r : ℚ, l (b.rootSum w) = r ∧ 0 ≤ r ∧ (w ≠ [] → 0 < r) := by
    intro w
    induction w with
    | nil => exact fun _ => ⟨0, by simp, le_rfl, fun h => absurd rfl h⟩
    | cons i w ih =>
      intro hw
      obtain ⟨r, hr, hr0, hr1⟩ := ih fun h => hw (by rw [lowerVec, h, map_zero])
      obtain ⟨q, hq, hq0, hq1⟩ := hq i
      refine ⟨q + r, by rw [Base.rootSum_cons, map_add, hq, hr, Rat.cast_add], add_nonneg hq0 hr0,
        fun _ => ?_⟩
      by_cases hw' : w = []
      · subst hw'
        exact add_pos_of_pos_of_nonneg (hq1 hw) hr0
      · exact add_pos_of_nonneg_of_pos hq0 (hr1 hw')
  obtain ⟨w, hw, hwμ⟩ : ∃ w, ρ.lowerVec v₀ w ≠ 0 ∧ ω - b.rootSum w = μ := by
    by_contra! hcon
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hne
    refine hx0 ?_
    have hle : ρ.lowerSpan v₀ ≤ LinearMap.ker (ρ.component μ) := Submodule.span_le.2 (by
      rintro _ ⟨w, rfl⟩
      by_cases hw : ρ.lowerVec v₀ w = 0
      · rw [hw]
        exact zero_mem _
      · exact (ρ.component_apply_of_mem μ (ρ.lowerVec_mem hv.mem w)).trans (if_neg (hcon w hw)))
    rw [(TriangularFrame.simple_iff_isSimple.1 ‹Simple V›).lowerSpan_eq_top hv h0] at hle
    have h := ρ.component_apply_of_mem μ hx
    rw [if_pos rfl] at h
    exact h.symm.trans (hle trivial)
  obtain ⟨r, hr, -, hr1⟩ := key w hw
  have hr0 := hr1 fun h => hμ (by rw [← hwμ, h, Base.rootSum_nil, sub_zero])
  rw [← hwμ, map_sub, hr]
  simpa using hr0.ne'

end Weights

end MainEquivalence

end
