/-
The leading monomial of a face trace on a stated tangle whose pieces in the faces have no end
with the state `-`: the coefficient at the edge numbers of the tangle is a product of the
triangle traces of the all-plus pieces, and no other monomial has larger exponents.
-/
import Canon.Lemmas.QuantumTrace.FaceTrace

/-!
# The leading term of a face trace

Let `T` be a face trace of a triangulated surface: after the splitting of the Chekhov–Fock
algebra into the faces it sends the class of a stated tangle `K` in good position to the sum,
over the lifts of `K` to the faces, of the tensor products of the triangle traces of the pieces
(`Skein.IsFaceTrace`).  The triangle trace of a stated tangle of the triangle is a scalar
multiple of the Weyl ordered monomial whose exponents are the sums of the states on the three
sides.  Hence the exponents of the monomials of `T [K]` are the sums of states of the lifts of
`K`, and they are largest for the lift all of whose states are `+`, the only lift with these
exponents.

## Main results

* `Skein.StatedTangle.stateSum_le_of_fst_eq`, `Skein.StatedTangle.eq_of_stateSum_eq`: among the
  stated tangles with given bands the one without ends of state `-` has the largest sums of
  states, and is the only one with these sums.
* `Skein.IsFaceTrace.isUnit_repr_and_le`: if the triangle traces of the pieces of a lift `K₀` of
  `K` are invertible multiples of monomials, the sums of states of `K₀` are the numbers `k`, and
  `K₀` is the only lift with these sums, all others having smaller ones, then the coefficient of
  `T [K]` at the monomial with exponents `k` is invertible and its other monomials have
  exponents below `k`.
* `Skein.IsFaceTrace.isUnit_repr_and_le_of_plus`: the same for a lift without ends of state
  `-`.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface

noncomputable section

universe u v t

namespace Skein

/-! ### Stated tangles all of whose states are `+` -/

section Plus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [T2Space S]
  {X : Set S}

omit [T2Space S] in
/-- A common parametrisation of two stated tangles with the same bands, the second of which has
no end with the state `-`: the labels of the second are all `+`. -/
theorem StatedTangle.exists_param_of_fst_eq {T T' : StatedTangle I X ℤˣ} (hB : T.1.1 = T'.1.1)
    (hplus : T'.1.2 (-1) = ∅) :
    ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
      (σ : Fin m → Bool → ℤˣ), IsTangleParam I X c a ∧ T.1.2 = bandEnds a σ ∧
        T'.1.2 = bandEnds a fun _ _ => 1 := by
  obtain ⟨n, m, c, a, σ', h, hB', he'⟩ := T'.2
  obtain ⟨σ, hσ⟩ := T.exists_labels_of_bandSystemSet_eq h (hB.trans hB')
  have hσ' : σ' = fun _ _ => 1 := by
    funext j b
    rcases Int.units_eq_one_or (σ' j b) with h1 | h1
    · exact h1
    · have hmem : a j (endParam b, 0) ∈ T'.1.2 (-1) := by
        rw [he']
        exact mem_bandEnds_iff.2 ⟨(j, b), h1, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
      rw [hplus] at hmem
      exact absurd hmem (notMem_empty _)
  exact ⟨n, m, c, a, σ, h, hσ, hσ' ▸ he'⟩

/-- **The all-plus state has the largest state sums**: among the stated tangles with given
bands, the one without ends of state `-` has the largest sum of states over every set. -/
theorem StatedTangle.stateSum_le_of_fst_eq {T T' : StatedTangle I X ℤˣ} (hB : T.1.1 = T'.1.1)
    (hplus : T'.1.2 (-1) = ∅) (C : Set S) : T.stateSum C ≤ T'.stateSum C := by
  classical
  obtain ⟨n, m, c, a, σ, h, hσ, hσ'⟩ := StatedTangle.exists_param_of_fst_eq hB hplus
  rw [T.stateSum_eq h hσ, T'.stateSum_eq h hσ']
  unfold paramStateSum
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · rcases Int.units_eq_one_or (σ e.1 e.2) with h1 | h1 <;> simp [h1]
  · exact le_rfl

/-- **The all-plus state is the only one with the largest state sums**: a stated tangle with the
bands of a stated tangle without ends of state `-`, and with the same sums of states over sets
that cover the end locus, is that tangle. -/
theorem StatedTangle.eq_of_stateSum_eq {ι : Type*} {T T' : StatedTangle I X ℤˣ}
    (hB : T.1.1 = T'.1.1) (hplus : T'.1.2 (-1) = ∅) (C : ι → Set S) (hC : X ⊆ ⋃ i, C i)
    (hsum : ∀ i, T.stateSum (C i) = T'.stateSum (C i)) : T = T' := by
  classical
  obtain ⟨n, m, c, a, σ, h, hσ, hσ'⟩ := StatedTangle.exists_param_of_fst_eq hB hplus
  have hσ1 : σ = fun _ _ => 1 := by
    funext j b
    have hX : (a j (endParam b, 0)).1 ∈ X :=
      (h.2.1 j _ (endParam_mem b) 0 ⟨by norm_num, by norm_num⟩).1
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hC hX)
    have h1 := hsum i
    rw [T.stateSum_eq h hσ, T'.stateSum_eq h hσ'] at h1
    unfold paramStateSum at h1
    have hle : ∀ e ∈ (Finset.univ : Finset (Fin m × Bool)),
        (if (a e.1 (endParam e.2, 0)).1 ∈ C i then ((σ e.1 e.2 : ℤˣ) : ℤ) else 0) ≤
          if (a e.1 (endParam e.2, 0)).1 ∈ C i then (((1 : ℤˣ) : ℤˣ) : ℤ) else 0 := by
      intro e _
      split_ifs
      · rcases Int.units_eq_one_or (σ e.1 e.2) with h2 | h2 <;> simp [h2]
      · exact le_rfl
    have h2 := (Finset.sum_eq_sum_iff_of_le hle).1 h1 (j, b) (Finset.mem_univ _)
    rw [if_pos hi, if_pos hi] at h2
    exact Units.ext h2
  exact Subtype.ext (Prod.ext hB (hσ.trans ((congrArg (bandEnds a) hσ1).trans hσ'.symm)))

end Plus

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} [Fintype F] {w : Rˣ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E}

/-- **The leading term of a face trace.**  Let `T` be a face trace of the triangulated surface,
`K` a stated tangle that crosses the inner edges vertically and at different heights, and `K₀`
a lift of `K` to the faces whose sums of states on the sides are the numbers `k` of the edges.
Assume that every lift of `K` has sums of states at most `k`, that `K₀` is the only one with the
sums `k`, and that the triangle trace of every piece of `K₀` is an invertible multiple of the
monomial of its sums of states.  Then the coefficient of `T [K]` at the monomial with the
exponents `k` is invertible, and every monomial of `T [K]` has exponents at most `k`. -/
theorem IsFaceTrace.isUnit_repr_and_le
    {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}
    (hT : IsFaceTrace w o lam T)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      (fun e : {e : F × ModelTriangle.{u} // e.2 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
          χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) e.1.2))
    {K₀ : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hK₀ : K₀ ∈ IsTriangularDecomposition.lifts χ K) {k : E → ℤ}
    (hk : ∀ f i, (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet
      (ModelTriangle.triangulation.{u}.side () i)) = k (lam.side f i))
    (hle : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∀ f i,
      (L f).stateSum (ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () i)) ≤ k (lam.side f i))
    (heq : ∀ L ∈ IsTriangularDecomposition.lifts χ K, (∀ f i,
      (L f).stateSum (ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () i)) = k (lam.side f i)) → L = K₀)
    (hunit : ∀ f, ∃ c : Rˣ, triangleTrace w ψ
        (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (K₀ f)) =
      (c : R) • ChekhovFock.monomial w ModelTriangle.triangulation.{u}.side fun e =>
        (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet e)) :
    IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) k) ∧
      ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) l ≠ 0 → l ≤ k := by
  classical
  have := lam.t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  set τ := ModelTriangle.triangulation.{u} with hτdef
  have hs : Function.Injective (τ.side ()) := IdealTriangulation.side_unit_injective τ
  have hbij : Function.Bijective (τ.side ()) := ⟨hs, Finite.injective_iff_surjective.1 hs⟩
  obtain ⟨ρ, ⟨-, -, χ', hχ', -, hsum⟩, hsplit⟩ := hT.exists_faceSplit_eq hψ
  obtain rfl : χ = χ' := hχ.eq hχ'
  have hfin : (IsTriangularDecomposition.lifts χ K).Finite :=
    (Finite.pi' fun f =>
      StatedTangle.finite_setOf_fst_eq (Prod.map (χ f) id ⁻¹' K.1.1)).subset fun Q hQ f => hQ.1 f
  -- the value of the triangle trace on every stated tangle of the triangle
  have hφ : ∀ T₀ : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}, ∃ c : R,
      triangleTrace w ψ (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ T₀) =
        c • ChekhovFock.monomial w τ.side fun e => T₀.stateSum (τ.edgeSet e) := fun T₀ =>
    StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w hs ψ hψ
      (fun k ε ε' => exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation k ε ε')
      T₀
  choose c hc using hφ
  -- the weight of a lift
  have hwt : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∃ kL : E → ℤ,
      ∀ f, facePullback lam.side τ.side f kL = fun e => (L f).stateSum (τ.edgeSet e) :=
    fun L hL => exists_facePullback_eq lam.side hbij
      (fun f e => (L f).stateSum (τ.edgeSet e))
      (fun f g i j hij => StatedTangle.IsFaceLift.stateSum_eq hχ hL hij)
  choose! kL hkL using hwt
  have hkLside : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∀ f i,
      kL L (lam.side f i) = (L f).stateSum (τ.edgeSet (τ.side () i)) := fun L hL f i => by
    rw [← facePullback_side lam.side hs f (kL L) i, hkL L hL f]
  have hval : (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
      ∑ L ∈ hfin.toFinset, (∏ f, c (L f)) • ChekhovFock.monomial w lam.side (kL L) := by
    apply ChekhovFock.faceSplit_injective w lam.side hs lam.side_surjective
    rw [hsplit K, hsum K hK, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L hL => ?_
    have hL' := hfin.mem_toFinset.1 hL
    rw [PiTensorProduct.map_tprod, map_smul, ChekhovFock.faceSplit_monomial]
    simp only [hc, hkL L hL']
    rw [MultilinearMap.map_smul_univ]
  have hrepr : ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
      (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) l =
        ∑ L ∈ hfin.toFinset, if kL L = l then ∏ f, c (L f) else 0 := by
    intro l
    rw [hval, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e, QuantumTorus.repr_e,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hkK₀ : kL K₀ = k := by
    funext e
    obtain ⟨f, i, rfl⟩ := lam.side_surjective e
    rw [hkLside K₀ hK₀, hk]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hrepr k, Finset.sum_eq_single_of_mem K₀ (hfin.mem_toFinset.2 hK₀), if_pos hkK₀]
    · rw [IsUnit.prod_univ_iff]
      intro f
      obtain ⟨u, hu⟩ := hunit f
      change _ = (u : R) • ChekhovFock.monomial w τ.side fun e =>
        (K₀ f).stateSum (τ.edgeSet e) at hu
      have h1 := congrArg (fun x => (QuantumTorus.basis w (Surface.edgeForm τ.side)).repr x
        fun e => (K₀ f).stateSum (τ.edgeSet e)) ((hc (K₀ f)).symm.trans hu)
      simp only [map_smul, Finsupp.smul_apply, ChekhovFock.monomial_eq_e, smul_eq_mul] at h1
      rw [QuantumTorus.repr_e, Finsupp.single_eq_same, mul_one, mul_one] at h1
      rw [h1]
      exact u.isUnit
    · intro L hL hne
      rw [if_neg]
      intro hkLk
      refine hne (heq L (hfin.mem_toFinset.1 hL) fun f i => ?_)
      rw [← hkLside L (hfin.mem_toFinset.1 hL), hkLk]
  · rw [hrepr l] at hl
    obtain ⟨L, hL, hLne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
    have hL' := hfin.mem_toFinset.1 hL
    have hkLl : kL L = l := by
      by_contra h
      exact hLne (if_neg h)
    intro e
    obtain ⟨f, i, rfl⟩ := lam.side_surjective e
    rw [← hkLl, hkLside L hL']
    exact hle L hL' f i

/-- **The leading term of a face trace, from the all-plus lift.**  Let `T` be a face trace of
the triangulated surface, `K` a stated tangle that crosses the inner edges vertically and at
different heights, and `K₀` a lift of `K` to the faces without ends of state `-`, whose sums of
states on the sides are the numbers `k` of the edges.  If the triangle trace of every piece of
`K₀` is an invertible multiple of the monomial of its sums of states, then the coefficient of
`T [K]` at the monomial with the exponents `k` is invertible, and every monomial of `T [K]` has
exponents at most `k`. -/
theorem IsFaceTrace.isUnit_repr_and_le_of_plus
    {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}
    (hT : IsFaceTrace w o lam T)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ)
    {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {K : StatedSurfaceTangle (𝓡∂ 2) S}
    (hK : K.IsJointlyVerticallyTransverse
      (fun e : {e : F × ModelTriangle.{u} // e.2 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
          χ e.1 e.2 ∉ (𝓡∂ 2).boundary S} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) e.1.2))
    {K₀ : F → StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u}}
    (hK₀ : K₀ ∈ IsTriangularDecomposition.lifts χ K) (hplus : ∀ f, (K₀ f).1.2 (-1) = ∅)
    {k : E → ℤ}
    (hk : ∀ f i, (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet
      (ModelTriangle.triangulation.{u}.side () i)) = k (lam.side f i))
    (hunit : ∀ f, ∃ c : Rˣ, triangleTrace w ψ
        (StatedSkein.mk ModelTriangle.orientation.{u} R w⁻¹ (K₀ f)) =
      (c : R) • ChekhovFock.monomial w ModelTriangle.triangulation.{u}.side fun e =>
        (K₀ f).stateSum (ModelTriangle.triangulation.{u}.edgeSet e)) :
    IsUnit ((QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) k) ∧
      ∀ l, (QuantumTorus.basis w (Surface.edgeForm lam.side)).repr
        (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) l ≠ 0 → l ≤ k := by
  have := ModelTriangle.triangulation.{u}.t2Space
  have hB : ∀ L ∈ IsTriangularDecomposition.lifts χ K, ∀ f, (L f).1.1 = (K₀ f).1.1 :=
    fun L hL f => (hL.1 f).trans (hK₀.1 f).symm
  refine hT.isUnit_repr_and_le hψ hχ hK hK₀ hk (fun L hL f i => ?_) (fun L hL h => ?_) hunit
  · rw [← hk f i]
    exact StatedTangle.stateSum_le_of_fst_eq (hB L hL f) (hplus f) _
  · funext f
    refine StatedTangle.eq_of_stateSum_eq (hB L hL f) (hplus f)
      (fun i : Fin 3 => ModelTriangle.triangulation.{u}.edgeSet
        (ModelTriangle.triangulation.{u}.side () i)) (fun d hd => ?_)
      fun i => (h f i).trans (hk f i).symm
    obtain ⟨i, x, hx, rfl⟩ :=
      (IdealTriangulation.mem_boundary_unit_iff ModelTriangle.triangulation.{u}).1 hd
    exact mem_iUnion.2 ⟨i, ModelTriangle.triangulation.{u}.faceMap_mem_edgeSet (f := ()) hx⟩

end Skein
