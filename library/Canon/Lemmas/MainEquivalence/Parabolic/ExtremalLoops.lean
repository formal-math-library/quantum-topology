import Canon.Lemmas.MainEquivalence.Parabolic.IntegralUnipotent
import Canon.Lemmas.MainEquivalence.ParabolicComodules.OpenCell

/-!
# Points that take the highest weight vector as far as their poles allow

Let `V` be an irreducible representation of a reductive group whose highest weight vector `v` spans
the highest part for a dominant one-parameter group `l`, with coordinate `ξ`.  A point `g` over a
ring `K ⊇ A` whose matrix coefficients are multiples of `ξ (g v)`, up to units, is a product of an
integral point of the opposite unipotent group, a point of the Levi subgroup and an integral point
of the unipotent group of `l`.

## Main results

* `MainEquivalence.adjoin_coeffMap_vector_eq_top`: coordinates of the opposite unipotent group.
* `MainEquivalence.exists_opposite_mul_attractor`, `exists_opposite_mul_levi_mul_integral`: the
  decompositions.
* `MainEquivalence.exists_mul_levi_eq_levi_mul`: such points of the Levi subgroup carry integral
  points of the unipotent group to integral ones.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra RootPairing SatakeTheory SatakeTheory.Parabolic
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MainEquivalence

section Coordinates

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  {ι Y : Type*} [Finite ι] [AddCommGroup Y] {R : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} (D : RootDecomposition φ R) {l : X →+ ℤ}
  {V : FDComod k H} {χ : X} {v : V}

include D in
/-- **The coordinates of the moved highest weight vector generate the functions on the opposite
unipotent group**, if the weight is not orthogonal to its roots. -/
theorem adjoin_coeffMap_vector_eq_top (hv : v ∈ FDComod.weightSpace φ V χ) (hv0 : v ≠ 0)
    (hN : ∀ i, 0 < l (R.root i) → V.lieAction (D.rootVec i) v = 0)
    (hχ : ∀ i, 0 < l (R.root i) → R.coroot' i χ ≠ 0) :
    Algebra.adjoin k (Set.range fun η : V →ₗ[k] k =>
      Ideal.Quotient.mk (unipotentIdeal (innerAction φ) (-l)) (FDComod.coeffMap V η v)) = ⊤ := by
  classical
  let I := unipotentIdeal (innerAction φ) (-l)
  let q : (V →ₗ[k] k) →ₗ[k] H ⧸ I := (Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ
    TensorProduct.lid k H ∘ₗ (LinearMap.rTensorHom H).flip (V.coact v)
  refine adjoin_eq_top_of_forall_derivation (W := LinearMap.range q)
    (isPositiveGrading_unipotent (innerAction φ) (-l)) ?_ fun ζ hζ => ?_
  · rintro x _ ⟨η, rfl⟩
    have hη : η = ∑ μ ∈ (FDComod.finite_setOf_weightSpace_ne_bot φ V).toFinset,
        η ∘ₗ FDComod.act (FDComod.weightFunctional φ μ) V := by
      ext w
      obtain ⟨f, hf, rfl⟩ := FDComod.exists_finsupp_weight φ V w
      have key (μ) (hμ : μ ∈ f.support) : η (f μ) =
          (∑ ν ∈ (FDComod.finite_setOf_weightSpace_ne_bot φ V).toFinset,
            η ∘ₗ FDComod.act (FDComod.weightFunctional φ ν) V) (f μ) := by
        rw [LinearMap.sum_apply, Finset.sum_eq_single μ]
        · rw [LinearMap.comp_apply, FDComod.act_weightFunctional_eq φ V (hf μ), if_pos rfl]
        · intro ν _ hν
          rw [LinearMap.comp_apply, FDComod.act_weightFunctional_eq φ V (hf μ), if_neg hν.symm,
            map_zero]
        · intro h
          have h0 : FDComod.weightSpace φ V μ ≠ ⊥ := fun h' =>
            Finsupp.mem_support_iff.1 hμ ((Submodule.mem_bot k).1 (h' ▸ hf μ))
          exact absurd ((Set.Finite.mem_toFinset _).2 h0) h
      rw [Finsupp.sum, map_sum, map_sum]
      exact Finset.sum_congr rfl key
    rw [hη, map_sum, map_sum]
    refine sum_mem fun μ _ => ?_
    have h1 : q (η ∘ₗ FDComod.act (FDComod.weightFunctional φ μ) V) ∈
        (restrictAction (isStable_unipotentIdeal (innerAction φ) (-l))).grading (μ - χ) :=
      mk_mem_grading _ (FDComod.coeffMap_mem_grading V (fun ν hν w hw => by
        rw [LinearMap.comp_apply, FDComod.act_weightFunctional_eq φ V hw, if_neg hν, map_zero]) hv)
    rw [proj_of_mem h1]
    split_ifs
    · exact ⟨_, rfl⟩
    · exact zero_mem _
  · have h1 : PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k) I) ζ ∈
        D.rootSpan {i | 0 < (-l) (R.root i)} := by
      rw [← toSubmodule_idealLie_unipotent D]
      exact map_mkBialgHom_mem I ζ
    obtain ⟨c, hc, hsum⟩ := Finsupp.mem_span_image_iff_linearCombination k |>.1 h1
    have h2 : V.lieAction (PointDerivation.map (Bialgebra.Quotient.mkBialgHom I) ζ) v = 0 :=
      (Module.forall_dual_apply_eq_zero_iff k _).1 fun η => by
        rw [FDComod.lieAction_apply, FDComod.apply_act]
        exact hζ _ ⟨η, rfl⟩
    suffices h : c = 0 by
      refine map_mkBialgHom_injective I ?_
      rw [← hsum, h]
      simp
    ext j
    by_contra hj
    have hjl : 0 < (-l) (R.root j) := by
      by_contra h
      exact hj (Finsupp.notMem_support_iff.1 fun h' => h (hc h'))
    have h3 := congrArg (FDComod.act (FDComod.weightFunctional φ (χ + R.root j)) V) h2
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply,
      map_sum, Finset.sum_eq_single j, map_zero, map_smul, LinearMap.smul_apply, map_smul,
      FDComod.act_weightFunctional_eq φ V (lieAction_rootVec_mem D hv j), if_pos rfl,
      smul_eq_zero] at h3
    · have hj' : R.reflectionPerm (R.reflectionPerm j j) (R.reflectionPerm j j) = j :=
        let := R.indexNeg
        neg_neg j
      have hl' : 0 < l (R.root (R.reflectionPerm j j)) := by
        rw [root_reflectionPerm, reflection_apply_self, map_neg]
        exact hjl
      have h4 := lieAction_rootVec_neg_eq_zero_iff D hv hv0 (hN _ hl')
      rw [hj'] at h4
      exact h3.elim hj fun h => hχ _ hl' (h4.1 h)
    · intro i _ hij
      rw [map_smul, LinearMap.smul_apply, map_smul,
        FDComod.act_weightFunctional_eq φ V (lieAction_rootVec_mem D hv i), if_neg, smul_zero]
      exact fun h => hij (R.root.injective (add_left_cancel h))
    · intro h
      rw [Finsupp.notMem_support_iff.1 h, zero_smul, map_zero, LinearMap.zero_apply, map_zero]

end Coordinates

section Points

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Ideal H}
  {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}

/-- The moved coordinates of a vector that a subgroup multiplies by a character. -/
theorem pointHom_mul_coeffMap_of_coact_eq {V : FDComod k H} {v : V} {x : H ⧸ I}
    (hx : (Ideal.Quotient.mkₐ k I).toLinearMap.lTensor V (V.coact v) = v ⊗ₜ[k] x)
    (u : Points k H K) {q : Points k H K} (hq : ∀ a ∈ I, pointHom q a = 0) (η : V →ₗ[k] k) :
    pointHom (u * q) (FDComod.coeffMap V η v) =
      pointHom u (FDComod.coeffMap V η v) * Ideal.Quotient.liftₐ I (pointHom q) hq x := by
  have h (s : V.carrier ⊗[k] H) : Algebra.TensorProduct.lift (pointHom u) (pointHom q)
      (fun _ _ => Commute.all _ _) ((FDComod.coeffMap V η).rTensor H s) =
        LinearMap.mul' k K (TensorProduct.map ((pointHom u).toLinearMap ∘ₗ FDComod.coeffMap V η)
          (Ideal.Quotient.liftₐ I (pointHom q) hq).toLinearMap
            ((Ideal.Quotient.mkₐ k I).toLinearMap.lTensor V s)) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x a => simp; rfl
  rw [pointHom_mul, FDComod.comul_coeffMap, h, hx]
  simp

/-- Integral points keep the bounds of matrix coefficients. -/
theorem exists_pointHom_mul_coeffMap_eq {V : FDComod k H} {g : Points k H K} {c : K}
    (hg : ∀ (η : V →ₗ[k] k) (w : V), ∃ a, c * pointHom g (FDComod.coeffMap V η w) = j a)
    (n : Points k H A) (η : V →ₗ[k] k) (w : V) :
    ∃ a, c * pointHom (pointsMap k H j n * g) (FDComod.coeffMap V η w) = j a := by
  let b := Module.finBasis k V
  choose a ha using fun i => hg (b.coord i) w
  have h : V.coact w = ∑ i, b i ⊗ₜ[k] FDComod.coeffMap V (b.coord i) w :=
    (FDComod.sum_basis_tmul_coordTensor b _).symm
  refine ⟨∑ i, pointHom n (FDComod.coeffMap V η (b i)) * a i, ?_⟩
  rw [pointHom_mul, FDComod.comul_coeffMap, h, map_sum, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← ha, LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, mul_left_comm]
  rfl

end Points

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {l : X →+ ℤ} {V : FDComod k H} {χ : X}
  {v : V} {ξ : V →ₗ[k] k} (hH : IsReductive k H) (B : BorelTorus k H X) (hl : B.IsDominant l)
  (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
  (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
  (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
  (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ)

section

include hξ hlt

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The coordinate of the highest weight vector does not see the opposite unipotent group. -/
theorem pointHom_opposite_mul_coeffMap {R : Type u} [CommRing R] [Algebra k R] {u p : Points k H R}
    (hu : ∀ a ∈ unipotentIdeal (innerAction B.torus) (-l), pointHom u a = 0) (w : V) :
    pointHom (u * p) (FDComod.coeffMap V ξ w) = pointHom p (FDComod.coeffMap V ξ w) := by
  have hval (p : Points k H R) : evalVectors V ξ (pointAutHom p V (1 ⊗ₜ[k] w)) =
    pointHom p (FDComod.coeffMap V ξ w) := evalVectors_pointAct _ V ξ w
  rw [← hval, ← hval, map_mul]
  refine evalVectors_pointAutHom_of_unipotent hξ (fun μ hμ => ?_) hu _
  by_cases h : μ = χ
  · exact h ▸ le_rfl
  · exact (hlt μ h hμ).le

end

include hH hl hχ hv hξv hξ hlt

/-- **Points that carry the highest weight vector to the multiple of an integral vector** whose
highest coordinate is invertible are products of integral points of the opposite unipotent group and
points of the parabolic subgroup. -/
theorem exists_opposite_mul_attractor [Simple V] (hV : B.IsHighestWeight V χ)
    {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}
    (hj : Function.Injective j) {g : Points k H K} {c : K}
    (hg : ∀ η : V →ₗ[k] k, ∃ a, c * pointHom g (FDComod.coeffMap V η v) = j a)
    (hu : ∃ a, IsUnit a ∧ c * pointHom g (FDComod.coeffMap V ξ v) = j a) :
    ∃ (u : Points k H A) (q : Points k H K),
      (∀ a ∈ unipotentIdeal (innerAction B.torus) (-l), pointHom u a = 0) ∧
        (∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom q a = 0) ∧
          pointsMap k H j u * q = g := by
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have hvχ : v ∈ FDComod.weightSpace B.torus V χ := hv ▸ Submodule.mem_span_singleton_self v
  have h0 : v ≠ 0 := fun h => by simp [h] at hξv
  obtain ⟨L, hL, hLχ⟩ := hV
  have hLv : L = k ∙ v := by
    refine Submodule.eq_of_le_of_finrank_le (hLχ.trans hv.le) ?_
    rw [hL.1, finrank_span_singleton h0]
  rw [hLv] at hL
  obtain ⟨x, hx⟩ := exists_groupLike_of_isStableLine hH B hl hvχ hL
    fun α hα c hc => (hχ α hα c hc).1
  obtain ⟨d, hd⟩ := exists_isCellFunction hH B hl h0 hx
    (pointHom_eq_zero_of_isStableLine hH B hl hvχ hL hχ)
  have hdξ : FDComod.coeffMap V ξ v = d := by
    refine hd.cellHom_injective ?_
    rw [cellHom_of_forall fun hu => pointHom_opposite_mul_coeffMap B hξ hlt hu v,
      cellHom_of_forall hd.pointHom_mul, hd.mk_eq]
    refine congrArg (1 ⊗ₜ[k] ·) ?_
    have h (t : V.carrier ⊗[k] H) : Ideal.Quotient.mk _ (TensorProduct.lid k H (ξ.rTensor H t)) =
        TensorProduct.lid k _ (ξ.rTensor _ ((Ideal.Quotient.mkₐ k
          (attractorIdeal (innerAction B.torus) l)).toLinearMap.lTensor V t)) := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a => simp; rfl
    rw [FDComod.coeffMap_apply, h, hx, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hξv,
      one_smul]
  obtain ⟨a, ha, hca⟩ := hu
  obtain ⟨a', ha'⟩ := ha.exists_left_inv
  have hgd : IsUnit (pointHom g d) := hdξ ▸ isUnit_of_mul_isUnit_right (hca ▸ ha.map j)
  obtain ⟨u, q, hu, hq, rfl⟩ := hd.exists_mul_eq hgd
  have huq := pointHom_mul_coeffMap_of_coact_eq hx u hq
  have hu1 : pointHom u (FDComod.coeffMap V ξ v) = 1 := by
    rw [← mul_one u, pointHom_opposite_mul_coeffMap B hξ hlt hu, pointHom_one,
      FDComod.counit_coeffMap, hξv, map_one]
  rw [huq, hu1, one_mul] at hca
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨u, hu', rfl⟩ := exists_pointsMap_eq_of_adjoin (adjoin_coeffMap_vector_eq_top D hvχ h0
    (fun i hi => by
      have h2 := lieAction_rootVec_mem D hvχ i
      by_contra h3
      have h4 := hlt (χ + R.root i) (by simpa using R.ne_zero i) fun h => h3 (by simpa [h] using h2)
      rw [map_add] at h4
      omega) fun i hi => coroot'_ne_zero_of_pos B hl hχ D hi) hj hu (by
    rintro _ ⟨η, rfl⟩
    obtain ⟨b, hb⟩ := hg η
    refine ⟨b * a', ?_⟩
    change j (b * a') = pointHom u (FDComod.coeffMap V η v)
    rw [huq, mul_left_comm, hca] at hb
    rw [map_mul, ← hb, mul_assoc, ← map_mul, mul_comm a, ha', map_one, mul_one])
  exact ⟨u, q, hu', hq, rfl⟩

/-- **Points that take the highest weight vector as far as their poles allow** are products of
integral points of the two opposite unipotent groups and a point of the Levi subgroup. -/
theorem exists_opposite_mul_levi_mul_integral [Simple V] (hV : B.IsHighestWeight V χ)
    {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra k K] {j : A →ₐ[k] K}
    (hj : Function.Injective j) {g : Points k H K} {c : K}
    (hg : ∀ (η : V →ₗ[k] k) (w : V), ∃ a, c * pointHom g (FDComod.coeffMap V η w) = j a)
    (hu : ∃ a, IsUnit a ∧ c * pointHom g (FDComod.coeffMap V ξ v) = j a) :
    ∃ (u : Points k H A) (m : Points k H K) (n : Points k H A),
      (∀ a ∈ unipotentIdeal (innerAction B.torus) (-l), pointHom u a = 0) ∧
        (∀ a ∈ fixedIdeal (innerAction B.torus) l, pointHom m a = 0) ∧
          (∀ a ∈ unipotentIdeal (innerAction B.torus) l, pointHom n a = 0) ∧
            pointsMap k H j u * m * pointsMap k H j n = g := by
  obtain ⟨u, q, hu', hq, rfl⟩ :=
    exists_opposite_mul_attractor hH B hl hχ hv hξv hξ hlt hV hj (fun η => hg η v) hu
  have hinv (w : V) : pointHom (pointsMap k H j u * q) (FDComod.coeffMap V ξ w) =
      pointHom q (FDComod.coeffMap V ξ w) :=
    pointHom_opposite_mul_coeffMap B hξ hlt
      (fun a ha => (congrArg j (hu' a ha)).trans (map_zero j)) w
  obtain ⟨a, ha, hca⟩ := hu
  obtain ⟨a', ha'⟩ := ha.exists_left_inv
  have hc : IsUnit c := isUnit_of_mul_isUnit_left (hca ▸ ha.map j)
  rw [hinv] at hca
  obtain ⟨m, n, hm, hn, rfl⟩ := exists_levi_mul_integral hH B hl hχ hv hξv hξ hlt hj hq fun w => by
    obtain ⟨b, hb⟩ := hg ξ w
    refine ⟨b * a', hc.mul_left_cancel ?_⟩
    rw [← hinv, hb, ← mul_assoc, hca, ← map_mul, mul_left_comm, mul_comm a, ha', mul_one]
  exact ⟨u, m, n, hu', hm, hn, mul_assoc _ _ _⟩

/-- **A point of the Levi subgroup that takes the highest weight vector as far as its poles allow**
carries integral points of the unipotent group to integral ones. -/
theorem exists_mul_levi_eq_levi_mul {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra k K] {j : A →ₐ[k] K} (hj : Function.Injective j) {m : Points k H K}
    (hm : ∀ a ∈ fixedIdeal (innerAction B.torus) l, pointHom m a = 0) {c : K}
    (hg : ∀ (η : V →ₗ[k] k) (w : V), ∃ a, c * pointHom m (FDComod.coeffMap V η w) = j a)
    (hu : ∃ a, IsUnit a ∧ c * pointHom m (FDComod.coeffMap V ξ v) = j a) {n : Points k H A}
    (hn : ∀ a ∈ unipotentIdeal (innerAction B.torus) l, pointHom n a = 0) :
    ∃ n' : Points k H A, (∀ a ∈ unipotentIdeal (innerAction B.torus) l, pointHom n' a = 0) ∧
      pointsMap k H j n * m = m * pointsMap k H j n' := by
  obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  have hvχ : v ∈ FDComod.weightSpace B.torus V χ := hv ▸ Submodule.mem_span_singleton_self v
  obtain ⟨a, ha, hca⟩ := hu
  obtain ⟨a', ha'⟩ := ha.exists_left_inv
  have hc : IsUnit c := isUnit_of_mul_isUnit_left (hca ▸ ha.map j)
  have hm' : ∀ a ∈ attractorIdeal (innerAction B.torus) l, pointHom m⁻¹ a = 0 := by
    obtain ⟨p, rfl⟩ := exists_subgroupPoints_eq _ hm
    rw [← map_inv]
    exact fun a ha => subgroupPoints_vanish _ _ (attractorIdeal_le_fixedIdeal _ _ ha)
  have hu : ∀ a ∈ unipotentIdeal (innerAction B.torus) l,
      pointHom (m⁻¹ * pointsMap k H j n * m⁻¹⁻¹) a = 0 := by
    refine conj_unipotentIdeal _ _ hm' fun a ha => ?_
    change j (pointHom n a) = 0
    rw [hn a ha, map_zero]
  obtain ⟨n', hn', h⟩ := exists_pointsMap_eq_of_adjoin (adjoin_coeffMap_eq_top D l V hvχ
    (by rw [hξv]; exact one_ne_zero) hξ (fun i hi => by
      have h2 := lieAction_rootVec_mem D hvχ i
      by_contra h0
      have h3 := hlt (χ + R.root i) (by simpa using R.ne_zero i) fun h => h0 (by simpa [h] using h2)
      rw [map_add] at h3
      omega) fun i hi => coroot'_ne_zero_of_pos B hl hχ D hi) hj hu (by
    rintro _ ⟨w, rfl⟩
    obtain ⟨b, hb⟩ := exists_pointHom_mul_coeffMap_eq hg n ξ w
    refine ⟨a' * b, ?_⟩
    have h1 := pointHom_levi_mul_coeffMap hv hξv hξ hlt hm (m⁻¹ * pointsMap k H j n * m⁻¹⁻¹) w
    rw [inv_inv, mul_assoc, mul_inv_cancel_left] at h1
    change j (a' * b) = pointHom (m⁻¹ * pointsMap k H j n * m⁻¹⁻¹) (FDComod.coeffMap V ξ w)
    rw [map_mul, ← hb, h1, ← mul_assoc c, hca, ← mul_assoc, ← map_mul, ha', map_one, one_mul,
      inv_inv, mul_assoc])
  refine ⟨n', hn', ?_⟩
  rw [h, inv_inv, mul_assoc, mul_inv_cancel_left]

end MainEquivalence
