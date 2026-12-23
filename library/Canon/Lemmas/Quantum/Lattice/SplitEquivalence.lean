/-
Irreducible representations of a lattice algebra seen on two complementary sets of sites.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.CommonVector
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Quantum.Lattice.SplitState

/-!
# Representations on two complementary regions

The products of elements of two complementary sets of sites span a dense subspace. If on each of
the two sets the restriction of an irreducible representation is quasi-equivalent to an
irreducible representation, then some unit vector has as functional the product of two given
vector functionals of those, and two such representations are quasi-equivalent.

## Main results

* `Quantum.Lattice.IsQuasiLocalAlgebra.mem_of_forall_mul_mem_region`, for a region, and
  `Quantum.Lattice.IsQuasiLocalAlgebra.mem_of_forall_mul_mem`, for all sites.
* `Quantum.Lattice.IsQuasiLocalAlgebra.mul_ne_zero_of_commute`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.IsSplit.compl`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_vector_inner_eq_mul`.
* `Quantum.Lattice.IsQuasiLocalAlgebra.isQuasiEquivalent_of_regions`.
-/

open scoped InnerProductSpace

universe u

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}

/-- A closed subspace that holds the products of two parts of a region holds its algebra. -/
theorem mem_of_forall_mul_mem_region (hι : IsQuasiLocalAlgebra d ι) {S : Submodule ℂ A}
    (hS : IsClosed (S : Set A)) {Δ : Set V}
    (h : ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra (Δ \ Γ), a * b ∈ S) {x : A}
    (hx : x ∈ hι.regionAlgebra Δ) : x ∈ S := by
  classical
  suffices hloc : ∀ (X : Finset V), (X : Set V) ⊆ Δ → ∀ a, ι X a ∈ S by
    refine hS.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨X, a, hX, hxa⟩ := hι.exists_norm_sub_apply_lt hx hε
    exact ⟨ι X a, hloc X hX a, by rwa [dist_eq_norm]⟩
  intro X hXΔ a
  have hX : ({x ∈ X | x ∈ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  have hY : ({x ∈ X | x ∉ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  have hunit : ∀ u v, ι X (matrixUnit X u v) ∈ S := by
    intro u v
    have he : matrixUnit X u v = productOp fun x => Matrix.single (u x) (v x) 1 := by
      refine opMatrix_injective (Matrix.ext fun p q => ?_)
      rw [opMatrix_matrixUnit, opMatrix_productOp]
      simp only [Matrix.single, Matrix.of_apply, Fintype.prod_ite_zero, Finset.prod_const_one,
        funext_iff, forall_and]
    rw [he, productOp_eq_mul hX hY (Finset.disjoint_filter_filter_not _ _ _)
      (Finset.filter_union_filter_not_eq _ _), map_mul, hι.apply_includeOp, hι.apply_includeOp]
    exact h _ (hι.apply_mem_regionAlgebra (fun y hy => (Finset.mem_filter.1 hy).2) _)
      _ (hι.apply_mem_regionAlgebra
        (fun y hy => Set.mem_sdiff_of_mem (hXΔ (hY hy)) (Finset.mem_filter.1 hy).2) _)
  rw [eq_sum_opMatrix_smul_matrixUnit a]
  simp only [map_sum, map_smul]
  exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (hunit u v)

/-- The algebra of all the sites is everything. -/
theorem mem_regionAlgebra_univ (hι : IsQuasiLocalAlgebra d ι) (x : A) :
    x ∈ hι.regionAlgebra Set.univ := by
  refine closure_minimal (Set.iUnion_subset fun X => ?_) (hι.isClosed_regionAlgebra _) (hι.dense x)
  rintro _ ⟨a, rfl⟩
  exact hι.apply_mem_regionAlgebra (Set.subset_univ _) a

/-- A closed subspace that holds the products of the two regions is everything. -/
theorem mem_of_forall_mul_mem (hι : IsQuasiLocalAlgebra d ι) {S : Submodule ℂ A}
    (hS : IsClosed (S : Set A))
    (h : ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, a * b ∈ S) (x : A) : x ∈ S :=
  hι.mem_of_forall_mul_mem_region hS (by rwa [← Set.compl_eq_univ_sdiff])
    (hι.mem_regionAlgebra_univ x)

/-- A state that splits along a set of sites splits along the other sites. -/
theorem IsSplit.compl {ω : A →ₗ[ℂ] ℂ} (hs : hι.IsSplit Γ ω) : hι.IsSplit Γᶜ ω := by
  obtain ⟨φ, hφ, hprod, he⟩ := hs
  refine ⟨φ, hφ, fun a ha b hb => ?_, he⟩
  rw [compl_compl] at hb
  rw [(hι.commute_of_mem_regionAlgebra disjoint_compl_left ha hb).eq, hprod b hb a ha, mul_comm]

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)}
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- A rank-one projection of an irreducible representation of a region gives a projection in the
algebra that the region generates, compressing to the vector functional. -/
theorem exists_projection_of_vector (hρ : ρ.IsIrreducibleRep)
    (he : ρ.IsQuasiEquivalent (π.comp (hι.regionAlgebra Γ).subtype)) {k : K} (hk : ‖k‖ = 1) :
    ∃ p ∈ (π.comp (hι.regionAlgebra Γ).subtype).generatedVonNeumannAlgebra,
      p ≠ 0 ∧ IsSelfAdjoint p ∧ p * p = p ∧
      ∀ a : hι.regionAlgebra Γ, p * π a * p = ⟪k, ρ a k⟫_ℂ • p := by
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  obtain ⟨e, he⟩ := hρ.exists_equiv_generated he
  set T := InnerProductSpace.rankOne ℂ k k with hT
  have hTT : ∀ R : K →L[ℂ] K, T * R * T = ⟪k, R k⟫_ℂ • T := fun R =>
    ContinuousLinearMap.ext fun z => by
      simp [hT, mul_apply_eq_comp, smul_smul, mul_comm]
  set p := e.symm T with hp
  have hpa : ∀ a : hι.regionAlgebra Γ, p * ⟨_, StarAlgHom.apply_mem_generatedVonNeumannAlgebra
      (π.comp (hι.regionAlgebra Γ).subtype) a⟩ * p = ⟪k, ρ a k⟫_ℂ • p := fun a => by
    apply EquivLike.injective e
    rw [map_mul, map_mul, map_smul, he, hp, StarAlgEquiv.apply_symm_apply, hTT]
  refine ⟨(p : H →L[ℂ] H), p.2, fun h0 => ?_, ?_, ?_, fun a => congrArg Subtype.val (hpa a)⟩
  · have h1 : T = 0 := by
      rw [← e.apply_symm_apply T, ← hp, show p = 0 from Subtype.ext h0, map_zero]
    have h2 := congrArg (fun S : K →L[ℂ] K => S k) h1
    simp [hT, inner_self_eq_norm_sq_to_K, hk] at h2
    simp [h2] at hk
  · have hTs : star T = T := by
      rw [hT, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
    exact congrArg Subtype.val (show star p = p by rw [hp, ← map_star, hTs])
  · have h1 := congrArg Subtype.val (hpa 1)
    simpa [inner_self_eq_norm_sq_to_K, hk] using h1

omit [CompleteSpace K] in
/-- In an irreducible representation, nonzero operators that commute with the algebras of two
complementary regions have a nonzero product. -/
theorem mul_ne_zero_of_commute (hπ : π.IsIrreducibleRep) {p q : H →L[ℂ] H} (hp0 : p ≠ 0)
    (hq0 : q ≠ 0) (hpb : ∀ b ∈ hι.regionAlgebra Γᶜ, Commute p (π b))
    (hqa : ∀ a ∈ hι.regionAlgebra Γ, Commute q (π a)) : p * q ≠ 0 := fun hpq0 => by
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hq0
  let f : A →ₗ[ℂ] H →L[ℂ] H :=
    (LinearMap.mulRight ℂ q).comp ((LinearMap.mulLeft ℂ p).comp π.toAlgHom.toLinearMap)
  have hf : ∀ x, p * π x * q = 0 := fun x => by
    refine hι.mem_of_forall_mul_mem (Γ := Γ) (S := LinearMap.ker f) ?_ (fun a ha b hb => ?_) x
    · exact isClosed_eq (((continuous_const.mul (AddMonoidHomClass.continuous_of_bound π 1
        fun a => by simpa using NonUnitalStarAlgHom.norm_apply_le π a)).mul continuous_const))
        continuous_const
    · show p * π (a * b) * q = 0
      rw [(hι.commute_of_mem_regionAlgebra disjoint_compl_right ha hb).eq, map_mul, ← mul_assoc,
        (hpb b hb).eq, mul_assoc (π b * p), ← (hqa a ha).eq, ← mul_assoc, mul_assoc (π b) p,
        hpq0, mul_zero, zero_mul]
  refine hp0 (ContinuousLinearMap.ext fun z => ?_)
  induction z using (hπ.denseRange_apply hy).induction_on with
  | hp => exact isClosed_eq p.continuous continuous_const
  | ih x => exact congrArg (fun T : H →L[ℂ] H => T y) (hf x)

variable {K' : Type u} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {ρ' : hι.regionAlgebra Γᶜ →⋆ₐ[ℂ] (K' →L[ℂ] K')}

/-- An irreducible representation of the whole algebra has, for unit vectors of irreducible
representations of the two regions quasi-equivalent to its restrictions, a unit vector with the
product functional. -/
theorem exists_vector_inner_eq_mul (hπ : π.IsIrreducibleRep) (hρ : ρ.IsIrreducibleRep)
    (he : ρ.IsQuasiEquivalent (π.comp (hι.regionAlgebra Γ).subtype))
    (hρ' : ρ'.IsIrreducibleRep)
    (he' : ρ'.IsQuasiEquivalent (π.comp (hι.regionAlgebra Γᶜ).subtype))
    {k : K} (hk : ‖k‖ = 1) {k' : K'} (hk' : ‖k'‖ = 1) :
    ∃ v : H, ‖v‖ = 1 ∧ ∀ (a : hι.regionAlgebra Γ) (b : hι.regionAlgebra Γᶜ),
      ⟪v, π ((a : A) * b) v⟫_ℂ = ⟪k, ρ a k⟫_ℂ * ⟪k', ρ' b k'⟫_ℂ := by
  obtain ⟨p, hpM, hp0, hps, hpp, hpa⟩ := exists_projection_of_vector hρ he hk
  obtain ⟨q, hqM, hq0, hqs, hqq, hqb⟩ := exists_projection_of_vector hρ' he' hk'
  have hpb : ∀ b ∈ hι.regionAlgebra Γᶜ, Commute p (π b) := fun b hb =>
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hpM fun a =>
      (hι.commute_of_mem_regionAlgebra disjoint_compl_right a.2 hb).map π
  have hqa : ∀ a ∈ hι.regionAlgebra Γ, Commute q (π a) := fun a ha =>
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hqM fun b =>
      (hι.commute_of_mem_regionAlgebra disjoint_compl_left b.2 ha).map π
  have hpq : Commute p q :=
    StarAlgHom.commute_of_mem_generatedVonNeumannAlgebra hpM fun a => (hqa a a.2).symm
  obtain ⟨y, hy⟩ : ∃ y, p (q y) ≠ 0 :=
    DFunLike.ne_iff.1 (mul_ne_zero_of_commute hπ hp0 hq0 hpb hqa)
  set z := p (q y) with hz
  have hsa : ∀ {T : H →L[ℂ] H}, IsSelfAdjoint T → ∀ s t, ⟪T s, t⟫_ℂ = ⟪s, T t⟫_ℂ :=
    fun hT s t => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) s t
  refine ⟨((‖z‖⁻¹ : ℝ) : ℂ) • z, by simp [norm_smul, norm_ne_zero_iff.2 hy], fun a b => ?_⟩
  set v := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.2 hy]
  have hpv : p v = v := by
    simp only [v, map_smul, hz, ← mul_apply_eq_comp, ← mul_assoc, hpp]
  have hqv : q v = v := by
    simp only [v, map_smul, hz, ← mul_apply_eq_comp, ← mul_assoc, hpq.eq.symm]
    rw [mul_assoc, hqq]
  calc ⟪v, π ((a : A) * b) v⟫_ℂ = ⟪p v, π a (π b (p v))⟫_ℂ := by rw [hpv, map_mul]; rfl
    _ = ⟪v, (p * π a * p) (π b v)⟫_ℂ := by
      rw [hsa hps, ← mul_apply_eq_comp (π b) p, ← (hpb b b.2).eq]
      rfl
    _ = ⟪k, ρ a k⟫_ℂ * ⟪p v, π b v⟫_ℂ := by
      rw [hpa, smul_apply, inner_smul_right, hsa hps]
    _ = ⟪k, ρ a k⟫_ℂ * ⟪q v, π b (q v)⟫_ℂ := by rw [hpv, hqv]
    _ = ⟪k, ρ a k⟫_ℂ * ⟪v, (q * π b * q) v⟫_ℂ := by rw [hsa hqs]; rfl
    _ = ⟪k, ρ a k⟫_ℂ * ⟪k', ρ' b k'⟫_ℂ := by
      rw [hqb, smul_apply, inner_smul_right, hqv, inner_self_eq_norm_sq_to_K, hv]
      simp

/-- Two irreducible representations whose restrictions to the two regions are quasi-equivalent to
irreducible representations with common vector functionals are quasi-equivalent. -/
theorem isQuasiEquivalent_of_regions (hπ : π.IsIrreducibleRep) (hρ : ρ.IsIrreducibleRep)
    (he : ρ.IsQuasiEquivalent (π.comp (hι.regionAlgebra Γ).subtype))
    (hρ' : ρ'.IsIrreducibleRep)
    (he' : ρ'.IsQuasiEquivalent (π.comp (hι.regionAlgebra Γᶜ).subtype))
    {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {σ : A →⋆ₐ[ℂ] (L →L[ℂ] L)} (hσ : σ.IsIrreducibleRep)
    {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    {τ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (M →L[ℂ] M)} (hτ : τ.IsIrreducibleRep)
    (heτ : τ.IsQuasiEquivalent (σ.comp (hι.regionAlgebra Γ).subtype))
    {M' : Type u} [NormedAddCommGroup M'] [InnerProductSpace ℂ M'] [CompleteSpace M']
    {τ' : hι.regionAlgebra Γᶜ →⋆ₐ[ℂ] (M' →L[ℂ] M')} (hτ' : τ'.IsIrreducibleRep)
    (heτ' : τ'.IsQuasiEquivalent (σ.comp (hι.regionAlgebra Γᶜ).subtype))
    {k : K} {m : M} (hk : k ≠ 0) (hkm : ∀ a, ⟪k, ρ a k⟫_ℂ = ⟪m, τ a m⟫_ℂ)
    {k' : K'} {m' : M'} (hk' : k' ≠ 0) (hkm' : ∀ b, ⟪k', ρ' b k'⟫_ℂ = ⟪m', τ' b m'⟫_ℂ) :
    π.IsQuasiEquivalent σ := by
  have hnorm : ∀ {X Y : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] (x : X) (y : Y),
      ⟪x, x⟫_ℂ = ⟪y, y⟫_ℂ → ‖x‖ = ‖y‖ := fun x y h => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, h]
  have h1 : ‖k‖ = ‖m‖ := hnorm k m (by simpa using hkm 1)
  have h1' : ‖k'‖ = ‖m'‖ := hnorm k' m' (by simpa using hkm' 1)
  obtain ⟨v, hv, hvab⟩ := exists_vector_inner_eq_mul hπ hρ he hρ' he'
    (k := ((‖k‖⁻¹ : ℝ) : ℂ) • k) (by simp [norm_smul, norm_ne_zero_iff.2 hk])
    (k' := ((‖k'‖⁻¹ : ℝ) : ℂ) • k') (by simp [norm_smul, norm_ne_zero_iff.2 hk'])
  obtain ⟨w, -, hwab⟩ := exists_vector_inner_eq_mul hσ hτ heτ hτ' heτ'
    (k := ((‖k‖⁻¹ : ℝ) : ℂ) • m) (by simp [norm_smul, ← h1, norm_ne_zero_iff.2 hk])
    (k' := ((‖k'‖⁻¹ : ℝ) : ℂ) • m') (by simp [norm_smul, ← h1', norm_ne_zero_iff.2 hk'])
  refine hπ.isQuasiEquivalent_of_inner_eq hσ (x := v) (y := w)
    (fun h0 => by simp [h0] at hv) fun x => ?_
  have hc : ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (f : A →⋆ₐ[ℂ] (X →L[ℂ] X)) (z : X), Continuous fun x => ⟪z, f x z⟫_ℂ := fun f z =>
    continuous_const.inner ((ContinuousLinearMap.apply ℂ _ z).continuous.comp
      (AddMonoidHomClass.continuous_of_bound f 1 fun a => by
        simpa using NonUnitalStarAlgHom.norm_apply_le f a))
  let S : Submodule ℂ A :=
    { carrier := {x | ⟪v, π x v⟫_ℂ = ⟪w, σ x w⟫_ℂ}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp [inner_add_right, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        simp [inner_smul_right, ha] }
  exact hι.mem_of_forall_mul_mem (Γ := Γ) (S := S) (isClosed_eq (hc π v) (hc σ w))
    (fun a ha b hb => by
      show ⟪v, π (a * b) v⟫_ℂ = ⟪w, σ (a * b) w⟫_ℂ
      rw [hvab ⟨a, ha⟩ ⟨b, hb⟩, hwab ⟨a, ha⟩ ⟨b, hb⟩]
      simp [inner_smul_left, inner_smul_right, hkm, hkm']) x

end Quantum.Lattice.IsQuasiLocalAlgebra
