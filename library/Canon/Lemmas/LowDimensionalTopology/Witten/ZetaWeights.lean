/-
Witten's zeta function of a simply connected compact form as a sum over tuples of dominant weights.
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.HighestIntertwiner
import Canon.Lemmas.LowDimensionalTopology.Witten.WeylDimension
import Canon.Lemmas.KTheory.FHT.WeightTrace
import Canon.Lemmas.RootSystem.RootRho
import Canon.Lemmas.WittenVolume.WittenZetaSum

/-!
# Witten's zeta function in weights

The irreducible representations of a simply connected compact group of unitary matrices with a
decomposition into simple factors correspond to the tuples of dominant weights, with the degrees
of Weyl's dimension formula.  So Witten's zeta function is the sum over these tuples of the
products of the powers of the dimensions.

## Main results

* `LowDimensionalTopology.Witten.exists_isIrrepSystem_tuple`: the system of irreducible representations.
* `LowDimensionalTopology.Witten.wittenZeta_eq_tsum_weights`: the series.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup WittenVolume
open KTheory KTheory.ConjugationTwisting Verlinde.AlcoveComplex
open scoped Matrix Matrix.Norms.L2Operator ENNReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LowDimensionalTopology.Witten

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {K : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace K] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support}

/-- **The irreducible representations are indexed by the tuples of dominant weights**: the trace
of that of `x` on the torus is the character of the tuple, and its degree is the product of the
sums of the coefficients of the Weyl characters. -/
theorem exists_isIrrepSystem_tuple [DecidableEq J]
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) :
    ∃ (d : ((Σ j, I j) → ℕ) → ℕ) (π : ∀ x, K →* Matrix (Fin (d x)) (Fin (d x)) ℂ),
      IsIrrepSystem π ∧ (∀ x, (d x : ℤ) =
        ∏ j, ((C j).weylCharacter fun i => (x ⟨j, i⟩ : ℤ)).coeff.sum fun _ a => a) ∧
      ∀ x (g : K) (y : (Σ j, I j) → ℝ), toMatrix K g = NormedSpace.exp (∑ p, y p •
          ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e p : H.root) : H))) →
        (π x g).trace = AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y)
          (tupleCharacter C fun j i => (x ⟨j, i⟩ : ℤ)) := by
  classical
  let ι : K →* Matrix n n ℂ := (Matrix.unitaryGroup n ℂ).subtype.comp K.subtype
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hinj : Function.Injective ι := Subtype.val_injective.comp Subtype.val_injective
  have hu : ∀ g, ι g ∈ Matrix.unitaryGroup n ℂ := fun g => g.1.2
  have hmr : MonoidHom.mrange ι = matrixSubmonoid K := by
    ext a
    exact ⟨fun ⟨g, hg⟩ => hg ▸ Submonoid.mem_map.2 ⟨g.1, g.2, rfl⟩,
      fun ha => (Submonoid.mem_map.1 ha).elim fun g hg => ⟨⟨g, hg.1⟩, hg.2⟩⟩
  have hsubX : ∀ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι), ∃ u, φ u = X := fun X hX => by
    rw [hmr] at hX
    exact (hG.range_eq ▸ Submodule.subset_span hX : X ∈ LinearMap.range φ)
  let f : K →* matrixSubmonoid K :=
    ι.codRestrict _ fun g => Submonoid.mem_map.2 ⟨g, g.2, rfl⟩
  have hf : Continuous f := hι.subtype_mk _
  have hfs : Function.Surjective f := fun a => by
    obtain ⟨g, hg, hga⟩ := Submonoid.mem_map.1 a.2
    exact ⟨⟨g, hg⟩, Subtype.ext hga⟩
  have : PreconnectedSpace K := by
    have := hG.simplyConnectedSpace
    let h₀ : K ≃ₜ matrixSubmonoid K := hf.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f ⟨fun a c hac => hinj
        (congrArg (fun z : matrixSubmonoid K => z.1) hac),
        hfs⟩)
    exact h₀.symm.surjective.denseRange.preconnectedSpace h₀.symm.continuous
  obtain ⟨K₀, hK₀, hspan⟩ := hG.exists_realForm
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  let X : ((Σ j, I j) → ℕ) → ∀ j, I j → ℤ := fun x j i => (x ⟨j, i⟩ : ℤ)
  let lam : ((Σ j, I j) → ℕ) → Dual ℂ H := fun x => ω fun p => (x p : ℤ)
  have hlam : ∀ x p, lam x ((rootSystem H).coroot (e p : H.root)) = (X x p.1 p.2 : ℂ) :=
    fun x p => hω _ p
  have hX : ∀ x j i, 0 ≤ X x j i := fun x j i => Int.natCast_nonneg _
  have hdom : ∀ x, IsDominantWeight H b (lam x) := fun x =>
    IsAdaptedDecomposition.isDominantWeight (hlam x) (hX x)
  choose d ρ₀ hd hρ₀ hirr₀ v₀ hv₀ hpos₀ hwt₀ using fun x =>
    exists_irreducible_highest_matrix H (hdom x)
  choose V hV using fun x =>
    hG.exists_isHighestWeightRepresentation (hd x) (ρ₀ x) (hρ₀ x) (hirr₀ x) (hv₀ x) (hpos₀ x)
      (hwt₀ x)
  choose ρ hexp hmod using fun x => (hV x).exists_highest
  choose hρ v hv hpos hwt using fun x => (hmod x).exists_matrix
  have hirr : ∀ x, ∀ W : Submodule ℂ (Fin (d x) → ℂ),
      (∀ u, ∀ w ∈ W, (ρ x u).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ :=
    fun x W hW => (hmod x).eq_bot_or_eq_top hW
  let π : ∀ x, K →* Matrix (Fin (d x)) (Fin (d x)) ℂ := fun x => (V x).comp f
  have hπexp : ∀ x u, φ u ∈ Gauge.lieAlgebra (matrixSubmonoid K) → ∀ (t : ℝ) (g : K),
      ι g = NormedSpace.exp (t • φ u) → π x g = NormedSpace.exp (t • ρ x u) :=
    fun x u hx t g hg => by
      rw [← hexp x u hx t]
      exact congrArg (V x) (Subtype.ext hg)
  refine ⟨d, π, ⟨fun x => ⟨hd x, (hV x).continuous.comp hf, fun W hW => ?_⟩, fun x y hxy => ?_,
    fun k σ hσ => ?_⟩, fun x => ?_, fun x g y hg => h.trace_eq_lift_tupleCharacter (hX x)
      (fun j i => hlam x ⟨j, i⟩) (V := π x) (fun g' u hu => congrArg (V x) (Subtype.ext hu))
      (hV x) hg⟩
  · refine (hV x).irreducible W fun a w hw => ?_
    obtain ⟨g, rfl⟩ := hfs a
    exact hW g w hw
  · obtain ⟨M, hM, hMb⟩ := hxy
    let R : Matrix (Fin (d x)) (Fin (d x)) ℂ →ₗ[ℂ] Matrix (Fin (d x)) (Fin (d y)) ℂ :=
      { toFun := fun A => A * M
        map_add' := fun A B => Matrix.add_mul A B M
        map_smul' := fun c A => Matrix.smul_mul c A M }
    let S : Matrix (Fin (d y)) (Fin (d y)) ℂ →ₗ[ℂ] Matrix (Fin (d x)) (Fin (d y)) ℂ :=
      { toFun := fun A => M * A
        map_add' := fun A B => Matrix.mul_add M A B
        map_smul' := fun c A => Matrix.mul_smul M c A }
    have hu' : R ∘ₗ ρ x = S ∘ₗ ρ y := LinearMap.ext_on hspan fun u hu => by
      have hx := (hK₀ u).1 hu
      have hg : ∀ t : ℝ, ∃ g : K, ι g = NormedSpace.exp (t • φ u) := fun t => by
        obtain ⟨g, hg⟩ := hfs ⟨_, hx t⟩
        exact ⟨g, congrArg Subtype.val hg⟩
      refine ((LinearMap.toContinuousLinearMap (R.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) (JonesRep.hasDerivAt_exp_smul_zero (ρ x u))).unique
        (((LinearMap.toContinuousLinearMap (S.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) (JonesRep.hasDerivAt_exp_smul_zero (ρ y u))).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => ?_))
      obtain ⟨g, hg'⟩ := hg t
      show NormedSpace.exp (t • ρ x u) * M = M * NormedSpace.exp (t • ρ y u)
      rw [← hπexp x u hx t g hg', ← hπexp y u hx t g hg', hM]
    have hint : ∀ u w, (ρ x u).mulVec (M.mulVec w) = M.mulVec ((ρ y u).mulVec w) := fun u w => by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      exact congrArg (Matrix.mulVec · w) (LinearMap.congr_fun hu' u)
    have hlam' : lam x = lam y := highest_weight_eq (hdom x) (hdom y) (hρ x) (hirr x) (hv x)
      (hpos x) (hwt x) (fun h0 => hv y (hMb.1 (h0.trans (Matrix.mulVec_zero M).symm)))
      (fun α hα u hu => by rw [hint, hpos y α hα u hu, Matrix.mulVec_zero])
      (fun u => by rw [hint, hwt y, Matrix.mulVec_smul])
    exact funext fun p => Int.natCast_inj.1 (congrFun (weightHom_injective hω hlam') p)
  · obtain ⟨Φ, hΦ, hΦbr⟩ := exists_differential hι hinj hu hσ.continuous
    have hmem : ∀ u, φ u ∈ Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ι)) := fun u => by
      rw [hmr, ← hG.range_eq]
      exact ⟨u, rfl⟩
    have hσirr : ∀ W : Submodule ℂ (Fin k → ℂ),
        (∀ u, ∀ w ∈ W, (Φ (φ u)).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤ := fun W hW =>
      hσ.irreducible W fun g => forall_of_forall_exp hι (P := fun g => ∀ w ∈ W, σ g *ᵥ w ∈ W)
        (fun w hw => by simpa) (fun a c ha hc w hw => by
          rw [map_mul, ← Matrix.mulVec_mulVec]
          exact ha _ (hc w hw))
        (fun a Y hY ha w hw => by
          obtain ⟨u, rfl⟩ := hsubX Y hY
          rw [hΦ _ hY a ha]
          exact exp_mulVec_mem (fun w hw => hW u w hw) hw) g
    obtain ⟨m, -, hm⟩ := exists_highest_linearEquiv b hσ.pos (Φ ∘ₗ φ)
      (fun u w => by simp only [LinearMap.comp_apply, hG.map_lie, hΦbr _ (hmem u) _ (hmem w)])
      hσirr
    let x : (Σ j, I j) → ℕ := fun p => m (e p)
    obtain ⟨E, hE⟩ := hm (lam x) fun α => by
      obtain ⟨p, rfl⟩ := e.surjective α
      rw [← rootSystem_coroot_apply, hlam x p]
      simp [X, x]
    obtain ⟨M, hM, hMb⟩ := exists_intertwiner_of_highest (hρ x) (hirr x) (hv x) (hpos x) (hwt x) hE
    refine ⟨x, M, fun g => forall_of_forall_exp hι (P := fun g => π x g * M = M * σ g) (by simp)
      (fun a c ha hc => ?_) (fun a Y hY ha => ?_) g, hMb⟩
    · rw [map_mul, map_mul, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
    · obtain ⟨u, rfl⟩ := hsubX Y hY
      rw [hΦ _ hY a ha, hπexp x u (hmr ▸ hY) 1 a (by rw [one_smul, ha]), one_smul]
      exact WittenVolume.exp_mul_eq_mul_exp (hM u)
  · have h0 := h.trace_exp_eq_prod (hlam x) (hX x) (hρ x) (hirr x) (hv x) (hpos x) (hwt x)
      (fun _ => (0 : ℂ))
    simp only [zero_smul, Finset.sum_const_zero, ZeroMemClass.coe_zero, map_zero,
      NormedSpace.exp_zero, Matrix.trace_one, Fintype.card_fin, mul_zero, Complex.exp_zero,
      mul_one] at h0
    have h1 : ((d x : ℤ) : ℂ) =
        ((∏ j, ((C j).weylCharacter (X x j)).coeff.sum fun _ a => a : ℤ) : ℂ) := by
      rw [Int.cast_natCast, h0, Int.cast_prod]
      simp [Finsupp.sum]
    exact Int.cast_injective h1

/-- **Witten's zeta function in weights**: for a group isomorphic to a simply connected compact
form with a decomposition into simple factors it is the sum over the tuples of dominant weights
of the products of the powers of Weyl's dimensions. -/
theorem wittenZeta_eq_tsum_weights {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (eK : G ≃ₜ* K) (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) (m : ℕ) :
    Representation.wittenZeta G m = ∑' x : (Σ j, I j) → ℕ, (ENNReal.ofReal (∏ j,
      (∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          ((C j).form β ((fun i => (x ⟨j, i⟩ : ℤ)) + (C j).rho) : ℝ)) /
        ∏ β ∈ (h.isFiniteType j).finite_positiveRoots.toFinset,
          ((C j).form β (C j).rho : ℝ)))⁻¹ ^ m := by
  classical
  obtain ⟨d, π, hπ, hd, -⟩ := exists_isIrrepSystem_tuple hG h
  have hto : ∀ g, eK.toMulEquiv.toMonoidHom (eK.symm g) = g := eK.apply_symm_apply
  have hinv : ∀ g, eK.symm.toMulEquiv.toMonoidHom (eK g) = g := eK.symm_apply_apply
  have hsys : IsIrrepSystem fun x => (π x).comp eK.toMulEquiv.toMonoidHom := by
    refine ⟨fun x => ⟨(hπ.irrep x).pos, (hπ.irrep x).continuous.comp eK.continuous,
      fun W hW => (hπ.irrep x).irreducible W fun g w hw => ?_⟩, fun x y hxy => ?_,
      fun k σ hσ => ?_⟩
    · have hw' := hW (eK.symm g) w hw
      rwa [MonoidHom.comp_apply, hto] at hw'
    · obtain ⟨M, hM, hMb⟩ := hxy
      exact hπ.eq_of_areEquivalent x y ⟨M, fun g => by
        have hg := hM (eK.symm g)
        rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, hto] at hg, hMb⟩
    · obtain ⟨x, M, hM, hMb⟩ := hπ.exists_areEquivalent k
        (σ.comp eK.symm.toMulEquiv.toMonoidHom)
        ⟨hσ.pos, hσ.continuous.comp eK.symm.continuous, fun W hW =>
          hσ.irreducible W fun g w hw => by
            have hw' := hW (eK g) w hw
            rwa [MonoidHom.comp_apply, hinv] at hw'⟩
      exact ⟨x, M, fun g => by
        have hg := hM (eK g)
        rwa [MonoidHom.comp_apply, hinv] at hg, hMb⟩
  rw [hsys.wittenZeta_eq_tsum]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.ofReal_natCast]
  congr 3
  have h1 := congrArg (Int.cast (R := ℝ)) (hd x)
  rw [Int.cast_natCast] at h1
  rw [h1, Int.cast_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eq_div_iff, ← sum_coeff_weylCharacter_mul_prod_form (h.isFiniteType j)]
  · simp [Finsupp.sum]
  · exact Finset.prod_ne_zero_iff.2 fun β hβ =>
      Int.cast_ne_zero.2 ((h.isFiniteType j).form_rho_ne_zero ((Set.Finite.mem_toFinset _).1 hβ).1)

end LowDimensionalTopology.Witten

end
