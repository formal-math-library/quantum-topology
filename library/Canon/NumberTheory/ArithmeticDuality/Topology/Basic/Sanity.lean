import Canon.NumberTheory.ArithmeticDuality.Topology.Basic
import Mathlib.Algebra.Colimit.Module
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Category.CompHaus.Basic

open Polynomial Topology WithConv

universe u

namespace TopologyBasicSanity

/-- The two-point type with the indiscrete topology (quasi-compact, not Hausdorff). -/
def IndiscreteBool : Type := Bool

/-- The indiscrete topology on `IndiscreteBool`. -/
instance : TopologicalSpace IndiscreteBool := ⊤

/-- `IndiscreteBool` is finite. -/
instance : Finite IndiscreteBool := inferInstanceAs (Finite Bool)

/-- The two-point indiscrete space is quasi-compact but not compact in Bourbaki's sense.
Catalogue: nt-def-compact-topological-spaces-are-separated-bourbaki-convention. -/
theorem not_bourbakiCompactSpace_indiscreteBool : ¬ BourbakiCompactSpace IndiscreteBool := by
  intro h
  have := h.toT2Space
  obtain ⟨u, v, -, hv, hu, hvf, huv⟩ :=
    t2_separation (X := IndiscreteBool) (x := (true : Bool)) (y := (false : Bool))
      (by intro h; cases h)
  have hv' : v = Set.univ :=
    ((TopologicalSpace.isOpen_top_iff v).1 hv).resolve_left fun he => by subst he; exact hvf
  exact Set.disjoint_left.1 huv hu (hv' ▸ Set.mem_univ _)

/-- The real line is Hausdorff but not compact in Bourbaki's sense.
Catalogue: nt-def-compact-topological-spaces-are-separated-bourbaki-convention. -/
theorem not_bourbakiCompactSpace_real : ¬ BourbakiCompactSpace ℝ := fun h =>
  noncompact_univ ℝ (@isCompact_univ ℝ _ h.toCompactSpace)

/-- The empty space is compact in Bourbaki's sense.
Catalogue: nt-def-compact-topological-spaces-are-separated-bourbaki-convention. -/
theorem bourbakiCompactSpace_empty : BourbakiCompactSpace Empty := inferInstance

/-- Instance: the `p`-adic integers `ℤ_p`, quasi-compact and Hausdorff, are compact in Bourbaki's
sense (the ring of integers of a local field, as in Milne's duality theorems).
Catalogue: nt-def-compact-topological-spaces-are-separated-bourbaki-convention. -/
theorem bourbakiCompactSpace_padicInt (p : ℕ) [Fact p.Prime] : BourbakiCompactSpace ℤ_[p] :=
  inferInstance

/-- `M^G = ker(σ - 1)` is the set of points of `M` fixed by `σ`.
Catalogue: nt-not-notation-m-g-m-g-for-a-topological-module. -/
theorem coe_invariantsOf_eq_fixedBy {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (σ : G) :
    (DistribMulAction.invariantsOf M σ : Set M) = MulAction.fixedBy M σ := by
  ext x
  simp only [DistribMulAction.invariantsOf, DistribMulAction.subOne, SetLike.mem_coe,
    AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, DistribSMul.toAddMonoidHom_apply,
    AddMonoidHom.id_apply, sub_eq_zero, MulAction.mem_fixedBy]

/-- For `σ = -1` acting on `ℤ`, `M^G = 0`.
Catalogue: nt-not-notation-m-g-m-g-for-a-topological-module. -/
theorem invariantsOf_neg_one_int : DistribMulAction.invariantsOf ℤ (-1 : ℤˣ) = ⊥ := by
  ext x
  simp only [DistribMulAction.invariantsOf, DistribMulAction.subOne, AddMonoidHom.mem_ker,
    AddMonoidHom.sub_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.id_apply,
    Units.smul_def, Units.val_neg, Units.val_one, smul_eq_mul, AddSubgroup.mem_bot]
  omega

/-- For `σ = -1` acting on `ℤ`, `M_G = ℤ/2ℤ` has two elements.
Catalogue: nt-not-notation-m-g-m-g-for-a-topological-module. -/
theorem natCard_coinvariantsOf_neg_one_int :
    Nat.card (DistribMulAction.coinvariantsOf ℤ (-1 : ℤˣ)) = 2 := by
  have h : (DistribMulAction.subOne ℤ (-1 : ℤˣ)).range = AddSubgroup.zmultiples ((2 : ℕ) : ℤ) := by
    ext x
    simp only [DistribMulAction.subOne, AddMonoidHom.mem_range, AddMonoidHom.sub_apply,
      DistribSMul.toAddMonoidHom_apply, AddMonoidHom.id_apply, Units.smul_def, Units.val_neg,
      Units.val_one, smul_eq_mul, Int.mem_zmultiples_iff, Nat.cast_ofNat]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨-y, by ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by ring⟩
  rw [DistribMulAction.coinvariantsOf, h]
  exact (Nat.card_congr (Int.quotientZMultiplesNatEquivZMod 2).toEquiv).trans (Nat.card_zmod 2)

/-- Degenerate case `σ = 1`: `σ - 1 = 0`, so `M^G = M`.
Catalogue: nt-not-notation-m-g-m-g-for-a-topological-module. -/
theorem subOne_one_and_invariantsOf_one {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] :
    DistribMulAction.subOne M (1 : G) = 0 ∧ DistribMulAction.invariantsOf M (1 : G) = ⊤ := by
  have h : DistribMulAction.subOne M (1 : G) = 0 := by
    ext x
    simp only [DistribMulAction.subOne, AddMonoidHom.sub_apply, DistribSMul.toAddMonoidHom_apply,
      AddMonoidHom.id_apply, one_smul, sub_self, AddMonoidHom.zero_apply]
  refine ⟨h, ?_⟩
  rw [DistribMulAction.invariantsOf, h]
  exact AddMonoidHom.ker_zero

/-- The projection `ℤ × ℤ → ℤ` (infinite kernel) is not a quasi-isomorphism.
Catalogue: nt-def-quasi-isomorphism-of-l-modules-and-its-invariant-z-f. -/
theorem not_isQuasiIso_fst : ¬ (LinearMap.fst ℤ ℤ ℤ).IsQuasiIso := by
  rintro ⟨hker, -⟩
  have : Infinite (LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)) :=
    Infinite.of_injective
      (fun n : ℤ => (⟨(0, n), by simp only [LinearMap.mem_ker, LinearMap.fst_apply]⟩ :
        LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)))
      fun a b hab => by simpa only using congrArg (fun x => x.1.2) hab
  exact not_finite (LinearMap.ker (LinearMap.fst ℤ ℤ ℤ))

/-- The inclusion `ℤ → ℤ × ℤ` (infinite cokernel) is not a quasi-isomorphism.
Catalogue: nt-def-quasi-isomorphism-of-l-modules-and-its-invariant-z-f. -/
theorem not_isQuasiIso_inl : ¬ (LinearMap.inl ℤ ℤ ℤ).IsQuasiIso := by
  rintro ⟨-, hcok⟩
  have : Infinite ((ℤ × ℤ) ⧸ LinearMap.range (LinearMap.inl ℤ ℤ ℤ)) := by
    refine Infinite.of_injective (fun n : ℤ => Submodule.Quotient.mk (0, n)) fun a b hab => ?_
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 ((Submodule.Quotient.eq _).1 hab)
    have := congrArg Prod.snd hy
    simp only [LinearMap.inl_apply, Prod.snd_sub] at this
    omega
  exact not_finite ((ℤ × ℤ) ⧸ LinearMap.range (LinearMap.inl ℤ ℤ ℤ))

/-- Tate's Lemma 1 in rank one: multiplication by `p` on `ℤ_p` has `z = |p|_p⁻¹ = p`.
Catalogue: nt-def-quasi-isomorphism-of-l-modules-and-its-invariant-z-f. -/
theorem quasiIsoIndex_mul_p (p : ℕ) [Fact p.Prime] :
    (LinearMap.toSpanSingleton ℤ_[p] ℤ_[p] (p : ℤ_[p])).quasiIsoIndex = p := by
  have hr : LinearMap.range (LinearMap.toSpanSingleton ℤ_[p] ℤ_[p] (p : ℤ_[p])) =
      IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [LinearMap.range_toSpanSingleton, PadicInt.maximalIdeal_eq_span_p]
  have hk : LinearMap.ker (LinearMap.toSpanSingleton ℤ_[p] ℤ_[p] (p : ℤ_[p])) = ⊥ :=
    LinearMap.ker_toSpanSingleton ℤ_[p] (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hc : Nat.card (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) = p :=
    (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod p)
  rw [LinearMap.quasiIsoIndex, hr, hk, hc, Nat.card_unique]
  simp only [Nat.cast_one, div_one]

/-- Junk value: the projection `ℤ × ℤ → ℤ` is not a quasi-isomorphism (infinite kernel), and
`z = 0` there.
Catalogue: nt-def-quasi-isomorphism-of-l-modules-and-its-invariant-z-f. -/
theorem quasiIsoIndex_fst : (LinearMap.fst ℤ ℤ ℤ).quasiIsoIndex = 0 := by
  have : Infinite (LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)) :=
    Infinite.of_injective
      (fun n : ℤ => (⟨(0, n), LinearMap.mem_ker.2 rfl⟩ : LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)))
      fun a b hab => congrArg (fun x => x.1.2) hab
  rw [LinearMap.quasiIsoIndex,
    Nat.card_eq_zero_of_infinite (α := LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)), Nat.cast_zero,
    div_zero]

/-- Degenerate case: the identity is a quasi-isomorphism with `z(id) = 1`.
Catalogue: nt-def-quasi-isomorphism-of-l-modules-and-its-invariant-z-f. -/
theorem isQuasiIso_id_and_quasiIsoIndex_id :
    (LinearMap.id : ℤ →ₗ[ℤ] ℤ).IsQuasiIso ∧ (LinearMap.id : ℤ →ₗ[ℤ] ℤ).quasiIsoIndex = 1 := by
  have hk : LinearMap.ker (LinearMap.id : ℤ →ₗ[ℤ] ℤ) = ⊥ := LinearMap.ker_id
  have hr : LinearMap.range (LinearMap.id : ℤ →ₗ[ℤ] ℤ) = ⊤ := LinearMap.range_id
  have : Subsingleton (ℤ ⧸ LinearMap.range (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
    rw [hr]
    infer_instance
  refine ⟨⟨by rw [hk]; infer_instance, inferInstance⟩, ?_⟩
  rw [LinearMap.quasiIsoIndex, hk, Nat.card_unique, Nat.card_of_subsingleton 0]
  simp only [Nat.cast_one, div_one]

/-- For the additive group `G_a = Spec K[X]`, `G_a(R) → R`, `φ ↦ φ(X)`, induces the natural
topology: `G_a(R) = R` as topological spaces.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem naturalTopology_polynomial_eq_induced (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R] :
    AlgHom.naturalTopology K K[X] R =
      TopologicalSpace.induced (fun φ : K[X] →ₐ[K] R => φ X) inferInstance := by
  apply le_antisymm
  · let := AlgHom.naturalTopology K K[X] R
    exact continuous_iff_le_induced.1 ((continuous_apply X).comp continuous_induced_dom)
  · let : TopologicalSpace (K[X] →ₐ[K] R) :=
      TopologicalSpace.induced (fun φ : K[X] →ₐ[K] R => φ X) inferInstance
    exact continuous_iff_le_induced.1 (continuous_pi fun q =>
      ((Polynomial.continuous_aeval q).comp continuous_induced_dom).congr fun φ => by
        simp only [Function.comp_apply, Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left,
          AlgHom.coe_id, id_eq])

/-- `T` as a unit of `K[T, T⁻¹]`. -/
noncomputable def unitT (K : Type*) [CommRing K] : (LaurentPolynomial K)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

/-- `G_m(R) → Rˣ`, `φ ↦ φ(T)`. -/
noncomputable def gmPoint {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (φ : LaurentPolynomial K →ₐ[K] R) : Rˣ :=
  Units.map (φ : LaurentPolynomial K →* R) (unitT K)

/-- `T^n` in `K[T, T⁻¹]` is the `n`-th power of the unit `T`. -/
theorem val_unitT_zpow (K : Type*) [CommRing K] (n : ℤ) :
    ((unitT K ^ n : (LaurentPolynomial K)ˣ) : LaurentPolynomial K) = LaurentPolynomial.T n := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, LaurentPolynomial.T_zero]
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, LaurentPolynomial.T_add]; rfl
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, ih, sub_eq_add_neg, LaurentPolynomial.T_add]; rfl

/-- For the multiplicative group `G_m = Spec K[T, T⁻¹]`, the natural topology on
`G_m(R) = Hom_K(K[T, T⁻¹], R)` is the topology of `Rˣ` (induced by `u ↦ (u, u⁻¹)`), not the
subspace topology from `R`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem naturalTopology_laurentPolynomial_eq_induced (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [TopologicalSpace R] [IsTopologicalRing R] :
    AlgHom.naturalTopology K (LaurentPolynomial K) R =
      TopologicalSpace.induced gmPoint inferInstance := by
  apply le_antisymm
  · let := AlgHom.naturalTopology K (LaurentPolynomial K) R
    have he : Continuous fun φ : LaurentPolynomial K →ₐ[K] R => (φ : LaurentPolynomial K → R) :=
      continuous_induced_dom
    refine continuous_iff_le_induced.1 (Units.continuous_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_apply (LaurentPolynomial.T 1)).comp he
    · exact (continuous_apply (LaurentPolynomial.T (-1))).comp he
  · let : TopologicalSpace (LaurentPolynomial K →ₐ[K] R) :=
      TopologicalSpace.induced gmPoint inferInstance
    refine continuous_iff_le_induced.1 (continuous_pi fun q => ?_)
    induction q using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | C_mul_T n a =>
      have h : ∀ φ : LaurentPolynomial K →ₐ[K] R, φ (LaurentPolynomial.C a *
          LaurentPolynomial.T n) = algebraMap K R a * ((gmPoint φ ^ n : Rˣ) : R) := fun φ => by
        rw [map_mul, ← val_unitT_zpow, gmPoint, ← map_zpow, Units.coe_map,
          LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]
        rfl
      simp only [h]
      exact continuous_const.mul
        (Units.continuous_val.comp ((continuous_zpow n).comp continuous_induced_dom))

/-- Degenerate case `A = K` (the trivial group scheme `Spec K`): `G(R)` is a single point, and its
natural topology is discrete.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem subsingleton_and_naturalTopology_self (K R : Type*) [CommRing K] [CommRing R]
    [Algebra K R] [TopologicalSpace R] :
    Subsingleton (K →ₐ[K] R) ∧ AlgHom.naturalTopology K K R = ⊥ := by
  let := AlgHom.naturalTopology K K R
  exact ⟨inferInstance, DiscreteTopology.eq_bot⟩

section Cech

open CategoryTheory Simplicial

variable {K A L : Type u} [Field K] [CommRing A] [HopfAlgebra K A] [Coalgebra.IsCocomm K A]
  [Field L] [Algebra K L]

/-- `G(δ_i) : C^n(L/K, G) → C^{n+1}(L/K, G)`, post-composition with the coface `δ_i`. -/
def coface {n : ℕ} (i : Fin (n + 2)) (x : CechCochain K A L n) : CechCochain K A L (n + 1) :=
  Additive.ofMul (toConv ((AmitsurRing.map K L (Fin.succAbove i)).comp (Additive.toMul x).ofConv))

/-- Evaluation of a finite sum of morphisms of abelian groups. -/
theorem hom_sum_apply {M N : AddCommGrpCat} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N))
    (y : M) : (∑ i ∈ s, f i).hom y = ∑ i ∈ s, (f i).hom y :=
  (congrArg (fun g : M →+ N => g y) (map_sum AddCommGrpCat.homAddEquiv f s)).trans
    (AddMonoidHom.finsetSum_apply _ _ _)

/-- The Amitsur boundary is `d = Σ_i (-1)^i G(δ_i)`. -/
theorem cechBoundary_apply (n : ℕ) (x : CechCochain K A L n) :
    cechBoundary K A L n x = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • coface i x :=
  (hom_sum_apply (M := (amitsurCosimplicial K L ⋙ HopfAlgebra.additivePointsFunctor K A).obj ⦋n⦌)
    (N := (amitsurCosimplicial K L ⋙ HopfAlgebra.additivePointsFunctor K A).obj ⦋n + 1⦌) Finset.univ
    (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) •
      CosimplicialObject.δ (amitsurCosimplicial K L ⋙ HopfAlgebra.additivePointsFunctor K A) i) x).trans rfl

/-- Milne's boundary in degree `0`: `d(φ) = G(δ₀)(φ) - G(δ₁)(φ)` (in `G_m`: `u ↦ (1 ⊗ u)/(u ⊗ 1)`).
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem cechBoundary_zero_apply (x : CechCochain K A L 0) :
    cechBoundary K A L 0 x = coface 0 x - coface 1 x := by
  rw [cechBoundary_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg]

/-- The Amitsur complex is a complex: `d ∘ d = 0`, so `B^{n+1}(L/K, G) ⊆ Z^{n+1}(L/K, G)`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem cechBoundary_cechBoundary (n : ℕ) (x : CechCochain K A L n) :
    cechBoundary K A L (n + 1) (cechBoundary K A L n x) = 0 :=
  congrArg (fun f => AddCommGrpCat.Hom.hom f x)
    (AlgebraicTopology.AlternatingCofaceMapComplex.d_squared
      (amitsurCosimplicial K L ⋙ HopfAlgebra.additivePointsFunctor K A) n)

/-- `Ω^m_K L → Ω^k_K L`, the map `δ` of factors, takes the `i`-th factor to the
`δ(i)`-th. -/
theorem amitsurMap_single {m k : ℕ} (σ : Fin m → Fin k) (i : Fin m) (x : L) :
    AmitsurRing.map K L σ (AmitsurRing.single K L i x) = AmitsurRing.single K L (σ i) x := by
  change PiTensorProduct.lift _
    (PiTensorProduct.tprod K (MonoidHom.mulSingle (fun _ : Fin m => L) i x)) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_eq_single i fun j hj => ?_]
  · simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, AlgHom.toLinearMap_apply]
  · simp only [MonoidHom.mulSingle_apply, ne_eq, hj, not_false_eq_true,
      Pi.mulSingle_eq_of_ne, AlgHom.toLinearMap_apply, map_one]

section Extend

variable {L' L'' : Type u} [Field L'] [Algebra K L'] [Field L''] [Algebra K L'']

/-- The map `C^n(L/K, G) → C^n(L''/K, G)` of a composite `L → L' → L''` is the composite of the
two maps.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem cechCochainExtend_cechCochainExtend {f : L →ₐ[K] L'} {g : L' →ₐ[K] L''}
    {k : L →ₐ[K] L''} (hk : ∀ x, k x = g (f x)) (n : ℕ) (z : CechCochain K A L n) :
    cechCochainExtend K A g n (cechCochainExtend K A f n z) = cechCochainExtend K A k n z := by
  have h : (AmitsurRing.extend K g (n + 1)).comp (AmitsurRing.extend K f (n + 1)) =
      AmitsurRing.extend K k (n + 1) :=
    PiTensorProduct.algHom_ext fun i => AlgHom.ext fun x => by
      change AmitsurRing.extend K g _ (AmitsurRing.extend K f _ (AmitsurRing.single K L i x)) =
        AmitsurRing.extend K k _ (AmitsurRing.single K L i x)
      rw [AmitsurRing.extend_single, AmitsurRing.extend_single, AmitsurRing.extend_single, hk]
  exact congrArg (fun e => Additive.ofMul (toConv (e.comp (Additive.toMul z).ofConv))) h

/-- The map `C^n(L/K, G) → C^n(L'/K, G)` commutes with the boundary.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem cechBoundary_cechCochainExtend (f : L →ₐ[K] L') (n : ℕ) (z : CechCochain K A L n) :
    cechBoundary K A L' n (cechCochainExtend K A f n z) =
      cechCochainExtend K A f (n + 1) (cechBoundary K A L n z) := by
  rw [cechBoundary_apply, cechBoundary_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  refine congrArg (_ • ·) ?_
  have h : (AmitsurRing.map K L' (Fin.succAbove i)).comp (AmitsurRing.extend K f (n + 1)) =
      (AmitsurRing.extend K f (n + 2)).comp (AmitsurRing.map K L (Fin.succAbove i)) :=
    PiTensorProduct.algHom_ext fun j => AlgHom.ext fun x => by
      change AmitsurRing.map K L' _ (AmitsurRing.extend K f _ (AmitsurRing.single K L j x)) =
        AmitsurRing.extend K f _ (AmitsurRing.map K L _ (AmitsurRing.single K L j x))
      rw [AmitsurRing.extend_single, amitsurMap_single, amitsurMap_single,
        AmitsurRing.extend_single]
  exact congrArg (fun g => Additive.ofMul (toConv (g.comp (Additive.toMul z).ofConv))) h

/-- Cocycles go to cocycles. -/
theorem cechCochainExtend_mem_cocycles (f : L →ₐ[K] L') {r : ℕ} {z : CechCochain K A L r}
    (hz : z ∈ cechCocycles K A L r) : cechCochainExtend K A f r z ∈ cechCocycles K A L' r := by
  change cechBoundary K A L' r _ = 0
  rw [cechBoundary_cechCochainExtend, show cechBoundary K A L r z = 0 from hz, map_zero]

/-- Coboundaries go to coboundaries. -/
theorem cechCochainExtend_mem_coboundaries (f : L →ₐ[K] L') {r : ℕ} {z : CechCochain K A L r}
    (hz : z ∈ cechCoboundaries K A L r) :
    cechCochainExtend K A f r z ∈ cechCoboundaries K A L' r := by
  cases r with
  | zero =>
    obtain rfl : z = 0 := AddSubgroup.mem_bot.1 hz
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  | succ r =>
    obtain ⟨y, rfl⟩ := hz
    exact ⟨cechCochainExtend K A f r y, cechBoundary_cechCochainExtend f r y⟩

end Extend

variable [TopologicalSpace K]

omit [Coalgebra.IsCocomm K A] in
/-- A map into `C^n(L/K, G)` is continuous iff every evaluation `φ ↦ φ(a)` of it is. -/
theorem continuous_cechCochain_iff {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : X → CechCochain K A L n) :
    Continuous g ↔ ∀ a : A, Continuous fun x => (Additive.toMul (g x)).ofConv a := by
  let _ := AlgHom.naturalTopology K A (AmitsurRing K L (n + 1))
  exact continuous_induced_rng.trans (continuous_induced_rng.trans continuous_pi_iff)

omit [Coalgebra.IsCocomm K A] in
/-- The evaluations `φ ↦ φ(a)` on `C^n(L/K, G)` are continuous. -/
theorem continuous_cechCochain_eval {n : ℕ} (a : A) :
    Continuous fun x : CechCochain K A L n => (Additive.toMul x).ofConv a :=
  (continuous_cechCochain_iff id).1 continuous_id a

variable [IsTopologicalRing K] [FiniteDimensional K L]

/-- The convolution product on `C^n(L/K, G)` is continuous. -/
instance (n : ℕ) : ContinuousAdd (CechCochain K A L n) := by
  refine ⟨(continuous_cechCochain_iff _).2 fun a => ?_⟩
  change Continuous fun x : CechCochain K A L n × CechCochain K A L n =>
    (Algebra.TensorProduct.lmul' K) (Algebra.TensorProduct.map (Additive.toMul x.1).ofConv
      (Additive.toMul x.2).ofConv (Coalgebra.comul a))
  induction Coalgebra.comul (R := K) a using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using continuous_const
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
    exact ((continuous_cechCochain_eval b).comp continuous_fst).mul
      ((continuous_cechCochain_eval c).comp continuous_snd)
  | add s t hs ht =>
    simp only [map_add]
    exact hs.add ht

/-- Inversion `φ ↦ φ ∘ S` on `C^n(L/K, G)` is continuous. -/
instance (n : ℕ) : ContinuousNeg (CechCochain K A L n) :=
  ⟨(continuous_cechCochain_iff _).2 fun a => continuous_cechCochain_eval (HopfAlgebra.antipode K a)⟩

/-- `C^n(L/K, G)` is a topological group. -/
instance (n : ℕ) : IsTopologicalAddGroup (CechCochain K A L n) where

omit [Coalgebra.IsCocomm K A] in
/-- `G(δ_i)` is continuous. -/
theorem continuous_coface {n : ℕ} (i : Fin (n + 2)) :
    Continuous (coface (K := K) (A := A) (L := L) i) :=
  (continuous_cechCochain_iff (coface i)).2 fun a =>
    (IsModuleTopology.continuous_of_linearMap
      (AmitsurRing.map K L (Fin.succAbove i)).toLinearMap).comp (continuous_cechCochain_eval a)

/-- The boundaries of the Čech complex are continuous for the natural topology (Milne: they are
given by polynomials).
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem continuous_cechBoundary (n : ℕ) : Continuous (cechBoundary K A L n) := by
  simp_rw [funext (cechBoundary_apply (K := K) (A := A) (L := L) n)]
  exact continuous_finsetSum _ fun i _ => (continuous_coface i).zsmul _

omit [IsTopologicalRing K] [FiniteDimensional K L] in
/-- Functoriality in `G`: a Hopf algebra map `A' → A` (a homomorphism `G → G'`) induces continuous
cochain maps `C^n(L/K, G) → C^n(L/K, G')` commuting with the boundaries.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem continuous_cechCochainMap_and_comm {A' : Type u} [CommRing A'] [HopfAlgebra K A']
    [Coalgebra.IsCocomm K A'] (f : A' →ₐc[K] A) (n : ℕ) :
    Continuous (cechCochainMap K A L f n) ∧ ∀ x : CechCochain K A L n,
      cechCochainMap K A L f (n + 1) (cechBoundary K A L n x) =
        cechBoundary K A' L n (cechCochainMap K A L f n x) := by
  refine ⟨(continuous_cechCochain_iff _).2 fun a => continuous_cechCochain_eval (f a), fun x => ?_⟩
  rw [cechBoundary_apply, cechBoundary_apply, map_sum]
  simp only [map_zsmul]
  rfl

/-- The cocycles `Z^r(L/K, G)` are closed in `C^r(L/K, G)` when `C^{r+1}(L/K, G)` is `T₁`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem isClosed_cocycles (r : ℕ) [T1Space (CechCochain K A L (r + 1))] :
    IsClosed (cechCocycles K A L r : Set (CechCochain K A L r)) := by
  rw [cechCocycles, AddMonoidHom.coe_ker]
  exact isClosed_singleton.preimage (continuous_cechBoundary r)

end Cech

section CechSystem

variable {K A : Type u} [Field K] [TopologicalSpace K] [CommRing A] [HopfAlgebra K A]
  [Coalgebra.IsCocomm K A] {ι : Type*} {L : ι → Type u} [∀ i, Field (L i)]
  [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)] {r : ℕ} {H : Type*} [AddCommGroup H]

/-- A map out of `Hʳ(K, G)` is continuous iff each induced map on `Z^r(L/K, G)` is (Milne's
defining property of the direct-limit topology).
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem continuous_directLimitTopology_iff (S : TopologicalCechSystem K A L r H) {T : Type*}
    [TopologicalSpace T] (f : H → T) :
    @Continuous _ _ S.directLimitTopology _ f ↔ ∀ i, Continuous (f ∘ S.toH i) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- The maps `Z^r(L/K, G) → Hʳ(K, G)` are continuous.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem continuous_toH (S : TopologicalCechSystem K A L r H) (i : ι) :
    @Continuous _ _ _ S.directLimitTopology (S.toH i) :=
  continuous_iff_coinduced_le.2
    (le_iSup (fun j => TopologicalSpace.coinduced (S.toH j) inferInstance) i)

/-- A coboundary has class `0` in `Hʳ(K, G)`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem toH_eq_zero (S : TopologicalCechSystem K A L r H) (i : ι)
    (z : cechCocycles K A (L i) r) (hz : (z : CechCochain K A (L i) r) ∈
      cechCoboundaries K A (L i) r) : S.toH i z = 0 := by
  rw [← map_zero (S.toH i), S.toH_eq_iff]
  refine ⟨i, AlgHom.id K _, AlgHom.id K _, rfl, rfl, ?_⟩
  rwa [AddSubgroup.coe_zero, map_zero, sub_zero, cechCochainExtend_id]

/-- The map `Ȟʳ(L_i/K, G) → Hʳ(K, G)` factors through `Ȟʳ(L_k/K, G)` when `L_i ⊂ L_k` in `K_a`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem toH_cechCochainExtend (S : TopologicalCechSystem K A L r H) {i k : ι} (f : L i →ₐ[K] L k)
    (hf : (S.emb k).comp f = S.emb i) (z : cechCocycles K A (L i) r) :
    S.toH k ⟨cechCochainExtend K A f r z, cechCochainExtend_mem_cocycles f z.2⟩ = S.toH i z :=
  (S.toH_eq_iff _ _ _ _).2 ⟨k, AlgHom.id K _, f, rfl, hf, by
    rw [cechCochainExtend_id, sub_self]
    exact AddSubgroup.zero_mem _⟩

/-- Any two fields `L_i`, `L_j` of a Čech system lie in a third.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem exists_comp_emb_eq (S : TopologicalCechSystem K A L r H) (i j : ι) :
    ∃ (k : ι) (f : L i →ₐ[K] L k) (g : L j →ₐ[K] L k),
      (S.emb k).comp f = S.emb i ∧ (S.emb k).comp g = S.emb j := by
  obtain ⟨k, f, g, hf, hg, -⟩ := (S.toH_eq_iff i j 0 0).1 (by rw [map_zero, map_zero])
  exact ⟨k, f, g, hf, hg⟩

/-- The group of a Čech system is determined by the fields `L_i ⊂ K_a`: two systems with the same
embeddings have isomorphic groups, and the isomorphism matches the classes of each cocycle.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem exists_addEquiv_toH {H' : Type*} [AddCommGroup H'] (S : TopologicalCechSystem K A L r H)
    (S' : TopologicalCechSystem K A L r H') (h : S.emb = S'.emb) :
    ∃ e : H ≃+ H', ∀ i z, e (S.toH i z) = S'.toH i z := by
  have key (i j z w) : S.toH i z = S.toH j w ↔ S'.toH i z = S'.toH j w := by
    rw [S.toH_eq_iff, S'.toH_eq_iff, h]
  choose a b hab using S.exists_toH_eq
  have he (i z) : S'.toH _ (b (S.toH i z)) = S'.toH i z := (key _ _ _ _).1 (hab _)
  obtain ⟨e, he⟩ : ∃ e : H →+ H', ∀ i z, e (S.toH i z) = S'.toH i z := by
    refine ⟨AddMonoidHom.mk' (fun x => S'.toH _ (b x)) fun x y => ?_, he⟩
    obtain ⟨i, z, rfl⟩ := S.exists_toH_eq x
    obtain ⟨j, w, rfl⟩ := S.exists_toH_eq y
    obtain ⟨k, f, g, hf, hg⟩ := exists_comp_emb_eq S i j
    have hzw := (map_add (S.toH k) _ _).trans (congrArg₂ (· + ·)
      (toH_cechCochainExtend S f hf z) (toH_cechCochainExtend S g hg w))
    rw [← hzw, he, he, he, map_add, toH_cechCochainExtend S' f (h ▸ hf),
      toH_cechCochainExtend S' g (h ▸ hg)]
  refine ⟨AddEquiv.ofBijective e ⟨fun x y hxy => ?_, fun x => ?_⟩, he⟩
  · obtain ⟨i, z, rfl⟩ := S.exists_toH_eq x
    obtain ⟨j, w, rfl⟩ := S.exists_toH_eq y
    rwa [he, he, ← key] at hxy
  · obtain ⟨i, z, rfl⟩ := S'.exists_toH_eq x
    exact ⟨S.toH i z, he i z⟩

/-- A Čech system of one extension `L/K` computes `Ȟʳ(L/K, G)`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem exists_addEquiv_cechCohomology {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]
    (S : TopologicalCechSystem K A (fun _ : Unit => L) r H) :
    ∃ e : cechCohomology K A L r ≃+ H, ∀ z, e (cechClass K A L r z) = S.toH () z := by
  have hid (f : L →ₐ[K] L) (hf : (S.emb ()).comp f = S.emb ()) : f = AlgHom.id K L :=
    AlgHom.ext fun x => (S.emb ()).injective (DFunLike.congr_fun hf x)
  refine ⟨QuotientAddGroup.liftEquiv _ (φ := S.toH ())
    (fun x => have ⟨_, z, hz⟩ := S.exists_toH_eq x; ⟨z, hz⟩) (AddSubgroup.ext fun z => ?_),
    fun _ => rfl⟩
  refine ⟨fun hz => toH_eq_zero S () z (AddSubgroup.mem_addSubgroupOf.1 hz), fun hz => ?_⟩
  obtain ⟨⟨⟩, f, g, hf, hg, h⟩ := (S.toH_eq_iff () () z 0).1
    ((AddMonoidHom.mem_ker.1 hz).trans (map_zero _).symm)
  rw [hid f hf, cechCochainExtend_id, AddSubgroup.coe_zero, map_zero, sub_zero] at h
  exact AddSubgroup.mem_addSubgroupOf.2 h

/-- The point `φ ∈ G(K)` as a cochain in `C^n(L/K, G)`. -/
def constCochain (L : Type u) [Field L] [Algebra K L] (n : ℕ) (φ : A →ₐ[K] K) :
    CechCochain K A L n :=
  Additive.ofMul (toConv ((Algebra.ofId K (AmitsurRing K L (n + 1))).comp φ))

omit [TopologicalSpace K] in
/-- A point of `G(K)` is a cocycle in `Z⁰(L/K, G)`. -/
theorem constCochain_mem (L : Type u) [Field L] [Algebra K L] (φ : A →ₐ[K] K) :
    constCochain L 0 φ ∈ cechCocycles K A L 0 := by
  have h (i : Fin 2) : coface i (constCochain L 0 φ) = constCochain L 1 φ :=
    congrArg (fun g => Additive.ofMul (toConv g))
      (AlgHom.ext fun a => (AmitsurRing.map K L (Fin.succAbove i)).commutes (φ a))
  change cechBoundary K A L 0 _ = 0
  rw [cechBoundary_zero_apply, h, h, sub_self]

/-- The map `G(K) → H⁰(K, G)` has trivial kernel.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem eq_counit_of_toH_constCochain_eq_zero (S : TopologicalCechSystem K A L 0 H) (i : ι)
    (φ : A →ₐ[K] K) (h : S.toH i ⟨constCochain (L i) 0 φ, constCochain_mem (L i) φ⟩ = 0) (a : A) :
    φ a = Coalgebra.counit (R := K) a := by
  obtain ⟨k, f, g, -, -, h⟩ := (S.toH_eq_iff i i _ 0).1 (h.trans (map_zero _).symm)
  rw [AddSubgroup.coe_zero, map_zero, sub_zero] at h
  have ha := DFunLike.congr_fun (congrArg (fun z => (Additive.toMul z).ofConv)
    (AddSubgroup.mem_bot.1 h)) a
  let m : AmitsurRing K (L k) 1 →ₐ[K] L k :=
    PiTensorProduct.liftAlgHom (MultilinearMap.mkPiAlgebra K (Fin 1) (L k))
      (by simp only [MultilinearMap.mkPiAlgebra_apply, Pi.one_apply, Finset.prod_const_one])
      (by simp only [MultilinearMap.mkPiAlgebra_apply, Pi.mul_apply, Finset.prod_mul_distrib,
        implies_true])
  have hm : (m.comp (AmitsurRing.extend K f 1)) (algebraMap K _ (φ a)) =
      m (algebraMap K _ (Coalgebra.counit (R := K) a)) := congrArg m ha
  rw [AlgHom.commutes, AlgHom.commutes] at hm
  exact (algebraMap K (L k)).injective hm

/-- For the multiplicative group over `ℚ`, a Čech system in degree `0` has a nonzero group: it
contains the class of `2 ∈ ℚˣ`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem nontrivial_of_cechSystem_multiplicativeGroup [TopologicalSpace ℚ] {ι H : Type*}
    [AddCommGroup H] {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra ℚ (L i)]
    [∀ i, FiniteDimensional ℚ (L i)]
    (S : TopologicalCechSystem ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) L 0 H) : Nontrivial H := by
  let φ : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] ℚ := MonoidAlgebra.lift ℚ ℚ (Multiplicative ℤ)
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))
  obtain ⟨i, -, -⟩ := S.exists_toH_eq 0
  refine ⟨S.toH i ⟨constCochain (L i) 0 φ, constCochain_mem (L i) φ⟩, 0, fun h => ?_⟩
  have h := eq_counit_of_toH_constCochain_eq_zero S i φ h
    (MonoidAlgebra.of ℚ _ (Multiplicative.ofAdd 1))
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, MonoidHom.coe_comp,
    Function.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_ofNat, pow_one, Units.coeHom_apply,
    Units.val_mk0, smul_eq_mul, one_mul, MonoidAlgebra.isGroupLikeElem_single_one,
    IsGroupLikeElem.counit_eq_one, OfNat.ofNat_ne_one, φ] at h

/-- Milne's construction applied to a Čech system of `Hʳ(K, M)` whose cochain groups
`C^r(L/K, G)` are discrete gives the discrete topology on `Hʳ(K, M)`.
Catalogue: nt-con-discrete-topology-on-h-r-k-m-for-a-finitely-generated-torsio. -/
theorem torsionFreeCohomologyTopology_eq_directLimitTopology {K A Ks : Type} [Field K]
    [TopologicalSpace K] [CommRing A] [HopfAlgebra K A] [Coalgebra.IsCocomm K A] {ι : Type*}
    {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra K (L i)] [∀ i, FiniteDimensional K (L i)]
    [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] (M : DiscreteRep ℤ (Ks ≃ₐ[K] Ks))
    [Module.Finite ℤ M.obj] [IsAddTorsionFree M.obj] (r : ℕ)
    [∀ i, DiscreteTopology (CechCochain K A (L i) r)]
    (S : TopologicalCechSystem K A L r (M.cohomology r)) :
    M.torsionFreeCohomologyTopology r = S.directLimitTopology := by
  show (⊥ : TopologicalSpace _) = ⨆ i, TopologicalSpace.coinduced (S.toH i) inferInstance
  refine (iSup_eq_bot.2 fun i => ?_).symm
  rw [DiscreteTopology.eq_bot (α := cechCocycles K A (L i) r)]
  exact coinduced_bot

end CechSystem

/-- For the Čech system of one extension `L/K`, Milne's direct-limit topology on
`Ȟʳ(L/K, G) = Z^r/B^r` is the quotient topology of the subspace `Z^r(L/K, G) ⊂ C^r(L/K, G)`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem directLimitTopology_cechSystemOfExtension (K A L : Type u) [Field K] [TopologicalSpace K]
    [CommRing A] [HopfAlgebra K A] [Coalgebra.IsCocomm K A] [Field L] [Algebra K L]
    [FiniteDimensional K L] (r : ℕ) :
    (cechSystemOfExtension K A L r).directLimitTopology =
      (inferInstance : TopologicalSpace (cechCohomology K A L r)) :=
  iSup_unique _

section AllExtensions

variable (K A : Type u) [Field K] [CommRing A] [HopfAlgebra K A] [Coalgebra.IsCocomm K A]

/-- The finite extensions of `K` in `K_a`. -/
abbrev FiniteExtension (K : Type u) [Field K] :=
  {E : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K E}

/-- The extension is finite. -/
instance (E : FiniteExtension K) : FiniteDimensional K E.1 := E.2

/-- Two finite extensions lie in a third. -/
instance : IsDirectedOrder (FiniteExtension K) :=
  ⟨fun E F => ⟨⟨E.1 ⊔ F.1, inferInstance⟩, (le_sup_left : E.1 ≤ E.1 ⊔ F.1),
    (le_sup_right : F.1 ≤ E.1 ⊔ F.1)⟩⟩

/-- `K` is a finite extension of `K`. -/
instance : Nonempty (FiniteExtension K) := ⟨⟨⊥, inferInstance⟩⟩

/-- The map `Ȟʳ(E/K, G) → Ȟʳ(F/K, G)` for `E ⊂ F`. -/
noncomputable def cechInclusion (r : ℕ) (E F : FiniteExtension K) (h : E ≤ F) :
    cechCohomology K A E.1 r →+ cechCohomology K A F.1 r :=
  QuotientAddGroup.lift _
    ((cechClass K A F.1 r).comp <| ((cechCochainExtend K A (IntermediateField.inclusion h) r).comp
      (cechCocycles K A E.1 r).subtype).codRestrict (cechCocycles K A F.1 r)
        fun z => cechCochainExtend_mem_cocycles _ z.2)
    fun z hz => ((cechClass_eq_iff K A F.1 (w := 0)).2 (by
      rw [AddSubgroup.coe_zero, sub_zero]
      exact cechCochainExtend_mem_coboundaries _ (AddSubgroup.mem_addSubgroupOf.1 hz))).trans
        (map_zero _)

/-- `cechInclusion` on the class of a cocycle. -/
theorem cechInclusion_cechClass {r : ℕ} {E F : FiniteExtension K} (h : E ≤ F)
    (z : cechCocycles K A E.1 r) : cechInclusion K A r E F h (cechClass K A E.1 r z) =
      cechClass K A F.1 r ⟨cechCochainExtend K A (IntermediateField.inclusion h) r z,
        cechCochainExtend_mem_cocycles _ z.2⟩ :=
  rfl

/-- The groups `Ȟʳ(E/K, G)` of the finite extensions `E/K` in `K_a` form a directed
system. -/
instance (r : ℕ) : DirectedSystem (fun E : FiniteExtension K => cechCohomology K A E.1 r)
    (fun E F h => cechInclusion K A r E F h) where
  map_self E x := by
    obtain ⟨z, rfl⟩ := cechClass_surjective K A E.1 r x
    rw [cechInclusion_cechClass]
    exact congrArg _ (Subtype.ext (cechCochainExtend_id K A r _))
  map_map E F F' h h' x := by
    obtain ⟨z, rfl⟩ := cechClass_surjective K A _ r x
    rw [cechInclusion_cechClass, cechInclusion_cechClass, cechInclusion_cechClass]
    exact congrArg _ (Subtype.ext (cechCochainExtend_cechCochainExtend (fun _ => rfl) r _))

open scoped Classical in
/-- Milne's `Hʳ(K, G)`, the direct limit of the groups `Ȟʳ(L/K, G)` over all finite
extensions `L/K` in `K_a`. -/
abbrev LimitCohomology (r : ℕ) : Type u :=
  AddCommGroup.DirectLimit (fun E : FiniteExtension K => cechCohomology K A E.1 r)
    (cechInclusion K A r)

open scoped Classical in
/-- The class in `Hʳ(K, G)` of a cocycle of `E/K`. -/
noncomputable def limitClass (r : ℕ) (E : FiniteExtension K) :
    cechCocycles K A E.1 r →+ LimitCohomology K A r :=
  (AddCommGroup.DirectLimit.of _ _ E).comp (cechClass K A E.1 r)

open scoped Classical in
/-- A cocycle of `E/K` has the same class as its image in a larger field. -/
theorem limitClass_inclusion {r : ℕ} {E F : FiniteExtension K} (h : E ≤ F)
    (z : cechCocycles K A E.1 r) : limitClass K A r F ⟨cechCochainExtend K A
      (IntermediateField.inclusion h) r z, cechCochainExtend_mem_cocycles _ z.2⟩ =
        limitClass K A r E z :=
  AddCommGroup.DirectLimit.of_f (f := cechInclusion K A r) h (cechClass K A E.1 r z)

open scoped Classical in
/-- A cocycle with class `0` becomes a coboundary over a larger field. -/
theorem exists_of_limitClass_eq_zero {r : ℕ} {E : FiniteExtension K} {z : cechCocycles K A E.1 r}
    (h : limitClass K A r E z = 0) : ∃ (F : FiniteExtension K) (h : E ≤ F),
      cechCochainExtend K A (IntermediateField.inclusion h) r z ∈ cechCoboundaries K A F.1 r := by
  obtain ⟨F, hF, h⟩ := AddCommGroup.DirectLimit.of.zero_exact _ _ h
  refine ⟨F, hF, ?_⟩
  rw [cechInclusion_cechClass, ← map_zero (cechClass K A F.1 r), cechClass_eq_iff,
    AddSubgroup.coe_zero, sub_zero] at h
  exact h

open scoped Classical in
/-- Every class comes from a cocycle of some `E/K`. -/
theorem exists_limitClass_eq {r : ℕ} (x : LimitCohomology K A r) :
    ∃ E z, limitClass K A r E z = x := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih E x =>
    obtain ⟨z, rfl⟩ := cechClass_surjective K A E.1 r x
    exact ⟨E, z, rfl⟩

open scoped Classical in
/-- Milne's `Hʳ(K, G)`, the direct limit of the groups `Ȟʳ(L/K, G)` over all finite extensions
`L/K` in `K_a`, has a topological Čech system.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
noncomputable def cechSystemOfAllExtensions [TopologicalSpace K] (r : ℕ) :
    TopologicalCechSystem K A (fun E : FiniteExtension K => E.1) r (LimitCohomology K A r) where
  emb E := E.1.val
  toH E := limitClass K A r E
  toH_eq_iff E F z w := by
    constructor
    · intro h
      obtain ⟨k, hE, hF⟩ := exists_ge_ge E F
      rw [← limitClass_inclusion K A hE, ← limitClass_inclusion K A hF, ← sub_eq_zero,
        ← map_sub] at h
      obtain ⟨j, hj, h⟩ := exists_of_limitClass_eq_zero K A h
      refine ⟨j, IntermediateField.inclusion (hE.trans hj), IntermediateField.inclusion
        (hF.trans hj), rfl, rfl, ?_⟩
      rw [AddSubgroup.coe_sub, map_sub] at h
      rwa [cechCochainExtend_cechCochainExtend (k := IntermediateField.inclusion (hE.trans hj))
          fun _ => rfl,
        cechCochainExtend_cechCochainExtend (k := IntermediateField.inclusion (hF.trans hj))
          fun _ => rfl] at h
    · rintro ⟨k, f, g, hf, hg, h⟩
      have hle {E : FiniteExtension K} {f : E.1 →ₐ[K] k.1} (hf : k.1.val.comp f = E.1.val) :
          ∃ h : E ≤ k, f = IntermediateField.inclusion h := by
        have hx (x : E.1) : (f x : AlgebraicClosure K) = x := DFunLike.congr_fun hf x
        refine ⟨fun x hxE => ?_, AlgHom.ext fun x => Subtype.ext (hx x)⟩
        have := (f ⟨x, hxE⟩).2
        rwa [hx] at this
      obtain ⟨hE, rfl⟩ := hle hf
      obtain ⟨hF, rfl⟩ := hle hg
      rw [← limitClass_inclusion K A hE, ← limitClass_inclusion K A hF]
      exact congrArg (AddCommGroup.DirectLimit.of _ (cechInclusion K A r) k)
        ((cechClass_eq_iff K A k.1).2 h)
  exists_toH_eq := exists_limitClass_eq K A

end AllExtensions

/-- Every subset of `Hʳ(K, M)` is open, and in particular every point is.
Catalogue: nt-con-discrete-topology-on-h-r-k-m-for-a-finitely-generated-torsio. -/
theorem isOpen_singleton_torsionFreeCohomology {K Ks : Type} [Field K] [Field Ks] [Algebra K Ks]
    [IsSepClosure K Ks] (M : DiscreteRep ℤ (Ks ≃ₐ[K] Ks)) [Module.Finite ℤ M.obj]
    [IsAddTorsionFree M.obj] (r : ℕ) (x : M.cohomology r) :
    @IsOpen _ (M.torsionFreeCohomologyTopology r) {x} := by
  let := M.torsionFreeCohomologyTopology r
  have : DiscreteTopology (M.cohomology r) := ⟨rfl⟩
  exact isOpen_discrete {x}

/-- Every map out of `Hʳ(K, M)` with this topology, to any topological space, is continuous.
Catalogue: nt-con-discrete-topology-on-h-r-k-m-for-a-finitely-generated-torsio. -/
theorem continuous_of_torsionFreeCohomologyTopology {K Ks : Type} [Field K] [Field Ks]
    [Algebra K Ks] [IsSepClosure K Ks] (M : DiscreteRep ℤ (Ks ≃ₐ[K] Ks)) [Module.Finite ℤ M.obj]
    [IsAddTorsionFree M.obj] (r : ℕ) {T : Type*} [TopologicalSpace T] (f : M.cohomology r → T) :
    @Continuous _ _ (M.torsionFreeCohomologyTopology r) _ f := by
  let := M.torsionFreeCohomologyTopology r
  have : DiscreteTopology (M.cohomology r) := ⟨rfl⟩
  exact continuous_of_discreteTopology

noncomputable section

namespace FrobRootPrep

variable (p : ℕ) [Fact p.Prime]

/-- The polynomial `Y^p - t` over `𝔽_p((t))`. -/
def poly : (LaurentSeries (ZMod p))[X] := X ^ p - C (HahnSeries.single 1 1)

/-- `Y^p - t` is irreducible over `𝔽_p((t))` (`t` has valuation `1`, not divisible by
`p`, so it is not a `p`-th power). -/
instance fact_irreducible_poly : Fact (Irreducible (poly p)) := by
  refine ⟨X_pow_sub_C_irreducible_of_prime Fact.out fun b h => ?_⟩
  have hp := (Fact.out : p.Prime)
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero] at h
    exact one_ne_zero (HahnSeries.single_eq_zero_iff.1 h.symm)
  have h1 := congrArg HahnSeries.order h
  rw [HahnSeries.order_pow, HahnSeries.order_single one_ne_zero, nsmul_eq_mul] at h1
  have h2 : (p : ℤ) ∣ 1 := ⟨b.order, h1.symm⟩
  have h3 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h2
  exact hp.one_lt.ne' (by exact_mod_cast h3)

/-- `𝔽_p((t))(t^{1/p}) / 𝔽_p((t))` is finite. -/
instance finiteDimensional_adjoinRoot :
    FiniteDimensional (LaurentSeries (ZMod p)) (AdjoinRoot (poly p)) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (poly p)).ne_zero).finite

end FrobRootPrep

/-- Instance: Milne's Čech system of `Ȟ¹(L/K, μ₂)` for the local field `K = 𝔽₂((t))` (with its
`t`-adic topology) and its purely inseparable extension `L = K(t^{1/2})` of degree `2`
(milne-adt, §III.6, the Čech complex (6.0.1)): `μ₂ = Spec K[ℤ/2]`, `Z¹(L/K, μ₂) ⊂ μ₂(L ⊗_K L)`,
`B¹ = d(μ₂(L)) = 0`, and `Z¹ → Z¹/B¹` the quotient map. `Ȟ¹(L/K, μ₂)` contains the nonzero class
of `t` in `K^×/K^{×2}`.
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
def cechSystemMuTwo_prepWitness : TopologicalCechSystem (LaurentSeries (ZMod 2))
    (AddMonoidAlgebra (LaurentSeries (ZMod 2)) (ZMod 2))
    (fun _ : Unit => AdjoinRoot (FrobRootPrep.poly 2)) 1
    (cechCohomology (LaurentSeries (ZMod 2)) (AddMonoidAlgebra (LaurentSeries (ZMod 2)) (ZMod 2))
      (AdjoinRoot (FrobRootPrep.poly 2)) 1) :=
  cechSystemOfExtension _ _ _ 1

/-- A space compact in Bourbaki's sense is an object of `CompHaus` (quasi-compact AND Hausdorff),
with the same underlying type. Catches a definition that drops the separation axiom.
Catalogue: nt-def-compact-topological-spaces-are-separated-bourbaki-convention. -/
theorem bourbakiCompactSpace_compHaus (X : Type u) [TopologicalSpace X]
    [BourbakiCompactSpace X] : ((CompHaus.of X : CompHaus.{u}) : Type u) = X :=
  rfl

/-- For `σ = -1` acting on `ℤ`, `(σ - 1)(1) = -2`. Catches the sign convention `σ + 1`
(which gives `0`).
Catalogue: nt-not-notation-m-g-m-g-for-a-topological-module. -/
theorem subOne_neg_one_int_one : DistribMulAction.subOne ℤ (-1 : ℤˣ) 1 = -2 := by
  decide

/-- The natural topology on `G_a(ℝ) = Hom_ℝ(ℝ[X], ℝ) = ℝ` is not the indiscrete topology
(`{φ | φ(X) > 0}` is open, nonempty and not everything). Catches a natural topology that is
indiscrete (which agrees with the right one only for the trivial group scheme).
Catalogue: nt-con-natural-topology-on-h-r-k-g-for-a-group-scheme-of-finite-typ. -/
theorem naturalTopology_polynomial_real_ne_top : AlgHom.naturalTopology ℝ ℝ[X] ℝ ≠ ⊤ := by
  intro h
  have h2 := naturalTopology_polynomial_eq_induced ℝ ℝ
  rw [h] at h2
  have ho : IsOpen[⊤] ((fun φ : ℝ[X] →ₐ[ℝ] ℝ => φ X) ⁻¹' Set.Ioi 0) := by
    rw [h2]
    exact isOpen_induced isOpen_Ioi
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h0 | h1
  · have h3 : (Polynomial.aeval (1 : ℝ) : ℝ[X] →ₐ[ℝ] ℝ) ∈
        (fun φ : ℝ[X] →ₐ[ℝ] ℝ => φ X) ⁻¹' Set.Ioi 0 := by
      simp only [Set.mem_preimage, Set.mem_Ioi, Polynomial.aeval_X, zero_lt_one]
    rw [h0] at h3
    exact h3
  · have h3 : (Polynomial.aeval (0 : ℝ) : ℝ[X] →ₐ[ℝ] ℝ) ∈
        (fun φ : ℝ[X] →ₐ[ℝ] ℝ => φ X) ⁻¹' Set.Ioi 0 := by
      rw [h1]
      trivial
    simp only [Set.mem_preimage, Set.mem_Ioi, Polynomial.aeval_X, lt_self_iff_false] at h3

/-- Agreement: Mathlib's `TotallyDisconnectedSpace` is the source's notion — a space in which the
connected component of every point is the singleton containing that point.
Catalogue: nt-def-totally-disconnected-space. -/
theorem totallyDisconnectedSpace_agreement (X : Type*) [TopologicalSpace X] :
    TotallyDisconnectedSpace X ↔ ∀ x : X, connectedComponent x = {x} :=
  totallyDisconnectedSpace_iff_connectedComponent_singleton

end

end TopologyBasicSanity
