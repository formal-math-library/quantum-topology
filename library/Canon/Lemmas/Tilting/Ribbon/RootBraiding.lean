import Canon.Lemmas.Checks.Tilting.BraidElements
import Canon.Lemmas.Export.Invariant.CrossingBaseChange
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.Tilting.Linkage.CentralMaximal
import Canon.Lemmas.Tilting.Ribbon.ExtendScalars
import Canon.Lemmas.Tilting.Ribbon.Naturality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The braiding at a root of the parameter

Let `C` be a Cartan datum of finite type, `D` the determinant of its Cartan matrix, `L` an integer
with `L (x, y)` integral for all weights `x`, `y`, and `s` a unit of a field `k`.  The product
formula for the R-matrix at `q = s ^ L` has the scalars `q^(x, y) = s ^ (L (x, y))`.  The braiding
`QuantumGroup.RestrictedUq.braiding` asks for a root of `q` of order `D`.  Over an extension field
with a root `t` of `s` of order `D` there is the root `t ^ L` of `q`, for which the scalars are the
same: `(t ^ L) ^ (D (x, y)) = s ^ (L (x, y))`.

## Main results

* `Tilting.IsRibbonStructure.braiding_extendScalars`: the braiding for the root `t ^ L` of `q` on
  the extensions of two representations is the extension of the product formula with the scalars
  `s ^ (L (x, y))`.
* `Tilting.IsRibbonStructure.forall_distrib_comp_baseChange_eq_iff`: so a linear map over `k` whose
  extension to the algebraic closure is that braiding is the product formula.
* `Tilting.IsRibbonStructure.crossingMap_index`: for `L = D` the product formula is
  `QuantumGroup.RestrictedUq.braiding` at `s`.
-/

noncomputable section

namespace Tilting.IsRibbonStructure

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct Module

section Extend

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k]

/-- After the extension of the scalars `1 ⊗ u` acts by the extension of its action. -/
theorem extendScalars_ofLusztigForm (K : Type*) [Field K] [Algebra k K] {ζ : kˣ} {ξ : Kˣ}
    (h : Units.map (algebraMap k K : k →* K) ζ = ξ) {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    extendScalars K h ρ (ofLusztigForm _ K ξ u) = (ρ (ofLusztigForm _ k ζ u)).baseChange K := by
  let _ := specializationAlgebra K ξ
  refine (Algebra.TensorProduct.lift_tmul _ _ _ 1 u).trans ?_
  rw [map_one, one_mul]
  rfl

/-- After the extension of the scalars `1 ⊗ u` has the same matrix. -/
theorem toMatrixAlgEquiv_extendScalars (K : Type*) [Field K] [Algebra k K] {ζ : kˣ} {ξ : Kˣ}
    (h : Units.map (algebraMap k K : k →* K) ζ = ξ) {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V) (b : Basis ι k V)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis K b)
        (extendScalars K h ρ (ofLusztigForm _ K ξ u)) =
      (LinearMap.toMatrixAlgEquiv b (ρ (ofLusztigForm _ k ζ u))).map (algebraMap k K) := by
  rw [extendScalars_ofLusztigForm]
  exact LinearMap.toMatrix_baseChange K (ρ (ofLusztigForm _ k ζ u)) b b

/-- After the extension of the scalars `1 ⊗ v` has the weight of `v`. -/
theorem one_tmul_mem_weightSpace_extendScalars (K : Type*) [Field K] [Algebra k K] {ζ : kˣ} {ξ : Kˣ}
    (h : Units.map (algebraMap k K : k →* K) ζ = ξ) {V : Type*} [AddCommGroup V] [Module k V]
    {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V} {x : I → ℤ} {v : V}
    (hv : v ∈ weightSpace ρ x) : (1 : K) ⊗ₜ[k] v ∈ weightSpace (extendScalars K h ρ) x := by
  have hu (i : I) : Units.map (algebraMap k K : k →* K) (ζ ^ C.d i) = ξ ^ C.d i := by
    rw [map_pow, h]
  have e (c : k) : (1 : K) ⊗ₜ[k] (c • v) = algebraMap k K c • ((1 : K) ⊗ₜ[k] v) := by
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  intro i
  refine ⟨?_, fun t => ?_⟩
  · refine (LinearMap.congr_fun (extendScalars_ofLusztigForm K h ρ
      ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
        ((RootDatum.rootLattice C).root i), Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)⟩) _).trans ?_
    refine (congrArg _ (hv i).1).trans ((e _).trans ?_)
    rw [← hu]
    simp
  · refine (LinearMap.congr_fun (extendScalars_ofLusztigForm K h ρ
      ⟨kBinom ((genericParameter ℚ) ^ C.d i)
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
            ((RootDatum.rootLattice C).root i))
          (Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
            (-(RootDatum.rootLattice C).root i)) 0 t,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) (RootDatum.rootLattice C) ℤ i
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') 0 t⟩) _).trans ?_
    refine (congrArg _ ((hv i).2 t)).trans ((e _).trans ?_)
    rw [map_qBinomialInt, hu]

end Extend

section Weight

variable {I : Type*} {C : CartanDatum I} {k : Type*} (K : Type*) [Field k] [Field K] [Algebra k K]
  {ζ : kˣ} {ξ : Kˣ} (h : Units.map (algebraMap k K : k →* K) ζ = ξ) {V : Type*} [AddCommGroup V]
  [Module k V] [Module.Finite k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- The extension of scalars of a finite-dimensional representation of type 1 is of type 1. -/
theorem isTypeOne_extendScalars (hρ : IsTypeOne ρ) : IsTypeOne (extendScalars K h ρ) := by
  classical
  exact isTypeOne_of_baseChange (b₀ := Module.finBasis k V) h
    (toMatrixAlgEquiv_extendScalars K h ρ _) hρ

/-- The projection to the vectors of weight `x` of the extension of scalars of a representation is
the extension of that projection. -/
theorem weightProj_extendScalars (hρ : IsTypeOne ρ) (x : I → ℤ) :
    weightProj (extendScalars K h ρ) x = (weightProj ρ x).baseChange K := by
  classical
  refine (LinearMap.toMatrixAlgEquiv
    (Algebra.TensorProduct.basis K (Module.finBasis k V))).injective
      ((toMatrixAlgEquiv_weightProj_of_baseChange h (toMatrixAlgEquiv_extendScalars K h ρ _) hρ
        x).trans ?_)
  exact (LinearMap.toMatrix_baseChange K (weightProj ρ x) _ _).symm

/-- The extension of scalars of a representation of type 1 has no new weights. -/
theorem weightSpace_ne_bot_of_extendScalars (hρ : IsTypeOne ρ) {x : I → ℤ}
    (hx : weightSpace (extendScalars K h ρ) x ≠ ⊥) : weightSpace ρ x ≠ ⊥ := by
  classical
  refine fun h0 => hx (eq_bot_iff.2 fun v hv => ?_)
  have h1 : weightProj ρ x = 0 := by
    refine LinearMap.ext fun v => hρ.induction (p := fun v => weightProj ρ x v = 0) (map_zero _)
      (fun a b ha hb => by rw [map_add, ha, hb, add_zero]) (fun y v hv => ?_) v
    rw [hρ.weightProj_apply_eq_ite hv x]
    split_ifs with hxy
    · rw [hxy, h0] at hv
      exact (Submodule.mem_bot k).1 hv
    · rfl
  have h2 := (isTypeOne_extendScalars K h hρ).weightProj_apply_eq_ite hv x
  rw [if_pos rfl, weightProj_extendScalars K h hρ, h1, LinearMap.baseChange_zero,
    LinearMap.zero_apply] at h2
  exact (Submodule.mem_bot K).2 h2.symm

end Weight

section BaseChange

variable {k : Type*} (K : Type*) [Field k] [Field K] [Algebra k K]
  {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι']
  [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']
  {M N M' N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- The extension of the scalars of a linear map between tensor products, read between the tensor
products of the extensions. -/
def extendMap (f : M ⊗[k] N →ₗ[k] M' ⊗[k] N') :
    (K ⊗[k] M) ⊗[K] (K ⊗[k] N) →ₗ[K] (K ⊗[k] M') ⊗[K] (K ⊗[k] N') :=
  (AlgebraTensorModule.distribBaseChange k K M' N').toLinearMap ∘ₗ f.baseChange K ∘ₗ
    (AlgebraTensorModule.distribBaseChange k K M N).symm.toLinearMap

/-- In the bases of the extensions that come from bases over `k`, the extension of a linear map
between tensor products has the same matrix. -/
theorem isBaseChangeAlong_extendMap (b : Basis ι k M) (c : Basis κ k N) (b' : Basis ι' k M')
    (c' : Basis κ' k N') (f : M ⊗[k] N →ₗ[k] M' ⊗[k] N') :
    LinearMap.IsBaseChangeAlong (M := (K ⊗[k] M) ⊗[K] (K ⊗[k] N))
      (N := (K ⊗[k] M') ⊗[K] (K ⊗[k] N')) (algebraMap k K) (b.tensorProduct c)
      (b'.tensorProduct c')
      ((Algebra.TensorProduct.basis K b).tensorProduct (Algebra.TensorProduct.basis K c))
      ((Algebra.TensorProduct.basis K b').tensorProduct (Algebra.TensorProduct.basis K c')) f
      (extendMap K f) := by
  refine LinearMap.IsBaseChangeAlong.comp (g₀ := LinearMap.id) (c₀ := b'.tensorProduct c')
    (c := Algebra.TensorProduct.basis K (b'.tensorProduct c')) ?_
    (LinearMap.IsBaseChangeAlong.comp (f₀ := LinearMap.id) (c₀ := b.tensorProduct c)
      (c := Algebra.TensorProduct.basis K (b.tensorProduct c)) ?_ ?_)
  · exact LinearMap.isBaseChangeAlong_of_apply_basis id (fun _ => rfl) fun ⟨i, j⟩ => by simp
  · exact LinearMap.toMatrix_baseChange K f _ _
  · exact LinearMap.isBaseChangeAlong_of_apply_basis id (fun _ => rfl) fun ⟨i, j⟩ => by simp

end BaseChange

section Crossing

variable {I : Type*} [Fintype I] {C : CartanDatum I} {k : Type*} (K : Type*) [Field k] [Field K]
  [Algebra k K] {ζ : kˣ} {ξ : Kˣ} (h : Units.map (algebraMap k K : k →* K) ζ = ξ)
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module.Finite k V] [Module.Finite k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- The product formula for the R-matrix, followed by the exchange of the factors, commutes with the
extension of the scalars. -/
theorem crossingMap_extendScalars (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    {χ₀ : (I → ℤ) → (I → ℤ) → k} {χ : (I → ℤ) → (I → ℤ) → K} {v₀ : I → kˣ} {v : I → Kˣ}
    (hχ : ∀ x y, algebraMap k K (χ₀ x y) = χ x y)
    (hv : ∀ i, Units.map (algebraMap k K : k →* K) (v₀ i) = v i) (w : List I) :
    Export.crossingMap χ v (extendScalars K h ρ) (extendScalars K h σ) w =
      extendMap K (Export.crossingMap χ₀ v₀ ρ σ w) := by
  classical
  let b := Module.finBasis k V
  let c := Module.finBasis k W
  obtain ⟨N, hN⟩ := hρ.exists_forall_E_F_eq_zero_of_fintype
  obtain ⟨N', hN'⟩ := hσ.exists_forall_E_F_eq_zero_of_fintype
  exact LinearMap.IsBaseChangeAlong.eq (φ := algebraMap k K)
    (Export.isBaseChangeAlong_crossingMap (b₀ := b) (c₀ := c) h
      (toMatrixAlgEquiv_extendScalars K h ρ b) (toMatrixAlgEquiv_extendScalars K h σ c)
      hρ hσ (N := max N N') (fun i t ht => hN i t (le_of_max_le_left ht))
      (fun i t ht => hN' i t (le_of_max_le_right ht)) finite_support_weightProj
      finite_support_weightProj hχ hv w) (isBaseChangeAlong_extendMap K b c c b _)

end Crossing

section Root

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k K : Type*} [Field k]
  [Field K] [Algebra k K] {s : kˣ} {t : Kˣ} {L : ℤ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [Module.Finite k V] [Module.Finite k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ L) →ₐ[k] Module.End k W}

/-- Let `q = s ^ L` with `L (x, y)` integral on weights, and let `t` be a root of `s` of the order
of the determinant of the Cartan matrix over an extension field.  On the extensions of two
representations the braiding for the root `t ^ L` of `q` is the extension of the product formula
with the scalars `q^(x, y) = s ^ (L (x, y))`. -/
theorem braiding_extendScalars (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y)
    (ht : t ^ C.index = Units.map (algebraMap k K : k →* K) s) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C (t ^ L) (extendScalars K (map_zpow_eq ht L) ρ)
        (extendScalars K (map_zpow_eq ht L) σ) w =
      extendMap K (Export.crossingMap
        (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
        (fun i => (s ^ L) ^ C.d i) ρ σ w) := by
  rw [← Export.crossingMap_eq_braiding (t ^ L) _ _ hw]
  refine crossingMap_extendScalars K (map_zpow_eq ht L) hρ hσ (fun x y => ?_) (fun i => ?_) w
  · have h : Units.map (algebraMap k K : k →* K) (s ^ (L * C.scaledWeightForm x y / C.index)) =
        (t ^ L) ^ C.scaledWeightForm x y := by
      rw [map_zpow, ← ht, ← zpow_mul, ← zpow_mul, Int.mul_ediv_cancel' (hL x y)]
    exact congrArg Units.val h
  · rw [map_pow, map_zpow_eq ht]

/-- A linear map over `k` whose extension is the braiding for the root `t ^ L` of `q` is the product
formula with the scalars `q^(x, y) = s ^ (L (x, y))`, and conversely. -/
theorem distrib_comp_baseChange_eq_iff (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ)
    (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y)
    (ht : t ^ C.index = Units.map (algebraMap k K : k →* K) s) {w : List I}
    (hw : C.IsLongestWord w) {f : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    (AlgebraTensorModule.distribBaseChange k K W V).toLinearMap ∘ₗ f.baseChange K =
        braiding C (t ^ L) (extendScalars K (map_zpow_eq ht L) ρ)
            (extendScalars K (map_zpow_eq ht L) σ) w ∘ₗ
          (AlgebraTensorModule.distribBaseChange k K V W).toLinearMap ↔
      f = Export.crossingMap (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
        (fun i => (s ^ L) ^ C.d i) ρ σ w := by
  rw [braiding_extendScalars hρ hσ hL ht hw]
  have e (g : V ⊗[k] W →ₗ[k] W ⊗[k] V) : extendMap K g ∘ₗ
      (AlgebraTensorModule.distribBaseChange k K V W).toLinearMap =
      (AlgebraTensorModule.distribBaseChange k K W V).toLinearMap ∘ₗ g.baseChange K := by
    ext
    simp [extendMap]
  rw [e]
  refine ⟨fun h => LinearMap.baseChangeHom_injective k _ K (LinearMap.ext fun x =>
    (AlgebraTensorModule.distribBaseChange k K W V).injective (LinearMap.congr_fun h x)),
    fun h => by rw [h]⟩

/-- A unit of an algebraically closed field has a root of the order of the determinant of the Cartan
matrix of a datum of finite type. -/
theorem exists_zpow_index_eq [IsAlgClosed K] (hC : C.IsFiniteType) (u : Kˣ) :
    ∃ t : Kˣ, t ^ C.index = u := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (C.index_pos hC).le
  have hn0 : n ≠ 0 := fun h => (C.index_pos hC).ne' (by rw [hn, h]; rfl)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : K) (Nat.pos_of_ne_zero hn0)
  refine ⟨Units.mk0 z fun h => u.ne_zero (by rw [← hz, h, zero_pow hn0]), Units.ext ?_⟩
  rw [hn]
  simpa using hz

/-- The extension of a linear map to the algebraic closure is the braiding for every root `t ^ L` of
`q`, where `t ^ D = s`, exactly when the map is the product formula with the scalars
`q^(x, y) = s ^ (L (x, y))`. -/
theorem forall_distrib_comp_baseChange_eq_iff (hC : C.IsFiniteType) (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) (hL : ∀ x y, C.index ∣ L * C.scaledWeightForm x y) {w : List I}
    (hw : C.IsLongestWord w) {f : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    (∀ (t : (AlgebraicClosure k)ˣ)
      (ht : t ^ C.index =
        Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) s),
      (AlgebraTensorModule.distribBaseChange k (AlgebraicClosure k) W V).toLinearMap ∘ₗ
          f.baseChange (AlgebraicClosure k) =
        braiding C (t ^ L) (extendScalars _ (map_zpow_eq ht L) ρ)
            (extendScalars _ (map_zpow_eq ht L) σ) w ∘ₗ
          (AlgebraTensorModule.distribBaseChange k (AlgebraicClosure k) V W).toLinearMap) ↔
      f = Export.crossingMap (fun x y => ((s ^ (L * C.scaledWeightForm x y / C.index) : kˣ) : k))
        (fun i => (s ^ L) ^ C.d i) ρ σ w := by
  refine ⟨fun h => ?_, fun h t ht => (distrib_comp_baseChange_eq_iff hρ hσ hL ht hw).2 h⟩
  obtain ⟨t, ht⟩ := exists_zpow_index_eq (C := C) hC
    (Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) s)
  exact (distrib_comp_baseChange_eq_iff hρ hσ hL ht hw).1 (h t ht)

end Root

section Index

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k] {s : kˣ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- At `q = s ^ D`, `D` the determinant of the Cartan matrix, the product formula with the scalars
`s ^ (D (x, y))` is the braiding of the restricted quantum group. -/
theorem crossingMap_index (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w) :
    Export.crossingMap (fun x y => ((s ^ (C.index * C.scaledWeightForm x y / C.index) : kˣ) : k))
      (fun i => (s ^ C.index) ^ C.d i) ρ σ w = braiding C s ρ σ w := by
  simp only [Int.mul_ediv_cancel_left _ (C.index_pos hC).ne']
  exact Export.crossingMap_eq_braiding s ρ σ hw

/-- For `L = D` the extension of a linear map to the algebraic closure is the braiding for every
root `t ^ D` of `q`, where `t ^ D = s`, exactly when the map is the braiding at `s`. -/
theorem forall_distrib_comp_baseChange_index_iff [Module.Finite k V] [Module.Finite k W]
    (hC : C.IsFiniteType) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) {f : V ⊗[k] W →ₗ[k] W ⊗[k] V} :
    (∀ (t : (AlgebraicClosure k)ˣ)
      (ht : t ^ C.index =
        Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k) s),
      (AlgebraTensorModule.distribBaseChange k (AlgebraicClosure k) W V).toLinearMap ∘ₗ
          f.baseChange (AlgebraicClosure k) =
        braiding C (t ^ C.index) (extendScalars _ (map_zpow_eq ht C.index) ρ)
            (extendScalars _ (map_zpow_eq ht C.index) σ) w ∘ₗ
          (AlgebraTensorModule.distribBaseChange k (AlgebraicClosure k) V W).toLinearMap) ↔
      f = braiding C s ρ σ w := by
  rw [forall_distrib_comp_baseChange_eq_iff hC hρ hσ (fun _ _ => dvd_mul_right _ _) hw,
    crossingMap_index hC hw]

end Index

section Maximal

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Module.Finite k V]
  [Module.Finite k W]

/-- The braiding sends `m ⊗ u` to `q^(x, y) u ⊗ m`, for `m` of a weight `x` with no other weight of
its representation above it and `u` of weight `y`: only the diagonal factor acts. -/
theorem braiding_apply_tmul_of_maximal {s : kˣ}
    {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
    {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}
    (hC : C.IsFiniteType) (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) {x y : I → ℤ} {m : V} {u : W} (hm : m ∈ weightSpace ρ x)
    (hu : u ∈ weightSpace σ y)
    (hmax : ∀ z : I → ℤ, weightSpace ρ z ≠ ⊥ →
      z - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → z = x) :
    braiding C s ρ σ w (m ⊗ₜ[k] u) = ((s ^ C.scaledWeightForm x y : kˣ) : k) • (u ⊗ₜ[k] m) := by
  have e := Checks.BraidElements.rMatrixAlong_apply_sub_mem hC hρ hσ hw.1 hm hu
  rw [higherPart_eq_bot_of_maximal hC W hmax, Submodule.mem_bot, sub_eq_zero] at e
  rw [RestrictedUq.braiding, rMatrix_eq_rMatrixAlong s _ _ hw, LinearMap.comp_apply, e, map_smul]
  rfl

end Maximal

end Tilting.IsRibbonStructure
