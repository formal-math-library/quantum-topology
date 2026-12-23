/-
Central group-like elements of the `h`-adic quantum group, and the antipode of its Drinfeld
element.
-/
import Canon.Lemmas.Hadic.CentralGroupLike
import Canon.Lemmas.Hadic.DrinfeldGroupLike
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.Lie.PrimitiveTensors
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.QuantumGroup.RMatrix.OppositeForm
import Canon.Lemmas.QuantumGroup.RMatrix.VectorValues
import Canon.Lemmas.Hadic.Antipode
import Canon.Lemmas.RootSystem.LongestWords
import Canon.Lemmas.RootSystem.SmallRank
import Canon.QuantumGroup.UhUniversalRMatrix

/-!
# Central group-like elements of `U_h(𝔤)` and the antipode of the Drinfeld element

Let `𝔤` be a finite-dimensional Lie algebra over a field `K` of characteristic zero with
Chevalley generators of the matrix of a Cartan datum `C` of finite type, and `U_h(𝔤)` the algebra
`UhB K C t` at a parameter `t` with nonzero constant term.

* A central group-like element of `U_h(𝔤)` that is `1` modulo `h` is `1`
  (`QuantumGroup.UhB.eq_one_of_comul_eq_tmul_of_central`): the algebra is `U(𝔤)[[h]]`, its
  coproduct is the one of `U(𝔤)` modulo `h`, and `𝔤` has trivial centre
  (`Hadic.FormalSeries.eq_one_of_comul_eq_tmul_of_central`).
* The element `D Θ⁻¹` is `1` modulo `h` (`QuantumGroup.UhB.exists_rMatrixOp_eq_one_add_X_smul`).
* For a universal R-matrix `R` that is `1` modulo `h`, with Drinfeld element `u`, and a
  group-like element `c` that is `1` modulo `h` with `c x = S²(x) c`, the element
  `u⁻¹ S(u) c²` is central, group-like and `1` modulo `h`, hence `1`
  (`QuantumGroup.UhB.drinfeldInverse_mul_antipode_drinfeldElement_mul_mul`).
* Then `c² S(u) = u` (`QuantumGroup.UhB.mul_mul_antipode_drinfeldElement`), so that `S(u) c`
  satisfies the laws of a ribbon element, with `c` as its balanced element.
* For `𝔰𝔩₂`, `K⁻¹ x = S²(x) K⁻¹` (`QuantumGroup.UhB.K_inv_mul_typeA_one`), and at `v = e^{h/2}`,
  with `c = K⁻¹`: `S(u) = u K²` (`QuantumGroup.UhB.antipode_drinfeldElement_typeA_one`).

`LieAlgebra.Sl2Chevalley.basisFin` is the family of Chevalley generators of `𝔰𝔩₂` on the index
set `Fin 1` of the Cartan datum of type `A₁`: its Cartan matrix is that of the datum
(`LieAlgebra.Sl2Chevalley.basisFin_A`) and the Killing form has the value `8` on its coroot
(`LieAlgebra.Sl2Chevalley.killingForm_basisFin_h`).
-/

open PowerSeries
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra

section RMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The element `D Θ⁻¹` of the completed tensor square of `UhB k C t` is `1` modulo `h`, along
every word. -/
theorem exists_rMatrixOp_eq_one_add_X_smul (hC : C.IsFiniteType) (w : List I) :
    ∃ Y : Hadic.completedTensor k (UhB k C t) (UhB k C t),
      rMatrixOp k C t hC w = 1 + (X : k⟦X⟧) • Y := by
  apply Hadic.exists_eq_one_add_X_smul_of_mk_one
  rw [rMatrixOp_eq_mul_completedTensorComm_map_quasi, completedTensorComm_map_quasi, map_mul,
    map_list_prod, List.map_ofFn, rMatrix.cartan, mul_smul, Hadic.mk_one_exp_X_smul, one_mul]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hx
  obtain ⟨y, hy⟩ := exists_q_pow_sub_inv_smul_eq k t (C.d (w.get r))
    (Hadic.tmul k (negRootVector k C t w r) (posRootVector k C t w r))
  rw [Function.comp_apply, hy]
  exact Hadic.mk_one_qExp_X_smul k _ (isUnit_prod_sum_range_q_pow k t _) y

end RMatrix

section Rigidity

variable {I : Type*} [DecidableEq I] [Fintype I] (K : Type*) [Field K] [CharZero K]
  [Algebra ℚ K] (C : CartanDatum I) (t : K⟦X⟧) {g : Type*} [LieRing g] [LieAlgebra K g]
  [FiniteDimensional K g] {𝔥 : LieSubalgebra K g} (b : LieAlgebra.Basis I 𝔥)

/-- **A central group-like element of `U_h(𝔤)` that is `1` modulo `h` is `1`.**  Here `𝔤` is a
finite-dimensional Lie algebra over a field of characteristic zero with Chevalley generators of
the matrix of a Cartan datum `C` of finite type with a longest reduced word, and the parameter
`t` has nonzero constant term. -/
theorem eq_one_of_comul_eq_tmul_of_central (hC : C.IsFiniteType) (ht : constantCoeff t ≠ 0)
    (w : List I) (hw : C.IsLongestWord w) (hb : ∀ i j, b.A i j = C.cartan j i)
    {z : UhB K C t} (hz : comul K C t z = Hadic.tmul K z z) (hc : ∀ a, z * a = a * z)
    (h1 : ∃ y : UhB K C t, z = 1 + (X : K⟦X⟧) • y) : z = 1 := by
  obtain ⟨ψ, hψE, hψF, -⟩ := exists_algEquiv_formalSeries K C t b hC ht w hw hb
  have hkill : LieAlgebra.IsKilling K g := b.isKilling C hb hC
  let Δ' : Hadic.FormalSeries (UniversalEnvelopingAlgebra K g) →ₐ[K⟦X⟧]
      Hadic.completedTensor K (Hadic.FormalSeries (UniversalEnvelopingAlgebra K g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra K g)) :=
    (Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom).comp
      ((comul K C t).comp ψ.symm.toAlgHom)
  have hΔ' : ∀ u, Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom (comul K C t u) =
      Δ' (ψ u) := fun u => by
    change _ = Hadic.completedTensorMap K ψ.toAlgHom ψ.toAlgHom (comul K C t (ψ.symm (ψ u)))
    rw [AlgEquiv.symm_apply_apply]
  have h0 := coeff_zero_tensorSquare_comul_ι C t b ψ hψE hψF Δ' hΔ'
  have hg : ∀ x : g, (∀ y : g, ⁅x, y⁆ = 0) → x = 0 := fun x hx => by
    have h2 : x ∈ (LieAlgebra.ad K g).ker := by
      rw [LieHom.mem_ker]
      ext y
      rw [LieAlgebra.ad_apply, hx, LinearMap.zero_apply]
    rw [LieAlgebra.ad_ker_eq_bot_of_hasTrivialRadical K g] at h2
    exact (LieSubmodule.mem_bot _).mp h2
  have key := Hadic.FormalSeries.eq_one_of_comul_eq_tmul_of_central Δ' h0
    (ι_injective_of_isKilling K g) hg (Z := ψ z)
    (by
      rw [← hΔ', hz, Hadic.completedTensorMap_tmul]
      rfl)
    (fun a => by
      obtain ⟨a', rfl⟩ := ψ.surjective a
      rw [← map_mul, ← map_mul, hc])
    (by
      obtain ⟨y, rfl⟩ := h1
      rw [map_add, map_one, map_smul, map_add, Hadic.FormalSeries.toPowerSeries_smul, map_X,
        map_add, map_one, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_zero_X_mul,
        add_zero])
  exact ψ.injective (key.trans (map_one ψ).symm)

/-- **The antipode of the Drinfeld element of `U_h(𝔤)`.**  Let `R` be a universal R-matrix of
`U_h(𝔤)` that is `1` modulo `h`, with Drinfeld element `u = ∑ S(R₂) R₁`, and `c` a group-like
element that is `1` modulo `h` with `c x = S²(x) c` for all `x`.  Then `u⁻¹ S(u) c² = 1`, that
is `S(u) = u c⁻²`: the element `u⁻¹ S(u) c²` is central, group-like and `1` modulo `h`. -/
theorem drinfeldInverse_mul_antipode_drinfeldElement_mul_mul (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (w : List I) (hw : C.IsLongestWord w)
    (hb : ∀ i j, b.A i j = C.cartan j i)
    {R : Hadic.completedTensor K (UhB K C t) (UhB K C t)}
    (hR : Hadic.IsUniversalRMatrix K (comul K C t) R)
    (hR1 : ∃ Y : Hadic.completedTensor K (UhB K C t) (UhB K C t), R = 1 + (X : K⟦X⟧) • Y)
    {c : UhB K C t} (hcΔ : comul K C t c = Hadic.tmul K c c)
    (hcS : ∀ x, c * x = antipode K C t (antipode K C t x) * c)
    (hc1 : ∃ y : UhB K C t, c = 1 + (X : K⟦X⟧) • y) :
    Hadic.drinfeldInverse K (antipode K C t) R *
        antipode K C t (Hadic.drinfeldElement K (antipode K C t) R) * c * c = 1 := by
  have hS := isAntipode_antipode K C t
  refine eq_one_of_comul_eq_tmul_of_central K C t b hC ht w hw hb ?_ (fun a => ?_) ?_
  · rw [map_mul, map_mul, hR.comul_drinfeldInverse_mul_antipode K hS, hcΔ,
      Hadic.tmul_mul_tmul, Hadic.tmul_mul_tmul]
  · rw [mul_assoc, mul_assoc, hcS a, ← mul_assoc c, hcS, mul_assoc (antipode K C t _),
      ← mul_assoc, ← mul_assoc,
      hR.drinfeldInverse_mul_antipode_mul_antipode_four K hS a]
    simp only [mul_assoc]
  · apply Hadic.exists_eq_one_add_X_smul_of_mk_one
    obtain ⟨y, rfl⟩ := hc1
    rw [map_mul, map_mul, hR.mk_one_drinfeldInverse_mul_antipode K hS hR1,
      Hadic.mk_one_one_add_X_smul, mul_one, mul_one]

/-- **The balanced element of `U_h(𝔤)`.**  Let `R` be a universal R-matrix of `U_h(𝔤)` that is
`1` modulo `h`, with Drinfeld element `u`, and `c` a group-like element that is `1` modulo `h`
with `c x = S²(x) c` for all `x`.  Then `c² S(u) = u`: the hypothesis of the laws of the ribbon
element `S(u) c` in `Canon.Lemmas.Hadic.RibbonLaws`. -/
theorem mul_mul_antipode_drinfeldElement (hC : C.IsFiniteType)
    (ht : constantCoeff t ≠ 0) (w : List I) (hw : C.IsLongestWord w)
    (hb : ∀ i j, b.A i j = C.cartan j i)
    {R : Hadic.completedTensor K (UhB K C t) (UhB K C t)}
    (hR : Hadic.IsUniversalRMatrix K (comul K C t) R)
    (hR1 : ∃ Y : Hadic.completedTensor K (UhB K C t) (UhB K C t), R = 1 + (X : K⟦X⟧) • Y)
    {c : UhB K C t} (hcΔ : comul K C t c = Hadic.tmul K c c)
    (hcS : ∀ x, c * x = antipode K C t (antipode K C t x) * c)
    (hc1 : ∃ y : UhB K C t, c = 1 + (X : K⟦X⟧) • y) :
    c * c * antipode K C t (Hadic.drinfeldElement K (antipode K C t) R) =
      Hadic.drinfeldElement K (antipode K C t) R := by
  have hS := isAntipode_antipode K C t
  have key := drinfeldInverse_mul_antipode_drinfeldElement_mul_mul K C t b hC ht w hw hb hR hR1
    hcΔ hcS hc1
  have hcomm := hR.mul_antipode_drinfeldElement K hS hcS
  calc c * c * antipode K C t (Hadic.drinfeldElement K (antipode K C t) R)
      = antipode K C t (Hadic.drinfeldElement K (antipode K C t) R) * c * c := by
        rw [mul_assoc, hcomm, ← mul_assoc, hcomm]
    _ = Hadic.drinfeldElement K (antipode K C t) R *
          (Hadic.drinfeldInverse K (antipode K C t) R *
            antipode K C t (Hadic.drinfeldElement K (antipode K C t) R) * c * c) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
          hR.drinfeldElement_mul_drinfeldInverse K hS, one_mul]
    _ = Hadic.drinfeldElement K (antipode K C t) R := by rw [key, mul_one]

end Rigidity

end UhB

end QuantumGroup

namespace LieAlgebra

namespace Sl2Chevalley

variable (K : Type*) [Field K] [CharZero K]

/-- The Chevalley generators `h`, `e`, `f` of `sl₂` indexed by `Fin 1`, with the Cartan matrix
`(2)`: the family `LieAlgebra.Sl2Chevalley.basis` on the index set of the Cartan datum of type
`A₁`. -/
def basisFin : LieAlgebra.Basis (Fin 1) (cartan K) where
  A := Matrix.of fun _ _ => 2
  h := fun _ => h K
  e := fun _ => e K
  f := fun _ => f K
  cartan_eq_lieSpan := by rw [cartan, Set.range_const, Set.range_const]
  span_ef := by
    have h := lieSpan_e_f K
    rwa [Set.range_const, Set.range_const] at h ⊢
  linInd := by
    rw [linearIndependent_unique_iff]
    exact h_ne_zero K
  nondegen := by
    apply Matrix.nondegenerate_of_det_ne_zero
    rw [Matrix.det_unique, Matrix.of_apply]
    norm_num
  sl2 _ := (basis K).sl2 ()
  lie_h_h _ _ := lie_self _
  lie_h_e _ _ := (basis K).lie_h_e () ()
  lie_h_f _ _ := (basis K).lie_h_f () ()
  lie_e_f_ne i j hij := absurd (Subsingleton.elim i j) hij

/-- The Cartan matrix of the Chevalley generators `h`, `e`, `f` of `sl₂` is that of the Cartan
datum of type `A₁`. -/
theorem basisFin_A (i j : Fin 1) :
    (basisFin K).A i j = (QuantumGroup.CartanDatum.typeA 1).cartan j i := by
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [(QuantumGroup.CartanDatum.typeA 1).cartan_diag]
  rfl

/-- `κ(h, h) = 8` for the Killing form `κ` of `sl₂` and the coroot `h` of its Chevalley
generators. -/
theorem killingForm_basisFin_h (i : Fin 1) :
    killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K) ((basisFin K).h i) ((basisFin K).h i) =
      8 := by
  change killingForm K (LieAlgebra.SpecialLinear.sl (Fin 2) K) (h K) (h K) = 8
  rw [killingForm_eq, LinearMap.smul_apply, LinearMap.smul_apply, traceForm_h_h]
  norm_num

end Sl2Chevalley

end LieAlgebra

namespace QuantumGroup

namespace UhB

section SlTwo

/-- `K⁻¹ x = S²(x) K⁻¹` in `U_h(𝔰𝔩₂)`: conjugation by `K⁻¹` is the square of the antipode. -/
theorem K_inv_mul_typeA_one (k : Type*) [CommRing k] [Algebra ℚ k] (t : k⟦X⟧)
    (x : UhB k (CartanDatum.typeA 1) t) :
    (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
        UhB k (CartanDatum.typeA 1) t) * x =
      antipode k (CartanDatum.typeA 1) t (antipode k (CartanDatum.typeA 1) t x) *
        (((K k (CartanDatum.typeA 1) t 0)⁻¹ : (UhB k (CartanDatum.typeA 1) t)ˣ) :
          UhB k (CartanDatum.typeA 1) t) := by
  have h := antipode_antipode_eq_conj k (CartanDatum.typeA 1) t (K k (CartanDatum.typeA 1) t 0)
    (fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have := K_mul_E k (CartanDatum.typeA 1) t 0 0
      rw [(CartanDatum.typeA 1).cartan_diag] at this
      exact this)
    (fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have := K_mul_F k (CartanDatum.typeA 1) t 0 0
      rw [(CartanDatum.typeA 1).cartan_diag] at this
      exact this)
    (fun i => (K_commute_H k (CartanDatum.typeA 1) t 0 i).eq) x
  rw [h, mul_assoc, mul_assoc, Units.mul_inv, mul_one]

variable (k : Type*) [Field k] [Algebra ℚ k]

/-- **The antipode of the Drinfeld element of `U_h(𝔰𝔩₂)`.**  `S(u) = u K²` for the Drinfeld
element `u = ∑ S(β) α` of the universal R-matrix, over a field of characteristic zero. -/
theorem antipode_drinfeldElement_typeA_one :
    antipode k (CartanDatum.typeA 1) (halfParameter k)
        (Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0])) =
      Hadic.drinfeldElement k (antipode k (CartanDatum.typeA 1) (halfParameter k))
          (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
            CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) *
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) *
        (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) := by
  have : CharZero k := algebraRat.charZero k
  have hhalf : IsUnit (algebraMap ℚ k (1 / 2)) :=
    (isUnit_iff_ne_zero.2 (by norm_num : (1 / 2 : ℚ) ≠ 0)).map (algebraMap ℚ k)
  have hS := isAntipode_antipode k (CartanDatum.typeA 1) (halfParameter k)
  have hR : Hadic.IsUniversalRMatrix k (comul k (CartanDatum.typeA 1) (halfParameter k))
      (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) :=
    isUniversalRMatrix_rMatrixOp_C k (CartanDatum.typeA 1) _ hhalf
      CartanDatum.isLongestWord_typeA_one
  have ht : constantCoeff (halfParameter k) ≠ 0 := by
    rw [halfParameter, constantCoeff_C]
    exact hhalf.ne_zero
  have hK1 : ∃ y : UhB k (CartanDatum.typeA 1) (halfParameter k),
      (((K k (CartanDatum.typeA 1) (halfParameter k) 0)⁻¹ :
          (UhB k (CartanDatum.typeA 1) (halfParameter k))ˣ) :
          UhB k (CartanDatum.typeA 1) (halfParameter k)) = 1 + (X : k⟦X⟧) • y :=
    Hadic.exists_eq_one_add_X_smul_of_mk_one k
      (map_K_inv_eq_one (CartanDatum.typeA 1) (halfParameter k)
        (Hadic.Truncation.mk k (UhB k (CartanDatum.typeA 1) (halfParameter k)) 1).toRingHom
        (fun z => Hadic.mk_one_X_smul k z) 0)
  have key := drinfeldInverse_mul_antipode_drinfeldElement_mul_mul k (CartanDatum.typeA 1)
    (halfParameter k) (LieAlgebra.Sl2Chevalley.basisFin k)
    CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 ht [0]
    CartanDatum.isLongestWord_typeA_one
    (LieAlgebra.Sl2Chevalley.basisFin_A k) hR
    (exists_rMatrixOp_eq_one_add_X_smul k (CartanDatum.typeA 1) (halfParameter k) _ [0])
    (comul_K_inv k (CartanDatum.typeA 1) (halfParameter k) 0)
    (K_inv_mul_typeA_one k (halfParameter k)) hK1
  have h1 := congrArg (fun y => Hadic.drinfeldElement k
      (antipode k (CartanDatum.typeA 1) (halfParameter k))
      (rMatrixOp k (CartanDatum.typeA 1) (halfParameter k)
        CartanDatum.typeA1_isFiniteType_and_isIndecomposable.1 [0]) * y *
    (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
      UhB k (CartanDatum.typeA 1) (halfParameter k)) *
    (K k (CartanDatum.typeA 1) (halfParameter k) 0 :
      UhB k (CartanDatum.typeA 1) (halfParameter k))) key
  simp only [mul_one] at h1
  rw [← h1]
  simp only [← mul_assoc]
  rw [hR.drinfeldElement_mul_drinfeldInverse k hS, one_mul]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end SlTwo

end UhB

end QuantumGroup
