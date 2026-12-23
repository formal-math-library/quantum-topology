import Canon.Lemmas.MainEquivalence.Doubled.OrbitFunctions
import Canon.Lemmas.MainEquivalence.Doubled.PolynomialMaps
import Canon.Lemmas.MainEquivalence.LinearFunctions.DualVectors
import Canon.Lemmas.MainEquivalence.ParabolicComodules.FunctionMaps
import Canon.Lemmas.SatakeTheory.Existence.Duals.ChevalleyDual

/-!
# Maps of representations of the stabiliser of an open orbit

Let a reductive group act linearly on an affine space, with an open orbit that is the complement of
the zeros of an equation, and let `P` be the stabiliser of a point of it.  Maps of representations
of the group that only `P` has to respect are polynomials in the coordinates, after a twist by a
power of the equation.

## Main results

* `MainEquivalence.IsOpenOrbit.exists_antipode_orbitMap_eq`: the coefficients of forms that `P`
  keeps.
* `MainEquivalence.IsOpenOrbit.exists_map_tensorPow`: the equation is a polynomial.
* `MainEquivalence.IsOpenOrbit.exists_map_comp_vectorMul`: maps of representations of `P`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory HopfAlgebra SatakeTheory.DerivedFoundations BraidRep FDComod
open scoped TensorProduct

namespace MainEquivalence

variable {k H P : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing P] [HopfAlgebra k P]
  {π : H →ₐc[k] P} {ζ : H →ₐc[k] AddMonoidAlgebra k ℤ} {V W : FDComod.{u, u} k H} {a b : ℤ}

/-- The coefficients of a character. -/
theorem coeffMap_eq_smul {x : H} {y : V} (hV : V.coact y = y ⊗ₜ x) (τ : V →ₗ[k] k) :
    coeffMap V τ y = τ y • x := by
  rw [coeffMap_apply, hV, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

/-- A character has one weight. -/
theorem exists_weightSpace_of_isGroupLikeElem {x : H} (hx : IsGroupLikeElem k x)
    (hV : ∀ y : V, V.coact y = y ⊗ₜ x) : ∃ d : ℤ, weightSpace ζ V d = ⊤ := by
  obtain ⟨d, hd⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 (hx.map ζ)
  refine ⟨d, eq_top_iff.2 fun y _ => ?_⟩
  rw [mem_weightSpace, hV, LinearMap.lTensor_tmul]
  exact congrArg (y ⊗ₜ ·) hd.symm

/-- Products of representations of one weight have one weight. -/
theorem weightSpace_tensorObj_eq_top (hV : weightSpace ζ V a = ⊤) (hW : weightSpace ζ W b = ⊤) :
    weightSpace ζ (V ⊗ W : FDComod k H) (a + b) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  induction y using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
  | tmul v w => exact tmul_mem_weightSpace_tensorObj ζ (hV ▸ trivial) (hW ▸ trivial)

/-- The dual of a representation of one weight has the opposite weight. -/
theorem exists_exactPairing_weightSpace_eq_top (hV : weightSpace ζ V a = ⊤) :
    ∃ (D : FDComod.{u, u} k H) (_ : ExactPairing V D), weightSpace ζ D (-a) = ⊤ := by
  obtain ⟨D, p, e, he⟩ := SatakeTheory.exists_exactPairing_dual V
  refine ⟨D, p, eq_top_iff.2 fun x _ => ?_⟩
  have h₁ (y : AddMonoidAlgebra k ℤ) : (antipode k y).coeff (-a) = y.coeff a := by
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single n b =>
      rw [AddMonoidAlgebra.antipode_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      simp only [neg_inj, CommSemiring.antipode_eq_id, LinearMap.id_apply]
  have h₂ : weightFunctional ζ (-a) ∘ₗ antipode k = weightFunctional ζ a :=
    LinearMap.ext fun h => (congrArg (fun y => AddMonoidAlgebra.coeff y (-a))
      (Hopf.bialgHom_antipode ζ h)).trans (h₁ _)
  have h : act (weightFunctional ζ (-a)) D x = x := e.injective (LinearMap.ext fun m => by
    rw [he, h₂, act_weightFunctional_eq ζ V (hV ▸ Submodule.mem_top : m ∈ weightSpace ζ V a),
      if_pos rfl])
  exact h ▸ act_weightFunctional_mem ζ D (-a) x

/-- The coefficients of a form that the subgroup keeps are constant on it. -/
theorem map_coeffMap_restrictedForm (e : (corestrict π.toCoalgHom).obj V ⟶ 𝟙_ _) (n : V) :
    π (coeffMap V (restrictedForm e) n) = algebraMap k P (restrictedForm e n) := by
  have h : restrictedForm e n ⊗ₜ[k] (1 : P) = (restrictedForm e).rTensor P
      (π.toCoalgHom.toLinearMap.lTensor V (V.coact n)) := LinearMap.congr_fun (Hom.comm e) n
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.lid_tmul, h, coeffMap_apply]
  induction V.coact n using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => exact map_smul π _ _

section Equation

variable {R : Type u} [CommRing R] [Algebra k R] {c : AffineCoaction k H R} {v : R →ₐ[k] k} {r : R}
  {x : H}

/-- The equation of the complement of an orbit, on the orbit. -/
theorem orbitMap_eq_smul (hr : c.coact r = antipode k x ⊗ₜ r) :
    orbitMap c v r = v r • antipode k x := by
  change Algebra.TensorProduct.productMap (AlgHom.id k H) ((Algebra.ofId k H).comp v)
    (c.coact r) = _
  rw [hr, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rfl

/-- The equation of the complement is not zero at a point of the orbit. -/
theorem IsOpenOrbit.apply_ne_zero (hv : IsOpenOrbit c v π (Ideal.span {r})) : v r ≠ 0 := fun h => by
  have := hv.map_eq_top
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at this
  exact this.ne_zero h

/-- **The coefficients of a form that the stabiliser keeps** are functions on the affine scheme,
after a twist by a power of the equation. -/
theorem IsOpenOrbit.exists_antipode_orbitMap_eq (hv : IsOpenOrbit c v π (Ideal.span {r}))
    (hr : c.coact r = antipode k x ⊗ₜ r) (e : (corestrict π.toCoalgHom).obj V ⟶ 𝟙_ _) :
    ∃ n₀, ∀ n ≥ n₀, ∀ y, ∃ q,
      antipode k (orbitMap c v q) = coeffMap V (restrictedForm e) y * x ^ n := by
  obtain ⟨f, hf⟩ := exists_hom_functionComodule_of_form (map_coeffMap_restrictedForm e)
  let b := Module.finBasis k V
  choose m q hq using fun i => hv.exists_orbitMap_eq (Comod.Hom.toLinearMap f (b i)).2
  refine ⟨Finset.univ.sup m, fun n hn y => ?_⟩
  let S : V →ₗ[k] H := LinearMap.mulRight k (x ^ n) ∘ₗ coeffMap V (restrictedForm e)
  have h (i) : S (b i) ∈ LinearMap.range (antipode k ∘ₗ (orbitMap c v).toLinearMap) := by
    refine ⟨(v r)⁻¹ ^ n • (r ^ (n - m i) * q i), ?_⟩
    have hi : m i ≤ n := (Finset.le_sup (Finset.mem_univ i)).trans hn
    have h₁ : orbitMap c v ((v r)⁻¹ ^ n • (r ^ (n - m i) * q i)) =
        antipode k (x ^ n * coeffMap V (restrictedForm e) (b i)) := by
      rw [map_smul, map_mul, hq, map_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi,
        orbitMap_eq_smul hr, smul_pow, smul_mul_assoc, smul_smul, ← mul_pow,
        inv_mul_cancel₀ hv.apply_ne_zero, one_pow, one_smul, antipode_mul_distrib, ← hf]
      exact congrArg (· * _) (map_pow (antipodeAlgHom k H) x n).symm
    refine (congrArg (antipode k) h₁).trans ((Hopf.antipode_antipode_of_comm _).trans ?_)
    exact mul_comm _ _
  have h' : (⊤ : Submodule k V) ≤
      (LinearMap.range (antipode k ∘ₗ (orbitMap c v).toLinearMap)).comap S :=
    b.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 h)
  exact h' Submodule.mem_top

end Equation

variable {I : Type} [Fintype I] {c : AffineCoaction k H (MvPolynomial I k)}
  {v : MvPolynomial I k →ₐ[k] k} {J : FDComod.{u, u} k H} {b : Module.Basis I k J} {w : I → I → H}
  (hb : ∀ p, J.coact (b p) = ∑ q, b q ⊗ₜ w q p)
  (hc : ∀ p, c.coact (.X p) = ∑ q, antipode k (w q p) ⊗ₜ .X q)
  {j : (corestrict π.toCoalgHom).obj J ⟶ 𝟙_ _} (hj : ∀ p, restrictedForm j (b p) = v (.X p))
  {t : ℤ} (ht : t ≠ 0) (hJ : weightSpace ζ J t = ⊤)
  (hH : ∀ M : FDComod.{u, u} k H, IsActSemisimple M) {r : MvPolynomial I k}
  (hv : IsOpenOrbit c v π (Ideal.span {r})) {x : H} (hx : IsGroupLikeElem k x)
  (hr : c.coact r = antipode k x ⊗ₜ r)

include hb hc hj ht hJ hH hv hx hr

/-- **The equation of the complement of an open orbit** is a product of linear functions. -/
theorem IsOpenOrbit.exists_map_tensorPow {L : FDComod.{u, u} k H}
    (hL : ∀ y : L, L.coact y = y ⊗ₜ x) (τ : (corestrict π.toCoalgHom).obj L ⟶ 𝟙_ _) :
    ∃ (s : ℕ) (g : L ⟶ tensorPow J s),
      (corestrict π.toCoalgHom).map g ≫ functionPower _ j s = τ := by
  obtain ⟨d, hd⟩ := exists_weightSpace_of_isGroupLikeElem (ζ := ζ) hx hL
  refine exists_map_comp_functionPower hb hc hj ht hJ hH hd fun y =>
    ⟨(restrictedForm τ y * (v r)⁻¹) • r, ?_⟩
  rw [map_smul, map_smul, orbitMap_eq_smul hr, map_smul, Hopf.antipode_antipode_of_comm,
    coeffMap_eq_smul (hL y), smul_smul, inv_mul_cancel_right₀ hv.apply_ne_zero]

/-- **Maps of representations of the stabiliser of an open orbit** are polynomials in linear
functions, after a twist by a power of the equation of the complement. -/
theorem IsOpenOrbit.exists_map_comp_vectorMul {V V' : FDComod.{u, u} k H} {a a' : ℤ}
    (hV : weightSpace ζ V a = ⊤) (hV' : weightSpace ζ V' a' = ⊤)
    (f : (corestrict π.toCoalgHom).obj V ⟶ (corestrict π.toCoalgHom).obj V') :
    ∃ n₀, ∀ n ≥ n₀, ∀ {L : FDComod.{u, u} k H} (_ : ∀ y : L, L.coact y = y ⊗ₜ (x ^ n))
      (τ : (corestrict π.toCoalgHom).obj L ⟶ 𝟙_ _), ∃ (s : ℕ)
        (g : (V ⊗ L : FDComod k H) ⟶ V' ⊗ tensorPow J s), (corestrict π.toCoalgHom).map g ≫
          vectorMul _ (𝟙 _) (functionPower _ j s) = vectorMul _ f τ := by
  obtain ⟨D, p, hD⟩ := exists_exactPairing_weightSpace_eq_top hV'
  let F := corestrict π.toCoalgHom
  let e := dualFunction F D f
  obtain ⟨n₀, h⟩ := hv.exists_antipode_orbitMap_eq hr e
  refine ⟨n₀, fun n hn L hL τ => ?_⟩
  obtain ⟨d, hd⟩ := exists_weightSpace_of_isGroupLikeElem (ζ := ζ) (hx.pow (n := n)) hL
  have h' (y) : ∃ q, antipode k (orbitMap c v q) =
      coeffMap ((D ⊗ V) ⊗ L : FDComod k H) (restrictedForm (functionMul F e τ)) y := by
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add y z hy hz =>
      obtain ⟨q, hq⟩ := hy
      obtain ⟨q', hq'⟩ := hz
      exact ⟨q + q', by rw [map_add, map_add, map_add, hq, hq']⟩
    | tmul y l =>
      obtain ⟨q, hq⟩ := h n hn y
      refine ⟨restrictedForm τ l • q, ?_⟩
      rw [map_smul, map_smul, hq]
      refine Eq.trans ?_ (coeffMap_tensor _ _ (restrictedForm e) (restrictedForm τ) y l).symm
      rw [coeffMap_eq_smul (hL l), mul_smul_comm]
  obtain ⟨s, g, hg⟩ := exists_map_comp_functionPower hb hc hj ht hJ hH
    (weightSpace_tensorObj_eq_top (weightSpace_tensorObj_eq_top hD hV) hd) h'
  obtain ⟨g', hg'⟩ := exists_map_comp_vectorMul_eq hg
  exact ⟨s, g', hg'⟩

end MainEquivalence

end
