/-
Extension of scalars respects the braiding and the twist.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedUnique
import Canon.Lemmas.StandardForms.SkeinBaseChange.Algebra.Hom
import Canon.StandardForms.SkeinBaseChange.GenericRibbon
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Extension of scalars is a ribbon functor

For an integral domain `k` with field of fractions `L` in which `2 ≠ 0` and `q` is not a root of
unity, extension of scalars carries a braiding and a twist with the values of data on highest
weight vectors to those with the values of the data carried to `L`: the highest weight vectors
after extension are spanned by those before it.

## Main results

* `StandardForms.SkeinBaseChange.μ_comp_extendScalars_map_braiding`: the braiding is respected.
* `StandardForms.SkeinBaseChange.extendScalars_map_twist`: the twist is respected.
* `StandardForms.SkeinBaseChange.genericExtension_braided`,
  `StandardForms.SkeinBaseChange.genericExtension_twist`: the same for the category at generic
  `q`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup
open scoped LaurentPolynomial

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] [IsDomain k] {q : kˣ}
  {L : Type u} [Field L] [Algebra k L] [IsFractionRing k L]

omit [IsDomain k] [IsFractionRing k L] in
/-- A scalar moves out of an extended vector as its image. -/
theorem one_tmul_smul {V : Type*} [AddCommGroup V] [Module k V] (c : k) (v : V) :
    (1 : L) ⊗ₜ[k] (c • v) = algebraMap k L c • ((1 : L) ⊗ₜ[k] v) := by
  rw [TensorProduct.tmul_smul, algebraMap_smul]

omit [IsDomain k] [IsFractionRing k L] in
/-- Two linear maps that agree on the vectors `1 ⊗ v` with `v` in a submodule agree on its
extension of scalars. -/
theorem eq_of_mem_baseChange {V N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup N]
    [Module L N] {P : Submodule k V} {A B : L ⊗[k] V →ₗ[L] N}
    (h : ∀ v ∈ P, A (1 ⊗ₜ[k] v) = B (1 ⊗ₜ[k] v)) {t : L ⊗[k] V} (ht : t ∈ P.baseChange L) :
    A t = B t := by
  rw [Submodule.baseChange_eq_span] at ht
  refine LinearMap.eqOn_span ?_ ht
  rintro _ ⟨v, hv, rfl⟩
  exact h v hv

omit [IsDomain k] [IsFractionRing k L] in
/-- Two bilinear maps that agree on the vectors `1 ⊗ v`, `1 ⊗ w` with `v`, `w` in two submodules
agree on their extensions of scalars. -/
theorem eq_of_mem_baseChange₂ {V W N : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [AddCommGroup N] [Module L N] {P : Submodule k V} {Q : Submodule k W}
    {A B : L ⊗[k] V →ₗ[L] L ⊗[k] W →ₗ[L] N}
    (h : ∀ v ∈ P, ∀ w ∈ Q, A (1 ⊗ₜ[k] v) (1 ⊗ₜ[k] w) = B (1 ⊗ₜ[k] v) (1 ⊗ₜ[k] w))
    {t : L ⊗[k] V} (ht : t ∈ P.baseChange L) {s : L ⊗[k] W} (hs : s ∈ Q.baseChange L) :
    A t s = B t s :=
  eq_of_mem_baseChange (A := A t) (B := B t)
    (fun w hw => eq_of_mem_baseChange (A := A.flip (1 ⊗ₜ[k] w)) (B := B.flip (1 ⊗ₜ[k] w))
      (fun v hv => h v hv w hw) ht) hs

omit [IsDomain k] in
/-- A highest weight vector of degree `x` of an extended object is a combination of the vectors
`1 ⊗ v` with `v` of degree `x` and killed by all `E_i^(1)`. -/
theorem mem_span_highest_of_forall_E (X : LusztigRep G k q) {x : Λ} {t : L ⊗[k] X.V}
    (ht : t ∈ (X.weight x).baseChange L)
    (hE : ∀ i, extendRep L X.ρ (RestrictedUq.E G.latticeDatum L _ i 1) t = 0) :
    t ∈ (X.weight x ⊓ LinearMap.ker (LinearMap.pi fun i =>
      X.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L := by
  classical
  have : Module.Flat k L := IsLocalization.flat L (nonZeroDivisors k)
  have hK : t ∈ (LinearMap.ker (LinearMap.pi fun i =>
      X.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L :=
    LinearMap.mem_baseChange_ker_pi L _ fun i => by rw [← extendRep_E]; exact hE i
  rw [← X.baseChange_proj_of_mem ht]
  refine baseChange_apply_mem L (fun v hv => Submodule.mem_inf.2 ⟨X.proj_mem x v, ?_⟩) hK
  simp only [LinearMap.mem_ker, LinearMap.pi_apply, funext_iff, Pi.zero_apply] at hv ⊢
  intro i
  have h1 := LinearMap.congr_fun (X.proj_comp_rho_E i 1 x) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
  rw [← h1, hv i, map_zero]

variable (D : RibbonDatum G k q) (h2 : (2 : L) ≠ 0)
  (hq : ∀ n : ℕ, n ≠ 0 → Units.map (algebraMap k L : k →* L) q ^ n ≠ 1)

include h2 hq

omit [IsDomain k] h2 in
/-- On a flat object a vector killed by all `E_i^(1)` is killed by all divided powers. -/
theorem rho_E_eq_zero_of_one (X : FreeLusztigRep G k q) {v : X.obj.V}
    (hv : ∀ i, X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v = 0) (i : I) {n : ℕ}
    (hn : n ≠ 0) : X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0 := by
  have : FaithfulSMul k L :=
    (faithfulSMul_iff_algebraMap_injective k L).2 (IsFractionRing.injective k L)
  exact X.obj.rho_E_apply_eq_zero_of_one (L := L) rfl hq (hv i) hn

omit [IsDomain k] in
/-- **Extension of scalars respects the braiding.** -/
theorem μ_comp_extendScalars_map_braiding [BraidedCategory (FreeLusztigRep G k q)]
    [BraidedCategory (FreeLusztigRep G L (Units.map (algebraMap k L : k →* L) q))]
    (hB : FreeLusztigRep.IsRMatrixBraiding D)
    (hB' : FreeLusztigRep.IsRMatrixBraiding (mapDatum (algebraMap k L) D))
    (X Y : FreeLusztigRep G k q) :
    Functor.LaxMonoidal.μ (extendScalars G q L) X Y ≫ (extendScalars G q L).map (β_ X Y).hom =
      (β_ ((extendScalars G q L).obj X) ((extendScalars G q L).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (extendScalars G q L) Y X := by
  refine FreeLusztigRep.hom_ext_tensor_of_isDomain h2 hq fun x t ht hE y s hs => ?_
  have ht' := mem_span_highest_of_forall_E X.obj ht hE
  change (β_ X Y).hom.hom.1.baseChange L
      ((AlgebraTensorModule.distribBaseChange k L X.obj.V Y.obj.V).symm (t ⊗ₜ[L] s)) =
    (AlgebraTensorModule.distribBaseChange k L Y.obj.V X.obj.V).symm
      ((β_ ((extendScalars G q L).obj X) ((extendScalars G q L).obj Y)).hom.hom.1 (t ⊗ₜ[L] s))
  have key : ∀ t' : L ⊗[k] X.obj.V, t' ∈ (X.obj.weight x ⊓ LinearMap.ker (LinearMap.pi fun i =>
        X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L →
      ∀ s' : L ⊗[k] Y.obj.V, s' ∈ (Y.obj.weight y).baseChange L →
      (β_ X Y).hom.hom.1.baseChange L
          ((AlgebraTensorModule.distribBaseChange k L X.obj.V Y.obj.V).symm (t' ⊗ₜ[L] s')) =
        (AlgebraTensorModule.distribBaseChange k L Y.obj.V X.obj.V).symm
          (((mapDatum (algebraMap k L) D).bicharacter x y : L) • (s' ⊗ₜ[L] t')) := by
    intro t' ht' s' hs'
    refine eq_of_mem_baseChange₂ (k := k)
      (A := (TensorProduct.mk L (L ⊗[k] X.obj.V) (L ⊗[k] Y.obj.V)).compr₂
        ((β_ X Y).hom.hom.1.baseChange L ∘ₗ
          (AlgebraTensorModule.distribBaseChange k L X.obj.V Y.obj.V).symm.toLinearMap))
      (B := (TensorProduct.mk L (L ⊗[k] Y.obj.V) (L ⊗[k] X.obj.V)).flip.compr₂
        ((AlgebraTensorModule.distribBaseChange k L Y.obj.V X.obj.V).symm.toLinearMap ∘ₗ
          (((mapDatum (algebraMap k L) D).bicharacter x y : L) • LinearMap.id)))
      (fun v hv w hw => ?_) ht' hs'
    obtain ⟨hv, hvE⟩ := Submodule.mem_inf.1 hv
    rw [LinearMap.mem_ker] at hvE
    have h := hB X Y x y v w hv hw fun i n hn =>
      rho_E_eq_zero_of_one (L := L) hq X (fun j => congrFun hvE j) i hn
    change (β_ X Y).hom.hom.1.baseChange L
        ((AlgebraTensorModule.distribBaseChange k L X.obj.V Y.obj.V).symm
          (((1 : L) ⊗ₜ[k] v) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] w))) =
      (AlgebraTensorModule.distribBaseChange k L Y.obj.V X.obj.V).symm
        (((mapDatum (algebraMap k L) D).bicharacter x y : L) •
          (((1 : L) ⊗ₜ[k] w) ⊗ₜ[L] ((1 : L) ⊗ₜ[k] v)))
    rw [map_smul]
    erw [AlgebraTensorModule.distribBaseChange_symm_tmul,
      AlgebraTensorModule.distribBaseChange_symm_tmul, mul_one, LinearMap.baseChange_tmul]
    have e := one_tmul_smul (k := k) (L := L) (V := Y.obj.V ⊗[k] X.obj.V)
      ((D.bicharacter x y : kˣ) : k) (w ⊗ₜ[k] v)
    refine (congrArg (fun z : Y.obj.V ⊗[k] X.obj.V => (1 : L) ⊗ₜ[k] z) h).trans (e.trans ?_)
    congr 2
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, mapDatum, ← map_zpow]
    rfl
  exact (key t ht' s hs).trans (congrArg
    (AlgebraTensorModule.distribBaseChange k L Y.obj.V X.obj.V).symm
    (hB' _ _ x y t s ht hs fun i n hn => rho_E_eq_zero_of_one (k := L) (L := L) hq
      ((extendScalars G q L).obj X) hE i hn)).symm

omit [IsDomain k] in
/-- **Extension of scalars respects the twist.** -/
theorem extendScalars_map_twist
    (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q))
    (θ' : 𝟭 (FreeLusztigRep G L (Units.map (algebraMap k L : k →* L) q)) ≅
      𝟭 (FreeLusztigRep G L (Units.map (algebraMap k L : k →* L) q)))
    (hθ : ∀ X : FreeLusztigRep G k q, D.IsTwistAt X.obj (θ.hom.app X).hom.1)
    (hθ' : ∀ X, (mapDatum (algebraMap k L) D).IsTwistAt X.obj (θ'.hom.app X).hom.1)
    (X : FreeLusztigRep G k q) :
    (extendScalars G q L).map (θ.hom.app X) = θ'.hom.app ((extendScalars G q L).obj X) := by
  have hqc := FreeLusztigRep.algebraicClosure_pow_ne_one (k := L) hq
  have h2c := FreeLusztigRep.algebraicClosure_two_ne_zero (k := L) h2
  have : FaithfulSMul L (AlgebraicClosure (FractionRing L)) :=
    FaithfulSMul.trans L (FractionRing L) (AlgebraicClosure (FractionRing L))
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext_of_forall_E_apply_eq_zero
    (L := AlgebraicClosure (FractionRing L)) rfl hqc h2c fun x t ht hE => ?_)
  change (θ.hom.app X).hom.1.baseChange L t = _
  refine Eq.trans ?_ (hθ' _ x t ht fun i n hn => rho_E_eq_zero_of_one (k := L) (L := L) hq
    ((extendScalars G q L).obj X) hE i hn).symm
  have key : ∀ t' : L ⊗[k] X.obj.V, t' ∈ (X.obj.weight x ⊓ LinearMap.ker (LinearMap.pi fun i =>
        X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1))).baseChange L →
      (θ.hom.app X).hom.1.baseChange L t' =
        (((-1) ^ ((mapDatum (algebraMap k L) D).parity x).val *
          (mapDatum (algebraMap k L) D).bicharacter x (x + G.twoRho) : Lˣ) : L) • t' := by
    intro t' ht'
    refine eq_of_mem_baseChange (k := k) (A := (θ.hom.app X).hom.1.baseChange L)
      (B := (((-1) ^ ((mapDatum (algebraMap k L) D).parity x).val *
        (mapDatum (algebraMap k L) D).bicharacter x (x + G.twoRho) : Lˣ) : L) • LinearMap.id)
      (fun v hv => ?_) ht'
    obtain ⟨hv, hvE⟩ := Submodule.mem_inf.1 hv
    rw [LinearMap.mem_ker] at hvE
    have h := hθ X x v hv fun i n hn =>
      rho_E_eq_zero_of_one (L := L) hq X (fun j => congrFun hvE j) i hn
    rw [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.baseChange_tmul]
    refine (congrArg ((1 : L) ⊗ₜ[k] ·) h).trans ?_
    rw [TensorProduct.tmul_smul, ← algebraMap_smul L]
    congr 1
    have hu : Units.map (algebraMap k L : k →* L) (-1) = -1 := Units.ext (by simp)
    change ((Units.map (algebraMap k L : k →* L)
      ((-1) ^ (D.parity x).val * D.bicharacter x (x + G.twoRho)) : Lˣ) : L) = _
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, mapDatum, map_mul, map_pow, map_zpow, hu]
  exact key t (mem_span_highest_of_forall_E X.obj ht hE)

omit h2 hq

/-- Extension of scalars to the category at generic `q` respects the braiding. -/
theorem genericExtension_braided {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (X Y : (D.laurentRibbon hD).Obj) :
    Functor.LaxMonoidal.μ (genericExtension D hD) X Y ≫
        (genericExtension D hD).map (β_ X Y).hom =
      (β_ ((genericExtension D hD).obj X) ((genericExtension D hD).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (genericExtension D hD) Y X :=
  @μ_comp_extendScalars_map_braiding _ _ _ _ _ _ _ _ _ _ (FractionRing ℤ[T;T⁻¹]) _ _ _ D
    fractionRing_two_ne_zero (fractionRing_parameter_pow_ne_one D hD)
    (D.laurentRibbon hD).braided (genericRibbon D hD).braided
    (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.1
    (existsUnique_ribbonPair (mapDatum (algebraMap _ (FractionRing ℤ[T;T⁻¹])) D)
      fractionRing_two_ne_zero (fractionRing_parameter_pow_ne_one D hD)).exists.choose_spec.1 X Y

/-- Extension of scalars to the category at generic `q` sends the twist to the twist. -/
theorem genericExtension_twist {q : ℤ[T;T⁻¹]ˣ} (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (X : (D.laurentRibbon hD).Obj) :
    (genericExtension D hD).map ((D.laurentRibbon hD).twist.hom.app X) =
      (genericRibbon D hD).twist.hom.app ((genericExtension D hD).obj X) :=
  extendScalars_map_twist (L := FractionRing ℤ[T;T⁻¹]) D fractionRing_two_ne_zero
    (fractionRing_parameter_pow_ne_one D hD) _ _
    (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.2.2
    (existsUnique_ribbonPair (mapDatum (algebraMap _ (FractionRing ℤ[T;T⁻¹])) D)
      fractionRing_two_ne_zero (fractionRing_parameter_pow_ne_one D hD)).exists.choose_spec.2.2 X

end StandardForms.SkeinBaseChange

end
