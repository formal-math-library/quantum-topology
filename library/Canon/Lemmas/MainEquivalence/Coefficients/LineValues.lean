import Canon.Lemmas.MainEquivalence.Coefficients.LineInverseImage

/-!
# Values at a point of an affine line

Let `B` be the ring of polynomials in one variable `v` over a `k`-algebra `S`, and `c` an element of
`k`. A module over the operators of `B` modulo the multiples of `v - c` is the inverse image of the
module to the points where `v = c`.

## Main definitions and results

* `DerivedGeometry.IsMonomialBasis.value`: the values of the elements of a module.
* `DerivedGeometry.IsMonomialBasis.shortExact_value`: they are the cokernel of `v - c`.
-/

universe u

noncomputable section

open CategoryTheory Limits TensorProduct
open DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry.IsMonomialBasis

variable {k S B : Type u} [Field k] [CommRing S] [CommRing B] [Algebra k S] [Algebra k B]
  [Algebra S B] [IsScalarTower k S B] {b : Module.Basis ℕ S B} (hb : IsMonomialBasis b) (c : k)

/-- The operators on coefficients commute with the variable. -/
theorem operatorMap_commute_variable (P : differentialOperators k S) :
    Commute (hb.operatorMap k P) (mulOperator (b 1 - algebraMap k B c)) :=
  Subtype.ext (hom_ext_basis b fun s i => by
    have h (s : S) : (b 1 - algebraMap k B c) * s • b i = s • b (1 + i) - c • s • b i := by
      rw [sub_mul, mul_smul_comm, ← hb.add_eq_mul, ← Algebra.smul_def]
    show (hb.operatorMap k P).1 ((b 1 - algebraMap k B c) * s • b i) =
      (b 1 - algebraMap k B c) * (hb.operatorMap k P).1 (s • b i)
    rw [h, map_sub, operatorMap_smul, (hb.operatorMap k P).1.map_smul, operatorMap_smul, h])

variable (k) in
/-- The variable minus a constant acts on modules. -/
def variableMap : hb.restrictOperators k ⟶ hb.restrictOperators k :=
  scalarTransformation _ (mulOperator (b 1 - algebraMap k B c)) (hb.operatorMap_commute_variable c)

attribute [local instance] functionsModule

variable {c} [Algebra B S] [IsScalarTower k B S]
  (hS : ∀ s : S, algebraMap B S (algebraMap S B s) = s)
  (hc : algebraMap B S (b 1) = algebraMap k S c)

include hb hS hc in
/-- The operators of `S` act on values through coefficients. -/
theorem algebraMap_operatorMap (P : differentialOperators k S) (x : B) :
    P.1 (algebraMap B S x) = algebraMap B S ((hb.operatorMap k P).1 x) := by
  have h (s : S) (i : ℕ) : algebraMap B S (s • b i) = c ^ i • s := by
    rw [Algebra.smul_def, map_mul, hS, hb.basis_eq_pow, map_pow, hc, mul_comm, ← map_pow,
      ← Algebra.smul_def]
  exact LinearMap.congr_fun (f := P.1 ∘ₗ (IsScalarTower.toAlgHom k B S).toLinearMap)
    (g := (IsScalarTower.toAlgHom k B S).toLinearMap ∘ₗ (hb.operatorMap k P).1)
    (hom_ext_basis b fun s i => by
      show P.1 (algebraMap B S (s • b i)) = algebraMap B S ((hb.operatorMap k P).1 (s • b i))
      rw [operatorMap_smul, h, h, map_smul]) x

omit [IsScalarTower k B S] in
include hb hS hc in
/-- A polynomial is its value up to a multiple of the variable minus the constant. -/
theorem exists_eq_mul_add (x : B) :
    ∃ y, x = (b 1 - algebraMap k B c) * y + algebraMap S B (algebraMap B S x) := by
  refine induction_on_basis b (fun x => ∃ y, x = (b 1 - algebraMap k B c) * y +
    algebraMap S B (algebraMap B S x)) x ⟨0, by simp⟩ (fun s i => ?_) fun x y hx hy => ?_
  · induction i with
    | zero => exact ⟨0, by rw [hb.zero_eq_one, ← Algebra.algebraMap_eq_smul_one, hS, mul_zero,
        zero_add]⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨s • b i + algebraMap k B c * y, ?_⟩
      rw [hb.add_eq_mul, ← smul_mul_assoc s (b i) (b 1), map_mul, map_mul, hc,
        ← IsScalarTower.algebraMap_apply k S B]
      linear_combination algebraMap k B c * hy
  · obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    refine ⟨x' + y', ?_⟩
    rw [map_add, map_add, mul_add, add_add_add_comm, ← hx, ← hy]

variable [∀ n, Module.Finite B (PrincipalParts k B n)]
  [∀ n, Module.Projective B (PrincipalParts k B n)]

variable (k) in
/-- The values at a point of the line of the elements of a module. -/
def value : hb.restrictOperators k ⟶ inverseImage k B S where
  app M := ModuleCat.ofHom (X := (hb.restrictOperators k).obj M) (Y := (inverseImage k B S).obj M)
    { toFun := toInverseImage S M
      map_add' := map_add _
      map_smul' P m := (smul_toInverseImage M (hb.algebraMap_operatorMap hS hc P) m).symm }
  naturality _ _ _ := rfl

/-- The value of multiples of the variable minus a constant is zero. -/
theorem variableMap_comp_value : hb.variableMap k c ≫ hb.value k hS hc = 0 := by
  refine NatTrans.ext (funext fun M => ModuleCat.hom_ext (LinearMap.ext fun (m : M) => ?_))
  refine (smul_toInverseImage M (P := mulOperator (b 1 - algebraMap k B c)) (Q := 0)
    (fun x => ?_) m).symm.trans (zero_smul _ _)
  show 0 = algebraMap B S ((b 1 - algebraMap k B c) * x)
  rw [map_mul, map_sub, hc, ← IsScalarTower.algebraMap_apply, sub_self, zero_mul]

/-- **The values are the elements modulo the multiples of the variable minus the constant**. -/
theorem shortExact_value (M : ModuleCat.{u} (differentialOperators k B))
    (hM : ∀ m : M, (mulOperator (b 1 - algebraMap k B c) : differentialOperators k B) • m = 0 →
      m = 0) :
    (ShortComplex.mk ((hb.variableMap k c).app M) ((hb.value k hS hc).app M)
      (NatTrans.congr_app (hb.variableMap_comp_value hS hc) M)).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun (m : M) hm => by
    have hc' : algebraMap B S (b 1 - algebraMap k B c) = 0 := by
      rw [map_sub, hc, ← IsScalarTower.algebraMap_apply, sub_self]
    have h : Function.Exact (LinearMap.mulLeft B (b 1 - algebraMap k B c))
        (Algebra.linearMap B S) :=
      fun x => ⟨fun (hx : algebraMap B S x = 0) => by
        obtain ⟨y, hy⟩ := hb.exists_eq_mul_add hS hc x
        exact ⟨y, by rw [hy, hx, map_zero, add_zero]; rfl⟩, by
        rintro ⟨y, rfl⟩
        exact (map_mul (algebraMap B S) _ _).trans (by rw [hc', zero_mul])⟩
    have h' : Function.Surjective (Algebra.linearMap B S) := fun s => ⟨algebraMap S B s, hS s⟩
    obtain ⟨z, hz⟩ := (rTensor_exact M h h' ((1 : B) ⊗ₜ[B] m)).1 (by
      rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
      exact hm)
    obtain ⟨m', rfl⟩ := (TensorProduct.lid B M).symm.surjective z
    refine ⟨m', ?_⟩
    have h₁ := congrArg (TensorProduct.lid B M) hz
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, one_smul, LinearMap.mulLeft_apply, mul_one] at h₁
    exact (mulOperator_smul M _ m').trans h₁
  mono_f := (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 hM)
  epi_g := (ModuleCat.epi_iff_surjective _).2 fun (x : (inverseImage k B S).obj M) => by
    have h' : Function.Surjective (Algebra.linearMap B S) := fun s => ⟨algebraMap S B s, hS s⟩
    obtain ⟨y, hy⟩ := LinearMap.rTensor_surjective M h' (toTensor M x)
    obtain ⟨m, rfl⟩ := (TensorProduct.lid B M).symm.surjective y
    refine ⟨m, Eq.trans ?_ hy⟩
    rw [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
    rfl

end DerivedGeometry.IsMonomialBasis
