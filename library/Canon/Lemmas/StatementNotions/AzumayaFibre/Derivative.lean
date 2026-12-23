/-
The first order parts of the generators of the centre of the quantum group at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.DCK.BracketCenter
import Canon.Lemmas.QuantumGroup.DCK.Central
import Canon.Lemmas.QuantumGroup.DCK.RankOneFactor
import Canon.Lemmas.StatementNotions.AzumayaFibre.FirstOrder

/-!
# Elements of the De Concini–Kac form with a first order part

An element of the De Concini–Kac form may have the same element `z` of the Lie algebra as its first
order part on all lattices.  The elements `E_i ^ ℓ` and `F_i ^ ℓ` have multiples of `e_i` and `f_i`,
and `K_(ℓ ν)` has a multiple of `h_ν`.  The classes at `q` of the elements with a first order part
in a Lie subalgebra form a subalgebra, which is closed under the Poisson bracket.

## Main definitions

* `StatementNotions.AzumayaFibre.HasDerivative hq u z`: the first order part of `u` is `z` on all
  lattices.
* `StatementNotions.AzumayaFibre.derivativeSubalgebra`: the classes of the elements with a first order
  part.

## Main results

* `StatementNotions.AzumayaFibre.exists_hasDerivative_E`,
  `StatementNotions.AzumayaFibre.exists_hasDerivative_F`,
  `StatementNotions.AzumayaFibre.hasDerivative_K`: the generators.
* `StatementNotions.AzumayaFibre.centreBracket_mem_derivativeSubalgebra`: the bracket.
-/

open QuantumGroup ReductiveDatum envelopingAlgebra
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.AzumayaFibre

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The element `u` of the form has the first order part `z` on all lattices. -/
def HasDerivative (hq : G.IsFrobeniusOrder q) (u : Uq.dckLocalForm ℂ G.cartan q)
    (z : G.lieAlgebra ℂ) : Prop :=
  ∀ (L : ClassicalRep G ℂ) [Module.Finite ℂ L.V] (T : FormLattice hq L),
    T.IsFirstOrder u (L.ρ (ιLinear G ℂ z))

variable {hq : G.IsFrobeniusOrder q}

namespace HasDerivative

variable {u u' : Uq.dckLocalForm ℂ G.cartan q} {z z' : G.lieAlgebra ℂ}

/-- The first order part of a sum. -/
theorem add (h : HasDerivative hq u z) (h' : HasDerivative hq u' z') :
    HasDerivative hq (u + u') (z + z') := fun L _ T => by
  rw [map_add, map_add]
  exact (h L T).add (h' L T)

/-- The first order part of a multiple. -/
theorem smul (h : HasDerivative hq u z) (s : regularAt ℂ (q : ℂ)) :
    HasDerivative hq (Uq.localSMul s u) (evalAt ℂ (q : ℂ) s • z) := fun L _ T => by
  rw [map_smul, map_smul]
  exact (h L T).smul s

/-- The first order part of a product. -/
theorem mul (h : HasDerivative hq u z) (h' : HasDerivative hq u' z') :
    HasDerivative hq (u * u')
      (Uq.counitLocal ℂ G.cartan q u • z' + Uq.counitLocal ℂ G.cartan q u' • z) := fun L _ T => by
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  exact (h L T).mul (h' L T)

/-- The first order part depends only on the class at `q`. -/
theorem congr (h : HasDerivative hq u z)
    (hu : Uq.dckLocalMk ℂ G.cartan q u = Uq.dckLocalMk ℂ G.cartan q u') :
    HasDerivative hq u' z := fun L _ T => by
  have h0 := (h L T).add (FormLattice.IsFirstOrder.of_mk_eq_zero (T := T)
    (u := u' - u) (by rw [map_sub, hu, sub_self]))
  rwa [add_sub_cancel, add_zero] at h0

/-- The first order part of a divided commutator. -/
theorem lie (h : HasDerivative hq u z) (h' : HasDerivative hq u' z')
    {w : Uq.dckLocalForm ℂ G.cartan q} (hw : u * u' - u' * u = Uq.localSMul (parameterSub q) w) :
    HasDerivative hq w ⁅z, z'⁆ := fun L _ T => by
  rw [ιLinear_apply, ι_lie, map_sub, map_mul, map_mul]
  exact (h L T).lie (h' L T) hw

/-- The first order part of a scalar is zero. -/
theorem scalar (s : regularAt ℂ (q : ℂ)) : HasDerivative hq (Uq.localSMul s 1) 0 :=
  fun L _ T x => ⟨0, by
    have h1 : formCounit (1 : Uq.dckLocalForm ℂ G.cartan q) = 1 := Subtype.ext (map_one _)
    rw [T.act_smul, formCounit_localSMul, map_one, h1, mul_one, LinearMap.smul_apply,
      Module.End.one_apply, sub_self, smul_zero], by
    rw [map_zero, map_zero, map_zero, LinearMap.zero_apply]⟩

end HasDerivative

/-- **The quantum factorial `[ℓ]!` of the parameter has a simple zero at `q`.** -/
theorem exists_qFactorial_eq (hq : G.IsFrobeniusOrder q) (i : I) :
    ∃ s : regularAt ℂ (q : ℂ),
      QuantumGroup.qFactorial (Uq.regularAtParameter q ^ G.cartan.d i) (orderOf q) =
        parameterSub q * s ∧ evalAt ℂ (q : ℂ) s ≠ 0 := by
  classical
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  obtain ⟨s, hs, hs'⟩ := Uq.exists_qFactorial_eq_paramSub_mul hq.one_lt hq.coprime hq.odd hζ
    (Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime hζ) i
  refine ⟨s, Subtype.ext (Eq.trans ?_ hs), hs'⟩
  rw [← (Uq.map_regularAtParameter_pow q _).1, ← QuantumGroup.map_qFactorial]
  rfl

namespace FormLattice

variable {L : ClassicalRep G ℂ} [Module.Finite ℂ L.V] {T : FormLattice hq L}

/-- The first order part can be found on the graded pieces. -/
theorem isFirstOrder_of_mem {u : Uq.dckLocalForm ℂ G.cartan q} {t : Module.End ℂ L.V}
    (h : ∀ y, ∀ x ∈ T.X.weight y, ∃ x' : T.X.V,
      T.act u x - formCounit u • x = parameterSub q • x' ∧ T.red x' = t (T.red x)) :
    T.IsFirstOrder u t := fun x => by
  have hx : x ∈ ⨆ y, T.X.weight y := T.X.iSup_weight ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem y x hx => exact h y x hx
  | zero => exact ⟨0, by rw [map_zero, smul_zero, smul_zero, sub_zero], by rw [map_zero, map_zero]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨y, hy, hyt⟩ := hx
    obtain ⟨y', hy', hyt'⟩ := hx'
    exact ⟨y + y', by rw [map_add, smul_add, smul_add, ← hy, ← hy']; abel,
      by rw [map_add, map_add, map_add, hyt, hyt']⟩

end FormLattice

/-- **The first order part of `E_i ^ ℓ` is a multiple of `e_i`.** -/
theorem exists_hasDerivative_E (hq : G.IsFrobeniusOrder q) (i : I) :
    ∃ c : ℂ, c ≠ 0 ∧
      HasDerivative hq (Uq.localE G.cartan q i ^ orderOf q) (c • lieAlgebra.e G ℂ i) := by
  obtain ⟨s, hs, hs'⟩ := exists_qFactorial_eq hq i
  refine ⟨_, hs', fun L _ T x =>
    ⟨s • T.X.ρ (RestrictedUq.E G.latticeDatum _ _ i (orderOf q)) x, ?_, ?_⟩⟩
  · have h0 : formCounit (Uq.localE G.cartan q i ^ orderOf q) = 0 := Subtype.ext (by
      change Uq.counit _ _ _ (Uq.E _ _ _ i ^ orderOf q) = 0
      rw [map_pow, Uq.counit_E, zero_pow hq.one_lt.ne_bot])
    rw [h0, zero_smul, sub_zero, map_pow, T.act_E, ← map_pow, RestrictedUq.E_one_pow, map_smul,
      hs, mul_smul]
    rfl
  · have h := (isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).map_E_mul hq i 1
    rw [one_mul, envelopingAlgebra.E_one] at h
    rw [T.red_smul, T.red_E, h, map_smul, map_smul]
    rfl

/-- **The first order part of `F_i ^ ℓ` is a multiple of `f_i`.** -/
theorem exists_hasDerivative_F (hq : G.IsFrobeniusOrder q) (i : I) :
    ∃ c : ℂ, c ≠ 0 ∧
      HasDerivative hq (Uq.localF G.cartan q i ^ orderOf q) (c • lieAlgebra.f G ℂ i) := by
  obtain ⟨s, hs, hs'⟩ := exists_qFactorial_eq hq i
  refine ⟨_, hs', fun L _ T x =>
    ⟨s • T.X.ρ (RestrictedUq.F G.latticeDatum _ _ i (orderOf q)) x, ?_, ?_⟩⟩
  · have h0 : formCounit (Uq.localF G.cartan q i ^ orderOf q) = 0 := Subtype.ext (by
      change Uq.counit _ _ _ (Uq.F _ _ _ i ^ orderOf q) = 0
      rw [map_pow, Uq.counit_F, zero_pow hq.one_lt.ne_bot])
    rw [h0, zero_smul, sub_zero, map_pow, T.act_F, ← map_pow, RestrictedUq.F_one_pow, map_smul,
      hs, mul_smul]
    rfl
  · have h := (isQuantumFrobenius_quantumFrobenius_of_isFrobeniusOrder hq).map_F_mul hq i 1
    rw [one_mul, envelopingAlgebra.F_one] at h
    rw [T.red_smul, T.red_F, h, map_smul, map_smul]
    rfl

/-- **The first order part of `K_(ℓ ν)` is a multiple of `h_ν`.** -/
theorem hasDerivative_K (hq : G.IsFrobeniusOrder q) (ν : I →₀ ℤ) :
    HasDerivative hq (Uq.localK G.cartan q ((orderOf q : ℤ) • ν))
      (((orderOf q : ℂ) ^ 2 * ((q⁻¹ : ℂˣ) : ℂ)) •
        lieAlgebra.h G ℂ (Uq.rootSum G.latticeDatum ν)) := fun L _ T => by
  rw [map_smul, map_smul]
  refine FormLattice.isFirstOrder_of_mem fun y x hx => ?_
  set μ := Uq.rootSum G.latticeDatum ν with hμ
  have hn : q ^ ((orderOf q : ℤ) * μ y) = 1 := by
    rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  obtain ⟨s, hs, hs'⟩ := Uq.exists_regularAt_one_sub_zpow hn
  have h1 : formCounit (Uq.localK G.cartan q ((orderOf q : ℤ) • ν)) = 1 :=
    Subtype.ext (Uq.counit_K _)
  refine ⟨-(s • x), ?_, ?_⟩
  · have hv : ((Uq.regularAtParameter q ^ ((orderOf q : ℤ) * μ y) : (regularAt ℂ (q : ℂ))ˣ) :
        regularAt ℂ (q : ℂ)) = 1 - parameterSub q * s := Subtype.ext (by
      rw [← Uq.map_regularAtParameter (k := ℂ) q, ← map_zpow] at hs
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 hs).symm)
    rw [h1, one_smul, T.act_K, map_zsmul, ← hμ, T.X.K_apply _ y x hx, AddMonoidHom.smul_apply,
      smul_eq_mul, hv, sub_smul, one_smul, sub_sub_cancel_left, mul_smul, smul_neg]
  · have h := T.isReduction.map_mem y x hx
    rw [map_neg, T.red_smul, hs', neg_mul, neg_smul, neg_neg]
    refine IsQuantumFrobenius.pullbackWeight_induction L.ρ (P := LinearMap.eqLocus
      (((((orderOf q : ℤ) * μ y : ℤ) : ℂ) * ((q⁻¹ : ℂˣ) : ℂ)) • LinearMap.id) _) h
        fun y' hy w hw => ?_
    rw [LinearMap.mem_eqLocus, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
      ιLinear_apply, mem_weightSpace.1 hw, smul_smul, ← hy, map_nsmul]
    congr 1
    push_cast [nsmul_eq_mul]
    ring

variable (hq) in
/-- The elements of `U_q` with a lift that has a first order part in `S`. -/
def derivativeSubalgebra (S : Submodule ℂ (G.lieAlgebra ℂ)) :
    Subalgebra ℂ (Uq.deConciniKacSpecialization ℂ G.cartan q) where
  carrier := {a | ∃ u, ∃ z ∈ S, Uq.dckLocalMk ℂ G.cartan q u = a ∧ HasDerivative hq u z}
  mul_mem' := by
    rintro _ _ ⟨u, z, hz, rfl, h⟩ ⟨u', z', hz', rfl, h'⟩
    exact ⟨_, _, add_mem (S.smul_mem _ hz') (S.smul_mem _ hz), map_mul _ _ _, h.mul h'⟩
  add_mem' := by
    rintro _ _ ⟨u, z, hz, rfl, h⟩ ⟨u', z', hz', rfl, h'⟩
    exact ⟨_, _, add_mem hz hz', map_add _ _ _, h.add h'⟩
  algebraMap_mem' r := ⟨_, _, zero_mem S, by
    rw [Uq.dckLocalMk_localSMul, AlgHom.commutes, map_one]
    exact (Algebra.algebraMap_eq_smul_one r).symm, .scalar (algebraMap ℂ _ r)⟩

/-- The bracket of elements with a first order part has one. -/
theorem centreBracket_mem_derivativeSubalgebra {S : LieSubalgebra ℂ (G.lieAlgebra ℂ)}
    {a b : Uq.deConciniKacSpecialization ℂ G.cartan q}
    (ha : a ∈ derivativeSubalgebra hq S.toSubmodule)
    (hb : b ∈ derivativeSubalgebra hq S.toSubmodule) :
    Uq.centreBracket a b ∈ derivativeSubalgebra hq S.toSubmodule := by
  obtain ⟨u, z, hz, hu, h⟩ := ha
  obtain ⟨u', z', hz', hu', h'⟩ := hb
  have hx := (Uq.dckLocalMk_surjective a).choose_spec
  have hy := (Uq.dckLocalMk_surjective b).choose_spec
  rw [Uq.centreBracket]
  by_cases hc : Uq.dckLocalMk ℂ G.cartan q (Uq.dckLocalMk_surjective a).choose *
    Uq.dckLocalMk ℂ G.cartan q (Uq.dckLocalMk_surjective b).choose =
      Uq.dckLocalMk ℂ G.cartan q (Uq.dckLocalMk_surjective b).choose *
        Uq.dckLocalMk ℂ G.cartan q (Uq.dckLocalMk_surjective a).choose
  · obtain ⟨w, hw, e⟩ := Uq.exists_dckPoisson hc
    exact ⟨w, _, S.lie_mem hz hz', e.symm, (h.congr (hu.trans hx.symm)).lie
      (h'.congr (hu'.trans hy.symm)) (Subtype.ext hw)⟩
  · rw [Uq.dckPoisson, dif_neg hc]
    exact zero_mem _

end StatementNotions.AzumayaFibre

end
