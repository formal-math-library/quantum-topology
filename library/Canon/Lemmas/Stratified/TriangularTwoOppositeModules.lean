import Canon.Lemmas.Stratified.Standardization
import Canon.Lemmas.Stratified.TriangularTwoOpposite
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Standard modules of the other stratification of the upper triangular `2 × 2` matrices

On a stratum whose idempotent becomes `1` in `A / Jᵢ`, every `A`-module that the ideal `Jᵢ`
annihilates is a standardization of the stratum.

For the chain `e₁₁, e₂₂` of `A = TriangularTwo k` the ideal `J₁` is the first row, the standard
bimodule of the first stratum is the first column `A e₁₁`, and that of the second stratum is the
quotient `A / J₁ = k`: here the passage to the quotient by `J₁` matters, the left ideal `A e₂₂`
being the whole second column. So the first column is a standard module, and every module on
which the matrices act through the entry `(2, 2)` is a standardization.
-/

universe u

namespace StandardStratification

variable {A : Type u} [Ring A] (S : StandardStratification A)

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, the algebra `Cᵢ` of the stratum lies in
`A / Jᵢ` as a subring with the same unit. -/
def stratumRingVal (i : Fin S.length) (h : S.stratumIdem i = 1) :
    S.StratumRing i →+* A ⧸ S.ideal i where
  toFun c := c.1
  map_one' := h
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, an `A`-module that the ideal `Jᵢ`
annihilates is a standardization `Sᵢ(Q)` of the stratum. -/
theorem exists_equiv_standardizationModule_of_stratumIdem_eq_one (i : Fin S.length)
    (h : S.stratumIdem i = 1) (M : Type u) [AddCommGroup M] [Module A M]
    (hM : ∀ a ∈ S.ideal i, ∀ m : M, a • m = 0) :
    ∃ Q : ModuleCat.{u} (S.StratumRing i), Nonempty (M ≃ₗ[A] S.standardizationModule ⟨i, Q⟩) := by
  have hT : Module.IsTorsionBySet A M (S.ideal i) := fun m a => hM a.1 a.2 m
  let _ : Module (A ⧸ S.ideal i) M := hT.module
  let _ : Module (S.StratumRing i) M := Module.compHom M (S.stratumRingVal i h)
  refine ⟨ModuleCat.of (S.StratumRing i) M, ⟨LinearEquiv.symm ?_⟩⟩
  exact
    { S.standardizationAddEquiv i h (ModuleCat.of (S.StratumRing i) M) with
      map_smul' := fun a x =>
        (S.standardizationAddEquiv_smul i h (ModuleCat.of (S.StratumRing i) M) a x).trans
          (hT.mk_smul a _) }

/-- On a stratum whose idempotent is `1` in `A / Jᵢ`, an `A`-module that the ideal `Jᵢ`
annihilates has a filtration by standardizations, with one step. -/
theorem hasFiltration_standardizationModule_of_stratumIdem_eq_one (i : Fin S.length)
    (h : S.stratumIdem i = 1) (M : Type u) [AddCommGroup M] [Module A M]
    (hM : ∀ a ∈ S.ideal i, ∀ m : M, a • m = 0) :
    Tilting.HasFiltration A (fun x => S.standardizationModule x) M := by
  obtain ⟨Q, ⟨e⟩⟩ := S.exists_equiv_standardizationModule_of_stratumIdem_eq_one i h M hM
  exact Tilting.hasFiltration_of_linearEquiv_apply (fun x => S.standardizationModule x)
    (i := ⟨i, Q⟩) e

end StandardStratification

open StandardStratification

namespace TriangularTwo

variable (k : Type u) [Field k]

/-- The stratum of `e₁₁` in the chain `e₁₁, e₂₂`. -/
def oppositeZero : Fin (stratificationOpposite k).length := ⟨0, Nat.zero_lt_two⟩

/-- The stratum of `e₂₂` in the chain `e₁₁, e₂₂`. -/
def oppositeOne : Fin (stratificationOpposite k).length := ⟨1, Nat.one_lt_two⟩

/-- The idempotent `e₂₂` becomes `1` modulo the first row. -/
theorem stratumIdem_oppositeOne :
    (stratificationOpposite k).stratumIdem (oppositeOne k) = 1 := by
  show Ideal.Quotient.mk (chainIdeal ![e₁₁ k, e₂₂ k] 1) (e₂₂ k) = 1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_chainIdeal_opposite_one_iff]
  simp [e₂₂, sub_eq_add_neg]

/-- For the chain `e₁₁, e₂₂` the algebra is its quotient by the ideal of no idempotent: the
inverse of `A → A / J₀`. -/
noncomputable def oppositeQuotientZero :
    TriangularTwo k ⧸ (stratificationOpposite k).ideal (oppositeZero k) →+* TriangularTwo k :=
  Ideal.Quotient.lift _ (RingHom.id _) fun a ha => by
    rwa [show (stratificationOpposite k).ideal (oppositeZero k) = ⊥ from
      StandardStratification.chainIdeal_zero _, Ideal.mem_bot] at ha

@[simp]
theorem oppositeQuotientZero_mk (x : TriangularTwo k) :
    oppositeQuotientZero k (Ideal.Quotient.mk _ x) = x :=
  Ideal.Quotient.lift_mk _ _ _

@[simp]
theorem mk_oppositeQuotientZero
    (x : TriangularTwo k ⧸ (stratificationOpposite k).ideal (oppositeZero k)) :
    Ideal.Quotient.mk _ (oppositeQuotientZero k x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [oppositeQuotientZero_mk]

theorem oppositeQuotientZero_smul (a : TriangularTwo k)
    (x : TriangularTwo k ⧸ (stratificationOpposite k).ideal (oppositeZero k)) :
    oppositeQuotientZero k (a • x) = a * oppositeQuotientZero k x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact oppositeQuotientZero_mk k (a * x)

/-- For the chain `e₁₁, e₂₂` the bimodule `(A / J₀) ē₀` of the stratum of `e₁₁` consists of the
matrices whose entries `(1, 2)` and `(2, 2)` are zero. -/
theorem mem_standardBimodule_oppositeZero
    (x : TriangularTwo k ⧸ (stratificationOpposite k).ideal (oppositeZero k)) :
    x ∈ (stratificationOpposite k).standardBimodule (oppositeZero k) ↔
      oppositeQuotientZero k x ∈ colOne k := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [oppositeQuotientZero_mk, mem_colOne]
  constructor
  · intro h
    have h' : Ideal.Quotient.mk _ (x * e₁₁ k) = Ideal.Quotient.mk _ x := (map_mul _ _ _).trans h
    have h'' := congrArg (oppositeQuotientZero k) h'
    rw [oppositeQuotientZero_mk, oppositeQuotientZero_mk] at h''
    have hb := congrArg TriangularTwo.b h''
    have hc := congrArg TriangularTwo.c h''
    simp only [mul_b, mul_c, e₁₁, mul_zero, add_zero] at hb hc
    exact ⟨hb.symm, hc.symm⟩
  · rintro ⟨hb, hc⟩
    show Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ (e₁₁ k) = Ideal.Quotient.mk _ x
    rw [← map_mul]
    congr 1
    ext <;> simp [e₁₁, hb, hc]

/-- For the chain `e₁₁, e₂₂` the bimodule `(A / J₀) ē₀` of the stratum of `e₁₁` is the first
column. -/
noncomputable def standardBimoduleOppositeZeroEquiv :
    (stratificationOpposite k).standardBimodule (oppositeZero k) ≃ₗ[TriangularTwo k] colOne k where
  toFun x := ⟨oppositeQuotientZero k x.1, (mem_standardBimodule_oppositeZero k x.1).1 x.2⟩
  invFun y := ⟨Ideal.Quotient.mk _ y.1,
    (mem_standardBimodule_oppositeZero k _).2 ((oppositeQuotientZero_mk k y.1).symm ▸ y.2)⟩
  left_inv x := Subtype.ext (mk_oppositeQuotientZero k x.1)
  right_inv y := Subtype.ext (oppositeQuotientZero_mk k y.1)
  map_add' x y := Subtype.ext (map_add (oppositeQuotientZero k) x.1 y.1)
  map_smul' a x := Subtype.ext (oppositeQuotientZero_smul k a x.1)

/-- For the chain `e₁₁, e₂₂` the first column is a standard module: it has a filtration by
standard modules, with one step. -/
theorem hasFiltration_standardModule_opposite_colOne :
    Tilting.HasFiltration (TriangularTwo k)
      (fun x => (stratificationOpposite k).standardModule x) (colOne k) :=
  ((stratificationOpposite k).hasFiltration_standardModule_standardBimodule
    (oppositeZero k)).of_linearEquiv (standardBimoduleOppositeZeroEquiv k)

/-- For the chain `e₁₁, e₂₂` a matrix acts on the bimodule `(A / J₁) ē₁ = k` of the stratum of
`e₂₂`, which is not zero, through its entry `(2, 2)`: the bimodule is the quotient of the second
column `A e₂₂` by the first row. -/
theorem smul_standardBimodule_oppositeOne :
    Nontrivial ((stratificationOpposite k).standardBimodule (oppositeOne k)) ∧
      ∀ (x : TriangularTwo k) (l : (stratificationOpposite k).standardBimodule (oppositeOne k)),
        x • l = x.c • l := by
  constructor
  · refine ⟨⟨⟨1, ?_⟩, 0, ?_⟩⟩
    · show 1 * (stratificationOpposite k).stratumIdem (oppositeOne k) = 1
      rw [stratumIdem_oppositeOne, mul_one]
    · intro h
      have h' : Ideal.Quotient.mk (chainIdeal ![e₁₁ k, e₂₂ k] 1) 1 = 0 := congrArg Subtype.val h
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_chainIdeal_opposite_one_iff] at h'
      exact one_ne_zero h'
  · intro x l
    obtain ⟨l, hl⟩ := l
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective l
    refine Subtype.ext ?_
    show Ideal.Quotient.mk (chainIdeal ![e₁₁ k, e₂₂ k] 1) (x * y) =
      Ideal.Quotient.mk (chainIdeal ![e₁₁ k, e₂₂ k] 1) (x.c • y)
    rw [Ideal.Quotient.eq, mem_chainIdeal_opposite_one_iff]
    simp [sub_eq_add_neg]

/-- For the chain `e₁₁, e₂₂` every module on which the matrices act through the entry `(2, 2)`
is a standardization of the stratum of `e₂₂`: it has a filtration by standardizations. -/
theorem hasFiltration_standardizationModule_opposite_of_smul_eq_c {M : Type u} [AddCommGroup M]
    [Module k M] [Module (TriangularTwo k) M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.c • m) :
    Tilting.HasFiltration (TriangularTwo k)
      (fun x => (stratificationOpposite k).standardizationModule x) M := by
  refine (stratificationOpposite k).hasFiltration_standardizationModule_of_stratumIdem_eq_one
    (oppositeOne k) (stratumIdem_oppositeOne k) M fun a ha m => ?_
  rw [hM, (mem_chainIdeal_opposite_one_iff k a).1 ha, zero_smul]

end TriangularTwo
