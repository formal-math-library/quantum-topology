import Canon.Lemmas.Stratified.IdempotentIdeal
import Canon.Lemmas.Stratified.Standardization
import Canon.Lemmas.Stratified.TriangularTwoDual

/-!
# The standard stratification of the upper triangular `2 × 2` matrices

The algebra `A = TriangularTwo k` is standardly stratified by the chain of idempotents
`e₂₂, e₁₁`: the ideal of `e₂₂` is the second column `A e₂₂`, a projective module, and the quotient
by it is `k`. Stratum `0` has the algebra `e₂₂ A e₂₂ = k` and the standard module `A e₂₂`;
stratum `1` has the algebra `k` and the standard module `k`, on which a matrix acts through its
entry `(1, 1)`.
-/

universe u

open StandardStratification

namespace TriangularTwo

variable (k : Type u) [Field k]

/-- The ideal of `e₂₂` is the second column. -/
theorem mem_chainIdeal_one_iff (x : TriangularTwo k) :
    x ∈ chainIdeal ![e₂₂ k, e₁₁ k] 1 ↔ x.a = 0 := by
  rw [chainIdeal, TwoSidedIdeal.mem_asIdeal]
  constructor
  · intro hx
    have hle : TwoSidedIdeal.span {a | ∃ j : Fin 2, (j : ℕ) < 1 ∧ ![e₂₂ k, e₁₁ k] j = a} ≤
        TwoSidedIdeal.ker (fstHom k) := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
      exact (TwoSidedIdeal.mem_ker _).2 rfl
    exact (TwoSidedIdeal.mem_ker _).1 (hle hx)
  · intro hx
    have h : x = x * e₂₂ k := by ext <;> simp [e₂₂, hx]
    rw [h]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_one, rfl⟩)

/-- The ideal of `e₂₂` and `e₁₁` is the algebra. -/
theorem chainIdeal_two : chainIdeal ![e₂₂ k, e₁₁ k] 2 = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← e₁₁_add_e₂₂ k]
  exact add_mem (TwoSidedIdeal.subset_span ⟨1, Nat.one_lt_two, rfl⟩)
    (TwoSidedIdeal.subset_span ⟨0, Nat.zero_lt_two, rfl⟩)

/-- The standard stratification of the upper triangular matrices by `e₂₂`, then `e₁₁`. -/
noncomputable def stratification : StandardStratification (TriangularTwo k) where
  length := 2
  idem := ![e₂₂ k, e₁₁ k]
  isIdempotentElem := by
    intro i
    fin_cases i
    · exact isIdempotentElem_e₂₂ k
    · exact isIdempotentElem_e₁₁ k
  chainIdeal_length := chainIdeal_two k
  projective := by
    intro i
    refine Ideal.projective_map_mk_of_mul_sub_mem _ _ (![e₂₂ k, e₁₁ k] i)
      (TwoSidedIdeal.subset_span ⟨i, Nat.lt_succ_self _, rfl⟩) fun x hx => ?_
    fin_cases i
    · have hx' : x.a = 0 := (mem_chainIdeal_one_iff k x).1 hx
      have h : x * e₂₂ k = x := by ext <;> simp [e₂₂, hx']
      show x * e₂₂ k - x ∈ _
      rw [h, sub_self]
      exact zero_mem _
    · show x * e₁₁ k - x ∈ chainIdeal ![e₂₂ k, e₁₁ k] 1
      rw [mem_chainIdeal_one_iff]
      simp [e₁₁, sub_eq_add_neg]

theorem stratification_length : (stratification k).length = 2 := rfl

theorem stratification_idem : (stratification k).idem = ![e₂₂ k, e₁₁ k] := rfl

/-- The stratum of `e₂₂`. -/
def stratumZero : Fin (stratification k).length := ⟨0, Nat.zero_lt_two⟩

/-- The stratum of `e₁₁`. -/
def stratumOne : Fin (stratification k).length := ⟨1, Nat.one_lt_two⟩

/-- The idempotent `e₁₁` becomes `1` modulo the second column. -/
theorem stratumIdem_stratumOne : (stratification k).stratumIdem (stratumOne k) = 1 := by
  show Ideal.Quotient.mk (chainIdeal ![e₂₂ k, e₁₁ k] 1) (e₁₁ k) = 1
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, mem_chainIdeal_one_iff]
  simp [e₁₁, sub_eq_add_neg]

/-- The algebra is its quotient by the ideal of no idempotent: the inverse of `A → A / J₀`. -/
noncomputable def quotientZero :
    TriangularTwo k ⧸ (stratification k).ideal (stratumZero k) →+* TriangularTwo k :=
  Ideal.Quotient.lift _ (RingHom.id _) fun a ha => by
    rwa [show (stratification k).ideal (stratumZero k) = ⊥ from chainIdeal_zero _,
      Ideal.mem_bot] at ha

@[simp]
theorem quotientZero_mk (x : TriangularTwo k) :
    quotientZero k (Ideal.Quotient.mk _ x) = x :=
  Ideal.Quotient.lift_mk _ _ _

@[simp]
theorem mk_quotientZero (x : TriangularTwo k ⧸ (stratification k).ideal (stratumZero k)) :
    Ideal.Quotient.mk _ (quotientZero k x) = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientZero_mk]

theorem quotientZero_smul (a : TriangularTwo k)
    (x : TriangularTwo k ⧸ (stratification k).ideal (stratumZero k)) :
    quotientZero k (a • x) = a * quotientZero k x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact quotientZero_mk k (a * x)

/-- The bimodule `(A / J₀) ē₀` of the stratum of `e₂₂` consists of the matrices whose entry
`(1, 1)` is zero. -/
theorem mem_standardBimodule_stratumZero
    (x : TriangularTwo k ⧸ (stratification k).ideal (stratumZero k)) :
    x ∈ (stratification k).standardBimodule (stratumZero k) ↔ (quotientZero k x).a = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientZero_mk]
  constructor
  · intro h
    have h' : Ideal.Quotient.mk _ (x * e₂₂ k) = Ideal.Quotient.mk _ x := (map_mul _ _ _).trans h
    have h'' := congrArg (fun y => (quotientZero k y).a) h'
    simpa [e₂₂] using h''.symm
  · intro h
    show Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ (e₂₂ k) = Ideal.Quotient.mk _ x
    rw [← map_mul]
    congr 1
    ext <;> simp [e₂₂, h]

/-- The bimodule `(A / J₀) ē₀` of the stratum of `e₂₂` is the second column. -/
noncomputable def standardBimoduleZeroEquiv :
    (stratification k).standardBimodule (stratumZero k) ≃ₗ[TriangularTwo k] colTwo k where
  toFun x := ⟨quotientZero k x.1, (mem_standardBimodule_stratumZero k x.1).1 x.2⟩
  invFun y := ⟨Ideal.Quotient.mk _ y.1,
    (mem_standardBimodule_stratumZero k _).2 ((quotientZero_mk k y.1).symm ▸ y.2)⟩
  left_inv x := Subtype.ext (mk_quotientZero k x.1)
  right_inv y := Subtype.ext (quotientZero_mk k y.1)
  map_add' x y := Subtype.ext (map_add (quotientZero k) x.1 y.1)
  map_smul' a x := Subtype.ext (quotientZero_smul k a x.1)

/-- A matrix acts on the bimodule `(A / J₁) ē₁ = k` of the stratum of `e₁₁` through its entry
`(1, 1)`. -/
theorem smul_standardBimodule_stratumOne (x : TriangularTwo k)
    (l : (stratification k).standardBimodule (stratumOne k)) : x • l = x.a • l := by
  obtain ⟨l, hl⟩ := l
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective l
  refine Subtype.ext ?_
  show Ideal.Quotient.mk (chainIdeal ![e₂₂ k, e₁₁ k] 1) (x * y) =
    Ideal.Quotient.mk (chainIdeal ![e₂₂ k, e₁₁ k] 1) (x.a • y)
  rw [Ideal.Quotient.eq, mem_chainIdeal_one_iff]
  simp [sub_eq_add_neg]

/-- The bimodule of the stratum of `e₁₁` is not zero. -/
theorem nontrivial_standardBimodule_stratumOne :
    Nontrivial ((stratification k).standardBimodule (stratumOne k)) := by
  refine ⟨⟨⟨1, ?_⟩, 0, ?_⟩⟩
  · show 1 * (stratification k).stratumIdem (stratumOne k) = 1
    rw [stratumIdem_stratumOne, mul_one]
  · intro h
    have h' : Ideal.Quotient.mk (chainIdeal ![e₂₂ k, e₁₁ k] 1) 1 = 0 := congrArg Subtype.val h
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_chainIdeal_one_iff] at h'
    exact one_ne_zero h'

/-- A standardization of the stratum of `e₁₁` on which `e₁₁` acts by zero is zero: `e₁₁` acts
on it as the identity. -/
theorem subsingleton_standardizationModule_stratumOne
    (Q : ModuleCat.{u} ((stratification k).StratumRing (stratumOne k)))
    (h : ∀ w : (stratification k).standardizationModule ⟨stratumOne k, Q⟩, e₁₁ k • w = 0) :
    Subsingleton ((stratification k).standardizationModule ⟨stratumOne k, Q⟩) := by
  have h1 : (stratification k).toStratumRing (stratumOne k) (stratumIdem_stratumOne k) (e₁₁ k) =
      1 :=
    Subtype.ext (coe_toStratumRing _ _ _ _)
  have key : ∀ w : (stratification k).standardizationModule ⟨stratumOne k, Q⟩, w = 0 := by
    intro w
    apply ((stratification k).standardizationAddEquiv (stratumOne k)
      (stratumIdem_stratumOne k) Q).injective
    have h2 := (stratification k).standardizationAddEquiv_smul (stratumOne k)
      (stratumIdem_stratumOne k) Q (e₁₁ k) w
    rw [h1, one_smul] at h2
    exact h2.symm.trans (congrArg _ (h w))
  exact ⟨fun v w => (key v).trans (key w).symm⟩

/-- The class of `t e₂₂` lies in the algebra `ē₀ (A / J₀) ē₀` of the stratum of `e₂₂`. -/
theorem mk_smul_e₂₂_mem_corner (t : k) :
    Ideal.Quotient.mk ((stratification k).ideal (stratumZero k)) (t • e₂₂ k) ∈
      Subsemigroup.corner ((stratification k).stratumIdem (stratumZero k)) := by
  rw [Subsemigroup.mem_corner_iff ((stratification k).isIdempotentElem_stratumIdem _)]
  have h₁ : e₂₂ k * t • e₂₂ k = t • e₂₂ k := by ext <;> simp [e₂₂]
  have h₂ : t • e₂₂ k * e₂₂ k = t • e₂₂ k := by ext <;> simp [e₂₂]
  exact ⟨(map_mul _ _ _).symm.trans (congrArg _ h₁), (map_mul _ _ _).symm.trans (congrArg _ h₂)⟩

/-- The entry `(1, 2)` of a member `[[0, b], [0, c]]` of the bimodule of the stratum of `e₂₂`,
as the member `b e₂₂` of the algebra `e₂₂ A e₂₂ = k` of the stratum. -/
noncomputable def entryStratumZero :
    (stratification k).standardBimodule (stratumZero k) →+
      (stratification k).StratumRing (stratumZero k) where
  toFun n := ⟨Ideal.Quotient.mk _ ((quotientZero k n.1).b • e₂₂ k), mk_smul_e₂₂_mem_corner k _⟩
  map_zero' := Subtype.ext <| by
    show Ideal.Quotient.mk _ ((quotientZero k 0).b • e₂₂ k) = 0
    rw [map_zero, zero_b, zero_smul, map_zero]
  map_add' m n := Subtype.ext <| by
    show Ideal.Quotient.mk _ ((quotientZero k (m.1 + n.1)).b • e₂₂ k) =
      Ideal.Quotient.mk _ ((quotientZero k m.1).b • e₂₂ k) +
        Ideal.Quotient.mk _ ((quotientZero k n.1).b • e₂₂ k)
    rw [map_add, add_b, add_smul, map_add]

/-- The entry `(1, 2)` of `n c` is that of `n` times `c`, for `c` in `e₂₂ A e₂₂`. -/
theorem entryStratumZero_op_smul (c : (stratification k).StratumRing (stratumZero k))
    (n : (stratification k).standardBimodule (stratumZero k)) :
    entryStratumZero k (MulOpposite.op c • n) = entryStratumZero k n * c := by
  refine Subtype.ext ?_
  show Ideal.Quotient.mk _ ((quotientZero k (n.1 * c.1)).b • e₂₂ k) =
    Ideal.Quotient.mk _ ((quotientZero k n.1).b • e₂₂ k) * c.1
  have hn : (quotientZero k n.1).a = 0 := (mem_standardBimodule_stratumZero k n.1).1 n.2
  rw [← mk_quotientZero k c.1, ← map_mul]
  congr 1
  ext <;> simp [e₂₂, hn]

/-- A standardization `A e₂₂ ⊗ Q` of the stratum of `e₂₂` on which `e₁₁` acts by zero is zero:
the additive map `[[0, b], [0, c]] ⊗ q ↦ b q` to `Q` takes `e₁₁ (e₁₂ ⊗ q) = e₁₂ ⊗ q` to `q`. -/
theorem subsingleton_standardizationModule_stratumZero
    (Q : ModuleCat.{u} ((stratification k).StratumRing (stratumZero k)))
    (h : ∀ w : (stratification k).standardizationModule ⟨stratumZero k, Q⟩, e₁₁ k • w = 0) :
    Subsingleton ((stratification k).standardizationModule ⟨stratumZero k, Q⟩) := by
  let π : Bimodule.balancedTensor (TriangularTwo k)
      ((stratification k).StratumRing (stratumZero k))
      ((stratification k).standardBimodule (stratumZero k)) Q →+ Q :=
    Bimodule.balancedTensor.liftAddHom ((smulAddHom _ Q).comp (entryStratumZero k))
      fun c n q => by
        show entryStratumZero k (MulOpposite.op c • n) • q = entryStratumZero k n • c • q
        rw [entryStratumZero_op_smul, mul_smul]
  let n : (stratification k).standardBimodule (stratumZero k) :=
    ⟨Ideal.Quotient.mk _ (e₁₂ k),
      (mem_standardBimodule_stratumZero k _).2 ((quotientZero_mk k (e₁₂ k)).symm ▸ rfl)⟩
  have h1 : entryStratumZero k n = 1 := Subtype.ext <| by
    show Ideal.Quotient.mk _ ((quotientZero k (Ideal.Quotient.mk _ (e₁₂ k))).b • e₂₂ k) =
      Ideal.Quotient.mk _ (e₂₂ k)
    rw [quotientZero_mk]
    exact congrArg _ (one_smul k (e₂₂ k))
  have h2 : e₁₁ k • n = n := Subtype.ext <| by
    show Ideal.Quotient.mk _ (e₁₁ k * e₁₂ k) = Ideal.Quotient.mk _ (e₁₂ k)
    congr 1
    ext <;> simp [e₁₁, e₁₂]
  have h' : ∀ w : Bimodule.balancedTensor (TriangularTwo k)
      ((stratification k).StratumRing (stratumZero k))
      ((stratification k).standardBimodule (stratumZero k)) Q, e₁₁ k • w = 0 := h
  have key : ∀ q : Q, q = 0 := by
    intro q
    have h3 := congrArg π (h' (Bimodule.balancedTensor.tmul _ _ n q))
    rw [Bimodule.balancedTensor.smul_tmul, h2, map_zero,
      Bimodule.balancedTensor.liftAddHom_tmul] at h3
    rw [← h3]
    show q = entryStratumZero k n • q
    rw [h1, one_smul]
  have : Subsingleton Q := ⟨fun p q => (key p).trans (key q).symm⟩
  exact Bimodule.balancedTensor.subsingleton_of_right

/-- A module with a filtration by standardizations on which `e₁₁` acts by zero is zero: `e₁₁`
acts as the identity on the standardizations of the stratum of `e₁₁`, and a standardization
`A e₂₂ ⊗ Q` of the stratum of `e₂₂` contains a copy `e₁₂ ⊗ Q` of `Q` that `e₁₁` fixes. -/
theorem subsingleton_of_hasFiltration_standardizationModule {V : Type*} [AddCommGroup V]
    [Module (TriangularTwo k) V]
    (h : Tilting.HasFiltration (TriangularTwo k)
      (fun x => (stratification k).standardizationModule x) V)
    (hV : ∀ v : V, e₁₁ k • v = 0) : Subsingleton V := by
  refine Tilting.HasFiltration.subsingleton_of_smul_eq_zero (e₁₁ k) ?_ h hV
  rintro ⟨⟨i, hi⟩, Q⟩ hQ
  match i, hi, Q, hQ with
  | 0, _, Q, hQ => exact subsingleton_standardizationModule_stratumZero k Q hQ
  | 1, _, Q, hQ => exact subsingleton_standardizationModule_stratumOne k Q hQ

/-- The second column has a filtration by standard modules: it is the standard module of the
stratum of `e₂₂`. -/
theorem hasFiltration_standardModule_colTwo :
    Tilting.HasFiltration (TriangularTwo k) (fun x => (stratification k).standardModule x)
      (colTwo k) :=
  ((stratification k).hasFiltration_standardModule_standardBimodule (stratumZero k)).of_linearEquiv
    (standardBimoduleZeroEquiv k)

/-- The dual of the second column has a filtration by standardizations. -/
theorem hasFiltration_standardizationModule_twistedDual_colTwo :
    Tilting.HasFiltration (TriangularTwo k)
      (fun x => (stratification k).standardizationModule x)
      (Module.TwistedDual (flip k) (colTwo k)) :=
  ((stratification k).hasFiltration_standardizationModule_of_standardModule
    (hasFiltration_standardModule_colTwo k)).of_linearEquiv (twistedDualColTwoEquiv k).symm

/-- The dual of a nonzero module on which every matrix acts through its entry `(1, 1)` has no
filtration by standardizations. -/
theorem not_hasFiltration_standardizationModule_twistedDual {M : Type*} [AddCommGroup M]
    [Module k M] [Module (TriangularTwo k) M] [IsScalarTower k (TriangularTwo k) M]
    [Nontrivial M] (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.a • m) :
    ¬ Tilting.HasFiltration (TriangularTwo k)
      (fun x => (stratification k).standardizationModule x)
      (Module.TwistedDual (flip k) M) := by
  intro h
  have := nontrivial_twistedDual k (M := M)
  refine not_subsingleton _ (subsingleton_of_hasFiltration_standardizationModule k h fun f => ?_)
  rw [smul_twistedDual_of_smul_eq_a k hM]
  exact zero_smul k f

/-- A nonzero module on which every matrix acts through its entry `(2, 2)` has no filtration by
standardizations, hence none by standard modules. -/
theorem not_hasFiltration_standardizationModule_of_smul_eq_c {M : Type*} [AddCommGroup M]
    [Module k M] [Module (TriangularTwo k) M] [Nontrivial M]
    (hM : ∀ (x : TriangularTwo k) (m : M), x • m = x.c • m) :
    ¬ Tilting.HasFiltration (TriangularTwo k)
      (fun x => (stratification k).standardizationModule x) M := by
  intro h
  refine not_subsingleton _ (subsingleton_of_hasFiltration_standardizationModule k h fun m => ?_)
  rw [hM]
  exact zero_smul k m

end TriangularTwo
