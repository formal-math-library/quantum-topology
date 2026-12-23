import Canon.NumberTheory.LocalField.Henselian
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

local notation "Ẑ" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))

namespace NT.Witnesses.NumberTheory.LocalField.Henselian

open CategoryTheory ProfiniteGrp.ProfiniteCompletion IntermediateField Polynomial

variable (p : ℕ) [Fact p.Prime]

local notation "Kb" => AlgebraicClosure (ZMod p)

/-- The arithmetic Frobenius `x ↦ x^p` of `𝔽̄_p/𝔽_p`. -/
noncomputable def frob : Kb ≃ₐ[ZMod p] Kb :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) Kb

theorem frob_apply (x : Kb) : frob p x = x ^ Fintype.card (ZMod p) := rfl

/-- `n ↦ Frob^n`, a homomorphism `ℤ → Gal(𝔽̄_p/𝔽_p)`. -/
noncomputable def frobHom :
    GrpCat.of (Multiplicative ℤ) ⟶ GrpCat.of (InfiniteGalois.profiniteGalGrp (ZMod p) Kb) :=
  GrpCat.ofHom (zpowersHom _ (frob p))

/-- The continuous homomorphism `Ẑ → Gal(𝔽̄_p/𝔽_p)` extending `n ↦ Frob^n`. -/
noncomputable def liftFrob : Ẑ ⟶ InfiniteGalois.profiniteGalGrp (ZMod p) Kb :=
  lift (frobHom p)

/-- `liftFrob` as a plain homomorphism into `Gal(𝔽̄_p/𝔽_p)`. -/
noncomputable def liftFrobHom : Ẑ →* (Kb ≃ₐ[ZMod p] Kb) :=
  (liftFrob p).hom.toMonoidHom

theorem continuous_liftFrobHom : Continuous (liftFrobHom p) :=
  (liftFrob p).hom.continuous

theorem liftFrob_etaFn (n : Multiplicative ℤ) :
    liftFrobHom p (etaFn _ n) = frob p ^ Multiplicative.toAdd n :=
  ConcreteCategory.congr_hom (lift_eta (frobHom p)) n

/-- An element of `𝔽̄_p` fixed by `Frob` lies in `𝔽_p`. -/
theorem mem_bot_of_frob_eq {x : Kb} (hx : frob p x = x) :
    x ∈ (⊥ : IntermediateField (ZMod p) Kb) := by
  rw [mem_bot]
  by_contra hne
  classical
  set q := Fintype.card (ZMod p)
  have hq : 1 < q := Fintype.one_lt_card
  let Z : Finset Kb := insert x (Finset.univ.image (algebraMap (ZMod p) Kb))
  have hZ : Z.val ⊆ (X ^ q - X : Kb[X]).roots := by
    intro y hy
    have hy' : y ∈ Z := hy
    rw [mem_roots (FiniteField.X_pow_card_sub_X_ne_zero Kb hq), IsRoot, eval_sub, eval_pow, eval_X,
      sub_eq_zero]
    rcases Finset.mem_insert.1 hy' with rfl | hy'
    · exact hx
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy'
      rw [← map_pow, FiniteField.pow_card]
  have hcard := card_le_degree_of_subset_roots hZ
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq Kb hq, Finset.card_insert_of_notMem
    (fun h => hne (by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨a, rfl⟩)),
    Finset.card_image_of_injective _ (algebraMap (ZMod p) Kb).injective, Finset.card_univ] at hcard
  omega

/-- `⟨Frob⟩` is dense in `Gal(𝔽̄_p/𝔽_p)`. -/
theorem topologicalClosure_zpowers_frob :
    (Subgroup.zpowers (frob p)).topologicalClosure = ⊤ := by
  let H : ClosedSubgroup (Kb ≃ₐ[ZMod p] Kb) :=
    ⟨(Subgroup.zpowers (frob p)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  have h1 := InfiniteGalois.fixingSubgroup_fixedField H
  have h2 : fixedField H.1 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact mem_bot_of_frob_eq p ((mem_fixedField_iff _ _).1 hx _
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
  rw [h2, fixingSubgroup_bot] at h1
  exact h1.symm

theorem liftFrob_surjective : Function.Surjective (liftFrobHom p) := by
  have hc : IsClosed (Set.range (liftFrobHom p)) :=
    (isCompact_range (continuous_liftFrobHom p)).isClosed
  have hsub : ((Subgroup.zpowers (frob p) : Subgroup (Kb ≃ₐ[ZMod p] Kb)) : Set _) ⊆
      Set.range (liftFrobHom p) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨etaFn _ (Multiplicative.ofAdd n), liftFrob_etaFn p _⟩
  intro σ
  have hσ : σ ∈ (Subgroup.zpowers (frob p)).topologicalClosure := by
    rw [topologicalClosure_zpowers_frob]
    trivial
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hσ
  exact closure_minimal hsub hc hσ

/-- The degree-`n` extension `𝔽_{p^n}` of `𝔽_p` inside `𝔽̄_p`. -/
noncomputable def layer (n : ℕ) : IntermediateField (ZMod p) Kb :=
  (IsAlgClosed.lift (M := Kb) (R := ZMod p) (S := GaloisField p n)).fieldRange

instance (n : ℕ) : FiniteDimensional (ZMod p) (layer p n) :=
  LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv

instance (n : ℕ) : Finite (layer p n) :=
  Module.finite_of_finite (ZMod p)

theorem finrank_layer {n : ℕ} (hn : n ≠ 0) : Module.finrank (ZMod p) (layer p n) = n :=
  (AlgEquiv.ofInjectiveField _).toLinearEquiv.finrank_eq.symm.trans (GaloisField.finrank p hn)

theorem restrictNormalHom_frob (n : ℕ) :
    AlgEquiv.restrictNormalHom (layer p n) (frob p) =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (layer p n) := by
  ext x
  simp only [AlgEquiv.restrictNormalHom_apply]
  rfl

/-- `Frob^m` fixes `𝔽_{p^n}` only if `n ∣ m`. -/
theorem dvd_of_frob_zpow_mem {n : ℕ} (hn : n ≠ 0) {m : ℤ}
    (h : frob p ^ m ∈ (layer p n).fixingSubgroup) : (n : ℤ) ∣ m := by
  rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_zpow, restrictNormalHom_frob] at h
  rw [← finrank_layer p hn, ← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact orderOf_dvd_iff_zpow_eq_one.2 h

theorem liftFrob_injective : Function.Injective (liftFrobHom p) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  apply Subtype.ext
  funext N
  set n := N.toSubgroup.index with hn_def
  have hn : n ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hU : IsOpen (liftFrobHom p ⁻¹' ((layer p n).fixingSubgroup : Set _)) :=
    (fixingSubgroup_isOpen (layer p n)).preimage (continuous_liftFrobHom p)
  have hcont : Continuous fun y : Ẑ => y.val N :=
    (continuous_apply N).comp continuous_subtype_val
  have hW : IsOpen {y : Ẑ | y.val N = x.val N} := by
    have : DiscreteTopology ((ProfiniteGrp.ProfiniteCompletion.diagram
      (GrpCat.of (Multiplicative ℤ))).obj N) := ⟨rfl⟩
    exact hcont.isOpen_preimage {x.val N} (isOpen_discrete _)
  obtain ⟨_, ⟨hyU, hyW⟩, m, rfl⟩ :=
    (denseRange (GrpCat.of (Multiplicative ℤ))).inter_open_nonempty _ (hU.inter hW)
      ⟨x, by simp [hx, one_mem], rfl⟩
  have hyU' : frob p ^ (Multiplicative.toAdd (m : Multiplicative ℤ) : ℤ) ∈
      (layer p n).fixingSubgroup := by
    rw [← liftFrob_etaFn]
    exact hyU
  obtain ⟨c, hc⟩ := dvd_of_frob_zpow_mem p hn hyU'
  have hm : m ∈ N.toSubgroup := by
    have : m = Multiplicative.ofAdd c ^ n := by
      rw [← ofAdd_nsmul, nsmul_eq_mul, ← hc, ofAdd_toAdd]
    rw [this]
    exact Subgroup.pow_index_mem _ _
  rw [← hyW]
  exact (QuotientGroup.eq_one_iff m).2 hm

/-- `Ẑ ≃ Gal(𝔽̄_p/𝔽_p)`, `1 ↦ Frob`, as topological groups. -/
noncomputable def zhatEquiv : Ẑ ≃ₜ* (Kb ≃ₐ[ZMod p] Kb) :=
  let e : Ẑ ≃* (Kb ≃ₐ[ZMod p] Kb) :=
    MulEquiv.ofBijective (liftFrobHom p) ⟨liftFrob_injective p, liftFrob_surjective p⟩
  haveI : T2Space (Kb ≃ₐ[ZMod p] Kb) := krullTopology_t2
  { e with
    continuous_toFun := continuous_liftFrobHom p
    continuous_invFun :=
      (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
        (continuous_liftFrobHom p)).symm.continuous }

/-- The isomorphism `G_{𝔽_p} ≃ Ẑ` sending the Frobenius to `1`. -/
noncomputable def galoisEquiv : Field.absoluteGaloisGroup (ZMod p) ≃ₜ* Ẑ :=
  (zhatEquiv p).symm

/-- The prime field `𝔽_p` is quasi-finite. -/
instance isQuasiFiniteField_zmod : IsQuasiFiniteField (ZMod p) :=
  ⟨inferInstance, ⟨galoisEquiv p⟩⟩

/-- The distinguished generator of `G_{𝔽_p}`: the Frobenius `x ↦ x^p`. -/
noncomputable def generator : IsQuasiFiniteField.Generator (ZMod p) where
  galoisEquiv := galoisEquiv p
  frobenius_of_finite _ x := by
    have h := liftFrob_etaFn p (Multiplicative.ofAdd (1 : ℤ))
    rw [toAdd_ofAdd, zpow_one] at h
    rw [Nat.card_eq_fintype_card, ← frob_apply, ← h]
    rfl

/-- `𝔽_2` is a quasi-finite field (`G_{𝔽_2} ≃ Ẑ`, Frobenius `↦ 1`). -/
theorem isQuasiFiniteField_zmod_two : IsQuasiFiniteField (ZMod 2) :=
  isQuasiFiniteField_zmod 2

/-- The Frobenius `x ↦ x²` as the distinguished generator of `G_{𝔽_2}`. -/
noncomputable def generatorZModTwo : IsQuasiFiniteField.Generator (ZMod 2) :=
  generator 2

end NT.Witnesses.NumberTheory.LocalField.Henselian
