/-
The vector representation of the restricted quantum group of type A is a tilting module at every
value of the parameter.
-/
import Canon.Lemmas.FurtherTheory.TiltingField.WeylDimension
import Canon.Lemmas.Tilting.Spherical
import Canon.Lemmas.Tilting.TypeA.VectorModule
import Canon.Lemmas.RootSystem.TypeASimple
import Canon.Lemmas.Tilting.Character.Weyl
import Canon.Lemmas.Tilting.General.SimpleWeyl
import Canon.Lemmas.Tilting.TypeA.VectorRepresentation
import Canon.Tilting.Category

/-!
# The vector representation is a tilting module

Let `n ≥ 1`, let `k` be a field of characteristic zero and `ζ` a unit of `k`, a root of unity of any
order included.

* `VerlindeSL.vectorModule n ζ`: the vector representation of the restricted quantum group of type
  `A_n` at `ζ`, as a finite-dimensional representation.
* `VerlindeSL.eq_bot_or_eq_top_vectorModule`: it is simple.
* `VerlindeSL.exists_linearEquiv_weylModule_vector`: it is the Weyl module of the first fundamental
  weight, as both have dimension `n + 1`.
* `VerlindeSL.isIndecomposableTilting_vectorModule`: it is the indecomposable tilting module of the
  first fundamental weight.
-/

open CategoryTheory QuantumGroup Tilting

universe u

namespace VerlindeSL

section Vector

variable (n : ℕ) {k : Type u} [Field k] (ζ : kˣ)

/-- The vector representation of the restricted quantum group of type `A_n` at `ζ`, on column
vectors of length `n + 1`. -/
noncomputable def vectorModule :
    Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) k ζ) where
  V := Fin (n + 1) → k
  ρ := TypeAVector.restrictedAction n k ζ

variable {n}

/-- A subspace of the vector representation stable under the quantum group is zero or
everything. -/
theorem eq_bot_or_eq_top_vectorModule {N : Submodule k (vectorModule n ζ).V}
    (hN : ∀ a, ∀ v ∈ N, (vectorModule n ζ).ρ a v ∈ N) : N = ⊥ ∨ N = ⊤ := by
  let b : Module.Basis (Fin (n + 1)) k (vectorModule n ζ).V := Pi.basisFun k _
  have hb : ∀ a, b a = (Pi.single a 1 : Fin (n + 1) → k) := Pi.basisFun_apply k _
  have hE : ∀ (i : Fin n) a, (vectorModule n ζ).ρ (RestrictedUq.E _ k ζ i 1) (b a) =
      if a = i.succ then b i.castSucc else 0 := fun i a => by
    rw [hb, hb]
    exact TypeAVector.restrictedAction_E_single k ζ i a
  have hF : ∀ (i : Fin n) a, (vectorModule n ζ).ρ (RestrictedUq.F _ k ζ i 1) (b a) =
      if a = i.castSucc then b i.succ else 0 := fun i a => by
    rw [hb, hb]
    exact TypeAVector.restrictedAction_F_single k ζ i a
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h0
  -- the basis vectors are in `N` together
  have hzero : ∀ a, b a ∈ N ↔ b 0 ∈ N := fun a => by
    induction a using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih =>
      refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ ih
      · simpa [hE] using hN (RestrictedUq.E _ k ζ i 1) _ h
      · simpa [hF] using hN (RestrictedUq.F _ k ζ i 1) _ h
  -- one of them is in `N`
  have hex : b 0 ∈ N := by
    have hsum := b.sum_repr v
    by_cases h : ∃ i : Fin n, b.repr v i.succ ≠ 0
    · obtain ⟨i, hi⟩ := h
      have := hN (RestrictedUq.E _ k ζ i 1) _ hv
      rw [← hsum, map_sum] at this
      simp only [map_smul, hE, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      exact (hzero _).1 ((N.smul_mem_iff hi).1 this)
    · rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by
        rw [not_not.1 fun hi => h ⟨i, hi⟩, zero_smul], add_zero] at hsum
      refine (N.smul_mem_iff fun h00 => hv0 ?_).1 (hsum ▸ hv)
      rw [← hsum, h00, zero_smul]
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact (hzero a).2 hex

end Vector

variable {n : ℕ}

open JacobiTrudi in
/-- The dimension of the Weyl module of the first fundamental weight of type `A_n`: its character is
the complete function of degree one of the `e^(ε_a)`. -/
theorem finrank_weylModule_vector {k : Type*} [Field k] (ζ : kˣ) :
    Module.finrank k (WeylModule (CartanDatum.typeA n) k ζ
      (CartanDatum.typeAWeight n (Pi.single 0 1))) = n + 1 := by
  have hC := CartanDatum.isFiniteType_typeA n
  have ha : Antitone (Pi.single 0 1 : Fin (n + 1) → ℕ) := fun i j hij => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [Fin.le_zero_iff.1 hij]
    · rw [Pi.single_eq_of_ne hj]
      exact Nat.zero_le _
  have hw : CartanDatum.typeAWeight n (Pi.single 0 1) =
      CartanDatum.typeAWeight n fun i => ((Pi.single 0 1 : Fin (n + 1) → ℕ) i : ℤ) := by
    congr 1
    funext i
    simp [Pi.single_apply]
  have hd : (CartanDatum.typeA n).IsDominant (CartanDatum.typeAWeight n (Pi.single 0 1)) :=
    fun i => by
      rw [hw, CartanDatum.typeAWeight_apply, sub_nonneg, Nat.cast_le]
      exact ha Fin.castSucc_lt_succ.le
  obtain ⟨ι, _, b, wt, hb, -⟩ := exists_basis_weylModule_mem_weightSpace _ hC k ζ hd
  -- the sum of the coefficients
  let φ : AddMonoidAlgebra ℤ (Fin n → ℤ) →+* ℤ :=
    AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) 1 fun _ _ => Commute.one_right _
  have hφ : ∀ μ, φ (AddMonoidAlgebra.single μ 1) = 1 := fun μ => by simp [φ]
  have h1 : completeHom (fun _ : Fin (n + 1) => (1 : ℤ)) 1 = n + 1 := by
    rw [completeHom, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show geomSeries (1 : ℤ) = PowerSeries.mk 1 from PowerSeries.ext fun d => by simp [geomSeries],
      PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, Nat.choose_succ_self_right,
      Nat.cast_add_one]
  have h := congrArg φ (character_weylModule _ ζ hC hd)
  rw [RestrictedUq.character_eq_sum_of_basis _ b wt hb, hw,
    CartanDatum.weylCharacter_typeAWeight_eq_jtDet ha, map_jtDet, map_sum, jtDet,
    Matrix.det_of_isUpperTriangular fun i j (hij : id j < id i) => ?_] at h
  · have h0 : ∀ i : Fin (n + 1), ((Pi.single 0 1 : Fin (n + 1) → ℕ) i : ℤ) - i + i =
        ((Pi.single 0 1 : Fin (n + 1) → ℕ) i : ℕ) := fun i => sub_add_cancel _ _
    simp only [hφ, Finset.sum_const, Finset.card_univ, nsmul_one, Fin.prod_univ_succ,
      Matrix.of_apply, map_completeHom, CartanDatum.typeAExp, h0, extend_natCast, Pi.single_eq_same,
      h1, Pi.single_eq_of_ne (Fin.succ_ne_zero _), completeHom_zero, Finset.prod_const_one,
      mul_one] at h
    rw [Module.finrank_eq_card_basis b]
    exact_mod_cast h
  · rw [Matrix.of_apply, extend_of_neg]
    have : (Pi.single 0 1 : Fin (n + 1) → ℕ) i = 0 := Pi.single_eq_of_ne (Fin.ne_zero_of_lt hij) _
    simp only [id_eq, Fin.lt_def] at hij
    omega

variable {k : Type u} [Field k]

/-- The vector representation is the Weyl module of the first fundamental weight. -/
theorem exists_linearEquiv_weylModule_vector (hn : 1 ≤ n) [Algebra ℚ k] (ζ : kˣ) :
    (CartanDatum.typeA n).IsDominant (CartanDatum.typeAWeight n (Pi.single 0 1)) ∧
    ∃ e : WeylModule (CartanDatum.typeA n) k ζ (CartanDatum.typeAWeight n (Pi.single 0 1)) ≃ₗ[k]
        (vectorModule n ζ).V,
      Hopf.IsRepHom (WeylModule.action (CartanDatum.typeA n) k ζ _) (vectorModule n ζ).ρ
        e.toLinearMap := by
  have hC : (CartanDatum.typeA n).IsFiniteType := (CartanDatum.isSimple_typeA hn).1
  have hv0 : (Pi.single 0 1 : Fin (n + 1) → k) ≠ 0 := fun h => by simpa using congrFun h 0
  obtain ⟨hd, f, hf, hfv⟩ := isDominant_and_exists_isRepHom_weylModule (CartanDatum.typeA n) ζ hC
    (TypeAVector.single_mem_weightSpace k ζ 0) hv0 (fun i r hr => by
      rcases r with _ | _ | r
      · exact absurd rfl hr
      · exact (TypeAVector.restrictedAction_E_single k ζ i 0).trans
          (if_neg (Fin.succ_ne_zero i).symm)
      · exact DFunLike.congr_fun (TypeAVector.restrictedAction_E_eq_zero k ζ i r) _)
  have hfin := finite_weylModule (CartanDatum.typeA n) hC ζ hd
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    refine (eq_bot_or_eq_top_vectorModule ζ (N := LinearMap.range f) ?_).resolve_left
      fun h => hv0 ?_
    · rintro a _ ⟨w, rfl⟩
      exact ⟨_, hf.apply a w⟩
    · exact (Submodule.mem_bot k).1 (h ▸ ⟨_, hfv⟩)
  have hdim : Module.finrank k (WeylModule (CartanDatum.typeA n) k ζ
      (CartanDatum.typeAWeight n (Pi.single 0 1))) = Module.finrank k (Fin (n + 1) → k) := by
    rw [finrank_weylModule_vector ζ, Module.finrank_fin_fun]
  exact ⟨hd, LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩, hf⟩

/-- **The vector representation is a tilting module** at every value of the parameter: the
indecomposable one of the first fundamental weight. -/
theorem isIndecomposableTilting_vectorModule (hn : 1 ≤ n) [Algebra ℚ k] (ζ : kˣ) :
    IsIndecomposableTilting (CartanDatum.typeA n) ζ (CartanDatum.typeAWeight n (Pi.single 0 1))
      (vectorModule n ζ) := by
  have hC : (CartanDatum.typeA n).IsFiniteType := (CartanDatum.isSimple_typeA hn).1
  have hv0 : (Pi.single 0 1 : Fin (n + 1) → k) ≠ 0 := fun h => by simpa using congrFun h 0
  have hwt := TypeAVector.single_mem_weightSpace k ζ (0 : Fin (n + 1))
  obtain ⟨hd, e, he⟩ := exists_linearEquiv_weylModule_vector hn ζ
  let _ : Module (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) k ζ)
    (vectorModule n ζ).V := Module.compHom _ (vectorModule n ζ).ρ.toRingHom
  have htilt := isTilting_weylModule_of_isSimple (CartanDatum.typeA n) ζ hC hd fun N => by
    refine (eq_bot_or_eq_top_vectorModule ζ (N := (N.restrictScalars k).map e.toLinearMap) ?_).imp
      (fun h => ?_) fun h => ?_
    · rintro a _ ⟨w, hw, rfl⟩
      exact ⟨_, N.smul_mem a hw, he.apply a w⟩
    · rwa [Submodule.map_eq_bot_iff, Submodule.restrictScalars_eq_bot_iff] at h
    · refine Submodule.eq_top_iff'.2 fun w => ?_
      obtain ⟨w', hw', h'⟩ : e w ∈ (N.restrictScalars k).map e.toLinearMap :=
        h ▸ Submodule.mem_top
      rwa [← e.injective h']
  refine ⟨⟨RestrictedUq.IsTypeOne.of_surjective he e.surjective (WeylModule.isTypeOne _ k ζ _),
    HasFiltration.of_linearEquiv (he.toLinearEquiv e) htilt.1,
    HasFiltration.of_linearEquiv (he.toLinearEquiv e) htilt.2⟩,
    ⟨⟨⟨_, 0, hv0⟩⟩, fun p hp => ?_⟩, (Submodule.ne_bot_iff _).2 ⟨_, hwt, hv0⟩, fun y hy => ?_⟩
  · refine (eq_bot_or_eq_top_vectorModule ζ (N := LinearMap.ker p.1) fun a v hv => ?_).symm.imp
      (fun h => Hopf.FDRep.hom_ext (LinearMap.ker_eq_top.1 h)) fun h =>
      Hopf.FDRep.hom_ext (LinearMap.ext fun v => LinearMap.ker_eq_bot.1 h ?_)
    · rw [LinearMap.mem_ker] at hv ⊢
      exact (Hopf.IsRepHom.apply p.2 a v).trans (by rw [hv, map_zero])
    · exact congrArg (fun f : vectorModule n ζ ⟶ vectorModule n ζ => f.1 v) hp
  · exact WeylModule.sub_mem_closure_of_weightSpace_ne_bot _ ζ
      (RestrictedUq.weightSpace_ne_bot_of_injective he.symm e.symm.injective hy)

end VerlindeSL
