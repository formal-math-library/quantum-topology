import Canon.Cluster.CoordinateSequence
import Canon.Lemmas.Cluster.QuantumDouble
import Canon.Lemmas.QuantumTorus.AntiInvolution
import Canon.Lemmas.QuantumTorus.InverseParameter

/-!
# Quantum cluster coordinates as generators of quantum tori

The generators of the quantum torus of a form are the quantum cluster coordinates of a seed.  After
a sequence of mutations the coordinates are the images of the generators of another quantum torus
under an isomorphism of the skew fields of fractions, which commutes with the conjugations and sends
central monomials to central monomials.

## Main results

* `Published5.map_coordinatesAlong`, `Published5.coordinatesAlong_comp`: ring homomorphisms and
  changes of indices.
* `Published5.exists_algEquiv_coordinatesAlong`: the isomorphism of skew fields.
-/

open Cluster MulOpposite Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

namespace Published5

section Naturality

variable {D E : Type*} [DivisionRing D] [DivisionRing E] {I J : Type*} [DecidableEq I]
  [DecidableEq J]

/-- Ring homomorphisms carry the coordinates after mutations to such coordinates. -/
theorem map_coordinatesAlong (f : D →+* E) (q : D) (ε : I → I → ℚ) (X : I → D) (ks : List I)
    (i : I) :
    f (coordinatesAlong q ε X ks i) = coordinatesAlong (f q) ε (fun j => f (X j)) ks i := by
  induction ks generalizing ε X with
  | nil => rfl
  | cons k ks ih =>
    rw [coordinatesAlong, coordinatesAlong, ih]
    congr 1
    funext j
    split_ifs
    · rw [map_inv₀]
    · simp [IsQuantumXVariety.mutationFactor, map_list_prod, List.map_map, Function.comp_def,
        map_zpow₀]

/-- Coordinates after mutations in a part of the indices. -/
theorem coordinatesAlong_comp (q : D) (ε : J → J → ℚ) (X : J → D) {σ : I → J}
    (hσ : Function.Injective σ) (ks : List I) (i : I) :
    coordinatesAlong q (fun a b => ε (σ a) (σ b)) (fun a => X (σ a)) ks i =
      coordinatesAlong q ε X (ks.map σ) (σ i) := by
  induction ks generalizing ε X with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons, coordinatesAlong, coordinatesAlong, ← ih]
    congr 1
    · funext a b
      simp only [CoordinateSeed.mutateExchange, hσ.eq_iff]
    · funext a
      simp only [hσ.eq_iff]

end Naturality

section Step

variable {R : Type*} [CommRing R] [IsDomain R] {κ : Rˣ} {I : Type*} [Finite I] [DecidableEq I]

omit [Finite I] in
/-- The coordinates after one mutation, with the factors of the mutation formula on the left. -/
theorem coordinatesAlong_singleton {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hω : ∀ x, ω x x = 0) {k i : I}
    (hi : i ≠ k) (n : ℕ) :
    (ω (Pi.single i 1) (Pi.single k 1) = n → coordinatesAlong (algebraMap R _ (κ⁻¹ : Rˣ))
        (fun i j => (ω (Pi.single i 1) (Pi.single j 1) : ℚ))
        (fun i => toFractionField κ ω (e κ ω (Pi.single i 1))) [k] i =
      dilogPoly κ (toFractionField κ ω (e κ ω (Pi.single k 1))) n *
        toFractionField κ ω (e κ ω (Pi.single i 1))) ∧
    (ω (Pi.single i 1) (Pi.single k 1) = -n → coordinatesAlong (algebraMap R _ (κ⁻¹ : Rˣ))
        (fun i j => (ω (Pi.single i 1) (Pi.single j 1) : ℚ))
        (fun i => toFractionField κ ω (e κ ω (Pi.single i 1))) [k] i =
      (dilogPoly κ (toFractionField κ ω (e κ ω (Pi.single k 1)))⁻¹ n)⁻¹ *
        toFractionField κ ω (e κ ω (Pi.single i 1))) := by
  set v : I → ℤ := Pi.single k 1
  have hX := isTwisted_toFractionField_e (R := R) κ ω
  have hc (b : I → ℤ) := IsQuantumDouble.dilogRatio_mul_eq (q := κ)
    (y := toFractionField (R := R) κ ω (e κ ω b))
    (g := toFractionField (R := R) κ ω (e κ ω (Pi.single i 1))) (s := ω (Pi.single i 1) b) (by
      rw [hX.mul_comm', form_swap hω (Pi.single i 1), sub_neg_eq_add, ← two_mul, smul_mul_assoc])
  have hpoly (x : FractionField R κ ω) : ((List.range n).map fun a : ℕ =>
      1 + algebraMap R (FractionField R κ ω) (κ⁻¹ : Rˣ) ^ (2 * a + 1) * x).prod =
        dilogPoly κ⁻¹ x n := by
    simp only [dilogPoly_eq_prod_range, Algebra.smul_def, map_pow]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    rw [coordinatesAlong, coordinatesAlong, if_neg hi, Int.floor_intCast, form_swap hω, h]
  · have h1 := hc v
    rw [h, dilogRatio_natCast, dilogRatio_natCast] at h1
    rw [IsQuantumDouble.mutationFactor_of_nonpos _ _ (by omega), Int.natAbs_neg,
      Int.natAbs_natCast, hpoly, h1]
  · have h1 := hc (-v)
    rw [map_neg, h, neg_neg, dilogRatio_natCast, dilogRatio_natCast, hX.map_neg hω] at h1
    rw [IsQuantumDouble.mutationFactor_of_nonneg (Algebra.commutes _ _) (by omega), neg_neg,
      Int.natAbs_natCast, hpoly]
    exact (SemiconjBy.inv_right₀ h1.symm).eq

/-- **One mutation.** The coordinates after the mutation at `k` are the images of the generators of
the quantum torus of the mutated form under a quantum mutation of skew fields. -/
theorem exists_algEquiv_mutation {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hω : ∀ x, ω x x = 0) (k : I) :
    ∃ (ω' : (I → ℤ) →+ (I → ℤ) →+ ℤ) (M : (I → ℤ) ≃+ (I → ℤ))
      (g : FractionField R κ ω' ≃ₐ[R] FractionField R κ ω),
      (∀ a b, ω (M a) (M b) = ω' a b) ∧
      (∀ i j, (ω' (Pi.single i 1) (Pi.single j 1) : ℚ) = CoordinateSeed.mutateExchange
        (fun i j => (ω (Pi.single i 1) (Pi.single j 1) : ℚ)) k i j) ∧
      (∀ i, g (toFractionField κ ω' (e κ ω' (Pi.single i 1))) =
        coordinatesAlong (algebraMap R _ (κ⁻¹ : Rˣ))
          (fun i j => (ω (Pi.single i 1) (Pi.single j 1) : ℚ))
          (fun i => toFractionField κ ω (e κ ω (Pi.single i 1))) [k] i) ∧
      ∀ x, g (toFractionField κ ω' (e κ ω' x)) =
        dilogRatio κ (toFractionField κ ω (e κ ω (Pi.single k 1))) (ω (M x) (Pi.single k 1)) *
          toFractionField κ ω (e κ ω (M x)) := by
  cases nonempty_fintype I
  set v : I → ℤ := Pi.single k 1 with hv
  let w : I → ℤ := fun i => if i = k then -2 else max (ω v (Pi.single i 1)) 0
  let d : (I → ℤ) →+ ℤ := ∑ i, w i • Pi.evalAddMonoidHom (fun _ => ℤ) i
  have hd (i : I) : d (Pi.single i 1) = w i := by
    simp [d, AddMonoidHom.finsetSum_apply, Pi.single_apply]
  have hdv : d v = -2 := (hd k).trans (if_pos rfl)
  let M₀ : (I → ℤ) →+ (I → ℤ) := AddMonoidHom.id _ + (zmultiplesHom (I → ℤ) v).comp d
  have hM₀ (a : I → ℤ) : M₀ a = a + d a • v := rfl
  have hMM (a : I → ℤ) : M₀ (M₀ a) = a := by
    rw [hM₀, hM₀, map_add, map_zsmul, hdv]
    module
  let M : (I → ℤ) ≃+ (I → ℤ) := M₀.toAddEquiv M₀ (AddMonoidHom.ext hMM) (AddMonoidHom.ext hMM)
  have hMk : M v = -v := by
    change M₀ v = -v
    rw [hM₀, hdv]
    module
  have hMi {i : I} (hi : i ≠ k) :
      M (Pi.single i 1) = Pi.single i 1 + max (ω v (Pi.single i 1)) 0 • v := by
    change M₀ _ = _
    rw [hM₀, hd]
    simp only [w, if_neg hi]
  let ω' : (I → ℤ) →+ (I → ℤ) →+ ℤ := (ω.comp M₀).compl₂ M₀
  have hM (a b : I → ℤ) : ω (M a) (M b) = ω' a b := rfl
  refine ⟨ω', M, flipEquiv hω M hM v (Pi.evalAddMonoidHom _ k) (by simp [v]), hM, fun i j => ?_,
    fun i => ?_, flipEquiv_e hω M hM v _ _⟩
  · have hs (a b : I → ℤ) : ω b a = -ω a b := form_swap hω a b
    rw [← hM, CoordinateSeed.mutateExchange]
    by_cases hi : i = k
    · rw [if_pos (Or.inl hi), hi, ← hv, hMk, map_neg, AddMonoidHom.neg_apply]
      by_cases hj : j = k
      · rw [hj, ← hv, hMk, map_neg, hω]
        simp
      · rw [hMi hj, map_add, map_zsmul, hω]
        simp
    · by_cases hj : j = k
      · rw [if_pos (Or.inr hj), hj, ← hv, hMk, hMi hi, map_neg, map_add, AddMonoidHom.add_apply,
          map_zsmul, AddMonoidHom.smul_apply, hω]
        simp
      · rw [if_neg (by tauto), hMi hi, hMi hj, hs v (Pi.single i 1)]
        simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hω,
          hs v (Pi.single i 1), smul_eq_mul]
        generalize ω v (Pi.single i 1) = a
        generalize ω v (Pi.single j 1) = b
        generalize ω (Pi.single i 1) (Pi.single j 1) = c
        have key : c + max a 0 * b + max b 0 * (-a + max a 0 * 0) =
            if 0 < -a * b then c + |-a| * b else c := by
          rw [abs_neg]
          rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb <;>
            simp only [max_eq_left, max_eq_right, ha, hb, abs_of_nonneg, abs_of_nonpos] <;>
            split_ifs <;> nlinarith
        exact_mod_cast congrArg (Int.cast (R := ℚ)) key
  · rw [flipEquiv_e]
    by_cases hi : i = k
    · rw [hi, ← hv, hMk, map_neg, AddMonoidHom.neg_apply, hω, neg_zero, dilogRatio_zero, one_mul,
        (isTwisted_toFractionField_e (R := R) κ ω).map_neg hω, coordinatesAlong, coordinatesAlong,
        if_pos rfl]
    · rw [hMi hi]
      rcases le_total (ω v (Pi.single i 1)) 0 with h0 | h0
      · obtain ⟨n, hn⟩ : ∃ n : ℕ, ω (Pi.single i 1) v = n :=
          ⟨(ω (Pi.single i 1) v).toNat, by rw [form_swap hω v]; omega⟩
        rw [max_eq_right h0, zero_smul, add_zero, hn, dilogRatio_natCast,
          (coordinatesAlong_singleton hω hi n).1 hn]
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
        have hn' : ω (Pi.single i 1) v = -n := by rw [form_swap hω v, hn]
        rw [max_eq_left h0, hn, map_add, AddMonoidHom.add_apply, natCast_zsmul, map_nsmul,
          AddMonoidHom.nsmul_apply, hω, smul_zero, add_zero, hn',
          dilogRatio_neg_mul_toFractionField_e hω v _ n hn,
          (coordinatesAlong_singleton hω hi n).2 hn']

/-- A homomorphism of skew fields that sends the generators to elements fixed by the conjugation
commutes with the conjugations. -/
theorem antiHom_apply_of_forall_e {Λ Λ' : Type*} [AddCommGroup Λ] [UniqueSums Λ] [AddCommGroup Λ']
    [UniqueSums Λ'] {ω : Λ →+ Λ →+ ℤ} {ω' : Λ' →+ Λ' →+ ℤ} (hω : ∀ x, ω x x = 0)
    (hω' : ∀ x, ω' x x = 0) {σ : R →+* R} (hσi : Function.Injective σ)
    (hσ : σ (κ : R) = ((κ⁻¹ : Rˣ) : R)) {g : FractionField R κ ω' →ₐ[R] FractionField R κ ω}
    (hg : ∀ x, antiHom σ hσi hσ hω (g (toFractionField κ ω' (e κ ω' x))) =
      op (g (toFractionField κ ω' (e κ ω' x)))) (y : FractionField R κ ω') :
    antiHom σ hσi hσ hω (g y) = op (g (unop (antiHom σ hσi hσ hω' y))) := by
  have h (P : QuantumTorus R κ ω') : antiHom σ hσi hσ hω (g (toFractionField κ ω' P)) =
      op (g (unop (antiHom σ hσi hσ hω' (toFractionField κ ω' P)))) := by
    have hP : P ∈ Submodule.span R (Set.range (e κ ω')) := by
      rw [span_e]
      trivial
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [hg, antiHom_toFractionField_e, unop_op]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy, unop_add, op_add]
    | smul r x _ hx => simp only [map_smul, antiHom_smul, hx, unop_smul, op_smul]
  obtain ⟨P, Q, -, rfl⟩ := FractionField.exists_eq_inv_mul y
  simp only [map_mul, map_inv₀, h, unop_mul, unop_inv, op_mul, op_inv]

/-- **A sequence of mutations.** The coordinates after the mutations `ks` are the images of the
generators of a quantum torus under an isomorphism of skew fields. It commutes with the conjugations
and its values at the central monomials are the central monomials. -/
theorem exists_algEquiv_coordinatesAlong {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hω : ∀ x, ω x x = 0)
    (ks : List I) :
    ∃ (ω' : (I → ℤ) →+ (I → ℤ) →+ ℤ) (hω' : ∀ x, ω' x x = 0)
      (g : FractionField R κ ω' ≃ₐ[R] FractionField R κ ω),
      (∀ i, g (toFractionField κ ω' (e κ ω' (Pi.single i 1))) =
        coordinatesAlong (algebraMap R _ (κ⁻¹ : Rˣ))
          (fun i j => (ω (Pi.single i 1) (Pi.single j 1) : ℚ))
          (fun i => toFractionField κ ω (e κ ω (Pi.single i 1))) ks i) ∧
      (∀ (σ : R →+* R) (hσi : Function.Injective σ) (hσ : σ (κ : R) = ((κ⁻¹ : Rˣ) : R)) (x),
        antiHom σ hσi hσ hω (g x) = op (g (unop (antiHom σ hσi hσ hω' x)))) ∧
      ∀ v, (∀ w, ω v w = 0) → ∃ v', (∀ w, ω' v' w = 0) ∧
        g (toFractionField κ ω' (e κ ω' v')) = toFractionField κ ω (e κ ω v) := by
  induction ks generalizing ω with
  | nil => exact ⟨ω, hω, AlgEquiv.refl, fun _ => rfl, fun _ _ _ _ => rfl, fun v hv => ⟨v, hv, rfl⟩⟩
  | cons k ks ih =>
    obtain ⟨ω₁, M, g₁, hM, hmat, hcoord, hval⟩ := exists_algEquiv_mutation (R := R) (κ := κ) hω k
    have hω₁ (x : I → ℤ) : ω₁ x x = 0 := (hM x x).symm.trans (hω _)
    obtain ⟨ω₂, hω₂, g₂, h₁, h₂, h₃⟩ := ih hω₁
    refine ⟨ω₂, hω₂, g₂.trans g₁, fun i => ?_, fun σ hσi hσ x => ?_, fun v hv => ?_⟩
    · rw [AlgEquiv.trans_apply, h₁]
      refine (map_coordinatesAlong (g₁ : FractionField R κ ω₁ →+* FractionField R κ ω) _ _ _ ks
        i).trans ?_
      rw [coordinatesAlong, ← funext fun i => funext (hmat i)]
      exact congrArg₂ (fun q X => coordinatesAlong q _ X ks i) (g₁.commutes _) (funext hcoord)
    · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
      refine (antiHom_apply_of_forall_e hω hω₁ hσi hσ
        (g := (g₁ : FractionField R κ ω₁ →ₐ[R] FractionField R κ ω)) (fun x => ?_) (g₂ x)).trans ?_
      · change antiHom σ hσi hσ hω (g₁ _) = op (g₁ _)
        rw [hval, map_mul, IsQuantumDouble.map_dilogRatio_op κ σ hσ _
          (antiHom_smul σ hσi hσ hω) (antiHom_toFractionField_e σ hσi hσ hω _),
          antiHom_toFractionField_e, ← op_mul, IsQuantumDouble.dilogRatio_mul_eq]
        rw [(isTwisted_toFractionField_e (R := R) κ ω).mul_comm', form_swap hω (M x),
          sub_neg_eq_add, ← two_mul, smul_mul_assoc]
      · rw [h₂]
        rfl
    · obtain ⟨v', hv', h⟩ := h₃ (M.symm v) fun w => by
        rw [← hM, M.apply_symm_apply, hv]
      refine ⟨v', hv', ?_⟩
      rw [AlgEquiv.trans_apply, h, hval, M.apply_symm_apply, hv, dilogRatio_zero, one_mul]

/-- The image of a quantum torus consists of the Laurent polynomials in the generators. -/
theorem range_comp_toFractionField {D : Type*} [DivisionRing D] [Algebra R D]
    {ω : (I → ℤ) →+ (I → ℤ) →+ ℤ} (hω : ∀ x, ω x x = 0) (g : FractionField R κ ω →ₐ[R] D) :
    (g.comp (toFractionField κ ω)).range = Algebra.adjoin R {x | ∃ i,
      x = g (toFractionField κ ω (e κ ω (Pi.single i 1))) ∨
        x⁻¹ = g (toFractionField κ ω (e κ ω (Pi.single i 1)))} := by
  have hneg (a : I → ℤ) : g (toFractionField κ ω (e κ ω (-a))) =
      (g (toFractionField κ ω (e κ ω a)))⁻¹ := by
    rw [← map_inv₀, ← (isTwisted_toFractionField_e (R := R) κ ω).map_neg hω]
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨t, rfl⟩
    refine toFractionField_mem_of_closure ((Algebra.adjoin R _).comap g)
      (Set.range fun i => Pi.single i 1) ?_ ?_ t
    · have h := (Pi.basisFun ℤ I).span_eq
      simp only [funext (Pi.basisFun_apply ℤ I)] at h
      rw [← Submodule.span_int_eq_addSubgroupClosure, h]
      rfl
    · rintro _ ⟨i, rfl⟩
      exact ⟨Algebra.subset_adjoin ⟨i, Or.inl rfl⟩, Algebra.subset_adjoin ⟨i, Or.inr
        ((congrArg _ (hneg _)).trans (inv_inv _))⟩⟩
  · rintro x ⟨i, rfl | hx⟩
    · exact ⟨_, rfl⟩
    · exact ⟨e κ ω (-Pi.single i 1), (hneg _).trans (by rw [← hx, inv_inv])⟩

end Step

end Published5
