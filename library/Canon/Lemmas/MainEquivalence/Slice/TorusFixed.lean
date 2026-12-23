import Canon.Lemmas.MainEquivalence.Separated.TorusAction

/-!
# Functions that an element of a torus does not change

Let a torus over a field `k` act on an affine scheme, and let `t` be a `k`-point of the torus on
which no character but `0` has the value `1`.  Functions that `t` does not change are invariant, and
each function is the sum of an invariant one and of a difference of a translate and a function.

## Main results

* `MainEquivalence.TorusAction.mem_invariants_of_act_eq`
* `MainEquivalence.TorusAction.exists_eq_add_act_sub`
* `MainEquivalence.TorusAction.exists_finite_equalizer`
-/

noncomputable section

universe u

open AddMonoidAlgebra CategoryTheory

namespace MainEquivalence.TorusAction

variable {k C Λ : Type u} [Field k] [CommRing C] [Algebra k C] [AddCommGroup Λ]
  (T : TorusAction k C Λ) {t : Multiplicative Λ →* k}

/-- The action of a `k`-point on a part of a function. -/
theorem act_coeff (c : C) (l : Λ) :
    T.act ((algebraMap k C : k →* C).comp t) (AlgHom.id k C) ((T.coaction c).coeff l) =
      t (.ofAdd l) • (T.coaction c).coeff l := by
  rw [T.act_apply, T.coaction_coeff, coeff_single, Finsupp.sum_single_index (by simp),
    Algebra.smul_def, mul_comm]
  rfl

variable (ht : ∀ l ≠ 0, t (.ofAdd l) ≠ 1)

include ht

/-- **Functions that `t` does not change are invariant.** -/
theorem mem_invariants_of_act_eq {c : C}
    (hc : T.act ((algebraMap k C : k →* C).comp t) (AlgHom.id k C) c = c) : c ∈ T.invariants := by
  classical
  have h0 (m : Λ) (hm : m ≠ 0) : (T.coaction c).coeff m = 0 := by
    by_contra hcm
    have h := congrArg (fun x => (T.coaction x).coeff m) hc
    nth_rewrite 1 [← T.sum_coaction c] at h
    simp only [Finsupp.sum, map_sum, T.act_coeff, map_smul, T.coaction_coeff, coeff_sum,
      Finsupp.finsetSum_apply, coeff_smul, Finsupp.smul_apply, coeff_single, Finsupp.single_apply,
      smul_ite, smul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff, hcm, ne_eq,
      not_false_eq_true, if_true] at h
    rw [← sub_eq_zero, ← one_smul k ((T.coaction c).coeff m), smul_smul, mul_one, ← sub_smul] at h
    exact hcm ((smul_eq_zero_iff_right (sub_ne_zero.2 (ht m hm))).1 h)
  have h : (T.coaction c).coeff 0 = c :=
    (Finsupp.sum_eq_single 0 (fun m _ hm => h0 m hm) fun _ => rfl).symm.trans (T.sum_coaction c)
  exact h ▸ T.coaction_coeff c 0

/-- Each function is the sum of an invariant one and of a difference of a translate and a function.
-/
theorem exists_eq_add_act_sub (c : C) : ∃ a ∈ T.invariants, ∃ b,
    c = a + (T.act ((algebraMap k C : k →* C).comp t) (AlgHom.id k C) b - b) := by
  classical
  refine ⟨(T.coaction c).coeff 0, T.coaction_coeff c 0, ∑ l ∈ (T.coaction c).coeff.support.erase 0,
    (t (.ofAdd l) - 1)⁻¹ • (T.coaction c).coeff l, ?_⟩
  have h (l) (hl : l ∈ (T.coaction c).coeff.support.erase 0) :
      T.act ((algebraMap k C : k →* C).comp t) (AlgHom.id k C)
        ((t (.ofAdd l) - 1)⁻¹ • (T.coaction c).coeff l) -
          (t (.ofAdd l) - 1)⁻¹ • (T.coaction c).coeff l = (T.coaction c).coeff l := by
    rw [map_smul, T.act_coeff, ← smul_sub]
    nth_rewrite 2 [← one_smul k ((T.coaction c).coeff l)]
    rw [← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 (ht l (Finset.ne_of_mem_erase hl)))]
  rw [map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl h]
  refine (T.sum_coaction c).symm.trans ?_
  by_cases h0 : 0 ∈ (T.coaction c).coeff.support
  · exact (Finset.add_sum_erase _ _ h0).symm
  · rw [Finset.erase_eq_of_notMem h0, Finsupp.notMem_support_iff.1 h0, zero_add]
    rfl

/-- **The functions that `t` does not change are finite** over an algebra if the invariant functions
are. -/
theorem exists_finite_equalizer {Q R D : CommAlgCat.{u} k} {T : TorusAction k D Λ} (δ : Q ⟶ D)
    [IsIso δ] {θ : Q ⟶ Q} {l : D ⟶ D} (hθ : θ ≫ δ = δ ≫ l)
    (hl : ∀ c, T.act ((algebraMap k D : k →* D).comp t) (AlgHom.id k D) c = l.hom c) {b : R ⟶ D}
    (hb : ∀ r, b.hom r ∈ T.invariants) (hfin : (b.hom.codRestrict _ hb).Finite) {e : R ⟶ Q}
    (he : e ≫ δ = b) : ∃ φ : R →ₐ[k] AlgHom.equalizer θ.hom (AlgHom.id k Q),
      e = CommAlgCat.ofHom ((AlgHom.equalizer θ.hom (AlgHom.id k Q)).val.comp φ) ∧ φ.Finite ∧
        ∀ y : Q, ∃ z z', θ.hom z = z ∧ y = z + (θ.hom z' - z') := by
  let δ' : Q ≃ₐ[k] D := CommAlgCat.algEquivOfIso (asIso δ)
  have hθ (y : Q) : δ' (θ.hom y) =
      T.act ((algebraMap k D : k →* D).comp t) (AlgHom.id k D) (δ' y) :=
    (congrArg (fun m : Q ⟶ D => m.hom y) hθ).trans (hl _).symm
  have hinv {c : D} (hc : c ∈ T.invariants) : θ.hom (δ'.symm c) = δ'.symm c := by
    rw [← δ'.injective.eq_iff, hθ, δ'.apply_symm_apply]
    exact T.mem_invariants.1 hc _ _
  let E : T.invariants →ₐ[k] AlgHom.equalizer θ.hom (AlgHom.id k Q) :=
    (δ'.symm.toAlgHom.comp T.invariants.val).codRestrict _ fun c => hinv c.2
  refine ⟨E.comp (b.hom.codRestrict _ hb), CommAlgCat.hom_ext (AlgHom.ext fun r => ?_), ?_,
    fun y => ?_⟩
  · exact δ'.eq_symm_apply.2 (congrArg (fun m : R ⟶ D => m.hom r) he)
  · refine AlgHom.Finite.comp (AlgHom.Finite.of_surjective _ fun y => ?_) hfin
    refine ⟨⟨δ' y.1, T.mem_invariants_of_act_eq ht ?_⟩, Subtype.ext (δ'.symm_apply_apply _)⟩
    rw [← hθ]
    exact congrArg δ' y.2
  · obtain ⟨a, ha, b, hab⟩ := T.exists_eq_add_act_sub ht (δ' y)
    refine ⟨δ'.symm a, δ'.symm b, hinv ha, δ'.injective ?_⟩
    rw [map_add, map_sub, hθ, δ'.apply_symm_apply, δ'.apply_symm_apply, hab]

end MainEquivalence.TorusAction
