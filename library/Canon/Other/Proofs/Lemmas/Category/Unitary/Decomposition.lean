import Canon.Other.Proofs.Lemmas.Category.Unitary.Positive

/-!
# Orthonormal decompositions in unitary fusion categories

With a positive definite dagger every object of a fusion category decomposes into simple objects
by isometries with orthogonal ranges.
-/

open CategoryTheory MonoidalCategory Limits

noncomputable section

namespace Canon.MonoidalUnitaryStructure

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]
  {U : MonoidalUnitaryStructure C}

/-- Every object is the orthogonal sum, by isometries, of members of a splitting family. -/
theorem IsPositiveDefinite.exists_isometric_total (hU : U.IsPositiveDefinite) {L : Type}
    {s : L → C} (hs : IsSplittingFamily ℂ s) (X : C) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (idx : ι → L) (u : ∀ a, s (idx a) ⟶ X),
      ∑ a, U.dagger (u a) ≫ u a = 𝟙 X ∧ ∀ a b, u a ≫ U.dagger (u b) =
        if h : a = b then eqToHom (congrArg (s ∘ idx) h) else 0 := by
  classical
  obtain ⟨T, hT⟩ := hs.exists_finset X
  have := hs.simple
  let : ∀ x : L, NormedAddCommGroup (s x ⟶ X) := fun x =>
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (U.homCore hU (s x) X)
  let : ∀ x : L, InnerProductSpace ℂ (s x ⟶ X) := fun x =>
    InnerProductSpace.ofCore (U.homCore hU (s x) X).toCore
  have : ∀ x, FiniteDimensional ℂ (s x ⟶ X) := fun x => hs.finite_hom x X
  let b := fun x : L => stdOrthonormalBasis ℂ (s x ⟶ X)
  let J := Σ x : T, Fin (Module.finrank ℂ (s x ⟶ X))
  refine ⟨J, inferInstance, inferInstance, fun a => a.1, fun a => b _ a.2, ?_, fun a c => ?_⟩
  · obtain ⟨n, jdx, p, q, htot⟩ := hs.exists_sum_eq_id X
    conv_lhs => rw [← Category.id_comp (Finset.sum _ _), ← htot, Preadditive.sum_comp]
    rw [← htot]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Category.assoc]
    by_cases hq : q c = 0
    · rw [hq, zero_comp]
    congr 1
    have hc : jdx c ∈ T := by
      by_contra hc
      exact hq (hT _ hc _)
    conv_rhs => rw [← (b (jdx c)).sum_repr' (q c)]
    rw [Preadditive.comp_sum, Fintype.sum_sigma]
    dsimp only
    rw [Finset.sum_eq_single ⟨jdx c, hc⟩]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Category.assoc, U.homInner_smul_id, Linear.smul_comp, Category.id_comp]
      rfl
    · intro x _ hx
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [← Category.assoc, hs.eq_zero (jdx c) _ (fun h => ?_) (q c ≫ _), zero_comp]
      exact hx (Subtype.ext h.symm)
    · simp
  · obtain ⟨x, r⟩ := a
    obtain ⟨y, t⟩ := c
    dsimp only
    by_cases hxy : x = y
    · subst hxy
      by_cases hrt : r = t
      · subst hrt
        rw [dif_pos rfl, eqToHom_refl, U.homInner_smul_id,
          show U.homInner (b x r) (b x r) = 1 from (inner_self_eq_norm_sq_to_K (b x r)).trans
            (by simp [(b x).orthonormal.1 r]), one_smul]
        rfl
      · split_ifs with h
        · exact absurd (eq_of_heq (Sigma.mk.inj h).2) hrt
        · rw [U.homInner_smul_id,
            show U.homInner (b x t) (b x r) = 0 from (b x).orthonormal.2 (Ne.symm hrt), zero_smul]
    · split_ifs with h
      · exact absurd (Sigma.mk.inj h).1 hxy
      · exact hs.eq_zero _ _ (fun h => hxy (Subtype.ext h)) _

end Canon.MonoidalUnitaryStructure

end
