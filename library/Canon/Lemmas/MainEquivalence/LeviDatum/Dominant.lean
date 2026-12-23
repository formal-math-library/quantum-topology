import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure
import Canon.Lemmas.MainEquivalence.LeviDatum.Reflections

/-!
# Dominant conjugates of one-parameter groups

## Main results

* `MainEquivalence.exists_isDominant_comp`: every one-parameter group of a maximal torus of a
  reductive group is conjugate to a dominant one.
-/

universe u

open HopfAlgebra RootPairing WithConv

noncomputable section

namespace MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H) (T : BorelTorus k H Λ)

include hG

/-- **Dominant conjugates**: a one-parameter group of a maximal torus is made dominant by a
permutation of the characters that is the conjugation by a point of the group. -/
theorem exists_isDominant_comp (l : Λ →+ ℤ) : ∃ (g : H →ₐ[k] k) (s : Λ ≃+ Λ),
    T.torus.comp (pointConjugationHom g) =
      (AddMonoidAlgebra.mapDomainBialgHom k (s : Λ →+ Λ)).comp T.torus ∧
    (∀ α ∈ T.roots, s α ∈ T.roots) ∧ T.IsDominant (l.comp s) := by
  classical
  obtain ⟨J, _, R, -, _, ⟨D⟩⟩ := hG.exists_rootDecomposition T.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus hG
  obtain ⟨b, hb⟩ := D.exists_base_borel_eq
  have := Fintype.ofFinite J
  induction hN : (Finset.univ.filter fun i => b.IsPos i ∧ l (R.root i) < 0).card using
    Nat.strong_induction_on generalizing l with
  | _ N ih =>
  by_cases h : ∃ i ∈ b.support, l (R.root i) < 0
  · obtain ⟨i, hi, hli⟩ := h
    obtain ⟨g, hg⟩ := exists_comp_pointConjugationHom_eq D i
    have hlt : (Finset.univ.filter fun j => b.IsPos j ∧
        (l.comp (R.reflection i).toAddMonoidHom) (R.root j) < 0).card < N := by
      rw [← hN]
      refine (Finset.card_le_card_of_injOn (t := (Finset.univ.filter fun i => b.IsPos i ∧
        l (R.root i) < 0).erase i) (R.reflectionPerm i) (fun j hj => ?_)
          (R.reflectionPerm i).injective.injOn).trans_lt (Finset.card_erase_lt_of_mem ?_)
      · obtain ⟨-, hj, hlj⟩ := Finset.mem_filter.1 hj
        have hlj : l (R.reflection i (R.root j)) < 0 := hlj
        have hji : j ≠ i := by
          rintro rfl
          rw [reflection_apply_self, map_neg] at hlj
          omega
        refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2
          ⟨Finset.mem_univ _, hj.reflectionPerm hi hji, by rwa [root_reflectionPerm]⟩⟩
        have h' : R.reflectionPerm i i = j :=
          (congrArg (R.reflectionPerm i) h).symm.trans (R.reflectionPerm_self i j)
        exact (Base.IsPos.neg_iff_not b i).1 (show b.IsPos (R.reflectionPerm i i) from h' ▸ hj)
          (b.isPos_of_mem_support hi)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isPos_of_mem_support hi, hli⟩
    obtain ⟨g', s, hg', hs, hl⟩ := ih _ hlt _ rfl
    refine ⟨(toConv g' * toConv g).ofConv, s.trans (R.reflection i).toAddEquiv,
      BialgHom.ext fun a => ?_, fun α hα => ?_, hl⟩
    · refine (congrArg T.torus
        (DFunLike.congr_fun (pointConjugationEquiv_trans g' g) a)).symm.trans ?_
      refine (DFunLike.congr_fun hg (pointConjugation g' a)).trans ((congrArg
        (AddMonoidAlgebra.mapDomainBialgHom k (R.reflection i).toAddMonoidHom)
        (DFunLike.congr_fun hg' a)).trans ?_)
      exact AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom ..
    · obtain ⟨j, hj⟩ := D.range_root.ge (hs α hα)
      rw [← D.range_root]
      exact ⟨R.reflectionPerm i j, by rw [root_reflectionPerm, hj]; rfl⟩
  · push Not at h
    refine ⟨(1 : WithConv (H →ₐ[k] k)).ofConv, .refl Λ, BialgHom.ext fun a => ?_, fun α hα => hα,
      fun α hα => ?_⟩
    · have h₁ : pointConjugation (1 : WithConv (H →ₐ[k] k)).ofConv a = a := by
        refine (pointConjugationEquiv (1 : WithConv (H →ₐ[k] k)).ofConv).injective ?_
        refine (DFunLike.congr_fun (pointConjugationEquiv_trans _ _) a).trans ?_
        rw [toConv_ofConv, mul_one]
        rfl
      refine (congrArg T.torus h₁).trans ?_
      rw [show ((AddEquiv.refl Λ : Λ ≃+ Λ) : Λ →+ Λ) = .id Λ from rfl,
        AddMonoidAlgebra.mapDomainBialgHom_id]
      rfl
    · rw [D.positiveRoots_eq hb] at hα
      obtain ⟨i, hi, rfl⟩ := hα
      refine hi.induction_on_add h fun i j m hm hi hj => ?_
      rw [hm, map_add]
      exact add_nonneg hi (h j hj)

end MainEquivalence
