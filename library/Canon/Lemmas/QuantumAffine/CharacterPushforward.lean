import Canon.Lemmas.QuantumAffine.QCharacter
import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Canon.Lemmas.QuantumAffine.TypeOne

/-!
# The character is the image of the q-character

On a type 1 module the eigenspace of a monomial has the weight of the monomial, so forgetting the
points turns the q-character into the character.

## Main statements

* `QuantumGroup.QuantumAffine.character_eq_mapDomain_qCharacter`.
-/

open Module

namespace QuantumAffine

variable {K I : Type*} [Field K] [DecidableEq I]

/-- The zero mode of a monomial is the power of `qᵢ` given by its weight. -/
theorem monomialEigen_zero_mode (d : I → ℕ) (q : Kˣ) (m : I × Kˣ →₀ ℤ) (i : I) :
    monomialEigen d q m (.inl (i, 0)) = (((q ^ d i) ^ (monomialWeight m i) : Kˣ) : K) := by
  let φ : Additive (PowerSeries K)ˣ →+ Additive Kˣ :=
    MonoidHom.toAdditive (Units.map (PowerSeries.constantCoeff (R := K)).toMonoidHom)
  suffices h : φ (monomialSeries (fun i => q ^ d i) i m) =
      monomialWeight m i • Additive.ofMul (q ^ d i) by
    have h' := congrArg (fun u : Additive Kˣ => ((u.toMul : Kˣ) : K)) h
    simpa [φ, monomialEigen] using! h'
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, Pi.add_apply]
    exact (add_zsmul _ _ _).symm
  | single x n =>
    rw [monomialSeries_single, monomialWeight_single, map_zsmul]
    rcases eq_or_ne x.1 i with rfl | h
    · rw [if_pos rfl, Pi.single_eq_same]
      congr 1
      refine Additive.toMul.injective (Units.ext ?_)
      simp [φ, variableSeries]
    · rw [if_neg h, Pi.single_eq_of_ne h.symm, ofMul_one, map_zero, smul_zero, zero_smul]

end QuantumAffine

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [Module (QuantumAffine C q) V]
  [IsScalarTower ℂ (QuantumAffine C q) V] [FiniteDimensional ℂ V]

/-- The dimension of a sum of independent subspaces over a finite set. -/
theorem finrank_biSup_of_iSupIndep {ι : Type*} {A : ι → Submodule ℂ V} (h : iSupIndep A)
    (S : Finset ι) : finrank ℂ (⨆ p ∈ S, A p : Submodule ℂ V) = ∑ p ∈ S, finrank ℂ (A p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hd : Disjoint (A p) (⨆ r ∈ S, A r) :=
      (h p).mono_right (iSup₂_le fun r hr => le_iSup₂_of_le r (fun he : r = p => hp (he ▸ hr)) le_rfl)
    rw [Finset.iSup_insert, Finset.sum_insert hp, ← ih,
      ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot, finrank_bot, add_zero]

/-- **The character is the q-character with the points forgotten.** -/
theorem character_eq_mapDomain_qCharacter (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h1 : IsTypeOne C q V) :
    character C q V =
      AddMonoidAlgebra.mapDomainRingHom ℤ monomialWeight (qCharacter C q V) := by
  classical
  set hq' := qPow_sub_inv_ne_zero (C := C) hq
  set A := loopAction C q V h1.1 hq'
  have hinj : Function.Injective fun y : I → ℤ => fun i => (qPow C q i : ℂ) ^ y i := fun y z h => by
    funext i
    have hi : qPow C q i ^ y i = qPow C q i ^ z i := Units.ext (by simpa using congrFun h i)
    exact injective_zpow_iff_not_isOfFinOrder.mpr (fun hf => hq (hf.of_pow (C.d_pos i).ne')) hi
  have heig : ∀ m i v, v ∈ A.lSpace (monomialEigen C.d q m) →
      k C q 1 i • v = (qPow C q i : ℂ) ^ monomialWeight m i • v := fun m i v hv => by
    have h := phiMode_zero_apply_of_mem_maxGenEigenspace h1 (i := i)
      (c := (qPow C q i : ℂ) ^ monomialWeight m i) (by
        have := (Submodule.mem_iInf _).mp hv (.inl (i, 0))
        rw [monomialEigen_zero_mode] at this
        simpa [qPow, A, loopAction] using! this)
    simpa [phiMode, phi_zero] using! h
  obtain ⟨S, hS⟩ : ∃ S : Finset (I × ℂˣ →₀ ℤ),
      ∀ m, m ∈ S ↔ A.lSpace (monomialEigen C.d q m) ≠ ⊥ :=
    ⟨(Set.Finite.preimage ((monomialEigen_injective C.d_pos hq).injOn)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep A.iSupIndep_lSpace)).toFinset,
      fun m => Set.Finite.mem_toFinset _⟩
  have hspace : ∀ y, weightSpace C q V y =
      ⨆ m ∈ S.filter (fun m => monomialWeight m = y), A.lSpace (monomialEigen C.d q m) := by
    refine fun y => le_antisymm (fun v hv => ?_) (iSup₂_le fun m hm v hv i => ?_)
    · obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp A.lSpace _).mp
        (A.iSup_lSpace.symm ▸ Submodule.mem_top : v ∈ ⨆ p, A.lSpace p)
      refine Submodule.sum_mem _ fun p hp => ?_
      have hp0 := Finsupp.mem_support_iff.mp hp
      obtain ⟨m, rfl⟩ := exists_monomial hC hC.shortStrings h1 hq (p := p) fun h =>
        hp0 ((Submodule.mem_bot ℂ).mp (h ▸ hf p))
      have hmS : m ∈ S := (hS m).mpr fun h => hp0 ((Submodule.mem_bot ℂ).mp (h ▸ hf _))
      refine le_biSup (fun m => A.lSpace (monomialEigen C.d q m))
        (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmS, hinj (funext fun i => ?_)⟩) :
          m ∈ (↑(S.filter fun m => monomialWeight m = y) : Set _)) (hf _)
      by_contra hne
      refine hp0 ?_
      have hsum := hv i
      rw [Finsupp.sum, Finset.smul_sum, Finset.smul_sum, ← sub_eq_zero,
        ← Finset.sum_sub_distrib] at hsum
      rw [← Finset.add_sum_erase _ _ hp, heig m i _ (hf _), ← sub_smul] at hsum
      have hmem : ((qPow C q i : ℂ) ^ monomialWeight m i - ((qPow C q i ^ y i : ℂˣ) : ℂ)) •
          f (monomialEigen C.d q m) ∈ A.otherSpaces (monomialEigen C.d q m) := by
        rw [eq_neg_of_add_eq_zero_left hsum]
        refine neg_mem (Submodule.sum_mem _ fun r hr => ?_)
        obtain ⟨hrm, hrs⟩ := Finset.mem_erase.mp hr
        obtain ⟨m', rfl⟩ := exists_monomial hC hC.shortStrings h1 hq (p := r) fun h =>
          Finsupp.mem_support_iff.mp hrs ((Submodule.mem_bot ℂ).mp (h ▸ hf r))
        rw [heig m' i _ (hf _), ← sub_smul]
        exact Submodule.smul_mem _ _ (le_biSup A.lSpace hrm (hf _))
      refine (smul_eq_zero.mp (Submodule.disjoint_def.mp (A.iSupIndep_lSpace _) _
        (Submodule.smul_mem _ _ (hf _)) hmem)).resolve_left (sub_ne_zero.mpr ?_)
      simpa only [Units.val_zpow_eq_zpow_val] using hne
    · rw [heig m i v hv, (Finset.mem_filter.mp hm).2, Units.val_zpow_eq_zpow_val]
  have hrank : ∀ y, finrank ℂ (weightSpace C q V y) =
      ∑ m ∈ S.filter (fun m => monomialWeight m = y),
        finrank ℂ (A.lSpace (monomialEigen C.d q m)) := fun y => by
    rw [hspace]
    exact finrank_biSup_of_iSupIndep
      (A.iSupIndep_lSpace.comp (monomialEigen_injective C.d_pos hq)) _
  have hsupp : (Function.support fun m : I × ℂˣ →₀ ℤ => AddMonoidAlgebra.single m
      (finrank ℂ (lWeightSpace C q V m) : ℤ)) ⊆ ↑S := fun m hm => (hS m).mpr fun h => hm (by
    dsimp only
    rw [lWeightSpace_eq_lSpace h1.1 hq', h, finrank_bot, Nat.cast_zero,
      AddMonoidAlgebra.single_zero])
  rw [qCharacter, finsum_eq_sum_of_support_subset _ hsupp, character,
    finsum_eq_sum_of_support_subset _ (s := S.image monomialWeight) fun y hy => ?_,
    map_sum]
  · rw [Finset.sum_congr rfl fun m _ => show
      AddMonoidAlgebra.mapDomainRingHom ℤ monomialWeight (AddMonoidAlgebra.single m
        (finrank ℂ (lWeightSpace C q V m) : ℤ)) = AddMonoidAlgebra.single (monomialWeight m)
          (finrank ℂ (lWeightSpace C q V m) : ℤ) from AddMonoidAlgebra.mapDomain_single,
      ← Finset.sum_fiberwise_of_maps_to (g := monomialWeight)
        (fun m hm => Finset.mem_image_of_mem _ hm)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hrank y, Nat.cast_sum, show AddMonoidAlgebra.single y (∑ m ∈ S.filter
      (fun m => monomialWeight m = y), (finrank ℂ (A.lSpace (monomialEigen C.d q m)) : ℤ)) = _
        from map_sum (AddMonoidAlgebra.singleAddHom y) _ _]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [lWeightSpace_eq_lSpace h1.1 hq', (Finset.mem_filter.mp hm).2]
    rfl
  · by_contra hne
    refine hy ?_
    change AddMonoidAlgebra.single y (finrank ℂ (weightSpace C q V y) : ℤ) = 0
    rw [hrank y, Finset.filter_eq_empty_iff.mpr fun m hm he =>
      hne (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, he⟩)), Finset.sum_empty,
      Nat.cast_zero, AddMonoidAlgebra.single_zero]

end QuantumGroup.QuantumAffine
