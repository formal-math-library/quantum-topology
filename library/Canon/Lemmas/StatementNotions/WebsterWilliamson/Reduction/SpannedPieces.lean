import Canon.Lemmas.StatementNotions.WebsterWilliamson.HypercohomologySequence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.RationalPieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightExactness

/-!
# The Frobenius automorphism on the graded pieces of a closed braid

The hypercohomology of the graded pieces of a closed braid is spanned by generalised eigenvectors of
the geometric Frobenius automorphism. The pieces are sums of constant sheaves on closed strata, and
on their hypercohomology a product of different linear factors annihilates the automorphism.

## Main definitions and results

* `WebsterWilliamson.hasSpannedCohomology`: the complexes with this property.
* `WebsterWilliamson.isSpanned_weightPieces`: the graded pieces of a closed braid.
-/

open CategoryTheory Limits Polynomial DerivedCategory TensorProduct StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {t : Module.End K V}

/-- An operator that is annihilated by a product of different linear factors is spanned by its
generalised eigenvectors. -/
theorem iSup_maxGenEigenspace_eq_top {c : ℕ → K} (hc : Function.Injective c) {m : ℕ}
    (h : ∀ x, aeval t (∏ i ∈ Finset.range m, (X - C (c i))) x = 0) :
    ⨆ α, t.maxGenEigenspace α = ⊤ := by
  refine top_le_iff.1 fun x _ ↦ ?_
  suffices (aeval t (∏ i ∈ Finset.range m, (X - C (c i)))).ker ≤ ⨆ α, t.maxGenEigenspace α from
    this (h x)
  clear h
  induction m with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime t
      (IsCoprime.prod_left fun i hi ↦ pairwise_coprime_X_sub_C hc (Finset.mem_range.1 hi).ne)]
    refine sup_le ih (le_iSup_of_le (c m) fun x hx ↦ Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 ?_)))
    simpa using! hx

/-- The image of an operator that is spanned by its generalised eigenvectors, up to a scalar. -/
theorem iSup_maxGenEigenspace_eq_top_of_surjective {t' : Module.End K W} (f : V →ₗ[K] W)
    (hf : Function.Surjective f) (c : K) (h : ∀ x, t' (f x) = c • f (t x))
    (ht : ⨆ α, t.maxGenEigenspace α = ⊤) : ⨆ α, t'.maxGenEigenspace α = ⊤ := by
  refine top_le_iff.1 ?_
  rw [← LinearMap.range_eq_top.2 hf, ← Submodule.map_top, ← ht, Submodule.map_iSup]
  refine iSup_le fun α ↦ le_iSup_of_le (c * α) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace] at hx
  rw [Module.End.mem_maxGenEigenspace]
  obtain ⟨n, hn⟩ := hx
  have h₁ : (t' - (c * α) • 1) ∘ₗ f = f ∘ₗ (c • (t - α • 1)) :=
    LinearMap.ext fun y ↦ by simp [h, smul_sub, mul_smul]
  have h₂ := Module.End.commute_pow_left_of_commute h₁ n
  rw [smul_pow] at h₂
  exact ⟨n, congr($h₂ x).trans ((congrArg (fun y ↦ f (c ^ n • y)) hn).trans (by simp))⟩

end StatementNotions.WebsterWilliamson.Edge

namespace WebsterWilliamson

open Charts QuotientStack

variable {K : Type} [Field K]

section Representations

theorem IsSpanned.of_iso {V W : Rep.{1} K (Multiplicative ℤ)} (h : IsSpanned V) (e : V ≅ W) :
    IsSpanned W :=
  iSup_maxGenEigenspace_eq_top_of_surjective e.hom.hom.toLinearMap
    (fun x ↦ ⟨e.inv.hom x, Rep.hom_inv_apply _ _ e x⟩) 1
    (fun x ↦ (Rep.hom_comm_apply e.hom _ x).symm.trans (one_smul ..).symm) h

/-- The value of an additive functor on a finite sum is spanned, if those on the terms are. -/
theorem isSpanned_biproduct {D : Type*} [Category* D] [Preadditive D]
    (H : D ⥤ Rep.{1} K (Multiplicative ℤ)) [H.Additive] {m : ℕ} {X : Fin m → D} [HasBiproduct X]
    (h : ∀ i, IsSpanned (H.obj (X i))) : IsSpanned (H.obj (⨁ X)) := by
  refine top_le_iff.1 fun x _ ↦ ?_
  have h₁ : ∑ i, H.map (biproduct.π X i) ≫ H.map (biproduct.ι X i) = 𝟙 _ := by
    simp_rw [← H.map_comp, ← H.map_sum, biproduct.total, H.map_id]
  have h₂ : ∑ i, (H.map (biproduct.ι X i)).hom ((H.map (biproduct.π X i)).hom x) = x := by
    have := congr(($h₁).hom x)
    rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply] at this
    exact this
  rw [← h₂]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h₃ := Submodule.mem_map_of_mem (f := (H.map (biproduct.ι X i)).hom.toLinearMap)
    (h i ▸ Submodule.mem_top : (H.map (biproduct.π X i)).hom x ∈ _)
  rw [Submodule.map_iSup] at h₃
  exact iSup_mono (fun α ↦ map_maxGenEigenspace_le _
    ((H.map (biproduct.ι X i)).hom.isIntertwining' _) α) h₃

theorem isSpanned_repExtension {A O : Type} [CommRing A] [CommRing O] [Algebra A O]
    [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] [Algebra A K] [Algebra O K]
    [IsScalarTower A O K] {V : Rep.{1} A (Multiplicative ℤ)} (u : Oˣ)
    (h : IsSpanned ((extendRep A K _).obj V)) :
    IsSpanned ((extendRep O K _).obj ((repExtension A u).obj V)) := by
  obtain ⟨e, he, -⟩ := exists_repExtension_equiv A K u
  refine iSup_maxGenEigenspace_eq_top_of_surjective (e V).symm.toLinearMap (e V).symm.surjective
    (algebraMap O K u) (fun x ↦ (e V).injective ?_) h
  refine (he V _).trans (Eq.trans ?_ (map_smul (e V) _ _).symm)
  exact congrArg _ ((congrArg _ ((e V).apply_symm_apply x)).trans ((e V).apply_symm_apply _).symm)

end Representations

section Complexes

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable {O : Type} [CommRing O] [Algebra O K]

variable (K S F O) in
/-- The complexes whose hypercohomology in all degrees is spanned by generalised eigenvectors of the
geometric Frobenius automorphism. -/
def hasSpannedCohomology : ObjectProperty (DerivedCategory.Plus (WeilSheaf S F O)) :=
  fun E ↦ ∀ s, IsSpanned ((extendRep O K _).obj ((derivedPushforward S F O s).obj E))

instance : (hasSpannedCohomology K S F O).IsClosedUnderIsomorphisms where
  of_iso e h s := (h s).of_iso ((extendRep O K _).mapIso ((derivedPushforward S F O s).mapIso e))

theorem hasSpannedCohomology_shift {E : DerivedCategory.Plus (WeilSheaf S F O)}
    (h : hasSpannedCohomology K S F O E) (a : ℤ) : hasSpannedCohomology K S F O (E⟦a⟧) :=
  fun s ↦ (h (a + s)).of_iso ((extendRep O K _).mapIso
    (((derivedPushforward S F O 0).shiftIso a s (a + s) rfl).app E).symm)

theorem hasSpannedCohomology_biproduct {m : ℕ} {X : Fin m → DerivedCategory.Plus (WeilSheaf S F O)}
    (h : ∀ i, hasSpannedCohomology K S F O (X i)) : hasSpannedCohomology K S F O (⨁ X) :=
  fun s ↦ isSpanned_biproduct (derivedPushforward S F O s ⋙ extendRep O K _) fun i ↦ h i s

theorem hasSpannedCohomology_twistedExtension {A : Type} [CommRing A] [Algebra A O]
    [Module.Finite A O] [Module.Projective A O] [HasFrobeniusForm A O] [Algebra A K]
    [IsScalarTower A O K] {E : DerivedCategory.Plus (WeilSheaf S F A)}
    (h : hasSpannedCohomology K S F A E) (u : Oˣ) :
    hasSpannedCohomology K S F O ((twistedExtension S F A u).mapDerivedPlus.obj E) := fun s ↦ by
  obtain ⟨e⟩ := nonempty_hypercohomology_twistedExtension_iso S F A u s
  exact (isSpanned_repExtension u (h s)).of_iso ((extendRep O K _).mapIso (e.app E).symm)

end

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] K]

theorem isSpanned_extendRep {E : WeilComplex S F ℓ} {s : ℤ}
    (h : ⨆ α, (cohomologyFrobenius K E s).maxGenEigenspace α = ⊤) :
    IsSpanned ((extendRep ℤ_[ℓ] K _).obj ((derivedPushforward S F ℤ_[ℓ] s).obj E)) := by
  let _ := HasDerivedCategory.standard (Rep.{1} ℤ_[ℓ] (Multiplicative ℤ))
  obtain ⟨e, -, he⟩ := exists_shiftedHom_linearEquiv (G := pushforward S F ℤ_[ℓ])
    (e := regularSection S F ℓ) (j := s) bijective_map_regularSection rfl
      map_valueEnd_regularSection
  have h' : ((e E).baseChange ℤ_[ℓ] K _ _).toLinearMap ∘ₗ cohomologyFrobenius K E s =
      frobeniusEnd K ((derivedPushforward S F ℤ_[ℓ] s).obj E) ∘ₗ
        ((e E).baseChange ℤ_[ℓ] K _ _).toLinearMap := by
    ext x
    exact congrArg ((1 : K) ⊗ₜ[ℤ_[ℓ]] ·) (he E x)
  exact iSup_maxGenEigenspace_eq_top_of_surjective ((e E).baseChange ℤ_[ℓ] K _ _).toLinearMap
    (LinearEquiv.surjective _) 1 (fun x ↦ congr($h' x).symm.trans (one_smul ..).symm) h

theorem isSpanned_extendRep_single {L : WeilSheaf S F ℤ_[ℓ]} {s : ℤ}
    (h : ⨆ α, Module.End.maxGenEigenspace (Maps.map (R := ℤ_[ℓ]) (K := K)
      (valueEnd F (regularAut ℓ) (∅ : Set (SemiInvariant S))) (𝟙 ((singleFunctor _ 0).obj L)) s)
        α = ⊤) :
    IsSpanned ((extendRep ℤ_[ℓ] K _).obj
      ((derivedPushforward S F ℤ_[ℓ] s).obj ((Plus.singleFunctor _ 0).obj L))) := by
  rw [Maps.map_eq_leftComp] at h
  exact isSpanned_extendRep h

end Complexes

section Braid

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]

section

variable [Algebra ℤ_[ℓ] K] [CharZero K]

attribute [local instance] Abelian.hasFiniteBiproducts

variable (w k F ℓ K) in
/-- The groups of maps between the sheaves on the loci of the letters of a braid word. -/
theorem iSup_maxGenEigenspace_maps [Algebra.IsAlgebraic k F] [IsAlgClosed F]
    (J I : Finset (Fin w.length)) (s : ℤ) :
    ⨆ α, Module.End.maxGenEigenspace (Maps.map (R := ℤ_[ℓ]) (K := K)
      ((regularFrobenius F ℓ (braidStack.letter w k)).app J)
      (𝟙 ((constantFunctor F ℓ (braidStack.letter w k) 0 ⋙ singleFunctor _ 0).obj I)) s) α = ⊤ := by
  have := isTorsionFree_padicInt K ℓ
  obtain ⟨e, -, he⟩ := isMapsEquiv_braidStack w (k := k) F ℓ K
  let J' : Finset (Coordinate w) := J.map .inr
  obtain ⟨m, hm⟩ := (layeredTower (fun _ ↦ exactAt_lociComplex _ J') (isZero_lociComplex _ J')
    (degreeScalar_injective Finite.one_lt_card) (map_lociComplexMap
      (map_regularFrobenius_eq_smul w k F ℓ K) J' I)).exists_aeval_eq_zero 0 s
  refine iSup_maxGenEigenspace_eq_top_of_surjective (e J I s).symm.toLinearMap
    (e J I s).symm.surjective 1 (fun x ↦ ?_) (iSup_maxGenEigenspace_eq_top
      ((degreeScalar_injective (K := K) Finite.one_lt_card).comp fun a b ↦ by simp) hm)
  refine (e J I s).injective ((he J I s _).trans ?_)
  rw [one_smul]
  exact (congrArg _ ((e J I s).apply_symm_apply x)).trans ((e J I s).apply_symm_apply _).symm

variable [IsAlgClosure k F]

theorem iSup_maxGenEigenspace_maps_of_eq {J I : Finset (Fin w.length)} {s : ℤ}
    {Z : Set (SemiInvariant (braidStack w k))} (hZ : braidStack.letter w k '' J = Z) :
    ⨆ α, Module.End.maxGenEigenspace (Maps.map (R := ℤ_[ℓ]) (K := K) (valueEnd F (regularAut ℓ) Z)
      (𝟙 ((singleFunctor _ 0).obj (constantSheaf F ℓ (braidStack.letter w k '' I) 0))) s) α =
        ⊤ := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  subst hZ
  exact iSup_maxGenEigenspace_maps K w k F ℓ J I s

/-- The constant sheaves on the closed strata. -/
theorem hasSpannedCohomology_constantSheaf (I : Finset (Fin w.length)) :
    hasSpannedCohomology K (braidStack w k) F ℤ_[ℓ]
      ((Plus.singleFunctor _ 0).obj (constantSheaf F ℓ (braidStack.letter w k '' I) 0)) :=
  fun _ ↦ isSpanned_extendRep_single (iSup_maxGenEigenspace_maps_of_eq (J := ∅) (by simp))

variable {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] [Algebra O K] [IsScalarTower ℤ_[ℓ] O K]

/-- The constant sheaves of rank one on the closed strata. -/
theorem hasSpannedCohomology_locallyConstantSheaf (I : Finset (Fin w.length)) (u : Oˣ) :
    hasSpannedCohomology K (braidStack w k) F O ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
        (braidStack.letter w k '' I))) := by
  obtain ⟨e⟩ := nonempty_mapDerivedPlus_constantSheaf_iso F ℓ u (braidStack.letter w k '' I) 0
    (v := u) (by simp)
  exact (hasSpannedCohomology K _ F O).prop_of_iso e
    (hasSpannedCohomology_twistedExtension (hasSpannedCohomology_constantSheaf I) u)

/-- Sums of constant sheaves on the closed strata, after a twisted extension of scalars. -/
theorem hasSpannedCohomology_of_sum {m : ℕ} {S : Fin m → Finset (Fin w.length)} {b : Fin m → ℤ}
    {E : WeilComplex (braidStack w k) F ℓ} (e : Nonempty (E ≅ ⨁ fun i ↦ constantOn F ℓ (S i) (b i)))
    {r : Oˣ} (hr : (r ^ 2 : O) = Nat.card k) (a : ℤ) : hasSpannedCohomology K (braidStack w k) F O
      ((twistedExtension (braidStack w k) F ℤ_[ℓ] (r ^ a)).mapDerivedPlus.obj E) := by
  obtain ⟨u, -, ⟨e⟩⟩ := exists_twistedExtension_iso e hr a
  exact (hasSpannedCohomology K _ F O).prop_of_iso e.symm (hasSpannedCohomology_biproduct fun i ↦
    hasSpannedCohomology_shift (hasSpannedCohomology_locallyConstantSheaf _ _) _)

end

variable [IsAlgClosure k F] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] (r : SquareRoot E k) (p : ℤ)

theorem hasSpannedCohomology_integralPieces : hasSpannedCohomology (AlgebraicClosure ℚ_[ℓ])
    (braidStack w k) F (IntegerRing E) ((integralPieces w F r).X p) := by
  have := IsAlgClosure.isAlgClosed k (K := F)
  obtain ⟨m, S, -, e⟩ := exists_wordComplex_iso (hasPurity w k F ℓ) p
  let T := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
  refine (hasSpannedCohomology _ _ F _).prop_of_iso ((T.commShiftIso p).symm.app _ ≪≫
    T.mapIso ((shiftFunctorCompIsoId _ (-p) p (by simp)).app _)) (hasSpannedCohomology_shift
      (hasSpannedCohomology_of_sum (K := AlgebraicClosure ℚ_[ℓ]) e r.2 (-w.length)) p)

/-- **The hypercohomology of the graded pieces of a closed braid** is spanned by generalised
eigenvectors of the geometric Frobenius automorphism. -/
theorem isSpanned_weightPieces (j : ℤ) :
    IsSpanned ((hypercohomology _ F E j).obj ((weightPieces w F r).X p)) :=
  (hasSpannedCohomology_integralPieces r p j).of_iso ((hypercohomologyLatticeIso (braidStack w k) F
    E j).app ⟨_, constructibleComplex_integralPieces w F r p⟩).symm

end Braid

end WebsterWilliamson
