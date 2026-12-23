import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.RegularElement
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.UnaryBaseChange

/-!
# Classes over an algebra inject into classes over a localisation

Let `δ` be a regular element of an algebra `A`.  The classes of a module over `A` of degree `n`
inject into those over `A[1 / δ]` if the module has no homology in degree `n + 1` over `A / δ`.

## Main results

* `SatakeTheory.injective_unaryClass_of_homologyVanishes`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat
  LanglandsTheory CommDGAlgCat

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {A A₀ A₁ : CommAlgCat.{u} k}

/-- The class of a regular element is injective on the homology of a module over the resolution in
degree `n` if over the quotient there is no homology in degree `n + 1`. -/
theorem eq_zero_of_regular_smul_eq_zero (π : A ⟶ A₀) {δ : A} (hδ : δ ∈ nonZeroDivisors A)
    (hπ : Function.Surjective π.hom) (hker : RingHom.ker π.hom = Ideal.span {δ})
    {M : SemifreeModule (resolvedObj k A).1.obj} {n : ℤ}
    (hM : (M.baseChange
      (resolutionMap ((degreeZeroAlgebras k).map π)).hom).toDGModule.HomologyVanishes (n + 1))
    {c : M.toDGModule.homology n} (hc : (resolvedZeroHomologyEquiv A).symm δ • c = 0) : c = 0 := by
  obtain ⟨⟨f, hf, hdf⟩, hfδ⟩ := Ideal.Quotient.mk_surjective ((resolvedZeroHomologyEquiv A).symm δ)
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [← hfδ] at hc
  refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_addSubgroupOf.2
    (mem_boundaries_of_quotient π hδ hπ hker
      (surjective_resolutionProj ((degreeZeroAlgebras k).obj A)
        fun _ hi _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx)
      (resolutionProj_exists_primitive ((degreeZeroAlgebras k).obj A))
      (surjective_resolutionProj ((degreeZeroAlgebras k).obj A₀)
        fun _ hi _ hx => eq_zero_of_mem_degreeZeroDeg hi.ne hx)
      (resolutionProj_exists_primitive ((degreeZeroAlgebras k).obj A₀))
      (resolutionMap_proj _) hf hdf ?_ hM y.2 ?_))
  · exact (show _ = resolvedZeroHomologyEquiv A (Ideal.Quotient.mk _ ⟨f, hf, hdf⟩) from rfl).trans
      ((congrArg _ hfδ).trans (RingEquiv.apply_symm_apply _ δ))
  · exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hc)

/-- A class that dies over a localisation is killed by a power of the class of the element. -/
theorem exists_pow_smul_eq_zero_of_away (ι : A ⟶ A₁) {δ : A}
    (hι : letI := ι.hom.toRingHom.toAlgebra; IsLocalization.Away δ A₁)
    {M : SemifreeModule (resolvedObj k A).1.obj} {n : ℤ} {c : M.toDGModule.homology n}
    (hc : SemifreeModule.baseChangeHomology
      (resolutionMap ((degreeZeroAlgebras k).map ι)) M n c = 0) :
    ∃ m : ℕ, (resolvedZeroHomologyEquiv A).symm δ ^ m • c = 0 := by
  let e := resolvedZeroHomologyEquiv A
  let e₁ := resolvedZeroHomologyEquiv A₁
  let := ι.hom.toRingHom.toAlgebra
  have hflat : ι.hom.toRingHom.Flat := IsLocalization.flat A₁ (Submonoid.powers δ)
  refine (SemifreeModule.isSemilinearBaseChange_baseChangeHomology
    (isFlatMap_resolutionMap_degreeZero ι hflat) M n).exists_pow_smul_eq_zero ?_ hc
  let := (zeroHomologyMap (resolutionMap ((degreeZeroAlgebras k).map ι))).toRingHom.toAlgebra
  let := (ι.hom.toRingHom.comp e.toRingHom).toAlgebra
  have : IsLocalization.Away (e.symm δ) A₁ :=
    IsLocalization.of_ringEquiv_left (M₁ := Submonoid.powers δ) e
      (by rw [Submonoid.map_powers]; exact congrArg _ (e.apply_symm_apply δ)) fun _ => rfl
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (e.symm δ))
    (AlgEquiv.ofRingEquiv (f := e₁.symm) fun r =>
      e₁.symm_apply_eq.2 (resolvedZeroHomologyEquiv_natural ι r).symm)

/-- **Classes over an algebra inject into classes over the localisation at a regular element** if
there is no homology one degree above over the quotient. -/
theorem injective_unaryClass_of_homologyVanishes (π : A ⟶ A₀) (ι : A ⟶ A₁)
    {δ : A} (hδ : δ ∈ nonZeroDivisors A) (hπ : Function.Surjective π.hom)
    (hker : RingHom.ker π.hom = Ideal.span {δ})
    (hι : letI := ι.hom.toRingHom.toAlgebra; IsLocalization.Away δ A₁)
    {v v₀ v₁ : (moduleFamily k) _⦋0⦌} (e₀ : SSet.Edge v v₀) (e₁ : SSet.Edge v v₁)
    (h₀ : (moduleFamilyToAlgebra k).app _ e₀.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ π))
    (h₁ : (moduleFamilyToAlgebra k).app _ e₁.edge =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ ι))
    (hc₀ : IsCoCartesianEdge (moduleFamilyProj k) e₀.edge)
    (hc₁ : IsCoCartesianEdge (moduleFamilyProj k) e₁.edge)
    {i : Fin (vertexTuple v).index.card} {i₀ : Fin (vertexTuple v₀).index.card}
    {i₁ : Fin (vertexTuple v₁).index.card} (hi₀ : fibre (levelEdgeMap e₀).indexHom i₀ = {i})
    (hi₁ : fibre (levelEdgeMap e₁).indexHom i₁ = {i}) {n : ℤ}
    (hn : ((vertexTuple v₀).obj i₀).HomologyVanishes (n + 1)) :
    Function.Injective (unaryClass (levelEdgeMap e₁) i₁ hi₁ n) := by
  obtain ⟨⟨R, I, M⟩, rfl⟩ : ∃ X, tupleVertex X = v := ⟨_, tupleVertex_tupleOf v⟩
  replace h₀ := h₀.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (nerveMap_app_mk₁ (resolvedSemifree k) π))
  replace h₁ := h₁.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (nerveMap_app_mk₁ (resolvedSemifree k) ι))
  obtain rfl : R = resolvedObj k A := congrArg algebraOf
    (((SSet.δ_naturality_apply (moduleFamilyToAlgebra k) 1 e₀.edge).symm.trans
      (congrArg _ e₀.src_eq)).symm.trans (congrArg ((DGAlgebra k).δ 1) h₀))
  obtain ⟨a₀, -⟩ := exists_equiv_unaryClass_eq (S := resolvedObj k A₀) e₀ hc₀
    (resolutionMap ((degreeZeroAlgebras k).map π)) h₀ hi₀ (n + 1)
  obtain ⟨a₁, ha₁⟩ := exists_equiv_unaryClass_eq (S := resolvedObj k A₁) e₁ hc₁
    (resolutionMap ((degreeZeroAlgebras k).map ι)) h₁ hi₁ n
  rw [DGModule.homologyVanishes_iff_subsingleton] at hn
  have hM := (DGModule.homologyVanishes_iff_subsingleton _).2 a₀.subsingleton
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨c, rfl⟩ := (SemifreePair.homologyMapAlong_toLevel_bijective (M i) n).2 u
  obtain ⟨m, hm⟩ := exists_pow_smul_eq_zero_of_away ι hι
    (a₁.injective ((ha₁ c).symm.trans (hu.trans (map_zero a₁).symm)))
  suffices hc : c = 0 by rw [hc]; exact map_zero _
  induction m with
  | zero => rwa [pow_zero, one_smul] at hm
  | succ m ih =>
    rw [pow_succ', mul_smul] at hm
    exact ih (eq_zero_of_regular_smul_eq_zero π hδ hπ hker hM hm)

end SatakeTheory

end
