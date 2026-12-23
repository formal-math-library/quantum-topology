import Canon.Lemmas.StatementNotions.WebsterWilliamson.PartOfWeight
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RegularCohomology

/-!
# The two forms of the weights of hypercohomology

The hypercohomology of a Weil complex consists of the maps from the regular sheaf to its shifts. In
the other form it is the derived functor of the global sections, with the action of the Weil group.
A natural isomorphism between the two that respects the Frobenius automorphisms identifies the parts
of a given weight.

## Main results

* `StatementNotions.WebsterWilliamson.map_iSup_maxGenEigenspace`: sums of generalised eigenspaces
  under linear equivalences.
* `StatementNotions.WebsterWilliamson.nonempty_partOfWeight_iso_weightCohomology`: the two forms of
  the part of a given weight.
-/

open CategoryTheory TensorProduct WebsterWilliamson WebsterWilliamson.QuotientStack

noncomputable section

namespace StatementNotions.WebsterWilliamson

open Charts

section Eigenspaces

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {φ : Module.End K V} {ψ : Module.End K W}

theorem map_maxGenEigenspace_le (e : V →ₗ[K] W) (h : e ∘ₗ φ = ψ ∘ₗ e) (α : K) :
    (φ.maxGenEigenspace α).map e ≤ ψ.maxGenEigenspace α := by
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, Module.End.mem_maxGenEigenspace] at hx
  rw [Module.End.mem_maxGenEigenspace]
  obtain ⟨n, hn⟩ := hx
  have h' : (ψ - α • 1) ∘ₗ e = e ∘ₗ (φ - α • 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, h, LinearMap.smul_comp, LinearMap.comp_smul]
    rfl
  exact ⟨n, congr($(Module.End.commute_pow_left_of_commute h' n) x).trans
    ((congrArg e hn).trans (map_zero e))⟩

/-- A linear equivalence that carries an endomorphism to another one carries the sums of its
generalised eigenspaces to those of the other. -/
theorem map_iSup_maxGenEigenspace (e : V ≃ₗ[K] W)
    (h : e.toLinearMap ∘ₗ φ = ψ ∘ₗ e.toLinearMap) (P : K → Prop) :
    (⨆ (α : K) (_ : P α), φ.maxGenEigenspace α).map e.toLinearMap =
      ⨆ (α : K) (_ : P α), ψ.maxGenEigenspace α := by
  simp_rw [Submodule.map_iSup]
  refine iSup_congr fun α ↦ iSup_congr fun _ ↦ le_antisymm (map_maxGenEigenspace_le _ h α) ?_
  refine fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  refine map_maxGenEigenspace_le e.symm.toLinearMap (LinearMap.ext fun z ↦ ?_) α
    (Submodule.mem_map_of_mem hy)
  refine e.injective ((e.apply_symm_apply _).trans ?_)
  exact ((congr($h (e.symm z))).trans (congrArg ψ (e.apply_symm_apply z))).symm

end Eigenspaces

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] (K : Type) [Field K] [Algebra ℤ_[ℓ] K] [CharZero K]
  {j : ℤ} (v : ℤ)

/-- A natural isomorphism between the maps from the regular sheaf and the derived functor of the
global sections that respects the Frobenius automorphisms identifies the parts of weight `v`. -/
theorem nonempty_partOfWeight_iso_weightCohomology
    (e : ∀ E : WeilComplex S F ℓ,
      ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf S F ℓ))
        (DerivedCategory.Plus.ι.obj E) j ≃ₗ[ℤ_[ℓ]] (derivedPushforward S F ℤ_[ℓ] j).obj E)
    (he : ∀ {E E' : WeilComplex S F ℓ} (f : E ⟶ E') x,
      e E' (x ≫ (shiftFunctor _ j).map (DerivedCategory.Plus.ι.map f)) =
        ((derivedPushforward S F ℤ_[ℓ] j).map f).hom (e E x))
    (he' : ∀ (E : WeilComplex S F ℓ) x,
      e E ((DerivedCategory.singleFunctor _ 0).map (valueEnd F (regularAut ℓ) ∅) ≫ x) =
        ((derivedPushforward S F ℤ_[ℓ] j).obj E).ρ (.ofAdd 1) (e E x)) :
    Nonempty (derivedPushforward S F ℤ_[ℓ] j ⋙ partOfWeight K (Nat.card k) v ≅
      regularWeightCohomology S F ℓ K j v) := by
  have h (E : WeilComplex S F ℓ) :
      ((e E).baseChange ℤ_[ℓ] K _ _).toLinearMap ∘ₗ cohomologyFrobenius K E j =
      frobeniusEnd K ((derivedPushforward S F ℤ_[ℓ] j).obj E) ∘ₗ
        ((e E).baseChange ℤ_[ℓ] K _ _).toLinearMap := by
    ext x
    exact congrArg ((1 : K) ⊗ₜ[ℤ_[ℓ]] ·) (he' E x)
  refine ⟨(NatIso.ofComponents (fun E ↦ (LinearEquiv.ofSubmodules ((e E).baseChange ℤ_[ℓ] K _ _)
    (regularPart K E j v) (weightSubspace K (Nat.card k) v _)
    (map_iSup_maxGenEigenspace _ (h E) _)).toModuleIso) fun {E E'} f ↦ ?_).symm⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have h' : ((e E').baseChange ℤ_[ℓ] K _ _).toLinearMap ∘ₗ regularMap K f j =
      LinearMap.baseChange K ((derivedPushforward S F ℤ_[ℓ] j).map f).hom.toLinearMap ∘ₗ
        ((e E).baseChange ℤ_[ℓ] K _ _).toLinearMap := by
    ext x
    exact congrArg ((1 : K) ⊗ₜ[ℤ_[ℓ]] ·) (he f x)
  exact congr($h' x.1)

end StatementNotions.WebsterWilliamson
