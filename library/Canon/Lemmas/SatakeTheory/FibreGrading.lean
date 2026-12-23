/-
Gradings of the forgetful functor of comodules are maps to a monoid algebra.
-/
import Canon.CategoryTheory.Monoidal.FibreFunctor
import Canon.Comodule.Forgetful
import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.Comodule.Tannaka.FunctorReconstruction
import Canon.Lemmas.SatakeCategory.DualGroup.CategorySemisimple

/-!
# Gradings of the forgetful functor

Let `A` be a commutative bialgebra over a field and `X` an additive commutative monoid.  A grading
by `X` of the forgetful functor of the comodules over `A`, for which degrees add in tensor
products, is the grading by the weights of exactly one map of bialgebras `A → k[X]`, that is, of
one homomorphism to `Spec A` from the diagonalisable monoid with characters `X`.  For `X = ℤ`
these are the one-parameter subgroups.

## Main results

* `SatakeTheory.FibreGrading.existsUnique_weightSpace_eq_part`.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] Classical.propDecidable

universe u

noncomputable section

namespace SatakeTheory.FibreGrading

open FDComod

variable {k : Type u} [Field k]

section Space

variable {V : Type u} [AddCommGroup V] [Module k V] {X : Type u} {W : X → Submodule k V}

/-- Linear maps that agree on submodules which span are equal. -/
theorem hom_ext_of_iSup_eq_top (hW : ⨆ χ, W χ = ⊤) {U : Type*} [AddCommGroup U] [Module k U]
    {p q : V →ₗ[k] U} (h : ∀ χ, ∀ v ∈ W χ, p v = q v) : p = q := by
  have hle : (⊤ : Submodule k V) ≤ LinearMap.eqLocus p q :=
    hW.symm.le.trans (iSup_le fun χ v hv => h χ v hv)
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- The coaction of `k[X]` whose weight spaces are the summands of a decomposition. -/
theorem exists_coact (hi : iSupIndep W) (hW : ⨆ χ, W χ = ⊤) :
    ∃ c : V →ₗ[k] V ⊗[k] AddMonoidAlgebra k X,
      ∀ χ, ∀ v ∈ W χ, c v = v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 := by
  have h : DirectSum.IsInternal W :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hi, hW⟩
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) h
  refine ⟨DirectSum.toModule k X _ (fun χ =>
    (TensorProduct.mk k V (AddMonoidAlgebra k X)).flip (AddMonoidAlgebra.single χ 1) ∘ₗ
      (W χ).subtype) ∘ₗ e.symm.toLinearMap, fun χ v hv => ?_⟩
  have he : e.symm v = DirectSum.lof k X (fun χ => W χ) χ ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof W χ ⟨v, hv⟩).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, he, DirectSum.toModule_lof]
  rfl

end Space

variable {A : Type u} [CommRing A] [Bialgebra k A] {X : Type u}

section Grading

variable (g : (forgetModule (k := k) (A := A)).Grading X)

/-- The parts of a grading as submodules of the comodule. -/
abbrev piece (M : FDComod k A) (χ : X) : Submodule k M := g.part M χ

/-- The pieces span. -/
theorem iSup_piece (M : FDComod k A) : ⨆ χ, piece g M χ = ⊤ := g.iSup_eq_top M

/-- The pieces are independent. -/
theorem iSupIndep_piece (M : FDComod k A) : iSupIndep (piece g M) := g.independent M

/-- Maps of comodules preserve the pieces. -/
theorem map_mem_piece {M N : FDComod k A} (f : M ⟶ N) {χ : X} {v : M} (hv : v ∈ piece g M χ) :
    Hom.toLinearMap f v ∈ piece g N χ := g.map_mem f hv

/-- The coaction of `k[X]` for which the parts of the grading are the weight spaces. -/
def coactOf (M : FDComod k A) : M →ₗ[k] M ⊗[k] AddMonoidAlgebra k X :=
  (exists_coact (iSupIndep_piece g M) (iSup_piece g M)).choose

/-- The coaction on a vector of one degree. -/
theorem coactOf_apply {M : FDComod k A} {χ : X} {v : M} (hv : v ∈ piece g M χ) :
    coactOf g M v = v ⊗ₜ[k] AddMonoidAlgebra.single χ 1 :=
  (exists_coact (iSupIndep_piece g M) (iSup_piece g M)).choose_spec χ v hv

end Grading

variable [AddCommMonoid X] (g : (forgetModule (k := k) (A := A)).Grading X)

/-- The comodule over `k[X]` given by the parts of the grading. -/
abbrev gradedObj (M : FDComod k A) : FDComod k (AddMonoidAlgebra k X) where
  carrier := M
  coact := coactOf g M
  coassoc := hom_ext_of_iSup_eq_top (iSup_piece g M) fun χ v hv => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coactOf_apply g hv,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul]
    simp
  counit := hom_ext_of_iSup_eq_top (iSup_piece g M) fun χ v hv => by
    simp only [LinearMap.comp_apply, coactOf_apply g hv, LinearMap.lTensor_tmul]
    simp

/-- The functor to comodules over `k[X]` that a grading gives. -/
def gradedFunctor : FDComod k A ⥤ FDComod k (AddMonoidAlgebra k X) where
  obj M := gradedObj g M
  map {M N} f := ofHom (M := gradedObj g M) (N := gradedObj g N)
    (Hom.toLinearMap (M := M) (N := N) f) <|
    hom_ext_of_iSup_eq_top (iSup_piece g M) fun χ v hv => by
      change coactOf g N (Hom.toLinearMap (M := M) (N := N) f v) =
        (Hom.toLinearMap (M := M) (N := N) f).rTensor _ (coactOf g M v)
      rw [coactOf_apply g (map_mem_piece g f hv), coactOf_apply g hv, LinearMap.rTensor_tmul]

variable {g}

/-- When degrees add, the coaction of the grading on a tensor product is the one of the tensor
product of comodules. -/
theorem tensorCoact_gradedObj (hg : g.IsMonoidal) (M N : FDComod k A) :
    tensorCoact (gradedObj g M) (gradedObj g N) = coactOf g (FDComod.tensorObj M N) := by
  refine TensorProduct.ext (hom_ext_of_iSup_eq_top (iSup_piece g M) fun χ v hv =>
    hom_ext_of_iSup_eq_top (iSup_piece g N) fun ψ w hw => ?_)
  have hvw : v ⊗ₜ[k] w ∈ piece g (FDComod.tensorObj M N) (χ + ψ) := hg.μ_mem hv hw
  change tensorCoact (gradedObj g M) (gradedObj g N) (v ⊗ₜ[k] w) =
    coactOf g (FDComod.tensorObj M N) (v ⊗ₜ[k] w)
  rw [coactOf_apply g hvw, tensorCoact_tmul]
  change mulTensor k M N _ (coactOf g M v ⊗ₜ[k] coactOf g N w) = _
  rw [coactOf_apply g hv, coactOf_apply g hw, mulTensor_tmul, AddMonoidAlgebra.single_mul_single,
    one_mul]

/-- The functor of a grading leaves tensor products in place when degrees add. -/
def gradedμIso (hg : g.IsMonoidal) (M N : FDComod k A) :
    (gradedFunctor g).obj M ⊗ (gradedFunctor g).obj N ≅ (gradedFunctor g).obj (M ⊗ N) :=
  isoOfLinearEquiv (LinearEquiv.refl k (M ⊗[k] N)) <| by
    refine LinearMap.ext fun x => ?_
    refine (LinearMap.congr_fun (tensorCoact_gradedObj hg M N) x).symm.trans ?_
    exact (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := AddMonoidAlgebra k X)
      (N := M ⊗[k] N)) _).symm

/-- The functor of a grading leaves the unit in place when it has degree zero. -/
def gradedεIso (hg : g.IsMonoidal) :
    𝟙_ (FDComod k (AddMonoidAlgebra k X)) ≅ (gradedFunctor g).obj (𝟙_ (FDComod k A)) :=
  isoOfLinearEquiv (LinearEquiv.refl k k) <| by
    refine LinearMap.ext_ring ?_
    have h1 : (1 : k) ∈ piece g (𝟙_ (FDComod k A)) 0 := hg.ε_mem
    refine (coactOf_apply g h1).trans ?_
    exact (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := AddMonoidAlgebra k X)
      (N := k)) _).symm

/-- The functor of a grading for which degrees add is monoidal, by identities. -/
abbrev gradedMonoidal (hg : g.IsMonoidal) : (gradedFunctor g).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := gradedεIso hg
      μIso := gradedμIso hg
      μIso_hom_natural_left := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun M => hom_ext (TensorProduct.ext' fun x c => by
        exact (TensorProduct.rid_tmul x c).trans (TensorProduct.rid_tmul x c).symm) }

/-- A grading of the forgetful functor for which degrees add in tensor products is the grading by
the weights of exactly one map of bialgebras to `k[X]`. -/
theorem existsUnique_weightSpace_eq_part (hg : g.IsMonoidal) :
    ∃! φ : A →ₐc[k] AddMonoidAlgebra k X, ∀ M χ, weightSpace φ M χ = g.part M χ := by
  let _ := gradedMonoidal hg
  obtain ⟨φ, hφ⟩ := exists_bialgHom_of_monoidal_functor (gradedFunctor g)
    (fun M => LinearEquiv.refl k M) (fun _ => rfl) (fun _ _ => TensorProduct.ext' fun _ _ => rfl)
    rfl
  have hle : ∀ M χ, piece g M χ ≤ weightSpace φ M χ := fun M χ v hv => by
    rw [mem_weightSpace]
    refine (LinearMap.congr_fun (hφ M) v).trans ?_
    refine (LinearMap.congr_fun (LinearMap.rTensor_id (R := k) (M := AddMonoidAlgebra k X)
      (N := M)) _).trans ?_
    exact coactOf_apply g hv
  refine ⟨φ, fun M χ => weightSpace_eq_of_isInternal φ M (piece g M)
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_piece g M, iSup_piece g M⟩) (hle M) χ, fun ψ hψ => ?_⟩
  have h (M : FDComod k A) : (φ.toCoalgHom.toLinearMap.lTensor M ∘ₗ M.coact) ∘ₗ LinearMap.id =
      (LinearMap.id : M →ₗ[k] M).rTensor _ ∘ₗ ψ.toCoalgHom.toLinearMap.lTensor M ∘ₗ M.coact := by
    rw [LinearMap.comp_id, LinearMap.rTensor_id, LinearMap.id_comp]
    exact hom_ext_of_iSup_eq_top (iSup_piece g M) fun χ v hv =>
      (mem_weightSpace.1 (hle M χ hv)).trans (mem_weightSpace.1 ((hψ M χ).symm ▸ hv)).symm
  have hc : ψ.toCoalgHom = φ.toCoalgHom := corestrict_coalgHom_injective h
  exact DFunLike.ext _ _ fun a => DFunLike.congr_fun hc a

end SatakeTheory.FibreGrading
