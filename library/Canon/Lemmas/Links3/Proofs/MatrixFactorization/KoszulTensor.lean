import Canon.Lemmas.Dowlin.PairFactorisation
import Canon.Lemmas.Links3.MatrixFactorization.KoszulTensor
import Canon.Lemmas.Links3.MatrixFactorization.TensorHomotopy

/-!
# Extensions of an endomorphism by a pair of scalars

An endomorphism `D` of a module whose square is the scalar `w` is a factorization of `w` without a
grading: the factorization whose two parts are the module and whose two maps are `D`.  Its extension
`LinearMap.pairExtend D f g` by two scalars is the official tensor product
`Published3.Factorization.koszulTensor` with the Koszul factorization `{f, g}`.  An equivalence up
to homotopy is an isomorphism in the homotopy category, and the one of the extensions is the tensor
product `Published3.Factorization.tensorHomotopy` of the identity of `{f, g}` and the given one.

## Main results

* `Published3.Links.KoszulPair.ungraded_pairExtend`: the extension is the tensor product.
* `Published3.Links.KoszulPair.mapIso_tensorHomotopy`: the equivalences of the extensions.
-/

universe v u

open CategoryTheory

namespace Published3.Links.KoszulPair

variable {R : Type u} [CommRing R] {w w' : R} {M N : Type v} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {D : M →ₗ[R] M} {E : N →ₗ[R] N}

/-- An endomorphism with the square `w`, as a factorization of `w` with two equal parts. -/
def ungraded (D : M →ₗ[R] M) (h : D ∘ₗ D = w • LinearMap.id) : Duplex.{v} R w where
  X₀ := ModuleCat.of R M
  X₁ := ModuleCat.of R M
  d₀ := D
  d₁ := D
  d₁_comp_d₀ := h
  d₀_comp_d₁ := h

/-- The square of an extension by a pair of scalars. -/
theorem pairExtend_comp_self (h : D ∘ₗ D = w • LinearMap.id) {f g : R} (hw : f * g + w = w') :
    D.pairExtend f g ∘ₗ D.pairExtend f g = w' • LinearMap.id :=
  (Factorization.koszulTensor f g hw (ungraded D h)).d₁_comp_d₀

/-- **The extension by a pair of scalars** `f`, `g` is the tensor product with `{f, g}`. -/
theorem ungraded_pairExtend (h : D ∘ₗ D = w • LinearMap.id) {f g : R} (hw : f * g + w = w') :
    ungraded (D.pairExtend f g) (pairExtend_comp_self h hw) =
      Factorization.koszulTensor f g hw (ungraded D h) :=
  rfl

/-- An equivalence up to homotopy, as an isomorphism in the homotopy category. -/
def iso (e : LinearMap.HomotopyEquivalence D E) (h : D ∘ₗ D = w • LinearMap.id)
    (h' : E ∘ₗ E = w • LinearMap.id) :
    (CategoryTheory.Quotient.functor Duplex.homotopic).obj (ungraded D h) ≅
      (CategoryTheory.Quotient.functor Duplex.homotopic).obj (ungraded E h') where
  hom := (CategoryTheory.Quotient.functor Duplex.homotopic).map
    { f₀ := e.toMap
      f₁ := e.toMap
      comm₀ := LinearMap.ext fun v => (e.toMap_comm v).symm
      comm₁ := LinearMap.ext fun v => (e.toMap_comm v).symm }
  inv := (CategoryTheory.Quotient.functor Duplex.homotopic).map
    { f₀ := e.invMap
      f₁ := e.invMap
      comm₀ := LinearMap.ext fun v => (e.invMap_comm v).symm
      comm₁ := LinearMap.ext fun v => (e.invMap_comm v).symm }
  hom_inv_id := by
    have he : e.invMap ∘ₗ e.toMap - LinearMap.id = e.homotopy ∘ₗ D + D ∘ₗ e.homotopy :=
      LinearMap.ext fun v => by simp [e.invMap_toMap, add_comm]
    exact CategoryTheory.Quotient.sound _ ⟨⟨e.homotopy, e.homotopy, he, he⟩⟩
  inv_hom_id := by
    have he : e.toMap ∘ₗ e.invMap - LinearMap.id = e.homotopy' ∘ₗ E + E ∘ₗ e.homotopy' :=
      LinearMap.ext fun v => by simp [e.toMap_invMap, add_comm]
    exact CategoryTheory.Quotient.sound _ ⟨⟨e.homotopy', e.homotopy', he, he⟩⟩

/-- **The equivalences of the extensions** by `f`, `g` are the tensor products of the identity of
`{f, g}` and the given equivalences. -/
theorem mapIso_tensorHomotopy {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] {D : M →ₗ[R] M} {E : N →ₗ[R] N} (e : LinearMap.HomotopyEquivalence D E)
    (h : D ∘ₗ D = w • LinearMap.id) (h' : E ∘ₗ E = w • LinearMap.id) {f g : R}
    (hw : f * g + w = w') :
    iso (e.pairExtend f g) (pairExtend_comp_self h hw) (pairExtend_comp_self h' hw) =
      (CategoryTheory.Quotient.functor Duplex.homotopic).mapIso
          (Factorization.koszulTensorIso f g hw (ungraded D h)) ≪≫
        (Factorization.tensorHomotopy hw).mapIso (Iso.prod (Iso.refl
          ((CategoryTheory.Quotient.functor Duplex.homotopic).obj (Duplex.rankOne f g rfl)))
            (iso e h h')) ≪≫
        (CategoryTheory.Quotient.functor Duplex.homotopic).mapIso
          (Factorization.koszulTensorIso f g hw (ungraded E h')).symm := by
  refine Iso.ext ?_
  let k : ungraded D h ⟶ ungraded E h' :=
    ⟨e.toMap, e.toMap, LinearMap.ext fun v => (e.toMap_comm v).symm,
      LinearMap.ext fun v => (e.toMap_comm v).symm⟩
  have hk := Factorization.tensorHomotopy_map hw (𝟙 (Duplex.rankOne f g rfl)) k
  rw [CategoryTheory.Functor.map_id] at hk
  refine .trans ?_ (congrArg (fun t => (CategoryTheory.Quotient.functor Duplex.homotopic).map
    (Factorization.koszulTensorIso f g hw (ungraded D h)).hom ≫ t ≫
      (CategoryTheory.Quotient.functor Duplex.homotopic).map
        (Factorization.koszulTensorIso f g hw (ungraded E h')).inv) hk.symm)
  refine congrArg (CategoryTheory.Quotient.functor Duplex.homotopic).map (Duplex.Hom.ext
    (LinearMap.ext fun (x : M × M) => Prod.ext (one_smul R (e.toMap x.1)).symm
      (one_smul R (e.toMap x.2)).symm) (LinearMap.ext fun (x : M × M) => Prod.ext
        (one_smul R (e.toMap x.1)).symm (one_smul R (e.toMap x.2)).symm))

end Published3.Links.KoszulPair
