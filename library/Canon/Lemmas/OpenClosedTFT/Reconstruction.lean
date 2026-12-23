/-
Reconstruction of open-closed theories in finite-dimensional vector spaces.
-/
import Canon.Bordism.OpenClosed.AssociatedAlgebra
import Canon.Lemmas.OpenClosedTFT.AlgebraicData
import Canon.Lemmas.OpenClosedTFT.LinearTheories

/-!
# Reconstruction from a free category

If `2Cob^ext` is free on a knowledgeable Frobenius object whose structure maps are the generators,
a knowledgeable Frobenius algebra is the associated algebra of a theory on all one-manifolds with
values in finite-dimensional vector spaces, unique up to isomorphism.

## Main results

* `OpenClosedTQFT.exists_hasAssociatedAlgebra`: every theory has an associated algebra.
* `OpenClosedTQFT.exists_hasAssociatedAlgebra_of_isFree`: every algebra is associated to a theory.
* `OpenClosedTQFT.nonempty_iso_of_hasAssociatedAlgebra`: the theory is unique.
* `OpenClosedTQFT.IsDataIso.cozipper`: the zipper read backwards gives the open-to-closed map.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace OpenClosed.KnowledgeableAlgebra.Iso

variable {k : Type u} [Field k] {K L M : KnowledgeableAlgebra.{u, u} k}

/-- The inverse of an isomorphism of knowledgeable Frobenius algebras. -/
def symm (e : Iso K L) : Iso L K where
  closedEquiv := e.closedEquiv.symm
  openEquiv := e.openEquiv.symm
  form_closedEquiv c := by rw [← e.form_closedEquiv, e.closedEquiv.apply_symm_apply]
  openCounit_openEquiv a := by rw [← e.openCounit_openEquiv, e.openEquiv.apply_symm_apply]
  toOpen_comm c := e.openEquiv.injective (by
    rw [e.openEquiv.apply_symm_apply, e.toOpen_comm, e.closedEquiv.apply_symm_apply])

/-- The composite of two isomorphisms of knowledgeable Frobenius algebras. -/
def trans (e : Iso K L) (e' : Iso L M) : Iso K M where
  closedEquiv := e.closedEquiv.trans e'.closedEquiv
  openEquiv := e.openEquiv.trans e'.openEquiv
  form_closedEquiv c := by simp [e'.form_closedEquiv, e.form_closedEquiv]
  openCounit_openEquiv a := by simp [e'.openCounit_openEquiv, e.openCounit_openEquiv]
  toOpen_comm c := by simp [e.toOpen_comm, e'.toOpen_comm]

end OpenClosed.KnowledgeableAlgebra.Iso

namespace OpenClosedTQFT

open OpenClosedWord

variable {k : Type u} [Field k] {T : OpenClosedTQFT (ModuleCat.{u} k)}
  {K L : OpenClosed.KnowledgeableAlgebra.{u, u} k}
  {φ : T.obj circle ≃ₗ[k] K.closedAlgebra} {ψ : T.obj interval ≃ₗ[k] K.openAlgebra}

/-- An isomorphism of algebras moves the identification of the states along. -/
theorem IsDataIso.trans (h : IsDataIso T K φ ψ) (e : OpenClosed.KnowledgeableAlgebra.Iso K L) :
    IsDataIso T L (φ.trans e.closedEquiv.toLinearEquiv) (ψ.trans e.openEquiv.toLinearEquiv) where
  closedMul x y := by simp [h.closedMul]
  closedUnit := by simp [h.closedUnit]
  closedCounit x := by simp [e.form_closedEquiv, h.closedCounit]
  openMul a b := by simp [h.openMul]
  openUnit := by simp [h.openUnit]
  openCounit a := by simp [e.openCounit_openEquiv, h.openCounit]
  closedToOpen x := by simp [h.closedToOpen, e.toOpen_comm]

/-- Two algebras which the same states are identified with are isomorphic. -/
theorem IsDataIso.nonempty_iso {φ' : T.obj circle ≃ₗ[k] L.closedAlgebra}
    {ψ' : T.obj interval ≃ₗ[k] L.openAlgebra} (h : IsDataIso T K φ ψ)
    (h' : IsDataIso T L φ' ψ') : Nonempty (OpenClosed.KnowledgeableAlgebra.Iso K L) :=
  ⟨{ closedEquiv := AlgEquiv.ofLinearEquiv (φ.symm.trans φ')
      (by simp [← h.closedUnit, h'.closedUnit])
      (fun x y => by
        obtain ⟨x, rfl⟩ := φ.surjective x
        obtain ⟨y, rfl⟩ := φ.surjective y
        simp [← h.closedMul, h'.closedMul])
     openEquiv := AlgEquiv.ofLinearEquiv (ψ.symm.trans ψ')
      (by simp [← h.openUnit, h'.openUnit])
      (fun x y => by
        obtain ⟨x, rfl⟩ := ψ.surjective x
        obtain ⟨y, rfl⟩ := ψ.surjective y
        simp [← h.openMul, h'.openMul])
     form_closedEquiv := fun c => by
      obtain ⟨c, rfl⟩ := φ.surjective c
      simp [h.closedCounit, h'.closedCounit]
     openCounit_openEquiv := fun a => by
      obtain ⟨a, rfl⟩ := ψ.surjective a
      simp [h.openCounit, h'.openCounit]
     toOpen_comm := fun c => by
      obtain ⟨c, rfl⟩ := φ.surjective c
      simp [← h.closedToOpen, h'.closedToOpen] }⟩

/-- If the image of the zipper read backwards is adjoint to that of the zipper, it is carried to
the open-to-closed map of the algebra. -/
theorem IsDataIso.cozipper (h : IsDataIso T K φ ψ)
    (hadj : ∀ a c, T.closedCounit (T.closedMul ((T.map cozipperHom).hom a) c) =
      T.openCounit (T.openMul a (T.closedToOpen c))) (a : T.obj interval) :
    φ ((T.map cozipperHom).hom a) = K.toClosed (ψ a) := by
  rw [h.eq_adjoint (T.map cozipperHom).hom hadj]
  simp

variable {P : KnowledgeableFrobenius OpenClosedWord} {eA : P.A = interval} {eC : P.C = circle}

/-- The image of the zipper read backwards is adjoint to that of the zipper, when it is the
open-to-closed map of a generating object. -/
theorem IsGeneratedBy.cozipper_adjoint (hP : IsGeneratedBy P eA eC)
    (hι : eqToHom eA.symm ≫ P.ιStar ≫ eqToHom eC = cozipperHom)
    (Z : OpenClosedTQFT (ModuleCat.{u} k)) (a : Z.obj interval) (c : Z.obj circle) :
    Z.closedCounit (Z.closedMul ((Z.map cozipperHom).hom a) c) =
      Z.openCounit (Z.openMul a (Z.closedToOpen c)) := by
  have H := (ModuleCat.knowledgeableAlgebra (P.imageObj Z.toFunctor)).adjoint_spec
  cases P with | mk A C ι ιStar =>
  dsimp only at eA eC
  subst eA eC
  obtain ⟨hmC, hoC, hεC, hmA, hoA, hεA, hι'⟩ := hP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id] at hmC hεC hmA hεA hι' hι
  simp only [closedMul, closedCounit, openMul, openCounit, closedToOpen,
    ← hmC, ← hεC, ← hmA, ← hεA, ← hι', ← hι]
  exact H a c

/-- The data of a theory form a knowledgeable Frobenius algebra. -/
theorem exists_hasAssociatedAlgebra (hP : IsGeneratedBy P eA eC)
    (hι : eqToHom eA.symm ≫ P.ιStar ≫ eqToHom eC = cozipperHom)
    (Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k)) :
    ∃ K : OpenClosed.KnowledgeableAlgebra.{u, u} k, HasAssociatedAlgebra Z K :=
  let ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj hP (ofFiniteDimensional Z)
  ⟨_, φ, ψ, h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.cozipper (hP.cozipper_adjoint hι _)⟩

/-- Every knowledgeable Frobenius algebra is associated to a theory. -/
theorem exists_hasAssociatedAlgebra_of_isFree (hP : IsGeneratedBy P eA eC)
    (hι : eqToHom eA.symm ≫ P.ιStar ≫ eqToHom eC = cozipperHom)
    (hfree : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{1, 0, u, u + 1} P)
    (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) :
    ∃ Z : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k), HasAssociatedAlgebra Z K := by
  obtain ⟨Q, ⟨e⟩⟩ := ModuleCat.exists_knowledgeableAlgebra_iso K
  obtain ⟨Z, ⟨i⟩⟩ := exists_curveTheory hfree eA eC Q
  obtain ⟨e'⟩ := ModuleCat.nonempty_knowledgeableAlgebra_iso i
  obtain ⟨φ, ψ, h⟩ := exists_isDataIso_imageObj hP (ofFiniteDimensional Z)
  have h' := h.trans (e'.trans e)
  exact ⟨Z, _, _, h'.1, h'.2, h'.3, h'.4, h'.5, h'.6, h'.7,
    h'.cozipper (hP.cozipper_adjoint hι _)⟩

/-- Theories with the same associated algebra are isomorphic. -/
theorem nonempty_iso_of_hasAssociatedAlgebra (hP : IsGeneratedBy P eA eC)
    (hfree : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{1, 0, u, u + 1} P)
    {Z Z' : BraidedFunctor CompactOrientedCurve (FGModuleCat.{u} k)}
    (hZ : HasAssociatedAlgebra Z K) (hZ' : HasAssociatedAlgebra Z' K) : Nonempty (Z ≅ Z') := by
  obtain ⟨φ, ψ, c₁, c₂, c₃, c₄, c₅, c₆, c₇, -⟩ := hZ
  obtain ⟨φ', ψ', d₁, d₂, d₃, d₄, d₅, d₆, d₇, -⟩ := hZ'
  obtain ⟨_, _, hc⟩ := exists_isDataIso_imageObj hP (ofFiniteDimensional Z)
  obtain ⟨_, _, hd⟩ := exists_isDataIso_imageObj hP (ofFiniteDimensional Z')
  obtain ⟨e⟩ := hc.nonempty_iso (φ' := φ) (ψ' := ψ) ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇⟩
  obtain ⟨e'⟩ := hd.nonempty_iso (φ' := φ') (ψ' := ψ') ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇⟩
  obtain ⟨i⟩ := ModuleCat.nonempty_iso_of_knowledgeableAlgebra _ _ (e.trans e'.symm)
  exact nonempty_iso_of_imageObj hfree Z Z' i

end OpenClosedTQFT
