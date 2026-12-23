/-
Theories with prescribed values on the generators.
-/
import Canon.Bordism.OpenClosed.TQFT
import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.Frobenius.OpenClosed.KnowledgeableModuleCat
import Canon.Lemmas.OpenClosedTFT.Free
import Canon.Lemmas.OpenClosedTFT.Relations.WordGenerators
import Mathlib.Analysis.Complex.Basic

/-!
# Theories with prescribed values on the generators

Every knowledgeable Frobenius algebra is the value of an open-closed theory in vector spaces: the
circle and the interval go to the two algebras and the generators to products, units, forms and
the two maps between the algebras. The morphisms of the theory are written out, so that the
result can be used where the induced maps are not available.

## Main results

* `OpenClosedTQFT.exists_generatorValues`.
* `OpenClosedTQFT.scalarData`: the scalars, with forms `s ^ 2` and `s`, as such an algebra.
-/

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal OpenClosedWord
open scoped TensorProduct CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

universe u

noncomputable section

namespace OpenClosedTQFT

variable {k : Type u} [Field k]

/-- The values of a theory on the generators are the structure maps of `K`, read along linear
isomorphisms `φ` and `ψ` of the states with its two algebras. -/
structure HasGeneratorValues (Z : OpenClosedTQFT (ModuleCat.{u} k))
    (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) (φ : Z.obj circle ≃ₗ[k] K.closedAlgebra)
    (ψ : Z.obj interval ≃ₗ[k] K.openAlgebra) : Prop where
  /-- The pair of pants. -/
  pants : ∀ x y : Z.obj circle,
    φ ((μ Z.toFunctor circle circle ≫ Z.map pantsHom).hom (x ⊗ₜ[k] y)) = φ x * φ y
  /-- The disc. -/
  disc : φ ((ε Z.toFunctor ≫ Z.map discHom).hom (1 : k)) = 1
  /-- The cap. -/
  cap : ∀ x : Z.obj circle,
    (Z.map capHom ≫ η Z.toFunctor).hom x = K.closedAlgebra.form (φ x)
  /-- The merging strip. -/
  merge : ∀ a b : Z.obj interval,
    ψ ((μ Z.toFunctor interval interval ≫ Z.map mergeHom).hom (a ⊗ₜ[k] b)) = ψ a * ψ b
  /-- The half disc. -/
  halfDisc : ψ ((ε Z.toFunctor ≫ Z.map halfDiscHom).hom (1 : k)) = 1
  /-- The half disc read backwards. -/
  halfDiscCap : ∀ a : Z.obj interval,
    (Z.map halfDiscCapHom ≫ η Z.toFunctor).hom a = K.openCounit (ψ a)
  /-- The zipper. -/
  zipper : ∀ x : Z.obj circle, ψ ((Z.map zipperHom).hom x) = K.toOpen (φ x)
  /-- The cozipper. -/
  cozipper : ∀ a : Z.obj interval, φ ((Z.map cozipperHom).hom a) = K.toClosed (ψ a)

/-- The adjoint map is carried along an isomorphism of knowledgeable Frobenius algebras. -/
theorem toClosed_equiv {K L : OpenClosed.KnowledgeableAlgebra.{u, u} k} (e : K.Iso L)
    (a : K.openAlgebra) : e.closedEquiv (K.toClosed a) = L.toClosed (e.openEquiv a) := by
  refine sub_eq_zero.1 (Ideal.mem_bot.1 (L.closedAlgebra.isFrobeniusForm.eq_bot_of_le_ker
    (Ideal.span {e.closedEquiv (K.toClosed a) - L.toClosed (e.openEquiv a)}) (fun x hx => ?_) ▸
      Ideal.subset_span rfl))
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨c, rfl⟩ := e.closedEquiv.surjective y
  rw [mul_comm, sub_mul, map_sub, L.adjoint_spec, ← map_mul, e.form_closedEquiv, K.adjoint_spec,
    ← e.toOpen_comm, ← map_mul, e.openCounit_openEquiv, sub_self]

/-- Every knowledgeable Frobenius algebra gives the values of some theory on the generators. -/
theorem exists_generatorValues (K : OpenClosed.KnowledgeableAlgebra.{u, u} k) :
    ∃ (Z : OpenClosedTQFT (ModuleCat.{u} k)) (φ : Z.obj circle ≃ₗ[k] K.closedAlgebra)
      (ψ : Z.obj interval ≃ₗ[k] K.openAlgebra), HasGeneratorValues Z K φ ψ := by
  obtain ⟨Q, ⟨e⟩⟩ := ModuleCat.exists_knowledgeableAlgebra_iso K
  have := planarGenerators.isFree.{u, u + 1}.isEquivalence_evalFunctor (ModuleCat.{u} k)
  obtain ⟨Z, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage
    (F := planarGenerators.knowledgeable.evalFunctor (ModuleCat.{u} k)) Q
  obtain ⟨e₀⟩ := ModuleCat.nonempty_knowledgeableAlgebra_iso i
  let L := ModuleCat.knowledgeableAlgebra ((planarGenerators.knowledgeable.evalFunctor _).obj Z)
  let f : L.Iso K :=
    { closedEquiv := e₀.closedEquiv.trans e.closedEquiv
      openEquiv := e₀.openEquiv.trans e.openEquiv
      form_closedEquiv := fun c => (e.form_closedEquiv _).trans (e₀.form_closedEquiv c)
      openCounit_openEquiv := fun a =>
        (e.openCounit_openEquiv _).trans (e₀.openCounit_openEquiv a)
      toOpen_comm := fun c => (congrArg e.openEquiv (e₀.toOpen_comm c)).trans (e.toOpen_comm _) }
  exact ⟨Z, f.closedEquiv.toLinearEquiv, f.openEquiv.toLinearEquiv,
    { pants := fun x y => (map_mul f.closedEquiv (show L.closedAlgebra from x) y :)
      disc := (map_one f.closedEquiv :)
      cap := fun x => (f.form_closedEquiv x).symm
      merge := fun a b => (map_mul f.openEquiv (show L.openAlgebra from a) b :)
      halfDisc := (map_one f.openEquiv :)
      halfDiscCap := fun a => (f.openCounit_openEquiv a).symm
      zipper := fun x => (f.toOpen_comm x :)
      cozipper := fun a => (toClosed_equiv f a :) }⟩

/-- The scalars as the algebra of closed and of open states, with closed form `s ^ 2` times the
identity, open form `s` times the identity, the identity from closed to open and its adjoint
`s⁻¹` times the identity. -/
def scalarData (s : ℂ) (hs : s ≠ 0) : OpenClosed.KnowledgeableAlgebra.{0, 0} ℂ where
  closedAlgebra :=
    { carrier := ℂ
      form := (s * s) • LinearMap.id
      isFrobeniusForm := ⟨inferInstance, fun I hI => (Submodule.eq_bot_iff I).2 fun x hx => by
        simpa [hs] using hI x hx⟩ }
  openAlgebra := ℂ
  openCounit := s • LinearMap.id
  isNondegenerateTrace :=
    { map_commutator := fun a b => by simp [mul_comm]
      bijective := by
        refine ⟨fun a b h => ?_, fun f => ⟨s⁻¹ * f 1, LinearMap.ext_ring (by simp [hs])⟩⟩
        simpa [hs] using LinearMap.congr_fun h 1 }
  toOpen := AlgHom.id ℂ ℂ
  central c a := mul_comm _ _
  toClosed := s⁻¹ • LinearMap.id
  adjoint_spec a c := by
    change (s * s) * ((s⁻¹ * a) * c) = s * (a * c)
    field_simp
  cardy n e e' h a := by
    have hn : n = 1 := by
      have := finrank_eq_card_basis e
      rw [finrank_self, Fintype.card_fin] at this
      exact this.symm
    subst hn
    have h0 : s * (e 0 * e' 0) = 1 := by simpa using h 0 0
    change s⁻¹ * a = ∑ j, e j * a * e' j
    rw [Fin.sum_univ_one]
    field_simp
    linear_combination (-a) * h0

end OpenClosedTQFT
