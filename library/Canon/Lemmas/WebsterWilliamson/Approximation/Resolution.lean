import Canon.Lemmas.WebsterWilliamson.Approximation.AcyclicMaps
import Canon.Lemmas.WebsterWilliamson.Approximation.ModuleDescent
import Canon.Lemmas.WebsterWilliamson.Approximation.SpaceConstructible
import Canon.Lemmas.WebsterWilliamson.Approximation.Triples
import Canon.Lemmas.WebsterWilliamson.Resolution.DirectImage
import Canon.Lemmas.WebsterWilliamson.Resolution.FaithfulBundle
import Canon.Lemmas.WebsterWilliamson.Resolution.Stack

/-!
# The equivariant derived category by resolutions

Let a group `G` act on a variety `X`. Bernstein and Lunts describe the equivariant complexes on `X`
by resolutions: varieties `P` over `X` with a free action of `G`, such that the map `P → X` is
acyclic up to a high degree. An equivariant complex is a triple: a complex on `X`, a complex on the
quotient of `P`, and an isomorphism between their inverse images on `P`. Here the resolutions are
the products of `X` with the schemes of unimodular families of matrices in a vector bundle.

## Main results

* `WebsterWilliamson.Adic.isEquivalence_toTriple_resolution`: the equivariant complexes are triples.
* `WebsterWilliamson.Adic.exists_resolution`: a resolution with a free action.
-/

open CategoryTheory DerivedCategory Limits FurtherNotions.WebsterWilliamson
open Supplements.WebsterWilliamson (constructibleModule)

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale Resolution Weil

section

variable {k : Type} [Field k] {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) (F : Type)
  [Field F] [Algebra k F]

/-- If the fibres over the points of the target are affine schemes with sections, then the inverse
image of sheaves is faithful. -/
theorem faithful_sheafInverseImage [Algebra.IsSeparable k F] (R : Type) [CommRing R]
    (hu : ∀ (A : Type) [CommRing A] [Algebra k A] (y : T.Points A),
      ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B) (_ : IsScalarTower k A B)
        (x : S.Points B) (h : T.Group B), Algebra.FiniteType A B ∧ φ.IsUniversal y x h ∧
          Nonempty (B →ₐ[A] A)) :
    (sheafInverseImage F hφ R).Faithful where
  map_injective {X Y u v} e := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun ⟨q⟩ ↦ by
    obtain ⟨B, _, _, _, _, x, h, _, hx, ⟨s⟩⟩ := hu q.ring q.point
    let σ : B →ₐ[k] q.ring := s.restrictScalars k
    have hσ : σ.comp (IsScalarTower.toAlgHom k q.ring B) = .id k _ := AlgHom.ext s.commutes
    have hp : mapGroup σ h • mapPoint σ (φ.onPoints x) = q.point := by
      rw [← mapPoint_smul, hx.smul_onPoints, ← mapPoint_comp]
      exact (congrArg (mapPoint · q.point) hσ).trans (mapPoint_id _)
    let i : q ⟶ (lisseMap F hφ).obj hx.scheme := .mk σ ((AlgHom.comp_assoc ..).symm.trans
      ((congrArg (AlgHom.comp · q.structureMap) hσ).trans (AlgHom.id_comp _))) (mapGroup σ h)⁻¹
        (inv_smul_eq_iff.2 hp.symm)
    let r : Retract q ((lisseMap F hφ).obj hx.scheme) :=
      ⟨i, hx.toScheme hφ, Hom.ext hσ (mul_inv_cancel _)⟩
    exact (cancel_epi (r.op.map X.obj).r).1 ((u.hom.naturality r.i.op).trans
      (congr(($e).hom.app (.op hx.scheme) ≫ _).trans (v.hom.naturality r.i.op).symm))))

theorem faithful_adicInverseImage [Fintype k] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))
    [(sheafInverseImage F hφ (IntegerRing E)).Faithful] : (adicInverseImage F hφ E).Faithful := by
  have : (Weil.inverseImage F hφ (IntegerRing E)).Faithful :=
    inferInstanceAs (mapSystem _ _).Faithful
  have : (adicInverseImage F hφ E ⋙ adicι _ F E).Faithful :=
    inferInstanceAs (adicι T F E ⋙ Weil.inverseImage F hφ _).Faithful
  exact .of_comp _ (adicι _ F E)

end

namespace Adic

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Let the fibres of a smooth map be the schemes of unimodular families of `n + 2` matrices. Then
the inverse image is fully faithful for maps to constructible systems up to degree `n`, and these
systems are the direct images of their inverse images. -/
theorem isFullUpTo_and_isIso_unit {P : QuotientStack k} {φ : Map P S} (hφ : φ.IsSmooth) {n : ℕ}
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (y : S.Points A),
      ∃ x : P.Points (UnimodularRing ι (n + 2) A), φ.IsUniversal y x 1) {K : ModuleSystem S F E}
    (hK : constructibleModule S F E K) :
    Plus.TStructure.t.IsFullUpTo (adicInverseImage F hφ E).mapDerivedPlus n
      ((Plus.singleFunctor _ 0).obj K) ∧
    IsIso ((Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ _)).unit.app K.obj) := by
  let _ : HasDerivedCategory (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E))) :=
    .standard _
  let _ : HasDerivedCategory (Sheaf (lisseEtaleTopology P F) (ModuleCat.{0} (IntegerRing E))) :=
    .standard _
  let adj := Adjunction.ofIsLeftAdjoint (sheafInverseImage F hφ (IntegerRing E))
  have := adj.right_adjoint_additive
  have h {V} {m : ℕ} := isIso_unit_and_isZero_directImage (ℓ := ℓ) (m := m) (V := V) hφ h adj
  exact ⟨isFullUpTo_of_constructibleModule hφ adj hK fun _ _ ↦ h,
    isIso_unit_of_constructibleModule hφ adj hK fun _ _ hV hV' ↦ (h hV hV').1⟩

variable [S.IsAlgebraic] [FiniteDimensional ℚ_[ℓ] E]

/-- Let `V` be a vector bundle on the quotient of a variety `X` by a group. In an interval of length
less than `n`, the equivariant complexes on `X` are the triples for the resolution by unimodular
families of `n + 2` matrices in `V`. -/
theorem isEquivalence_toTriple_resolution (V : VectorBundle S ι) {n : ℕ} {a b : ℤ}
    (hab : b < n + a) : (toTriple (V.isSmooth_ofResolution (n + 2))
      (V.isSmooth_onSpace_ofResolution (n + 2)) F E a b).IsEquivalence := by
  have : (sheafInverseImage F (V.isSmooth_onSpace_ofResolution (n + 2)) (IntegerRing E)).Faithful :=
    faithful_sheafInverseImage _ F _ fun A _ _ y ↦ by
      obtain ⟨ψ, ⟨h, -⟩, -⟩ :=
        existsUnique_map_universalFamily (RingHom.id A) (Unimodular.one ι (n + 1) A)
      exact ⟨UnimodularRing ι (n + 2) A, _, _, _, inferInstance, _, _, inferInstance,
        V.isUniversal_onSpace_ofResolution _ y, ⟨⟨ψ, fun c ↦ congr($h c)⟩⟩⟩
  have := faithful_adicInverseImage (V.isSmooth_onSpace_ofResolution (n + 2)) F E
  have h {K} := isFullUpTo_and_isIso_unit (F := F) (E := E) (K := K) (V.isSmooth_ofResolution _)
    fun A _ _ y ↦ ⟨_, V.isUniversal_ofResolution (n + 2) y⟩
  have h' {K} := isFullUpTo_and_isIso_unit (F := F) (E := E) (K := K)
    (V.isSmooth_onSpace_ofResolution _)
      fun A _ _ y ↦ ⟨_, V.isUniversal_onSpace_ofResolution (n + 2) y⟩
  refine isEquivalence_toTriple _ _ (fun K hK ↦ (h hK).1) (fun K hK ↦ (h' hK).1)
    (fun W ⟨U, hU, ⟨e⟩⟩ ↦ ?_) hab
  obtain ⟨K, ⟨i⟩, ⟨j⟩⟩ := exists_adicInverseImage_iso (V.isSmooth_ofResolution _)
    (V.isSmooth_onSpace_ofResolution _) (fun A _ _ y ↦ ⟨UnimodularRing ι (n + 2) A, _, _, _,
      inferInstance, _, inferInstance, V.isUniversal_ofResolution _ y⟩)
        (fun _ _ _ ↦ Function.injective_id) e.symm (h' hU).2
  exact ⟨K, constructibleModule_of_fromSpace (ObjectProperty.prop_of_iso _ j.symm hU), ⟨i⟩⟩

variable (S F E) in
/-- Let a group act on a variety `X`. For every `n` there is a resolution of `X` with a free action
such that in the intervals of length less than `n` the equivariant complexes on `X` are the triples
for this resolution. -/
theorem exists_resolution (n : ℕ) : ∃ (r : ℕ) (V : VectorBundle S (Fin r)),
    (∀ (A : Type) [CommRing A] [Algebra k A] (g : (V.resolution (n + 2)).Group A)
      (x : (V.resolution (n + 2)).Points A), g • x = x → g = 1) ∧
    ∀ a b : ℤ, b < n + a → (toTriple (V.isSmooth_ofResolution (n + 2))
      (V.isSmooth_onSpace_ofResolution (n + 2)) F E a b).IsEquivalence := by
  obtain ⟨r, V, hV⟩ := exists_vectorBundle_injective S
  exact ⟨r, V, fun A _ _ _ _ ↦ VectorBundle.eq_one_of_smul_resolution (hV A),
    fun _ _ ↦ isEquivalence_toTriple_resolution V⟩

end Adic

end WebsterWilliamson
