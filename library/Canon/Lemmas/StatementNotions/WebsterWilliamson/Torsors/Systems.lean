import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.Comparison

/-!
# Weil sheaves on all smooth maps to a quotient stack

The lisse-étale site of a quotient stack has all smooth maps to the stack, whether or not they lift
to the space. Over a finite field, the Weil sheaves on the stack are the projective systems of
sheaves on this site over the algebraic closure, with an isomorphism with their inverse image under
the Frobenius map.

## Main definitions

* `WebsterWilliamson.QuotientStack.SmoothScheme.conj σ`: the conjugate of smooth maps.

## Main results

* `WebsterWilliamson.nonempty_weilSheaf_equivalence`
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k]

namespace QuotientStack.SmoothScheme

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] (σ : F ≃ₐ[k] F)

/-- The conjugate of a scheme over a quotient stack under an automorphism `σ` of `F`: the same map
to the quotient stack, where `F` acts through `σ`. -/
def conj : SmoothScheme S F ⥤ SmoothScheme S F where
  obj p :=
    { p with
      structureMap := p.structureMap.comp σ.toAlgHom
      finiteType := .comp p.finiteType (.of_surjective _ σ.surjective) }
  map f :=
    { f with
      comp_structureMap := congrArg (AlgHom.comp · σ.toAlgHom) f.comp_structureMap }

theorem conj_obj_conj_symm_obj (p : SmoothScheme S F) :
    (conj σ).obj ((conj σ.symm).obj p) = p := by
  obtain ⟨A, s, h, t, ht⟩ := p
  let f (s : {s : F →ₐ[k] A // s.toRingHom.FiniteType}) : SmoothScheme S F := ⟨A, s.1, s.2, t, ht⟩
  exact congrArg f (Subtype.ext (AlgHom.ext fun c ↦ congrArg s (σ.symm_apply_apply c)) :
    (⟨_, ((conj σ).obj ((conj σ.symm).obj ⟨A, s, h, t, ht⟩)).finiteType⟩ :
      {s : F →ₐ[k] A // s.toRingHom.FiniteType}) = ⟨s, h⟩)

instance : (conj (S := S) σ).Faithful where
  map_injective {p _ _ _} h := hom_ext (congrArg (Hom.torsorHom (p := (conj σ).obj p)) h)

instance : (conj (S := S) σ).Full where
  map_surjective {p q} f := by
    have h : f.algHom.comp (q.structureMap.comp σ.toAlgHom) = p.structureMap.comp σ.toAlgHom :=
      f.comp_structureMap
    let g : p ⟶ q :=
      { algHom := f.algHom
        comp_structureMap := AlgHom.ext fun c ↦ by
          obtain ⟨c, rfl⟩ := σ.surjective c
          exact congr($h c)
        torsorHom := f.torsorHom
        torsorHom_comp_base := f.torsorHom_comp_base
        smul_comp_torsorHom := f.smul_comp_torsorHom
        mapPoint_torsorHom := f.mapPoint_torsorHom }
    exact ⟨g, rfl⟩

instance [S.IsAlgebraic] [Algebra.IsSeparable k F] :
    (conj σ).IsContinuous (smoothTopology S F) (smoothTopology S F) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfDownwardsClosed _ _ fun {_ d} _ ↦
      ⟨_, eqToIso (conj_obj_conj_symm_obj σ d)⟩)
    { cover_preserve {p R} hR P := by
        obtain ⟨q, f, hf, hf', hP⟩ := hR P
        exact ⟨_, (conj σ).map f, ⟨q, f, 𝟙 _, hf, (Category.id_comp _).symm⟩, hf', hP⟩ }

end QuotientStack.SmoothScheme

/-- The conjugate of a map that lifts to the space lifts to the space. -/
def QuotientStack.LisseEtale.trivialTorsorConj (S : QuotientStack k) [S.IsAlgebraic] {F : Type}
    [Field F] [Algebra k F] [Algebra.IsSeparable k F] (σ : F ≃ₐ[k] F) :
    trivialTorsor S F ⋙ SmoothScheme.conj σ ≅ conj σ ⋙ trivialTorsor S F :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-- The Weil sheaves on the quotient of a variety by an affine algebraic group are the projective
systems of sheaves on all smooth maps to the quotient stack, each with an isomorphism with its
inverse image under the Frobenius map. -/
theorem nonempty_weilSheaf_equivalence [Fintype k] (S : QuotientStack k) [S.IsAlgebraic]
    (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] :
    Nonempty (Charts.WeilSheaf S F R ≌
      SheafSystem (smoothTopology S F) (SmoothScheme.conj (Chart.frobenius k F).symm) R) :=
  have := LisseEtale.isEquivalence_restriction S F R
  have ⟨e, _⟩ := exists_equivalence_sheafSystem S F R (smoothTopology S F)
    (LisseEtale.trivialTorsorConj S (Chart.frobenius k F).symm)
  ⟨e⟩

end WebsterWilliamson
