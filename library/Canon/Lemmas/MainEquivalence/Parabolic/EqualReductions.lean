import Canon.Lemmas.MainEquivalence.Chart.WeightZero
import Canon.Lemmas.MainEquivalence.Parabolic.RationalReduction
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedModifications

/-!
# Reductions that agree off finitely many points

Two reductions of a torsor on a family of curves to a closed subgroup are equal if they agree off
finitely many points: on the disc around the points both are closed subschemes of the torsor, and a
function on the disc is given by its values on the punctured disc.

## Main result

* `MainEquivalence.isPush_of_comp_eq`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H L : Type u} [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  [Algebra.FiniteType k L] {r : L →ₐc[k] H} {A : Type u} [CommRing A] [Algebra k A]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A}
  {T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {N N' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {E : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {o : MapOver (graphsComplementι (paramTuple x f)) (T.pullback (offToBase x f)) N}
  {o' : MapOver (graphsComplementι (paramTuple x f)) (T.pullback (offToBase x f)) N'}

/-- **Reductions to a closed subgroup that agree off the graphs agree.** -/
theorem isPush_of_comp_eq (hr : Function.Surjective r) (j : TorsorMapAlong r N E)
    (j' : TorsorMapAlong r N' E) (h : o.hom ≫ j.hom = o'.hom ≫ j'.hom) :
    Modification.IsPush (AlgHom.id k A) (⟨f, N, o⟩ : Modification A x T) ⟨f, N', o'⟩ := by
  obtain ⟨e⟩ := exists_affineRestriction E (discι (paramTuple x f))
  obtain ⟨v⟩ := exists_affineRestriction N (discι (paramTuple x f))
  obtain ⟨v'⟩ := exists_affineRestriction N' (discι (paramTuple x f))
  obtain ⟨φ, hφ⟩ := exists_isAffineModel o v
  obtain ⟨φ', hφ'⟩ := exists_isAffineModel o' v'
  obtain ⟨p, hp⟩ := exists_homAlong_point j e v
  obtain ⟨p', hp'⟩ := exists_homAlong_point j' e v'
  have key : φ.toAlgHom.comp p.toAlgHom = φ'.toAlgHom.comp p'.toAlgHom := by
    refine e.point_ext ?_ (AlgHom.ext fun s ↦ ?_)
    · rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hp, hp',
        ← Category.assoc, ← Category.assoc, hφ, hφ', Category.assoc, Category.assoc, h]
    · simp [HomAlong.map_algebraMap, AffineTorsor.Hom.map_algebraMap]
  have hinj := (isBandIdeal_discKer (paramTuple x f)).injective
  obtain ⟨g, hg⟩ := p.exists_hom_of_surjective (p.surjective_toAlgHom hr) p' fun a ha ↦
    φ'.injective_toAlgHom hinj ((DFunLike.congr_fun key a).symm.trans (by
      rw [AlgHom.comp_apply, ha, map_zero, map_zero]))
  have hid : (AlgHom.id k A).comp f = f := AlgHom.id_comp f
  refine Modification.isPush_of_hom (M := ⟨f, N, o⟩) (M' := ⟨f, N', o'⟩) hid hφ hφ'
    { toAlgHom := g.toAlgHom
      isEquivariant := g.isEquivariant
      map_algebraMap := fun b ↦ (g.map_algebraMap b).trans (by rw [discHom_id]) } fun b ↦ ?_
  obtain ⟨a, rfl⟩ := p.surjective_toAlgHom hr b
  exact (congrArg φ'.toAlgHom (hg a)).trans ((DFunLike.congr_fun key a).symm.trans
    (puncturedChange_id x _ rfl hid _).symm)

end MainEquivalence
