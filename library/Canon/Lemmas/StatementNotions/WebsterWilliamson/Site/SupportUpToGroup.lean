import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocalEquivalence
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenImmersion

/-!
# The support of a sheaf on a quotient stack and the group

A morphism of charts of a quotient stack may contain an element of the group. So a point of a chart
that factors through a map of quotient stacks has a neighbourhood whose point is in the image of the
map, and the support condition `IsSupportedOn` does not change if the image is taken up to the
group.

## Main results

* `WebsterWilliamson.QuotientStack.isSupportedOn_iff`: the support in terms of the charts that
  factor through the map.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Chart

/-- **The support and the group.** A sheaf vanishes off the image of a map of quotient stacks, if
and only if a section is zero near every point that has no neighbourhood which factors through the
map. -/
theorem isSupportedOn_iff {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type}
    [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {φ : Map S T} {R : Type} [CommRing R]
    {X : Sheaf (etaleTopology T F) (ModuleCat.{0} R)} :
    IsSupportedOn φ X ↔ ∀ (q : Chart T F) (x : X.obj.obj (.op q)) (P : PrimeSpectrum q.ring),
      ∃ (q' : Chart T F) (f : q' ⟶ q), IsEtale f ∧
        P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧
          (imagePart F φ q' ∨ X.obj.map f.op x = 0) := by
  refine forall₃_congr fun q x P ↦ ⟨fun ⟨q', f, hf, hP, h⟩ ↦
    ⟨q', f, hf, hP, h.imp_left fun h ↦ ⟨1, by rwa [one_smul]⟩⟩, ?_⟩
  rintro ⟨q', f, hf, ⟨Q, rfl⟩, ⟨g, hg⟩ | h⟩
  · let e : .mk q'.ring (g • q'.point) (q'.isSmooth.smul g) q'.level ⟶ q' :=
      .mk (AlgHom.id k q'.ring) 0 (fun _ ↦ rfl) g⁻¹
        ((inv_smul_smul g q'.point).trans (mapPoint_id _).symm) le_rfl
    exact ⟨_, e ≫ f, .comp ⟨rfl, rfl, .of_bijective Function.bijective_id⟩ hf, ⟨Q, rfl⟩, .inl hg⟩
  · exact ⟨q', f, hf, ⟨Q, rfl⟩, .inr h⟩

end WebsterWilliamson.QuotientStack
