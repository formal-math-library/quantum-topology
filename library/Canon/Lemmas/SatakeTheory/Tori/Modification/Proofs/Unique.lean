import Canon.Lemmas.LanglandsStatement.Hecke.Modification
import Canon.Lemmas.SatakeTheory.Tori.Modification.Proofs.TorusUnique

/-!
# A modification for a torus at one moving point is determined by degrees

Over a reduced algebra two modifications of a torsor of a split torus at one moving point of a
curve are isomorphic when their lines along each coordinate have one degree.

## Main results

* `SatakeTheory.Tori.isPush_id_of_degrees`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u} [Fintype I]
  [Unique I]

/-- The complement of the graph of one point. -/
theorem range_graphsComplementι_of_unique [IsSeparated X.hom] {S : Over (Spec (CommRingCat.of k))}
    (x : I → (S ⟶ X)) : Set.range (graphsComplementι x).left.base =
      (Set.range (lift (x default) (𝟙 S)).left.base)ᶜ := by
  refine (Scheme.Opens.range_ι (graphsComplementOpens x)).trans ?_
  ext y
  refine (mem_graphsComplementOpens x y).trans ?_
  rw [Unique.forall_iff, Set.mem_compl_iff, Over.lift_left]
  rfl

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {R A H : Type u} [CommRing R] [Algebra k R]
  [CommRing A] [Algebra k A] [CommRing H] [HopfAlgebra k H] {r : ℕ}
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor (hopfGroup k H) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- **A modification for a torus at one moving point is determined by the degrees of its lines**
over a reduced algebra. -/
theorem isPush_id_of_degrees [_root_.IsReduced A] (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {M M' : Modification A x P} (h : M.map = M'.map)
    (hd : ∀ i, ∃ d, HasFibreDegree (characterTorsor (coordinate e i) M.source).characterLine d ∧
      HasFibreDegree (characterTorsor (coordinate e i) M'.source).characterLine d) :
    Modification.IsPush (AlgHom.id k A) M M' := by
  obtain ⟨f, Q, o⟩ := M
  obtain ⟨f', Q', o'⟩ := M'
  obtain rfl : f = f' := h
  have : AlgebraicGeometry.IsReduced ((Spec (.of A)).asOver (Spec (.of k))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of A)))
  obtain ⟨t, ht⟩ := exists_mapOver_of_degrees (paramTuple x f default)
    (range_graphsComplementι_of_unique (paramTuple x f)) e o' o fun i =>
      let ⟨d, h₁, h₂⟩ := hd i
      ⟨d, h₂, h₁⟩
  refine ⟨AlgHom.id_comp _, (MapOver.idMap Q'
    Modification.whiskerLeft_algHomEquivSpec_id).compOver t (Category.comp_id _), ?_⟩
  change o'.hom ≫ 𝟙 _ ≫ t.hom = _
  rw [Category.id_comp, ht, Modification.offMap_id, Category.id_comp]

end SatakeTheory.Tori

end
