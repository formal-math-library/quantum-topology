/-
The degenerate edges and the triangles between the objects that the categories are.
-/
import Canon.Lemmas.PrOperad.Object

/-!
# Composites of functors in `PrOp k`

* `PrOp.edge_ofFunctor_injective`: distinct functors give distinct edges.
* `PrOp.exists_σ_pt_eq`: the degenerate edge at a category is the edge of its identity.
* `PrOp.exists_two_simplex_ofFunctor_iff`: three functors bound a triangle exactly when the third
  is isomorphic to the composite of the others.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp

open PrOp.Fam

/-- Distinct functors give distinct edges. -/
theorem edge_ofFunctor_injective {C D : Pr.{w, w, w + 1} k} {F G : C.carrier ⥤ D.carrier}
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G)
    (h : edge (Hom.ofFunctor F hF) = edge (Hom.ofFunctor G hG)) : F = G := by
  rw [← Hom.toFunctor_ofFunctor F hF, edge_injective h, Hom.toFunctor_ofFunctor]

/-- The degenerate edge at the object of `C` is the edge of the identity functor. -/
theorem exists_σ_pt_eq (C : Pr.{w, w, w + 1} k) :
    ∃ hF : (𝟭 C.carrier).Additive ∧ (𝟭 C.carrier).Linear k ∧
        PreservesColimitsOfSize.{w, w} (𝟭 C.carrier),
      (PrOp.{w} k).σ 0 (pt C) = edge (Hom.ofFunctor (𝟭 C.carrier) hF) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, by
    rw [Hom.ofFunctor_id, pt_eq_vertex, σ_zero_vertex]⟩

/-- Between three objects there is a 2-simplex with the edges of `F`, `G` and `H` exactly when
`H` is isomorphic to the composite of `F` and `G`. -/
theorem exists_two_simplex_ofFunctor_iff {C D E : Pr.{w, w, w + 1} k}
    {F : C.carrier ⥤ D.carrier} {G : D.carrier ⥤ E.carrier} {H : C.carrier ⥤ E.carrier}
    (hF : F.Additive ∧ F.Linear k ∧ PreservesColimitsOfSize.{w, w} F)
    (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G)
    (hH : H.Additive ∧ H.Linear k ∧ PreservesColimitsOfSize.{w, w} H) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = edge (Hom.ofFunctor F hF) ∧
        (PrOp.{w} k).δ 0 σ = edge (Hom.ofFunctor G hG) ∧
          (PrOp.{w} k).δ 1 σ = edge (Hom.ofFunctor H hH)) ↔
      Nonempty (H ≅ F ⋙ G) := by
  rw [exists_two_simplex_iff_comp]
  constructor
  · rintro ⟨-, ⟨e⟩⟩
    exact ⟨Functor.isoWhiskerLeft
      (Functor.pi' fun _ : Fin 1 => 𝟭 C.carrier : C.carrier ⥤ (Fam.single C).total)
      (Functor.isoWhiskerRight e (Pi.eval (fun _ : Fin 1 => E.carrier) 0))⟩
  · rintro ⟨e⟩
    exact ⟨funext fun i => congrArg some (Subsingleton.elim _ _),
      ⟨NatIso.ofComponents (fun x => Pi.isoMk fun _ : Fin 1 => e.app (x 0))
        fun g => funext fun _ => e.hom.naturality (g 0)⟩⟩

end PrOp

end PrTensor
