import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterTorsor
import Canon.Lemmas.SatakeTheory.Tori.Modification.TorsorUnique
import Canon.Lemmas.SatakeTheory.Tori.Proofs.Coordinates
import Canon.Lemmas.SatakeTheory.Tori.TrivialGroup

/-!
# Modifications of torsors of a torus at a moving point

Over a reduced base a torsor of a split torus on a family of curves is determined by its
restriction off the graph of a point and the degrees of its lines along the coordinates.

## Main results

* `SatakeTheory.Tori.exists_mapOver_of_degrees`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsTheory.BunPicard
open LanglandsStatement

namespace SatakeTheory.Tori

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

/-- The later coordinates are the coordinates of the remaining torus, on algebras. -/
theorem coordinate_succ_algHom {k : Type u} [Field k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] {r : ℕ} (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin (r + 1) → ℤ))
    (i : Fin r) : (coordinate e i.succ : AddMonoidAlgebra k ℤ →ₐ[k] H) =
      (remaining e : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H).comp
        (coordinate (BialgEquiv.refl k _) i : AddMonoidAlgebra k ℤ →ₐ[k] _) := by
  rw [coordinate_succ]
  rfl

variable {k : Type u} [Field k] [IsAlgClosed k] {X S U : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [IsReduced S.left] (z : S ⟶ X) {j : U ⟶ X ⊗ S}
  [IsOpenImmersion j.left]

/-- **Torsors of a torus with one restriction off the graph and lines of one degree along each
coordinate are isomorphic**, by an isomorphism that extends the identity of the restrictions. -/
theorem exists_mapOver_of_degrees
    (hj : Set.range j.left.base = (Set.range (lift z (𝟙 S)).left.base)ᶜ) {r : ℕ} {H : Type u}
    [CommRing H] [HopfAlgebra k H] (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ S)} {N : SchemeTorsor (hopfGroup k H) U}
    (m : MapOver j N P) (m' : MapOver j N Q)
    (hd : ∀ i, ∃ d, HasFibreDegree (characterTorsor (coordinate e i) P).characterLine d ∧
      HasFibreDegree (characterTorsor (coordinate e i) Q).characterLine d) :
    ∃ t : MapOver (𝟙 (X ⊗ S)) P Q, m.hom ≫ t.hom = m'.hom := by
  induction r generalizing H with
  | zero =>
    have hG := isIso_toUnit_of_rank_zero e
    obtain ⟨t⟩ := nonempty_mapOver_of_isIso_toUnit hG Q P (𝟙 (X ⊗ S))
    exact ⟨t, congrArg MapOver.hom ((subsingleton_mapOver_of_isIso_toUnit hG Q N j).elim
      (m.compOver t (Category.comp_id j)) m')⟩
  | succ r ih =>
    have := isIso_lift_algHomEquivSpec (bijective_pointsPair_coordinate e)
    have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k (Fin r → ℤ))).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e 0)
    have := BorelTorus.isMonHom_algHomEquivSpec (remaining e)
    let π₁ := algHomEquivSpec (coordinate e 0 : AddMonoidAlgebra k ℤ →ₐ[k] H)
    let π₂ := algHomEquivSpec (remaining e : AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] H)
    obtain ⟨d, dP, dQ⟩ := hd 0
    obtain ⟨t₁, h₁⟩ := exists_mapOver_of_degree z hj (inducedMapOver π₁ m) (inducedMapOver π₁ m')
      dP dQ
    obtain ⟨t₂, h₂⟩ := ih (BialgEquiv.refl k _) (inducedMapOver π₂ m) (inducedMapOver π₂ m')
      fun i => by
        obtain ⟨d, dP, dQ⟩ := hd i.succ
        let χ := coordinate (BialgEquiv.refl k (AddMonoidAlgebra k (Fin r → ℤ))) i
        have := BorelTorus.isMonHom_algHomEquivSpec (coordinate e i.succ)
        have := BorelTorus.isMonHom_algHomEquivSpec χ
        have hχ : algHomEquivSpec (coordinate e i.succ : AddMonoidAlgebra k ℤ →ₐ[k] H) =
            π₂ ≫ algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] _) :=
          (congrArg algHomEquivSpec (coordinate_succ_algHom e i)).trans (algHomEquivSpec_comp _ _)
        exact ⟨d, hasFibreDegree_inducedAlong π₂ _ hχ dP, hasFibreDegree_inducedAlong π₂ _ hχ dQ⟩
    obtain ⟨t, ⟨ht₁, ht₂⟩, -⟩ := existsUnique_mapOver_of_induced π₁ π₂ t₁ t₂
    refine ⟨t, congrArg MapOver.hom ((existsUnique_mapOver_of_induced π₁ π₂ (inducedMapOver π₁ m')
      (inducedMapOver π₂ m')).unique (y₁ := m.compOver t (Category.comp_id j)) ⟨?_, ?_⟩
        ⟨rfl, rfl⟩)⟩
    · rw [inducedMapOver_compOver, ht₁]
      exact MapOver.ext h₁
    · rw [inducedMapOver_compOver, ht₂]
      exact MapOver.ext h₂

end SatakeTheory.Tori

end
