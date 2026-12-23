import Canon.Lemmas.StringNet.ExtendedScalarDisc
import Canon.Lemmas.TensorCat.VecG.CharacterHalfBraiding
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# The sphere with two discs coloured by characters of a finite group

For the category of graded vector spaces of a finite group `G`, a character of `G` gives an
object of the Drinfeld centre: the unit object with the half-braiding that is the value of the
character times the unitors on the one-dimensional object of each degree. This file shows that
the string-net space of the sphere with one vertex whose two faces are discs coloured by the
objects of two characters is zero when the product of the characters is not trivial.
-/

universe w t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB

variable {k : Type w} [Field k] [CharZero k] {G : Type t} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- On the sphere with one vertex whose two faces are discs coloured by the objects of the
Drinfeld centre of two characters `χ 0`, `χ 1` of `G`, the quotient by the relations that fill
the vertex in is zero when `χ 0 * χ 1 ≠ 1`: the loop coloured by the one-dimensional object of
a degree at which the product is not one is crossed by two scalars that do not cancel. -/
theorem subsingleton_extendedSpace_quotient_loopSphere_vecG (o : Orientation loopSphere)
    (ho : o.1 0 = true) (base : Fin 2 → Fin 2) (hbase : ∀ f, loopSphere.face (base f) = f)
    (χ : Fin 2 → G →* kˣ) (β : Fin 2 → HalfBraiding (𝟙_ (VecG k ω)))
    (hβ : ∀ f g, ((β f).β (VecG.single k ω g)).hom =
      ((χ f g : kˣ) : k) • ((λ_ (VecG.single k ω g)).hom ≫ (ρ_ (VecG.single k ω g)).inv))
    (hχ : χ 0 * χ 1 ≠ 1) :
    Subsingleton
      (extendedSpace k (VecG k ω) loopSphere o base (fun f => some ⟨𝟙_ (VecG k ω), β f⟩) ⧸
        extendedCrossRelations k (VecG k ω) loopSphere o base
          fun f => some ⟨𝟙_ (VecG k ω), β f⟩) := by
  obtain ⟨g, hg⟩ : ∃ g, (χ 0 * χ 1) g ≠ 1 := not_forall.1 fun hc => hχ (MonoidHom.ext hc)
  obtain ⟨e⟩ := VecG.nonempty_rightDual_single_iso (k := k) (ω := ω) g⁻¹
  rw [inv_inv] at e
  refine Submodule.Quotient.subsingleton_iff.2
    (extendedCrossRelations_loopSphere_eq_top_of_smul k o ho base hbase β
      (VecG.single k ω g⁻¹) (fun f => ((χ f g : kˣ) : k))
      (fun f => VecG.halfBraiding_unit_hom_of_iso_single (β f) (hβ f g) e) ?_
      fun hc => hg (Units.ext hc))
  rw [VecG.scalarDim_eq]
  simp

end StringNet
