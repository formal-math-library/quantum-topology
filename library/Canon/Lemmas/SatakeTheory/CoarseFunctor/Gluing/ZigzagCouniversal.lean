import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Couniversal arrows to parts of an object

Let `F : D ⥤ C` have a right adjoint `R`, and let `M₂` be connected to `M` by maps `M ⟵ M₁ ⟶ M₂`,
for example as a truncation to one degree.  If `R` takes these maps to the maps that make `B₂` from
`R.obj M`, an isomorphism of `A` with `B₂` gives a couniversal arrow `F.obj A ⟶ M₂`.  Functors to a
third category, the values at a point, determine the value of this arrow.

## Main results

* `SatakeTheory.CoarseFunctor.exists_couniversal_of_zigzag`: the couniversal arrow and its value.
-/

open CategoryTheory Category

namespace SatakeTheory.CoarseFunctor

variable {C D P : Type*} [Category* C] [Category* D] [Category* P] {F : D ⥤ C} {R : C ⥤ D}
  (adj : F ⊣ R) {y : C ⥤ P} {z : D ⥤ P} {ν : Type*} (c : ν → (z ⟶ F ⋙ y)) {M M₁ M₂ : C}
  {i : M₁ ⟶ M} {p : M₁ ⟶ M₂} {B₁ B₂ : D} {i' : B₁ ⟶ R.obj M} {p' : B₁ ⟶ B₂}
  (e₁ : R.obj M₁ ≅ B₁) (h₁ : e₁.hom ≫ i' = R.map i) (e₂ : R.obj M₂ ≅ B₂)
  (h₂ : R.map p ≫ e₂.hom = e₁.hom ≫ p') {Q : P} {κ : y.obj M ⟶ Q} {κ₂ : y.obj M₂ ⟶ Q}
  (hκ : y.map p ≫ κ₂ = y.map i ≫ κ) {A : D} {ρ : y.obj (F.obj A) ⟶ Q}
  (hc : ∀ g g' : y.obj (F.obj A) ⟶ Q, (∀ v, (c v).app A ≫ g = (c v).app A ≫ g') → g = g')
  {q : ν → (z.obj B₂ ⟶ Q)}
  (hq : ∀ v, z.map p' ≫ q v = z.map i' ≫ (c v).app _ ≫ y.map (adj.counit.app M) ≫ κ)
  (hq' : ∀ v g, z.map p' ≫ g = z.map p' ≫ q v → g = q v)
  (f : A ≅ B₂) (hf : ∀ v, z.map f.hom ≫ q v = (c v).app A ≫ ρ)

include h₁ h₂ hκ hc hq hq' hf

/-- **Parts of a truncation.**  An object `M₂` is made from `M` by maps `M ⟵ M₁ ⟶ M₂`, and a right
adjoint `R` takes them to the maps that make `B₂` from `R.obj M`.  An isomorphism with `B₂` that is
compatible with values at a point gives a couniversal arrow to `M₂` with the same property. -/
theorem exists_couniversal_of_zigzag : ∃ d : F.obj A ⟶ M₂,
    (∀ Z, Function.Bijective fun φ : Z ⟶ A => F.map φ ≫ d) ∧ y.map d ≫ κ₂ = ρ := by
  let u : A ≅ R.obj M₂ := f ≪≫ e₂.symm
  have nat {N N' : D} (g : N ⟶ N') (v : ν) (h : y.obj (F.obj N') ⟶ Q) :
      (c v).app N ≫ y.map (F.map g) ≫ h = z.map g ≫ (c v).app N' ≫ h :=
    ((c v).naturality_assoc g h).symm
  have hn {N N' : C} (g : N ⟶ N') (h : y.obj N' ⟶ Q) : y.map (F.map (R.map g)) ≫
      y.map (adj.counit.app N') ≫ h = y.map (adj.counit.app N) ≫ y.map g ≫ h := by
    rw [← y.map_comp_assoc, ← y.map_comp_assoc]
    exact congrArg (fun g => y.map g ≫ h) (adj.counit.naturality g)
  have h₃ (v : ν) : z.map e₂.inv ≫ (c v).app _ ≫ y.map (adj.counit.app M₂) ≫ κ₂ = q v :=
    hq' v _ (by
      rw [← cancel_epi (z.map e₁.hom), hq, ← z.map_comp_assoc, ← z.map_comp_assoc,
        ← z.map_comp_assoc, ← h₂, h₁, assoc, e₂.hom_inv_id, comp_id, ← nat, ← nat, hn, hn, hκ])
  refine ⟨F.map u.hom ≫ adj.counit.app _, fun Z => ?_, hc _ _ fun v => ?_⟩
  · convert (adj.homEquiv Z M₂).symm.bijective.comp u.homToEquiv.bijective using 2 with φ
    simp [adj.homEquiv_counit]
  · rw [← hf, y.map_comp, assoc, nat, ← h₃, ← z.map_comp_assoc]
    rfl

end SatakeTheory.CoarseFunctor
