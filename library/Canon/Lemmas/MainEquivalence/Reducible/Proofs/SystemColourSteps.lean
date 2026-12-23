import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemColours

/-!
# A further factor of the label at a point, on local systems

The colour of a word is restricted to the local systems with the tuples of points that begin with
`x`.  There a further factor of the first label of the word is a further value at `x`.

## Main definitions and results

* `MainEquivalence.LabelWord.colourMul`: the colour of a word beside a further label.
* `MainEquivalence.LabelWord.systemColour_mul`: its restriction.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
  Functor.LaxMonoidal Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels)
open SatakeTheory.Tori (entryValue)

namespace MainEquivalence.LabelWord

/-- Products that change places over a braided functor. -/
private theorem map_braiding_comp_inv {𝒜 𝒞 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [BraidedCategory 𝒜] [Category* 𝒞] [MonoidalCategory 𝒞] [BraidedCategory 𝒞] (F : 𝒜 ⥤ 𝒞)
    [F.Braided] {a b c : 𝒜} {x y z w : 𝒞} {m : a ⊗ b ⟶ c} {q : z ⟶ F.obj c} [IsIso q]
    {e : x ⟶ F.obj a} {p : y ⟶ F.obj b} [IsIso p] {n : x ⊗ y ⟶ z} [IsIso n]
    (h : n ≫ q = (e ⊗ₘ p) ≫ μ F a b ≫ F.map m) {e₀ : F.obj a ⟶ x} (h₀ : e₀ ≫ e = 𝟙 _)
    {e' : x ⟶ w} {e'' : F.obj a ⟶ w} (he : e₀ ≫ e' = e'') :
    F.map ((β_ b a).hom ≫ m) ≫ inv q ≫ inv ((β_ y x).hom ≫ n) ≫ y ◁ e' =
      δ F b a ≫ (inv p ⊗ₘ e'') := by
  have h₁ : F.map m ≫ inv q = δ F a b ≫ (e₀ ⊗ₘ inv p) ≫ n := by
    rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, h, tensorHom_comp_tensorHom_assoc, h₀,
      IsIso.inv_hom_id]
    simp
  rw [F.map_comp, Category.assoc, reassoc_of% h₁, Functor.map_braiding]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← BraidedCategory.braiding_naturality_assoc, ← he]
  simp [← id_tensorHom, tensorHom_comp_tensorHom]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  (V : 𝒱ᵒᵖ ⥤ sheafColours B) [V.Monoidal] (U : 𝒱) (a : LabelWord x 𝒱)

/-- The colour of a word beside a further label at its first point. -/
abbrev colourMul : a.colour V ⊗
    (colourPullback (entryValue X B (⟨0⟩ : Labels.{u} a.length))).obj (V.obj (op U)) ⟶
      colour (x := x) V { a with labels := (U ⊗ a.labels.1, a.labels.2) } :=
  a.valuesMul V U fun j => entryValue X B (⟨j⟩ : Labels.{u} a.length)

/-- **A further factor of the label at `x`** is a further value at `x`. -/
theorem systemColour_mul :
    (colourPullback (atSystems x B a.length)).map (a.colourMul V U) ≫
        (systemColour (x := x) V { a with labels := (U ⊗ a.labels.1, a.labels.2) }).hom ≫
          a.factorValues V U =
      δ (colourPullback (atSystems x B a.length)) _ _ ≫ ((a.systemColour V).hom ⊗ₘ
        eqToHom ((colourPullback_obj_of_comp (atSystems_entryValue x B a.length 0) _).symm.trans
          (colourPullback_obj_of_comp rfl _))) :=
  map_braiding_comp_inv (colourPullback (atSystems x B a.length))
    (a.mulValues_comp_pullProduct U (atSystems_entryValue x B a.length))
    (e₀ := eqToHom (colourPullback_obj_of_comp (atSystems_entryValue x B a.length 0) _).symm)
    (by simp) (eqToHom_trans _ _)

end MainEquivalence.LabelWord

end
