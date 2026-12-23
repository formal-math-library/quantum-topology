import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Maps killed by a transformation, after universal arrows

Let `E` and `E₀` be families of functors which agree on the values of a functor `p₁`, up to a functor
`l`.  Let a universal arrow from `M` to `p₁ F` stay universal for `l` under a member of `E`.  Then the
left adjoints of pullback take the values of a map between members of `E` at `M` to those of `E₀` at
`F`, and maps killed by the latter give maps killed by the former.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.comp_map_eq_zero`
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

open Limits

variable {K T P P₀ P₁ : Type*} [Category* K] [Category* T] [Category* P] [Category* P₀]
  [Category* P₁] [HasZeroMorphisms T] {E : K ⥤ P₁ ⥤ P} {E₀ : K ⥤ T ⥤ P₀} {p : T ⥤ P} {p₀ : T ⥤ P₀}
  {p₁ : T ⥤ P₁} {l : P₀ ⥤ P}
  (α : E ⋙ (whiskeringLeft _ _ _).obj p₁ ≅ E₀ ⋙ (Functor.whiskeringRight _ _ _).obj l)
  (i : p₀ ⋙ l ≅ p) {J : P ⥤ T} (adj : J ⊣ p) {J₀ : P₀ ⥤ T} (adj₀ : J₀ ⊣ p₀) {c c' : K} {κ : c ⟶ c'}
  {M : P₁} {F : T} {ζ : M ⟶ p₁.obj F}

include α i adj adj₀ in
/-- **Maps killed by a transformation** between two members of a family. -/
theorem comp_map_eq_zero (h : l.IsUniversalArrowTo ((E.obj c').map ζ ≫ (α.hom.app c').app F))
    {z : T} (h₀ : ∀ f : z ⟶ J₀.obj ((E₀.obj c).obj F), f ≫ J₀.map ((E₀.map κ).app F) = 0)
    (f : z ⟶ J.obj ((E.obj c).obj M)) : f ≫ J.map ((E.map κ).app M) = 0 := by
  let θ (c : K) : (E.obj c).obj M ⟶ p.obj (J₀.obj ((E₀.obj c).obj F)) :=
    (((E.obj c).map ζ ≫ (α.hom.app c).app F) ≫ l.map (adj₀.unit.app ((E₀.obj c).obj F))) ≫
      i.hom.app (J₀.obj ((E₀.obj c).obj F))
  have hθ : p.IsUniversalArrowTo (θ c') :=
    (comp_iso_iff i _).2 ((comp_iff (G := p₀) h _).2 (adj₀.isUniversalArrowTo_unit _))
  have := (adj.isUniversalArrowTo_iff (θ c')).1 hθ
  have e : (E.map κ).app M ≫ θ c' = θ c ≫ p.map (J₀.map ((E₀.map κ).app F)) := by
    have e₁ := congr_app (α.hom.naturality κ) F
    have e₂ := adj₀.unit.naturality ((E₀.map κ).app F)
    have e₃ := i.hom.naturality (J₀.map ((E₀.map κ).app F))
    dsimp at e₁ e₂ e₃
    simp only [θ, Category.assoc]
    rw [← (E.map κ).naturality_assoc, reassoc_of% e₁, ← e₃, ← l.map_comp_assoc, e₂,
      l.map_comp_assoc]
  rw [← cancel_mono ((adj.homEquiv _ _).symm (θ c')), zero_comp, Category.assoc,
    ← adj.homEquiv_naturality_left_symm, e, adj.homEquiv_naturality_right_symm, ← Category.assoc]
  exact h₀ _

end CategoryTheory.Functor.IsUniversalArrowTo
