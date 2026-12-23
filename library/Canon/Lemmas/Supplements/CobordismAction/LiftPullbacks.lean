import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.Supplements.CobordismAction.LiftBaseChange
import Canon.Lemmas.Supplements.CobordismAction.PointEndomorphisms

/-!
# The 2-endomorphisms over a target and over the point

Spaces of lifts keep homotopy pullbacks of maps.  So the 2-endomorphisms of an object of `E` over
the identity of its image in `D` are the homotopy fibre of the map from the 2-endomorphisms of the
object to those of its image.  Therefore a map from `E ⟶ D` to `E' ⟶ D'` that does not change the
2-endomorphisms of objects of `E` and of `D` does not change those over `D`, either.

## Main results

* `Supplements.isHomotopyPullback_liftSpace_postcomp`
* `Supplements.isWeakEquivalence_postcomp_of_point`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open CobordismSingularities.Pullback

noncomputable section

namespace Supplements

section Squares

variable {K : Type} [SmallCategory K] {E D E₁ D₁ E₂ D₂ E₀ D₀ : K ⥤ SSet.{u}} {p : E ⟶ D}
  {p₁ : E₁ ⟶ D₁} {p₂ : E₂ ⟶ D₂} {p₀ : E₀ ⟶ D₀} {e₁ : E ⟶ E₁} {e₂ : E ⟶ E₂} {f₁ : E₁ ⟶ E₀}
  {f₂ : E₂ ⟶ E₀} {d₁ : D ⟶ D₁} {d₂ : D ⟶ D₂} {g₁ : D₁ ⟶ D₀} {g₂ : D₂ ⟶ D₀}
  (h₁ : p ≫ d₁ = e₁ ≫ p₁) (h₂ : p ≫ d₂ = e₂ ≫ p₂) (k₁ : p₁ ≫ g₁ = f₁ ≫ p₀)
  (k₂ : p₂ ≫ g₂ = f₂ ≫ p₀) {S A B : K ⥤ SSet.{u}} (i : S ⟶ A) (r : A ⟶ B)
  {z : (coherentNat B E) _⦋0⦌} {z₁ : (coherentNat B E₁) _⦋0⦌} {z₂ : (coherentNat B E₂) _⦋0⦌}
  {z₀ : (coherentNat B E₀) _⦋0⦌} (hz₁ : (coherentNat.postcomp B e₁).app _ z = z₁)
  (hz₂ : (coherentNat.postcomp B e₂).app _ z = z₂) (hw₁ : (coherentNat.postcomp B f₁).app _ z₁ = z₀)
  (hw₂ : (coherentNat.postcomp B f₂).app _ z₂ = z₀)

/-- Lifts compose in the same way along the two sides of a square of maps. -/
theorem liftSpace.postcomp_square (hE : e₁ ≫ f₁ = e₂ ≫ f₂) (hD : d₁ ≫ g₁ = d₂ ≫ g₂) :
    liftSpace.postcomp e₁ d₁ h₁ i r hz₁ ≫ liftSpace.postcomp f₁ g₁ k₁ i r hw₁ =
      liftSpace.postcomp e₂ d₂ h₂ i r hz₂ ≫ liftSpace.postcomp f₂ g₂ k₂ i r hw₂ := by
  have w₁ : (coherentNat.postcomp B (e₁ ≫ f₁)).app _ z = z₀ := by
    rw [coherentNat.postcomp_comp, NatTrans.comp_app_apply, hz₁, hw₁]
  have w₂ : (coherentNat.postcomp B (e₂ ≫ f₂)).app _ z = z₀ := hE ▸ w₁
  have c₁ : p ≫ d₁ ≫ g₁ = (e₁ ≫ f₁) ≫ p₀ := by
    rw [← Category.assoc, h₁, Category.assoc, k₁, Category.assoc]
  have c₂ : p ≫ d₂ ≫ g₂ = (e₂ ≫ f₂) ≫ p₀ := by
    rw [← Category.assoc, h₂, Category.assoc, k₂, Category.assoc]
  exact (liftSpace.postcomp_comp e₁ d₁ h₁ f₁ g₁ k₁ c₁ i r hz₁ hw₁ w₁).symm.trans
    ((liftSpace.postcomp_congr hE hD c₁ c₂ i r w₁ w₂).trans
      (liftSpace.postcomp_comp e₂ d₂ h₂ f₂ g₂ k₂ c₂ i r hz₂ hw₂ w₂))

/-- **Spaces of lifts keep homotopy pullbacks** of maps of diagrams of Kan complexes. -/
theorem isHomotopyPullback_liftSpace_postcomp (hE : ∀ k, SSet.KanComplex (E.obj k))
    (hD : ∀ k, SSet.KanComplex (D.obj k)) (hE₁ : ∀ k, SSet.KanComplex (E₁.obj k))
    (hD₁ : ∀ k, SSet.KanComplex (D₁.obj k)) (hE₂ : ∀ k, SSet.KanComplex (E₂.obj k))
    (hD₂ : ∀ k, SSet.KanComplex (D₂.obj k)) (hE₀ : ∀ k, SSet.KanComplex (E₀.obj k))
    (hD₀ : ∀ k, SSet.KanComplex (D₀.obj k))
    (sE : ∀ k, IsHomotopyPullback (e₁.app k) (e₂.app k) (f₁.app k) (f₂.app k))
    (sD : ∀ k, IsHomotopyPullback (d₁.app k) (d₂.app k) (g₁.app k) (g₂.app k)) :
    IsHomotopyPullback (liftSpace.postcomp e₁ d₁ h₁ i r hz₁) (liftSpace.postcomp e₂ d₂ h₂ i r hz₂)
      (liftSpace.postcomp f₁ g₁ k₁ i r hw₁) (liftSpace.postcomp f₂ g₂ k₂ i r hw₂) := by
  have kan {G : K ⥤ SSet.{u}} (hG : ∀ k, SSet.KanComplex (G.obj k)) (F : K ⥤ SSet.{u}) :
      SSet.KanComplex (coherentNat F G) := coherentNat.kanComplex_of_kanComplex hG
  have := kan hE; have := kan hE₁; have := kan hE₂; have := kan hE₀
  have := kan hD; have := kan hD₁; have := kan hD₂; have := kan hD₀
  have := kanComplex_stdSimplex_zero.{u}
  have sqE (F : K ⥤ SSet.{u}) := coherentNat.isHomotopyPullback_postcomp F hE hE₁ hE₂ hE₀ sE
  have sqD (F : K ⥤ SSet.{u}) := coherentNat.isHomotopyPullback_postcomp F hD hD₁ hD₂ hD₀ sD
  have sq := (sqE S).hoPullback_map (sqD A) (sqD S) (f := coherentNat.postcomp S p)
    (f₁ := coherentNat.postcomp S p₁) (f₂ := coherentNat.postcomp S p₂)
    (f₀ := coherentNat.postcomp S p₀) (g := coherentNat.precomp i D)
    (g₁ := coherentNat.precomp i D₁) (g₂ := coherentNat.precomp i D₂)
    (g₀ := coherentNat.precomp i D₀)
    (by rw [← coherentNat.postcomp_comp, h₁, coherentNat.postcomp_comp])
    (by rw [← coherentNat.postcomp_comp, h₂, coherentNat.postcomp_comp])
    (by rw [← coherentNat.postcomp_comp, k₁, coherentNat.postcomp_comp])
    (by rw [← coherentNat.postcomp_comp, k₂, coherentNat.postcomp_comp])
    (coherentNat.precomp_postcomp i d₁).symm (coherentNat.precomp_postcomp i d₂).symm
    (coherentNat.precomp_postcomp i g₁).symm (coherentNat.precomp_postcomp i g₂).symm
  have := kanComplex_hoPullback (coherentNat.postcomp S p) (coherentNat.precomp i D)
  have := kanComplex_hoPullback (coherentNat.postcomp S p₁) (coherentNat.precomp i D₁)
  have := kanComplex_hoPullback (coherentNat.postcomp S p₂) (coherentNat.precomp i D₂)
  have := kanComplex_hoPullback (coherentNat.postcomp S p₀) (coherentNat.precomp i D₀)
  exact (sqE A).hoPullback_map ((isHomotopyPullback_id_right_iff (𝟙 Δ[0]) (𝟙 Δ[0]) (𝟙 Δ[0])).2
    ⟨Category.id_comp _, isWeakEquivalence_id _⟩) sq (liftData_postcomp e₁ d₁ h₁ i)
    (liftData_postcomp e₂ d₂ h₂ i) (liftData_postcomp f₁ g₁ k₁ i) (liftData_postcomp f₂ g₂ k₂ i)
    (const_liftData_postcomp e₁ d₁ h₁ i r hz₁) (const_liftData_postcomp e₂ d₂ h₂ i r hz₂)
    (const_liftData_postcomp f₁ g₁ k₁ i r hw₁) (const_liftData_postcomp f₂ g₂ k₂ i r hw₂)

end Squares

section Point

variable {X Y E D : NUpleSimplicialSpace.{u} 3} {p₀ : X ⟶ Y} {p : E ⟶ D} {e : X ⟶ E} {d : Y ⟶ D}
  (h : p₀ ≫ d = e ≫ p) (hX : ∀ k, SSet.KanComplex (X.obj k)) (hY : ∀ k, SSet.KanComplex (Y.obj k))
  (hE : ∀ k, SSet.KanComplex (E.obj k)) (hD : ∀ k, SSet.KanComplex (D.obj k))

include hX hY in
/-- The lifts along `p₀ : X ⟶ Y` are the homotopy fibre product of those along `X ⟶ *` and along the
identity of `Y` over those along `Y ⟶ *`. -/
theorem isHomotopyPullback_liftSpace_point {S A B : NUpleSimplicialSpace.{u} 3} (i : S ⟶ A)
    (r : A ⟶ B) {z : (coherentNat B X) _⦋0⦌} {y : (coherentNat B Y) _⦋0⦌}
    (hz : (coherentNat.postcomp B (𝟙 X)).app _ z = z)
    (hz' : (coherentNat.postcomp B (𝟙 Y)).app _ y = y)
    (hy : (coherentNat.postcomp B p₀).app _ z = y) :
    IsHomotopyPullback
      (liftSpace.postcomp (p := p₀) (p' := toPointUple X) (𝟙 X) (toPointUple Y)
        (hom_pointUple_ext _ _) i r hz)
      (liftSpace.postcomp (p := p₀) (p' := 𝟙 Y) p₀ (𝟙 Y) rfl i r hy)
      (liftSpace.postcomp (p := toPointUple X) (p' := toPointUple Y) p₀ (𝟙 pointUple)
        (hom_pointUple_ext _ _) i r hy)
      (liftSpace.postcomp (p := 𝟙 Y) (p' := toPointUple Y) (𝟙 Y) (toPointUple Y)
        (hom_pointUple_ext _ _) i r hz') := by
  have hP (k) : SSet.KanComplex (pointUple.{u}.obj k) := kanComplex_stdSimplex_zero
  refine isHomotopyPullback_liftSpace_postcomp _ _ _ _ i r _ _ _ _ hX hY hX hP hY hY hY hP
    (fun k => ?_) fun k => ?_
  · exact (isHomotopyPullback_id_right_iff _ _ _).2 ⟨Category.id_comp _, isWeakEquivalence_id _⟩
  · exact (isHomotopyPullback_flip_iff _ _ _ _).1 ((isHomotopyPullback_id_right_iff _ _ _).2
      ⟨Category.id_comp _, isWeakEquivalence_id _⟩)

include hX hY hE hD in
/-- If the lifts along `X ⟶ *` and `Y ⟶ *` do not change under the maps to `E` and `D`, then the
lifts along `p₀ : X ⟶ Y` do not change, either. -/
theorem isWeakEquivalence_liftSpace_postcomp_of_point {S A B : NUpleSimplicialSpace.{u} 3}
    (i : S ⟶ A) (r : A ⟶ B) {z : (coherentNat B X) _⦋0⦌} {z' : (coherentNat B E) _⦋0⦌}
    (hz : (coherentNat.postcomp B e).app _ z = z')
    (he : IsWeakEquivalence (liftSpace.postcomp (p := toPointUple X) (p' := toPointUple E) e
      (𝟙 pointUple) (hom_pointUple_ext _ _) i r hz))
    {y : (coherentNat B Y) _⦋0⦌} {y' : (coherentNat B D) _⦋0⦌}
    (hy : (coherentNat.postcomp B p₀).app _ z = y) (hy' : (coherentNat.postcomp B d).app _ y = y')
    (hd : IsWeakEquivalence (liftSpace.postcomp (p := toPointUple Y) (p' := toPointUple D) d
      (𝟙 pointUple) (hom_pointUple_ext _ _) i r hy')) :
    IsWeakEquivalence (liftSpace.postcomp e d h i r hz) := by
  have hz' : (coherentNat.postcomp B p).app _ z' = y' := by
    rw [← hz, ← NatTrans.comp_app_apply, ← coherentNat.postcomp_comp, ← h,
      coherentNat.postcomp_comp, NatTrans.comp_app_apply, hy, hy']
  have hid {G : NUpleSimplicialSpace.{u} 3} (v : (coherentNat B G) _⦋0⦌) :
      (coherentNat.postcomp B (𝟙 G)).app _ v = v := by
    rw [coherentNat.postcomp_id]
    rfl
  have sq := isHomotopyPullback_liftSpace_point (p₀ := p₀) hX hY i r (hid z) (hid y) hy
  have sq' := isHomotopyPullback_liftSpace_point (p₀ := p) hE hD i r (hid z') (hid y') hz'
  refine sq.isWeakEquivalence_of_map sq' he (isWeakEquivalence_liftSpace_of_isHomotopyPullback
    (p := 𝟙 Y) (p' := 𝟙 D) (e := d) (d := d) ((Category.id_comp d).trans (Category.comp_id d).symm)
    hY hY hD hD (fun k => ?_) i r hy') hd ?_ ?_ ?_ ?_
  · exact (isHomotopyPullback_flip_iff _ _ _ _).1 ((isHomotopyPullback_id_right_iff _ _ _).2
      ⟨Category.id_comp _, isWeakEquivalence_id _⟩)
  · exact liftSpace.postcomp_square _ _ _ _ i r _ _ _ _
      ((Category.id_comp e).trans (Category.comp_id e).symm) (hom_pointUple_ext _ _)
  · exact liftSpace.postcomp_square _ _ _ _ i r _ _ _ _ h
      ((Category.id_comp d).trans (Category.comp_id d).symm)
  · exact liftSpace.postcomp_square _ _ _ _ i r _ _ _ _ h (hom_pointUple_ext _ _)
  · exact liftSpace.postcomp_square _ _ _ _ i r _ _ _ _
      ((Category.id_comp d).trans (Category.comp_id d).symm) (hom_pointUple_ext _ _)

include hX hY hE hD in
/-- **2-endomorphisms over a target.**  If the 2-endomorphisms of the objects of `X` and of `Y` over
the point do not change under the maps to `E` and `D`, then those of the objects of `X` over `Y` do
not change, either. -/
theorem isWeakEquivalence_postcomp_of_point
    (he : ∀ x k, IsWeakEquivalence (((twoEndomorphismFamilies.postcomp (p := toPointUple X)
      (p' := toPointUple E) e (𝟙 pointUple) (hom_pointUple_ext _ _)).app x).app k))
    (hd : ∀ y k, IsWeakEquivalence (((twoEndomorphismFamilies.postcomp (p := toPointUple Y)
      (p' := toPointUple D) d (𝟙 pointUple) (hom_pointUple_ext _ _)).app y).app k)) (x k) :
    IsWeakEquivalence (((twoEndomorphismFamilies.postcomp e d h).app x).app k) :=
  isWeakEquivalence_liftSpace_postcomp_of_point h hX hY hE hD _ _
    (postcomp_familyCells e (x, k)) (he x k) (postcomp_familyCells p₀ (x, k))
    (postcomp_familyCells d ((mapFamilies p₀).obj (x, k)))
    (hd ((CategoryOfElements.map (p₀.app (op (zeroIndex 3)))).obj x) k)

end Point

end Supplements

end
