import Canon.Lemmas.SatakeTheory.Existence.Strata.LabelLoci
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointElements

/-!
# Morphisms that keep labelled points

A morphism of prestacks keeps a labelled point of the curve when that of the image of each point is
that of the point.

## Main definitions and results

* `SatakeTheory.KeepsLabel`: morphisms that keep a label.
* `SatakeTheory.KeepsLabel.comp`: composites.
* `SatakeTheory.KeepsLabel.of_extension`: morphisms along one that reaches every point.
* `SatakeTheory.PointLabels.elements`, `SatakeTheory.KeepsLabel.elements`: points with elements.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open LanglandsTheory.BunPicard (ReachesPoints)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A point over an equal algebra. -/
theorem testHom_eqToHom_comp_heq {A B : CommAlgCat.{u} k} (e : A = B) (f : testScheme A ⟶ X) :
    testHom (eqToHom e) ≫ f ≍ f := by
  subst e
  rw [eqToHom_refl, PuncturedDiscData.testHom_id, Category.id_comp]

variable {P Q S : ClassicalPrestack k} {ι κ μ : Type*} {x : PointLabels X P ι}
  {y : PointLabels X Q κ} {z : PointLabels X S μ} {i : ι} {j : κ} {l : μ}

/-- Labels of the image of a point along a map of algebras. -/
theorem PointLabels.point_heq_map (x : PointLabels X P ι) (i : ι) {b c : P.obj}
    {R : CommAlgCat.{u} k} {f : P.p.obj b ⟶ R} {φ : b ⟶ c} (h : P.p.IsHomLift f φ) :
    testHom f ≫ x.point i b ≍ x.point i c := by
  obtain rfl := IsHomLift.codomain_eq P.p f φ
  rw [IsHomLift.eq_of_isHomLift P.p f φ, x.map_point]

/-- Labels of points with a morphism over an identity of algebras. -/
theorem PointLabels.point_heq (x : PointLabels X P ι) (i : ι) {R : CommAlgCat.{u} k} {b c : P.obj}
    {φ : b ⟶ c} (h : P.p.IsHomLift (𝟙 R) φ) : x.point i b ≍ x.point i c := by
  obtain rfl := IsHomLift.domain_eq P.p (𝟙 R) φ
  have := x.point_heq_map i h
  rwa [PuncturedDiscData.testHom_id, Category.id_comp] at this

/-- The labels of points with elements. -/
def PointLabels.elements (x : PointLabels X P ι) (G : P.obj ⥤ Type u) :
    PointLabels X (ClassicalPrestack.elementsPrestack P G) ι where
  point i b := x.point i b.1
  map_point i _ _ φ := x.map_point i φ.1

variable (x y i j) in
/-- The image of a point has the label of the point. -/
def KeepsLabel (T : P.toBasedCategory ⥤ᵇ Q.toBasedCategory) : Prop :=
  ∀ b, y.point j (T.obj b) ≍ x.point i b

namespace KeepsLabel

variable {T : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} (h : KeepsLabel x y i j T)

include h

/-- Composites. -/
theorem comp {T' : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} (h' : KeepsLabel y z j l T') :
    KeepsLabel x z i l (T.comp T') := fun b => (h' (T.obj b)).trans (h b)

/-- **A morphism along one that reaches every point** keeps the labels that the other two keep. -/
theorem of_extension (hT : ReachesPoints T) {E : P.toBasedCategory ⥤ᵇ S.toBasedCategory}
    (hE : KeepsLabel x z i l E) {G : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} (α : T.comp G ⟶ E) :
    KeepsLabel y z j l G := fun c => by
  obtain ⟨b, φ, hφ⟩ := hT c
  have h₁ := z.point_heq l ((G.isHomLift_iff _ φ).2 hφ)
  have h₂ := z.point_heq l (α.isHomLift (a := b) rfl)
  exact h₁.symm.trans (h₂.trans ((hE b).trans ((h b).symm.trans (y.point_heq j hφ))))

/-- A morphism on points with elements keeps the labels of the points. -/
theorem elements {G : P.obj ⥤ Type u} {K : Q.obj ⥤ Type u} (θ : G ⟶ T.toFunctor ⋙ K) :
    KeepsLabel (x.elements G) (y.elements K) i j (elementsTransport T θ) := fun b => h b.1

end KeepsLabel

end SatakeTheory

end
