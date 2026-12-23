/-
The half-braided objects of twisted graded 2-vector spaces come from a central homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreAveraging
import Canon.Lemmas.TopologicalTheories.Fusion.CentreSplit
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.HomCategory

/-!
# Essential surjectivity of a central homomorphism into `2Vect_G^ω`

Let a central homomorphism into `2Vect_G^ω`, for finite `G` of invertible order, be fully faithful
on 1-morphisms, with separable monads split and direct sums in its source, and let every degree
occur in some image.  Averaging then reaches every half-braided object from one lift by an
adjunction with split counit, so the homomorphism exhibits the Drinfeld centre.

## Main results

* `TwistedCentre.exists_all_degrees`: one image with every degree.
* `TwistedCentre.isDrinfeldCentre_of_degrees`: the criterion.
-/

universe z w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion.TwistedCentre

open HigherFusion HigherFusion.GradedTwoVect

variable {k : Type z} [Field k] {G : Type} [Group G] [Fintype G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω} {Z : Type u} [Bicategory.{w, v} Z]

omit [Group G] [Fintype G] in
/-- A retract keeps the degrees that occur. -/
theorem exists_deg_of_retract {X Y : GradedTwoVect k G} (f : X ⟶ Y) (g : Y ⟶ X)
    (e : 𝟙 X ≅ f ≫ g) (i : X.ι) : ∃ j, Y.deg j = X.deg i := by
  have h₁ : (e.hom ≫ e.inv).mat i i = (1 : k) := by rw [e.hom_inv_id, id_mat, if_pos rfl]
  rw [comp_mat] at h₁
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁.trans_ne one_ne_zero)
  exact ⟨f.tgt p.fst, (deg_eq f p.fst).trans
    (congrArg X.deg ((e.hom.ends (left_ne_zero_of_mul hp)).1.symm))⟩

variable [∀ a b : Z, Preadditive (a ⟶ b)]

omit [Group G] in
/-- One image has every degree when every degree occurs in an image. -/
theorem exists_all_degrees [HasFiniteDirectSums Z] (F : Z ⥤ᵖ GradedTwoVect k G)
    (hdeg : ∀ g : G, ∃ b i, (F.obj b).deg i = g) :
    ∃ b, ∀ g : G, ∃ i, (F.obj b).deg i = g := by
  obtain ⟨Z₀, -⟩ := HasFiniteDirectSums.exists_isZero (B := Z)
  suffices h : ∀ s : Finset G, ∃ b, ∀ g ∈ s, ∃ i, (F.obj b).deg i = g from
    (h Finset.univ).imp fun b hb g => hb g (Finset.mem_univ g)
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨Z₀, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert g s _ ih =>
    obtain ⟨b₁, hb₁⟩ := ih
    obtain ⟨b₂, i₂, hi₂⟩ := hdeg g
    obtain ⟨P⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum b₁ b₂
    have key : ∀ {b : Z} (ι : b ⟶ P.pt) (π : P.pt ⟶ b), (ι ≫ π ≅ 𝟙 b) →
        ∀ i, ∃ j, (F.obj P.pt).deg j = (F.obj b).deg i := fun {b} ι π e i =>
      exists_deg_of_retract (F.map ι) (F.map π)
        ((F.mapId b).symm ≪≫ F.map₂Iso e.symm ≪≫ F.mapComp ι π) i
    refine ⟨P.pt, fun g' hg' => ?_⟩
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · exact (key P.ι₂ P.π₂ P.ιπ₂ i₂).imp fun j hj => hj.trans hi₂
    · obtain ⟨i, hi⟩ := hb₁ g' hg'
      exact (key P.ι₁ P.π₁ P.ιπ₁ i).imp fun j hj => hj.trans hi

variable {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **Every half-braided object is a lift.** -/
theorem exists_equivalence_of_degrees
    (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)) [HasFiniteDirectSums Z]
    (hsplit : SeparableMonadsSplit Z) (hG : (Fintype.card G : k) ≠ 0)
    (hK : ∀ b, (K.lift b b).IsEquivalence) (hdeg : ∀ g : G, ∃ b i, (K.obj b).deg i = g)
    (a : GradedTwoVect k G) (h : TwoHalfBraiding (GradedTwoVect.monoidal ω hω) a) :
    ∃ (b : Z) (f : TwoHalfBraiding.Hom (K.halfBraiding b) h)
      (e : Bicategory.Equivalence (K.obj b) a), e.hom = f.hom := by
  obtain ⟨b₀, hb₀⟩ := exists_all_degrees K.toPseudofunctor hdeg
  choose s hs using fun j : a.ι => hb₀ (a.deg j)
  obtain ⟨l, r, adj, σ, hσ⟩ := exists_adjunction_splitCounit (K.halfBraiding b₀) h hG s id
    (fun j => (hs j).symm) fun j => ⟨1, j, perm_one h j⟩
  exact CentralHomomorphism.exists_equivalence_of_splitCounit K (hK b₀) hsplit
    (fun x y => (isFiniteSemisimple_hom x y).1.toIsIdempotentComplete) (X := ⟨a, h⟩) adj hσ

/-- **The criterion.**  A central homomorphism into `2Vect_G^ω` that is an equivalence on
1-morphisms and reaches every degree exhibits the Drinfeld centre. -/
theorem isDrinfeldCentre_of_degrees
    (K : CentralHomomorphism Br (GradedTwoVect.monoidal ω hω)) [HasFiniteDirectSums Z]
    (hsplit : SeparableMonadsSplit Z) (hG : (Fintype.card G : k) ≠ 0)
    (hK : ∀ b b', (K.lift b b').IsEquivalence) (hdeg : ∀ g : G, ∃ b i, (K.obj b).deg i = g) :
    K.IsDrinfeldCentre :=
  ⟨exists_equivalence_of_degrees K hsplit hG (fun b => hK b b) hdeg, hK⟩

end FarTopology.Fusion.TwistedCentre

end
