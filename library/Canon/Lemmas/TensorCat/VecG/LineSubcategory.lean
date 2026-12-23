import Canon.Lemmas.TensorCat.VecG.CoendPairing
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The full subcategory of the lines among graded vector spaces

The graded vector spaces of dimension at most one, the lines, form a full subcategory of
`VecG k ω` that contains the unit object and is closed under tensor products and duals: a
braided monoidal category with duals that is not closed under direct sums.  The coend
`∫^L L ⊗ L∨` over the lines, computed in all graded vector spaces, is the coend of graded
vector spaces, with one basis vector for every element of the group; when the group has two
elements or more it is not a line.
-/

universe u

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

section Lines

variable (k : Type u) [CommRing k] {G : Type} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The lines: the graded vector spaces with at most one basis vector. -/
def lines : ObjectProperty (VecG k ω) := fun X => Subsingleton X.ι

instance lines_isMonoidal : (lines k ω).IsMonoidal where
  prop_unit := (inferInstance : Subsingleton PUnit)
  prop_tensor X Y hX hY :=
    haveI : Subsingleton X.ι := hX
    haveI : Subsingleton Y.ι := hY
    (inferInstance : Subsingleton (X.ι × Y.ι))

instance lines_rightRigidCategory : RightRigidCategory (lines k ω).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ X.obj X.objᘁ)
          evaluation' := ObjectProperty.homMk (ε_ X.obj X.objᘁ)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation X.obj X.objᘁ)
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation X.obj X.objᘁ) } }

instance lines_leftRigidCategory : LeftRigidCategory (lines k ω).FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ (ᘁX.obj) X.obj)
          evaluation' := ObjectProperty.homMk (ε_ (ᘁX.obj) X.obj)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation (ᘁX.obj) X.obj)
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation (ᘁX.obj) X.obj) } }

instance lines_rigidCategory : RigidCategory (lines k ω).FullSubcategory where

/-- The line of degree `g`. -/
def line (g : G) : (lines k ω).FullSubcategory :=
  ⟨single k ω g, (inferInstance : Subsingleton PUnit)⟩

end Lines

section Coend

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)
  [Fintype G] [DecidableEq G]

/-- The coend `∫^L L ⊗ L∨` over the lines, computed in graded vector spaces, is the coend of
graded vector spaces: a family of morphisms out of the objects `L ⊗ L∨` is determined by its
members at the lines. -/
theorem isDualCoend_lines :
    IsDualCoend (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (fun L => coendι L.obj) := by
  refine ⟨fun A B f => isDualCoend_coendObj.1 f.hom, fun Z g hg => ?_⟩
  let h₀ : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ Z :=
    ofMat (Matrix.of fun (g' : G) (z : Z.ι) =>
      mat (X := single k (mulAbelianCocycles₃.toCocycle ζ) g' ⊗
          dual (single k (mulAbelianCocycles₃.toCocycle ζ) g'))
        (g (line k (mulAbelianCocycles₃.toCocycle ζ) g')) (PUnit.unit, PUnit.unit) z) (by
      intro g' z hz
      simp only [Matrix.of_apply]
      refine mat_eq_zero (X := single k (mulAbelianCocycles₃.toCocycle ζ) g' ⊗
        dual (single k (mulAbelianCocycles₃.toCocycle ζ) g'))
        (g (line k (mulAbelianCocycles₃.toCocycle ζ) g')) ?_
      intro h'
      apply hz
      rw [← h']
      change (1 : G) = g' * g'⁻¹
      rw [mul_inv_cancel])
  refine ⟨h₀, fun L => ?_, fun h' hh' => ?_⟩
  · apply hom_ext
    rintro ⟨a, b⟩ z
    have hab : b = a := @Subsingleton.elim _ L.property b a
    have hdin := hg (A := line k (mulAbelianCocycles₃.toCocycle ζ) (L.obj.deg a)) (B := L)
      (ObjectProperty.homMk (basisIncl L.obj a))
    rw [mat_coendι_comp]
    exact (mat_eq_of_basisIncl_whiskerRight_comp L.obj a (g L)
      (g (line k (mulAbelianCocycles₃.toCocycle ζ) (L.obj.deg a))) hdin b z).symm
  · apply hom_ext
    intro g' z
    have h1 := congrArg (fun φ : single k (mulAbelianCocycles₃.toCocycle ζ) g' ⊗
        dual (single k (mulAbelianCocycles₃.toCocycle ζ) g') ⟶ Z =>
      mat φ (PUnit.unit, PUnit.unit) z) (hh' (line k (mulAbelianCocycles₃.toCocycle ζ) g'))
    have h2 := mat_coendι_comp ζ h' (single k (mulAbelianCocycles₃.toCocycle ζ) g') PUnit.unit
      PUnit.unit z
    rw [if_pos rfl] at h2
    exact h2.symm.trans h1

omit [Fintype G] [DecidableEq G] in
/-- The tangle of the pairing between two lines is the tangle between the underlying graded
vector spaces. -/
theorem lines_ι_map_coendPairingTangle
    (X Y : (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory) :
    (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι.map (coendPairingTangle X Y) =
      coendPairingTangle X.obj Y.obj :=
  rfl

/-- The pairing of the coend of graded vector spaces is the pairing of the coend over the
lines. -/
theorem isPairingOfCoend_lines :
    IsPairingOfCoend (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι
      (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (fun L => coendι L.obj)
      (coendPairing ζ) := by
  refine ⟨isDualCoend_lines ζ, fun X Y => ?_⟩
  have h := (isPairingOfCoend_coendPairing ζ).2 X.obj Y.obj
  rw [Functor.LaxMonoidal.id_μ, Functor.OplaxMonoidal.id_η, Category.id_comp,
    Category.comp_id] at h
  have hμ : Functor.LaxMonoidal.μ (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι
      (X ⊗ (ᘁX : (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory))
      (Y ⊗ (ᘁY : (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory)) = 𝟙 _ := rfl
  have hη : Functor.OplaxMonoidal.η (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι = 𝟙 _ := rfl
  rw [hμ, hη, Category.id_comp, Category.comp_id, lines_ι_map_coendPairingTangle]
  exact h

/-- A projection of the coend of graded vector spaces to the quotient by the annihilator of
its pairing is one for the coend over the lines, and conversely. -/
theorem isPairingCokernel_lines_iff {f : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {π : coendObj k (mulAbelianCocycles₃.toCocycle ζ) ⟶ f} :
    IsPairingCokernel (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι
        (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) (fun L => coendι L.obj)
        (coendPairing ζ) π ↔
      IsPairingCokernel (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
        (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) coendι (coendPairing ζ) π :=
  ⟨fun h => ⟨isPairingOfCoend_coendPairing ζ, h.2⟩, fun h => ⟨isPairingOfCoend_lines ζ, h.2⟩⟩

end Coend

section Twist

variable {k : Type u} [CommRing k] {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The restriction to the lines of an automorphism of the identity functor of graded vector
spaces. -/
def linesAut (θ : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≅
      𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :
    𝟭 (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory ≅
      𝟭 (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory :=
  NatIso.ofComponents (fun X => (lines k (mulAbelianCocycles₃.toCocycle ζ)).isoMk (θ.app X.obj))
    (fun f => ObjectProperty.hom_ext _ (θ.hom.naturality f.hom))

/-- The restriction of a ribbon structure to the lines is a ribbon structure. -/
theorem isRibbon_linesAut {θ : 𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ≅
      𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ))} (h : IsRibbon θ) :
    IsRibbon (linesAut ζ θ) :=
  ⟨fun X Y => ObjectProperty.hom_ext _ (h.1 X.obj Y.obj),
    fun X => ObjectProperty.hom_ext _ (h.2 X.obj)⟩

/-- The restriction of the identity is the identity. -/
theorem linesAut_refl :
    linesAut ζ (Iso.refl (𝟭 (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) = Iso.refl _ := by
  ext X
  rfl

variable [Fintype G] [DecidableEq G]

/-- The endomorphism `coendTwist ζ` of the coend is compatible with the morphisms `i_L` of the
lines via the restricted twist. -/
theorem coendι_comp_coendTwist_lines
    (L : (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory) :
    coendι L.obj ≫ coendTwist ζ =
      (lines k (mulAbelianCocycles₃.toCocycle ζ)).ι.map ((linesAut ζ (twist ζ)).hom.app L ▷
        (ᘁL : (lines k (mulAbelianCocycles₃.toCocycle ζ)).FullSubcategory)) ≫ coendι L.obj :=
  coendι_comp_coendTwist ζ L.obj

end Twist

section EssImage

variable {k : Type u} [CommRing k] {G : Type} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The unit object is a line. -/
theorem essImage_lines_ι_unit : (lines k ω).ι.essImage (𝟙_ (VecG k ω)) :=
  ⟨𝟙_ _, ⟨Iso.refl _⟩⟩

variable [Fintype G] [DecidableEq G]

/-- When the group has two elements or more, the coend of graded vector spaces is not
isomorphic to a line. -/
theorem not_essImage_lines_ι_coendObj [Nontrivial k] [Nontrivial G] :
    ¬ (lines k ω).ι.essImage (coendObj k ω) := by
  rintro ⟨L, ⟨e'⟩⟩
  have e : L.obj ≅ coendObj k ω := e'
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
  have : Subsingleton L.obj.ι := L.property
  have key : ∀ g g' : G, ∑ a : L.obj.ι, mat e.inv g a * mat e.hom a g' =
      if g = g' then 1 else 0 := fun g g' => by
    rw [← mat_comp_apply, e.inv_hom_id, mat_id, Matrix.one_apply]
  cases isEmpty_or_nonempty L.obj.ι with
  | inl hempty =>
    have h := key g₁ g₁
    rw [Finset.univ_eq_empty, Finset.sum_empty, if_pos rfl] at h
    exact zero_ne_one h
  | inr hne' =>
    obtain ⟨a⟩ := hne'
    have h1 := key g₁ g₁
    have h2 := key g₁ g₂
    have h3 := key g₂ g₂
    rw [Fintype.sum_subsingleton _ a, if_pos rfl] at h1 h3
    rw [Fintype.sum_subsingleton _ a, if_neg hne] at h2
    have hu : IsUnit (mat e.inv g₁ a) := IsUnit.of_mul_eq_one _ h1
    rw [hu.mul_right_eq_zero] at h2
    rw [h2, mul_zero] at h3
    exact zero_ne_one h3

end EssImage

end VecG

end TensorCat
