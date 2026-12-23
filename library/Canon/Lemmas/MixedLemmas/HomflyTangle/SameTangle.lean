/-
Classes of framed tangles that differ by their framings.
-/
import Canon.Lemmas.Center.Mate
import Canon.Lemmas.Tangle.ProductCongruence
import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# Framed tangles that differ by their framings

Two classes of framed tangles have the same underlying tangle when they have members whose
underlying tangles are isotopic with free ends.  This relation is kept by the composition and by
the tensor product, and a twist has the same underlying tangle as the identity.

## Main definitions

* `MixedLemmas.SameTangle`: the relation.

## Main results

* `MixedLemmas.SameTangle.comp`, `MixedLemmas.SameTangle.tensor`: it is a congruence.
* `MixedLemmas.sameTangle_twist`: an upward strand with a full turn is an upward strand.
-/

open CategoryTheory MonoidalCategory TangleB

namespace MixedLemmas

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- Products of isotopic tangles have the same numbers of components. -/
theorem components_eq_of_isProduct {S₁ S₁' : TangleB a₁ c₁} {S₂ S₂' : TangleB a₂ c₂}
    {T : TangleB a c} {T' : TangleB a' c'} (h : IsProduct S₁ S₂ T) (h' : IsProduct S₁' S₂' T')
    (i₁ : S₁.FreeEndIsotopic S₁') (i₂ : S₂.FreeEndIsotopic S₂') : a = a' ∧ c = c' := by
  obtain ⟨R₁, R₂, R, j₁, j₂, -, hR, hv₁, hv₂⟩ := h.exists_hasVerticalEnds
  obtain ⟨R₁', R₂', R', j₁', j₂', -, hR', hv₁', hv₂'⟩ := h'.exists_hasVerticalEnds
  obtain ⟨Q, -, hw, hh, hoc⟩ := hR.exists_freeEndIsotopic hR' hv₁ hv₁' hv₂ hv₂'
    (j₁.isotopic.freeEndIsotopic.symm.trans (i₁.trans j₁'.isotopic.freeEndIsotopic))
    (j₂.isotopic.freeEndIsotopic.symm.trans (i₂.trans j₂'.isotopic.freeEndIsotopic))
  exact eq_and_eq_of_carrier_eq hw hh (by
    rw [← Q.image_fst_orientedCarrier, ← R'.image_fst_orientedCarrier, hoc])

/-- The classes `f` and `g` of framed tangles have members whose underlying tangles are isotopic
with free ends. -/
def SameTangle {v w : FT} (f g : v ⟶ w) : Prop :=
  ∃ (a c : ℕ) (T T' : FramedTangleB a c), FT.IsMember f T ∧ FT.IsMember g T' ∧
    T.toTangleB.FreeEndIsotopic T'.toTangleB

namespace SameTangle

/-- A class has the same underlying tangle as itself. -/
theorem refl {v w : FT} (f : v ⟶ w) : SameTangle f f := by
  obtain ⟨a, c, T, hT⟩ := FramedHom.exists_isClassOf f
  exact ⟨a, c, T, T, hT, hT, (FramedTangleB.freeEndIsotopic_equivalence.refl T).toTangleB⟩

/-- Composites of classes with the same underlying tangles have the same underlying tangle. -/
theorem comp {u v w : FT} {f f' : u ⟶ v} {g g' : v ⟶ w} (hf : SameTangle f f')
    (hg : SameTangle g g') : SameTangle (f ≫ g) (f' ≫ g') := by
  obtain ⟨a₁, c₁, S, S', hS, hS', iS⟩ := hf
  obtain ⟨a₂, c₂, T, T', hT, hT', iT⟩ := hg
  obtain ⟨_, _, _, _, a, c, S₀, T₀, U, hS₀, hT₀, hU, hP⟩ := FramedHom.isComp_comp f g
  obtain ⟨_, _, _, _, a', c', S₀', T₀', U', hS₀', hT₀', hU', hP'⟩ := FramedHom.isComp_comp f' g'
  obtain ⟨rfl, rfl⟩ := hS₀.components hS
  obtain ⟨rfl, rfl⟩ := hT₀.components hT
  obtain ⟨rfl, rfl⟩ := hS₀'.components hS'
  obtain ⟨rfl, rfl⟩ := hT₀'.components hT'
  have kS := (hS₀.freeEndIsotopic hS).toTangleB.trans
    (iS.trans (hS'.freeEndIsotopic hS₀').toTangleB)
  have kT := (hT₀.freeEndIsotopic hT).toTangleB.trans
    (iT.trans (hT'.freeEndIsotopic hT₀').toTangleB)
  obtain ⟨rfl, rfl⟩ := components_eq_of_isProduct hP.1 hP'.1 kT kS
  exact ⟨_, _, U, U', hU, hU', hP.1.freeEndIsotopic_congr hP'.1 kT kS⟩

/-- Tensor products of classes with the same underlying tangles have the same underlying
tangle. -/
theorem tensor {u v w z : FT} {f f' : u ⟶ v} {g g' : w ⟶ z} (hf : SameTangle f f')
    (hg : SameTangle g g') : SameTangle (f ⊗ₘ g) (f' ⊗ₘ g') := by
  obtain ⟨a₁, c₁, S, S', hS, hS', iS⟩ := hf
  obtain ⟨a₂, c₂, T, T', hT, hT', iT⟩ := hg
  -- members of height one can be placed side by side
  obtain ⟨S₁, jS, -, hS₁, -⟩ := S.exists_isotopic_height_eq_one
  obtain ⟨S₁', jS', -, hS₁', -⟩ := S'.exists_isotopic_height_eq_one
  obtain ⟨T₁, jT, -, hT₁, -⟩ := T.exists_isotopic_height_eq_one
  obtain ⟨T₁', jT', -, hT₁', -⟩ := T'.exists_isotopic_height_eq_one
  have key {u v w z : List Bool} {f : FramedHom u v} {g : FramedHom w z} {a₁ c₁ a₂ c₂ : ℕ}
      {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} (hS : f.IsClassOf S)
      (hT : g.IsClassOf T) (h : S.height = T.height) :
      (FramedHom.tensor f g).IsClassOf (S.tensor T h) := by
    obtain ⟨hS, rfl⟩ := hS
    obtain ⟨hT, rfl⟩ := hT
    have hU := FramedTangleB.isTensor_tensor S T h
    exact ⟨hU.hasEnds hS hT, FramedHom.tensor_mk hS hT hU _⟩
  exact ⟨_, _, _, _,
    key (FramedHom.IsClassOf.of_freeEndIsotopic hS jS.freeEndIsotopic)
      (FramedHom.IsClassOf.of_freeEndIsotopic hT jT.freeEndIsotopic) (hS₁.trans hT₁.symm),
    key (FramedHom.IsClassOf.of_freeEndIsotopic hS' jS'.freeEndIsotopic)
      (FramedHom.IsClassOf.of_freeEndIsotopic hT' jT'.freeEndIsotopic) (hS₁'.trans hT₁'.symm),
    (FramedTangleB.isTensor_tensor _ _ _).1.freeEndIsotopic
      (FramedTangleB.isTensor_tensor _ _ _).1
      (jS.freeEndIsotopic.toTangleB.symm.trans (iS.trans jS'.freeEndIsotopic.toTangleB))
      (jT.freeEndIsotopic.toTangleB.symm.trans (iT.trans jT'.freeEndIsotopic.toTangleB))⟩

/-- Classes with the same underlying tangle have it also beside other strands. -/
theorem whisker {v w : FT} {f f' : v ⟶ w} (hf : SameTangle f f') (u z : FT) :
    SameTangle (u ◁ f ▷ z) (u ◁ f' ▷ z) := by
  rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, ← tensorHom_id]
  exact (refl _).tensor (hf.tensor (refl _))

end SameTangle

/-- A full turn of a strand and the straight strand have the same underlying tangle. -/
theorem sameTangle_twist (s : Bool) :
    SameTangle (FT.twist.hom.app (FT.of [s])) (𝟙 (FT.of [s])) := by
  have h : SameTangle (FT.strandTwist true) (𝟙 (FT.of [true])) :=
    ⟨1, 0, FramedTangleB.fullTwist, FramedTangleB.strands [true], FramedHom.isClassOf_mk _ _,
      FramedHom.isClassOf_mk _ _, TangleB.freeEndIsotopic_equivalence.refl _⟩
  rw [FT.twist_hom_app, FT.twistHom_singleton]
  cases s with
  | true => exact h
  | false =>
    let _ : ExactPairing (FT.of [true]) (FT.of [false]) := FT.strandPairing true
    have e := CenterInduction.rightMate_id (FT.of [true]) (FT.of [false])
    rw [← e]
    refine (congrArg (SameTangle · _) (FT.rightMate_strandTwist true)).mp ?_
    unfold Pivotal.rightMate
    exact (SameTangle.refl _).comp ((SameTangle.refl _).comp ((h.whisker _ _).comp
      (SameTangle.refl _)))

/-- A full turn of an upward strand beside other strands has the same underlying tangle as straight
strands. -/
theorem sameTangle_whiskerLeft_twist (p : FT) :
    SameTangle (p ◁ FT.twist.hom.app (FT.of [false])) (𝟙 (p ⊗ FT.of [false])) := by
  rw [← MonoidalCategory.whiskerLeft_id, ← id_tensorHom, ← id_tensorHom]
  exact (SameTangle.refl _).tensor (sameTangle_twist false)

end MixedLemmas
