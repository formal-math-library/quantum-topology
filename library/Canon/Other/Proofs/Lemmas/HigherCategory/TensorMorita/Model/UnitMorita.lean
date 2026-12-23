import Canon.Other.Proofs.Lemmas.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Flip
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitData

/-!
# The canonical diagram of a Morita diagram is one of the Morita 3-category

Copowers exhibit every coded category as the Deligne product of vector spaces with it, and the
code of vector spaces is generated freely by its unit.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P]

/-- A copower exhibits a category as the Deligne product of vector spaces with it. -/
theorem UnitVect.Copower.isDeligneProduct {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]
    (c : UnitVect.Copower k C) : IsDeligneProduct k c.act := by
  have : (c.act.obj (𝟙_ (UnitVect.code k).Obj)).IsEquivalence :=
    Functor.isEquivalence_of_iso (NatIso.ofComponents (fun X ↦ (c.unitIso X).symm)
      fun {X Y} g ↦ by
        change g ≫ (c.unitIso Y).inv = (c.unitIso X).inv ≫ (c.act.obj _).map g
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← c.unitIso_naturality g]
        simp [bimap] : 𝟭 C ≅ c.act.obj (𝟙_ (UnitVect.code k).Obj))
  refine isDeligneProduct_of_generator c.act ⟨c.rightExactLinear_left, c.rightExactLinear_right⟩
    (𝟙_ (UnitVect.code k).Obj) UnitVect.exists_sum_unit fun r ↦ ?_
  obtain ⟨a, ha⟩ := UnitVect.bijective_smul_id.2 r
  exact ⟨a, ha.symm⟩

namespace LevelData

/-- The unit of the canonical diagram of any collage generates freely. -/
theorem isUnitCollage_ofCollage (B : Collage k P) : (ofCollage B).IsUnitCollage := by
  intro S hS i j h
  have key : ∀ (b : Bool) (hb : b = false),
      Function.Bijective (fun c : k ↦ c • 𝟙 ((UnitVect.colourOne B hb).cell i j h)) ∧
        ∀ X : (UnitVect.colourCollage B b).Cell i j h, ∃ (r : ℕ)
          (ι : Fin r → ((UnitVect.colourOne B hb).cell i j h ⟶ X))
          (π : Fin r → (X ⟶ (UnitVect.colourOne B hb).cell i j h)),
            ∑ s, π s ≫ ι s = 𝟙 X := by
    rintro b rfl
    refine ⟨UnitVect.bijective_smul_id, fun X ↦ ?_⟩
    obtain ⟨n, f, g, e⟩ := UnitVect.exists_sum_unit X
    exact ⟨n, g, f, e⟩
  exact key (S 0) (hS 0)

/-- The canonical diagram of a Morita diagram is one of the Morita 3-category. -/
theorem isMoritaLevel_ofCollage {B : Collage k P} (hB : B.IsMoritaDiagram) :
    (ofCollage B).IsMoritaLevel where
  isMoritaDiagram S := by
    change (UnitVect.colourCollage B (S 0)).IsMoritaDiagram
    cases S 0
    · exact UnitVect.isMoritaDiagram_trivialCollage
    · exact hB
  isDeligneProduct {T U W} s i j h := by
    change IsDeligneProduct k
      ((UnitVect.colourProd B (UnitVect.ColourSplit.ofSum (s 0))).functor i j h)
    generalize UnitVect.ColourSplit.ofSum (s 0) = p
    revert p
    generalize T 0 = t, U 0 = u, W 0 = v
    intro p
    cases p
    · exact UnitVect.Copower.isDeligneProduct _
    · exact (UnitVect.Copower.isDeligneProduct _).flip
  isUnitCollage := isUnitCollage_ofCollage B

variable (k P) in
/-- The canonical diagram over no point is one of the Morita 3-category. -/
theorem isMoritaLevel_empty : (empty k P).IsMoritaLevel :=
  (isMoritaLevel_ofCollage UnitVect.isMoritaDiagram_trivialCollage).pullback _ _

end LevelData

end Canon

end
