import Canon.Lemmas.MainEquivalence.Coefficients.TypeBaseChange
import Canon.Lemmas.MainEquivalence.Push.PartArrows
import Canon.MainEquivalence.PushBaseChange

/-!
# Types with a universal push

Let a family of bundles for `M` be pushed along a section of a line, by one contraction of `M` or by
another one.  If the bundles for `P` whose type is the second push have a universal member, this
remains true after each base change of the family.

## Main definitions and results

* `MainEquivalence.TypePush.HasUniversalPush`
* `MainEquivalence.TypePush.HasUniversalPush.baseChange`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  (π : P ⟶ M) [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]
  {V V₀ : BunPoint X M} {c' : Contraction M}

/-- The bundles for `P` whose type is another push of `V` along the same section have a universal
one. -/
def TypePush.HasUniversalPush (t : TypePush c' V V₀) (c₁ : Contraction M) : Prop :=
  ∃ (V₁ : BunPoint X M) (t₁ : TypePush c₁ V V₁) (r : t₁.SectionMap t.sec)
    (E : BundlesOfType X π V₁), IsIso t₁.base ∧ r.base = 𝟙 _ ∧ IsIso E.hom.map ∧
      IsFreeAtlas (BundlesOfType.toAlgebra X π V₁) E

/-- **Universal pushes change base.** -/
theorem TypePush.HasUniversalPush.baseChange {t : TypePush c' V V₀} {c₁ : Contraction M}
    (h : t.HasUniversalPush π c₁) {V' : BunPoint X M} (n : V ⟶ V')
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op V'.algebra))}
    (y : MapOver (X ◁ (algSpec (.of k)).map n.map.op) L t.line) {s : SectionOfLine L}
    (hs : y.hom ≫ t.sec.toFun = s.toFun) : (t.baseChange n y hs).HasUniversalPush π c₁ := by
  obtain ⟨V₁, t₁, r, E, -, hr, hE, hF⟩ := h
  -- the map to the line of the other push
  have hn : X ◁ (algSpec (.of k)).map n.map.op ≫ X ◁ (algSpec (.of k)).map r.base.op =
      X ◁ (algSpec (.of k)).map n.map.op := by
    rw [hr]
    exact (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _)).trans (Category.comp_id _)
  have hs₁ : (r.line.lift y _ hn).hom ≫ t₁.sec.toFun = s.toFun := by
    rw [← r.comp_toFun, MapOver.lift_hom_fst_assoc, hs]
  -- the other push of the base change, and the universal bundle there
  obtain ⟨T, ⟨τ⟩⟩ := SchemeTorsor.exists_cocycleMap (isCocycle_pushCocycle c₁ s V'.torsor)
  obtain ⟨m, -⟩ := τ.existsUnique_mapOver (t₁.baseChange n (r.line.lift y _ hn) hs₁).map
  let V₁' : BunPoint X M := ⟨V'.algebra, T⟩
  let f : V₁ ⟶ V₁' := ⟨t₁.base ≫ n.map, m⟩
  obtain ⟨E', β, hP, hE'⟩ := E.exists_baseChange f
  exact ⟨V₁', ⟨L, s, 𝟙 _, { τ with
      hom_proj := τ.hom_proj.trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_id X _).symm) }⟩,
    ⟨𝟙 _, .idMap L (whiskerLeft_algSpec_id X _), Category.id_comp _⟩, E', inferInstance, rfl,
    hP.isIso_inr_of_isIso, hF.of_baseChange f hE'⟩

end MainEquivalence

end
