import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.CrystalActions

/-!
# Universal actions of crystals

Actions of a crystal on a module that are determined by their values on sheaves stay so when the
pair of the crystal and the module, and the modules to which it acts, are replaced by isomorphic
ones.

## Main results

* `SatakeTheory.MainEquivalence.CrystalPair.exists_iso`: pairs of a crystal and a module are
  isomorphic.
* `SatakeTheory.MainEquivalence.CrystalFunctor.bijective_value_of_iso`: universal actions.
-/

universe u

open CategoryTheory MonoidalCategory SSet DerivedGeometry InfinityCat LanglandsStatement
  AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (pullbackColourMap)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {𝒴 : Type*} [Category* 𝒴] {P₀ : 𝒴 ⥤ PlainOperator.{u + 1}} {E₀ : SSet.{u + 1}}
  {p₀ : E₀ ⟶ nerve FactorisationOperad.{u + 1}} {g₀ : tupleFamily X ⟶ E₀}
  {hg₀ : g₀ ≫ p₀ = tupleFamily.proj X} {c₀ : 𝒴 ⥤ hoFunctor.obj E₀}
  (hI : IsColouring (indexFunctor p₀) P₀ c₀) {n s : ℕ}
  {A : ColoursQCoh hm (tuplesDeRham X (Labels.{u} n))} {v : 𝒴} (x x' : CrystalPair P₀ hg₀ c₀ A s v)

include hI in
/-- **Pairs of a crystal and a module** are isomorphic. -/
theorem CrystalPair.exists_iso : ∃ r : x.object ≅ x'.object,
    P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator)) r.hom ∧
      c₀.map r.hom ≫ x'.colour = x.colour ≫ (mapHo g₀).map ((tupleCrystal X n hm).map (𝟙 A)).1 ∧
        r.hom ≫ x'.module = x.module := by
  have h₁ : (mapHo g₀).map ((tupleCrystal X n hm).map (𝟙 A)).1 = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id]
    exact CategoryTheory.Functor.map_id _ _
  have h₂ (y : CrystalPair P₀ hg₀ c₀ A s v) := (congrArg (y.colour ≫ ·) h₁).trans
    (Category.comp_id _)
  have key (y : CrystalPair P₀ hg₀ c₀ A s v) {r : y.object ⟶ y.object}
      (hr : P₀.IsHomLift (𝟙 (⟨baseColour.{u + 1} n, s⟩ : PlainOperator)) r)
      (hr₁ : c₀.map r ≫ y.colour = y.colour) (hr₂ : r ≫ y.module = y.module) : r = 𝟙 _ := by
    have hy := @IsHomLift.domain_eq _ _ _ _ P₀ _ _ _ _ _ _
      y.isStronglyCocartesian_module.toIsHomLift
    refine (y.existsUnique_mapCrystal hI y (𝟙 A)).unique ⟨hr, ?_, hr₂⟩
      ⟨IsHomLift.id hy, ?_, Category.id_comp _⟩
    · exact hr₁.trans (h₂ y).symm
    · rw [CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (h₂ y).symm
  obtain ⟨r, ⟨hr, hr₁, hr₂⟩, -⟩ := x'.existsUnique_mapCrystal hI x (𝟙 A)
  obtain ⟨t, ⟨ht, ht₁, ht₂⟩, -⟩ := x.existsUnique_mapCrystal hI x' (𝟙 A)
  have hr₁' := hr₁.trans (h₂ x)
  have ht₁' := ht₁.trans (h₂ x')
  refine ⟨⟨r, t, key x (hr.comp_right_id ht) ?_ ?_, key x' (ht.comp_right_id hr) ?_ ?_⟩, hr, hr₁,
    hr₂⟩
  · rw [c₀.map_comp, Category.assoc, ht₁', hr₁']
  · rw [Category.assoc, ht₂, hr₂]
  · rw [c₀.map_comp, Category.assoc, hr₁', ht₁']
  · rw [Category.assoc, hr₂, ht₂]

variable {𝒴₁ : Type*} [Category* 𝒴₁] {P : 𝒴₁ ⥤ HeckeActionOperad.{u + 1}} {E : SSet.{u + 1}}
  {p : E ⟶ nerve FactorisationOperad.{u + 1}} {g : tupleFamily X ⟶ E}
  {hg : g ≫ p = tupleFamily.proj X} {c : 𝒴₁ ⥤ hoFunctor.obj E} {F : 𝒴 ⥤ 𝒴₁}
  {G : PointedSpaces X} {ℰ ℳ : ℕ → Type*} [∀ n, Category* (ℰ n)]
  {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}} [∀ n, Category* (ℳ n)] {I : ∀ n, ℳ n ⥤ sheafColours (G.space n)}
  {T : BundleRead G P Z I} {hc : KeepsLifts P (indexFunctor p) HeckeActionOperad.algebraPart c}
  (K : CrystalOps T hg hm hc) (Φ : CrystalFunctor P₀ hg₀ c₀ P hg c F hm) {x x'}
  {M : ℳ s} {i : F.obj v ≅ (T.module s).obj M}
  (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} s)) i.hom) {l : Fin s → Fin (n + 1)}
  {N N' : 𝒴} {z : N ≅ N'} (hz : P₀.IsHomLift (𝟙 (PlainOperator.moduleObject (n + 1))) z.hom)
  {L L' : ℳ (n + 1)} {j : F.obj N ≅ (T.module (n + 1)).obj L}
  (hj : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
  {j' : F.obj N' ≅ (T.module (n + 1)).obj L'}
  (hj' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j'.hom)

omit [SSet.Quasicategory (DGAlgebra k)] in
/-- Modules with isomorphic objects are isomorphic. -/
theorem BundleRead.exists_moduleIso {m : ℕ} {L L' : ℳ m}
    (i : (T.module m).obj L ≅ (T.module m).obj L')
    (hi : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} m)) i.hom) :
    ∃ κ : L ≅ L', (T.module m).map κ.hom = i.hom := by
  have hi' : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} m)) i.inv :=
    IsHomLift.lift_id_inv P (HeckeActionOperad.moduleObject.{u + 1} m) i
  obtain ⟨κ, hκ, -⟩ := T.existsUnique hi
  obtain ⟨κ', hκ', -⟩ := T.existsUnique hi'
  refine ⟨⟨κ, κ', ?_, ?_⟩, hκ⟩
  · exact (T.existsUnique (T.isHomLift_module (κ ≫ κ'))).unique rfl (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp, hκ, hκ', i.hom_inv_id])
  · exact (T.existsUnique (T.isHomLift_module (κ' ≫ κ))).unique rfl (by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp, hκ, hκ', i.inv_hom_id])

include hI hz in
/-- Universal actions for one pair of a crystal and a module, and for one module. -/
theorem CrystalFunctor.bijective_value_of_iso {O : sheafColours (G.space (n + 1))}
    {e : O ⟶ (G.pullSheaves l).obj ((I s).obj M)}
    (h : Function.Bijective fun f : {f : x'.object ⟶ N' // P₀.IsHomLift (actingCrystal n l) f} =>
      _ ◁ e ≫ Φ.value K x' hi f.2 hj') :
    Function.Bijective fun f : {f : x.object ⟶ N // P₀.IsHomLift (actingCrystal n l) f} =>
      _ ◁ e ≫ Φ.value K x hi f.2 hj := by
  obtain ⟨r, hr, hr₁, hr₂⟩ := x.exists_iso hI x'
  have hr' := IsHomLift.lift_id_inv P₀ (⟨baseColour.{u + 1} n, s⟩ : PlainOperator) r
  have hz' := IsHomLift.lift_id_inv P₀ (PlainOperator.moduleObject (n + 1)) z
  have hj'' := IsHomLift.lift_id_inv P (HeckeActionOperad.moduleObject.{u + 1} (n + 1)) j'
  obtain ⟨κ, hκ⟩ := BundleRead.exists_moduleIso (T := T) (j'.symm ≪≫ F.mapIso z.symm ≪≫ j)
    (hj''.comp_right_id ((Φ.keepsLifts.isHomLift hz').comp_right_id hj))
  let B (f : {f : x'.object ⟶ N' // P₀.IsHomLift (actingCrystal n l) f}) :
      {f : x.object ⟶ N // P₀.IsHomLift (actingCrystal n l) f} :=
    ⟨(r.hom ≫ f.1) ≫ z.inv, (f.2.comp_left_id hr).comp_right_id hz'⟩
  have hB : Function.Bijective B := by
    refine ⟨fun f f' h => Subtype.ext ?_, fun f => ⟨⟨(r.inv ≫ f.1) ≫ z.hom,
      (f.2.comp_left_id hr').comp_right_id hz⟩, Subtype.ext ?_⟩⟩
    · exact (cancel_epi r.hom).1 ((cancel_mono z.inv).1 (congrArg Subtype.val h))
    · simp [B]
  have hκ' : Function.Bijective fun w : (pullbackColourMap hm (G.tuple (n + 1))).obj A ⊗ O ⟶
      (I (n + 1)).obj L' => w ≫ (I (n + 1)).map κ.hom :=
    ⟨fun w w' h => (cancel_mono _).1 h, fun w => ⟨w ≫ (I (n + 1)).map κ.inv, by
      simp [← CategoryTheory.Functor.map_comp]⟩⟩
  refine (Function.Bijective.of_comp_iff _ hB).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mpr (hκ'.comp h)
  have h₁ := Φ.value_mapCrystal K x' hi f.2 hj' hr hr₁ hr₂ (f.2.comp_left_id hr) rfl
  rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp] at h₁
  have h₂ := Φ.value_comp K x hi (f.2.comp_left_id hr) hj' hj (b := z.inv) (κ := κ.hom) (by
    rw [hκ]
    simp) (B f).2 rfl
  exact (congrArg (_ ◁ e ≫ ·) (h₂.trans (congrArg (· ≫ _) h₁))).trans (Category.assoc _ _ _).symm

end SatakeTheory.MainEquivalence

end
