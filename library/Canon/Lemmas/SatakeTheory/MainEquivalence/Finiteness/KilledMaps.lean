import Canon.Lemmas.SatakeTheory.Tori.Orbit.ThickIdeal

/-!
# Maps that pullbacks kill

Let the values at the units of the right adjoints of monoidal functors generate the unit as a
tensor ideal.  Then the composites of sufficiently many maps that all the functors kill are zero.

See more: Mathew, *The Galois group of a stable homotopy theory*, Proposition 3.27.

## Main definitions and results

* `SatakeTheory.killedComposites`: the composites.
* `SatakeTheory.GeneratesUnit.exists_killedComposites_eq_zero`: they are zero.
-/

universe v₁ v₂ u₁ u₂ w

open CategoryTheory Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped ZeroObject

noncomputable section

namespace SatakeTheory

variable {D : Type u₂} [Category.{v₂} D] {ι : Type w} {C : ι → Type u₁}
  [∀ i, Category.{v₁} (C i)]

/-- The composites of a number of maps that all functors of a family kill. -/
def killedComposites [∀ i, HasZeroMorphisms (C i)] (I : ∀ i, D ⥤ C i) : ℕ → MorphismProperty D
  | 0 => ⊤
  | n + 1 => fun X Z f => ∃ (Y : D) (a : X ⟶ Y) (b : Y ⟶ Z),
      killedComposites I n a ∧ (∀ i, (I i).map b = 0) ∧ a ≫ b = f

section

variable [∀ i, HasZeroMorphisms (C i)] {I : ∀ i, D ⥤ C i}

/-- Composites are composed of shorter ones. -/
theorem killedComposites.exists_comp {m n : ℕ} {X Z : D} {f : X ⟶ Z}
    (hf : killedComposites I (m + n) f) : ∃ (Y : D) (a : X ⟶ Y) (b : Y ⟶ Z),
      killedComposites I m a ∧ killedComposites I n b ∧ a ≫ b = f := by
  induction n generalizing Z with
  | zero => exact ⟨Z, f, 𝟙 Z, hf, trivial, Category.comp_id f⟩
  | succ n ih =>
    obtain ⟨Y, a, b, ha, hb, rfl⟩ := hf
    obtain ⟨W, a', b', ha', hb', rfl⟩ := ih ha
    exact ⟨W, a', b' ≫ b, ha', ⟨Y, b', b, hb', hb, rfl⟩, (Category.assoc _ _ _).symm⟩

/-- Composites may be extended in front. -/
theorem killedComposites.comp_left {n : ℕ} {X Y Z : D} {a : X ⟶ Y} (ha : ∀ i, (I i).map a = 0)
    {b : Y ⟶ Z} (hb : killedComposites I n b) : killedComposites I (n + 1) (a ≫ b) := by
  induction n generalizing Z with
  | zero => exact ⟨X, 𝟙 X, a ≫ b, trivial, fun i => by rw [(I i).map_comp, ha, zero_comp],
      Category.id_comp _⟩
  | succ n ih =>
    obtain ⟨W, c, d, hc, hd, rfl⟩ := hb
    exact ⟨W, a ≫ c, d, ih hc, hd, Category.assoc _ _ _⟩

end

variable [MonoidalCategory D] [∀ i, MonoidalCategory (C i)] [∀ i, Preadditive (C i)]
  [∀ i, MonoidalPreadditive (C i)] {I : ∀ i, D ⥤ C i} [∀ i, (I i).Monoidal]

/-- A functor that kills a map kills its tensor products. -/
theorem map_whiskerRight_eq_zero {i : ι} {X Y : D} {f : X ⟶ Y} (hf : (I i).map f = 0) (Z : D) :
    (I i).map (f ▷ Z) = 0 := by
  rw [Functor.Monoidal.map_whiskerRight, hf, MonoidalPreadditive.zero_whiskerRight, zero_comp,
    comp_zero]

/-- Tensor products with an object keep composites of killed maps. -/
theorem killedComposites.whiskerRight {n : ℕ} {X Y : D} {f : X ⟶ Y} (hf : killedComposites I n f)
    (Z : D) : killedComposites I n (f ▷ Z) := by
  induction n generalizing Y with
  | zero => trivial
  | succ n ih =>
    obtain ⟨Y, a, b, ha, hb, rfl⟩ := hf
    exact ⟨Y ⊗ Z, a ▷ Z, b ▷ Z, ih ha, fun i => map_whiskerRight_eq_zero (hb i) Z,
      (comp_whiskerRight _ _ _).symm⟩

variable {S : ∀ i, C i ⥤ D} (adj : ∀ i, I i ⊣ S i) [Preadditive D]
  [∀ i, (I i).PreservesZeroMorphisms]

include adj in
/-- The tensor product of a killed map with a value of the right adjoint is zero. -/
theorem whiskerRight_eq_zero {i : ι} {X Y : D} {f : X ⟶ Y} (hf : (I i).map f = 0) (N : C i)
    (hproj : IsIso ((adj i).projectionMap Y N)) : f ▷ (S i).obj N = 0 := by
  rw [← cancel_mono ((adj i).projectionMap Y N), zero_comp]
  apply ((adj i).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_symm_comp_projectionMap, map_whiskerRight_eq_zero hf, zero_comp,
    Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]

variable [HasShift D ℤ] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [MonoidalPreadditive D] [∀ X : D, (tensorLeft X).CommShift ℤ]
  [∀ X : D, (tensorLeft X).IsTriangulated]

include adj in
/-- **Composites of sufficiently many killed maps are zero** if the values of the right adjoints at
the units generate the unit. -/
theorem GeneratesUnit.exists_killedComposites_eq_zero
    (h : GeneratesUnit fun i => (S i).obj (𝟙_ (C i)))
    (hproj : ∀ i M B, IsIso ((adj i).projectionMap M B)) :
    ∃ n, ∀ {X Y : D} (f : X ⟶ Y), killedComposites I n f → f = 0 := by
  let Q : ObjectProperty D := fun Z => ∃ n, ∀ {X Y : D} (f : X ⟶ Y),
    killedComposites I n f → f ▷ Z = 0
  have hretract {Z Z' : D} (r : Retract Z' Z) : Q Z → Q Z' := fun ⟨n, hn⟩ =>
    ⟨n, fun {X Y} f hf => by
      rw [← Category.comp_id (f ▷ Z'), ← MonoidalCategory.whiskerLeft_id, ← r.retract,
        MonoidalCategory.whiskerLeft_comp, ← whisker_exchange_assoc, hn f hf, zero_comp, comp_zero]⟩
  have hQ₀ : Q.IsStableUnderRetracts := ⟨hretract⟩
  have htensor (W : D) {Z : D} : Q Z → Q (W ⊗ Z) := fun ⟨n, hn⟩ => ⟨n, fun {X Y} f hf => by
    rw [whiskerRight_tensor, hn _ (hf.whiskerRight W), zero_comp, comp_zero]⟩
  have hshift (m : ℤ) {Z : D} : Q Z → Q (Z⟦m⟧) := fun ⟨n, hn⟩ =>
    Q.prop_of_iso (((tensorLeft Z).commShiftIso m).app (𝟙_ D) ≪≫
      (shiftFunctor D m).mapIso (ρ_ Z)) ⟨n, fun {X Y} f hf => by
        show f ▷ (Z ⊗ _) = 0
        rw [whiskerRight_tensor, hn f hf, MonoidalPreadditive.zero_whiskerRight, zero_comp,
          comp_zero]⟩
  have hQ : IsThickIdeal Q :=
    { isTriangulated :=
        { exists_zero := ⟨0, isZero_zero D, 0, fun {X Y} f _ =>
            ((tensorLeft X).map_isZero (isZero_zero D)).eq_of_src _ _⟩
          isStableUnderShiftBy := fun m => ⟨fun Z hZ => hshift m hZ⟩
          ext₂' := fun T hT ⟨m, hm⟩ ⟨n, hn⟩ => ObjectProperty.le_isoClosure _ _ ⟨n + m, ?_⟩ }
      isStableUnderRetracts := hQ₀
      tensor := fun X {Z} hZ => htensor X hZ }
  · obtain ⟨n, hn⟩ := h Q hQ fun i => ⟨1, fun f ⟨_, a, b, _, hb, hf⟩ => by
      rw [← hf, comp_whiskerRight, whiskerRight_eq_zero adj (hb i) _ (hproj i _ _), comp_zero]⟩
    exact ⟨n, fun {X Y} f hf => by
      rw [← cancel_epi (ρ_ X).hom, ← rightUnitor_naturality, hn f hf, zero_comp, comp_zero]⟩
  · intro X Y f hf
    obtain ⟨W, a, b, ha, hb, rfl⟩ := hf.exists_comp
    obtain ⟨g, hg⟩ : ∃ g : X ⊗ T.obj₂ ⟶ W ⊗ T.obj₁, a ▷ T.obj₂ = g ≫ W ◁ T.mor₁ :=
      Triangle.coyoneda_exact₂ _ ((tensorLeft W).map_distinguished T hT) (a ▷ T.obj₂) (by
        show a ▷ T.obj₂ ≫ W ◁ T.mor₂ = 0
        rw [← whisker_exchange, hn a ha, comp_zero])
    rw [comp_whiskerRight, hg, Category.assoc, whisker_exchange, hm b hb, zero_comp, comp_zero]

end SatakeTheory

end
