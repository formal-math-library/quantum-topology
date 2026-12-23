import Canon.Lemmas.CategoryTheory.Triangulated.AlmostCompact
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairCompact
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.KilledMaps

/-!
# Descent of compactness for bounded coproducts

Let the values at the units of the right adjoints of finitely many monoidal functors generate the
unit as a tensor ideal.  An object whose images are compact for a class of bounded objects is so
itself.

## Main results

* `SatakeTheory.factorsSumsIn_of_pullback`
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Pretriangulated MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory

variable {D : Type u₂} [Category.{v₂} D] {ι : Type} {C : ι → Type u₁}
  [∀ i, Category.{v₁} (C i)] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalPreadditive D]
  [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorLeft X).IsTriangulated]
  [∀ i, MonoidalCategory (C i)] [∀ i, Preadditive (C i)] [∀ i, MonoidalPreadditive (C i)]
  {I : ∀ i, D ⥤ C i} [∀ i, (I i).Monoidal] [∀ i, (I i).Additive] {S : ∀ i, C i ⥤ D}
  (adj : ∀ i, I i ⊣ S i)

include adj in
/-- **The ideal of killed maps**: finitely many pullbacks kill a map to the unit through whose
multiples all maps factor that they kill. -/
theorem exists_killed_map [Finite ι] [HasFiniteBiproducts D]
    (hproj : ∀ i M B, IsIso ((adj i).projectionMap M B)) (B : ObjectProperty D) [B.IsTriangulated]
    [B.IsClosedUnderIsomorphisms] (hB : ∀ i N, B N → B (N ⊗ (S i).obj (𝟙_ _))) :
    ∃ (K : D) (κ : K ⟶ 𝟙_ D), (∀ i, (I i).map κ = 0) ∧ (∀ N, B N → B (N ⊗ K)) ∧
      ∀ {X N : D} (g : X ⟶ N), (∀ i, (I i).map g = 0) →
        ∃ h : X ⟶ N ⊗ K, g = h ≫ N ◁ κ ≫ (ρ_ N).hom := by
  have := Fintype.ofFinite ι
  let e (i) : 𝟙_ D ⟶ (S i).obj (𝟙_ (C i)) := (adj i).homEquiv _ _ (η (I i))
  let P := ⨁ fun i => (S i).obj (𝟙_ (C i))
  obtain ⟨K, κ, δ, hT⟩ := distinguished_cocone_triangle₁ (biproduct.lift e : 𝟙_ D ⟶ P)
  have hκ : κ ≫ biproduct.lift e = 0 := comp_distTriang_mor_zero₁₂ _ hT
  refine ⟨K, κ, fun i => ?_, fun N hN => ?_, fun {X N} g hg => ?_⟩
  · have h : κ ≫ e i = 0 := by rw [← biproduct.lift_π e i, reassoc_of% hκ, zero_comp]
    rw [← cancel_mono (η (I i)), zero_comp]
    apply ((adj i).homEquiv _ _).injective
    have := (adj i).right_adjoint_additive
    rw [Adjunction.homEquiv_naturality_left, h, Adjunction.homEquiv_unit, Functor.map_zero,
      comp_zero]
  · refine B.ext_of_isTriangulatedClosed₁ _ ((tensorLeft N).map_distinguished _ hT)
      (B.prop_of_iso (ρ_ N).symm hN) (B.prop_of_iso
        (leftDistributor N fun i => (S i).obj (𝟙_ (C i))).symm ?_)
    exact B.prop_of_isLimit_fan (biproduct.isLimit _) fun i => hB i N hN
  · obtain ⟨h, hh⟩ : ∃ h : X ⟶ N ⊗ K, g ≫ (ρ_ N).inv = h ≫ N ◁ κ :=
      Triangle.coyoneda_exact₂ _ ((tensorLeft N).map_distinguished _ hT) (g ≫ (ρ_ N).inv) (by
        show (g ≫ (ρ_ N).inv) ≫ N ◁ biproduct.lift e = 0
        rw [← cancel_mono (leftDistributor N fun i => (S i).obj (𝟙_ (C i))).hom, zero_comp]
        refine biproduct.hom_ext _ _ fun i => ?_
        rw [zero_comp, Category.assoc, Category.assoc, leftDistributor_hom_comp_biproduct_π,
          ← MonoidalCategory.whiskerLeft_comp, biproduct.lift_π, rightUnitor_inv_naturality,
          Category.assoc, ← whisker_exchange, whiskerRight_eq_zero adj (hg i) _ (hproj i _ _),
          comp_zero, comp_zero])
    exact ⟨h, by rw [← reassoc_of% hh, Iso.inv_hom_id, Category.comp_id]⟩

variable [HasCoproducts.{w} D] [∀ i, HasCoproducts.{w} (C i)]
  [∀ (K : D) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight K)]

include adj in
/-- **Descent**: an object is compact for a class of objects if its pullbacks are. -/
theorem factorsSumsIn_of_pullback [Finite ι] (h : GeneratesUnit fun i => (S i).obj (𝟙_ (C i)))
    (hproj : ∀ i M B, IsIso ((adj i).projectionMap M B)) (B : ObjectProperty D) [B.IsTriangulated]
    [B.IsClosedUnderIsomorphisms] (hB : ∀ i N, B N → B (N ⊗ (S i).obj (𝟙_ _))) {X : D}
    (hX : ∀ i, factorsSumsIn.{w} (fun N => B ((S i).obj N)) ((I i).obj X)) :
    factorsSumsIn.{w} B X := by
  classical
  have := hasFiniteCoproducts_of_hasCoproducts.{w} D
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := D)
  have := Fintype.ofFinite ι
  obtain ⟨K₁, κ₁, hκ₁, hK₁, hlift⟩ := exists_killed_map adj hproj B hB
  -- Up to finitely many summands a map to a sum is killed.
  have key {K : D} (hK : ∀ N, B N → B (N ⊗ K)) {J : Type w} (Y : J → D) (hY : B (∐ Y))
      (g : X ⟶ (∐ Y) ⊗ K) : ∃ s : Finset J, ∀ t, s ⊆ t → ∀ i,
        (I i).map (g ≫ (𝟙 _ - sigmaRestrict Y t) ▷ K) = 0 := by
    have hi (i) : ∃ s : Finset J,
        (I i).map g ≫ (I i).map (sigmaRestrict Y s ▷ K) = (I i).map g := by
      have := (adj i).leftAdjoint_preservesColimits
      let F := tensorRight K ⋙ I i
      have : F.Additive := inferInstance
      have : PreservesColimitsOfShape (Discrete J) F := inferInstance
      let N := (∐ Y) ⊗ K
      let e : N ⊗ (S i).obj (𝟙_ _) ≅ (S i).obj ((I i).obj N) :=
        have := hproj i N (𝟙_ _)
        asIso ((adj i).projectionMap N (𝟙_ _)) ≪≫ (S i).mapIso (ρ_ _)
      obtain ⟨s, hs⟩ := hX i (fun j => F.obj (Y j)) (B.prop_of_iso
        (e ≪≫ (S i).mapIso (asIso (sigmaComparison F Y)).symm) (hB i N (hK _ hY)))
        ((I i).map g ≫ inv (sigmaComparison F Y))
      refine ⟨s, ?_⟩
      have h := map_sigmaRestrict F Y s
      rw [← IsIso.inv_comp_eq] at h
      show (I i).map g ≫ F.map (sigmaRestrict Y s) = _
      rw [← h, ← Category.assoc, ← Category.assoc, hs, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    choose s hs using hi
    refine ⟨Finset.univ.biUnion s, fun t ht i => ?_⟩
    have hst := sigmaRestrict_comp Y ((Finset.subset_biUnion_of_mem s (Finset.mem_univ i)).trans ht)
    have h : (I i).map g ≫ (I i).map (sigmaRestrict Y t ▷ K) = (I i).map g := by
      rw [← hs i, Category.assoc, ← Functor.map_comp, ← comp_whiskerRight, hst]
    have h' : (𝟙 _ - sigmaRestrict Y t) ▷ K = 𝟙 _ - sigmaRestrict Y t ▷ K :=
      ((tensorRight K).map_sub).trans (congrArg (· - _) ((tensorRight K).map_id _))
    rw [h', Preadditive.comp_sub, Category.comp_id, Functor.map_sub, Functor.map_comp, h, sub_self]
  have step (n : ℕ) : ∃ (K : D) (κ : K ⟶ 𝟙_ D), killedComposites I n κ ∧ (∀ N, B N → B (N ⊗ K)) ∧
      ∀ {J : Type w} (Y : J → D), B (∐ Y) → ∀ f : X ⟶ ∐ Y, ∃ (s : Finset J) (g : X ⟶ (∐ Y) ⊗ K),
        f ≫ (𝟙 _ - sigmaRestrict Y s) = g ≫ (∐ Y) ◁ κ ≫ (ρ_ _).hom := by
    induction n with
    | zero => exact ⟨𝟙_ D, 𝟙 _, trivial, fun N hN => B.prop_of_iso (ρ_ N).symm hN, fun Y _ f =>
        ⟨∅, f ≫ (ρ_ _).inv, by simp [sigmaRestrict]⟩⟩
    | succ n ih =>
      obtain ⟨K, κ, hκ, hK, hf⟩ := ih
      refine ⟨K ⊗ K₁, (K ◁ κ₁ ≫ (ρ_ K).hom) ≫ κ, ?_,
        fun N hN => B.prop_of_iso (α_ N K K₁) (hK₁ _ (hK N hN)), fun {J} Y hY f => ?_⟩
      · refine hκ.comp_left fun i => ?_
        rw [Functor.map_comp, Functor.Monoidal.map_whiskerLeft, hκ₁,
          MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, zero_comp]
      · obtain ⟨s, g, hg⟩ := hf Y hY f
        obtain ⟨t, ht⟩ := key hK Y hY g
        obtain ⟨h, hh⟩ := hlift _ (ht (s ∪ t) Finset.subset_union_right)
        refine ⟨s ∪ t, h ≫ (α_ _ K K₁).hom, ?_⟩
        rw [← one_sub_sigmaRestrict_comp Y (Finset.subset_union_left (s₁ := s) (s₂ := t)),
          reassoc_of% hg, ← rightUnitor_naturality, whisker_exchange_assoc, reassoc_of% hh]
        simp
  obtain ⟨n, hn⟩ := h.exists_killedComposites_eq_zero adj hproj
  obtain ⟨K, κ, hκ, -, hf⟩ := step n
  intro J Y _ hY f
  obtain ⟨s, g, hg⟩ := hf Y hY f
  refine ⟨s, ?_⟩
  rw [hn κ hκ, MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero, Preadditive.comp_sub,
    Category.comp_id, sub_eq_zero] at hg
  exact hg.symm

end SatakeTheory

end
