import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ChartValues
import Canon.Lemmas.CategoryTheory.Triangulated.ProjectiveHeart
import Canon.Lemmas.CategoryTheory.Triangulated.TStructureComap
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleEndomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafSections

/-!
# Sheaves of modules on affine prestacks

The sheaves in degree zero on an affine prestack are the modules over its functions.  So a vector
space on which the functions act has a sheaf on the prestack, with a map from the pullback of the
vector space that is couniversal and respects this action.

## Main results

* `SatakeTheory.CoarseFunctor.exists_tStructure_of_isStronglyInitial`: the t-structure.
* `SatakeTheory.CoarseFunctor.exists_iso_of_linearEquiv`,
  `SatakeTheory.CoarseFunctor.exists_sheaf_of_module`: sheaves in degree zero are modules.
* `SatakeTheory.CoarseFunctor.exists_moduleSheaf`: vector spaces with an action.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Affine

variable {Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)

include hy

/-- **The t-structure of sheaves on an affine prestack**: the degrees are those of the homology at a
strongly initial dg point. -/
theorem exists_tStructure_of_isStronglyInitial :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh Y)),
      ∀ (n : ℤ) (M : StableHomotopy (isStableCategory_qcoh Y)),
        (t.le n M ↔ ∀ a, ∀ m : ℤ, m < -n →
          ((valueTuple Y M.as.as y).obj a).toDGModule.HomologyVanishes m) ∧
        (t.ge n M ↔ ∀ a, ∀ m : ℤ, -n < m →
          ((valueTuple Y M.as.as y).obj a).toDGModule.HomologyVanishes m) := by
  let C : SSet.{u + 1} := (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})
  have hC : IsStableCategory C :=
    isStableCategory_underlying_modProj (k := k) (v := (dgPoints.algebra Y).app _ y)
  obtain ⟨t, ht⟩ : ∃ t : TStructure (StableHomotopy hC), ∀ (n : ℤ) (x : C _⦋0⦌),
      (t.le n (hoObj x : hoFunctor.obj C) ↔
        ∀ a m, m < -n → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes m) ∧
      (t.ge n (hoObj x : hoFunctor.obj C) ↔
        ∀ a m, -n < m → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes m) := by
    have := hC.quasicategory
    let _ := suspensionHasShift hC
    let _ := hoPreadditive hC
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := additive_shiftFunctor_hoFunctor hC
    let _ := cofiberPretriangulated hC (suspensionShiftIso hC)
    exact exists_tStructure_underlying_modProj (suspensionShiftIso hC) fun _ => Iff.rfl
  let F := StableHomotopy.map (isStableCategory_qcoh Y) hC (underlyingEvaluation Y y)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := hC) (preservesSmallColimits_underlyingEvaluation Y y)
  have : F.IsEquivalence := StableHomotopy.isEquivalence_map
    (isEquivalence_underlyingEvaluation_of_isStronglyInitial Y hy)
  let adj : F ⊣ F.inv := F.asEquivalence.toAdjunction
  exact ⟨t.comap adj, fun n M => ⟨(ht n _).1, (t.comap_ge_iff adj M n).trans
    (Iff.trans ⟨And.left, fun h => ⟨h, inferInstance⟩⟩ (ht n _).2)⟩⟩

/-- The structure sheaf of an affine prestack is compact, and sheaves have small sets of maps. -/
theorem factorsFiniteSums_unitObject :
    LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh Y)) ∧
      factorsFiniteSums.{u} _ (unitObject Y) := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Y).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  let _ : Preadditive (qcohHo.obj (op Y)) :=
    inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_qcoh Y)))
  exact ⟨locallySmall_qcohHo_of_isStronglyInitial hR hy, factorsFiniteSums_of_hasUnitValue hR hy
    ⟨eqToIso (congrArg SSet.hoObj (pointValue_structureSheaf hR)) ≪≫ unitShiftZeroIso⟩⟩

/-- The structure sheaf of an affine prestack is connective, has no maps to sheaves in negative
degrees, and detects the homology of degree zero. -/
theorem unitObject_projective {t : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (ht : ∀ (n : ℤ) (M : StableHomotopy (isStableCategory_qcoh Y)),
      t.le n M ↔ ∀ a, ∀ m : ℤ, m < -n →
        ((valueTuple Y M.as.as y).obj a).toDGModule.HomologyVanishes m) :
    t.IsLE (unitObject Y) 0 ∧ (∀ Z, t.IsLE Z (-1) → ∀ f : unitObject Y ⟶ Z, f = 0) ∧
      ∀ Z, t.IsLE Z 0 → (∀ f : unitObject Y ⟶ Z, f = 0) → t.IsLE Z (-1) := by
  refine ⟨⟨(ht 0 _).2 fun a m hm => ?_⟩, fun Z hZ f => ?_, fun Z hZ h => ⟨(ht (-1) Z).2 ?_⟩⟩
  · exact homologyVanishes_structureSheaf_of_neg Y y (by lia) a
  · have : Subsingleton (unitObject Y ⟶ Z) :=
      (subsingleton_structureSheaf_hom_iff hy Z.as.as).2 fun a => (ht (-1) Z).1 hZ.le a 0 (by simp)
    exact Subsingleton.elim f 0
  · intro a m hm
    obtain rfl | hm := (show m ≤ 0 by lia).eq_or_lt
    · exact (subsingleton_structureSheaf_hom_iff hy Z.as.as).1
        ⟨fun f g => (h f).trans (h g).symm⟩ a
    · exact (ht 0 Z).1 hZ.le a m (by lia)

/-- **Maps of sheaves in degree zero** on an affine prestack are maps of modules over its
functions. -/
theorem exists_iso_of_linearEquiv {V N : StableHomotopy (isStableCategory_qcoh Y)}
    (hV : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple Y V.as.as y).obj a).toDGModule.HomologyVanishes n)
    (hN : ∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple Y N.as.as y).obj a).toDGModule.HomologyVanishes n)
    (φ : (unitObject Y ⟶ V) ≃ₗ[(End (unitObject Y))ᵐᵒᵖ] (unitObject Y ⟶ N)) :
    ∃ i : V ≅ N, ∀ x, x ≫ i.hom = φ x := by
  obtain ⟨t, ht⟩ := exists_tStructure_of_isStronglyInitial hy
  obtain ⟨_, hc⟩ := factorsFiniteSums_unitObject hy
  obtain ⟨h₁, h₂, h₃⟩ := unitObject_projective hy fun n M => (ht n M).1
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  have : t.IsLE V 0 := ⟨(ht 0 V).1.2 fun a m hm => hV a m (by lia)⟩
  have : t.IsGE V 0 := ⟨(ht 0 V).2.2 fun a m hm => hV a m (by lia)⟩
  have : t.IsLE N 0 := ⟨(ht 0 N).1.2 fun a m hm => hN a m (by lia)⟩
  have : t.IsGE N 0 := ⟨(ht 0 N).2.2 fun a m hm => hN a m (by lia)⟩
  obtain ⟨i, hi⟩ := exists_comp_eq_of_linearMap h₁ h₂ h₃ hc φ.toLinearMap
  obtain ⟨j, hj⟩ := exists_comp_eq_of_linearMap h₁ h₂ h₃ hc φ.symm.toLinearMap
  refine ⟨⟨i, j, Triangulated.eq_of_forall_comp_eq h₁ h₂ h₃ fun x => ?_,
    Triangulated.eq_of_forall_comp_eq h₁ h₂ h₃ fun x => ?_⟩, hi⟩
  · rw [← Category.assoc, hi, hj]
    simp
  · rw [← Category.assoc, hj, hi]
    simp

/-- **Modules over the functions** on an affine prestack are sheaves in degree zero. -/
theorem exists_sheaf_of_module (M : Type*) [AddCommGroup M] [Module (End (unitObject Y))ᵐᵒᵖ M]
    [Small.{u} M] : ∃ N : StableHomotopy (isStableCategory_qcoh Y),
      (∀ a, ∀ n : ℤ, n ≠ 0 → ((valueTuple Y N.as.as y).obj a).toDGModule.HomologyVanishes n) ∧
      Nonempty ((unitObject Y ⟶ N) ≃ₗ[(End (unitObject Y))ᵐᵒᵖ] M) := by
  obtain ⟨t, ht⟩ := exists_tStructure_of_isStronglyInitial hy
  obtain ⟨_, hc⟩ := factorsFiniteSums_unitObject hy
  obtain ⟨h₁, h₂, -⟩ := unitObject_projective hy fun n M => (ht n M).1
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  obtain ⟨N, hN, hN', h⟩ := exists_linearEquiv_of_module h₁ h₂ hc M
  refine ⟨N, fun a n hn => ?_, h⟩
  obtain hn | hn := hn.lt_or_gt
  · exact (ht 0 N).1.1 hN.le a n (by lia)
  · exact (ht 0 N).2.1 hN'.ge a n (by lia)

end Affine

/-- Shifts of the structure sheaf. -/
theorem isShift_unitObject {Y : Prestack k} (n : ℤ) :
    IsShift (QCoh Y : SSet.{u + 1}) n (structureSheaf Y) ((unitObject Y)⟦n⟧).as.as :=
  let hC := isStableCategory_qcoh Y
  let _ := suspensionHasShift hC
  (isShift_iff (suspensionShiftIso hC) hC n _ _).2 ⟨Iso.refl _⟩

/-- **The sheaf of a vector space with an action** of the functions on an affine prestack. -/
theorem exists_moduleSheaf {S : Prestack k} {w : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial w) {N₀ : StableHomotopy (isStableCategory_qcoh (point k))}
    (hN₀ : ∀ n : ℤ, n ≠ 0 → ∀ f : (unitObject (point k))⟦n⟧ ⟶ N₀, f = 0)
    (α : End (unitObject S) →ₐ[k] End N₀) :
    ∃ (N : StableHomotopy (isStableCategory_qcoh S)) (ε : (hoPull (toPoint S)).obj N₀ ⟶ N),
      (∀ a, ∀ n : ℤ, n ≠ 0 →
        ((valueTuple S N.as.as w).obj a).toDGModule.HomologyVanishes n) ∧
      (∀ Z, Function.Bijective fun g : Z ⟶ N₀ => (hoPull (toPoint S)).map g ≫ ε) ∧
      ∀ (r : End (unitObject S)) (n : unitObject (point k) ⟶ N₀),
        r ≫ pullSection (toPoint S) n ≫ ε = pullSection (toPoint S) (n ≫ α r) ≫ ε := by
  have hp : IsStronglyInitial (groundPoint k) :=
    (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point (groundPoint k)).1
      (isStronglyInitial_groundSemifree k)
  obtain ⟨_, -⟩ := factorsFiniteSums_unitObject hp
  let : Module (End (unitObject S))ᵐᵒᵖ (unitObject (point k) ⟶ N₀) :=
    { smul r n := n ≫ α r.unop
      one_smul n := by
        change n ≫ α 1 = n
        rw [map_one]
        exact Category.comp_id n
      mul_smul r s n := by
        change n ≫ α (r.unop ≫ s.unop) = (n ≫ α s.unop) ≫ α r.unop
        rw [comp_comm_unitObject]
        exact (congrArg (n ≫ ·) (map_mul α _ _)).trans (Category.assoc _ _ _).symm
      smul_zero r := Limits.zero_comp
      smul_add r n n' := Preadditive.add_comp _ _ _ _ _ _
      add_smul r s n := by
        change n ≫ α (r.unop + s.unop) = n ≫ α r.unop + n ≫ α s.unop
        rw [map_add, Preadditive.comp_add]
      zero_smul n := by
        change n ≫ α 0 = 0
        rw [map_zero, Limits.comp_zero] }
  obtain ⟨N, hN, ⟨σ⟩⟩ := exists_sheaf_of_module hw (unitObject (point k) ⟶ N₀)
  obtain ⟨V, η, hV, hη⟩ : ∃ (V : StableHomotopy (isStableCategory_qcoh (point k)))
      (η : (hoPull (toPoint S)).obj V ⟶ N),
      (∀ n : ℤ, n ≠ 0 → Subsingleton ((unitObject (point k))⟦n⟧ ⟶ V)) ∧
      ∀ M, Function.Bijective fun φ : M ⟶ V => (hoPull (toPoint S)).map φ ≫ η := by
    obtain ⟨V, η, hV, hη, -⟩ := exists_couniversal_sections hw (N := N) hN (point k)
    exact ⟨V, η, fun n hn => hV n hn _ (isShift_unitObject n), hη⟩
  have hdeg {M : StableHomotopy (isStableCategory_qcoh (point k))}
      (hM : ∀ n : ℤ, n ≠ 0 → Subsingleton ((unitObject (point k))⟦n⟧ ⟶ M)) (a) (n : ℤ)
      (hn : n ≠ 0) : ((valueTuple _ M.as.as (groundPoint k)).obj a).toDGModule.HomologyVanishes n :=
    (subsingleton_hom_iff_homologyVanishes hp (isShift_unitObject n) (M := M.as.as)).1 (hM n hn) a
  let ψ : (unitObject (point k) ⟶ V) →ₗ[(End (unitObject (point k)))ᵐᵒᵖ]
      (unitObject (point k) ⟶ N₀) :=
    { toFun x := σ (pullSection (toPoint S) x ≫ η)
      map_add' x x' := by rw [← map_add, ← Preadditive.add_comp, pullSection_add]
      map_smul' r x := by
        obtain ⟨c, hc⟩ := exists_eq_smul_unitObject r.unop
        have h₁ : r • x = c • x := by
          change r.unop ≫ x = _
          rw [hc, Linear.smul_comp, Category.id_comp]
        have h₂ : pullSection (toPoint S) (c • x) ≫ η =
            (c • 𝟙 (unitObject S)) ≫ pullSection (toPoint S) x ≫ η := by
          rw [pullSection_smul, Linear.smul_comp, Linear.smul_comp, Category.id_comp]
        rw [h₁, h₂]
        refine (σ.map_smul (MulOpposite.op (c • 𝟙 (unitObject S))) _).trans ?_
        change _ ≫ α (c • 1) = r.unop ≫ _
        rw [hc, map_smul, map_one, Linear.smul_comp, Category.id_comp]
        exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (c • ·) (Category.comp_id _)) }
  have hψ : Function.Bijective ψ := σ.bijective.comp (by
    convert (Iso.homFromEquiv (eqToIso (hoPull_obj_unitObject (toPoint S)))
      (Z := N)).bijective.comp (hη (unitObject (point k))) using 2 with x
    exact Category.assoc _ _ _)
  obtain ⟨i, hi⟩ := exists_iso_of_linearEquiv hp
    (hdeg fun n hn => ⟨fun f g => (hN₀ n hn f).trans (hN₀ n hn g).symm⟩) (hdeg hV)
      (LinearEquiv.ofBijective ψ hψ).symm
  have hσ (n : unitObject (point k) ⟶ N₀) :
      pullSection (toPoint S) n ≫ (hoPull (toPoint S)).map i.hom ≫ η = σ.symm n := by
    rw [← Category.assoc, ← pullSection_comp, LinearEquiv.eq_symm_apply]
    change LinearEquiv.ofBijective ψ hψ _ = n
    rw [hi, LinearEquiv.apply_symm_apply]
  refine ⟨N, (hoPull (toPoint S)).map i.hom ≫ η, hN, fun Z => ?_, fun r n => ?_⟩
  · convert (hη Z).comp (i.homToEquiv (Z := Z)).bijective using 2 with g
    simp
  · rw [hσ, hσ]
    exact (σ.symm.map_smul (MulOpposite.op r) n).symm

end SatakeTheory.CoarseFunctor
