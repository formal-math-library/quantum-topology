import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals on disjoint pieces

Let disjoint pieces of a prestack in groupoids reach its points over reduced algebras smooth
locally.  Then maps of crystals on the pieces come from maps on the prestack.

## Main results

* `SatakeTheory.MainEquivalence.exists_map_eq_piLift`: maps to products of quasicategories.
* `SatakeTheory.MainEquivalence.exists_map_eq_of_pieces`: crystals.
-/

noncomputable section

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Products

variable {ι : Type w} {Y : SSet.{w}} {Z : ι → SSet.{w}} (F : ∀ i, Y ⟶ Z i) [IsIso (Pi.lift F)]

/-- The simplices of a product are the families of simplices. -/
theorem bijective_app_piLift (n : ℕ) :
    Function.Bijective fun (y : Y _⦋n⦌) (i : ι) => (F i).app _ y := by
  refine ⟨fun y y' h => ?_, fun s => ?_⟩
  · refine yonedaEquiv.symm.injective ((cancel_mono (Pi.lift F)).1 (Pi.hom_ext _ _ fun i =>
      yonedaEquiv.injective ?_))
    rw [Category.assoc, Category.assoc, Pi.lift_π, yonedaEquiv_comp, yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrFun h i
  · refine ⟨yonedaEquiv (Pi.lift (fun i => yonedaEquiv.symm (s i)) ≫ inv (Pi.lift F)),
      funext fun i => ?_⟩
    change (F i).app _ _ = _
    rw [← yonedaEquiv_comp, Category.assoc, (IsIso.inv_comp_eq _).2 (Pi.lift_π F i).symm,
      Pi.lift_π, Equiv.apply_symm_apply]

/-- Families of edges are edges of a product. -/
theorem exists_edge_piLift {x y : Y _⦋0⦌} (s : ∀ i, (Z i) _⦋1⦌)
    (h₁ : ∀ i, (Z i).δ 1 (s i) = (F i).app _ x) (h₀ : ∀ i, (Z i).δ 0 (s i) = (F i).app _ y) :
    ∃ E : Edge x y, ∀ i, (F i).app _ E.edge = s i := by
  obtain ⟨e, he⟩ := (bijective_app_piLift F 1).2 s
  exact ⟨Edge.mk e ((bijective_app_piLift F 0).1 (funext fun i =>
      (δ_naturality_apply (F i) 1 e).trans ((congrArg _ (congrFun he i)).trans (h₁ i))))
    ((bijective_app_piLift F 0).1 (funext fun i =>
      (δ_naturality_apply (F i) 0 e).trans ((congrArg _ (congrFun he i)).trans (h₀ i)))),
    congrFun he⟩

/-- **Maps to a product** of quasicategories up to equivalence are families of maps. -/
theorem exists_map_eq_piLift {C : SSet.{w}} [Quasicategory Y] [∀ i, Quasicategory (Z i)]
    [Quasicategory C] {D : C ⟶ Y} (hD : InfinityCat.IsEquivalence D) {P : ∀ i, C ⟶ Z i}
    (hP : ∀ i, D ≫ F i = P i) {M N : ((truncation 2).obj C).HomotopyCategory}
    (g : ∀ i, (mapHomotopyCategory ((truncation 2).map (P i))).obj M ⟶
      (mapHomotopyCategory ((truncation 2).map (P i))).obj N) :
    ∃ f : M ⟶ N, ∀ i, (mapHomotopyCategory ((truncation 2).map (P i))).map f = g i := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective M
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective N
  choose e he using fun i =>
    TwoCells.exists_homMk_eq (x := (P i).app _ x) (y := (P i).app _ y) (g i)
  obtain ⟨E, hE⟩ := exists_edge_piLift F (x := D.app _ x) (y := D.app _ y) (fun i => (e i).edge)
    (fun i => (e i).src_eq.trans (congrArg (fun P => P.app _ x) (hP i)).symm)
    (fun i => (e i).tgt_eq.trans (congrArg (fun P => P.app _ y) (hP i)).symm)
  have : (mapHomotopyCategory ((truncation 2).map D)).IsEquivalence :=
    isEquivalence_hoFunctor_map hD
  obtain ⟨f, hf⟩ := (mapHomotopyCategory ((truncation 2).map D)).map_surjective
    (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y)
    (HomotopyCategory.homMk E.toTruncated)
  obtain ⟨d, rfl⟩ := TwoCells.exists_homMk_eq f
  refine ⟨HomotopyCategory.homMk d.toTruncated, fun i => Eq.trans ?_ (he i)⟩
  exact Operators.homMk_eq_of_edge_eq (e := (d.map D).map (F i)) (f := E.map (F i))
    (congrArg (fun P => P.app _ d.edge) (hP i)) (hE i)
    (congrArg (mapHomotopyCategory ((truncation 2).map (F i))).map hf)

end Products

variable {k : Type u} [Field k] [CharZero k] {ι : Type (u + 1)} {X' : ι → ClassicalPrestack k}
  {X : ClassicalPrestack k} (F : ∀ i, (X' i).toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- **Maps of crystals on disjoint pieces glue** if the pieces reach the points smooth locally. -/
theorem exists_map_eq_of_pieces
    (hff : ∀ i (z z' : (X' i).obj), IsReduced ((X' i).p.obj z') → Nontrivial ((X' i).p.obj z') →
      Function.Bijective ((F i).map : (z ⟶ z') → ((F i).obj z ⟶ (F i).obj z')))
    (hdisj : ∀ i j (z : (X' i).obj) (z' : (X' j).obj), IsReduced ((X' j).p.obj z') →
      Nontrivial ((X' j).p.obj z') → Nonempty ((F i).obj z ⟶ (F j).obj z') → i = j)
    (hcov : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (y : X.obj) (m : x ⟶ y), (∃ i z, Nonempty ((F i).obj z ⟶ y)) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    {M N : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (g : ∀ i, (hoPull (deRhamMap (F i))).obj M ⟶ (hoPull (deRhamMap (F i))).obj N) :
    ∃ f : M ⟶ N, ∀ i, (hoPull (deRhamMap (F i))).map f = g i := by
  have := fun W : Prestack k => quasicategory_qcoh W
  have := isIso_piLift_dmodPullback_coproductι (X' := X')
  exact exists_map_eq_piLift (fun i => dmodPullback (coproductι (X' := X') i))
    (isEquivalence_dmodPullback_of_reached _ (bijective_coproductDesc_map F hff hdisj)
      fun x hx p =>
        let ⟨y, m, ⟨i, z, hz⟩, hm⟩ := hcov x hx p
        ⟨y, m, ⟨⟨i, z⟩, hz⟩, hm⟩)
    (fun i => (underlyingPullback_comp _ _).symm.trans
      (congrArg underlyingPullback (deRhamMap_coproductι_comp F i))) g

end SatakeTheory.MainEquivalence
