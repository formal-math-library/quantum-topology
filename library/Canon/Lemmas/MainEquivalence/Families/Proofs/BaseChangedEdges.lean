import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Fusion.Proofs.BaseChangeHomotopy
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# Classes of edges over arrows of the base

The homotopy category of a base change is the base change of the homotopy category.  An arrow of it
over the class of an edge is the class of an edge of the base change with the same image.

## Main results

* `SatakeTheory.MainEquivalence.exists_baseChangeHo_map`: arrows of the base change.
* `SatakeTheory.MainEquivalence.exists_baseChangeHo_obj`: its objects.
* `SatakeTheory.MainEquivalence.exists_isHomLift_homMk`: cocartesian arrows.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat SatakeTheory.CoarseFunctor
open CategoryTheory.Functor (BaseChange)
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {D S : Type u} [Category.{0} D] [Category.{0} S] {X : SSet.{u}} {κ : D ⥤ S}
  {p : X ⟶ nerve S} (hp : IsCoCartesianFibration p)

/-- **The class of an edge over an arrow of the base**, as a class of an edge of the base change. -/
theorem exists_baseChangeHo_map {y y' : BaseChange κ (indexFunctor p)} (φ : y ⟶ y') {a b : X _⦋0⦌}
    (e : Edge a b) (ha : y.total = HomotopyCategory.mk a) (hb : y'.total = HomotopyCategory.mk b)
    (hφ : φ.total ≍ HomotopyCategory.homMk e.toTruncated) :
    ∃ (A B : (pullback (nerveMap κ) p) _⦋0⦌) (E : Edge A B),
      (pullback.fst (nerveMap κ) p).app _ E.edge = ComposableArrows.mk₁ φ.base ∧
      (pullback.snd (nerveMap κ) p).app _ E.edge = e.edge ∧
      (baseChangeHo κ hp).obj y = HomotopyCategory.mk A ∧
      (baseChangeHo κ hp).obj y' = HomotopyCategory.mk B ∧
      (baseChangeHo κ hp).map φ ≍ HomotopyCategory.homMk E.toTruncated := by
  obtain ⟨Y, _, h₀⟩ := y
  obtain ⟨Y', _, h₁⟩ := y'
  obtain rfl : _ = _ := ha
  obtain rfl : _ = _ := hb
  obtain ⟨f, _, h⟩ := φ
  obtain rfl : _ = _ := eq_of_heq hφ
  have hκ : (nerveMap κ).app (op ⦋1⦌) (nerve.edgeMk f).edge = p.app _ e.edge := by
    refine (CategoryTheory.nerveMap_app_mk₁ κ f).trans ((congrArg ComposableArrows.arrowEquiv.symm
      (arrowMk_eq_of_isHomLift (indexFunctor p) (κ.map f)
        (HomotopyCategory.homMk e.toTruncated)).symm).trans ?_)
    exact (congrArg ComposableArrows.mk₁ (indexFunctor_map p e)).trans (mk₁_arrowBelow p e)
  obtain ⟨E, he₁, he₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback (nerveMap κ) p)
    (nerve.edgeMk f).edge e.edge hκ
  let E' := Edge.mk (X := pullback (nerveMap κ) p) E rfl rfl
  refine ⟨_, _, E', he₁, he₂, ?_⟩
  have key : ComposableArrows.mk₁ (⟨f, HomotopyCategory.homMk e.toTruncated, h⟩ :
    (⟨Y, HomotopyCategory.mk a, h₀⟩ : BaseChange κ (indexFunctor p)) ⟶ ⟨Y', _, h₁⟩) ⋙
      baseChangeHo κ hp = ComposableArrows.mk₁ (HomotopyCategory.homMk E'.toTruncated) := by
    have hf := isHomLift_homMk (pullback.fst (nerveMap κ) p) E' f he₁
    have hs := LanglandsSpectral.homMk_heq_of_edge_eq (pullback.snd (nerveMap κ) p) E' e he₂
    refine comp_baseChangeHo κ hp ?_ ?_
    · let P := indexFunctor (pullback.fst (nerveMap κ) p)
      let φ' := HomotopyCategory.homMk E'.toTruncated
      exact ComposableArrows.ext₁ (IsHomLift.domain_eq P f φ').symm
        (IsHomLift.codomain_eq P f φ').symm (IsHomLift.fac P f φ')
    · have hs₀ := congrArg (HomotopyCategory.mk (V := (truncation 2).obj X))
        (e.src_eq.symm.trans ((congrArg _ he₂.symm).trans
          (δ_naturality_apply (pullback.snd (nerveMap κ) p) 1 E).symm))
      have hs₁ := congrArg (HomotopyCategory.mk (V := (truncation 2).obj X))
        (e.tgt_eq.symm.trans ((congrArg _ he₂.symm).trans
          (δ_naturality_apply (pullback.snd (nerveMap κ) p) 0 E).symm))
      exact ComposableArrows.ext₁ hs₀ hs₁ ((conj_eqToHom_iff_heq _ _ hs₀ hs₁).2 hs)
  exact ⟨Functor.congr_obj key 0, Functor.congr_obj key 1,
    Functor.hcongr_hom key (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1)⟩

include hp in
/-- A cocartesian arrow is the class of a coCartesian edge, up to an isomorphism over an
identity. -/
theorem exists_isHomLift_homMk {R T : S} {f : R ⟶ T} {a : X _⦋0⦌}
    {b : ((truncation 2).obj X).HomotopyCategory} {φ : HomotopyCategory.mk a ⟶ b}
    (hφ : (indexFunctor p).IsStronglyCocartesian f φ) :
    ∃ (c : X _⦋0⦌) (e : Edge a c) (i : HomotopyCategory.mk c ≅ b), IsCoCartesianEdge p e.edge ∧
      (indexFunctor p).IsHomLift f (HomotopyCategory.homMk e.toTruncated) ∧
      (indexFunctor p).IsHomLift (𝟙 T) i.hom ∧
      HomotopyCategory.homMk e.toTruncated ≫ i.hom = φ := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain rfl := IsHomLift.domain_eq (indexFunctor p) f φ
  obtain ⟨c, e, hpe, he⟩ := hp.exists_edge a f
  have := he.isStronglyCocartesian_homMk f hpe
  exact ⟨c, e, Functor.IsCocartesian.codomainUniqueUpToIso (indexFunctor p) f
    (HomotopyCategory.homMk e.toTruncated) φ, he, inferInstance,
      Functor.IsCocartesian.map_isHomLift (indexFunctor p) f _ φ,
      Functor.IsCocartesian.fac (indexFunctor p) f _ φ⟩

/-- The class of a vertex over an object of the base. -/
theorem exists_baseChangeHo_obj {Y : D} {b : X _⦋0⦌} (h) :
    ∃ B : (pullback (nerveMap κ) p) _⦋0⦌,
      (pullback.fst (nerveMap κ) p).app _ B = ComposableArrows.mk₀ Y ∧
      (pullback.snd (nerveMap κ) p).app _ B = b ∧
      (baseChangeHo κ hp).obj ⟨Y, HomotopyCategory.mk b, h⟩ = HomotopyCategory.mk B := by
  obtain ⟨B, hB⟩ := HomotopyCategory.mk_surjective ((baseChangeHo κ hp).obj ⟨Y, _, h⟩)
  have h₁ := Functor.congr_obj (baseChangeHo_comp_index κ hp) ⟨Y, HomotopyCategory.mk b, h⟩
  have h₂ := Functor.congr_obj (baseChangeHo_comp_mapHo κ hp) ⟨Y, HomotopyCategory.mk b, h⟩
  refine ⟨B, ?_, ?_, hB.symm⟩
  · rw [Functor.comp_obj, ← hB] at h₁
    exact nerveEquiv.injective h₁
  · rw [Functor.comp_obj, ← hB] at h₂
    exact congrArg (fun x : ((truncation 2).obj X).HomotopyCategory => x.as.as) h₂

end SatakeTheory.MainEquivalence

end
