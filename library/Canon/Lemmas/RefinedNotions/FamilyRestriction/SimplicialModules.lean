import Canon.Lemmas.DerivedGeometry.SimplicialModules.RestrictionCartesian
import Canon.Lemmas.FurtherTheory.RelativeLocalization.Vertices

/-!
# Restriction of scalars of modules over simplicial algebras

## Main results

* `RefinedNotions.exists_isCartesianEdge_single`: in the family of modules over simplicial commutative
  `k`-algebras the restrictions of scalars are Cartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.SimplicialModuleTuple

namespace RefinedNotions

variable (k : Type u) [CommRing k]

/-- **Restriction of scalars gives Cartesian edges to single modules.** -/
theorem exists_isCartesianEdge_single
    {s t : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (f : Edge s t)
    (x : (simplicialModuleFamily k) _⦋0⦌)
    (hx : (simplicialModuleFamilyProj k).app _ x = (t, NFin.pt 1)) :
    ∃ e : (simplicialModuleFamily k) _⦋1⦌, (simplicialModuleFamily k).δ 0 e = x ∧
      (simplicialModuleFamilyProj k).app _ e = (f.edge, NFin.{u + 1}.σ 0 (NFin.pt 1)) ∧
        SSet.IsCartesianEdge (simplicialModuleFamilyProj k) e := by
  let p := simplicialModuleFamilyProj k
  let L := relativeLocalization.unit (proj k) (quasiIsoEdges k)
  have hL : L ≫ p = proj k := (Category.assoc _ _ _).trans
    ((congrArg _ (relativeLocalizationData (proj k) (quasiIsoEdges k)).fac).trans
      (Limits.pushout.inl_desc _ _ _))
  obtain ⟨Y, rfl⟩ :=
    (FurtherTheory.RelativeLocalization.bijective_unit_app_zero (proj k) (quasiIsoEdges k)).2 x
  obtain ⟨Y, rfl⟩ := nerveEquiv.symm.surjective Y
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective t
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective f
  have hY : (base k).obj Y = singleBase B := by
    have h := (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) _).symm.trans hx
    exact Prod.ext (congrArg (fun z : (nerve (SimplicialObject (CommAlgCat.{u} k))) _⦋0⦌ => z.obj 0)
      (congrArg Prod.fst h)) (congrArg (fun z : NFin.{u + 1} _⦋0⦌ => z.obj 0) (congrArg Prod.snd h))
  let Z : (base k).Fiber (singleBase B) := ⟨Y, hY⟩
  let e := ComposableArrows.mk₁ (restrictCounit φ Z)
  let ψ : singleBase A ⟶ singleBase B := (φ, 𝟙 (FinPtd.of.{u + 1} 1))
  have h : (nerveMap (base k)).app (op ⦋1⦌) e = ComposableArrows.mk₁ ψ := by
    have h' : (base k).IsHomLift ψ (restrictCounit φ Z) := isHomLift_restrictCounit φ Z
    have h₁ := @IsHomLift.domain_eq _ _ _ _ (base k) _ _ _ _ ψ (restrictCounit φ Z) h'
    have h₂ := @IsHomLift.fac' _ _ _ _ (base k) _ _ _ _ ψ (restrictCounit φ Z) h'
    exact ComposableArrows.ext₁ h₁ hY h₂
  refine ⟨L.app _ e, ?_, ?_, isCartesianEdge_restrictCounit φ Z⟩
  · exact (δ_naturality_apply L 0 e).symm.trans
      (congrArg (L.app _) (ComposableArrows.ext₀ rfl))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋1⦌)) e).trans
      ((congrArg ((nerveBase k).app _) h).trans (Prod.ext ?_ ?_))
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end RefinedNotions
