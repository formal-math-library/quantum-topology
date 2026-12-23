import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepSlice

/-!
# The products with the point of the step, read by inverse images

On the modules of the window `(0, c)` the lift is, naturally, the inverse image along the lattice of
a graph.  So the product of the point at the unit with the inverse image is the direct image along
the section, and a class into the point gives classes from the products with delta to the
products with the point through which the classes of the step lift.

## Main results

* `LanglandsSatake.nonempty_pointProduct_pullback_iso`
* `LanglandsSatake.exists_comp_eq_of_section_window`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Formal

universe w₃ v₂ v₃ u₂ u₃

variable {C₂ : Type u₂} [Category.{v₂} C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [HasExt.{w₃} D]

/-- Lifts along a class out of isomorphic objects are lifts along the class followed by the image
of an isomorphism. -/
theorem exists_comp_eq_comp_map_of_iso (F : C₂ ⥤ D) {Y Y' : C₂} (m : Y ⟶ Y') [IsIso m]
    {P P' Q : D} (e : P' ≅ P) {n p q : ℕ} {a : Abelian.Ext.{w₃} Q (F.obj Y) p} (h : n + p = q)
    (hlift : ∀ χ : Abelian.Ext.{w₃} P' (F.obj Y) q,
      ∃ φ : Abelian.Ext.{w₃} P' Q n, φ.comp a h = χ)
    (χ : Abelian.Ext.{w₃} P (F.obj Y') q) :
    ∃ φ : Abelian.Ext.{w₃} P Q n,
      φ.comp (a.comp (Abelian.Ext.mk₀ (F.map m)) (add_zero p)) h = χ := by
  obtain ⟨φ, hφ⟩ := hlift ((Abelian.Ext.mk₀ e.hom).comp
    (χ.comp (Abelian.Ext.mk₀ (F.map (inv m))) (add_zero q)) (zero_add q))
  refine ⟨(Abelian.Ext.mk₀ e.inv).comp φ (zero_add n), ?_⟩
  rw [Abelian.Ext.comp_assoc _ _ _ (zero_add n) h (by omega),
    ← Abelian.Ext.comp_assoc_of_third_deg_zero φ, hφ,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
    Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
    Abelian.Ext.mk₀_id_comp]

end Formal

section Window

attribute [local instance] SheafOfModules.hasExt

/-- **Classes lift along the restriction to a section**, read on the objects of a full
subcategory: along a class of the first factors, followed by a comparison of two functors to the
second ones. -/
theorem exists_comp_eq_of_section_window {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {Sv Tv S₀v T₀v Wv Uv : Over (Spec (CommRingCat.of k))} (pS : smoothSeparated k Sv)
    (pT : smoothSeparated k Tv) (pS₀ : smoothSeparated k S₀v) (pT₀ : smoothSeparated k T₀v)
    [Smooth Sv.hom] [Smooth Tv.hom] [Smooth S₀v.hom] [Smooth T₀v.hom]
    (π : Sv ⟶ Tv) (γ : S₀v ⟶ Sv) (ι : T₀v ⟶ Tv) (h : S₀v ⟶ T₀v) (s : T₀v ⟶ S₀v)
    (hcomm : γ ≫ π = h ≫ ι) (hsh : s ≫ h = 𝟙 T₀v) [IsClosedImmersion γ.left]
    [IsClosedImmersion ι.left] [IsClosedImmersion s.left] {t : T₀v ⟶ Sv} (ht : t = s ≫ γ)
    (U : Sv.left.Opens) (hU : IsClosed (U : Set Sv.left))
    (hγU : Set.range γ.left ⊆ (U : Set Sv.left)) {D d n : ℕ}
    [SmoothOfRelativeDimension d h.left] (hn : n + d = D)
    (hπ : SmoothOfRelativeDimension D (U.ι ≫ π.left))
    (B : SheafOfModules.{u} (differentialOperatorSheaf Uv) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Wv) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf Sv))
    {Δ E : SheafOfModules.{u} (differentialOperatorSheaf Uv)} [(B.obj Δ).Additive]
    [(B.obj Δ).Linear k]
    (F : SheafOfModules.{u} (differentialOperatorSheaf T₀v) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Wv)) [F.Additive] [F.Linear k]
    {Z : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf T₀v))}
    {L : Z.FullSubcategory ⥤ SheafOfModules.{u} (differentialOperatorSheaf Wv)}
    (hL : L = Z.ι ⋙ F)
    {Q : SheafOfModules.{u} (differentialOperatorSheaf T₀v) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Wv)} (l : L ≅ Z.ι ⋙ Q)
    {R : SheafOfModules.{u} (differentialOperatorSheaf T₀v) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Tv)} (r : Nonempty (R ≅ pushforwardDModule ι))
    (A : Z.FullSubcategory) (hA : IsHolonomicDModule A.obj) [FiniteDimensional k (A.obj ⟶ A.obj)]
    (θ₀ : Nonempty ((B.obj Δ).obj (F.obj A.obj) ≅
      (pushforwardDModule γ).obj ((modulePullback h).obj A.obj)))
    (θ₁ : Nonempty ((B.obj E).obj (F.obj A.obj) ≅ (pushforwardDModule t).obj A.obj))
    (κ : Abelian.Ext Δ E d) {_ : (B.flip.obj (F.obj A.obj)).Additive}
    {_ : PreservesFiniteLimits (B.flip.obj (F.obj A.obj))}
    {_ : PreservesFiniteColimits (B.flip.obj (F.obj A.obj))}
    (hinj : Function.Injective fun f : A.obj ⟶ A.obj =>
      (Abelian.Ext.mk₀ ((B.obj Δ).map (F.map f))).comp
        (κ.mapExactFunctor (B.flip.obj (F.obj A.obj))) (zero_add d))
    {_ : (B.flip.obj (L.obj A)).Additive} {_ : PreservesFiniteLimits (B.flip.obj (L.obj A))}
    {_ : PreservesFiniteColimits (B.flip.obj (L.obj A))}
    (χ : Abelian.Ext ((modulePullback π).obj (R.obj (Z.ι.obj A)))
      ((Q ⋙ B.obj E).obj (Z.ι.obj A)) D) :
    ∃ φ : Abelian.Ext ((modulePullback π).obj (R.obj (Z.ι.obj A))) ((B.obj Δ).obj (L.obj A)) n,
      φ.comp ((κ.mapExactFunctor (B.flip.obj (L.obj A))).comp
        (Abelian.Ext.mk₀ ((B.obj E).map (l.hom.app A))) (add_zero d)) hn = χ := by
  subst ht hL
  obtain ⟨r⟩ := r
  obtain ⟨θ₀⟩ := θ₀
  obtain ⟨θ₁⟩ := θ₁
  exact exists_comp_eq_comp_map_of_iso (B.obj E) (l.hom.app A)
    ((modulePullback π).mapIso (r.symm.app A.obj)) hn
    (fun χ => exists_comp_eq_of_section_part pS pT pS₀ pT₀ π γ ι h s hcomm hsh U hU hγU hn hπ
      (F ⋙ B.obj Δ) hA θ₀ θ₁ (κ.mapExactFunctor (B.flip.obj (F.obj A.obj))) hinj hn χ) χ

end Window

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  smooth_graphAmbient SheafOfModules.hasExt LanglandsSatake.smooth_rationalPoint
  ClassicalLanglands.enoughInjectives_differentialOperatorSheaf

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (c : ℕ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}

/-- The functions at the graph of the unit of the jets. -/
abbrev stepPointModule :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1))) :=
  (pushforwardDModule (stepBasePoint ρ c)).obj
    (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))))

/-- The lift of delta at the window `(c, c + 1)`. -/
abbrev stepDeltaModule :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1))) :=
  (graphLift ρ c (c + 1)).obj ((pushforwardDModule (ρ.loopPoint (K := k) (c + 1) 1)).obj
    (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)

/-- **The product of the point with the inverse image is the direct image along the section.** -/
theorem nonempty_pointProduct_pullback_iso (hA : windowModules ρ P 0 c A)
    (l : (windowModules ρ P 0 c).ι ⋙ graphLift ρ 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c)) :
    Nonempty (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (stepPointModule ρ c)).obj ((modulePullback (graphLattice ρ 0 c)).obj A) ≅
      (pushforwardDModule (stepPoint ρ c)).obj A) := by
  obtain ⟨e⟩ := nonempty_pointProduct_iso ρ c P hA
  exact ⟨((externalProduct _ _).obj _).mapIso (l.app ⟨A, hA⟩).symm ≪≫ e⟩

end SatakePackage.LanglandsSatake

end
