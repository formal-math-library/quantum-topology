/-
The skein algebra of the plane is the algebra of endomorphisms of the unit object of the
coefficients.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonGraph.Surface.SkeinAlgebra

/-!
# The skein algebra of the plane

Points and coupons identify a ribbon category with the skein category of the plane in its
colours. The object with no point goes with the unit object, so the skein algebra of the plane is
the algebra of endomorphisms of the unit object, and a closed diagram that draws an expression in
elementary graphs goes to the value of the expression.

## Main statements

* `RibbonGraphB.SkeinCat.homMk_comp_eq_of_eval_eq`: drawings compose as their values do.
* `RibbonGraphB.SkeinAlgebra.exists_algEquiv_plane`: the isomorphism and its values.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

namespace SkeinCat

/-- The composite of the morphisms of two drawings is the morphism of every drawing of an
expression whose value is the composite of their values. -/
theorem homMk_comp_eq_of_eval_eq (hθ : TensorCat.IsRibbon θ) {U : Opens (ℝ × ℝ)}
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    {P Q R : FreeMonoidalCategory (C × Bool)} {p : RibbonDiagramB C P Q}
    {q : RibbonDiagramB C Q R} {r : RibbonDiagramB C P R}
    {F : Diagram (RibbonDiagramB.boundary P) (RibbonDiagramB.boundary Q)}
    {G : Diagram (RibbonDiagramB.boundary Q) (RibbonDiagramB.boundary R)}
    {H : Diagram (RibbonDiagramB.boundary P) (RibbonDiagramB.boundary R)}
    (hF : F.figure = RibbonDiagramB.figure p) (hG : G.figure = RibbonDiagramB.figure q)
    (hH : H.figure = RibbonDiagramB.figure r)
    (h : RibbonDiagramB.eval θ p ≫ RibbonDiagramB.eval θ q = RibbonDiagramB.eval θ r) :
    homMk k θ (F.toSurface.inclusion hle) ≫ homMk k θ (G.toSurface.inclusion hle) =
      homMk k θ (H.toSurface.inclusion hle) := by
  obtain ⟨H₀, hH₀⟩ := RibbonDiagramB.isDrawn (p.comp q)
  have hS : F.IsStack G H₀ := by
    refine ⟨?_, ?_⟩ <;>
    · rw [hH₀, hF, hG]
      rfl
  rw [homMk_comp_homMk k θ
    (SurfaceDiagram.IsStack.inclusion hle ((Diagram.isStack_toSurface_iff _ _ _).2 hS))]
  exact homMk_toSurface_eq_of_eval_eq k θ hθ hU hle hH₀ hH h

end SkeinCat

namespace SkeinAlgebra

/-- **The skein algebra of the plane is `End (𝟙)`.** There is an isomorphism of algebras from
the endomorphisms of the unit object of the coefficients to the skein algebra of the plane under
which every closed diagram that draws an expression in elementary graphs corresponds to the
value of the expression. -/
theorem exists_algEquiv_plane (hθ : TensorCat.IsRibbon θ) :
    ∃ e : End (𝟙_ C) ≃ₐ[k] SkeinAlgebra k θ (⊤ : Opens (ℝ × ℝ)),
      ∀ (D : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
        (T : SurfaceDiagram (⊤ : Opens (ℝ × ℝ)) (SurfaceBoundary.empty ⊤ C)
          (SurfaceBoundary.empty ⊤ C)),
        T.figure = (RibbonDiagramB.figure D).toSurface →
          e (RibbonDiagramB.eval θ D) = mk k θ T := by
  have hU : Icc (0 : ℝ × ℝ) 1 ⊆ (⊤ : Opens (ℝ × ℝ)) := fun _ _ => trivial
  have hle : openSquareOpens ≤ (⊤ : Opens (ℝ × ℝ)) := fun _ _ => trivial
  let u : FreeMonoidalCategory (C × Bool) := FreeMonoidalCategory.unit
  let B := (RibbonDiagramB.boundary u).toSurface.inclusion hle
  have hB : B = SurfaceBoundary.empty ⊤ C := SurfaceBoundary.ext_pts (by
    change (fun a => ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) ''
      (Boundary.empty : Boundary C).pts = ∅
    simp [Boundary.empty])
  let P := SkeinCat.pointCoupon k θ hθ
  have := SkeinCat.isEquivalence_pointCoupon_of_isRibbon k hθ
  have := SkeinCat.additive_pointCoupon k hθ
  have := SkeinCat.linear_pointCoupon k hθ
  let ψ : SkeinCat.obj k θ B ≅ P.obj (𝟙_ C) := SkeinCat.couponIso k θ hθ hU hle u
  let φ : SkeinCat.obj k θ (SurfaceBoundary.empty ⊤ C) ≅ P.obj (𝟙_ C) :=
    eqToIso (congrArg (SkeinCat.obj k θ) hB.symm) ≪≫ ψ
  let f : End (𝟙_ C) →ₐ[k] SkeinAlgebra k θ (⊤ : Opens (ℝ × ℝ)) :=
    { toFun := fun a => φ.hom ≫ P.map a ≫ φ.inv
      map_one' := by
        show φ.hom ≫ P.map (𝟙 (𝟙_ C)) ≫ φ.inv = 𝟙 _
        rw [P.map_id]
        exact (congrArg (φ.hom ≫ ·) (Category.id_comp φ.inv)).trans φ.hom_inv_id
      map_mul' := fun a b => by
        show φ.hom ≫ P.map (b ≫ a) ≫ φ.inv =
          (φ.hom ≫ P.map b ≫ φ.inv) ≫ φ.hom ≫ P.map a ≫ φ.inv
        rw [P.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      map_zero' := by
        show φ.hom ≫ P.map (0 : 𝟙_ C ⟶ 𝟙_ C) ≫ φ.inv = 0
        rw [P.map_zero]
        simp
      map_add' := fun a b => by
        show φ.hom ≫ P.map ((a : 𝟙_ C ⟶ 𝟙_ C) + b) ≫ φ.inv =
          φ.hom ≫ P.map a ≫ φ.inv + φ.hom ≫ P.map b ≫ φ.inv
        rw [P.map_add, Preadditive.add_comp, Preadditive.comp_add]
      commutes' := fun a => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        show φ.hom ≫ P.map (a • 𝟙 (𝟙_ C)) ≫ φ.inv = a • 𝟙 _
        rw [P.map_smul, P.map_id, Linear.smul_comp, Linear.comp_smul]
        exact congrArg (a • ·)
          ((congrArg (φ.hom ≫ ·) (Category.id_comp φ.inv)).trans φ.hom_inv_id) }
  have hbij : Function.Bijective f := by
    have h := (Functor.FullyFaithful.ofFullyFaithful P).map_bijective (𝟙_ C) (𝟙_ C)
    refine ⟨fun a b hab => h.1 ?_, fun x => ?_⟩
    · exact (cancel_mono φ.inv).1 ((cancel_epi φ.hom).1 hab)
    · obtain ⟨a, ha⟩ := h.2 (φ.inv ≫ x ≫ φ.hom)
      refine ⟨a, ?_⟩
      show φ.hom ≫ P.map a ≫ φ.inv = x
      rw [ha]
      have e : ∀ z : SkeinCat.obj k θ (SurfaceBoundary.empty ⊤ C) ⟶
          SkeinCat.obj k θ (SurfaceBoundary.empty ⊤ C),
          φ.hom ≫ (φ.inv ≫ z ≫ φ.hom) ≫ φ.inv = z := fun z => by simp
      exact e x
  refine ⟨AlgEquiv.ofBijective f hbij, fun D T hT => ?_⟩
  show φ.hom ≫ P.map (RibbonDiagramB.eval θ D) ≫ φ.inv = SkeinCat.homMk k θ T
  let Y : FreeMonoidalCategory (C × Bool) := .of (RibbonDiagramB.obj u, true)
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  let g : 𝟙_ C ⟶ 𝟙_ C := RibbonDiagramB.eval θ D
  obtain ⟨E', hE'⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.coupon (C := C) u Y g)
  have hmid : SkeinCat.homMk k θ ((RibbonDiagramB.isDrawn (RibbonDiagramB.coupon u Y
        (𝟙 (RibbonDiagramB.obj u)))).choose.toSurface.inclusion hle) ≫
      P.map g = SkeinCat.homMk k θ (E'.toSurface.inclusion hle) :=
    SkeinCat.homMk_comp_eq_of_eval_eq k θ hθ hU hle
      (RibbonDiagramB.isDrawn _).choose_spec (SkeinCat.couponDiagram_figure _) hE'
      (Category.id_comp _)
  have hall : SkeinCat.homMk k θ (E'.toSurface.inclusion hle) ≫
      SkeinCat.homMk k θ ((RibbonDiagramB.isDrawn (RibbonDiagramB.coupon Y u
        (𝟙 (RibbonDiagramB.obj u)))).choose.toSurface.inclusion hle) =
      SkeinCat.homMk k θ (E.toSurface.inclusion hle) :=
    SkeinCat.homMk_comp_eq_of_eval_eq k θ hθ hU hle hE' (RibbonDiagramB.isDrawn _).choose_spec
      hE (Category.comp_id _)
  have hfig : T.figure = (E.toSurface.inclusion hle).figure :=
    hT.trans ((congrArg Figure.toSurface hE).symm.trans (Diagram.figure_toSurface E).symm)
  have hcast := SkeinCat.arrow_mk_homMk_eq_of_figure_eq k θ hB hB hfig
  have hψ : ψ.hom ≫ P.map g ≫ ψ.inv = SkeinCat.homMk k θ (E.toSurface.inclusion hle) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ.inv) hmid).trans hall)
  have hT' := SkeinCat.eq_eqToHom_comp_of_arrow_mk_eq hcast.symm
    (congrArg (SkeinCat.obj k θ) hB.symm) (congrArg (SkeinCat.obj k θ) hB.symm)
  have hφ : φ.hom ≫ P.map g ≫ φ.inv = eqToHom (congrArg (SkeinCat.obj k θ) hB.symm) ≫
      (ψ.hom ≫ P.map g ≫ ψ.inv) ≫ eqToHom (congrArg (SkeinCat.obj k θ) hB) := by
    simp [φ]
  exact hφ.trans ((congrArg (fun z => eqToHom (congrArg (SkeinCat.obj k θ) hB.symm) ≫
    z ≫ eqToHom (congrArg (SkeinCat.obj k θ) hB)) hψ).trans hT'.symm)

end SkeinAlgebra

end RibbonGraphB

end
