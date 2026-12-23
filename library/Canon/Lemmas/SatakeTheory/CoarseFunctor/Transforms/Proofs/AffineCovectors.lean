import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.CovectorTransport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedOnProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothHits

/-!
# Covectors on the spectrum of a chart

A covector at a point of a prestack to which a chart maps gives a covector on the spectrum of the
chart.  If the first is characteristic for a crystal, the second is characteristic for the inverse
image of the crystal.

## Main definitions and results

* `SatakeTheory.Transforms.isFormallySmooth_pointPrestack`: the map from the spectrum of a chart.
* `SatakeTheory.Transforms.homCovector`: the covector on the spectrum.
* `SatakeTheory.Transforms.toFun_eq_of_isExtension`: its extensions to larger fields.
* `SatakeTheory.Transforms.isCharacteristic_homCovector`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor
open AlgebraicGeometry (algSpec)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {b x y : X.obj}

/-- The values of the map from the spectrum of a point. -/
theorem exists_hom_universalPoint (b : X.obj) :
    ∃ μ : b ⟶ (pointPrestack b).obj (universalPoint (X.p.obj b)), ∀ w,
      imageMap (pointPrestack b) (μ ≫ (pointPrestack b).map (universalHom w)) =
        (universalHom w).1 := by
  obtain ⟨μ, hμ⟩ := exists_hom_pointPrestack b (universalPoint (X.p.obj b))
  rw [universalHom_universalPoint] at hμ
  exact ⟨μ, fun w => (imageMap_map _ μ (universalHom w)).trans
    ((congrArg (· ≫ _) hμ).trans (Category.id_comp _))⟩

/-- The point of the spectrum of a chart given by a map from the chart. -/
abbrev homPoint (g : b ⟶ x) : (affinePoints (X.p.obj b)).obj :=
  (affineMap (X.p.map g)).obj (universalPoint (X.p.obj x))

/-- A point that lifts along thickenings gives a formally smooth map from its affine scheme. -/
theorem isFormallySmooth_pointPrestack (hb : X.HasInfinitesimalLifting b) :
    IsFormallySmooth (pointPrestack b) := by
  intro w₀ x p hp
  let F := pointPrestack b
  obtain ⟨μ, key⟩ := exists_hom_universalPoint b
  obtain ⟨g, hg⟩ := hb p hp.1 hp.2 (μ ≫ F.map (universalHom w₀))
  let w := homPoint g
  have hw := key w
  rw [universalHom_affineMap] at hw
  obtain ⟨f, hf', hf⟩ := (affinePoints (X.p.obj b)).exists_factor (universalHom w) (universalHom w₀)
    (X.p.map p ≫ eqToHom (F.w_obj w₀)) (by
      refine (key w₀).symm.trans ((congrArg (X.p.map · ≫ _) hg.symm).trans ?_)
      rw [X.p.map_comp, Category.assoc]
      exact congrArg (· ≫ _) (universalHom_affineMap (X.p.map g)).symm)
  obtain ⟨j, hj, hj'⟩ :=
    X.exists_factor (μ ≫ F.map (universalHom w)) g (eqToHom (F.w_obj w)) hw.symm
  have : IsIso (X.p.map j) := hj ▸ (eqToIso (F.w_obj w)).isIso_hom
  have := isIso_of_isIso_map j
  refine ⟨w, f, asIso j, X.hom_ext_of_factor (μ ≫ F.map (universalHom w)) ?_ ?_⟩
  · refine (X.p.map_comp j p).trans ((congrArg (· ≫ _) hj).trans (Eq.trans ?_
      (map_map_eq F f).symm))
    rw [hf']
    exact congrArg (eqToHom (F.w_obj w) ≫ ·) ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (eqToIso (F.w_obj w₀)).hom_inv_id.symm).trans (Category.assoc _ _ _).symm))
  · rw [asIso_hom, ← Category.assoc, hj', hg, Category.assoc, ← F.map_comp, hf]

/-- Tangent vectors of a spectrum at a point in terms of the algebra. -/
def homTangent (g : b ⟶ x) {z : (affinePoints (X.p.obj b)).obj} (f : z ⟶ homPoint g)
    (D : tangentVectors ((affinePoints (X.p.obj b)).p.map f).hom) :
    tangentVectors (X.p.map g).hom :=
  ⟨D.1 ∘ₗ (universalHom z).1.hom.toLinearMap, by
    have h := comp_mem_tangentVectors (universalHom z) f D.2
    rw [universalHom_comp] at h
    rw [← universalHom_affineMap (X.p.map g)]
    exact h⟩

/-- **A covector on the spectrum of a chart** that maps to a point with a covector. -/
def homCovector (g : b ⟶ x) (ζ : Covector x) : Covector (homPoint g) where
  toFun _ f :=
    { toFun := fun D => ζ.toFun g (homTangent g f D)
      map_add' := fun D E => map_add (ζ.toFun g) (homTangent g f D) (homTangent g f E)
      map_smul' := fun (a : X.p.obj x) D => map_smul (ζ.toFun g) a (homTangent g f D) }
  map_comp z z' m f D := by
    refine congrArg (ζ.toFun g) (Subtype.ext (LinearMap.ext fun a => congrArg D.1 ?_))
    exact AlgHom.congr_fun (congrArg (fun f => CommAlgCat.Hom.hom f.1) (universalHom_comp m)) a

/-- Covectors on the spectrum of a chart extend with the given ones. -/
theorem isExtension_homCovector {g : b ⟶ x} {m : x ⟶ y} {ζ : Covector x} {ζ' : Covector y}
    (h : ζ.IsExtension m ζ') {f : homPoint g ⟶ homPoint (g ≫ m)} (hf : f.1 = X.p.map m) :
    (homCovector g ζ).IsExtension f (homCovector (g ≫ m) ζ') := by
  intro z g' D E hE
  have hf' : (affinePoints (X.p.obj b)).p.map f = X.p.map m := hf
  refine (h g (homTangent g g' D) (homTangent (g ≫ m) (g' ≫ f) E) fun a => ?_).trans
    (congrArg (fun φ => CommAlgCat.Hom.hom φ _) hf').symm
  exact (hE _).trans (congrArg (fun φ => CommAlgCat.Hom.hom φ _) hf')

variable [Algebra.Smooth k (X.p.obj b)]

/-- **Values of extensions** of a covector on the spectrum of a chart. -/
theorem toFun_eq_of_isExtension {g : b ⟶ x} (hx : IsField (X.p.obj x)) {ζ : Covector x}
    {z : (affinePoints (X.p.obj b)).obj} (hz : IsField z.1) {m : homPoint g ⟶ z} {ξ : Covector z}
    (hξ : (homCovector g ζ).IsExtension m ξ) {e : x ⟶ y} {ζ' : Covector y}
    (hζ : ζ.IsExtension e ζ') {κ : z.1 ⟶ X.p.obj y} (hκ : m.1 ≫ κ = X.p.map e)
    (D : tangentVectors ((affinePoints (X.p.obj b)).p.map (universalHom z)).hom)
    (E : tangentVectors (X.p.map (g ≫ e)).hom) (hE : ∀ a, E.1 a = κ.hom (D.1 a)) :
    ζ'.toFun (g ≫ e) E = κ.hom (ξ.toFun (universalHom z) D) := by
  have hC : Algebra.Smooth k ((affinePoints (X.p.obj b)).p.obj (universalPoint (X.p.obj b))) := ‹_›
  have hP := hasFibreProducts_schemePoints ((algSpec (.of k)).obj (.op (X.p.obj b)))
  have hl := hasInfinitesimalLifting_universalPoint (X.p.obj b)
  have hu : (universalHom z).1 ≫ κ = (universalHom (homPoint (g ≫ e))).1 := by
    rw [universalHom_affineMap, X.p.map_comp, ← hκ, ← universalHom_comp m,
      ← universalHom_affineMap (X.p.map g)]
    exact Category.assoc _ _ _
  obtain ⟨f, hf, hf'⟩ := (affinePoints (X.p.obj b)).exists_factor (universalHom z)
    (universalHom (homPoint (g ≫ e))) κ hu.symm
  obtain ⟨ξ', hξ'⟩ := Covector.exists_isExtension hP hl (universalHom z) hz f ξ
  have h₁ := (hξ.comp hξ').unique hP hl (universalHom (homPoint g)) hx
    (isExtension_homCovector hζ ((congrArg (m.1 ≫ ·) hf).trans hκ))
  have hE' : E.1 ∈ tangentVectors ((affinePoints (X.p.obj b)).p.map (universalHom z ≫ f)).hom := by
    rw [hf']
    exact (congrArg (fun φ : X.p.obj b ⟶ X.p.obj y => E.1 ∈ tangentVectors φ.hom)
      (universalHom_affineMap (X.p.map (g ≫ e)))).mpr E.2
  have h₂ := hξ' (universalHom z) D ⟨E.1, hE'⟩ fun a => (hE a).trans
    (congrArg (fun φ => CommAlgCat.Hom.hom φ _) hf).symm
  have h₃ : homTangent (g ≫ e) (universalHom z ≫ f) ⟨E.1, hE'⟩ = E := by
    refine Subtype.ext (LinearMap.ext fun a => congrArg E.1 ?_)
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (universalHom_universalPoint _)) a
  rw [h₁] at h₂
  refine (congrArg (ζ'.toFun (g ≫ e)) h₃).symm.trans (h₂.trans ?_)
  exact congrArg (fun φ => CommAlgCat.Hom.hom φ _) hf

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Characteristic covectors** give characteristic covectors on the spectrum of a chart. -/
theorem isCharacteristic_homCovector (hX : X.HasFibreProducts) (hb : X.HasInfinitesimalLifting b)
    {g : b ⟶ x} (hx : IsField (X.p.obj x)) [IsDomain (X.p.obj x)]
    [IsDomain ((affinePoints (X.p.obj b)).p.obj (homPoint g))] {A : Type u} [CommRing A]
    [Algebra k A] [IsNoetherianRing A] {M : Crystals X} {α : A →ₐ[k] End M}
    {χ : A →ₐ[k] X.p.obj x} {ζ : Covector x} (h : Crystals.IsCharacteristic α χ ζ) :
    Crystals.IsCharacteristic (x := homPoint g)
      (mapAction (Crystals.pull (pointPrestack b)) α) χ (homCovector g ζ) := by
  let F := pointPrestack b
  let y := homPoint g
  obtain ⟨μ, key⟩ := exists_hom_universalPoint b
  have hy := key y
  rw [universalHom_affineMap] at hy
  obtain ⟨θ, hθ, hθ'⟩ := X.exists_factor g (μ ≫ F.map (universalHom y)) (eqToHom (F.w_obj y).symm)
    ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
      (eqToIso (F.w_obj y)).hom_inv_id.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (eqToIso (F.w_obj y)).inv) hy))))
  obtain ⟨ζ', hζ'⟩ := Covector.exists_isExtension hX hb g hx θ ζ
  have hFy : IsField (X.p.obj (F.obj y)) := MulEquiv.isField hx (algebraIso F y).toMulEquiv
  have := hFy.isDomain
  have hS : AlgebraicGeometry.Smooth ((algSpec (.of k)).obj (.op (X.p.obj b))).hom :=
    (smooth_iff_algSpec _).1 ‹_›
  have hχ : (algebraIso F y).symm.toAlgHom.comp χ = (X.p.map θ).hom.comp χ :=
    AlgHom.ext fun a => (congrArg (fun φ => CommAlgCat.Hom.hom φ (χ a)) hθ).symm
  have h₁ : Crystals.IsCharacteristic (x := y) (mapAction (Crystals.pull F) α) χ
      (ζ'.pullback F) :=
    (isCharacteristic_pullback_iff (isFormallySmooth_pointPrestack hb)
      (hasFibreProducts_schemePoints _) hX (x := y) hx (hasChartAt_schemePoints hx)).2
        (hχ ▸ h.of_isExtension hx hζ')
  convert h₁
  refine Covector.toFun_injective (funext fun z => funext fun f => LinearMap.ext fun D => ?_)
  have hf : g ≫ θ = (μ ≫ F.map (universalHom z)) ≫ F.map f := hθ'.trans
    ((congrArg (μ ≫ F.map ·) (universalHom_comp f)).symm.trans
      ((congrArg (μ ≫ ·) (F.map_comp _ f)).trans (Category.assoc _ _ _).symm))
  let T := homTangent g f D
  let E : tangentVectors (X.p.map (g ≫ θ)).hom :=
    ⟨(X.p.map θ).hom.toLinearMap ∘ₗ T.1, fun a b => by simp [T.2 a b]⟩
  have hid (a) : algebraIso F y ((X.p.map θ).hom a) = a :=
    (congrArg (fun φ => algebraIso F y (CommAlgCat.Hom.hom φ a)) hθ).trans
      ((algebraIso F y).apply_symm_apply a)
  have hE (a) : algebraIso F y (E.1 a) = D.1 ((imageMap F (μ ≫ F.map (universalHom z))).hom a) :=
    (hid _).trans (congrArg (fun φ => D.1 (CommAlgCat.Hom.hom φ a)) (key z)).symm
  refine Eq.trans ?_ (Covector.toFun_pullback F f (μ ≫ F.map (universalHom z)) ζ' D
    ⟨E.1, by rw [← hf]; exact E.2⟩ hE).symm
  exact ((congrArg (algebraIso F y) ((Covector.toFun_congr ζ' hf.symm rfl).trans
    (hζ' g T E fun _ => rfl))).trans (hid _)).symm

end SatakeTheory.Transforms

end
