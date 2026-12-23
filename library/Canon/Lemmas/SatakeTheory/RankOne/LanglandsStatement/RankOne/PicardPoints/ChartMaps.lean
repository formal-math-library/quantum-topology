import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.OfBundle
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChart.SemilinearMap
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardPoints.SectionMaps

/-!
# Points of a stack of line bundles as bundles on two charts

When the schemes of algebras have models on the two charts of a curve that are natural in the
algebra, morphisms of points are the maps of bundles on the two charts over maps of algebras.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.ChartFamily`: natural models on two charts.
* `AlgebraicGeometry.LineBundleTensor.ChartFamily.pointMap`: the map of bundles of a morphism.

## Main results

* `ChartFamily.ext_of_pointMap`, `ChartFamily.exists_hom_of_semilinearMap`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct
open ClassicalLanglands.Picard SatakeTheory.RankOne.ClassicalLanglands.Picard
open scoped CategoryTheory.Bicategory

namespace SatakeTheory.RankOne

/-- A surjective map sending every scalar multiple to a scalar multiple sends generators to
generators. -/
theorem Submodule.span_image_eq_top_of_semiscalar {A B M N : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] (v : M →+ N)
    (hv : Function.Surjective v) (h : ∀ a : A, ∃ b : B, ∀ x, v (a • x) = b • v x) {s : Set M}
    (hs : Submodule.span A s = ⊤) : Submodule.span B (v '' s) = ⊤ := by
  refine eq_top_iff.2 fun y hy => ?_
  clear hy
  obtain ⟨x, rfl⟩ := hv y
  have hx : x ∈ Submodule.span A s := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨b, hb⟩ := h a
    rw [hb]
    exact Submodule.smul_mem _ b hx

end SatakeTheory.RankOne

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y) (L : Y.Modules) (hL : L.IsInvertible)

/-- Sections generating on the first chart generate the bundle. -/
theorem span_toBundle₀ {s : Set Γ(L, M.U₀)} (hs : Submodule.span Γ(Y, M.U₀) s = ⊤) :
    Submodule.span (R ⊗[k] C.A₀) (M := (M.toBundle L hL).M₀) s = ⊤ :=
  top_unique ((Submodule.span_image_eq_top_of_semiscalar (M := Γ(L, M.U₀)) (N :=
    (M.toBundle L hL).M₀)
    (AddMonoidHom.id Γ(L, M.U₀)) Function.surjective_id
    (fun a => ((M.e₀).surjective a).imp fun b hb x => by subst hb; rfl) hs).ge.trans
      (Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)))

/-- Sections generating on the second chart generate the bundle. -/
theorem span_toBundle₁ {s : Set Γ(L, M.U₁)} (hs : Submodule.span Γ(Y, M.U₁) s = ⊤) :
    Submodule.span (R ⊗[k] C.A₁) (M := (M.toBundle L hL).M₁) s = ⊤ :=
  top_unique ((Submodule.span_image_eq_top_of_semiscalar (M := Γ(L, M.U₁)) (N :=
    (M.toBundle L hL).M₁)
    (AddMonoidHom.id Γ(L, M.U₁)) Function.surjective_id
    (fun a => ((M.e₁).surjective a).imp fun b hb x => by subst hb; rfl) hs).ge.trans
      (Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)))

/-- Generators of the bundle generate the sections on the first chart. -/
theorem span_sections₀ {s : Set (M.toBundle L hL).M₀}
    (hs : Submodule.span (R ⊗[k] C.A₀) s = ⊤) :
    Submodule.span Γ(Y, M.U₀) (M := Γ(L, M.U₀)) s = ⊤ :=
  top_unique ((Submodule.span_image_eq_top_of_semiscalar (M := (M.toBundle L hL).M₀) (N :=
    Γ(L, M.U₀))
    (AddMonoidHom.id Γ(L, M.U₀)) Function.surjective_id
    (fun a => ⟨M.e₀ a, fun _ => rfl⟩) hs).ge.trans
      (Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)))

/-- Generators of the bundle generate the sections on the second chart. -/
theorem span_sections₁ {s : Set (M.toBundle L hL).M₁}
    (hs : Submodule.span (R ⊗[k] C.A₁) s = ⊤) :
    Submodule.span Γ(Y, M.U₁) (M := Γ(L, M.U₁)) s = ⊤ :=
  top_unique ((Submodule.span_image_eq_top_of_semiscalar (M := (M.toBundle L hL).M₁) (N :=
    Γ(L, M.U₁))
    (AddMonoidHom.id Γ(L, M.U₁)) Function.surjective_id
    (fun a => ⟨M.e₁ a, fun _ => rfl⟩) hs).ge.trans
      (Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)))

/-- Generators of the bundle generate the sections on the overlap. -/
theorem span_sections {s : Set (M.toBundle L hL).M}
    (hs : Submodule.span (R ⊗[k] C.A) s = ⊤) :
    Submodule.span Γ(Y, M.U₀ ⊓ M.U₁) (M := Γ(L, M.U₀ ⊓ M.U₁)) s = ⊤ :=
  top_unique ((Submodule.span_image_eq_top_of_semiscalar (M := (M.toBundle L hL).M) (N :=
    Γ(L, M.U₀ ⊓ M.U₁))
    (AddMonoidHom.id Γ(L, M.U₀ ⊓ M.U₁)) Function.surjective_id
    (fun a => ⟨M.e a, fun _ => rfl⟩) hs).ge.trans
      (Submodule.span_mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)))

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve.Model

namespace SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor

open SatakeTheory.RankOne _root_.AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E]

/-- Models on the two charts of a curve of the schemes of all algebras, natural in the algebra. -/
structure ChartFamily (F : E ⥤ Scheme.{u}) (H : CommAlgCat.{u} k ⥤ Eᵒᵖ) (C : TwoChartCurve k)
    where
  /-- The model of the scheme of an algebra. -/
  model : ∀ R : CommAlgCat.{u} k, C.Model R (F.obj (H.obj R).unop)
  preimage_U₀ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S),
    (model S).U₀ ≤ baseMap (F := F) (H := H) f ⁻¹ᵁ (model R).U₀
  preimage_U₁ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S),
    (model S).U₁ ≤ baseMap (F := F) (H := H) f ⁻¹ᵁ (model R).U₁
  appLE_e₀ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : (model S).U₀ ≤ baseMap (F := F) (H := H) f ⁻¹ᵁ (model R).U₀) (z : R ⊗[k] C.A₀),
    (baseMap (F := F) (H := H) f).appLE _ _ h ((model R).e₀ z) =
      (model S).e₀ (TwoChartCurve.paramMap f.hom _ z)
  appLE_e₁ : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : (model S).U₁ ≤ baseMap (F := F) (H := H) f ⁻¹ᵁ (model R).U₁) (z : R ⊗[k] C.A₁),
    (baseMap (F := F) (H := H) f).appLE _ _ h ((model R).e₁ z) =
      (model S).e₁ (TwoChartCurve.paramMap f.hom _ z)
  appLE_e : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S)
    (h : (model S).U₀ ⊓ (model S).U₁ ≤
      baseMap (F := F) (H := H) f ⁻¹ᵁ ((model R).U₀ ⊓ (model R).U₁)) (z : R ⊗[k] C.A),
    (baseMap (F := F) (H := H) f).appLE _ _ h ((model R).e z) =
      (model S).e (TwoChartCurve.paramMap f.hom _ z)

namespace ChartFamily

variable {F : E ⥤ Scheme.{u}} {H : CommAlgCat.{u} k ⥤ Eᵒᵖ} {C : TwoChartCurve k}
  (T : ChartFamily F H C)

theorem preimage_overlap {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    (T.model S).U₀ ⊓ (T.model S).U₁ ≤
      baseMap (F := F) (H := H) f ⁻¹ᵁ ((T.model R).U₀ ⊓ (T.model R).U₁) :=
  inf_le_inf (T.preimage_U₀ f) (T.preimage_U₁ f)

/-- The bundle on two charts of a point. -/
abbrev pointBundle (a : Pseudofunctor.Grothendieck (points F H)) : C.Bundle a.base :=
  (T.model a.base).toBundle a.fiber.of.obj a.fiber.of.property

/-- **The map of bundles on two charts of a morphism of points.** -/
def pointMap {a b : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) :
    TwoChartCurve.Bundle.SemilinearMap φ.base.hom (T.pointBundle a) (T.pointBundle b) where
  map₀ := sectionMap φ (T.preimage_U₀ φ.base)
  map₁ := sectionMap φ (T.preimage_U₁ φ.base)
  map := sectionMap φ (T.preimage_overlap φ.base)
  map_smul₀ z p := (sectionMap_smul φ _ ((T.model a.base).e₀ z) p).trans
    (congrArg (fun r => r • sectionMap φ (T.preimage_U₀ φ.base) p) (T.appLE_e₀ φ.base _ z))
  map_smul₁ z p := (sectionMap_smul φ _ ((T.model a.base).e₁ z) p).trans
    (congrArg (fun r => r • sectionMap φ (T.preimage_U₁ φ.base) p) (T.appLE_e₁ φ.base _ z))
  map_smul z p := (sectionMap_smul φ _ ((T.model a.base).e z) p).trans
    (congrArg (fun r => r • sectionMap φ (T.preimage_overlap φ.base) p) (T.appLE_e φ.base _ z))
  map_ι₀ p := (res_sectionMap φ (T.preimage_U₀ φ.base) (T.preimage_overlap φ.base)
    inf_le_left inf_le_left p).symm
  map_ι₁ p := (res_sectionMap φ (T.preimage_U₁ φ.base) (T.preimage_overlap φ.base)
    inf_le_right inf_le_right p).symm
  span₀ := (T.model b.base).span_toBundle₀ _ _
    (span_range_sectionMap φ (T.model a.base).isAffineOpen₀ (T.model b.base).isAffineOpen₀ _)
  span₁ := (T.model b.base).span_toBundle₁ _ _
    (span_range_sectionMap φ (T.model a.base).isAffineOpen₁ (T.model b.base).isAffineOpen₁ _)

theorem pointMap_map {a b : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) :
    (T.pointMap φ).map = sectionMap φ (T.preimage_overlap φ.base) :=
  rfl

/-- Composites of morphisms of points on the overlap. -/
theorem pointMap_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ b) (ψ : b ⟶ c)
    (x : (T.pointBundle a).M) :
    (T.pointMap (φ ≫ ψ)).map x = (T.pointMap ψ).map ((T.pointMap φ).map x) := by
  have h := sectionMap_comp φ ψ (T.preimage_overlap φ.base) (T.preimage_overlap ψ.base)
    (T.preimage_overlap (φ ≫ ψ).base) x
  rw [T.pointMap_map, T.pointMap_map, T.pointMap_map]
  exact h

/-- **Morphisms over one map of algebras with one map on the overlap are equal.** -/
theorem ext_of_pointMap {a b : Pseudofunctor.Grothendieck (points F H)} {φ ψ : a ⟶ b}
    (hbase : φ.base = ψ.base) (h : ∀ x, (T.pointMap φ).map x = (T.pointMap ψ).map x) : φ = ψ := by
  refine ext_of_sectionMap hbase (T.model a.base).isAffineOpen₀ (T.model a.base).isAffineOpen₁
    (T.model b.base).isAffineOpen₀ (T.model b.base).isAffineOpen₁ (T.model b.base).sup_eq_top
    (T.preimage_U₀ φ.base) (T.preimage_U₀ ψ.base) (T.preimage_U₁ φ.base) (T.preimage_U₁ ψ.base)
    (fun x => ?_) fun x => ?_
  · exact (T.pointBundle b).injective₀ (((T.pointMap φ).map_ι₀ x).symm.trans
      ((h _).trans ((T.pointMap ψ).map_ι₀ x)))
  · exact (T.pointBundle b).injective₁ (((T.pointMap φ).map_ι₁ x).symm.trans
      ((h _).trans ((T.pointMap ψ).map_ι₁ x)))

/-- **Every map of the bundles of two points is that of a morphism.** -/
theorem exists_hom_of_semilinearMap {a b : Pseudofunctor.Grothendieck (points F H)}
    (f : a.base ⟶ b.base)
    (G : TwoChartCurve.Bundle.SemilinearMap f.hom (T.pointBundle a) (T.pointBundle b)) :
    ∃ φ : a ⟶ b, φ.base = f ∧ ∀ x, (T.pointMap φ).map x = G.map x := by
  let g₀ : Γ(a.fiber.of.obj, (T.model a.base).U₀) →+ Γ(b.fiber.of.obj, (T.model b.base).U₀) :=
    G.map₀
  let g₁ : Γ(a.fiber.of.obj, (T.model a.base).U₁) →+ Γ(b.fiber.of.obj, (T.model b.base).U₁) :=
    G.map₁
  let g : Γ(a.fiber.of.obj, (T.model a.base).U₀ ⊓ (T.model a.base).U₁) →+
      Γ(b.fiber.of.obj, (T.model b.base).U₀ ⊓ (T.model b.base).U₁) := G.map
  obtain ⟨φ, hφ, hbase, hmap⟩ := exists_hom_of_sections f
    (T.model a.base).isAffineOpen₀ (T.model a.base).isAffineOpen₁ (T.model a.base).isAffineOpen
    (T.model b.base).isAffineOpen₀ (T.model b.base).isAffineOpen₁ (T.model b.base).isAffineOpen
    (T.model b.base).sup_eq_top (T.preimage_U₀ f) (T.preimage_U₁ f) (T.preimage_overlap f)
    g₀ g₁ g
    (fun r x => by
      obtain ⟨z, rfl⟩ := (T.model a.base).e₀.surjective r
      exact (G.map_smul₀ z x).trans
        (congrArg (fun r => r • g₀ x) (T.appLE_e₀ f (T.preimage_U₀ f) z).symm))
    (fun r x => by
      obtain ⟨z, rfl⟩ := (T.model a.base).e₁.surjective r
      exact (G.map_smul₁ z x).trans
        (congrArg (fun r => r • g₁ x) (T.appLE_e₁ f (T.preimage_U₁ f) z).symm))
    (fun r x => by
      obtain ⟨z, rfl⟩ := (T.model a.base).e.surjective r
      exact (G.map_smul z x).trans
        (congrArg (fun r => r • g x) (T.appLE_e f (T.preimage_overlap f) z).symm))
    G.map_ι₀ G.map_ι₁
    ((T.model b.base).span_sections₀ _ _ G.span₀)
    ((T.model b.base).span_sections₁ _ _ G.span₁)
    ((T.model b.base).span_sections _ _ G.span_range)
  exact ⟨φ, hbase, hmap⟩

/-- **A bundle on two charts with a map to the bundle of a point is, up to isomorphism, that of a
point with a morphism to it.** -/
theorem exists_point_of_semilinearMap {b : Pseudofunctor.Grothendieck (points F H)}
    {R : CommAlgCat.{u} k} (f : R ⟶ b.base) (L : C.Bundle R)
    (G : TwoChartCurve.Bundle.SemilinearMap f.hom L (T.pointBundle b)) :
    ∃ (L₁ : (F.obj (H.obj R).unop).LineBundle)
      (χ : (⟨R, ⟨⟨L₁.1, L₁.2⟩⟩⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ b)
      (e : TwoChartCurve.Bundle.Iso (T.pointBundle ⟨R, ⟨⟨L₁.1, L₁.2⟩⟩⟩) L),
      χ.base = f ∧ ∀ x, (T.pointMap χ).map x = G.map (e.equiv x) := by
  obtain ⟨L₁, hL₁, ⟨e⟩⟩ := (T.model R).exists_toBundle_iso L
  obtain ⟨χ, hb, hm⟩ := T.exists_hom_of_semilinearMap (a := ⟨R, ⟨⟨L₁, hL₁⟩⟩⟩) f
    (G.precompIso e.symm)
  exact ⟨⟨L₁, hL₁⟩, χ, e.symm, hb, hm⟩

end ChartFamily

end SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor
