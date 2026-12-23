import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexedPointsFiltered
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChart.SubalgebraDescent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardPoints.ChartMaps
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Points of a stack of line bundles on two charts descend

When the schemes of algebras have natural models on the two charts of a curve, the line bundles
on them form essentially small groupoids, every line bundle comes from a subalgebra of finite
type, two that do so map to a third, and morphisms into a descended one are determined by their
composites.

## Main results

* `ChartFamily.essentiallySmall_fiber`: small groupoids of points.
* `ChartFamily.exists_descend`, `exists_common_descend`, `eq_of_comp_eq`: descent.
* `ChartFamily.isFiltered_indexedOver`: the descended points of a point over a reduced algebra
  form a filtered category.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct
open ClassicalLanglands.Picard SatakeTheory.RankOne.ClassicalLanglands.Picard DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

/-- The groupoid of points over `R` is essentially small when points with one code in a small type
have a morphism over the identity. -/
theorem essentiallySmall_fiber_of_code {k : Type u} [CommRing k] (N : ClassicalPrestack k)
    (R : CommAlgCat.{u} k) {α : Type u} (P : N.p.Fiber R → α → Prop) (hP : ∀ x, ∃ c, P x c)
    (hhom : ∀ x y c, P x c → P y c →
      ∃ m : x.1 ⟶ y.1, N.p.map m = eqToHom (x.2.trans y.2.symm)) :
    EssentiallySmall.{u} (N.p.Fiber R) := by
  have hiso : ∀ x y c, P x c → P y c → Nonempty (x ≅ y) := fun x y c hx hy => by
    obtain ⟨m, hm⟩ := hhom x y c hx hy
    have : IsIso (N.p.map m) := by rw [hm]; infer_instance
    have := N.isStronglyCocartesian m
    have : IsIso m := Functor.IsStronglyCocartesian.isIso_of_base_isIso N.p (N.p.map m) m
    have h₁ : N.p.IsHomLift (𝟙 R) m := IsHomLift.of_fac _ _ _ x.2 y.2 (by simp [hm])
    have : N.p.IsHomLift (𝟙 R) (asIso m).hom := h₁
    have h₂ := IsHomLift.lift_id_inv N.p R (asIso m)
    exact ⟨⟨⟨m, h₁⟩, ⟨(asIso m).inv, h₂⟩, Functor.Fiber.hom_ext (IsIso.hom_inv_id m),
      Functor.Fiber.hom_ext (IsIso.inv_hom_id m)⟩⟩
  choose codeOf hcode using hP
  have : Small.{u} (Skeleton (N.p.Fiber R)) :=
    small_of_injective (f := fun s => codeOf ((fromSkeleton _).obj s)) fun s t hst => by
      obtain ⟨e⟩ := hiso _ _ _ (hcode ((fromSkeleton _).obj s))
        ((congrArg (P _) hst).mpr (hcode ((fromSkeleton _).obj t)))
      exact skeleton_skeletal _ ⟨(fromSkeleton _).preimageIso e⟩
  exact (essentiallySmall_iff _).2 ⟨this, inferInstance⟩

end SatakeTheory.RankOne.DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor.ChartFamily

open SatakeTheory.RankOne _root_.AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] {F : E ⥤ Scheme.{u}}
  {H : CommAlgCat.{u} k ⥤ Eᵒᵖ} {C : TwoChartCurve k} (T : ChartFamily F H C)

/-- The subalgebras containing finitely many elements and the image of a map from an algebra of
finite type. -/
theorem fg_adjoin_sup_range {A R : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [CommRing R] [Algebra k R] (W : Finset R) (f : A →ₐ[k] R) :
    (Algebra.adjoin k (W : Set R) ⊔ f.range).FG :=
  Subalgebra.FG.sup ⟨W, rfl⟩ ((Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective))

include T in
/-- **Every point comes from a subalgebra of finite type.** -/
theorem exists_descend (y : Pseudofunctor.Grothendieck (points F H)) :
    ∃ (a : Pseudofunctor.Grothendieck (points F H)) (φ : a ⟶ y),
      Algebra.FiniteType k a.base ∧ Function.Injective φ.base := by
  obtain ⟨T₀, hT₀⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (y.base ⊗[k] C.A₀) (T.pointBundle y).M₀).FG)
  obtain ⟨T₁, hT₁⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (y.base ⊗[k] C.A₁) (T.pointBundle y).M₁).FG)
  obtain ⟨W, hW⟩ := (T.pointBundle y).exists_descend_subalgebra T₀ T₀ T₁ T₁ hT₀ hT₀ hT₁ hT₁
  obtain ⟨L', G, -⟩ := hW (Algebra.adjoin k (W : Set y.base)) Algebra.subset_adjoin
  obtain ⟨L₁, χ, -, hχ, -⟩ := T.exists_point_of_semilinearMap
    (R := CommAlgCat.of k (Algebra.adjoin k (W : Set y.base)))
    (CommAlgCat.ofHom (Algebra.adjoin k (W : Set y.base)).val) L' G
  refine ⟨_, χ, (Subalgebra.fg_iff_finiteType _).mp ⟨W, rfl⟩, ?_⟩
  rw [hχ]
  exact Subtype.val_injective

include T in
/-- **Morphisms into a descended point are determined by their composites.** -/
theorem eq_of_comp_eq {y a d : Pseudofunctor.Grothendieck (points F H)} (χ : d ⟶ y)
    (g g' : a ⟶ d) (hχ : Function.Injective χ.base) (h : g ≫ χ = g' ≫ χ) : g = g' := by
  have hbase : g.base ≫ χ.base = g'.base ≫ χ.base :=
    congrArg Pseudofunctor.Grothendieck.Hom.base h
  refine T.ext_of_pointMap (CommAlgCat.hom_ext (AlgHom.ext fun z =>
    hχ (DFunLike.congr_fun (congrArg (·.hom) hbase) z))) fun x => ?_
  refine ((T.pointMap χ).injective hχ).2.2 ?_
  rw [← T.pointMap_comp, ← T.pointMap_comp, h]

include T in
/-- **Two points over algebras of finite type with morphisms to one point map compatibly to a
point over a subalgebra of finite type.** -/
theorem exists_common_descend {y a c : Pseudofunctor.Grothendieck (points F H)} (φ : a ⟶ y)
    (ψ : c ⟶ y) (ha : Algebra.FiniteType k a.base) (hc : Algebra.FiniteType k c.base) :
    ∃ (d : Pseudofunctor.Grothendieck (points F H)) (χ : d ⟶ y) (g : a ⟶ d) (h : c ⟶ d),
      Algebra.FiniteType k d.base ∧ Function.Injective χ.base ∧ g ≫ χ = φ ∧ h ≫ χ = ψ := by
  classical
  obtain ⟨a₀, ha₀⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (a.base ⊗[k] C.A₀) (T.pointBundle a).M₀).FG)
  obtain ⟨a₁, ha₁⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (a.base ⊗[k] C.A₁) (T.pointBundle a).M₁).FG)
  obtain ⟨c₀, hc₀⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (c.base ⊗[k] C.A₀) (T.pointBundle c).M₀).FG)
  obtain ⟨c₁, hc₁⟩ := (Module.Finite.fg_top :
    (⊤ : Submodule (c.base ⊗[k] C.A₁) (T.pointBundle c).M₁).FG)
  obtain ⟨W, hW⟩ := (T.pointBundle y).exists_descend_subalgebra
    (a₀.image (T.pointMap φ).map₀) (c₀.image (T.pointMap ψ).map₀)
    (a₁.image (T.pointMap φ).map₁) (c₁.image (T.pointMap ψ).map₁)
    (by rw [Finset.coe_image]; exact (T.pointMap φ).span_image₀ ha₀)
    (by rw [Finset.coe_image]; exact (T.pointMap ψ).span_image₀ hc₀)
    (by rw [Finset.coe_image]; exact (T.pointMap φ).span_image₁ ha₁)
    (by rw [Finset.coe_image]; exact (T.pointMap ψ).span_image₁ hc₁)
  let S : Subalgebra k y.base :=
    (Algebra.adjoin k (W : Set y.base) ⊔ φ.base.hom.range) ⊔
      (Algebra.adjoin k (W : Set y.base) ⊔ ψ.base.hom.range)
  have hSW : (W : Set y.base) ⊆ S :=
    fun x hx => (le_sup_left.trans le_sup_left : Algebra.adjoin k (W : Set y.base) ≤ S)
      (Algebra.subset_adjoin hx)
  have hφS : ∀ x, φ.base.hom x ∈ S := fun x =>
    (le_sup_right.trans le_sup_left : φ.base.hom.range ≤ S) ⟨x, rfl⟩
  have hψS : ∀ x, ψ.base.hom x ∈ S := fun x =>
    (le_sup_right.trans le_sup_right : ψ.base.hom.range ≤ S) ⟨x, rfl⟩
  obtain ⟨L', G, ⟨hTa, hTc⟩, ⟨hTa₁, hTc₁⟩, ⟨hsa, hsc⟩, hsa₁, hsc₁⟩ := hW S hSW
  rw [Finset.coe_image] at hTa hTc hTa₁ hTc₁ hsa hsc hsa₁ hsc₁
  obtain ⟨Ψa, hΨa⟩ := (T.pointMap φ).exists_factor (j := S.val) Subtype.val_injective
    (τ := φ.base.hom.codRestrict S hφS) (AlgHom.ext fun _ => rfl) G ha₀ ha₁
    (fun x hx => hTa ⟨x, hx, rfl⟩) (fun x hx => hTa₁ ⟨x, hx, rfl⟩) hsa hsa₁
  obtain ⟨Ψc, hΨc⟩ := (T.pointMap ψ).exists_factor (j := S.val) Subtype.val_injective
    (τ := ψ.base.hom.codRestrict S hψS) (AlgHom.ext fun _ => rfl) G hc₀ hc₁
    (fun x hx => hTc ⟨x, hx, rfl⟩) (fun x hx => hTc₁ ⟨x, hx, rfl⟩) hsc hsc₁
  obtain ⟨L₁, χ, e, hχ, hχm⟩ := T.exists_point_of_semilinearMap (R := CommAlgCat.of k S)
    (CommAlgCat.ofHom S.val) L' G
  obtain ⟨g, hg, hgm⟩ := T.exists_hom_of_semilinearMap (a := a) (b := ⟨CommAlgCat.of k S, _⟩)
    (CommAlgCat.ofHom (φ.base.hom.codRestrict S hφS)) (Ψa.postcompIso e.symm)
  obtain ⟨h, hh, hhm⟩ := T.exists_hom_of_semilinearMap (a := c) (b := ⟨CommAlgCat.of k S, _⟩)
    (CommAlgCat.ofHom (ψ.base.hom.codRestrict S hψS)) (Ψc.postcompIso e.symm)
  refine ⟨_, χ, g, h, ?_, ?_, ?_, ?_⟩
  · exact (Subalgebra.fg_iff_finiteType _).mp
      ((fg_adjoin_sup_range W φ.base.hom).sup (fg_adjoin_sup_range W ψ.base.hom))
  · rw [hχ]
    exact Subtype.val_injective
  · refine T.ext_of_pointMap ?_ fun x => ?_
    · change g.base ≫ χ.base = φ.base
      rw [hg, hχ]
      rfl
    · rw [T.pointMap_comp, hgm, hχm, ← hΨa]
      exact congrArg G.map (e.equiv.apply_symm_apply (Ψa.map x))
  · refine T.ext_of_pointMap ?_ fun x => ?_
    · change h.base ≫ χ.base = ψ.base
      rw [hh, hχ]
      rfl
    · rw [T.pointMap_comp, hhm, hχm, ← hΨc]
      exact congrArg G.map (e.equiv.apply_symm_apply (Ψc.map x))

variable (hΦ : ∀ R, IsGroupoid ((points F H).obj R))

omit hΦ in
include T in
/-- Line bundles over one algebra are classified up to isomorphism by the relations of generators
on the two charts. -/
theorem exists_code (R : CommAlgCat.{u} k) :
    ∃ code : (points F H).obj ⟨R⟩ →
        (Σ (n₀ n₁ : ℕ), Submodule (R ⊗[k] C.A) (Fin n₀ ⊕ Fin n₁ → R ⊗[k] C.A)),
      ∀ v w, code v = code w →
        ∃ m : (⟨R, v⟩ : Pseudofunctor.Grothendieck (points F H)) ⟶ ⟨R, w⟩, m.base = 𝟙 R := by
  have hex : ∀ v : (points F H).obj ⟨R⟩, ∃ c : Σ (n₀ n₁ : ℕ),
      Submodule (R ⊗[k] C.A) (Fin n₀ ⊕ Fin n₁ → R ⊗[k] C.A),
      ∃ (x₀ : Fin c.1 → (T.pointBundle ⟨R, v⟩).M₀) (x₁ : Fin c.2.1 → (T.pointBundle ⟨R, v⟩).M₁),
        Submodule.span (R ⊗[k] C.A₀) (Set.range x₀) = ⊤ ∧
        Submodule.span (R ⊗[k] C.A₁) (Set.range x₁) = ⊤ ∧
        LinearMap.ker ((T.pointBundle ⟨R, v⟩).overlapCombination x₀ x₁) = c.2.2 := fun v => by
    obtain ⟨n₀, x₀, h₀⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (Module.Finite.fg_top : (⊤ : Submodule (R ⊗[k] C.A₀) (T.pointBundle ⟨R, v⟩).M₀).FG)
    obtain ⟨n₁, x₁, h₁⟩ := Submodule.fg_iff_exists_fin_generating_family.1
      (Module.Finite.fg_top : (⊤ : Submodule (R ⊗[k] C.A₁) (T.pointBundle ⟨R, v⟩).M₁).FG)
    exact ⟨⟨n₀, n₁, LinearMap.ker ((T.pointBundle ⟨R, v⟩).overlapCombination x₀ x₁)⟩, x₀, x₁, h₀,
      h₁, rfl⟩
  choose code hcode using hex
  refine ⟨code, fun v w h => ?_⟩
  obtain ⟨x₀, x₁, hx₀, hx₁, hx⟩ := hcode v
  have hw := hcode w
  rw [← h] at hw
  obtain ⟨y₀, y₁, hy₀, hy₁, hy⟩ := hw
  obtain ⟨G⟩ := TwoChartCurve.Bundle.exists_semilinearMap_of_ker_eq hx₀ hx₁ hy₀ hy₁
    (hx.trans hy.symm)
  obtain ⟨m, hm, -⟩ := T.exists_hom_of_semilinearMap (a := ⟨R, v⟩) (b := ⟨R, w⟩) (𝟙 R) G
  exact ⟨m, hm⟩

include T in
/-- **The points over an algebra form an essentially small groupoid.** -/
theorem essentiallySmall_fiber (R : CommAlgCat.{u} k) :
    EssentiallySmall.{u} ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).p.Fiber R) := by
  obtain ⟨code, hcode⟩ := T.exists_code R
  refine DerivedGeometry.ClassicalPrestack.essentiallySmall_fiber_of_code _ R
    (α := Σ (n₀ n₁ : ℕ), Submodule (R ⊗[k] C.A) (Fin n₀ ⊕ Fin n₁ → R ⊗[k] C.A))
    (fun x c => ∃ (v : (points F H).obj ⟨R⟩) (_ : x.1 = ⟨R, v⟩), code v = c) ?_ ?_
  · rintro ⟨⟨R', v⟩, hR⟩
    change R' = R at hR
    subst hR
    exact ⟨code v, v, rfl, rfl⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ c ⟨v, e, hv⟩ ⟨w, e', hw⟩
    dsimp only at e e'
    subst e e'
    obtain ⟨m, hm⟩ := hcode v w (hv.trans hw.symm)
    exact ⟨m, by rw [eqToHom_refl]; exact hm⟩

include T in
/-- **The points with a morphism to a point over a reduced algebra form a filtered category.** -/
theorem isFiltered_indexedOver (y : (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).obj)
    [_root_.IsReduced ((ClassicalPrestack.ofPseudofunctor (points F H) hΦ).p.obj y)] :
    IsFiltered (ReducedPoints.IndexedOver
      (ClassicalPrestack.ofPseudofunctor (points F H) hΦ).p y) :=
  ReducedPoints.isFiltered_indexedOver _ (T.exists_descend y)
    (fun φ ψ ha hc _ _ => T.exists_common_descend φ ψ ha hc)
    fun χ g g' hχ h => T.eq_of_comp_eq χ g g' hχ h

end SatakeTheory.RankOne.AlgebraicGeometry.LineBundleTensor.ChartFamily
