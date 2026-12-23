import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.OffPoints
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FramedSlice
import Canon.Lemmas.SatakeTheory.PairAtlas.PointedCover

/-!
# Charts of a curve off a point

Two charts at a point of a curve give two charts of the complement of the point: the first one, and
the second one without the point. Their products with an affine scheme cover the complement of the
graph of the point.

## Main result

* `SatakeTheory.PointedCover.exists_offCharts`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry BunUnipotent
open BunUnipotent.Cospan ClassicalLanglands AlgebraicGeometry.SplitTorus
open BeilinsonDrinfeldGrassmannian ClassicalLanglands.CurveBridge

namespace BunUnipotent

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))} {R₀ R₁ R : CommAlgCat.{u} k}

/-- Charts that meet in a chart do so in the products. -/
theorem isPullback_chartIncl_chartIncl {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R} {j₀ : affineBase R₀ ⟶ C}
    {j₁ : affineBase R₁ ⟶ C} (h : IsPullback (affineMap a₀) (affineMap a₁) j₀ j₁)
    (A : CommAlgCat.{u} k) : IsPullback (affineMap ((chartMap a₀).app A))
      (affineMap ((chartMap a₁).app A)) (chartIncl j₀ A) (chartIncl j₁ A) := by
  refine IsPullback.of_bot ?_ (by rw [chartMap_chartIncl, chartMap_chartIncl, h.w])
    (isPullback_chartIncl j₁ A)
  have h₁ : IsPullback (affineMap ((chartMap a₀).app A)) (affineMap (chartLeft R A))
      (affineMap (chartLeft R₀ A)) (affineMap a₀) :=
    IsPullback.of_right (by rw [chartMap_chartIncl]; exact isPullback_chartIncl _ A)
      (by rw [← affineMap_comp, ← affineMap_comp, chartLeft_chartMap]) (isPullback_chartIncl j₀ A)
  rw [chartIncl_fst, ← affineMap_comp, chartLeft_chartMap, affineMap_comp]
  exact h₁.paste_vert h

end BunUnipotent

namespace SatakeTheory.PointedCover

open SatakeTheory.HeckeSlices

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {x : specOver (.of k k) ⟶ X} {A : CommAlgCat.{u} k} (f : CommAlgCat.of k k →ₐ[k] A)

theorem mem_graphsComplementOpens_iff {y : (X ⊗ specOver A).left} :
    y ∈ graphsComplementOpens (paramTuple (oneTuple x) f) ↔
      (fst X (specOver A)).left y ∉ Set.range x.left := by
  have h : IsPullback (lift (algHomEquivSpec f ≫ x) (𝟙 (specOver A))) (algHomEquivSpec f)
      (fst X (specOver A)) x := by
    refine ⟨⟨lift_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd _ _) (fun s => ?_)
      (fun s => CoarseFunctor.hom_ground_ext _ _) fun s m hm _ => ?_⟩⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← Category.assoc, s.condition]
        exact congrArg (· ≫ x) (CoarseFunctor.hom_ground_ext _ _)
      · rw [Category.assoc, lift_snd, Category.comp_id]
    · rw [← hm, Category.assoc, lift_snd, Category.comp_id]
  have h' : IsPullback _ (algHomEquivSpec f).left (fst X (specOver A)).left x.left :=
    h.map (Over.forget _)
  refine (mem_graphsComplementOpens _ _).trans ⟨fun hy ⟨z, hz⟩ => ?_, fun hy _ ⟨z, hz⟩ => ?_⟩
  · obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback h' y z hz.symm
    exact hy ⟨⟩ ⟨w, hw⟩
  · exact hy ⟨_, (congr($(h'.w) z)).symm.trans (congrArg _ hz)⟩

variable (D : PointedCover x)

/-- The second chart without the point. -/
abbrev offChart : X.left.Opens := X.left.basicOpen D.coordinate

omit [IsSeparated X.hom] in
theorem isAffineOpen_offChart : IsAffineOpen D.offChart :=
  D.isAffineOpen₁.basicOpen _

omit [IsSeparated X.hom] in
theorem inf_le_offChart : D.U₀ ⊓ D.U₁ ≤ D.offChart := fun y hy ↦ by
  by_contra h
  obtain ⟨p, rfl⟩ := (D.notMem_basicOpen_iff y hy.2).1 h
  exact D.notMem p hy.1

/-- The restriction to the second chart without the point. -/
abbrev toOff : D.R₁ ⟶ chartAlg X.hom D.offChart :=
  chartAlgRes X.hom (X.left.basicOpen_le _)

/-- The restriction from the second chart without the point. -/
abbrev offRes : chartAlg X.hom D.offChart ⟶ D.R :=
  chartAlgRes X.hom D.inf_le_offChart

omit [IsSeparated X.hom] in
theorem toOff_offRes : D.toOff ≫ D.offRes = D.a₁ := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)
  exact (ConcreteCategory.congr_hom (X.left.presheaf.map_comp _ _) a).symm

omit [IsSeparated X.hom] in
/-- The first chart and the second one without the point. -/
theorem isPullback_offRes : IsPullback (affineMap D.a₀) (affineMap D.offRes)
    (chartι D.isAffineOpen₀) (chartι D.isAffineOpen_offChart) := by
  have key {W : X.left.Opens} (hW : IsAffineOpen W) (e : W = D.U₀ ⊓ D.offChart) :
      IsPullback (chartRes (e.le.trans inf_le_left)) (chartRes (e.le.trans inf_le_right))
        (chartι D.isAffineOpen₀) (chartι D.isAffineOpen_offChart) := by
    subst e
    exact isPullback_chartι _ _ hW
  exact key (D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t)
    (le_antisymm (le_inf inf_le_left D.inf_le_offChart)
      (inf_le_inf_left _ (X.left.basicOpen_le _)))

/-- **The charts off the point.** -/
theorem exists_offCharts :
    ∃ (j₀ : affineBase ((chartFunctor D.R₀).obj A) ⟶ graphsComplement (paramTuple (oneTuple x) f))
      (j₁ : affineBase ((chartFunctor (chartAlg X.hom D.offChart)).obj A) ⟶ _),
      j₀ ≫ graphsComplementι _ = chartIncl (chartι D.isAffineOpen₀) A ∧
      j₁ ≫ graphsComplementι _ = chartIncl (chartι D.isAffineOpen_offChart) A ∧
      IsOpenPair j₀ j₁ ∧
      IsPullback (affineMap ((chartMap D.a₀).app A)) (affineMap ((chartMap D.offRes).app A))
        j₀ j₁ := by
  let m := graphsComplementι (paramTuple (oneTuple x) f)
  have hm : IsOpenImmersion m.left := inferInstanceAs (IsOpenImmersion (graphsComplementι _).left)
  have key {U : X.left.Opens} (hU : IsAffineOpen U) (h : ∀ p, x.left p ∉ U) :
      ∃ j : affineBase ((chartFunctor (chartAlg X.hom U)).obj A) ⟶ graphsComplement _,
        j ≫ m = chartIncl (chartι hU) A ∧ IsOpenImmersion j.left ∧
          ∀ y, (fst X (specOver A)).left (m.left y) ∈ U → ∃ z, j.left z = y := by
    have h₁ := (isPullback_chartIncl (R := chartAlg X.hom U) (chartι hU) A).map (Over.forget _)
    generalize chartIncl (R := chartAlg X.hom U) (chartι hU) A = c at h₁ ⊢
    have h₀ (t) : (c ≫ fst X (specOver A)).left t ∉ Set.range x.left := fun ⟨p, hp⟩ ↦
      h p (hp ▸ hU.range_fromSpec.le ⟨_, (congr($(h₁.w) t)).symm⟩)
    obtain ⟨j, rfl⟩ := CoarseFunctor.exists_lift_graphsComplement c fun p ↦
      (mem_graphsComplementOpens_iff f).2 (h₀ p)
    have h₂ : IsOpenImmersion (j ≫ m).left :=
      MorphismProperty.of_isPullback h₁.flip hU.isOpenImmersion_fromSpec
    refine ⟨j, rfl, @IsOpenImmersion.of_comp _ _ _ j.left m.left hm h₂, fun y hy ↦ ?_⟩
    obtain ⟨w, hw⟩ := hU.range_fromSpec.ge hy
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback h₁ (m.left y) w hw.symm
    exact ⟨z, m.left.isOpenEmbedding.injective hz⟩
  obtain ⟨j₀, h₀, ho₀, hy₀⟩ := key D.isAffineOpen₀ D.notMem
  obtain ⟨j₁, h₁, ho₁, hy₁⟩ := key D.isAffineOpen_offChart fun p hp ↦
    (D.notMem_basicOpen_iff _ (X.left.basicOpen_le _ hp)).2 ⟨p, rfl⟩ hp
  refine ⟨j₀, j₁, h₀, h₁, ⟨ho₀, ho₁, fun y ↦ ?_⟩, ?_⟩
  · refine (D.sup_eq_top.ge (Set.mem_univ ((fst X (specOver A)).left (m.left y)))).imp (hy₀ y)
      fun hy ↦ hy₁ y ?_
    by_contra h
    exact (mem_graphsComplementOpens_iff f).1 y.2 ((D.notMem_basicOpen_iff _ hy).1 h)
  · have h := isPullback_chartIncl_chartIncl D.isPullback_offRes A
    exact ⟨⟨(cancel_mono m).1 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₀).trans
      (h.w.trans ((congrArg (_ ≫ ·) h₁).symm.trans (Category.assoc _ _ _).symm))))⟩,
      ⟨PullbackCone.isLimitOfFactors _ _ m j₀ j₁ h₀ h₁ _ h.isLimit⟩⟩

end SatakeTheory.PointedCover

end
