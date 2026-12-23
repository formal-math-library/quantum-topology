import Canon.Lemmas.ClassicalLanglands.BunUnipotent.CurveTwoCharts
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.FlatCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Thickening

/-!
# Two charts of a curve as an open and a disc

Two charts that cover a curve are, with parameters, a cover by an open and a disc with gluing
charts, so that covectors of the stack of bundles have residue forms on their intersection.

## Main definitions

* `SatakeTheory.CoarseFunctor.chartCover`: the cover with the second chart in the place of the disc.
* `SatakeTheory.CoarseFunctor.chartCoverMap`: its maps, for maps of the parameters.

## Main result

* `ClassicalLanglands.CurveBridge.hasGlueCharts_chartι`: the gluing charts of the curve.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SplitTorus BunUnipotent BunUnipotent.Cospan
open ClassicalLanglands.CurveBridge LanglandsStatement BeilinsonDrinfeldGrassmannian
open ClassicalLanglands.Picard (TwoChartCover)

/-- An open that meets an affine chart where a function is invertible meets it in the spectrum of a
localisation. -/
theorem BeilinsonDrinfeldGrassmannian.exists_isPullback_specInclusion {k S T : Type u} [Field k]
    [CommRing S] [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (f : S) [IsLocalization.Away f T] {Y U : Over (Spec (CommRingCat.of k))} {j : U ⟶ Y}
    [IsOpenImmersion j.left] (c : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y)
    (h : ∀ p : PrimeSpectrum S, c.left p ∈ Set.range j.left ↔ p ∈ PrimeSpectrum.basicOpen f) :
    ∃ v, IsPullback v (specInclusion k S T) j c := by
  have : IsOpenImmersion (specInclusion k S T).left :=
    IsOpenImmersion.of_isLocalization (R := S) (S := T) f
  have hr : ∀ p, p ∈ Set.range (specInclusion k S T).left ↔ c.left p ∈ Set.range j.left :=
    fun p ↦ (Set.ext_iff.1 (PrimeSpectrum.localization_away_comap_range T f) p).trans (h p).symm
  have hv := IsOpenImmersion.lift_fac j.left (specInclusion k S T ≫ c).left
    (by rintro _ ⟨q, rfl⟩; exact (hr _).1 ⟨q, rfl⟩)
  exact ⟨Over.homMk _ ((congrArg _ (Over.w j)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Y.hom) hv).trans (Over.w (specInclusion k S T ≫ c))))),
    (isPullback_of_preimage (Over.OverMorphism.ext hv.symm) fun p q hq ↦ (hr p).2 ⟨q, hq⟩).flip⟩

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The part of an affine open in another one, where a function is invertible. -/
theorem mem_range_chartι_iff {V W : X.left.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    {g : Γ(X.left, W)} (h : W ⊓ V = X.left.basicOpen g) (p : PrimeSpectrum Γ(X.left, W)) :
    (chartι hW).left p ∈ Set.range (chartι hV).left ↔ p ∈ PrimeSpectrum.basicOpen g := by
  have hp : p ∈ hW.fromSpec ⁻¹ᵁ X.left.basicOpen g ↔ p ∈ PrimeSpectrum.basicOpen g := by
    rw [hW.fromSpec_preimage_basicOpen]
    rfl
  rw [← h] at hp
  exact ((Set.ext_iff.1 hV.range_fromSpec _).trans
    (and_iff_right (hW.range_fromSpec.subset ⟨p, rfl⟩)).symm).trans hp

/-- **Two affine opens that cover a curve have gluing charts** if they meet where a function is
invertible. -/
theorem hasGlueCharts_chartι [IsSmoothProjectiveCurve X.hom] {U₀ U₁ : X.left.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (h : U₀ ⊔ U₁ = ⊤) (hU : Nonempty ↑(U₀ ⊓ U₁))
    {t : Γ(X.left, U₀)} (ht : X.left.basicOpen t = U₀ ⊓ U₁) {s : Γ(X.left, U₁)}
    (hs : X.left.basicOpen s = U₀ ⊓ U₁) : HasGlueCharts (chartι h₀) (chartι h₁) := by
  have := isIntegral X.hom
  have i₀ : IsOpenImmersion (chartι h₀).left := h₀.isOpenImmersion_fromSpec
  have i₁ : IsOpenImmersion (chartι h₁).left := h₁.isOpenImmersion_fromSpec
  refine ⟨i₀, fun O y hy ↦ ?_⟩
  obtain hy' | hy' : y ∈ U₀ ⊔ U₁ := h ▸ trivial
  · obtain ⟨W, hW, hyW, hWO⟩ := exists_isAffineOpen_mem_and_subset (U := O ⊓ U₀) ⟨hy, hy'⟩
    have hW₀ : W ≤ U₀ := hWO.trans inf_le_right
    let _ := (constants X.hom W).toAlgebra
    let t := X.left.presheaf.map (homOfLE hW₀).op t
    obtain ⟨v, hv⟩ := exists_isPullback_specInclusion (k := k)
      (T := Localization.Away (1 : Γ(X.left, W))) 1 (chartι hW) (mem_range_chartι_iff _ hW
        ((inf_eq_left.2 hW₀).trans (Scheme.basicOpen_of_isUnit _ isUnit_one).symm))
    obtain ⟨e, he⟩ := exists_isPullback_specInclusion (k := k) (T := Localization.Away t) t
      (chartι hW) (mem_range_chartι_iff h₁ hW (by
        rw [Scheme.basicOpen_res, ht, ← inf_assoc, inf_eq_left.2 hW₀]))
    exact ⟨_, _, _, _, _, _, _, inferInstance, 1, chartι hW, v, e, hW.isOpenImmersion_fromSpec,
      hW.range_fromSpec.subset.trans (hWO.trans inf_le_left), hW.range_fromSpec.ge hyW,
      IsSMulRegular.one _, ⟨by simp, by simp, by simp⟩, hv, he⟩
  · obtain ⟨W, hW, hyW, hWO⟩ := exists_isAffineOpen_mem_and_subset (U := O ⊓ U₁) ⟨hy, hy'⟩
    have hW₁ : W ≤ U₁ := hWO.trans inf_le_right
    let _ := (constants X.hom W).toAlgebra
    let s := X.left.presheaf.map (homOfLE hW₁).op s
    have hs : W ⊓ U₀ = X.left.basicOpen s := by
      rw [Scheme.basicOpen_res, hs, inf_comm U₀, ← inf_assoc, inf_eq_left.2 hW₁]
    have hs₀ : s ≠ 0 := fun h ↦ by
      obtain ⟨z, hz⟩ := hU
      obtain ⟨w, hw⟩ := nonempty_preirreducible_inter W.isOpen U₀.isOpen ⟨y, hyW⟩ ⟨z, hz.1⟩
      rw [h, Scheme.basicOpen_zero] at hs
      exact hs.le hw
    have : Nonempty W := ⟨⟨y, hyW⟩⟩
    have : IsLocalization.Away (1 : Γ(X.left, W)) Γ(X.left, W) :=
      IsLocalization.away_of_isUnit_of_bijective _ isUnit_one Function.bijective_id
    obtain ⟨v, hv⟩ := exists_isPullback_specInclusion (k := k) (T := Localization.Away s) s
      (chartι hW) (mem_range_chartι_iff _ hW hs)
    obtain ⟨e, he⟩ := exists_isPullback_specInclusion (k := k) (T := Γ(X.left, W)) 1 (chartι hW)
      (mem_range_chartι_iff h₁ hW
        ((inf_eq_left.2 hW₁).trans (Scheme.basicOpen_of_isUnit _ isUnit_one).symm))
    exact ⟨_, _, _, _, _, _, _, inferInstance, s, chartι hW, v, e, hW.isOpenImmersion_fromSpec,
      hW.range_fromSpec.subset.trans (hWO.trans inf_le_left), hW.range_fromSpec.ge hyW,
      fun a b ↦ mul_left_cancel₀ hs₀, ⟨fun a ha ↦ (mul_eq_zero.1 ha).resolve_left hs₀,
        fun e a ↦ ⟨a, by simp⟩, fun e a ha ↦ ha⟩, hv, he⟩

end ClassicalLanglands.CurveBridge

/-- The intersection of two charts, with parameters. -/
theorem BunUnipotent.isPullback_chartMap {k : Type u} [Field k]
    {C : Over (Spec (CommRingCat.of k))} {R₀ R₁ R : CommAlgCat.{u} k} {a₀ : R₀ ⟶ R} {a₁ : R₁ ⟶ R}
    {c₀ : affineBase R₀ ⟶ C} {c₁ : affineBase R₁ ⟶ C}
    (h : IsPullback (affineMap a₀) (affineMap a₁) c₀ c₁) (A : CommAlgCat.{u} k) :
    IsPullback (affineMap ((chartMap a₀).app A)) (affineMap ((chartMap a₁).app A)) (chartIncl c₀ A)
      (chartIncl c₁ A) := by
  have h₁ : IsPullback (affineMap (chartLeft R A)) (affineMap ((chartMap a₁).app A)) (affineMap a₁)
      (affineMap (chartLeft R₁ A)) :=
    (IsPullback.of_right (by rw [chartMap_chartIncl]; exact isPullback_chartIncl _ A)
      (by rw [← affineMap_comp, ← affineMap_comp, chartLeft_chartMap])
      (isPullback_chartIncl c₁ A)).flip
  have h₂ := h₁.paste_horiz h
  rw [← affineMap_comp, ← chartLeft_chartMap, affineMap_comp, ← chartIncl_fst] at h₂
  exact .of_right h₂ (by rw [chartMap_chartIncl, chartMap_chartIncl, h.w])
    (isPullback_chartIncl c₀ A).flip

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (D : TwoChartCover X.hom)
  (R : CommAlgCat.{u} k)

/-- The functions on the first chart, with parameters. -/
abbrev chartAlg₀ : CommAlgCat.{u} k :=
  (chartFunctor (chartAlg X.hom D.U₀)).obj R

/-- The functions on the second chart, with parameters. -/
abbrev chartAlg₁ : CommAlgCat.{u} k :=
  (chartFunctor (chartAlg X.hom D.U₁)).obj R

/-- The functions on the intersection of two charts, with parameters. -/
abbrev overlapAlg : CommAlgCat.{u} k :=
  (chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁))).obj R

/-- The restriction of functions on the first chart, with parameters. -/
abbrev overlapRes₀ : chartAlg₀ D R ⟶ overlapAlg D R :=
  (chartMap (chartAlgRes X.hom inf_le_left)).app R

/-- The restriction of functions on the second chart, with parameters. -/
abbrev overlapRes₁ : chartAlg₁ D R ⟶ overlapAlg D R :=
  (chartMap (chartAlgRes X.hom inf_le_right)).app R

/-- The parameters in the functions on the intersection of two charts. -/
abbrev overlapConst : R ⟶ overlapAlg D R :=
  chartRight (chartAlg X.hom (D.U₀ ⊓ D.U₁)) R

variable {R} in
/-- The functions on the intersection of two charts, along a map of the parameters. -/
abbrev overlapMap {R' : CommAlgCat.{u} k} (φ : R ⟶ R') : overlapAlg D R ⟶ overlapAlg D R' :=
  (chartFunctor (chartAlg X.hom (D.U₀ ⊓ D.U₁))).map φ

/-- The charts meet in the spectrum of the functions on their intersection. -/
theorem isPullback_overlap : IsPullback (testHom (overlapRes₀ D R)) (testHom (overlapRes₁ D R))
    (chartIncl (chartι D.isAffineOpen₀) R) (chartIncl (chartι D.isAffineOpen₁) R) :=
  isPullback_chartMap (a₀ := chartAlgRes X.hom inf_le_left) (a₁ := chartAlgRes X.hom inf_le_right)
    (isPullback_chartι _ _ (D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t)) R

variable [IsSmoothProjectiveCurve X.hom]

/-- Two charts that cover a curve, with parameters, as a cover by an open and a disc. -/
def chartCover : DiscCover (X ⊗ testScheme R) where
  off := testScheme (chartAlg₀ D R)
  disc := testScheme (chartAlg₁ D R)
  punctured := testScheme (overlapAlg D R)
  offι := chartIncl (chartι D.isAffineOpen₀) R
  discι := chartIncl (chartι D.isAffineOpen₁) R
  toOff := testHom (overlapRes₀ D R)
  toDisc := testHom (overlapRes₁ D R)
  isPullback := by exact isPullback_overlap D R
  hasGlueCharts :=
    have : Flat (fst X (testScheme R)).left :=
      inferInstanceAs (Flat (Limits.pullback.fst X.hom (testScheme R).hom))
    (hasGlueCharts_chartι D.isAffineOpen₀ D.isAffineOpen₁ D.sup_eq_top D.nonempty_inf D.basicOpen_t
      D.basicOpen_s).of_flat (isPullback_chartIncl _ R).flip (isPullback_chartIncl _ R).flip

/-- The intersection of the charts lies over the parameters. -/
theorem chartCover_puncι_snd : 𝟙 (testScheme (overlapAlg D R)) ≫ testHom (overlapConst D R) =
    (chartCover D R).puncι ≫ snd X (testScheme R) := by
  rw [Category.id_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (chartIncl_snd _ _).symm)
  exact (congrArg affineMap (chartRight_chartMap _ R)).symm.trans (affineMap_comp _ _)

variable {R} in
/-- The covers are compatible with maps of the parameters. -/
def chartCoverMap {R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    DiscCover.Hom (X ◁ testHom φ) (chartCover D R') (chartCover D R) where
  off := testHom ((chartFunctor (chartAlg X.hom D.U₀)).map φ)
  disc := testHom ((chartFunctor (chartAlg X.hom D.U₁)).map φ)
  punctured := testHom (overlapMap D φ)
  off_comp := by exact map_chartIncl _ φ
  disc_comp := by exact map_chartIncl _ φ
  punctured_comp_toOff := by
    exact (affineMap_comp _ _).symm.trans ((congrArg affineMap
      ((chartMap (chartAlgRes X.hom inf_le_left)).naturality φ)).symm.trans (affineMap_comp _ _))
  punctured_comp_toDisc := by
    exact (affineMap_comp _ _).symm.trans ((congrArg affineMap
      ((chartMap (chartAlgRes X.hom inf_le_right)).naturality φ)).symm.trans (affineMap_comp _ _))

end SatakeTheory.CoarseFunctor

end
