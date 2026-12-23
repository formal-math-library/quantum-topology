import Canon.Lemmas.ClassicalLanglands.ConstantPicardMap
import Canon.Lemmas.ClassicalLanglands.Picard.Jacobian.PointMap
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.DegreeAtlas
import Canon.Lemmas.LanglandsSpectral.RK1.TensorValues
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.DegreeCoordinates
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Modification.GroupTensor

/-!
# Line bundles of degree zero on a curve

Line bundles of degree zero that are trivial at a rational point are the points of the Jacobian,
a smooth proper scheme.  Every line bundle of degree zero is the tensor product of such a bundle and
a constant one, so families of line bundles of degree zero factor through the product of the
Jacobian and the classifying stack of `𝔾ₘ`.

## Main results

* `SatakeTheory.Tori.exists_jacobian`: the Jacobian.
* `SatakeTheory.Tori.exists_picardChart`: the map from the product.

See more: Milne, *Jacobian varieties*, Section 1.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  ClassicalLanglands ClassicalLanglands.Picard DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsTheory LanglandsTheory.BunPicard LanglandsSpectral.RK1 LanglandsStatement
  LanglandsStatement.RankOne

noncomputable section

namespace SatakeTheory.Tori

section Chart

variable {R : Type u} [CommRing R] {A Z V S B : ClassicalPrestack R}

/-- A fully faithful morphism that reaches every point has an inverse on composites. -/
theorem exists_chart {F : A.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (hF : F.toFunctor.Full ∧ F.toFunctor.Faithful ∧ ReachesPoints F)
    (ι : A.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ∃ q : V.toBasedCategory ⥤ᵇ Z.toBasedCategory, ∀ {Y : ClassicalPrestack R}
      (b : Y.toBasedCategory ⥤ᵇ A.toBasedCategory) (b' : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory),
        b.comp ι = b' → Nonempty ((b.comp F).comp q ⟶ b') := by
  obtain ⟨_, _, hF⟩ := hF
  obtain ⟨Ψ, -, ⟨β⟩⟩ := exists_inverse_of_fullyFaithful hF ι
  refine ⟨Ψ.comp ι, fun {Y} b b' h => ?_⟩
  subst h
  exact ⟨BasedCategory.whiskerLeft b β⟩

/-- A point of a product is the value of the inclusion of the second factor over its first
component, if its second component is. -/
theorem nonempty_natTrans_prodLift {t : (base R).toBasedCategory ⥤ᵇ (S.prod B).toBasedCategory}
    {G₀ : (base R).toBasedCategory ⥤ᵇ B.toBasedCategory}
    (h : ∃ α : G₀.obj (CommAlgCat.of R R) ⟶ (t.obj (CommAlgCat.of R R)).snd,
      B.p.IsHomLift (𝟙 (CommAlgCat.of R R)) α)
    (q : (S.prod B).toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    Nonempty (G₀.comp ((prodLift (B.toFinal.comp
      (t.comp (fiberProductFst S.toFinal B.toFinal))) (BasedFunctor.id _)).comp q) ⟶
        t.comp q) := by
  obtain ⟨α, hα⟩ := h
  let R₀ := CommAlgCat.of R R
  let s := t.comp (fiberProductFst S.toFinal B.toFinal)
  have h₀ : B.p.obj (G₀.obj R₀) = R₀ := G₀.w_obj R₀
  let φ : s.obj (B.p.obj (G₀.obj R₀)) ⟶ s.obj R₀ := s.map (eqToHom h₀)
  have hφ : S.p.IsHomLift (𝟙 R₀) φ :=
    (s.isHomLift_iff _ _).2 (isHomLift_id_of_map_eq (base R) (eqToHom h₀) h₀ rfl rfl)
  obtain ⟨μ, hμ, -⟩ := exists_prod_hom (P := (prodLift (B.toFinal.comp s)
    (BasedFunctor.id _)).obj (G₀.obj R₀)) (Q := t.obj R₀) (R := R₀) φ α (hφ := hφ) (hψ := hα)
  obtain ⟨γ⟩ := @nonempty_natTrans_base _ _ _ (G₀.comp (prodLift (B.toFinal.comp s)
    (BasedFunctor.id _))) t μ hμ
  exact ⟨BasedCategory.whiskerRight γ q⟩

end Chart

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)

/-- **The Jacobian**: line bundles of degree zero, trivial at `x`, are the points of a smooth proper
integral scheme with a rational point. -/
theorem exists_jacobian :
    ∃ (W : Over (Spec (CommRingCat.of k))) (_ : (picardDegreeFunctor x 0).RepresentableBy W)
      (n : ℕ), SmoothOfRelativeDimension n W.hom ∧ IsProper W.hom ∧ IsIntegral W.left ∧
        Nonempty (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ W) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨J, r, j, -, -, -, hsm⟩ := C.exists_picardScheme x (d := 0)
  let := jacobianGrpObj C x r
  obtain ⟨f, hf⟩ := C.exists_pointMap x r
  have : Smooth J.hom := SmoothOfRelativeDimension.smooth
    (n := (TwoChartCurve.Bundle.trivial C.toTwoChartCurve k).h1) _
  obtain ⟨hp, hc⟩ := C.isProper_and_connectedSpace x f r
    (fun a b c c' hc hc' ↦ C.classAt_mul_eq_homEquiv x r a b c c' hc hc') hf
  have := LocallyOfFiniteType.isLocallyNoetherian J.hom
  exact ⟨J, r, _, hsm, hp, Scheme.isIntegral_of_connectedSpace_of_isDomain_stalk
    (Scheme.isDomain_stalk_of_smooth J.hom), ⟨MonObj.one⟩⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Isomorphic line bundles on a spectrum are joined by a morphism over the identity. -/
theorem exists_vertical_of_modules {K : CommRingCat.{u}} {R : CommAlgCat.{u} K}
    (a b : (classifyingGmPoints K).obj ⟨R⟩) {M N : ((algSpec K).obj (op R)).left.Modules}
    (e : M ≅ N) (hM : a.of.obj = M) (hN : b.of.obj = N) :
    ∃ f : ((⟨R, a⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints K)) : (classifyingGm K).obj) ⟶
      (⟨R, b⟩ : Pseudofunctor.Grothendieck (classifyingGmPoints K)),
        (classifyingGm K).p.map f = 𝟙 R := by
  subst hM hN
  exact exists_vertical_of_iso a b e

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A trivial line bundle on `Spec R` receives a morphism over the identity from the trivial
point. -/
theorem exists_hom_trivialPointGm {K : CommRingCat.{u}} {y : (classifyingGm K).obj}
    (hy : IsTrivialised y) {R : CommAlgCat.{u} K} (h : (classifyingGm K).p.obj y = R) :
    ∃ α : (trivialPointGm K).obj R ⟶ y, (classifyingGm K).p.IsHomLift (𝟙 R) α := by
  subst h
  obtain ⟨e⟩ := hy
  obtain ⟨α, hα⟩ := exists_vertical_of_modules ((trivialPointGm K).obj y.base).fiber y.fiber
    (Scheme.Modules.pullbackUnitIso _ ≪≫ e.symm) rfl rfl
  exact ⟨α, isHomLift_id_of_map_eq (classifyingGm K) α rfl rfl hα⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The value at `x` of a trivial line bundle is trivial. -/
theorem isTrivialised_evaluationAt {b : (picardPrestack X).obj}
    (hb : Nonempty (bundleAt b ≅ SheafOfModules.unit _)) :
    IsTrivialised ((evaluationAt x).obj b) :=
  (isTrivialised_evaluationAt_iff x b).2
    (hb.map fun e => (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _)

include x in
/-- A trivial line bundle has degree zero. -/
theorem hasDegree_zero_of_iso_unit {b : (picardPrestack X).obj}
    (hb : Nonempty (bundleAt b ≅ SheafOfModules.unit _)) : HasDegree 0 b := by
  obtain ⟨e⟩ := hb
  have h := (Autoduality.isDegreeClass_graphIdealClass
    (toUnit ((algSpec (CommRingCat.of k)).obj (op b.base)) ≫ x)).zpow 0
  rw [zpow_zero, zero_mul] at h
  exact h.hasFibreDegree (hL := b.fiber.of.property) (Scheme.LineClass.mk_eq_one_iff.2 ⟨e⟩)

/-- Line bundles of degree zero are the pairs of a point of the Jacobian and a line bundle on the
base, through a map from the pairs. -/
theorem exists_picardChart {W : Over (Spec (CommRingCat.of k))}
    (r : (picardDegreeFunctor x 0).RepresentableBy W)
    {t : (base k).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ht : Nonempty (bundleAt (t.obj (CommAlgCat.of k k)) ≅ SheafOfModules.unit _)) :
    ∃ (q : ((schemePrestack W).prod (classifyingGm (CommRingCat.of k))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory)
      (s : (base k).toBasedCategory ⥤ᵇ (schemePrestack W).toBasedCategory),
      Nonempty ((trivialPointGm (CommRingCat.of k)).comp ((prodLift
        ((classifyingGm (CommRingCat.of k)).toFinal.comp s) (BasedFunctor.id _)).comp q) ⟶ t) ∧
      ∀ {Y : ClassicalPrestack k}
        (b : Y.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory),
        (∀ y, HasDegree 0 (b.obj y)) → ∃ f, Nonempty (BasedFunctor.comp f q ⟶ b) := by
  obtain ⟨q, hq⟩ := exists_chart (fullyFaithful_degreeCoordinates x (surjective_app_snd_left x) r)
    (degreePieceι X 0)
  have hd : ∀ R, HasDegree 0 (t.obj R) := fun R => hasFibreDegree_of_hom
    (t.map (ConstantPicardMap.fromGround R)) (hasDegree_zero_of_iso_unit x ht)
  have h : ∃ α : (trivialPointGm (CommRingCat.of k)).obj (CommAlgCat.of k k) ⟶
      (((degreePieceLift t hd).comp (degreeCoordinates x (surjective_app_snd_left x) r)).obj
        (CommAlgCat.of k k)).snd,
      (classifyingGm (CommRingCat.of k)).p.IsHomLift (𝟙 (CommAlgCat.of k k)) α :=
    exists_hom_trivialPointGm (isTrivialised_evaluationAt x ht)
      ((t.comp (evaluationAt x)).w_obj (CommAlgCat.of k k))
  obtain ⟨γ⟩ := nonempty_natTrans_prodLift h q
  obtain ⟨δ⟩ := hq (degreePieceLift t hd) t (degreePieceLift_comp t hd)
  exact ⟨q, _, ⟨γ ≫ δ⟩, fun b hb =>
    ⟨_, hq (degreePieceLift b hb) b (degreePieceLift_comp b hb)⟩⟩

end SatakeTheory.Tori

end
