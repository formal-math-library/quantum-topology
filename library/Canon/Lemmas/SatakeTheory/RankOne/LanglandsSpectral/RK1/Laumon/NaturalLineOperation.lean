import Canon.Lemmas.ClassicalLanglands.Mukai.SchemeCategory
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.PointsSections
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.CurveDivisorClasses
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.IdealOffPoint
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DegreeZeroPicard
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.CurveClasses.PointBundle

/-!
# Natural operations on line classes are powers on a curve

An operation on the line classes of schemes over an algebraically closed field that commutes with
inverse images and fixes the trivial class is, on a smooth projective curve, the power by one
integer: by the seesaw theorem it is multiplicative, it keeps the classes trivial away from a point,
so raises the class of each point to a power, and the degree of a family over a connected base
being constant, the power is one at all points.

Original citation: Mumford, Abelian Varieties.
See more: Stacks Project, Tag 0EX7.

## Main results

* `LanglandsSpectral.RankOne.map_mul_of_natural`
* `LanglandsSpectral.RankOne.exists_zpow_of_natural`
* `LanglandsSpectral.RankOne.eq_one_of_pullback_punctured`
* `LanglandsSpectral.RankOne.nonempty_punctured`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry AlgebraicSet
open ClassicalLanglands ClassicalLanglands.CurveBridge DerivedGeometry
open AlgebraicGeometry.Scheme.LineClass (along)
open SatakeTheory.RankOne.AlgebraicGeometry.Autoduality (graphIdealClass along_graphIdealClass
  pointIdealClass pointIdealClass_eq_mk along_fst_pointIdealClass degreeHom degreeHom_mk
  degreeHom_idealModule)
open ClassicalLanglands.Picard (TwoChartCover specOver specOverMap exists_specOverMap_eq)

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open SatakeTheory.RankOne _root_.LanglandsSpectral _root_.LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [IsAlgClosed k]
  {β : ∀ X : (qcsSchemes k).FullSubcategory, X.obj.left.LineClass → X.obj.left.LineClass}
  (hn : ∀ (X Y : (qcsSchemes k).FullSubcategory) (f : Y ⟶ X) (a : X.obj.left.LineClass),
    β Y (along f.hom a) = along f.hom (β X a))
  (h1 : ∀ X : (qcsSchemes k).FullSubcategory, β X 1 = 1)

include hn in
/-- **Natural operations are multiplicative** on proper integral schemes with a rational point. -/
theorem map_mul_of_natural (X : (qcsSchemes k).FullSubcategory) [IsProper X.obj.hom]
    [AlgebraicGeometry.IsIntegral X.obj.left] (x : 𝟙_ (qcsSchemes k).FullSubcategory ⟶ X)
    (a b : X.obj.left.LineClass) :
    β X (a * b) = β X a * β X b := by
  have : Subsingleton (𝟙_ (qcsSchemes k).FullSubcategory).obj.left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hpt : ∀ {Y : (qcsSchemes k).FullSubcategory} (g : Y ⟶ X),
      (∃ t, t ≫ x = g) → ∀ c : X.obj.left.LineClass, along g.hom c = 1 := by
    rintro Y _ ⟨t, rfl⟩ c
    rw [ObjectProperty.FullSubcategory.comp_hom, ← Scheme.LineClass.along_along,
      Scheme.LineClass.eq_one_of_subsingleton (along x.hom c), Scheme.LineClass.along_one]
  let p₁ : X ⊗ X ⟶ X := fst X X
  let p₂ : X ⊗ X ⟶ X := snd X X
  let d := β (X ⊗ X) (along p₁.hom a * along p₂.hom b) /
    (along p₁.hom (β X a) * along p₂.hom (β X b))
  have hres : ∀ {Y : (qcsSchemes k).FullSubcategory} (g : Y ⟶ X ⊗ X),
      along g.hom d = β Y (along (g ≫ p₁).hom a * along (g ≫ p₂).hom b) /
        (along (g ≫ p₁).hom (β X a) * along (g ≫ p₂).hom (β X b)) := fun g => by
    simp only [d, Scheme.LineClass.along_div, Scheme.LineClass.along_mul, ← hn,
      Scheme.LineClass.along_along, ← ObjectProperty.FullSubcategory.comp_hom]
  have hd : d = 1 := by
    refine Scheme.LineClass.eq_one_of_forall_rational_point (X := X.obj) (S := X.obj) x.hom d
      ?_ fun s => ?_
    · refine (hres (lift (toUnit X ≫ x) (𝟙 X))).trans ?_
      rw [lift_fst, lift_snd, hpt _ ⟨_, rfl⟩ a, hpt _ ⟨_, rfl⟩ (β X a), one_mul, one_mul, hn,
        div_self']
    · let s' : 𝟙_ (qcsSchemes k).FullSubcategory ⟶ X := ObjectProperty.homMk s
      refine (hres (X ◁ s')).trans ?_
      have hs : ∀ c : X.obj.left.LineClass, along ((X ◁ s') ≫ p₂).hom c = 1 := fun c => by
        rw [whiskerLeft_snd, ObjectProperty.FullSubcategory.comp_hom,
          ← Scheme.LineClass.along_along, Scheme.LineClass.eq_one_of_subsingleton (along s'.hom c),
          Scheme.LineClass.along_one]
      rw [hs, hs, mul_one, mul_one, hn, div_self']
  have h := hres (lift (𝟙 X) (𝟙 X))
  rw [hd, Scheme.LineClass.along_one, lift_fst, lift_snd] at h
  simp only [ObjectProperty.FullSubcategory.id_hom, Scheme.LineClass.along, Over.id_left,
    Scheme.LineClass.pullback_id] at h
  exact div_eq_one.1 h.symm

section Degree

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

/-- The degree on the classes of divisors. -/
def classDegree :
    letI := AlgebraicSet.functionFieldAlgebra f
    haveI := isCurveField f
    CurveField.DivisorClass k X.functionField →+ ℤ :=
  letI := AlgebraicSet.functionFieldAlgebra f
  haveI := isCurveField f
  QuotientAddGroup.lift _ (Finsupp.liftAddHom fun _ => AddMonoidHom.id ℤ) (by
    rintro _ ⟨g, -, rfl⟩
    exact CurveField.degree_principal g)

/-- The class of a point has degree one. -/
theorem classDegree_single (y : closedPoints X) :
    letI := AlgebraicSet.functionFieldAlgebra f
    haveI := isCurveField f
    classDegree f ((Finsupp.single (toPlace f y) (1 : ℤ) : Place k X.functionField →₀ ℤ) :
      CurveField.DivisorClass k X.functionField) = 1 :=
  Finsupp.liftAddHom_apply_single _ _ _

include f in
/-- A curve has points besides a given one. -/
theorem nonempty_punctured (y : closedPoints X) : Nonempty (punctured y) :=
  ⟨⟨genericPoint X, fun h => by
    have hcl : IsClosed ({genericPoint X} : Set X) := by
      rw [h]; exact mem_closedPoints_iff.1 y.2
    have := isDiscreteValuationRing_stalk f hcl
    exact IsDiscreteValuationRing.not_isField (X.presheaf.stalk (genericPoint X))
      (Field.toIsField X.functionField)⟩⟩

include f in
/-- **A class trivial away from a point is trivial** if an additive function of classes kills it
and not every class trivial away from the point. -/
theorem eq_one_of_pullback_punctured (χ : X.LineClass →* Multiplicative ℤ) (y : closedPoints X)
    (hne : Nonempty (punctured y)) {b : X.LineClass}
    (hb : Scheme.LineClass.pullback (punctured y).ι b = 1) (hχ : χ b ≠ 1) {a : X.LineClass}
    (ha : Scheme.LineClass.pullback (punctured y).ι a = 1) (haχ : χ a = 1) : a = 1 := by
  let _ := AlgebraicSet.functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨e, he⟩ := exists_divisorClassEquiv f
  obtain ⟨m, hm⟩ := (he y hne a).1 ha
  obtain ⟨l, hl⟩ := (he y hne b).1 hb
  let χ' : CurveField.DivisorClass k X.functionField →+ ℤ :=
    (MonoidHom.toAdditiveLeft χ).comp e.symm.toAddMonoidHom
  have hval : ∀ c, χ' (e (Additive.ofMul c)) = (χ c).toAdd := fun c => by
    simp [χ', MonoidHom.toAdditiveLeft]
  have h₀ := hval a
  rw [haχ, ← hm, toAdd_one] at h₀
  change χ' (m • _) = 0 at h₀
  rw [map_zsmul, smul_eq_mul, mul_eq_zero] at h₀
  rcases h₀ with h₀ | h₀
  · subst h₀
    refine Additive.ofMul.injective (e.injective ?_)
    rw [← hm]
    exact (zero_zsmul _).trans (map_zero e).symm
  · refine absurd ?_ hχ
    rw [← Multiplicative.toAdd.injective.eq_iff, ← hval, ← hl, toAdd_one]
    change χ' (l • _) = 0
    rw [map_zsmul, h₀, smul_zero]

include f in
/-- **The class of a point is no proper power.** -/
theorem exists_lineClass_forall_zpow_eq :
    ∃ a : X.LineClass, ∀ (b : X.LineClass) (n : ℤ), b ^ n = a ∨ b ^ n = a⁻¹ →
      n = 1 ∨ n = -1 := by
  let _ := AlgebraicSet.functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨e, -⟩ := exists_divisorClassEquiv f
  obtain ⟨y₀, hy₀⟩ := exists_isClosed_singleton f
  let p : CurveField.DivisorClass k X.functionField :=
    ((Finsupp.single (toPlace f ⟨y₀, mem_closedPoints_iff.2 hy₀⟩) (1 : ℤ) :
      Place k X.functionField →₀ ℤ) : CurveField.DivisorClass k X.functionField)
  refine ⟨(e.symm p).toMul, fun b n h => ?_⟩
  rcases h with h | h
  · have h' := congrArg (fun c => classDegree f (e (Additive.ofMul c))) h
    simp only [ofMul_zpow, map_zsmul, ofMul_toMul, AddEquiv.apply_symm_apply, p,
      smul_eq_mul] at h'
    exact Int.eq_one_or_neg_one_of_mul_eq_one (h'.trans (classDegree_single f _))
  · have h' := congrArg (fun c => classDegree f (e (Additive.ofMul c))) h
    simp only [ofMul_zpow, ofMul_inv, map_neg, map_zsmul, ofMul_toMul,
      AddEquiv.apply_symm_apply, p, smul_eq_mul] at h'
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one
      (h'.trans (congrArg (- ·) (classDegree_single f _))) with h₁ | h₁
    exacts [Or.inl h₁, Or.inr h₁]

end Degree

section Points

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The ideal class of a rational point is trivial away from it. -/
theorem pullback_punctured_pointIdealClass (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (z : closedPoints X.left) (hz : ∀ q, y.left q = z.1) :
    Scheme.LineClass.pullback (punctured z).ι (pointIdealClass y) = 1 := by
  rw [pointIdealClass_eq_mk y (Over.w y)]
  have := isIso_pullback_idealModuleι (i := y.left) (g := (punctured z).ι) fun q hq => by
    rw [Scheme.Opens.range_ι] at hq
    exact absurd (hz q) hq
  exact Scheme.LineClass.mk_eq_one_iff.2
    ⟨asIso ((Scheme.Modules.pullback _).map (Scheme.Modules.idealModuleι y.left)) ≪≫
      Scheme.Modules.pullbackUnitIso _⟩

/-- The degree of the ideal class of a rational point. -/
theorem degreeHom_pointIdealClass (C : TwoChartCover X.hom)
    (y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    degreeHom C k (along (fst X (specOver k k)) (pointIdealClass y)) =
      Multiplicative.ofAdd (-1) := by
  rw [pointIdealClass_eq_mk y (Over.w y)]
  exact degreeHom_idealModule C _ k

/-- Every closed point is a rational point. -/
theorem exists_point_closedPoint (z : closedPoints X.left) :
    ∃ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X, ∀ q, y.left q = z.1 :=
  ⟨Over.homMk (pointOfClosedPoint X.hom z.1 (mem_closedPoints_iff.1 z.2))
    (pointOfClosedPoint_comp _ _ _), fun q => pointOfClosedPoint_apply _ _ _ q⟩

include hn in
/-- A natural operation sends the ideal classes of the points of a chart to classes of one
degree. -/
theorem exists_degree_natural_pointIdealClass (C : TwoChartCover X.hom)
    [AlgebraicGeometry.IsIntegral X.left]
    (hX : qcsSchemes k X) {U : X.left.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    ∃ d : ℤ, ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X, (∀ q, y.left q ∈ U) →
      degreeHom C k (along (fst X (specOver k k)) (β ⟨X, hX⟩ (pointIdealClass y))) =
        Multiplicative.ofAdd d := by
  let := (CurveBridge.constants X.hom U).toAlgebra
  let A := Γ(X.left, U)
  have hι : hU.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    change _ = Spec.map (CommRingCat.ofHom (CurveBridge.constants X.hom U))
    rw [← show (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appLE ⊤ U le_top =
        CommRingCat.ofHom (CurveBridge.constants X.hom U) from rfl, Spec.map_comp,
          ← Scheme.isoSpec_Spec_inv,
      ← IsAffineOpen.fromSpec_top,
      (isAffineOpen_top (Spec (CommRingCat.of k))).SpecMap_appLE_fromSpec X.hom hU le_top]
  let ι : specOver k A ⟶ X := Over.homMk hU.fromSpec hι
  have hqcs : ∀ {R : Type u} [CommRing R] [Algebra k R], qcsSchemes k (X ⊗ specOver k R) :=
    fun {R} _ _ => Scheme.quasicompactSeparated_tensorObj hX
      ⟨inferInstanceAs (QuasiCompact (Spec.map _)), inferInstanceAs (IsSeparated (Spec.map _))⟩
  let XA : (qcsSchemes k).FullSubcategory := ⟨X ⊗ specOver k A, hqcs⟩
  let XT : (qcsSchemes k).FullSubcategory := ⟨X ⊗ specOver k k, hqcs⟩
  obtain ⟨M, hM⟩ : ∃ M : (X ⊗ specOver k A).left.LineBundle,
      Scheme.LineClass.mk M.1 M.2 = β XA (graphIdealClass ι) := Quotient.exists_rep _
  obtain ⟨n, ε, d, hε, hd⟩ := C.exists_degree_idempotents M
  obtain ⟨i, hi⟩ : ∃ i, ε i = 1 := by
    by_contra hne
    push Not at hne
    refine one_ne_zero (α := A) ?_
    rw [← hε.complete]
    exact Finset.sum_eq_zero fun i _ =>
      (IsIdempotentElem.iff_eq_zero_or_one.1 (hε.idem i)).resolve_right (hne i)
  refine ⟨d i, fun y hy => ?_⟩
  let yT : specOver k k ⟶ X := toUnit _ ≫ y
  have hr : Set.range yT.left ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨q, rfl⟩
    rw [show yT.left q = y.left ((toUnit (specOver k k)).left q) from
      Scheme.Hom.comp_apply _ _ q]
    exact hy _
  let t : specOver k k ⟶ specOver k A :=
    Over.homMk (IsOpenImmersion.lift hU.fromSpec yT.left hr) (by
      change _ ≫ Spec.map _ = _
      rw [← hι, IsOpenImmersion.lift_fac_assoc]
      exact Over.w yT)
  have ht : t ≫ ι = yT := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
  have hg : along (X ◁ t) (graphIdealClass ι) = along (fst X (specOver k k)) (pointIdealClass y) :=
    by rw [along_graphIdealClass, ht, ← along_graphIdealClass, ← along_fst_pointIdealClass,
      Scheme.LineClass.along_along, whiskerLeft_fst]
  have hc : along (fst X (specOver k k)) (β ⟨X, hX⟩ (pointIdealClass y)) =
      along (X ◁ t) (Scheme.LineClass.mk M.1 M.2) := by
    rw [hM]
    refine (hn ⟨X, hX⟩ XT (ObjectProperty.homMk (fst X (specOver k k))) _).symm.trans ?_
    refine Eq.trans ?_ (hn XA XT (ObjectProperty.homMk (X ◁ t)) _)
    exact congrArg (β XT) hg.symm
  obtain ⟨φ, hφ⟩ := exists_specOverMap_eq t
  have hdeg := hd i k φ (by rw [hi, map_one])
  let N := (Scheme.LineBundle.pullback (X ◁ specOverMap φ).left).obj M
  have hN : (C.bundleClass N).euler = (1 : C.toTwoChartCurve.BundleClass k).euler + d i := by
    rw [← C.hasLineDegree_iff]
    have h := hdeg k _ (𝟙 _)
    exact h.of_iso ((Scheme.Modules.pullbackCongr (by
      rw [MonoidalCategory.whiskerLeft_id]; rfl)).app _ ≪≫ (Scheme.Modules.pullbackId _).app _)
  rw [hc, ← hφ]
  refine (degreeHom_mk C N.2).trans ?_
  rw [hN, add_sub_cancel_left]

include hn in
/-- A natural operation sends the ideal classes of the points of a curve to classes of one
degree. -/
theorem degree_natural_pointIdealClass_eq (C : TwoChartCover X.hom)
    [AlgebraicGeometry.IsIntegral X.left]
    (hX : qcsSchemes k X) (y₁ y₂ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) :
    degreeHom C k (along (fst X (specOver k k)) (β ⟨X, hX⟩ (pointIdealClass y₁))) =
      degreeHom C k (along (fst X (specOver k k)) (β ⟨X, hX⟩ (pointIdealClass y₂))) := by
  have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
  have key : ∀ y₁ y₂ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X, ∀ U : X.left.Opens,
      IsAffineOpen U → (∀ q, y₁.left q ∈ U) → (∀ q, y₂.left q ∈ U) →
      degreeHom C k (along (fst X (specOver k k)) (β ⟨X, hX⟩ (pointIdealClass y₁))) =
        degreeHom C k (along (fst X (specOver k k)) (β ⟨X, hX⟩ (pointIdealClass y₂))) :=
    fun y₁ y₂ U hU h₁ h₂ => by
      have : Nonempty U := ⟨⟨_, h₁ (IsLocalRing.closedPoint k)⟩⟩
      obtain ⟨d, hd⟩ := exists_degree_natural_pointIdealClass hn C hX hU
      rw [hd _ h₁, hd _ h₂]
  have hchart : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X,
      ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ q, y.left q ∈ U := fun y => by
    have hm : y.left (IsLocalRing.closedPoint k) ∈ C.U₀ ⊔ C.U₁ := by
      rw [C.sup_eq_top]; trivial
    rcases hm with hm | hm
    exacts [⟨_, C.isAffineOpen₀, fun q => Subsingleton.elim (IsLocalRing.closedPoint k) q ▸ hm⟩,
      ⟨_, C.isAffineOpen₁, fun q => Subsingleton.elim (IsLocalRing.closedPoint k) q ▸ hm⟩]
  obtain ⟨U, hU, hy₁⟩ := hchart y₁
  obtain ⟨V, hV, hy₂⟩ := hchart y₂
  obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter U.2 V.2 ⟨_, hy₁ (IsLocalRing.closedPoint k)⟩
      ⟨_, hy₂ (IsLocalRing.closedPoint k)⟩) (U.2.inter V.2).isLocallyClosed
  obtain ⟨y, hy⟩ := exists_point_closedPoint ⟨z, hz⟩
  exact (key y₁ y U hU hy₁ fun q => (hy q).symm ▸ hzU).trans
    (key y y₂ V hV (fun q => (hy q).symm ▸ hzV) hy₂)

end Points

include hn h1 in
/-- **A natural operation on line classes is a power on a curve.** -/
theorem exists_zpow_of_natural (X : (qcsSchemes k).FullSubcategory)
    [IsSmoothProjectiveCurve X.obj.hom] (x : 𝟙_ (qcsSchemes k).FullSubcategory ⟶ X) :
    ∃ n : ℤ, ∀ a : X.obj.left.LineClass, β X a = a ^ n := by
  classical
  have := CurveBridge.isIntegral X.obj.hom
  let f := X.obj.hom
  let _ := AlgebraicSet.functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨e, he⟩ := exists_divisorClassEquiv f
  let D := CurveField.DivisorClass k X.obj.left.functionField
  let b : D →+ D := AddMonoidHom.mk' (fun c => e (Additive.ofMul (β X (e.symm c).toMul)))
    fun c c' => by
      rw [map_add, toMul_add, map_mul_of_natural hn X x, ofMul_mul, map_add]
  let pt : closedPoints X.obj.left → D := fun y =>
    ((Finsupp.single (toPlace f y) (1 : ℤ) : Place k X.obj.left.functionField →₀ ℤ) : D)
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover f
  let χ : X.obj.left.LineClass →* Multiplicative ℤ :=
    (degreeHom C k).comp (Scheme.LineClass.pullback (fst X.obj (specOver k k)).left)
  let χ' : D →+ ℤ := (MonoidHom.toAdditiveLeft χ).comp e.symm.toAddMonoidHom
  have hval : ∀ c, χ' (e (Additive.ofMul c)) = (χ c).toAdd := fun c =>
    congrArg (fun a => (χ (Additive.toMul a)).toAdd) (e.symm_apply_apply (Additive.ofMul c))
  have hrat := fun y : closedPoints X.obj.left => exists_point_closedPoint y
  choose yr hyr using hrat
  let gen : closedPoints X.obj.left → D := fun y => e (Additive.ofMul (pointIdealClass (yr y)))
  have hgen : ∀ y, χ' (gen y) = -1 := fun y => by
    rw [hval]
    exact congrArg Multiplicative.toAdd (degreeHom_pointIdealClass C (yr y))
  -- the ideal class of a point generates the classes supported there, which the operation keeps
  have hpt : ∀ y, pt y ∈ AddSubgroup.zmultiples (gen y) ∧
      ∃ n : ℤ, b (gen y) = n • gen y := fun y => by
    have hne := nonempty_punctured f y
    have : IsLocallyNoetherian X.obj.left := LocallyOfFiniteType.isLocallyNoetherian f
    let U : (qcsSchemes k).FullSubcategory :=
      ⟨openOver (punctured y), by
        have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace f
        exact ⟨inferInstanceAs (QuasiCompact ((punctured y).ι ≫ f)),
          inferInstanceAs (IsSeparated ((punctured y).ι ≫ f))⟩⟩
    let ι : U ⟶ X := ObjectProperty.homMk (openι (punctured y))
    have ha : Scheme.LineClass.pullback (punctured y).ι (pointIdealClass (yr y)) = 1 :=
      pullback_punctured_pointIdealClass (yr y) y (hyr y)
    obtain ⟨l, hl⟩ := (he y hne _).1 ha
    replace hl : l • pt y = gen y := hl
    have hl1 : l = 1 ∨ l = -1 := by
      have h := congrArg χ' hl
      rw [map_zsmul, hgen, smul_eq_mul] at h
      exact Int.eq_one_or_neg_one_of_mul_eq_neg_one h
    have hmem : pt y ∈ AddSubgroup.zmultiples (gen y) := by
      rcases hl1 with rfl | rfl
      · exact ⟨1, by simp [← hl]⟩
      · exact ⟨-1, show (-1 : ℤ) • gen y = pt y by rw [← hl, ← mul_zsmul]; exact one_zsmul _⟩
    refine ⟨hmem, ?_⟩
    obtain ⟨j, hj⟩ := (he y hne (β X (pointIdealClass (yr y)))).1
      ((hn X U ι _).symm.trans ((congrArg (β U) ha).trans (h1 U)))
    obtain ⟨m, hm⟩ := hmem
    refine ⟨j * m, ?_⟩
    change e (Additive.ofMul (β X (e.symm (gen y)).toMul)) = _
    simp only [gen, AddEquiv.symm_apply_apply, toMul_ofMul]
    rw [← hj, mul_zsmul]
    exact congrArg (j • ·) hm.symm
  choose n hn' using fun y => (hpt y).2
  obtain ⟨y₀, hy₀⟩ := exists_isClosed_singleton f
  refine ⟨n ⟨y₀, mem_closedPoints_iff.2 hy₀⟩, fun a => ?_⟩
  let n₀ := n ⟨y₀, mem_closedPoints_iff.2 hy₀⟩
  have hall : ∀ y, b (pt y) = n₀ • pt y := fun y => by
    have hval' : ∀ y, χ' (b (gen y)) = (χ (β X (pointIdealClass (yr y)))).toAdd := fun y => by
      rw [← hval]
      simp only [b, gen, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply, toMul_ofMul]
    have h : χ' (b (gen y)) = χ' (b (gen ⟨y₀, mem_closedPoints_iff.2 hy₀⟩)) := by
      rw [hval', hval']
      exact congrArg Multiplicative.toAdd
        (degree_natural_pointIdealClass_eq hn C X.property (yr y) (yr _))
    rw [hn', hn', map_zsmul, map_zsmul, hgen, hgen, smul_eq_mul, smul_eq_mul] at h
    have hn₀ : n y = n₀ := by omega
    obtain ⟨m, hm⟩ := (hpt y).1
    replace hm : m • gen y = pt y := hm
    rw [← hm, map_zsmul, hn', hn₀, ← mul_zsmul, ← mul_zsmul, mul_comm]
  have hb : ∀ c : D, b c = n₀ • c := fun c => by
    obtain ⟨A, rfl⟩ := QuotientAddGroup.mk_surjective c
    induction A using Finsupp.induction with
    | zero => simp
    | single_add P m A _ _ ih =>
      obtain ⟨y, rfl⟩ := toPlace_surjective f P
      rw [QuotientAddGroup.mk_add, map_add, zsmul_add, ih, ← Finsupp.smul_single_one,
        QuotientAddGroup.mk_zsmul, map_zsmul, hall, ← mul_zsmul, ← mul_zsmul, mul_comm]
  have := hb (e (Additive.ofMul a))
  simp only [b, AddMonoidHom.mk'_apply, AddEquiv.symm_apply_apply, toMul_ofMul] at this
  exact Additive.ofMul.injective (e.injective
    (this.trans ((map_zsmul e n₀ (Additive.ofMul a)).symm.trans
      (congrArg e (ofMul_zpow n₀ a).symm))))

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
