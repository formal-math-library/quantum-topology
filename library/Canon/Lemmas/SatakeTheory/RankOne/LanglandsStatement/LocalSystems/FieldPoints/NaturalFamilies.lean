import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ChartRestrictions
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.LocalPointsGluing

/-!
# The map of bundles of a natural family of maps of torsors

Let `A` and `A'` be bundles with connection over algebras `R` and `R'` of parameters.  A family of
maps over `g : R → R'` of their torsors at the classical points, natural in the point, restricts to
the charts and glues to one map of the bundles over `X × Spec g`.

## Main definitions

* `LanglandsStatement.IsNaturalFamily`: naturality in the classical point.

## Main results

* `LanglandsStatement.IsNaturalFamily.exists_mapOver`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open scoped TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction

open SatakeTheory.RankOne _root_.AlgebraicGeometry.SchemeTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S S' : Type u} [CommRing S]
  [Algebra k S] [CommRing S'] [Algebra k S'] {Y Y' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y'}
  {T : Type u} [CommRing T] [Algebra k T]

/-- A map of restrictions carries an acted point to the acted image. -/
theorem exists_act_point (r : AffineRestriction P j) (r' : AffineRestriction Q j')
    {ψ : S →ₐ[k] S'} (φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor)
    (χ : r'.torsor.A →ₐ[k] T)
    (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (Spec (.of H)).asOver (Spec (.of k))) :
    ∃ χ' : r'.torsor.A →ₐ[k] T,
      algHomEquivSpec χ' ≫ r'.point = lift (algHomEquivSpec χ ≫ r'.point) a ≫ Q.act ∧
      algHomEquivSpec χ' ≫ algHomEquivSpec φ.toAlgHom ≫ r.point =
        lift (algHomEquivSpec χ ≫ algHomEquivSpec φ.toAlgHom ≫ r.point) a ≫ P.act := by
  obtain ⟨m, hm⟩ := r.isModel.exists_mapOver_of_algHom r'.isModel φ.toAlgHom φ.map_algebraMap
    φ.isEquivariant
  let q := algHomEquivSpec χ ≫ r'.iso.inv
  obtain ⟨χ', hχ'⟩ := algHomEquivSpec.surjective ((lift q a ≫ (Q.pullback j').act) ≫ r'.iso.hom)
  refine ⟨χ', ?_, ?_⟩
  · rw [hχ', point, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
      act_pullbackFst, comp_lift_assoc]
    simp [q]
  · have e : q ≫ m.hom ≫ P.pullbackFst j =
        algHomEquivSpec χ ≫ algHomEquivSpec φ.toAlgHom ≫ r.point := by
      simp [q, hm, point]
    have e' : r'.iso.hom ≫ algHomEquivSpec φ.toAlgHom ≫ r.point = m.hom ≫ P.pullbackFst j := by
      simp [hm, point]
    rw [← e, hχ', Category.assoc, e', Category.assoc, reassoc_of% m.act_hom, act_pullbackFst,
      comp_lift_assoc, comp_lift_assoc]
    simp

/-- Values of points along a map of restrictions lie over the map of the bases. -/
theorem point_proj_map (r : AffineRestriction P j) (r' : AffineRestriction Q j') {ψ : S →ₐ[k] S'}
    (φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor) {f : Y' ⟶ Y}
    (h : j' ≫ f = algHomEquivSpec ψ ≫ j) :
    algHomEquivSpec φ.toAlgHom ≫ r.point ≫ P.proj = r'.point ≫ Q.proj ≫ f := by
  rw [r.point_proj, r'.point_proj_assoc, h, ← algHomEquivSpec_comp_assoc,
    ← algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec · ≫ j) (AlgHom.ext φ.map_algebraMap)

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
  {g : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra}

/-- Maps of the torsors at the classical points over a map of parameters, natural in the point. -/
def IsNaturalFamily (g : A.toBunPoint.algebra ⟶ A'.toBunPoint.algebra)
    (θ : ∀ x : ReductionPoint X, HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))
      (pointRestriction A x).torsor (pointRestriction A' x).torsor) : Prop :=
  ∀ ⦃x x' : ReductionPoint X⦄ (f : x ⟶ x'),
    (θ x').toAlgHom.comp (transportedMap (𝟙 A) f).toAlgHom =
      (transportedMap (𝟙 A') f).toAlgHom.comp (θ x).toAlgHom

omit [CharZero k] in
/-- A point of a restriction lies over the lift. -/
theorem exists_comp_pointLift {R : CommAlgCat.{u} k}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
    {T : Type u} [CommRing T] [Algebra k T] (z : ReductionPoint X)
    (r : SchemeTorsor.AffineRestriction P (parameterLift z R)) (ω : r.torsor.A →ₐ[k] T)
    {w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (hω : algHomEquivSpec ω ≫ r.point = w) :
    ∃ β : z.1.obj →ₐ[k] T, (w ≫ P.proj) ≫ fst _ _ = algHomEquivSpec β ≫ pointLift z := by
  refine ⟨(ω.comp (IsScalarTower.toAlgHom k _ r.torsor.A)).comp
    (Algebra.TensorProduct.includeRight : z.1.obj →ₐ[k] R ⊗[k] z.1.obj), ?_⟩
  rw [← hω, Category.assoc, Category.assoc, r.point_proj_assoc, algHomEquivSpec_comp_assoc,
    algHomEquivSpec_comp_assoc]
  exact congrArg (algHomEquivSpec ω ≫ ·) (congrArg
    (algHomEquivSpec (IsScalarTower.toAlgHom k _ r.torsor.A) ≫ ·) (lift_fst _ _))

variable {θ : ∀ x : ReductionPoint X, HopfAlgebra.AffineTorsor.Hom
      (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))
      (pointRestriction A x).torsor (pointRestriction A' x).torsor}
  (hθ : IsNaturalFamily g θ) {T : Type u} [CommRing T] [Algebra k T]

include hθ in
/-- The values at a chart and at a smaller one agree. -/
theorem IsNaturalFamily.value_map {x y : ReductionPoint X} (f : x ⟶ y)
    (hf : algHomEquivSpec f.1.hom.hom ≫ pointLift x = pointLift y)
    (χ : (pointRestriction A' y).torsor.A →ₐ[k] T) :
    algHomEquivSpec (χ.comp (transportedMap (𝟙 A') f).toAlgHom) ≫
        algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point =
      algHomEquivSpec χ ≫ algHomEquivSpec (θ y).toAlgHom ≫ (pointRestriction A y).point := by
  refine (algHomEquivSpec_comp_assoc _ _ _).trans (congrArg (algHomEquivSpec χ ≫ ·) ?_)
  refine (algHomEquivSpec_comp_assoc _ _ _).symm.trans
    ((congrArg (algHomEquivSpec · ≫ (pointRestriction A x).point) (hθ f).symm).trans
      ((algHomEquivSpec_comp_assoc _ _ _).trans ?_))
  exact congrArg (algHomEquivSpec (θ y).toAlgHom ≫ ·)
    ((point_transportedMap_of_comp_eq (𝟙 A) f hf).trans (Category.comp_id _))

omit [CharZero k] in
/-- Points of two charts with the same value come locally from one of a smaller chart. -/
private theorem exists_away_common {x x' : ReductionPoint X} (hx : IsChartPoint x)
    (hx' : IsChartPoint x') {χ : (pointRestriction A x).torsor.A →ₐ[k] T}
    {χ' : (pointRestriction A x').torsor.A →ₐ[k] T}
    (h : algHomEquivSpec χ ≫ (pointRestriction A x).point =
      algHomEquivSpec χ' ≫ (pointRestriction A x').point) (p : PrimeSpectrum T) :
    ∃ r : T, r ∉ p.asIdeal ∧ ∃ (y : ReductionPoint X) (f : x ⟶ y) (f' : x' ⟶ y)
      (ω : (pointRestriction A y).torsor.A →ₐ[k] Localization.Away r),
      algHomEquivSpec f.1.hom.hom ≫ pointLift x = pointLift y ∧
      algHomEquivSpec f'.1.hom.hom ≫ pointLift x' = pointLift y ∧
      algHomEquivSpec ω ≫ (pointRestriction A y).point =
        algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫
          algHomEquivSpec χ ≫ (pointRestriction A x).point := by
  let w := algHomEquivSpec χ ≫ (pointRestriction A x).point
  have hrange : ∀ {z : ReductionPoint X} (ω : (pointRestriction A z).torsor.A →ₐ[k] T),
      algHomEquivSpec ω ≫ (pointRestriction A z).point = w →
        ((w ≫ A.toBunPoint.torsor.proj) ≫ fst _ _).left p ∈ Set.range (pointLift z).left := by
    intro z ω hω
    obtain ⟨β, hβ⟩ := exists_comp_pointLift z (pointRestriction A z) ω hω
    exact ⟨(algHomEquivSpec β).left p, (congrArg (fun q => q.left p) hβ).symm⟩
  obtain ⟨y, f, f', hy, hp, hf, hf'⟩ :=
    exists_isChartPoint_hom hx hx' (hrange χ rfl) (hrange χ' h.symm)
  obtain ⟨r, hr, ψ, hψ⟩ := hy.exists_away_parameterLift
    (R := A.toBunPoint.algebra) (w ≫ A.toBunPoint.torsor.proj) p hp
  obtain ⟨ω, hω, -⟩ := (pointRestriction A y).exists_point_eq
    (algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ w)
    (hψ.trans (Category.assoc _ _ _).symm)
  exact ⟨r, hr, y, f, f', ω, hf, hf', hω⟩

include hθ in
/-- The value at a chart, from a point of a smaller chart on a localisation. -/
private theorem IsNaturalFamily.value_away {y z : ReductionPoint X} (hz : IsChartPoint z)
    (e : z ⟶ y) (he : algHomEquivSpec e.1.hom.hom ≫ pointLift z = pointLift y)
    (υ : (pointRestriction A' z).torsor.A →ₐ[k] T) {r : T}
    {ω : (pointRestriction A' y).torsor.A →ₐ[k] Localization.Away r}
    (hω : algHomEquivSpec ω ≫ (pointRestriction A' y).point =
      algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫
        algHomEquivSpec υ ≫ (pointRestriction A' z).point) :
    algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ algHomEquivSpec υ ≫
        algHomEquivSpec (θ z).toAlgHom ≫ (pointRestriction A z).point =
      algHomEquivSpec ω ≫ algHomEquivSpec (θ y).toAlgHom ≫ (pointRestriction A y).point := by
  refine (algHomEquivSpec_comp_assoc _ _ _).symm.trans (Eq.trans ?_ (hθ.value_map e he ω))
  refine congrArg (algHomEquivSpec · ≫ _) (restrictionPoint_injective hz ?_)
  refine (algHomEquivSpec_comp_assoc _ _ _).trans (hω.symm.trans
    (Eq.trans ?_ (algHomEquivSpec_comp_assoc _ _ _).symm))
  exact congrArg (algHomEquivSpec ω ≫ ·)
    ((point_transportedMap_of_comp_eq (𝟙 A') e he).trans (Category.comp_id _)).symm

include hθ in
/-- **The values do not depend on the chart.** -/
theorem IsNaturalFamily.value_eq {x x' : ReductionPoint X} (hx : IsChartPoint x)
    (hx' : IsChartPoint x') {χ : (pointRestriction A' x).torsor.A →ₐ[k] T}
    {χ' : (pointRestriction A' x').torsor.A →ₐ[k] T}
    (h : algHomEquivSpec χ ≫ (pointRestriction A' x).point =
      algHomEquivSpec χ' ≫ (pointRestriction A' x').point) :
    algHomEquivSpec χ ≫ algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point =
      algHomEquivSpec χ' ≫ algHomEquivSpec (θ x').toAlgHom ≫ (pointRestriction A x').point :=
  hom_ext_away fun p => by
    obtain ⟨r, hr, y, f, f', ω, hf, hf', hω⟩ := exists_away_common hx hx' h p
    exact ⟨r, hr, (hθ.value_away hx f hf χ hω).trans
      (hθ.value_away hx' f' hf' χ' (hω.trans (congrArg (_ ≫ ·) h))).symm⟩

include hθ in
/-- **A natural family is, on the charts, one map of the bundles over the map of parameters.** -/
theorem IsNaturalFamily.exists_mapOver :
    ∃ m : SchemeTorsor.MapOver (X ◁ (algSpec (CommRingCat.of k)).map g.op) A'.toBunPoint.torsor
        A.toBunPoint.torsor,
      ∀ x : ReductionPoint X, IsChartPoint x → (pointRestriction A' x).point ≫ m.hom =
        algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point := by
  obtain ⟨q, hq⟩ := exists_hom_of_localPoints (κ := {x : ReductionPoint X // IsChartPoint x})
    (S := fun x => (pointRestriction A' x.1).torsor.A)
    (pt := fun x => (pointRestriction A' x.1).point)
    (val := fun x => algHomEquivSpec (θ x.1).toAlgHom ≫ (pointRestriction A x.1).point)
    (fun T _ _ w p => by
      obtain ⟨r, hr, x, hx, χ, hχ⟩ := exists_away_restrictionPoint A' w p
      exact ⟨r, hr, ⟨x, hx⟩, χ, hχ⟩)
    (fun T _ _ x x' χ χ' h => hθ.value_eq x.2 x'.2 h)
  have hval : ∀ {T : Type u} [CommRing T] [Algebra k T] (x : ReductionPoint X),
      IsChartPoint x → ∀ χ : (pointRestriction A' x).torsor.A →ₐ[k] T,
      algHomEquivSpec χ ≫ (pointRestriction A' x).point ≫ q =
        algHomEquivSpec χ ≫ algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point :=
    fun x hx χ => congrArg (algHomEquivSpec χ ≫ ·) (hq ⟨x, hx⟩)
  have hexact : ∀ x : ReductionPoint X, parameterLift x A'.toBunPoint.algebra ≫
      X ◁ (algSpec (CommRingCat.of k)).map g.op =
        algHomEquivSpec (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj)) ≫
          parameterLift x A.toBunPoint.algebra := fun x =>
    lift_tensor_whiskerLeft (AlgHom.id k x.1.obj) g.hom
      ((congrArg (· ≫ pointLift x) algHomEquivSpec_id).trans (Category.id_comp _))
  have hproj : q ≫ A.toBunPoint.torsor.proj =
      A'.toBunPoint.torsor.proj ≫ X ◁ (algSpec (CommRingCat.of k)).map g.op := by
    refine hom_ext_affinePoints fun T _ _ w => hom_ext_away fun p => ?_
    obtain ⟨r, hr, x, hx, χ, hχ⟩ := exists_away_restrictionPoint A' w p
    refine ⟨r, hr, ?_⟩
    simp only [← Category.assoc, ← hχ]
    simp only [Category.assoc]
    rw [reassoc_of% hval x hx χ]
    exact congrArg (algHomEquivSpec χ ≫ ·)
      ((pointRestriction A x).point_proj_map (pointRestriction A' x) (θ x) (hexact x))
  have hact : A'.toBunPoint.torsor.act ≫ q =
      lift (fst _ _ ≫ q) (snd _ _) ≫ A.toBunPoint.torsor.act := by
    refine hom_ext_affinePoints fun T _ _ w => hom_ext_away fun p => ?_
    obtain ⟨r, hr, x, hx, χ, hχ⟩ := exists_away_restrictionPoint A' (w ≫ fst _ _) p
    let ι := algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r))
    obtain ⟨χ', hχ₁, hχ₂⟩ := (pointRestriction A x).exists_act_point (pointRestriction A' x)
      (θ x) χ (ι ≫ w ≫ snd _ _)
    refine ⟨r, hr, ?_⟩
    have e₁ : ι ≫ w ≫ A'.toBunPoint.torsor.act =
        algHomEquivSpec χ' ≫ (pointRestriction A' x).point := by
      rw [hχ₁, hχ, ← comp_lift_assoc, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
    have e₂ : (ι ≫ w ≫ fst _ _) ≫ q =
        algHomEquivSpec χ ≫ algHomEquivSpec (θ x).toAlgHom ≫ (pointRestriction A x).point :=
      (congrArg (· ≫ q) hχ.symm).trans ((Category.assoc _ _ _).trans (hval x hx χ))
    have e₃ : (ι ≫ w ≫ A'.toBunPoint.torsor.act) ≫ q =
        lift ((ι ≫ w ≫ fst _ _) ≫ q) (ι ≫ w ≫ snd _ _) ≫ A.toBunPoint.torsor.act :=
      (congrArg (· ≫ q) e₁).trans ((Category.assoc _ _ _).trans ((hval x hx χ').trans (hχ₂.trans
        (congrArg (fun t => lift t (ι ≫ w ≫ snd _ _) ≫ A.toBunPoint.torsor.act) e₂.symm))))
    simpa only [comp_lift_assoc, Category.assoc] using e₃
  exact ⟨⟨q, SchemeTorsor.isPullback_of_equivariant q hproj hact, hact⟩,
    fun x hx => hq ⟨x, hx⟩⟩

end SatakeTheory.RankOne.LanglandsStatement

end
