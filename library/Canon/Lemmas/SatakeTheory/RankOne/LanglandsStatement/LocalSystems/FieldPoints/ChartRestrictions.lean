import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ChartPoints

/-!
# Restrictions of bundles with connection to charts

The restrictions of a bundle on `X × Spec R` along the lifts of chart points cover it: a point of
the total space comes locally from exactly one of a chart.  Along exact maps of lifts the torsor
maps of `connectionTorsors` are the restrictions of the maps of bundles.

## Main results

* `LanglandsStatement.point_transportedMap_of_comp_eq`
* `LanglandsStatement.exists_away_restrictionPoint`, `LanglandsStatement.restrictionPoint_injective`
* `LanglandsStatement.connectionTorsors_hom_ext`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open ClassicalLanglands DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open scoped TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {S : Type u} [CommRing S]
  [Algebra k S] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y} {T : Type u} [CommRing T] [Algebra k T]

/-- A point of the torsor over a point of the inclusion comes from the restriction. -/
theorem exists_point_eq (r : AffineRestriction P j)
    (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) {ψ : S →ₐ[k] T}
    (h : algHomEquivSpec ψ ≫ j = w ≫ P.proj) :
    ∃ χ : r.torsor.A →ₐ[k] T, algHomEquivSpec χ ≫ r.point = w ∧
      χ.comp (IsScalarTower.toAlgHom k S r.torsor.A) = ψ := by
  obtain ⟨χ, hχ⟩ := algHomEquivSpec.surjective
    ((P.isPullback_pullbackFst j).lift w (algHomEquivSpec ψ) h.symm ≫ r.iso.hom)
  refine ⟨χ, ?_, algHomEquivSpec.injective ?_⟩
  · rw [hχ, point, Category.assoc, Iso.hom_inv_id_assoc]
    exact IsPullback.lift_fst _ _ _ _
  · rw [algHomEquivSpec_comp, hχ, Category.assoc, ← r.isModel.inv_proj, Iso.hom_inv_id_assoc]
    exact IsPullback.lift_snd _ _ _ _

/-- Two points of the restriction with the same point of the torsor and the same base are equal. -/
theorem point_ext (r : AffineRestriction P j) {χ χ' : r.torsor.A →ₐ[k] T}
    (h : algHomEquivSpec χ ≫ r.point = algHomEquivSpec χ' ≫ r.point)
    (hι : χ.comp (IsScalarTower.toAlgHom k S r.torsor.A) =
      χ'.comp (IsScalarTower.toAlgHom k S r.torsor.A)) : χ = χ' := by
  refine algHomEquivSpec.injective ((cancel_mono r.iso.inv).1 ?_)
  refine (P.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact h
  · rw [Category.assoc, Category.assoc, r.isModel.inv_proj, ← algHomEquivSpec_comp,
      ← algHomEquivSpec_comp]
    exact congrArg algHomEquivSpec hι

/-- It comes from at most one when points lift in at most one way along the inclusion. -/
theorem point_injective (r : AffineRestriction P j)
    (hj : ∀ ψ ψ' : S →ₐ[k] T, algHomEquivSpec ψ ≫ j = algHomEquivSpec ψ' ≫ j → ψ = ψ')
    {χ χ' : r.torsor.A →ₐ[k] T}
    (h : algHomEquivSpec χ ≫ r.point = algHomEquivSpec χ' ≫ r.point) : χ = χ' :=
  r.point_ext h (hj _ _ (by
    simp only [algHomEquivSpec_comp_assoc, ← r.point_proj]
    rw [← Category.assoc, h, Category.assoc]))

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.AffineRestriction

namespace SatakeTheory.RankOne.DeRhamCrystal

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {R R' : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R')}
  {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R'}
  {g : parameters R' ⟶ parameters R}
  {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  {m : SchemeTorsor.MapOver (X ◁ g) Q P}

/-- Along an exact map a transported map is the restriction. -/
theorem IsTransported.point_eq {r : SchemeTorsor.AffineRestriction P j}
    {r' : SchemeTorsor.AffineRestriction Q j'} {ψ : S →ₐ[k] S'}
    {φ : HopfAlgebra.AffineTorsor.Hom ψ r.torsor r'.torsor} (hφ : IsTransported τ m r r' φ)
    (h : j' ≫ X ◁ g = algHomEquivSpec ψ ≫ j) :
    algHomEquivSpec φ.toAlgHom ≫ r.point = r'.point ≫ m.hom := by
  refine (hφ (isParameterClose_point (by rw [h]; exact .refl _) r')).trans ?_
  refine (τ.map_congr rfl ?_ (h' := .refl _)).trans (τ.map_self _ _)
  rw [Category.assoc, m.isPullback.w, r'.point_proj_assoc, h]

/-- Exact maps of points of `X` are exact with parameters. -/
theorem lift_tensor_whiskerLeft {B B' C C' : Type u} [CommRing B] [Algebra k B] [CommRing B']
    [Algebra k B'] [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
    {a : (Spec (.of B)).asOver (Spec (.of k)) ⟶ X} {a' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ X}
    (β : B →ₐ[k] B') (γ : C →ₐ[k] C') (h : algHomEquivSpec β ≫ a = a') :
    lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ a')
        (algHomEquivSpec Algebra.TensorProduct.includeLeft) ≫ X ◁ algHomEquivSpec γ =
      algHomEquivSpec (Algebra.TensorProduct.map γ β) ≫
        lift (algHomEquivSpec Algebra.TensorProduct.includeRight ≫ a)
          (algHomEquivSpec Algebra.TensorProduct.includeLeft) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, whiskerLeft_fst, lift_fst, ← h]
    rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc,
      Algebra.TensorProduct.map_comp_includeRight]
  · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp, Algebra.TensorProduct.map_comp_includeLeft]

end SatakeTheory.RankOne.DeRhamCrystal

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {A A' : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- **Along an exact map of lifts the map of torsors is the restriction of that of bundles.** -/
theorem point_transportedMap_of_comp_eq (m : A ⟶ A') {x x' : ReductionPoint X} (f : x ⟶ x')
    (h : algHomEquivSpec f.1.hom.hom ≫ pointLift x = pointLift x') :
    algHomEquivSpec (transportedMap m f).toAlgHom ≫ (pointRestriction A x).point =
      (pointRestriction A' x').point ≫ m.toBunHom.torsor.hom :=
  (isTransported_transportedMap m f).point_eq
    (lift_tensor_whiskerLeft f.1.hom.hom m.toBunHom.map.hom h)

variable {T : Type u} [CommRing T] [Algebra k T]

omit [CharZero k] in
/-- **A point of the bundle comes from at most one point of the restriction to a chart.** -/
theorem restrictionPoint_injective {x : ReductionPoint X} (hx : IsChartPoint x)
    {χ χ' : (pointRestriction A x).torsor.A →ₐ[k] T}
    (h : algHomEquivSpec χ ≫ (pointRestriction A x).point =
      algHomEquivSpec χ' ≫ (pointRestriction A x).point) : χ = χ' :=
  (pointRestriction A x).point_injective (fun _ _ h => hx.eq_of_comp_parameterLift h) h

variable (A) in
omit [CharZero k] in
/-- **A point of the bundle comes locally from the restriction to a chart.** -/
theorem exists_away_restrictionPoint
    (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot) (p : PrimeSpectrum T) :
    ∃ r : T, r ∉ p.asIdeal ∧ ∃ (x : ReductionPoint X), IsChartPoint x ∧
      ∃ χ : (pointRestriction A x).torsor.A →ₐ[k] Localization.Away r,
        algHomEquivSpec χ ≫ (pointRestriction A x).point =
          algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ w := by
  obtain ⟨x, hx, hp⟩ := exists_isChartPoint
    (((w ≫ A.toBunPoint.torsor.proj) ≫ fst _ _).left p)
  obtain ⟨r, hr, ψ, hψ⟩ := hx.exists_away_parameterLift
    (R := A.toBunPoint.algebra) (w ≫ A.toBunPoint.torsor.proj) p hp
  exact ⟨r, hr, x, hx, ((pointRestriction A x).exists_point_eq _
    (hψ.trans (Category.assoc _ _ _).symm)).imp fun _ h => h.1⟩

/-- **Maps of bundles with connection with the same maps at all classical points are equal.** -/
theorem connectionTorsors_hom_ext {m m' : A ⟶ A'} (hg : m.toBunHom.map = m'.toBunHom.map)
    (h : ∀ x : ReductionPoint X,
      (transportedMap m (𝟙 x)).toAlgHom = (transportedMap m' (𝟙 x)).toAlgHom) : m = m' := by
  refine LocalSystemPoint.Hom.ext (BunPoint.Hom.ext hg
    (hom_ext_affinePoints fun T _ _ w => hom_ext_away fun p => ?_))
  obtain ⟨r, hr, x, -, χ, hχ⟩ := exists_away_restrictionPoint A' w p
  have hid : algHomEquivSpec (𝟙 x : x ⟶ x).1.hom.hom ≫ pointLift x = pointLift x :=
    (congrArg (· ≫ pointLift x) algHomEquivSpec_id).trans (Category.id_comp _)
  refine ⟨r, hr, ?_⟩
  have key : ∀ m : A ⟶ A', algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫
      w ≫ m.toBunHom.torsor.hom = algHomEquivSpec χ ≫
        algHomEquivSpec (transportedMap m (𝟙 x)).toAlgHom ≫ (pointRestriction A x).point :=
    fun m => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hχ.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (algHomEquivSpec χ ≫ ·)
        (point_transportedMap_of_comp_eq m (𝟙 x) hid).symm)))
  exact (key m).trans ((congrArg (fun φ => algHomEquivSpec χ ≫
    algHomEquivSpec φ ≫ (pointRestriction A x).point) (h x)).trans (key m').symm)

end SatakeTheory.RankOne.LanglandsStatement

end
