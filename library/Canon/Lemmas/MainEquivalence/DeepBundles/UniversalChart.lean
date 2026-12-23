import Canon.Lemmas.MainEquivalence.DeepBundles.ContractedCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.SplitFamilies
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalPoint
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothBundle

/-!
# Contracting charts from universal twisted points

Let `P → M` be a retraction of affine groups and `P → G` a map of affine groups. A universal twisted
point of a family of torsors under `M` gives the universal bundle for `P` with a given bundle for
`M`. Its bundle for `G` is a contracting chart as soon as it is smooth over the stack of bundles.
The zero section of the chart consists of the bundles that come from `M`.

## Main results

* `MainEquivalence.exists_familyAlong_iff_exists_hom`: bundles that come from a subgroup.
* `MainEquivalence.exists_contractingChart_of_isUniversalPoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra Opposite

namespace MainEquivalence

open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

section

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}

/-- An image of a universal twisted point is a product of twisted points over the charts exactly
when its coordinates are zero. -/
theorem IsUniversalPoint.exists_mul_eq_iff {C : TwoChartCurve k} {F U : ChartFamily L C}
    {u : F ⟶ U} {d : ℕ} {e : MvPolynomial (Fin d) F.base ≃ₐ[k] U.base}
    (he : ∀ a, e (MvPolynomial.C a) = u.base.hom a) {w : Fin d → ℕ}
    {s : twistedPoints i r U.family.P} (hs : IsUniversalPoint u (fun j ↦ e (MvPolynomial.X j)) w s)
    {D : ChartFamily L C} (f : U ⟶ D) :
    (∃ (p : twistedPoints i r D.family.P₀) (q : twistedPoints i r D.family.P₁),
      mapTwisted D.family.ι₀ p * mapTwisted f.map.homOverlap s = mapTwisted D.family.ι₁ q) ↔
        ∀ j, f.base.hom (e (MvPolynomial.X j)) = 0 := by
  refine ⟨fun ⟨p, q, h⟩ j ↦ ?_, fun h ↦ ⟨1, 1, ?_⟩⟩
  · obtain ⟨g, hg, hg'⟩ := ChartFamily.exists_comp_eq_of_polynomial he (u ≫ f) fun _ ↦ 0
    have h' := (hs.existsUnique D (u ≫ f) 1).unique (y₁ := (f, p, q)) (y₂ := (g, 1, 1))
      ⟨rfl, h.trans (one_mul _).symm⟩ ⟨hg, by rw [hs.map_eq_one g hg', map_one, map_one]⟩
    rw [show f = g from congrArg Prod.fst h']
    exact hg' j
  · rw [hs.map_eq_one f h, map_one, map_one, one_mul]

/-- The coordinates of a universal twisted point can be scaled by the units of all algebras. -/
theorem IsUniversalPoint.exists_hom_hom {C : TwoChartCurve k} {F U : ChartFamily L C}
    {u : F ⟶ U} {d : ℕ} {e : MvPolynomial (Fin d) F.base ≃ₐ[k] U.base}
    (he : ∀ a, e (MvPolynomial.C a) = u.base.hom a) {w : Fin d → ℕ}
    {s : twistedPoints i r U.family.P} (hs : IsUniversalPoint u (fun j ↦ e (MvPolynomial.X j)) w s)
    {B : CommAlgCat.{u} k} (b : U.base ⟶ B) (t : Bˣ) :
    ∃ (D : TwoChartTorsor L C B) (f g : U ⟶ ⟨B, D⟩) (z : TwoChartTorsor.Hom (AlgHom.id k B) D D),
      f.base = b ∧ u.base ≫ g.base = u.base ≫ b ∧
      (∀ j, g.base.hom (e (MvPolynomial.X j)) = ↑(t ^ w j) * b.hom (e (MvPolynomial.X j))) ∧
      mapTwisted z.homOverlap (mapTwisted f.map.homOverlap s) = mapTwisted g.map.homOverlap s := by
  obtain ⟨D, ⟨a⟩⟩ := U.family.exists_hom b.hom
  let f : U ⟶ ⟨B, D⟩ := ⟨b, a⟩
  obtain ⟨g, hg, hg'⟩ := ChartFamily.exists_comp_eq_of_polynomial he (u ≫ f) fun j ↦
    ↑(t ^ w j) * b.hom (e (MvPolynomial.X j))
  obtain ⟨z, hz⟩ := hs.exists_scaling t hg.symm hg'
  exact ⟨D, f, g, z, rfl, congrArg ChartFamily.Map.base hg, hg', hz⟩

end

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {i : H →ₐc[k] L} {r : L →ₐc[k] H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b)

/-- A bundle comes from a subgroup exactly when its family on the charts does. -/
theorem exists_familyAlong_iff_exists_hom
    [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom] :
    (∃ V, Nonempty (FamilyAlong i B.family V)) ↔
      ∃ W, Nonempty ((inducedFunctor X (groupMap i)).obj W ⟶ b) := by
  refine ⟨fun ⟨V, ⟨v⟩⟩ ↦ ?_, fun ⟨W, ⟨f⟩⟩ ↦ ?_⟩
  · obtain ⟨T, q₀, q₁, h⟩ := exists_isRealisation_torsor V
    let W : BunPoint X ((Spec (.of L)).asOver (Spec (.of k))) := ⟨b.algebra, T⟩
    let A : Restriction C W := ⟨V, q₀, q₁, h⟩
    obtain ⟨m, hm⟩ := exists_isRestrictionAlong_of_mapAlong B A
      (v.mapAlong (𝟙 (⟨b.algebra, B.family⟩ : ChartFamily H C.toTwoChartCurve)))
    obtain ⟨g, -⟩ := (bunStack X _).exists_factor m (𝟙 b) (𝟙 b.algebra)
      (((bunStack X _).p.map_id b).trans (hm.base.trans (Category.comp_id _).symm))
    exact ⟨W, ⟨g⟩⟩
  · let A := restriction C W
    let D := restriction C ((inducedFunctor X (groupMap i)).obj W)
    obtain ⟨v⟩ := nonempty_familyAlong_inducedFunctor A D
    obtain ⟨V, ⟨a⟩⟩ := A.family.exists_hom f.map.hom
    exact ⟨V, ⟨v.map (D.hom B f) a⟩⟩

variable {U : TwoChartTorsor L C.toTwoChartCurve b.algebra}
  {σ₀ : HomAlong i (AlgHom.id k _) B.family.P₀ U.P₀}
  {σ₁ : HomAlong i (AlgHom.id k _) B.family.P₁ U.P₁} {s : twistedPoints i r U.P}
  (h : (σ₀.map B.family.ι₀ U.ι₀).move s = σ₁.map B.family.ι₁ U.ι₁)
include h

/-- A bundle with sections over the charts has two maps to one bundle if the images of its twisted
point under two maps differ by an automorphism. -/
theorem exists_hom_hom {D : ChartFamily L C.toTwoChartCurve}
    (f g : (⟨b.algebra, U⟩ : ChartFamily L _) ⟶ D)
    (z : TwoChartTorsor.Hom (AlgHom.id k D.base) D.family D.family)
    (hz : mapTwisted z.homOverlap (mapTwisted f.map.homOverlap s) = mapTwisted g.map.homOverlap s) :
    ∃ (T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ (algSpec _).obj (op D.base)))
      (f' g' : b ⟶ ⟨D.base, T⟩), f'.map = f.base ∧ g'.map = g.base := by
  obtain ⟨Y, ⟨a⟩⟩ := B.family.exists_hom f.base.hom
  obtain ⟨a'⟩ := exists_familyHom_of_twist a f.map g.map z h hz
  obtain ⟨T, q₀, q₁, h'⟩ := exists_isRealisation_torsor Y
  let B' : Restriction C (⟨D.base, T⟩ : BunPoint X _) := ⟨Y, q₀, q₁, h'⟩
  obtain ⟨t, -⟩ := B.exists_hom_eq B' (f := f.base) a
  obtain ⟨t', -⟩ := B.exists_hom_eq B' (f := g.base) a'
  exact ⟨T, ⟨f.base, t⟩, ⟨g.base, t'⟩, rfl, rfl⟩

/-- A bundle with sections over the charts comes from the Levi subgroup after a map exactly when the
coordinates of its twisted point become zero. -/
theorem exists_hom_iff_of_isUniversalPoint (hir : ∀ x, i (r x) = x)
    [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
    {F : ChartFamily L C.toTwoChartCurve} {u : F ⟶ ⟨b.algebra, U⟩} {d : ℕ}
    {e : MvPolynomial (Fin d) F.base ≃ₐ[k] b.algebra}
    (he : ∀ a, e (MvPolynomial.C a) = u.base.hom a) {w : Fin d → ℕ}
    (hs : IsUniversalPoint (i := i) (r := r) u (fun j ↦ e (MvPolynomial.X j)) w s)
    {b' : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (m : b ⟶ b') :
    (∃ W, Nonempty ((inducedFunctor X (groupMap i)).obj W ⟶ b')) ↔
      ∀ j, m.map.hom (e (MvPolynomial.X j)) = 0 := by
  let B' := restriction C b'
  obtain ⟨V, ⟨v⟩⟩ := U.exists_hom m.map.hom
  rw [← exists_familyAlong_iff_exists_hom B',
    exists_familyAlong_iff hir (move_mapTwisted_eq (B.hom B' m) v h)]
  exact hs.exists_mul_eq_iff he (D := ⟨b'.algebra, V⟩) ⟨m.map, v⟩

omit h

variable [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]

attribute [local instance] DerivedGeometry.ClassicalPrestack.ContractingChart.commRing
  DerivedGeometry.ClassicalPrestack.ContractingChart.algebra

/-- **A contracting chart from a universal twisted point.** -/
theorem exists_contractingChart_of_isUniversalPoint {K : Type u} [CommRing K] [HopfAlgebra k K]
    {π : K →ₐc[k] H} [IsAffineHom ((Spec (.of K)).asOver (Spec (CommRingCat.of k))).hom]
    [Flat ((Spec (.of K)).asOver (Spec (CommRingCat.of k))).hom]
    [LocallyOfFinitePresentation ((Spec (.of K)).asOver (Spec (CommRingCat.of k))).hom]
    (hir : ∀ x, i (r x) = x)
    (hsec : ∀ {S : Type u} [CommRing S] [Algebra k S] {E : AffineTorsor k H S}
      {V : AffineTorsor k L S} (h : HomAlong r (AlgHom.id k S) V E),
      ∃ σ : HomAlong i (AlgHom.id k S) E V, σ.toAlgHom.comp h.toAlgHom = AlgHom.id k V.A)
    {F : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))} (hF : Algebra.Smooth k F.algebra)
    (A : Restriction C F) {d : ℕ} {w : Fin d → ℕ} (hw : ∀ j, 0 < w j)
    (hp : ∀ {U : ChartFamily L C.toTwoChartCurve}
      (u : (⟨F.algebra, A.family⟩ : ChartFamily L _) ⟶ U)
      (e : MvPolynomial (Fin d) F.algebra ≃ₐ[k] U.base),
      (∀ a, e (MvPolynomial.C a) = u.base.hom a) → ∃ s : twistedPoints i r U.family.P,
        IsUniversalPoint u (fun j ↦ e (MvPolynomial.X j)) w s)
    (hE : ∀ {E : StructuredArrow F (inducedFunctor X (groupMap r))}, Limits.IsInitial E →
      (bunStack X ((Spec (.of K)).asOver (Spec (.of k)))).HasInfinitesimalLifting
        ((inducedFunctor X (groupMap π)).obj E.right)) :
    ∃ (E : StructuredArrow F (inducedFunctor X (groupMap r)))
      (c : (bunStack X ((Spec (.of K)).asOver (Spec (.of k)))).ContractingChart)
      (g : (inducedFunctor X (groupMap π)).obj E.right ≅ c.point) (q : F.algebra →ₐ[k] c.base),
      Nonempty (Limits.IsInitial E) ∧ Function.Bijective q ∧
      (∀ a, c.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
        MvPolynomial.C (q a)) ∧
      ∀ (e : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (f : E.right ⟶ e),
        Function.Bijective (algebraMap k e.algebra) →
        (c.zeroIdeal.map ((bunStack X _).p.map
          (g.inv ≫ (inducedFunctor X (groupMap π)).map f)).hom ≠ ⊤ ↔
          ∃ W, Nonempty ((inducedFunctor X (groupMap i)).obj W ⟶ e)) := by
  let R := MvPolynomial (Fin d) F.algebra
  obtain ⟨V, ⟨a⟩⟩ := A.family.exists_hom (IsScalarTower.toAlgHom k F.algebra R)
  let U : ChartFamily L C.toTwoChartCurve := ⟨.of k R, V⟩
  let u : (⟨F.algebra, A.family⟩ : ChartFamily L _) ⟶ U := ⟨CommAlgCat.ofHom _, a⟩
  let e : R ≃ₐ[k] U.base := AlgEquiv.refl
  obtain ⟨s, hs⟩ := hp u e fun _ ↦ rfl
  obtain ⟨T, m, B, σ₀, σ₁, hm, hσ, ⟨hI⟩⟩ :=
    exists_isInitial_structuredArrow hir A u s hs.existsUnique hsec
  let I := inducedFunctor X (groupMap π)
  obtain ⟨c, g, q, hq, hq', hz⟩ := DerivedGeometry.ClassicalPrestack.exists_contractingChart_iso
    (X := bunStack X ((Spec (.of K)).asOver (Spec (.of k)))) hw (x := I.obj ⟨U.base, T⟩) (hE hI) e
    fun {B'} b t ↦ by
      obtain ⟨D, f, g, z, hf, hg, hg', hz⟩ := hs.exists_hom_hom (fun _ ↦ rfl) b t
      obtain ⟨T', f', g', hf', hg''⟩ := exists_hom_hom B hσ f g z hz
      refine ⟨I.obj ⟨B', T'⟩, Iso.refl _, I.map f', I.map g',
        (Category.comp_id _).trans (hf'.trans hf), fun s ↦ ?_, fun j ↦
          (congrArg (fun f ↦ f.hom (MvPolynomial.X j)) hg'').trans (hg' j)⟩
      exact (congrArg (fun f ↦ f.hom (MvPolynomial.C s)) hg'').trans
        (congrArg (fun f ↦ f.hom s) hg)
  refine ⟨StructuredArrow.mk m, c, g, q, ⟨hI⟩, hq, fun a ↦ ?_, fun y f hy ↦ ?_⟩
  · exact (congrArg (fun f ↦ c.coordinates (((bunStack X _).p.map g.hom).hom (f.hom a))) hm).trans
      (hq' a)
  · exact (DerivedGeometry.ClassicalPrestack.map_ne_top_iff (X := bunStack X _)
      (x := I.obj y) hy _ _).trans ((hz (I.map f)).trans
        (exists_hom_iff_of_isUniversalPoint B hσ hir (fun _ ↦ rfl) hs f).symm)

end MainEquivalence

end
