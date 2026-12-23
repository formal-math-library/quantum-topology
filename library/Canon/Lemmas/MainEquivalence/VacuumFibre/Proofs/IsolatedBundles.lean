import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.BundleCharts
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.HalfTwisted
import Canon.Lemmas.MainEquivalence.VacuumFibre.IsolatedPoints
import Canon.Lemmas.MainEquivalence.VacuumFibre.MinimalFamily
import Canon.Lemmas.MainEquivalence.VacuumFibre.RootedMaps

/-!
# Charts in which a bundle is isolated

Each bundle on a curve whose vertical derivations are sums of locally nilpotent ones is a point of a
chart of the stack of bundles with as many coordinates as the bundle has first order deformations.
In every chart with this number of coordinates the points isomorphic to the bundle are isolated.

## Main results

* `MainEquivalence.exists_minimal_rootedChart`: the chart, on the gerbe of square roots of a line.
* `MainEquivalence.exists_isolated_point`: isolated points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry RightComodule
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation

namespace MainEquivalence

section Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {V : ClassicalPrestack k}
  {w₀ w x y : V.obj} {n : ℕ}

/-- **Isolated points**: let all functionals on the tangent vectors of a chart `w₀` at `x` be
covectors of the prestack.  Each point `y` of a chart with as many coordinates has a neighbourhood
in which at most `y` is isomorphic to `x`. -/
theorem exists_isolated_point (hV : V.HasAffineDiagonal)
    (c₀ : CoordinateSystem k (V.p.obj w₀) (Fin n)) [Algebra.Smooth k (V.p.obj w₀)]
    (hw₀ : V.HasInfinitesimalLifting w₀) {g₀ : w₀ ⟶ x} (h : ∀ φ, ∃ ξ : Covector x, ξ.toFun g₀ = φ)
    (hx : Function.Bijective (algebraMap k (V.p.obj x)))
    (c : CoordinateSystem k (V.p.obj w) (Fin n)) [Algebra.Smooth k (V.p.obj w)]
    (hw : V.HasInfinitesimalLifting w) (g : w ⟶ y)
    (hy : Function.Bijective (algebraMap k (V.p.obj y))) :
    ∃ (w' : V.obj) (g' : w' ⟶ y), Algebra.Smooth k (V.p.obj w') ∧ V.HasInfinitesimalLifting w' ∧
      ∀ ⦃v : V.obj⦄ (a : w' ⟶ v) (_ : x ⟶ v), ∃ t : y ⟶ v, g' ≫ t = a := by
  have : Algebra.Smooth k (V.p.obj x) :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId k (V.p.obj x)) hx)
  -- fibre products with charts
  have hcop {b : V.obj} (hb : V.HasInfinitesimalLifting b) [Algebra.Smooth k (V.p.obj b)]
      (q : V.obj) [Algebra.Smooth k (V.p.obj q)] : ∃ (v : V.obj) (m : b ⟶ v) (n : q ⟶ v),
        (∀ {y : V.obj} (f : b ⟶ y) (g : q ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g) ∧
          (V.p.map n).hom.toRingHom.Smooth := by
    obtain ⟨v, m, n, h, hft⟩ := hV b q
    have := hft inferInstance inferInstance
    exact ⟨v, m, n, h, smooth_of_coproduct hb fun f g ↦ by simpa only [and_comm] using h g f⟩
  have hcop' {b : V.obj} (q : V.obj) : ∃ (v : V.obj) (m : b ⟶ v) (n : q ⟶ v),
      ∀ ⦃y : V.obj⦄ (f : b ⟶ y) (g : q ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
    obtain ⟨v, m, n, h, -⟩ := hV b q
    exact ⟨v, m, n, fun _ ↦ h⟩
  have hsm : HaveSmoothCoproduct w₀ w₀ := by
    obtain ⟨v, m, n, h, hft⟩ := hV w₀ w₀
    have := hft inferInstance inferInstance
    exact ⟨v, m, n, h, smooth_of_coproduct hw₀ h, smooth_of_coproduct hw₀ (n := m) fun f g ↦ by
      simpa only [and_comm] using h g f⟩
  obtain ⟨v, m, n, hv, hn⟩ := hcop hw x
  have : Algebra.Smooth k (V.p.obj v) := smooth_of_smooth_map hn
  obtain ⟨f, w', j, e, g', hj, -, H⟩ := exists_chart_factor m n (fun f g ↦ (hv f g).exists) hx.2
    (fun y g ⟨u⟩ hy ↦ exists_covector_of_coordinates hw₀ hcop' hsm hw hcop' c₀ c h u hy.2 g) g hy
  have hw' := hw.away j f e hj
  have : Algebra.Smooth k (Localization.Away f) := .comp k (V.p.obj w) _
  have : Algebra.Smooth k (V.p.obj w') := .of_equiv (CommAlgCat.algEquivOfIso e)
  refine ⟨w', g', this, hw', fun v a b ↦ ?_⟩
  obtain ⟨v', a', b', hv', hb'⟩ := hcop hw' x
  have : Algebra.Smooth k (V.p.obj v') := smooth_of_smooth_map hb'
  obtain ⟨t, ht⟩ := H a' b' inferInstance (Algebra.Smooth.isReduced_of_field k)
  obtain ⟨s, ⟨rfl, -⟩, -⟩ := hv' a b
  exact ⟨t ≫ s, by rw [← Category.assoc, ht]⟩

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- **A chart with as many coordinates as deformations** at a bundle, on the gerbe of square roots
of a line. -/
theorem exists_minimal_rootedChart (hG : HopfAlgebra.IsReductive k H) {C : TwoChartCover X.hom}
    (hT : ∀ T : TwoChartTorsor H C.toTwoChartCurve k,
      verticalDerivations T.P ≤ Submodule.span k (nilpotentDerivations T.P))
    (x : (squareRootGerbe L).obj)
    (hx : Function.Bijective (algebraMap k ((squareRootGerbe L).p.obj x))) :
    ∃ (n : ℕ) (w : (squareRootGerbe L).obj)
      (_ : CoordinateSystem k ((squareRootGerbe L).p.obj w) (Fin n)) (g : w ⟶ x),
      Algebra.Smooth k ((squareRootGerbe L).p.obj w) ∧
        (squareRootGerbe L).HasInfinitesimalLifting w ∧
        ∀ φ, ∃ ξ : Covector x, ξ.toFun g = φ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  let P : SquareRootPoint L := x
  let K := P.point.algebra
  let u : k ≃ₐ[k] K := .ofBijective (Algebra.ofId k K) hx
  obtain ⟨T₀, ⟨h₀⟩⟩ := (restriction C P.point).family.exists_hom u.symm.toAlgHom
  obtain ⟨τ, B, rfl⟩ := exists_restriction_family_eq C T₀
  obtain ⟨n, w, c, g, m, hw, hw', hm, hξ⟩ := exists_minimal_chart hμ L B (hT _)
  obtain ⟨h₁, -⟩ := h₀.exists_factor (χ := u.toAlgHom)
    (AlgHom.ext fun a ↦ (u.apply_symm_apply a).symm) (.id _)
  obtain ⟨i, -⟩ := B.exists_hom_eq (restriction C P.point) (f := CommAlgCat.ofHom u.toAlgHom) h₁
  let P₀ : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨.of k k, τ⟩
  let i' : P₀ ⟶ P.point := ⟨_, i⟩
  let Q₀ : SquareRootPoint L := .ofGenerator P₀ _ (span_singleton_map_eq_top L hm g)
  obtain ⟨g', hg'⟩ := exists_hom_ofGenerator_eq Q₀ Function.bijective_id hm (g : w ⟶ Q₀.point)
  obtain ⟨j, -⟩ := exists_hom_ofGenerator_eq P hx (span_singleton_map_eq_top L hm g) i'
  have hξ' (g' : w ⟶ P₀) (h : g' = g) (φ : tangentVectors g'.map.hom →ₗ[k] k) :
      ∃ ξ : Covector (X := bunStack X _) P₀, ξ.toFun g' = φ := by
    subst h
    exact hξ φ
  let W : (squareRootGerbe L).obj := SquareRootPoint.ofGenerator w m hm
  have hW : (squareRootGerbe L).HasInfinitesimalLifting W :=
    SquareRootPoint.hasInfinitesimalLifting_ofGenerator two_ne_zero.isUnit hm hw'
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj W) := hw
  have hc (b : (squareRootGerbe L).obj) : ∃ (v : (squareRootGerbe L).obj) (m : W ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : (squareRootGerbe L).obj⦄ (f : W ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y,
        m ≫ t = f ∧ n ≫ t = g := by
    obtain ⟨v, m, n, h, -⟩ := exists_coproduct_squareRootGerbe_bunStack L W b
    exact ⟨v, m, n, fun _ ↦ h⟩
  refine ⟨n, W, c, g' ≫ j, hw, hW, exists_covector_of_coordinates hW hc
    (haveSmoothCoproduct L hW hW) hW hc c c (x := Q₀) (g := g') (fun φ ↦ ?_) j hx.2 (g' ≫ j)⟩
  obtain ⟨ξ, hξ⟩ := hξ' g'.point hg' φ
  exact ⟨SatakeTheory.MainEquivalence.rootCovector ξ, hξ⟩

end MainEquivalence
