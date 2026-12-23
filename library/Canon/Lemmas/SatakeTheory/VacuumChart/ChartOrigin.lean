import Canon.Lemmas.SatakeTheory.VacuumChart.GerbeChart
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceOrigin

/-!
# The vacuum chart and its origin

The gerbe of square roots of a line on the stack of bundles has a smooth chart around an atlas of
the bundles with fixed torus bundle. Its origin is the bundle induced from the torus bundle, and the
atlas maps to this bundle there alone.

## Main results

* `SatakeTheory.CoarseFunctor.exists_vacuumChart_origin`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SplitTorus HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent
open LanglandsStatement DerivedGeometry.ClassicalPrestack
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong)
open LanglandsStatement.BunUnipotentPoint (IsTorusSection ofField)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

universe u

namespace SatakeTheory.CoarseFunctor

attribute [local instance] IsTorusSection.finitePresentation_torus

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  (D : TwoChartCover X.hom)
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)
  {E₀ : SchemeTorsor P.toBorelTorus.borelGroup
    (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
  {u₀ : E₀.tot ⟶ F.tot} (hu₀ : InducesTorusTorsor (fst X _) E₀ F u₀)
  {G₀ : SchemeTorsor P.toBorelTorus.ambientGroup
    (X ⊗ (algSpec (CommRingCat.of k)).obj (.op (.of k k)))}
  {w₀ : E₀.tot ⟶ G₀.tot} (hw₀ : InducesGroupTorsor (𝟙 _) E₀ G₀ w₀)
  {s₀ : (ofField hu₀ hw₀).torusTorsor.tot ⟶ E₀.tot} (hs₀ : IsTorusSection s₀)
  (A₀ : Restriction (H := H) D ⟨.of k k, G₀⟩)
  (B₀ : Restriction (H := AddMonoidAlgebra k Λ) D ⟨.of k k, (ofField hu₀ hw₀).torusTorsor⟩)
  {r₀ : FamilyAlong P.torus A₀.family B₀.family}
  (hr₀ : IsRealisationAlong A₀.map₀ A₀.map₁ B₀.map₀ B₀.map₁ hs₀.toGroup r₀)
  {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hc₀ hc₁ hr₀ in
/-- **The vacuum chart** around the bundles with fixed torus bundle and its origin, the bundle
induced from the torus bundle. -/
theorem exists_vacuumChart_origin :
    ∃ (n N : ℕ) (a₀ : BunUnipotentPoint P.toBorelTorus X F) (S : SliceChart (squareRootGerbe L)
        ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) n)
        (A : Restriction (H := H) D S.point.point) (f₀ : a₀ ⟶ ofField hu₀ hw₀)
        (κ : Fin n → A₀.family.P.rows fun i j ↦ antipode k (d j i)) (χ : Fin n → Λ) (deg : Λ →+ ℤ),
      (∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
        (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      (∀ ψ l, HasRootFunctionals c ψ l → ∃ value : Fin n → k,
        (∀ j, value j ≠ 0 → -χ j ∈ P.simpleRoots) ∧ (∀ α, l α ≠ 0 → ∃ j, -χ j = α ∧ value j ≠ 0) ∧
          lineValue ψ a₀ =
            ∑ j, value j • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord j)) ∧
      (∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f f' : a₀ ⟶ y),
        (∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f')).hom
          (S.coordinates.coord j) = 0) →
        ∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f)).hom
          (S.coordinates.coord j) = 0) ∧
      (∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f₀)).hom
        (S.coordinates.coord j) = 0) ∧
      AreRowsAt hd S.coordinates (A.hom A₀ (S.slice ≫ (rootSection _ i).map f₀).point) κ ∧
      (∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) ∧ (∀ α ∈ P.simpleRoots, deg α = 2) ∧
      (∀ j, 2 * S.weight j = -deg (χ j)) ∧
      N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg) ∧
      ∀ x : Fin n → k, (∀ j, S.weight j ≤ 0 → x j = 0) →
        ∑ j, x j • κ j ∈ LinearMap.range (A₀.family.cech _ 0) → x = 0 := by
  classical
  -- the tactics below are faster without the long statement
  refine by_contra fun hne ↦ ?_
  obtain ⟨deg, -, hdeg, hsimple⟩ := P.exists_isPositiveGrading_height hG
  have hdc := (FDComod.isComatrix_of_coact (M := adjointComodule k H) hd).transpose_antipode
  obtain ⟨r, χ, v, hχ, hv, hbasis⟩ := exists_weightBasis r₀ hdc fun ψ ↦ -ψ ∈ P.positiveRoots
  have hχ₀ (i) : χ i ≠ 0 := neg_ne_zero.1 (hχ i).1
  obtain ⟨T', ⟨j⟩⟩ := A₀.family.exists_hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k))
  choose η hη using fun i ↦
    exists_nilpotentDerivation j.homOverlap (weightDerivation r₀ hd (hχ₀ i) (hv i))
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨E, u, hu, G, w, hw, W, h, ⟨f₀, hf₀, hf₀'⟩, honly, ⟨N, hcard, hN⟩, hchar⟩ :=
    exists_bundlePoint_origin hG D c hc₀ hc₁ hu₀ hw₀ hs₀ A₀ B₀ hr₀ hd hχ hχ₀ hv hbasis j hη
  let a₀ : BunUnipotentPoint P.toBorelTorus X F := ⟨⟨_, E⟩, u, hu, G, w, hw⟩
  obtain ⟨m, S, σ, A, κ, ω, hvalue, hzero, hκ, hω, -, hweight, hσ, -, hind⟩ :=
    exists_gerbeChart D hG r₀ hd hdeg (fun _ : Unit ↦ -deg) hχ hχ₀ hv hbasis j hη
      (a := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) W ⟨𝟙 _, h⟩
      Function.bijective_id
  have horigin {y : BunUnipotentPoint P.toBorelTorus X F} (f : a₀ ⟶ y) :
      (∀ j, ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f)).hom
        (S.coordinates.coord j) = 0) ↔ ∀ i, f.borel.map.hom (.X i) = 0 := by
    have hf (x) : ((squareRootGerbe L).p.map (S.slice ≫ (rootSection _ i).map f)).hom x =
        f.borel.map.hom (((squareRootGerbe L).p.map S.slice).hom x) :=
      congrArg (fun g ↦ g.hom (S.slice.point.map.hom x)) f.group_map
    simp only [hf]
    exact hzero f.borel.map
  refine hne ⟨m, N, a₀, { S with
    scaling := σ ⟨⟩
    scale := 4
    scale_pos := four_pos
    coord_mem := fun j ↦ ?_ }, A, f₀, κ, ω, deg, hN, fun ψ l hψ ↦ ?_,
    fun f f' hf' ↦ (horigin f).2 (honly f f' ((horigin f').1 hf')), (horigin f₀).2 hf₀, ?_, hω,
    fun α hα ↦ (hsimple _ (P.simpleRoots_subset hα)).2 hα, hweight,
    hcard deg fun α hα ↦ (hdeg α hα).1, hind⟩
  · have h : 4 * S.weight j = 2 * (-deg) (ω j) := by
      rw [AddMonoidHom.neg_apply, ← hweight]
      ring
    exact h ▸ hσ ⟨⟩ j
  · obtain ⟨value, hval, hl, hsum⟩ := hchar ψ l hψ
    obtain ⟨value', h₁, h₂, h₃⟩ := hvalue value
    refine ⟨value', fun j hj ↦ ?_, fun α hα ↦ ?_, hsum.trans h₃⟩
    · obtain ⟨i, hi, hi₀⟩ := h₁ j hj
      exact hi ▸ (hval i hi₀).fst
    · obtain ⟨i, hi, hi₀⟩ := hl α hα
      obtain ⟨j, hj, hj₀⟩ := h₂ i hi₀
      exact ⟨j, hj ▸ hi, hj₀⟩
  · exact A.hom_comp W A₀ S.slice.point f₀.group ▸ hκ (z := f₀.group.map.hom)
      (fun i ↦ (congrArg (fun g ↦ g.hom (MvPolynomial.X i)) f₀.group_map).trans (hf₀ i))
      (W.hom A₀ f₀.group) hf₀'

end SatakeTheory.CoarseFunctor
