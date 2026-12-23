import Canon.Lemmas.SatakeTheory.VacuumChart.GerbeChart
import Canon.Lemmas.SatakeTheory.VacuumChart.Slice

/-!
# The vacuum chart

The gerbe of square roots of a line on the stack of bundles has a smooth chart around an atlas of
the bundles with fixed torus bundle. The coordinates of positive weight are those of the atlas, and
characters given by functionals, as the extension character, are linear forms in the coordinates of
weight one. The multiplicative group may act on the chart through any finite number of cocharacters
of the torus.

## Main results

* `SatakeTheory.CoarseFunctor.exists_rootChart`
* `SatakeTheory.CoarseFunctor.exists_vacuumChart`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry AlgebraicGeometry.SplitTorus HopfAlgebra
open BunUnipotent LanglandsStatement DerivedGeometry.ClassicalPrestack
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)

universe u

namespace SatakeTheory.CoarseFunctor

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
  {T₀ : TwoChartTorsor H D.toTwoChartCurve k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) D.toTwoChartCurve k} (r₀ : FamilyAlong P.torus T₀ U₀)
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition (overlapPoint D c)))
  {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hc₀ hc₁ F₀ in
/-- **Charts around the bundles with fixed torus bundle.** The point `a₀` is an atlas of these
bundles, whose fibres have the dimension of the space of sections of the adjoint bundle in negative
weights. The coordinates of a chart around it belong to roots or have weight zero for the torus: at
the origin, which is the bundle induced from the torus bundle, the coordinate fields have classes of
these weights, and the classes of those of positive weight are independent. The multiplicative group
acts through any finite number of cocharacters. -/
theorem exists_rootChart {deg : Λ →+ ℤ} (hdeg : ∀ α ∈ P.positiveRoots, 0 < deg α ∧ 2 ∣ deg α)
    {ι : Type*} [Finite ι] (l' : ι → Λ →+ ℤ) :
    ∃ (n N : ℕ) (a₀ : BunUnipotentPoint P.toBorelTorus X F) (S : AffineSpaceChart
        (squareRootGerbe L) ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) n)
        (σ : ι → Scaling S.point) (A : Restriction (H := H) D S.point.point)
        (κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)) (χ : Fin n → Λ),
      (∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
        (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      (∀ ψ l, HasRootFunctionals c ψ l → ∃ value : Fin n → k,
        (∀ j, value j ≠ 0 → -χ j ∈ P.simpleRoots) ∧ (∀ α, l α ≠ 0 → ∃ j, -χ j = α ∧ value j ≠ 0) ∧
          lineValue ψ a₀ =
            ∑ j, value j • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord j)) ∧
      AreOriginRows hd S.coordinates A.family κ ∧ (∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) ∧
      (∀ j, χ j ≠ 0 → κ j ∉ LinearMap.range (T₀.cech _ 0)) ∧ (∀ j, 2 * S.weight j = -deg (χ j)) ∧
      N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg) ∧
      (∀ m j, S.coordinates.coord j ∈ (σ m).functionWeight (2 * l' m (χ j))) ∧
      (∀ ν : Λ →+ ℤ, HasReductionDegrees P.torus ν U₀ (w := A.obj)
        (Ideal.span (S.coordinates.coord '' {j | ν (χ j) ≠ 0}))) ∧
      ∀ x : Fin n → k, (∀ j, S.weight j ≤ 0 → x j = 0) →
        ∑ j, x j • κ j ∈ LinearMap.range (T₀.cech _ 0) → x = 0 := by
  classical
  -- the tactics below are faster without the long statement
  refine by_contra fun h₀ ↦ ?_
  have hdc := (FDComod.isComatrix_of_coact (M := adjointComodule k H) hd).transpose_antipode
  obtain ⟨r, χ, v, hχ, hv, hbasis⟩ := exists_weightBasis r₀ hdc fun ψ ↦ -ψ ∈ P.positiveRoots
  have hχ₀ (i) : χ i ≠ 0 := neg_ne_zero.1 (hχ i).1
  obtain ⟨T', ⟨j⟩⟩ := T₀.exists_hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k))
  choose η hη using fun i ↦
    exists_nilpotentDerivation j.homOverlap (weightDerivation r₀ hd (hχ₀ i) (hv i))
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨E, u, hu, G, w, hw, W, ⟨h⟩, ⟨N, hcard, hN⟩, hchar⟩ :=
    exists_slicePoint hG D c hc₀ hc₁ r₀ F₀ hd hχ hχ₀ hv hbasis j hη
  let a₀ : BunUnipotentPoint P.toBorelTorus X F := ⟨⟨_, E⟩, u, hu, G, w, hw⟩
  obtain ⟨m, S, σ, A, κ, ω, hvalue, hzero, hκ, hω, hω₀, hweight, hσ, hν, hind⟩ :=
    exists_gerbeChart D hG r₀ hd hdeg l' hχ hχ₀ hv hbasis j hη
      (a := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) W ⟨𝟙 _, h⟩
      Function.bijective_id
  refine h₀ ⟨m, N, a₀, S, σ, A, κ, ω, hN, fun ψ l hψ ↦ ?_, ?_, hω, hω₀, hweight,
    hcard deg fun α hα ↦ (hdeg α hα).1, hσ, hν, hind⟩
  · obtain ⟨value, hval, hl, hsum⟩ := hchar ψ l hψ
    obtain ⟨value', h₁, h₂, h₃⟩ := hvalue value
    refine ⟨value', fun j hj ↦ ?_, fun α hα ↦ ?_, hsum.trans h₃⟩
    · obtain ⟨i, hi, hi₀⟩ := h₁ j hj
      exact hi ▸ (hval i hi₀).fst
    · obtain ⟨i, hi, hi₀⟩ := hl α hα
      obtain ⟨j, hj, hj₀⟩ := h₂ i hi₀
      exact ⟨j, hj ▸ hi, hj₀⟩
  · obtain ⟨p, hp, hθ⟩ := exists_hom_origin (.id T₀) j η
    obtain ⟨p', hp'⟩ := h.exists_agrees_factor (AlgHom.comp_id _) (p.ofTwist hθ)
    have hz (i) : MvPolynomial.aevalTower (.id k k) (0 : Fin r → k) (.X i) = 0 :=
      MvPolynomial.aevalTower_X _ _ i
    exact ⟨_, p'.comp (A.hom W S.slice.point), (hzero (CommAlgCat.ofHom _)).2 hz,
      hκ hz p' fun x ↦ (DFunLike.congr_fun hp'.2.2.2 _).trans (hp x)⟩

include hG hc₀ hc₁ F₀ in
/-- **The vacuum chart.** The point `a₀` is an atlas of the bundles with fixed torus bundle, whose
fibres have the dimension of the space of sections of the adjoint bundle in negative weights. A
chart around it has coordinates of weights given by the heights of roots: at the origin, which is
the bundle induced from the torus bundle, the coordinate fields have classes of these roots, and the
classes of those of positive weight are independent. The multiplicative group acts also through any
finite number of other cocharacters. -/
theorem exists_vacuumChart {ι : Type*} [Finite ι] (l' : ι → Λ →+ ℤ) :
    ∃ (n N : ℕ) (a₀ : BunUnipotentPoint P.toBorelTorus X F) (S : SliceChart (squareRootGerbe L)
        ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) n)
        (σ : ι → Scaling S.point) (A : Restriction (H := H) D S.point.point)
        (κ : Fin n → T₀.P.rows fun i j ↦ antipode k (d j i)) (χ : Fin n → Λ) (deg : Λ →+ ℤ),
      (∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
        (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
          ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
            ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      (∀ ψ l, HasRootFunctionals c ψ l → ∃ value : Fin n → k,
        (∀ j, value j ≠ 0 → -χ j ∈ P.simpleRoots) ∧ (∀ α, l α ≠ 0 → ∃ j, -χ j = α ∧ value j ≠ 0) ∧
          lineValue ψ a₀ =
            ∑ j, value j • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord j)) ∧
      AreOriginRows hd S.coordinates A.family κ ∧ (∀ j, κ j ∈ weightRows r₀.hom _ (χ j)) ∧
      (∀ j, χ j ≠ 0 → κ j ∉ LinearMap.range (T₀.cech _ 0)) ∧ (∀ α ∈ P.simpleRoots, deg α = 2) ∧
      (∀ j, 2 * S.weight j = -deg (χ j)) ∧
      N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg) ∧
      (∀ m j, S.coordinates.coord j ∈ (σ m).functionWeight (2 * l' m (χ j))) ∧
      (∀ ν : Λ →+ ℤ, HasReductionDegrees P.torus ν U₀ (w := A.obj)
        (Ideal.span (S.coordinates.coord '' {j | ν (χ j) ≠ 0}))) ∧
      ∀ x : Fin n → k, (∀ j, S.weight j ≤ 0 → x j = 0) →
        ∑ j, x j • κ j ∈ LinearMap.range (T₀.cech _ 0) → x = 0 := by
  classical
  obtain ⟨deg, -, hdeg, hsimple⟩ := P.exists_isPositiveGrading_height hG
  obtain ⟨n, N, a₀, S, σ, A, κ, χ, ha₀, hψ, hκ, hχ, hχ₀, hdeg', hN, hσ, hν, hind⟩ :=
    exists_rootChart hG i D c hc₀ hc₁ r₀ F₀ hd hdeg fun m : Option ι ↦ m.elim (-deg) l'
  refine ⟨n, N, a₀, { S with
    scaling := σ none
    scale := 4
    scale_pos := four_pos
    coord_mem := fun j ↦ ?_ }, fun m ↦ σ (some m), A, κ, χ, deg, ha₀, hψ, hκ, hχ, hχ₀,
    fun α hα ↦ (hsimple _ (P.simpleRoots_subset hα)).2 hα, hdeg', hN, fun m ↦ hσ (some m), hν,
    hind⟩
  have h : 4 * S.weight j = 2 * (-deg) (χ j) := by
    rw [AddMonoidHom.neg_apply, ← hdeg']
    ring
  exact h ▸ hσ none j

end SatakeTheory.CoarseFunctor
