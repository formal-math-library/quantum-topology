import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterTransition
import Canon.Lemmas.LanglandsStatement.Whittaker.TransitionAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.TransitionMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.PointFrame
import Canon.Lemmas.SatakeTheory.VacuumChart.SectionCount
import Canon.Lemmas.SatakeTheory.VacuumChart.SimpleCoordinates

/-!
# Products of exponentials are an atlas of the bundles with fixed torus bundle

## Main results

* `SatakeTheory.CoarseFunctor.exists_slicePoint_section`: the atlas with its section on a chart.
* `SatakeTheory.CoarseFunctor.exists_slicePoint`
-/

noncomputable section

open TensorProduct CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open RightComodule HopfAlgebra HopfAlgebra.BorelTorus BunUnipotent BunUnipotent.Cospan
open AlgebraicGeometry.SplitTorus PositiveGradedBialgebra LanglandsStatement
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.CurveBridge
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (FamilyAlong)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  (D : TwoChartCover X.hom)
  (c : TwoCharts Λ X F (chartAlg X.hom D.U₀) (chartAlg X.hom D.U₁) (chartAlg X.hom (D.U₀ ⊓ D.U₁))
    (chartAlgRes X.hom inf_le_left) (chartAlgRes X.hom inf_le_right))
  (hc₀ : c.chart₀ = chartι D.isAffineOpen₀) (hc₁ : c.chart₁ = chartι D.isAffineOpen₁)

/-- The transition of the torus bundle over the overlap of the two-chart curve. -/
def overlapPoint : Multiplicative Λ →* D.toTwoChartCurve.A := c.point

omit [CharZero k] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [IsAddTorsionFree Λ] in
include hc₀ hc₁ in
/-- The lines of the torus bundle have finitely many independent sections. -/
private theorem finiteDimensional_ker (x : Λ) :
    FiniteDimensional k (LinearMap.ker (lineDifference (CommAlgCat.ofHom D.toTwoChartCurve.i₀)
      (CommAlgCat.ofHom D.toTwoChartCurve.i₁) (overlapPoint D c (Multiplicative.ofAdd x)))) := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := D.nonempty_inf
  let _ := HasDerivedCategory.standard X.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  have h₀₁ : IsAffineOpen (D.U₀ ⊓ D.U₁) := D.basicOpen_t ▸ D.isAffineOpen₀.basicOpen D.t
  obtain ⟨δ, hδ⟩ := BunUnipotent.TwoCharts.exists_characterDegree D.isAffineOpen₀ D.isAffineOpen₁
    h₀₁ D.sup_eq_top c hc₀ hc₁
  exact (hδ x).2.2.1

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
  [ConnectedSpace (PrimeSpectrum H)] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ] in
/-- The product of a point of the group and the transition of the torus bundle. -/
theorem lift_comp_comul {C : Picard.TwoChartCurve k} (t : Multiplicative Λ →* C.A) {R : Type u}
    [CommRing R] [Algebra k R] (f : H →ₐ[k] C.A ⊗[k] R) (τ : H →ₐ[k] AddMonoidAlgebra k Λ) (h : H) :
    (Algebra.TensorProduct.lift ((Algebra.TensorProduct.comm k C.A R).toAlgHom.comp f)
      ((Algebra.TensorProduct.map (IsScalarTower.toAlgHom k k R) (AlgHom.id k C.A)).comp
        ((TwoChartTorsor.torusTransition t).comp τ)) (fun _ _ ↦ .all _ _)).comp
          (Bialgebra.comulAlgHom k H) h =
      Algebra.TensorProduct.comm k C.A R (Algebra.TensorProduct.lift f
        ((Algebra.TensorProduct.includeLeft.comp (AddMonoidAlgebra.lift k C.A Λ t)).comp τ)
          (fun _ _ ↦ .all _ _) (Coalgebra.comul h)) := by
  rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
  generalize Coalgebra.comul (R := k) h = z
  induction z with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => simp [TwoChartTorsor.torusTransition]

variable {T₀ : TwoChartTorsor H D.toTwoChartCurve k}
  {U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) D.toTwoChartCurve k} (r₀ : FamilyAlong P.torus T₀ U₀)
  (F₀ : U₀.Frame (TwoChartTorsor.torusTransition (overlapPoint D c)))
  {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

include hG hc₀ hc₁ in
/-- **The bundle of a product of exponentials of positive root vectors**, with a section on a chart.
It is an atlas of `Bun_{N,F}`, on which characters given by functionals are linear forms in the
parameters of the simple roots. The bundles with trivial transition are its fibres at the origin, by
maps that take sections to sections, and have no maps from other fibres. -/
theorem exists_slicePoint_section {ρ : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hρ : ∀ f, P.productHom (ρ f) = f ⊗ₜ[k] 1) {r : ℕ} {χ : Fin r → Λ}
    (hχ : ∀ i, -χ i ∈ P.positiveRoots) (hχ₀ : ∀ i, χ i ≠ 0)
    {v : Fin r → T₀.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hbasis : ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₀.hom _ ψ, ∃! a : Fin r → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech _ 0))
    {T' : TwoChartTorsor H D.toTwoChartCurve (MvPolynomial (Fin r) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) T₀ T')
    {η : Fin r → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r₀ hd (hχ₀ i) (hv i)).1 a)) :
    ∃ (E : SchemeTorsor P.toBorelTorus.borelGroup
        (X ⊗ affineBase (.of k (MvPolynomial (Fin r) k))))
      (u : E.tot ⟶ F.tot) (hu : InducesTorusTorsor (fst X _) E F u)
      (G : SchemeTorsor P.toBorelTorus.ambientGroup
        (X ⊗ affineBase (.of k (MvPolynomial (Fin r) k))))
      (w : E.tot ⟶ G.tot) (hw : InducesGroupTorsor (𝟙 _) E G w)
      (W : Restriction (H := H) D ⟨.of k (MvPolynomial (Fin r) k), G⟩)
      (h : TwoChartTorsor.Hom (AlgHom.id k (MvPolynomial (Fin r) k))
        (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) W.family)
      (x : (c.frame (.of k (MvPolynomial (Fin r) k))).piece₀ ⟶ E.tot),
      (∃ (γ : _) (F' : W.family.Frame γ),
        algHomEquivSpec (F'.over₀.restrictScalars k) ≫ W.family.ι₀.specMap ≫ W.map₀ =
          chartSwap _ _ ≫ (c.frame (.of k (MvPolynomial (Fin r) k))).res₀ ≫ x ≫ w ∧
          ∀ a, F'.over₀ (h.map (j.map a)) = Algebra.TensorProduct.map
            (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) (.id k D.toTwoChartCurve.A)
              (F₀.over₀ (r₀.hom.toAlgHom a))) ∧
      let a₀ : BunUnipotentPoint P.toBorelTorus X F :=
        ⟨⟨.of k (MvPolynomial (Fin r) k), E⟩, u, hu, G, w, hw⟩
      (∀ {y : BunUnipotentPoint P.toBorelTorus X F} {x₀ x₁},
        (c.frame y.borel.algebra).IsTransition (borelProjection ρ) P.torusInclusion
          P.radicalInclusion y.borel.torsor y.toFixed x₀ x₁ (radicalPoint _ 1) →
        ∀ f : a₀.borel.algebra ⟶ y.borel.algebra, (∀ i, f.hom (.X i) = 0) →
          ∃ m : a₀ ⟶ y, m.borel.map = f ∧
            x₀ ≫ m.borel.torsor.hom = (c.frameMap m.borel.map).map₀ ≫ x) ∧
      (∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f f' : a₀ ⟶ y),
        (∀ i, f'.borel.map.hom (.X i) = 0) → ∀ i, f.borel.map.hom (.X i) = 0) ∧
      (∃ N : ℕ, (∀ deg : Λ →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < deg α) →
          N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg)) ∧
        ∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
          (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
            ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
              ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      ∀ ψ l, HasRootFunctionals c ψ l → ∃ value : Fin r → k,
        (∀ i, value i ≠ 0 → ∃ h : -χ i ∈ P.simpleRoots, l ⟨_, h⟩ ≠ 0) ∧
          (∀ α, l α ≠ 0 → ∃ i, -χ i = α ∧ value i ≠ 0) ∧
            lineValue ψ a₀ = ∑ i, value i • (.X i : MvPolynomial (Fin r) k) := by
  classical
  -- the tactics below are faster without the long statement
  refine by_contra fun h₀ ↦ ?_
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, hA, hdeg, hsimple⟩ := P.exists_isPositiveGrading_height hG
  obtain ⟨I, ⟨G⟩⟩ := exists_generators (k := k)
    (CharacterAction.conjugation P.isNormalised_radical).grading
  have := G.finite hA
  have := Fintype.ofFinite I
  obtain ⟨g, e, s, hg, hind, hspan, hs₀, hs, htri, hθ⟩ :=
    exists_triangular hG G hA (overlapPoint D c) r₀ F₀ hd hχ hχ₀ hv hbasis
  have hfin := fun i ↦ finiteDimensional_ker D c hc₀ hc₁ (G.degree i)
  obtain ⟨N, hcard, hN⟩ := P.exists_isCentredAtlas_of_triangular
    (CommAlgCat.ofHom D.toTwoChartCurve.i₀) (CommAlgCat.ofHom D.toTwoChartCurve.i₁)
    (overlapPoint D c) G hA g e hind hspan s hs hs₀ htri
  have hN : (P.radicalCospan (chartAlgRes X.hom (inf_le_left : D.U₀ ⊓ D.U₁ ≤ D.U₀))
    (chartAlgRes X.hom (inf_le_right : D.U₀ ⊓ D.U₁ ≤ D.U₁)) c.point).IsCentredAtlas s N := hN
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  let A₀ : CommAlgCat.{u} k := .of k (MvPolynomial (Fin r) k)
  obtain ⟨E, u, hu, G', w, hw, x₀, x₁, hE⟩ := BunUnipotentPoint.exists_isTransition hA hinj hρ c
    (s A₀ MvPolynomial.X)
  let W : Restriction (H := H) D ⟨A₀, G'⟩ := restriction D ⟨A₀, G'⟩
  obtain ⟨F₁, hF₁⟩ := TwoChartTorsor.Frame.exists_ofReduction r₀ F₀
  obtain ⟨F', hF'⟩ := TwoChartTorsor.Frame.exists_map j F₁
  have hF' (a) := (hF' a).trans (congrArg _ (hF₁ a))
  obtain ⟨F₂, hF₂⟩ := TwoChartTorsor.Frame.exists_twist F' _ (hθ j hη F' hF')
  obtain ⟨F₃, hF₃⟩ := exists_frame_of_isTransition c hc₀ hc₁ hE hw W
    (lift_comp_comul (overlapPoint D c) _ _)
  obtain ⟨h, hh⟩ := F₂.exists_hom F₃
  refine h₀ ⟨E, u, hu, G', w, hw, W, h, x₀, ⟨_, F₃, hF₃, ?_⟩, ?_, ?_, ⟨N, fun deg' hdeg' ↦
    eq_finrank_negativeSections hG G hA r₀ F₀ hd hdeg' hind hspan hcard, ?_⟩, ?_⟩
  · intro a
    exact (hh _).trans ((hF₂ _).trans (hF' a))
  · intro y x₀ x₁ hy f hf
    exact BunUnipotentPoint.exists_hom_of_isCentredAtlas hA hinj hρ c
      (y := ⟨⟨A₀, E⟩, u, hu, G', w, hw⟩) (v := MvPolynomial.X) hN hE hy f hf
  · intro y f f' hf'
    exact BunUnipotentPoint.eq_zero_of_hom hA hinj hρ c
      (y := ⟨⟨A₀, E⟩, u, hu, G', w, hw⟩) (v := MvPolynomial.X) hN hE f f' hf'
  · intro a
    exact BunUnipotentPoint.exists_coproduct_of_isAtlas hA hinj hρ c hN.toIsAtlas hu hw hE a
  intro ψ l hψ
  obtain ⟨hl, a, ha, hval⟩ := hψ
  have hs₁ (i) (hi : G.degree i ∈ P.simpleRoots) :
      G.coord (s A₀ MvPolynomial.X) i = ∑ j with g j = i, e j ⊗ₜ MvPolynomial.X j := by
    have h := htri A₀ MvPolynomial.X 0 i fun j hj ↦ by
      have := hdeg _ (hg j ▸ hχ j)
      have := (hsimple _ (P.simpleRoots_subset hi)).2 hi
      omega
    rw [hs₀, G.coord_one hA, sub_zero] at h
    exact h.trans (Finset.sum_congr rfl fun j _ ↦ by rw [Pi.zero_apply, sub_zero])
  obtain ⟨value, h₁, h₂, h₃⟩ := exists_sum_simpleRoots (A := D.toTwoChartCurve.A) hG hA hdeg hsimple
    G (N := fun x ↦ LinearMap.range (lineDifference (CommAlgCat.ofHom D.toTwoChartCurve.i₀)
      (CommAlgCat.ofHom D.toTwoChartCurve.i₁) (overlapPoint D c (Multiplicative.ofAdd x))))
    hg hspan hs₁ ha hl
  exact ⟨value, h₁, h₂, (hval hρ hE hu hw).trans h₃⟩

include hG hc₀ hc₁ F₀ in
/-- **Products of exponentials of positive root vectors are an atlas of `Bun_{N,F}`**: if the rows
of positive weights are a basis of the first cohomology of the positive part of the adjoint bundle,
the family twisted by the product of their exponentials is the `G`-bundle of a point of `Bun_{N,F}`
over the polynomial algebra, which has a coproduct with every point, over a free extension with as
many parameters as the adjoint bundle has sections in negative weights. Characters given by
functionals are there linear forms in the parameters of the simple roots. -/
theorem exists_slicePoint {r : ℕ} {χ : Fin r → Λ} (hχ : ∀ i, -χ i ∈ P.positiveRoots)
    (hχ₀ : ∀ i, χ i ≠ 0) {v : Fin r → T₀.P.rows fun i j ↦ antipode k (d j i)}
    (hv : ∀ i, v i ∈ weightRows r₀.hom _ (χ i))
    (hbasis : ∀ ψ : Λ, -ψ ∈ P.positiveRoots → ∀ w ∈ weightRows r₀.hom _ ψ, ∃! a : Fin r → k,
      (∀ i, χ i ≠ ψ → a i = 0) ∧ w - ∑ i, a i • v i ∈ LinearMap.range (T₀.cech _ 0))
    {T' : TwoChartTorsor H D.toTwoChartCurve (MvPolynomial (Fin r) k)}
    (j : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k k (MvPolynomial (Fin r) k)) T₀ T')
    {η : Fin r → nilpotentDerivations T'.P}
    (hη : ∀ i a, (η i).1 (j.map a) = j.map ((weightDerivation r₀ hd (hχ₀ i) (hv i)).1 a)) :
    ∃ (E : SchemeTorsor P.toBorelTorus.borelGroup
        (X ⊗ affineBase (.of k (MvPolynomial (Fin r) k))))
      (u : E.tot ⟶ F.tot) (hu : InducesTorusTorsor (fst X _) E F u)
      (G : SchemeTorsor P.toBorelTorus.ambientGroup
        (X ⊗ affineBase (.of k (MvPolynomial (Fin r) k))))
      (w : E.tot ⟶ G.tot) (hw : InducesGroupTorsor (𝟙 _) E G w)
      (W : Restriction (H := H) D ⟨.of k (MvPolynomial (Fin r) k), G⟩),
      Nonempty (TwoChartTorsor.Hom (AlgHom.id k (MvPolynomial (Fin r) k))
        (T'.twist (paramWord (List.ofFn fun i ↦ (.X i, η i)))) W.family) ∧
      let a₀ : BunUnipotentPoint P.toBorelTorus X F :=
        ⟨⟨.of k (MvPolynomial (Fin r) k), E⟩, u, hu, G, w, hw⟩
      (∃ N : ℕ, (∀ deg : Λ →+ ℤ, (∀ α ∈ P.positiveRoots, 0 < deg α) →
          N = Module.finrank k (negativeSections r₀ (fun i j ↦ antipode k (d j i)) deg)) ∧
        ∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
          (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
            ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
              ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀) ∧
      ∀ ψ l, HasRootFunctionals c ψ l → ∃ value : Fin r → k,
        (∀ i, value i ≠ 0 → ∃ h : -χ i ∈ P.simpleRoots, l ⟨_, h⟩ ≠ 0) ∧
          (∀ α, l α ≠ 0 → ∃ i, -χ i = α ∧ value i ≠ 0) ∧
            lineValue ψ a₀ = ∑ i, value i • (.X i : MvPolynomial (Fin r) k) := by
  classical
  obtain ⟨_, hA, -⟩ := P.exists_isPositiveGrading_radical hG
  obtain ⟨ρ, hρ⟩ := P.exists_torusRetraction
    (P.productHom_injective (P.injective_torus_radical hG)) hA
  obtain ⟨E, u, hu, G, w, hw, W, h, -, -, -, -, hN, hψ⟩ :=
    exists_slicePoint_section hG D c hc₀ hc₁ r₀ F₀ hd hρ hχ hχ₀ hv hbasis j hη
  exact ⟨E, u, hu, G, w, hw, W, ⟨h⟩, hN, hψ⟩

end SatakeTheory.CoarseFunctor
