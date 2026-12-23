import Canon.Lemmas.MainEquivalence.Atlas.GluedAtlas
import Canon.Lemmas.MainEquivalence.Chart.RootCocycles
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.GluedAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.RegluedCoefficients
import Canon.Lemmas.MainEquivalence.Groups.Frame
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedRoots
import Canon.Lemmas.MainEquivalence.Torsors.OrbitCocycles
import Canon.Lemmas.MainEquivalence.Torsors.OrbitWords
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.OrbitBundles
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies

/-!
# Atlases of bundles changed at a point

The bundles glued by root elements for cocycles of the lines of the positive roots, changed at a
point of the curve by the universal loops of an orbit, are an atlas of the bundles with another
torus bundle. So a coefficient for the second torus bundle is an integral over the bundles with the
first one of the coefficients on the orbit.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbitAtlas`: the atlas of the second torus bundle.
* `SatakeTheory.MainEquivalence.exists_stages`: **integrals in two stages.**
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet DerivedGeometry Module ClassicalLanglands
  LanglandsStatement HopfAlgebra CurveField SatakeTheory.CoarseFunctor TensorProduct
open ClassicalLanglands.Picard (TwoChartCover)
open Multiplicative (ofAdd)

/-- **Polynomials over polynomials**, in given coordinates. -/
theorem MvPolynomial.exists_append_algHom {k B₀ B σ : Type*} [CommRing k] [CommRing B₀]
    [Algebra k B₀] [CommRing B] [Algebra k B] {n n' : ℕ} {y₀ : Fin n → B₀}
    (h₀ : Function.Bijective (MvPolynomial.aeval (R := k) y₀)) {y : Fin (n + n') → B}
    (h : Function.Bijective (MvPolynomial.aeval (R := k) y)) (p : Fin n' ≃ σ) :
    ∃ θ : MvPolynomial σ B₀ →ₐ[k] B, Function.Bijective θ ∧
      Fin.append (fun j => θ (.C (y₀ j))) (fun j => θ (.X (p j))) = y := by
  let s := (MvPolynomial.sumAlgEquiv k σ (Fin n)).trans
    (MvPolynomial.mapAlgEquiv σ (AlgEquiv.ofBijective (MvPolynomial.aeval (R := k) y₀) h₀))
  let r := MvPolynomial.renameEquiv k
    ((Equiv.sumComm σ (Fin n)).trans ((Equiv.sumCongr (.refl _) p.symm).trans finSumFinEquiv))
  let θ := (s.symm.trans r).trans (AlgEquiv.ofBijective (MvPolynomial.aeval (R := k) y) h)
  refine ⟨θ.toAlgHom, θ.bijective, _root_.funext fun j => ?_⟩
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have : s.symm (.C (y₀ j)) = .X (.inr j) := s.symm_apply_eq.2 (by simp [s])
    rw [Fin.append_left]
    simp [θ, this, r]
  · have : s.symm (.X (p j)) = .X (.inl (p j)) := s.symm_apply_eq.2 (by simp [s])
    rw [Fin.append_right]
    simp [θ, this, r]

/-- The values of a map of algebras at combinations of constants and another polynomial. -/
theorem MvPolynomial.sum_smul_add {k B₀ B σ : Type*} [CommRing k] [CommRing B₀] [Algebra k B₀]
    [CommRing B] [Algebra k B] (θ : MvPolynomial σ B₀ →ₐ[k] B) (q : MvPolynomial σ B₀) {n : ℕ}
    (a : Fin n → k) (y : Fin n → B₀) :
    ∑ j, a j • θ (.C (y j)) + θ q = θ (q + .C (∑ j, a j • y j)) := by
  have h (j : Fin n) : a j • θ (C (y j)) = θ (C (a j • y j)) := by
    rw [← map_smul]
    exact congrArg θ (map_smul (IsScalarTower.toAlgHom k B₀ (MvPolynomial σ B₀)) (a j) (y j)).symm
  rw [map_add, add_comm, map_sum, map_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => h j)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.Pinning k H Λ}
  {ι : Type u} {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {C : TwoChartCover X.hom} {γ : Multiplicative Λ →* C.toTwoChartCurve.A}
  {τ : C.toTwoChartCurve.Aˣ}

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {L : StackLine (bunStack X (hopfGroup k H))}

omit [Algebra.FiniteType k H] in
/-- The coefficient on an atlas of glued bundles that are changed bundles of a family. -/
theorem RegluedRoot.nonempty_coefficient_iso_gluedAtlas {C : DiscCover X}
    {E : OffPoint (hopfGroup k H) C} [Algebra.Smooth k E.algebra] {S : CommAlgCat.{u} k}
    {f : E.algebra ⟶ S} {g : C.meet.obj (.op S) ⟶ hopfGroup k H} (c : RegluedRoot L E f g)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    {F : SchemeTorsor P.toBorelTorus.torusGroup X} {w : TorusFrame F} {n : ℕ} {i : Fin n → ι}
    {f' : Fin n → w.curve.A} (A : w.GluedAtlas D i f' L) {l : ι → Dual k w.curve.A}
    (v : c.glueing.toBun ⟶ A.point.groupPoint) (hv : IsIso v.map) {χ : S} {ψ : E.algebra}
    (e : A.character l = v.map (χ + f ψ)) :
    Nonempty (A.coefficient l ≅ c.coefficient χ ⋙ Joint.exponentialTwist ψ ⋙
      Joint.directImage (Algebra.ofId k E.algebra)) := by
  have := A.smooth_rootPoint
  refine (c.nonempty_coefficient_iso_directImage A.rootPoint (CommAlgCat.isoMk
    (AlgEquiv.ofBijective _ A.bijective_aeval).symm) v hv χ ψ).map fun i => eqToIso ?_ ≪≫ i
  exact congrArg (fun ψ => ofHalfTwisted L ⋙ Joint.coefficient A.rootPoint (Algebra.ofId k _) ψ) e


variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hD : D.torus = P.torus)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hb : P.HasBasedRootDatum D.P b)

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
include ht hG hD hev hlpos in
/-- The atlas of the moved frame. -/
theorem exists_orbitAtlas (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    {l : ι → Dual k C.toTwoChartCurve.A} (hτ : IsChartCoordinate C t τ)
    (hl : ∀ j, (TorusFrame.ofPoint P.toBorelTorus C γ).coboundaries (D.P.root j) ≤
      LinearMap.ker (l j)) (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)
    (hlx : ∀ i : b.support, l i (γ (ofAdd (D.P.root i)) * (τ⁻¹ : C.toTwoChartCurve.Aˣ)) = 1)
    {n₀ : ℕ} {i₀ : Fin n₀ → ι} {f₀ : Fin n₀ → C.toTwoChartCurve.A}
    (h : (TorusFrame.ofPoint P.toBorelTorus C γ).IsSpanning D i₀ f₀) {B₀ : Type u} [CommRing B₀]
    [Algebra k B₀] {y₀ : Fin n₀ → B₀}
    (hy₀ : Function.Bijective (MvPolynomial.aeval (R := k) y₀)) {ψ : B₀}
    (hψ : ψ = ∑ j, l (i₀ j) (f₀ j) • y₀ j) {κ : Λ →+ ℤ}
    (hκ : ∀ i : b.support, 0 ≤ κ (D.P.root i)) :
    ∃ (n : ℕ) (i : Fin n → ι) (f : Fin n → C.toTwoChartCurve.A)
      (A : (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).GluedAtlas D i f L)
      (θ : MvPolynomial (D.OrbitIndex b b.height κ) B₀ →ₐ[k] A.point.borel.algebra),
      (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).IsSpanning D i f ∧
      Function.Bijective θ ∧
      pointsMap k H (Algebra.TensorProduct.map (θ.comp (IsScalarTower.toAlgHom k _ _))
          (AlgHom.id k _)) (D.gluingPoint γ i₀ f₀ y₀) *
        D.unitPoint b (Algebra.TensorProduct.includeLeft.comp θ) (Units.map
          (Algebra.TensorProduct.includeRight : C.toTwoChartCurve.A →ₐ[k] _).toMonoidHom τ) =
            D.gluingPoint (movePoint γ τ κ) i f A.coord ∧
      A.character l = θ (D.orbitCharacter b b.height κ B₀ + MvPolynomial.C ψ) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine (D.exists_gluingPoint_mul_unitPoint b hlpos b.height κ).elim fun n' h' =>
    h'.elim fun p hp => ?_
  have hs := isSpanning_append ht hκ p hev hpos hτ h
  refine (TorusFrame.nonempty_gluedAtlas
    (w := TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)) hG hD hs.root_mem
      (Fin.append f₀ fun j => D.orbitFunction b γ τ (p j)) L).elim fun A => ?_
  refine (MvPolynomial.exists_append_algHom hy₀ A.bijective_aeval p).elim fun θ hθ => ?_
  refine ⟨n₀ + n', Fin.append i₀ fun j => (p j).1.1,
    Fin.append f₀ fun j => D.orbitFunction b γ τ (p j), A, θ, hs, hθ.1, ?_, ?_⟩
  · rw [D.map_gluingPoint]
    exact (hp γ τ i₀ f₀ _ θ).trans (congrArg (D.gluingPoint _ _ _) hθ.2)
  · refine Eq.trans ?_ ((sum_append (i := i₀) (f := f₀) ht p hτ hl hl₁ hlx
      (fun j => θ (.C (y₀ j))) θ).trans ?_)
    · exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (congrFun hθ.2 j).symm
    · exact hψ ▸ MvPolynomial.sum_smul_add θ _ (fun j => l (i₀ j) (f₀ j)) y₀

variable [Fintype ι]

include hG hD hev hlpos hb in
/-- **Integrals in two stages.** The bundles with the torus bundle glued by `γ`, changed at a point
by the orbits of `t ^ κ`, are atlases of the bundles with the moved torus bundles. -/
theorem exists_stages {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (SatakeTheory.PointFibre.ratPoint y))}
    (ht : IsUniformizerAt (SatakeTheory.PointFibre.ratPoint y) t) {l : ι → Dual k C.toTwoChartCurve.A}
    (hτ : IsChartCoordinate C t τ)
    (hl : ∀ j, (TorusFrame.ofPoint P.toBorelTorus C γ).coboundaries (D.P.root j) ≤
      LinearMap.ker (l j)) (hl₁ : ∀ j, l j ≠ 0 ↔ j ∈ b.support)
    (hlx : ∀ i : b.support, l i (γ (ofAdd (D.P.root i)) * (τ⁻¹ : C.toTwoChartCurve.Aˣ)) = 1) :
    ∃ (E : OffPoint (hopfGroup k H) (pointCover ht)) (_ : Algebra.Smooth k E.algebra)
      (_ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H _ 1)) (ψ : E.algebra),
      ∀ (κ : Λ →+ ℤ) (_ : ∀ i : b.support, 0 ≤ κ (D.P.root i)) (c : OrbitRoot L ht D b E κ)
        (_ : Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)),
        ∃ (n : ℕ) (i : Fin n → ι) (f : Fin n → C.toTwoChartCurve.A)
          (A : (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).GluedAtlas D i f L),
          (TorusFrame.ofPoint P.toBorelTorus C (movePoint γ τ κ)).IsSpanning D i f ∧
          Nonempty (A.coefficient l ≅ c.coefficient (D.orbitCharacter b b.height κ E.algebra) ⋙
            Joint.exponentialTwist ψ ⋙ Joint.directImage (Algebra.ofId k E.algebra)) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hpos : P.toBorelTorus.positiveRoots = D.P.root '' {i | b.IsPos i} :=
    (_root_.MainEquivalence.exists_rootVectors hG hb).2.elim fun R hR => R.positiveRoots_eq hR
  refine ((TorusFrame.ofPoint P.toBorelTorus C γ).nonempty_rootCocycles D).elim fun c₀ =>
    (TorusFrame.nonempty_gluedAtlas hG hD c₀.root_mem c₀.value L).elim fun A₀ =>
      (exists_orbitDiscFrame (D := D) (b := b) ht hlpos hev hτ A₀.isGluedBy).elim fun r hr => ?_
  have h₀ : Algebra.Smooth k r.offPoint.algebra := A₀.smooth_rootPoint
  refine ⟨r.offPoint, h₀, RegluedRoot.ofFrame A₀.rootPoint r, A₀.character l, fun κ hκ c _ => ?_⟩
  refine (exists_orbitAtlas (L := L) ht hG hD hev hlpos hpos hτ hl hl₁ hlx
    ⟨c₀.root_mem, c₀.span_sup_coboundaries⟩ A₀.bijective_aeval
      (ψ := A₀.character l) rfl hκ).elim fun n h => h.elim
      fun i h => h.elim fun f h => h.elim fun A h => h.elim fun θ h => ?_
  refine (hr A.isGluedBy θ h.2.2.1 c.glueing).elim fun v hv => ⟨n, i, f, A, h.1, ?_⟩
  have hv' : IsIso v.map := by
    rw [hv]
    exact (CommAlgCat.isoMk (AlgEquiv.ofBijective θ h.2.1)).isIso_hom
  have e : A.character l = v.map (D.orbitCharacter b b.height κ r.offPoint.algebra +
    MvPolynomial.C (A₀.character l)) := h.2.2.2.trans (ConcreteCategory.congr_hom hv _).symm
  exact c.nonempty_coefficient_iso_gluedAtlas A v hv' e

end SatakeTheory.MainEquivalence
