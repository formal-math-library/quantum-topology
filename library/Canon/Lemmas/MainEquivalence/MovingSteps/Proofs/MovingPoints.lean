import Canon.Lemmas.MainEquivalence.Commutators.TurnExponents
import Canon.Lemmas.MainEquivalence.MovingSteps.ChartGenerators
import Canon.Lemmas.MainEquivalence.MovingSteps.LogarithmicForms
import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.JoinedPoints
import Canon.Lemmas.MainEquivalence.MovingSteps.Proofs.LineGenerators

/-!
# The joins of a fixed and a moving step

Two steps are at a fixed point of a curve and at a moving one, in two charts around the fixed point.
Their joins in both orders form two points, which have a common cover.  Around these two points the
relative determinant of the fixed step is trivial when it comes first.  When it comes last, its
class is that of a power of the ratio of the two coordinates, so it is not trivial.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.firstStep`: the run of the first of two steps.

## Main results

* `SatakeTheory.PointCharts.exists_points`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation FactorisationOperad HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack SSet
open SatakeTheory.LocalHecke (localTransport toOutputIdentity)
open SatakeTheory.RunGenerators SatakeTheory.SpacedSteps SatakeTheory.SpacedSteps.JoinedGenerators
open KaehlerDifferential (D)

namespace SatakeTheory

/-- The run of the first step of a join. -/
abbrev firstStep (i : Fin 2) : RootSet (partAt (join.{w} i) (0 : Fin 1)) :=
  RootSet.comap (joinToStep i 0) (stepRun 0)

namespace PointCharts

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (P : PointCharts X)

/-- The differences of the coordinates differ by their ratio. -/
theorem restrict_sub : (P.restrict 0).hom ((P.places 0 0).hom (P.chart 0).value -
        (P.places 0 1).hom (P.chart 0).value) =
      (P.restrict 1).hom ((P.places 1 0).hom (P.chart 1).value -
        (P.places 1 1).hom (P.chart 1).value) * ↑P.ratio⁻¹ := by
  rw [Units.eq_mul_inv_iff_mul_eq, ← neg_sub, map_neg,
    ← neg_sub ((P.places 1 1).hom (P.chart 1).value), map_neg, neg_mul]
  exact congrArg _ P.ratio_eq.symm

variable [CharZero k] {C : CommAlgCat.{u} k} {ψ : P.overlap ⟶ C}
  (hω : letI := ψ.hom.toRingHom.toAlgebra
    ∀ (ω : Ω[P.overlap⁄k]) (q : C), KaehlerDifferential.map k k P.overlap C ω = D k C q →
      ∃ q', ω = D k P.overlap q')

include hω in
/-- The logarithmic differentials of powers of the ratio tell the charts apart on covers on which no
more forms are exact. -/
theorem dlog_zpow_ne {n : ℤ} (hn : n ≠ 0) (η₀ : Ω[P.ring 0⁄k]) (η₁ : Ω[P.ring 1⁄k]) (q : C) :
    letI := (P.restrict 0 ≫ ψ).hom.toRingHom.toAlgebra
    letI := (P.restrict 1 ≫ ψ).hom.toRingHom.toAlgebra
    (↑(Units.map ψ.hom.toRingHom.toMonoidHom P.ratio ^ n)⁻¹ : C) •
        D k C ↑(Units.map ψ.hom.toRingHom.toMonoidHom P.ratio ^ n) ≠
      KaehlerDifferential.map k k (P.ring 0) C η₀ +
        KaehlerDifferential.map k k (P.ring 1) C η₁ + D k C q := by
  let _ := ψ.hom.toRingHom.toAlgebra
  let _ := (P.restrict 0).hom.toRingHom.toAlgebra
  let _ := (P.restrict 1).hom.toRingHom.toAlgebra
  let _ := (P.restrict 0 ≫ ψ).hom.toRingHom.toAlgebra
  let _ := (P.restrict 1 ≫ ψ).hom.toRingHom.toAlgebra
  have : IsScalarTower k P.overlap C := IsScalarTower.of_algebraMap_eq fun x =>
    (ψ.hom.commutes x).symm
  have : IsScalarTower (P.ring 0) P.overlap C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (P.ring 1) P.overlap C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact KaehlerDifferential.inv_smul_D_ne hω P.dlog_ne hn η₀ η₁ q

end

attribute [local instance] DivisionRing.toRatAlgebra RK1.preadditive_hoSheaves
  RK1.hasShift_hoSheaves

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (P : PointCharts X)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (T : BorelTorus k H Λ) (l : Λ →+ ℤ)
  (hH : IsReductive k H) (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- **The joins of a fixed and a moving step**: the first step has a trivial line in one order and
one that is not trivial in the other. -/
theorem exists_points (hl : ∃ χ, FDComod.weightSpace T.torus (adjointComodule k H) χ ≠ ⊥ ∧ l χ ≠ 0)
    {L : hoFunctor.obj (QCoh (point k) : SSet.{u + 1})} (i : L ≅ (unitSheaf (point k))⟦(2 : ℤ)⟧)
    {c : unitSheaf (linePrestack k).deRham ⟶ (hoPullback (toPoint (linePrestack k).deRham)).obj L}
    (hc : c ≠ 0) :
    ∃ (G : ∀ i, JoinedGenerators.{u, u + 1} (P.chart i) T l (P.isPair_places i))
      (Z : ClassicalPrestack k) (F : Z.toBasedCategory ⥤ᵇ (joinPairs hL).toBasedCategory),
      ((chainRunLine hH (firstStep 0)).pullback
        (F.comp ((fiberProductFst _ _).comp (localForget hL _)))).lineClass c = 0 ∧
      ((chainRunLine hH (firstStep 1)).pullback
        (F.comp ((fiberProductSnd _ _).comp (localForget hL _)))).lineClass c ≠ 0 ∧
      ∀ x : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ x), F.obj y = point hH hL (G 0) ∨
        F.obj y = point hH hL (G 1) := by
  obtain ⟨m, hm, h⟩ := exists_isRunPushed_turn_of_ne_zero.{u, u + 1} (X := X) hH T l hl
  obtain ⟨C, hC, ψ, G, G', r, hψ, hk, hr, hr₀, hω⟩ := P.exists_joinedGenerators.{u, u + 1} hH T l
  have := hC.isDomain
  have e : ψ.hom ((P.restrict 1).hom ((P.places 1 0).hom (P.chart 1).value -
      (P.places 1 1).hom (P.chart 1).value)) ≠ 0 := fun h => P.places_sub_ne_zero 1
    (P.injective_restrict 1 (hψ (h.trans (by rw [map_zero, map_zero]))))
  let v := Units.map ψ.hom.toRingHom.toMonoidHom P.ratio
  have hv := congrArg ψ.hom P.restrict_sub
  rw [map_mul] at hv
  obtain ⟨J, t, hJ, hJ'⟩ := exists_scalars_joinChange hH (G 1) G' (h (P.chart 0)) (c := v⁻¹)
    (φ := P.restrict 1 ≫ ψ) ((map_sub (P.restrict 0 ≫ ψ).hom _ _).symm.trans hv)
    (mem_nonZeroDivisors_of_ne_zero e) hr
  have hj i := isKept_joinMap (P.chart 0) T l hH ((G 0).isKept_toStep i) (G'.isKept_toStep i) hk
  have kt := isKept_twoMap (P.chart 0) T l hH (hj 0) ((G 0).isKept_toTwo 0) (G'.isKept_toTwo 0)
  let m₁ := pointMap hH hL (G := G 0) (G' := G') (fun i => (hj i).scalars) kt.scalars
    (fun _ => rfl) rfl fun i => hom_comp_of_isKept hH _ _ _ _
      (joinToTwoAt_comp_twoMap (P.chart 0) T l _ _ _ _ i).symm
  let m₂ := pointMap hH hL J t (fun _ => rfl) rfl hJ
  have of_eq {C C' : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g : RunGenerators C}
      {g' : RunGenerators C'} {f : ChainPoint.Hom C C'} {D : RootSet C'.operation}
      {c c' : C'.algebra} (h : IsScaledAt g g' f D c) (e : c = c') : IsScaledAt g g' f D c' := e ▸ h
  have s₀ := of_eq (c' := (1 : C)) ((J 0).isScaledAt (firstStep 0))
    ((congrArg (fun c : Cˣ => c.val ^ 2) (hJ' 0 0)).trans (by
      rw [hr₀, if_pos rfl, mul_one, Units.val_one, one_pow]))
  have s₁ := of_eq ((J 1).isScaledAt (firstStep 1)) (c' := (v ^ (-m * 2)).val)
    ((congrArg (fun c : Cˣ => c.val ^ 2) (hJ' 1 0)).trans (by
      rw [hr₀, if_neg (by decide), one_mul, zpow_mul, zpow_neg, inv_zpow]
      rfl))
  have h₀ : Algebra.Smooth k ((joinPairs hL).p.obj (point hH hL (G 0))) := (P.isChart 0).smooth
  have h₁ : Algebra.Smooth k ((joinPairs hL).p.obj (point hH hL (G 1))) := (P.isChart 1).smooth
  have h₂ : Algebra.Smooth k ((joinPairs hL).p.obj (point hH hL G')) := hC.smooth
  have h₃ : IsDomain ((joinPairs hL).p.obj (point hH hL G')) := this
  obtain ⟨d₀⟩ := (P.isChart 0).nonempty_coordinateSystem
  obtain ⟨d₁⟩ := (P.isChart 1).nonempty_coordinateSystem
  obtain ⟨d⟩ := hC.nonempty_coordinateSystem
  let F := (fiberProductFst (localTransport hL (toOutputIdentity (0 : Fin 1) (SatakeTheory.join 0)))
    (localTransport hL (toOutputIdentity (0 : Fin 1) (SatakeTheory.join 1)))).comp
      (localForget hL (partAt (SatakeTheory.join 0) (0 : Fin 1)))
  let F' := (fiberProductSnd (localTransport hL (toOutputIdentity (0 : Fin 1) (SatakeTheory.join 0)))
    (localTransport hL (toOutputIdentity (0 : Fin 1) (SatakeTheory.join 1)))).comp
      (localForget hL (partAt (SatakeTheory.join 1) (0 : Fin 1)))
  have key := fun (q₁ q₂ q₃ q₄) => exists_lineClass_runLine_ne_zero hH i hc F F' (firstStep 0)
    (firstStep 1) (z₁ := point hH hL (G 0)) (z₂ := point hH hL (G 1))
    (z := point hH hL G') d₀ d₁ d m₁ m₂ (g₁ := (G 0).join 0)
    (g₂ := (G 1).join 0) (g := G'.join 0) q₁ q₂ (g₁' := (G 0).join 1)
    (g₂' := (G 1).join 1) (g' := G'.join 1) (a := (v ^ (-m * 2)).val) q₃ q₄ (v ^ (-m * 2))
  refine ⟨G, key ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact hj 0 _
  · exact s₀
  · exact hj 1 _
  · exact s₁
  · rfl
  · exact P.dlog_zpow_ne hω (mul_ne_zero (neg_ne_zero.2 hm) two_ne_zero)

end PointCharts

end SatakeTheory

end
