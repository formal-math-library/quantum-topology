import Canon.Lemmas.MainEquivalence.MovingSteps.DenseGenerators
import Canon.Lemmas.MainEquivalence.MovingSteps.PointCharts
import Canon.Lemmas.MainEquivalence.MovingSteps.RootedChanges
import Canon.Lemmas.MainEquivalence.MovingSteps.SquareRoots
import Canon.Lemmas.MainEquivalence.MovingSteps.StepGenerators

/-!
# Generators of relative determinants in two charts around a point

Let one step be at a point of a curve and another one at the moving point of a chart around it.
Relative determinants have generators for the steps and their joins, in each of two charts that
cover the curve.  Those of the first step agree on the intersection, and those of the second one
differ there by the square of a unit after an étale extension.

## Main definitions

* `SatakeTheory.PointCharts.places`: the point and the moving point.

## Main results

* `SatakeTheory.SpacedSteps.exists_keptGenerators`: generators for a step at a point of the curve.
* `SatakeTheory.SpacedSteps.exists_squareGenerators`: the étale extension.
* `SatakeTheory.PointCharts.exists_joinedGenerators`: the generators in two charts.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral SatakeTheory.RunGenerators SatakeTheory.SpacedSteps
open KaehlerDifferential (D)
open LanglandsTheory (exists_runPushMap)
open LanglandsTheory.Hecke (runPush)
open LanglandsStatement.PuncturedDiscData (testHom_comp testHom_id)

namespace SatakeTheory

section Steps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)

include hH in
/-- Generators of relative determinants go to multiples of generators by units. -/
theorem RunGenerators.exists_isScaledAt {C C' : ChainPoint.{u, w} X (hopfGroup k H)}
    (g : RunGenerators C) (g' : RunGenerators C') (f : ChainPoint.Hom C C')
    (D : RootSet C'.operation) : ∃ b : C'.algebraˣ, IsScaledAt g g' f D b := by
  have h := RootSet.isComap_comap f.operation D
  obtain ⟨b, hb⟩ := (g'.bijective_smul D).2 (runPush (exists_runPushMap hH) f h (g.gen _))
  obtain ⟨c, hc⟩ := (bijective_smul_push hH g f h).2 (g'.gen D)
  have e : c * b = 1 := (g'.bijective_smul D).1 (by
    change (c * b) • g'.gen D = (1 : C'.algebra) • g'.gen D
    rw [mul_smul, one_smul, show b • g'.gen D = _ from hb]
    exact hc)
  exact ⟨⟨b, c, (mul_comm b c).trans e, e⟩, (isScaledAt_iff hH h _).2 hb.symm⟩

namespace SpacedSteps

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (T : BorelTorus k H Λ) (l : Λ →+ ℤ) {a : Fin 2}

section Comp

variable {K₀ K₁ K₂ R₀ R₁ R₂ : CommAlgCat.{u} k} {p : ChartedPoint K₀ X} {q : ChartedPoint K₁ X}
  {r : ChartedPoint K₂ X} {σ₀ : K₀ ⟶ R₀} {σ₁ : K₁ ⟶ R₁} {σ₂ : K₂ ⟶ R₂}
  {φ : R₀ ⟶ R₁} {φ' : R₁ ⟶ R₂} {φ'' : R₀ ⟶ R₂}
  (h : testHom σ₁ ≫ q.point = testHom φ ≫ testHom σ₀ ≫ p.point)
  (h' : testHom σ₂ ≫ r.point = testHom φ' ≫ testHom σ₁ ≫ q.point)
  (h'' : testHom σ₂ ≫ r.point = testHom φ'' ≫ testHom σ₀ ≫ p.point) (hφ : φ ≫ φ' = φ'')

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
include hφ in
/-- Changes of the chart of one step compose. -/
theorem stepChange_comp : ChainPoint.Hom.comp ((stepChange.{u, w} φ a h).chain T l)
    ((stepChange φ' a h').chain T l) = (stepChange φ'' a h'').chain T l :=
  ChartHom.comp_chain _ _ T l (stepChange φ'' a h'') (Category.comp_id _) hφ
    fun b hb => ⟨hb.1, b, trivial, rfl, hb.2⟩

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
theorem chain_stepMap {σ₁ : K₀ ⟶ R₁} (h : σ₀ ≫ φ = σ₁)
    (h' : testHom σ₁ ≫ p.point = testHom φ ≫ testHom σ₀ ≫ p.point) :
    (stepMap.{u, w} φ a h).chain p T l = (stepChange φ a h').chain T l :=
  (ChartHom.chain_toChart T l _).symm

variable {T l} {g₀ : RunGenerators ((stepAt.{u, w} a σ₀).chain p T l)}
  {g₁ : RunGenerators ((stepAt.{u, w} a σ₁).chain q T l)}
  {g₂ : RunGenerators ((stepAt.{u, w} a σ₂).chain r T l)} {b : R₁} {b' : R₂}

include hH

variable (g₀ g₁) in
theorem exists_isScaledAt_stepChange :
    ∃ b : R₁ˣ, ∀ D, IsScaledAt g₀ g₁ ((stepChange φ a h).chain T l) D b.val :=
  (exists_isScaledAt hH g₀ g₁ ((stepChange φ a h).chain T l) (stepRun a)).imp fun _ hb D =>
    eq_stepRun D ▸ hb

include hφ

theorem isScaledAt_stepChange_comp (hb : ∀ D, IsScaledAt g₀ g₁ ((stepChange φ a h).chain T l) D b)
    (hb' : ∀ D, IsScaledAt g₁ g₂ ((stepChange φ' a h').chain T l) D b') (D) :
    IsScaledAt g₀ g₂ ((stepChange φ'' a h'').chain T l) D (φ'.hom b * b') := by
  rw [← stepChange_comp T l h h' h'' hφ]
  exact (hb _).comp hH (hb' D)

theorem isScaledAt_stepChange_comp_iff (hb : IsKept g₀ g₁ ((stepChange φ a h).chain T l)) {D} :
    IsScaledAt g₀ g₂ ((stepChange φ'' a h'').chain T l) D b' ↔
      IsScaledAt g₁ g₂ ((stepChange φ' a h').chain T l) D b' := by
  rw [← stepChange_comp T l h h' h'' hφ]
  exact isScaledAt_comp_iff hH (hb _)

end Comp

variable {K R : Fin 2 → CommAlgCat.{u} k} {p : ∀ i, ChartedPoint (K i) X} {σ : ∀ i, K i ⟶ R i}

include hH

/-- **Generators for a step at a point of the curve** in two charts that agree on smaller ones. -/
theorem exists_keptGenerators {e : ∀ i, K i ⟶ .of k k} (h₀ : ∀ i, testHom (σ i) ≫ (p i).point =
      testHom (CommAlgCat.ofHom (Algebra.ofId k (R i))) ≫ testHom (e i) ≫ (p i).point)
    (he : testHom (e 0) ≫ (p 0).point = testHom (e 1) ≫ (p 1).point) :
    ∃ s : ∀ i, RunGenerators ((stepAt.{u, w} a (σ i)).chain (p i) T l),
      ∀ {C : CommAlgCat.{u} k} {φ : ∀ i, R i ⟶ C} {τ : K 0 ⟶ C} (h : ∀ i,
        testHom τ ≫ (p 0).point = testHom (φ i) ≫ testHom (σ i) ≫ (p i).point)
        (g : RunGenerators ((stepAt.{u, w} a τ).chain (p 0) T l)),
          IsKept (s 0) g ((stepChange (φ 0) a (h 0)).chain T l) →
            IsKept (s 1) g ((stepChange (φ 1) a (h 1)).chain T l) := by
  have he' : testHom (e 0) ≫ (p 0).point =
      testHom (𝟙 (CommAlgCat.of k k)) ≫ testHom (e 1) ≫ (p 1).point := by
    rw [testHom_id, Category.id_comp, he]
  obtain ⟨g₁⟩ := nonempty_runGenerators_stepAt.{u, w} hH T l (p 1) a (e 1)
  obtain ⟨g₀, hg₀⟩ := exists_isKept hH g₁ ((stepChange _ a he').chain T l)
  choose s hs using fun i => exists_isKept hH (match i with | 0 => g₀ | 1 => g₁ :
    RunGenerators ((stepAt.{u, w} a (e i)).chain (p i) T l)) ((stepChange _ a (h₀ i)).chain T l)
  refine ⟨s, fun {C φ τ} h g hg D => ?_⟩
  have h₁ (i) : testHom τ ≫ (p 0).point =
      testHom (CommAlgCat.ofHom (Algebra.ofId k C)) ≫ testHom (e i) ≫ (p i).point := by
    rw [h i, h₀ i, ← Category.assoc, ← testHom_comp]
    exact congrArg (testHom · ≫ _) (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  have hφ {A B : CommAlgCat k} (x : .of k k ⟶ A) (y : A ⟶ B) (z) : x ≫ y = z :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  exact (isScaledAt_stepChange_comp_iff hH (h₀ 1) (h 1) (h₁ 1) (hφ _ _ _) (hs 1)).1
    ((isScaledAt_stepChange_comp_iff hH he' (h₁ 0) (h₁ 1) (hφ _ _ _) hg₀).2
      ((isScaledAt_stepChange_comp_iff hH (h₀ 0) (h 0) (h₁ 0) (hφ _ _ _) (hs 0)).2 (hg D)))

/-- **Generators for one step in two charts** differ by the square of a unit after an étale
extension on which no more forms are exact. -/
theorem exists_squareGenerators {B : CommAlgCat.{u} k} (hB : IsCurveChart B) {ρ : ∀ i, R i ⟶ B}
    {τ : K 0 ⟶ B} (h : ∀ i, testHom τ ≫ (p 0).point = testHom (ρ i) ≫ testHom (σ i) ≫ (p i).point)
    (s : ∀ i, RunGenerators ((stepAt.{u, w} a (σ i)).chain (p i) T l)) :
    ∃ (C : CommAlgCat.{u} k) (_ : IsCurveChart C) (ψ : B ⟶ C) (r : Cˣ), Function.Injective ψ.hom ∧
      (∀ {φ : ∀ i, R i ⟶ C} {τ' : K 0 ⟶ C} (_ : ∀ i, ρ i ≫ ψ = φ i) (h' : ∀ i,
        testHom τ' ≫ (p 0).point = testHom (φ i) ≫ testHom (σ i) ≫ (p i).point)
        (g : RunGenerators ((stepAt.{u, w} a τ').chain (p 0) T l)),
          IsKept (s 0) g ((stepChange (φ 0) a (h' 0)).chain T l) →
            ∀ D, IsScaledAt (s 1) g ((stepChange (φ 1) a (h' 1)).chain T l) D (r.val ^ 2)) ∧
      letI := ψ.hom.toRingHom.toAlgebra
      ∀ (ω : Ω[B⁄k]) (q : C), KaehlerDifferential.map k k B C ω = D k C q → ∃ q', ω = D k B q' := by
  obtain ⟨g', hg'⟩ := exists_isKept hH (s 0) ((stepChange (ρ 0) a (h 0)).chain T l)
  obtain ⟨b, hb⟩ := exists_isScaledAt_stepChange hH (h 1) (s 1) g'
  have := hB.isDomain
  have := hB.smooth
  obtain ⟨d⟩ := hB.nonempty_coordinateSystem
  obtain ⟨C, _, hC, _, hC', i, _, hd, r, hr, hi, hω⟩ := exists_isSquare_algebraMap d b
  obtain ⟨f, rfl⟩ : ∃ f : B →ₐ[k] C, i = f.toRingHom.toAlgebra :=
    ⟨IsScalarTower.toAlgHom k B C, Algebra.algebra_ext _ _ fun _ => rfl⟩
  refine ⟨.of k C, ⟨hC, hC', hd⟩, CommAlgCat.ofHom f, r, hi, fun {φ τ'} hφ h' g hg D => ?_,
    fun ω q hq => hω ω ⟨q, hq⟩⟩
  have h₂ : testHom τ' ≫ (p 0).point =
      testHom (CommAlgCat.ofHom f) ≫ testHom τ ≫ (p 0).point := by
    rw [h' 0, h 0, ← hφ 0, testHom_comp, Category.assoc]
  have k := isScaledAt_stepChange_comp hH (h 1) h₂ (h' 1) (hφ 1) hb
    (fun D => (isScaledAt_stepChange_comp_iff hH (h 0) h₂ (h' 0) (hφ 0) hg').1 (hg D)) D
  exact (congrArg (IsScaledAt (s 1) g _ D) ((mul_one _).trans hr)).mp k

end SpacedSteps

end Steps

namespace PointCharts

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} (P : PointCharts X)

/-- The point of the charts, and the moving point of one of them. -/
def places (i : Fin 2) : Fin 2 → (P.ring i ⟶ P.ring i)
  | 0 => P.eval i ≫ CommAlgCat.ofHom (Algebra.ofId k (P.ring i))
  | 1 => 𝟙 _

theorem isPair_places (i : Fin 2) : IsPair (P.chart i).value (P.places i) :=
  Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => by simp, fun a => by
    rw [← neg_sub, ← neg_sub ((P.places i 1).hom _), Ideal.neg_mem_iff, Ideal.span_singleton_neg]
    exact P.sub_mem i a⟩, Fin.forall_fin_two.2 ⟨P.sub_mem i, fun _ => by simp⟩⟩

/-- The values of the coordinate at the point and at the moving point are different. -/
theorem places_sub_ne_zero (i : Fin 2) :
    (P.places i 0).hom (P.chart i).value - (P.places i 1).hom (P.chart i).value ≠ 0 := fun h => by
  obtain ⟨d⟩ := (P.isChart i).nonempty_coordinateSystem
  have := (P.isChart i).isDomain
  have h₁ := P.sub_mem i (d.coord 0)
  rw [show (P.chart i).value - algebraMap k (P.ring i) ((P.eval i).hom (P.chart i).value) = 0 from
    neg_eq_zero.1 ((neg_sub _ _).trans h), Ideal.span_singleton_zero, Ideal.mem_bot] at h₁
  refine d.basis.ne_zero 0 ?_
  rw [d.basis_apply, sub_eq_zero.1 h₁, Derivation.map_algebraMap]

variable {C : CommAlgCat.{u} k} (ψ : P.overlap ⟶ C)

theorem testHom_places (a : Fin 2) :
    testHom (P.places 0 a ≫ P.restrict 0 ≫ ψ) ≫ (P.chart 0).point =
      testHom (P.restrict 1 ≫ ψ) ≫ testHom (P.places 1 a) ≫ (P.chart 1).point := by
  match a with
  | 0 =>
    have e : P.places 0 0 ≫ P.restrict 0 ≫ ψ =
        P.eval 0 ≫ CommAlgCat.ofHom (Algebra.ofId k (P.ring 1)) ≫ P.restrict 1 ≫ ψ :=
      (Category.assoc _ _ _).trans
        (congrArg (P.eval 0 ≫ ·) (CommAlgCat.hom_ext (Subsingleton.elim _ _)))
    rw [e, show P.places 1 0 = P.eval 1 ≫ CommAlgCat.ofHom (Algebra.ofId k (P.ring 1)) from rfl]
    simp only [testHom_comp, Category.assoc, P.eval_comp]
  | 1 =>
    rw [show P.places 0 1 ≫ P.restrict 0 ≫ ψ = P.restrict 0 ≫ ψ from Category.id_comp _,
      show testHom (P.places 1 1) = 𝟙 _ from testHom_id _, Category.id_comp, testHom_comp,
      testHom_comp, Category.assoc, Category.assoc, P.restrict_comp]

variable {H : Type u} [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- **Generators of relative determinants in two charts** around a point, for the steps at the point
and at the moving point, their joins and the output.  On an étale extension of the intersection
those of the first step agree, and those of the second one differ by the square of a unit. -/
theorem exists_joinedGenerators (hH : IsReductive k H) (T : BorelTorus k H Λ) (l : Λ →+ ℤ) :
    ∃ (C : CommAlgCat.{u} k) (_ : IsCurveChart C) (ψ : P.overlap ⟶ C)
      (G : ∀ i, JoinedGenerators.{u, w} (P.chart i) T l (P.isPair_places i))
      (G' : JoinedGenerators.{u, w} (P.chart 0) T l
        ((P.isPair_places 0).comp (P.restrict 0 ≫ ψ))) (r : Fin 2 → Cˣ),
      Function.Injective ψ.hom ∧
      (∀ a, IsKept ((G 0).step a) (G'.step a)
        ((stepMap (P.restrict 0 ≫ ψ) a rfl).chain (P.chart 0) T l)) ∧
      (∀ a D, IsScaledAt ((G 1).step a) (G'.step a)
        ((stepChange (P.restrict 1 ≫ ψ) a (P.testHom_places ψ a)).chain T l) D
        ((r a).val ^ 2)) ∧
      r 0 = 1 ∧
      letI := ψ.hom.toRingHom.toAlgebra
      ∀ (ω : Ω[P.overlap⁄k]) (q : C), KaehlerDifferential.map k k P.overlap C ω = D k C q →
        ∃ q', ω = D k P.overlap q' := by
  obtain ⟨s₀, hs₀⟩ := exists_keptGenerators.{u, w} hH T l (p := P.chart) (e := P.eval)
    (σ := fun i => P.places i 0) (a := 0) (fun i => by
      rw [show P.places i 0 = P.eval i ≫ CommAlgCat.ofHom (Algebra.ofId k (P.ring i)) from rfl,
        testHom_comp, Category.assoc]) P.eval_comp
  have s₁ (i : Fin 2) := (nonempty_runGenerators_stepAt.{u, w} hH T l (P.chart i) 1
    (P.places i 1)).some
  have hρ (i : Fin 2) : testHom (P.restrict 0) ≫ (P.chart 0).point =
      testHom (P.restrict i) ≫ testHom (P.places i 1) ≫ (P.chart i).point := by
    rw [show P.places i 1 = 𝟙 _ from rfl, testHom_id, Category.id_comp]
    revert i
    exact Fin.forall_fin_two.2 ⟨rfl, P.restrict_comp⟩
  obtain ⟨C, hC, ψ, r, hψ, hr, hω⟩ := exists_squareGenerators.{u, w} hH T l P.isChart_overlap hρ s₁
  have := hC.isDomain
  have hinj : Function.Injective (P.restrict 0 ≫ ψ).hom := hψ.comp (P.injective_restrict 0)
  obtain ⟨gs, h₀, h₁⟩ : ∃ gs : ∀ i a, RunGenerators
      ((stepAt.{u, w} a (P.places i a)).chain (P.chart i) T l),
        (∀ i, gs i 0 = s₀ i) ∧ ∀ i, gs i 1 = s₁ i :=
    ⟨fun i a => match a with | 0 => s₀ i | 1 => s₁ i, fun _ => rfl, fun _ => rfl⟩
  choose G hG using fun i =>
    have := (P.isChart i).isDomain
    exists_joinedGenerators_of_mem_nonZeroDivisors hH T l (P.chart i) (P.isPair_places i)
      (mem_nonZeroDivisors_of_ne_zero (P.places_sub_ne_zero i)) (gs i)
  choose gs' hgs' using fun a => exists_isKept hH (gs 0 a)
    ((stepMap (P.restrict 0 ≫ ψ) a rfl).chain (P.chart 0) T l)
  obtain ⟨G', hG'⟩ := exists_joinedGenerators_of_mem_nonZeroDivisors hH T l (P.chart 0)
    ((P.isPair_places 0).comp (P.restrict 0 ≫ ψ)) (mem_nonZeroDivisors_of_ne_zero (by
      refine fun h => P.places_sub_ne_zero 0 (hinj ?_)
      rw [map_sub, map_zero]
      exact h)) gs'
  have hk (a i : Fin 2) : testHom (P.places 0 a ≫ P.restrict 0 ≫ ψ) ≫ (P.chart 0).point =
      testHom (P.restrict i ≫ ψ) ≫ testHom (P.places i a) ≫ (P.chart i).point := by
    revert i
    exact Fin.forall_fin_two.2 ⟨by rw [testHom_comp, Category.assoc], P.testHom_places ψ a⟩
  refine ⟨C, hC, ψ, G, G', Fin.cons 1 fun _ => r, hψ, fun a => ?_,
    Fin.forall_fin_two.2 ⟨fun D => ?_, fun D => ?_⟩, rfl, hω⟩
  · rw [hG, hG']
    exact hgs' a
  · rw [hG, hG', h₀]
    refine (congrArg (IsScaledAt (s₀ 1) (gs' 0) _ D) (one_pow 2).symm).mp ?_
    exact hs₀ (φ := fun i => P.restrict i ≫ ψ) (hk 0) (gs' 0) (by
      rw [← chain_stepMap T l rfl, ← h₀]
      exact hgs' 0) D
  · rw [hG, hG', h₁]
    exact hr (fun _ => rfl) (hk 1) (gs' 1) (by
      rw [← chain_stepMap T l rfl, ← h₁]
      exact hgs' 1) D

end PointCharts

end SatakeTheory
