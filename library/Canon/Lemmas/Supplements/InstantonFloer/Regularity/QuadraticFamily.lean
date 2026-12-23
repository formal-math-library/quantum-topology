/-
Smooth families of quadratic operators of order one over orbifolds, on sections of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.QuadraticFamily
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.Product
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.SmoothFamily

/-!
# Smooth families of quadratic operators over orbifolds

Let fields of linear maps between the fibres of two bundles over an orbifold vanish off a compact
set and depend smoothly on a parameter and the point together.  Then they are a smooth map of the
parameter to the bounded operators on sections of class `L²_2`.  So quadratic operators of order one
with such coefficients are a smooth map of the parameter and a section of class `L²_2` to the
sections of class `L²_1`.

## Main definition

* `Supplements.Orbifold.secondJetMap`: the operators on sections of class `L²_2`.

## Main results

* `Supplements.Orbifold.contDiff_secondJetMap`: they depend smoothly on the parameter.
* `Supplements.Orbifold.exists_contDiff_quadratic`: smooth families of quadratic operators.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (coeFn_quadratic contDiff_leibnizMap contDiff_quadratic
  exists_leftInverse leibnizMap leibnizMap_apply mapForm)
open FurtherProofs.Orbifold FurtherProofs.Orbifold.MetricBundle

noncomputable section

namespace Supplements.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {F : MetricBundle T V} {F' : MetricBundle T W} {K : Set M} {A : P → M → V →L[ℝ] W}

/-- The fields on sections of class `L²_2`. -/
def secondJetMap (hA : F.IsFieldFamily F' K A) (p : P) : F.secondJets →L[ℝ] F'.secondJets :=
  leibnizMap (exists_leftInverse F'.secondJets).choose F.toJet F.gradientJet
    (F'.jets.subtypeL ∘L hA.jetMap p) (F'.forms.jets.subtypeL ∘L hA.forms.jetMap p)
    (F'.forms.jets.subtypeL ∘L hA.isFieldFamily_gradient.jetMap p)

/-- **The fields act smoothly on sections of class `L²_2`.** -/
theorem contDiff_secondJetMap (hA : F.IsFieldFamily F' K A) : ContDiff ℝ ∞ (secondJetMap hA) :=
  contDiff_leibnizMap _ _ _ (contDiff_const.clm_comp hA.contDiff_jetMap)
    (contDiff_const.clm_comp hA.forms.contDiff_jetMap)
    (contDiff_const.clm_comp hA.isFieldFamily_gradient.contDiff_jetMap)

/-- The image of a smooth section. -/
theorem isSecondJet_secondJetMap (hA : F.IsFieldFamily F' K A) {J : F.secondJets} {w : M → V}
    (hJ : F.IsSecondJet J.1 w) (p : P) :
    F'.IsSecondJet (secondJetMap hA p J).1 fun x => A p x (w x) := by
  have h0 : HasCompactSupport fun x => A p x (w x) :=
    HasCompactSupport.intro hA.isCompact fun x hx => by rw [hA.eq_zero p hx]; rfl
  obtain ⟨K', hK⟩ :=
    ((hA.isSmoothFamily hJ.fst.isSmooth).isSmooth (mem_univ p)).exists_isSecondJet h0
  have h1 : F'.gradient (fun x => A p x (w x)) = fun x =>
      mapForm n (A p x).toLinearMap (F.gradient w x) + hA.gradient p x (w x) :=
    funext fun x => hA.gradient_apply p (hJ.fst.isSmooth.isDiffAt x)
  have h2 : (hA.jetMap p (F.toJet J)).1 = K'.1.fst :=
    (hA.isJet_jetMap (J := F.toJet J) hJ.fst p).eq hK.fst
  have h3 : (hA.forms.jetMap p (F.gradientJet J)).1 +
      (hA.isFieldFamily_gradient.jetMap p (F.toJet J)).1 = K'.1.snd :=
    ((hA.forms.isJet_jetMap (J := F.gradientJet J) hJ.snd p).add
      (hA.isFieldFamily_gradient.isJet_jetMap (J := F.toJet J) hJ.fst p)).eq (h1 ▸ hK.snd)
  have h4 : secondJetMap hA p J = K' := (leibnizMap_apply _ _ _ _ _ _ J).trans
    ((congrArg _ (Prod.ext h2 h3)).trans ((exists_leftInverse F'.secondJets).choose_spec K'))
  exact h4 ▸ hK

omit [I.Boundaryless] [T2Space M] in
/-- The product of a smooth section with itself. -/
private theorem coeFn_secondProduct_self {C : ℝ≥0} (hC : T.IsSobolevPiece univ C)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hB : IsParallelPairing F F F' B) {J : F.secondJets} {w : M → V}
    (hJ : F.IsSecondJet J.1 w) :
    F'.jetValue (secondProduct hC hB J J) =ᵐ[T.volume] fun x => B (w x) (w x) := by
  have h1 : F.jetValue (F.toJet J) =ᵐ[T.volume] w := hJ.fst.fst_ae_eq
  filter_upwards [coeFn_jetValue_secondProduct hC hB J J, h1] with x h2 h3
  rw [h2, h3]

/-- **Smooth families of quadratic operators** of order one act smoothly on sections of class
`L²_2`. -/
theorem exists_contDiff_quadratic {C : ℝ≥0} (hC : T.IsSobolevPiece univ C)
    {B : V →ₗ[ℝ] V →ₗ[ℝ] W} (hB : IsParallelPairing F F F' B) {c : P → M → W}
    (hc : F'.IsSmoothFamily univ c) (hc0 : ∀ p, ∀ x ∉ K, c p x = 0)
    (hA : F.IsFieldFamily F' K A) {Z : P → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    (hZ : F.forms.IsFieldFamily F' K Z) {N : P → M → V →L[ℝ] V} (hN : F.IsFieldFamily F K N) :
    ∃ m : P × F.secondJets → F'.jets, ContDiff ℝ ∞ m ∧
      ∀ p (J : F.secondJets) w, F.IsSecondJet J.1 w →
        F'.jetValue (m (p, J)) =ᵐ[T.volume] fun x => c p x + A p x (w x) +
          Z p x (F.gradient w x) + (1 / 2 : ℝ) • (B (w x + N p x (w x)) (w x + N p x (w x)) -
            B (w x) (w x)) := by
  obtain ⟨c', h, hc'⟩ := exists_contDiff_isJet hc hA.isCompact hc0
  exact ⟨_, contDiff_quadratic h hA.contDiff_jetMap hZ.contDiff_jetMap (contDiff_secondJetMap hN)
    F.toJet F.gradientJet (secondProduct hC hB), fun p J w hJ => coeFn_quadratic F'.jetValue
      (hc' p).fst_ae_eq (hA.isJet_jetMap (J := F.toJet J) hJ.fst p).fst_ae_eq
      (hZ.isJet_jetMap (J := F.gradientJet J) hJ.snd p).fst_ae_eq
      (coeFn_secondProduct_self hC hB (hJ.add (isSecondJet_secondJetMap hN hJ p)))
      (coeFn_secondProduct_self hC hB hJ)⟩

end Supplements.Orbifold
