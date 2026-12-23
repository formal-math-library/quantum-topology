import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral
import Canon.Lemmas.MainEquivalence.CurveBundle.BoundedCohomology
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalChart
import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalPointNear

/-!
# Contracting charts of the stack of bundles

Let `P` be the attractor of a one-parameter group of a torus in a reductive group `G` in
characteristic zero, with Levi subgroup `M`. Let `V` be a bundle for `M` such that `Lie G / Lie P`
has no first cohomology and the radical of `Lie P` has no sections. Then, for a smooth chart of the
stack of `M`-bundles near `V`, the bundles for `P` with a bundle of the chart for `M` form a
contracting chart of the stack of `G`-bundles. Its zero section consists of the bundles that come
from `M`.

## Main results

* `MainEquivalence.exists_contractingChart`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace MainEquivalence

open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)
open PositiveGradedBialgebra SatakeTheory.Parabolic
open scoped TensorProduct

/-- The first cohomology of a family vanishes near a point where it vanishes. -/
theorem exists_forall_surjective_cech {k L : Type u} [Field k] [CommRing L] [HopfAlgebra k L]
    {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → L} (hc : FDComod.IsComatrix (k := k) c)
    (m : ℤ) {F F₀ : ChartFamily L C} (f₀ : F ⟶ F₀) (hF₀ : IsField F₀.base)
    (h : Function.Surjective (F₀.family.cech c m)) :
    ∃ g, f₀.base.hom g ≠ 0 ∧ ∀ {F' : ChartFamily L C} (f : F ⟶ F'), IsUnit (f.base.hom g) →
      Function.Surjective (F'.family.cech c m) := by
  let := hF₀.toField
  obtain ⟨I, hI⟩ := F.family.exists_ideal_cohomologyLE hc m 0
  rw [← TwoChartTorsor.cohomologyLE_zero_iff hc, hI f₀.map] at h
  obtain ⟨g, hg, hg'⟩ : ∃ g ∈ I, f₀.base.hom g ≠ 0 := by
    by_contra! h'
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker _).2 h').symm.trans h)
  refine ⟨g, hg', fun f hf ↦ ?_⟩
  rw [← TwoChartTorsor.cohomologyLE_zero_iff hc, hI f.map]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg) hf

/-- The coefficients of a representation in a basis are comultiplicative. -/
theorem isComatrix_of_coact {k H : Type*} [Field k] [Ring H] [Bialgebra k H] (M : FDComod k H)
    {n : ℕ} (b : Module.Basis (Fin n) k M) {c : Fin n → Fin n → H}
    (hc : ∀ j, M.coact (b j) = ∑ i, b i ⊗ₜ c i j) : FDComod.IsComatrix (k := k) c := by
  have h : c = FDComod.coeff M b := funext₂ fun i j ↦ by
    simpa only [map_sum, FDComod.coordTensor_basis_tmul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] using congrArg (FDComod.coordTensor b H i) ((hc j).symm.trans (M.coact_basis b j))
  exact h ▸ M.isComatrix_coeff b

/-- The indices with a property have an enumeration. -/
private theorem exists_fin_injective {n : ℕ} (p : Fin n → Prop) :
    ∃ (m : ℕ) (s : Fin m → Fin n), Function.Injective s ∧ ∀ i, i ∈ Set.range s ↔ p i := by
  classical
  let e := Fintype.equivFin {i // p i}
  exact ⟨_, fun j ↦ (e.symm j).1, Subtype.val_injective.comp e.symm.injective, fun i ↦
    ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).2, fun h ↦ ⟨e ⟨i, h⟩, by simp⟩⟩⟩

variable {k H Y : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Y]
  {φ : H →ₐc[k] AddMonoidAlgebra k Y} {l : Y →+ ℤ}
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

attribute [local instance] DerivedGeometry.ClassicalPrestack.ContractingChart.commRing
  DerivedGeometry.ClassicalPrestack.ContractingChart.algebra

/-- **The contracting chart at a bundle of a Levi subgroup.** All smooth charts of the stack of
bundles for the Levi subgroup on which `s` is invertible give contracting charts. -/
theorem exists_contractingChart (hH : IsReductive k H)
    {F V : BunPoint X (leviGroup (innerAction φ) l)} (v : F ⟶ V)
    (hV : Function.Bijective (algebraMap k V.algebra))
    (A : Restriction C V) {n : ℕ} {b : Module.Basis (Fin n) k (PointDerivation k H)} {y : Fin n → Y}
    (hb : ∀ j, IsHomogeneous (innerAction φ) (b j) (y j)) {c : Fin n → Fin n → H}
    (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j)
    (h₁ : ∀ {m : ℕ} (s : Fin m → Fin n), Function.Injective s →
      (∀ i, i ∈ Set.range s ↔ l (y i) < 0) → Function.Surjective (A.family.cech
        (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
          (normalComatrix _ l c s i j)) 0))
    (h₀ : ∀ {m : ℕ} (s : Fin m → Fin n), Function.Injective s →
      (∀ i, i ∈ Set.range s ↔ 0 < l (y i)) → A.family.sections
        (fun i j ↦ inclusionHom (k := k) (attractorIdeal_le_fixedIdeal _ l)
          (normalComatrix _ l c s i j)) 0 = ⊥) :
    ∃ s : F.algebra, IsUnit (v.map.hom s) ∧
      ∀ {F' : BunPoint X (leviGroup (innerAction φ) l)} (p : F ⟶ F'), IsUnit (p.map.hom s) →
        Algebra.Smooth k F'.algebra →
        (bunStack X (leviGroup (innerAction φ) l)).HasInfinitesimalLifting F' →
        ∃ (E : Reductions F')
          (d : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).ContractingChart)
          (g : (inducedFunctor X (parabolicInclusion (innerAction φ) l)).obj E.right ≅ d.point)
          (q : F'.algebra →ₐ[k] d.base),
          Nonempty (Limits.IsInitial E) ∧ Function.Bijective q ∧
          (∀ a, d.coordinates (((bunStack X _).p.map g.hom).hom (E.hom.map.hom a)) =
            MvPolynomial.C (q a)) ∧
          ∀ (e : BunPoint X (parabolicGroup (innerAction φ) l)) (f : E.right ⟶ e),
            Function.Bijective (algebraMap k e.algebra) →
            (d.zeroIdeal.map ((bunStack X _).p.map
              (g.inv ≫ (inducedFunctor X (parabolicInclusion (innerAction φ) l)).map f)).hom ≠ ⊤ ↔
              ∃ W, Nonempty
                ((inducedFunctor X (leviToParabolic (innerAction φ) l)).obj W ⟶ e)) := by
  have hcm : FDComod.IsComatrix (k := k) c := isComatrix_of_coact (adjointComodule k H) b hc
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨m₁, s₁, hs₁, hr₁⟩ := exists_fin_injective fun i ↦ l (y i) < 0
  obtain ⟨m₀, s₀, hs₀, hr₀⟩ := exists_fin_injective fun i ↦ 0 < l (y i)
  let B := restriction C F
  let f₀ : (⟨F.algebra, B.family⟩ : ChartFamily _ C.toTwoChartCurve) ⟶ ⟨V.algebra, A.family⟩ :=
    ⟨v.map, B.hom A v⟩
  have hV' : IsField V.algebra :=
    (RingEquiv.ofBijective (algebraMap k V.algebra) hV).symm.toMulEquiv.isField (Field.toIsField k)
  obtain ⟨g₁, hg₁, h₁'⟩ := exists_forall_surjective_cech (isComatrix_comp _
    (isNormalMatrix_normalComatrix l hb hc hcm hs₁ hr₁).isComatrix_normal) 0 f₀ hV'
      (h₁ s₁ hs₁ hr₁)
  obtain ⟨g₀, hg₀, d, w, hw, hU⟩ :=
    exists_forall_isUniversalPoint φ l hb hc hs₀ hr₀ f₀ hV' (h₀ s₀ hs₀ hr₀)
  refine ⟨g₁ * g₀, ?_, fun {F'} p hp hs hF' ↦ ?_⟩
  · let := hV'.toField
    exact isUnit_iff_ne_zero.2 (map_mul v.map.hom g₁ g₀ ▸ mul_ne_zero hg₁ hg₀)
  rw [map_mul, IsUnit.mul_iff] at hp
  let A' := restriction C F'
  let p' : (⟨F.algebra, B.family⟩ : ChartFamily _ C.toTwoChartCurve) ⟶ ⟨F'.algebra, A'.family⟩ :=
    ⟨p.map, B.hom A' p⟩
  exact exists_contractingChart_of_isUniversalPoint (inclusionHom_leviHom _ l)
    (exists_homAlong_comp_eq_id _) hs A' hw (fun u e he ↦ hU p' u e hp.2 he)
    (hasInfinitesimalLifting_of_isInitial A' hb hc hcm hs₁ hr₁ hμ hF' (h₁' p' hp.1))

end MainEquivalence

end
