import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.GenericSum
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.Representable

/-!
# Classes in general position form an open set

In the scheme representing a degree of the Picard functor, the points whose twists by finitely
many given classes have no cohomology contain a non-empty open subscheme: each condition is open
on a chart and holds somewhere, and the scheme is irreducible.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_opens_h1_eq_zero`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard
open TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {d : ℤ} {P : Over (Spec (CommRingCat.of k))}
  (r : (picardDegreeFunctor x d).RepresentableBy P)
  {j : ∀ i : C.toTwoChartCurve.ChartIndex d, specOver k i.ring ⟶ P}
  (hj : ∀ i, IsOpenImmersion (j i).left) (hju : ∀ i, r.homEquiv (j i) = C.chartPoint x i)

include hj hju

/-- Near some rational point, the twist of the class of a point by a given class has no
cohomology. -/
theorem exists_opens_h1_eq_zero_of_euler {ξ : C.toTwoChartCurve.BundleClass k}
    (hξ : ξ.euler + d = 0) :
    ∃ U : P.left.Opens, (U : Set P.left).Nonempty ∧
      ∀ (z : specOver k k ⟶ P), (∀ p, z.left p ∈ U) → ∀ a : C.toTwoChartCurve.BundleClass k,
        C.classAt x a = (r.homEquiv z).1 → (a * ξ).h1 = 0 := by
  obtain ⟨a₀, he, h₀⟩ := BundleClass.exists_euler_eq_zero_h1_eq_zero C.toTwoChartCurve
  have hdeg : (a₀ / ξ).euler = (1 : C.toTwoChartCurve.BundleClass k).euler + d := by
    have h := BundleClass.euler_mul (a₀ / ξ) ξ
    rw [div_mul_cancel] at h
    omega
  obtain ⟨i, hi⟩ := exists_chartIndex d hdeg
  obtain ⟨χ, hχ⟩ := (inChartClass_iff_exists_algHom i.isGeneratingLocus).1 hi
  have := hj i
  let b : C.toTwoChartCurve.BundleClass i.ring := i.cls * BundleClass.baseChange i.ring ξ
  have hb : ∀ (ψ : i.ring →ₐ[k] k), letI := ψ.toRingHom.toAlgebra
      haveI : IsScalarTower k i.ring k := .of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
      BundleClass.baseChange k b = BundleClass.baseChange k i.cls * ξ := fun ψ ↦ by
    let : Algebra i.ring k := ψ.toRingHom.toAlgebra
    have : IsScalarTower k i.ring k := .of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
    rw [map_mul, BundleClass.baseChange_baseChange, C.baseChange_self]
  let : Algebra i.ring k := χ.toRingHom.toAlgebra
  have : IsScalarTower k i.ring k := .of_algebraMap_eq fun c ↦ (χ.commutes c).symm
  obtain ⟨t, ht, hnear⟩ := BundleClass.exists_h1_baseChange_eq_zero_near b (K := k) (by
    rw [hb χ, show BundleClass.baseChange k i.cls = a₀ / ξ from hχ, div_mul_cancel, h₀])
  let p₀ : (specOver k k).left := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)
  have : Subsingleton (specOver k k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  refine ⟨(j i).left ''ᵁ (PrimeSpectrum.basicOpen t : (specOver k i.ring).left.Opens),
    ⟨_, (specOverMap χ).left p₀, fun h ↦ ht ((Ideal.mem_bot (R := k)).1 h), rfl⟩,
    fun z hz a ha ↦ ?_⟩
  · obtain ⟨w, hw, hwz⟩ := hz p₀
    let w' : specOver k k ⟶ specOver k i.ring :=
      Over.homMk (IsOpenImmersion.lift (j i).left z.left
        (Set.range_subset_iff.2 fun p ↦ ⟨w, hwz.trans (congrArg z.left (Subsingleton.elim p₀ p))⟩))
        (by
          rw [← Over.w (j i), IsOpenImmersion.lift_fac_assoc]
          exact Over.w z)
    have hw' : w' ≫ j i = z := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    obtain ⟨ψ, hψ⟩ := exists_specOverMap_eq w'
    let : Algebra i.ring k := ψ.toRingHom.toAlgebra
    have : IsScalarTower k i.ring k := .of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
    have hz' : (r.homEquiv z).1 = C.classAt x (BundleClass.baseChange k i.cls) := by
      rw [← C.map_specOverMap_chartPoint x i k, ← hju i, ← r.homEquiv_comp, ← hw', ← hψ]
      rfl
    rw [C.classAt_injective x (ha.trans hz'), ← hb ψ]
    refine hnear k fun h0 ↦ ?_
    have hwt : w'.left p₀ = w := (j i).left.isOpenEmbedding.injective
      ((congrArg (fun m ↦ m.left p₀) hw').trans hwz.symm)
    rw [← hwt, ← hψ] at hw
    exact hw ((Ideal.mem_bot (R := k)).2 h0)

/-- **General position is open**: for finitely many classes, at the rational points of a non-empty
open subscheme no twist of the class of the point has cohomology. -/
theorem exists_opens_h1_eq_zero [IrreducibleSpace P.left] {M : Type*} [Finite M]
    (ξ : M → C.toTwoChartCurve.BundleClass k) (hξ : ∀ m, (ξ m).euler + d = 0) :
    ∃ U : P.left.Opens, (U : Set P.left).Nonempty ∧
      ∀ (z : specOver k k ⟶ P), (∀ p, z.left p ∈ U) → ∀ a : C.toTwoChartCurve.BundleClass k,
        C.classAt x a = (r.homEquiv z).1 → ∀ m, (a * ξ m).h1 = 0 := by
  classical
  have := Fintype.ofFinite M
  choose U hU hUz using fun m ↦ C.exists_opens_h1_eq_zero_of_euler x r hj hju (hξ m)
  refine ⟨Finset.univ.inf U, ?_, fun z hz a ha m ↦
    hUz m z (fun p ↦ (Finset.inf_le (Finset.mem_univ m) : Finset.univ.inf U ≤ U m) (hz p)) a ha⟩
  induction (Finset.univ : Finset M) using Finset.induction_on with
  | empty => simp
  | insert m s _ ih =>
    rw [Finset.inf_insert, Opens.coe_inf]
    exact nonempty_preirreducible_inter (U m).2 (s.inf U).2 (hU m) ih

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCover
