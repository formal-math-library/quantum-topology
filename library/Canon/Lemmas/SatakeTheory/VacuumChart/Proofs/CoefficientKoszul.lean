import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.InverseExponential
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.CoefficientMaps
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.SliceArrows
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceCoordinates
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceKoszul

/-!
# The coefficient of a crystal on a chart around an atlas

Let a chart of the gerbe be an affine space around an atlas of the bundles with fixed torus bundle
on which the character is linear. Suppose that the twisted restrictions of the modules of a
half-twisted crystal to the atlas are exact in all degrees but one. Then their cohomology in this
degree is the cohomology of the crystal on these bundles, twisted by an exponential crystal.

## Main results

* `SatakeTheory.CoarseFunctor.forall_eq_zero_iff_exactAt_of_slice`: charts around affine spaces.
* `SatakeTheory.CoarseFunctor.forall_eq_zero_iff_exactAt_sliceKoszul`: the coefficient in each degree.
* `SatakeTheory.CoarseFunctor.forall_eq_zero_iff_exactAt_of_isZero`: crystals in one degree.
* `SatakeTheory.CoarseFunctor.exactAt_sliceKoszul_of_isZero_coefficient`: crystals without it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement Simplicial BunUnipotent SatakeTheory.Transforms
open DerivedCategory (singleFunctor homologyFunctor)
open DerivedGeometry.Prestack (QCoh underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartCohomology derivedPullback)
open SatakeTheory.MainEquivalence (onGerbe)
open scoped ModuleCat

namespace SatakeTheory.CoarseFunctor

/-- The derivative of a linear form. -/
private theorem deriv_neg_sum {k A : Type*} [Field k] [CommRing A] [Algebra k A] {m n : ℕ}
    (c' : CoordinateSystem k A (Fin m)) {i : Fin m} {s : Fin n} {y : Fin n → A}
    (h : ∀ j, c'.deriv i (y j) = if j = s then 1 else 0) (c : Fin n → k) :
    c'.deriv i (-∑ j, c j • y j) = -algebraMap k A (c s) := by
  rw [map_neg, map_sum, Algebra.algebraMap_eq_smul_one]
  refine congrArg Neg.neg ((Finset.sum_congr rfl fun j _ => ((c'.deriv i).map_smul _ _).trans
    (congrArg (c j • ·) (h j))).trans ?_)
  simp

section Slice

variable {k : Type u} [Field k] [CharZero k] {Y : ClassicalPrestack k} {b : Y.obj} {n : ℕ}
  (S : SliceChart Y b n) {c : Fin n → k} (hc : ∀ i, S.weight i ≠ 1 → c i = 0)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The cohomology on a chart and the arrows on an affine space** in it, if the cohomology is in
one degree only, or only one module has cohomology. -/
theorem forall_eq_zero_iff_exactAt_of_slice {A : Type u} [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] {m : ℕ} {σ : Fin m ↪o Fin n} (hσ : ∀ i, i ∈ Set.range σ ↔ 0 < S.weight i)
    {f : Y.p.obj S.point →ₐ[k] A} (hf : Function.Surjective f)
    (hker : RingHom.ker f = Ideal.span (S.coordinates.coord '' {i | S.weight i ≤ 0}))
    {c' : CoordinateSystem k A (Fin m)} (hc' : ∀ i, c'.coord i = f (S.coordinates.coord (σ i)))
    {E : ModuleCat.{u} (differentialOperators k A)} {g : E}
    (hg : ∀ x : E, ∃! r : A, mulOperator (k := k) r • g = x)
    (hE : ∀ i, c'.derivOperator i • g = algebraMap k (differentialOperators k A) (c (σ i)) • g)
    {L : DerivedCategory (ModuleCat.{u} (differentialOperators k (Y.p.obj S.point)))} {l₀ j q : ℤ}
    (h : ∀ q' ≠ q, ∀ l ≠ l₀, (S.sliceKoszul hc ((homologyFunctor _ q').obj L)).ExactAt l)
    (hq : q + l₀ + m = j) :
    haveI := S.smooth
    (∀ φ : (singleFunctor _ 0).obj E ⟶ ((derivedPullback f).obj L)⟦j⟧, φ = 0) ↔
      (S.sliceKoszul hc ((homologyFunctor _ q).obj L)).ExactAt l₀ := by
  have := S.smooth
  have hr : {i | S.weight i ≤ 0} = (Set.range σ)ᶜ :=
    Set.ext fun i => by rw [Set.mem_compl_iff, hσ, not_lt]; rfl
  have hop (q l : ℤ) (p : ℕ) := exactAt_sliceKoszul_iff_isExactAt S hc hσ
    ((homologyFunctor _ q).obj L) (l := l) (p := p)
  rw [hr] at hker
  obtain hn | hn := lt_or_ge (l₀ + n) 0
  · refine iff_of_true (eq_zero_of_isExactAt S.coordinates hf hker hc' hg hE (q := q + l₀ + n)
      (fun p => ?_) (by omega)) (Koszul.exactAt_koszulComplex_of_neg hn)
    exact (hop _ (p - n) p (sub_add_cancel _ _)).1 (h _ (by omega) _ (by omega))
  · obtain ⟨p₀, hp₀⟩ := Int.eq_ofNat_of_zero_le hn
    exact (forall_eq_zero_iff_isExactAt S.coordinates hf hker hc' hg hE (p₀ := p₀)
      (fun q' hq' p hp => (hop q' (p - n) p (sub_add_cancel _ _)).1 (h q' hq' _ (by omega)))
        (by omega)).trans (hop q l₀ p₀ hp₀).symm

end Slice

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  (hG : IsReductive k H) {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.torusGroup X} {L : StackLine (bunStack X (hopfGroup k H))}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F) V).tensor
    (StackLine.constant (bunUnipotentStack P X F) V)) (L.pullback (bunUnipotentToBunGroup P X F)))
  {ψ : (bunUnipotentStack P X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e) {m : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
      (deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i)))
    ((underlyingPullback (deRhamMap ψ)).app _ e) m coeff)
  {N n : ℕ} {a₀ : BunUnipotentPoint P X F}
  (ha₀ : ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
    (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
      ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
  (S : SliceChart (squareRootGerbe L)
    ((rootSection (bunUnipotentToBunGroup P X F) i).obj a₀) n) {c : Fin n → k}
  (hc : ∀ j, S.weight j ≠ 1 → c j = 0)
  (hψ : lineValue ψ a₀ =
    -∑ j, c j • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord j))

include hG he hcoeff ha₀ hψ

/-- The coefficient in one degree and the cohomology of one module on a chart. -/
private theorem forall_eq_zero_iff_exactAt {M : HoHalfTwisted L} {l₀ j q : ℤ}
    (h : haveI := S.smooth
      ∀ q' ≠ q, ∀ l ≠ l₀,
        (S.sliceKoszul hc ((chartCohomology S.point q').obj ((onGerbe L).obj M))).ExactAt l)
    (hq : q + l₀ + (Finset.univ.filter fun l => 0 < S.weight l).card = j + m) :
    haveI := S.smooth
    (∀ φ : unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)⟦j⟧, φ = 0) ↔
      (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj M))).ExactAt l₀ := by
  have := S.smooth
  let Φ := rootSection (bunUnipotentToBunGroup P X F) i
  obtain ⟨m', σ, e₀, hσ, he₀⟩ := S.exists_sliceCoordinates
  have hm : (Finset.univ.filter fun l => 0 < S.weight l).card = m' := by
    rw [← Fintype.card_fin m', ← Finset.card_univ, ← Finset.card_map σ.toEmbedding]
    exact congrArg Finset.card (Finset.ext fun i => by
      rw [Finset.mem_filter_univ, ← hσ, Finset.mem_map]; simp)
  let τ : MvPolynomial (Fin m') k ≃ₐ[k] (bunUnipotentStack P X F).p.obj a₀ :=
    e₀.trans (algebraIso Φ a₀)
  have : Algebra.Smooth k (MvPolynomial (Fin m') k) := {}
  have : Algebra.Smooth k ((bunUnipotentStack P X F).p.obj a₀) := .of_equiv τ
  let c' := CoordinateSystem.ofMvPolynomial τ
  obtain ⟨x, hx, h0⟩ := exists_forall_eq_zero_iff hG (deRhamMap Φ) he (deRhamMap ψ) hcoeff
    (CommAlgCat.isoMk τ.symm) ha₀
  obtain ⟨E, g, ⟨d⟩, hg, hE⟩ := Joint.exists_inverseExponentialModule he ψ hx a₀ c'
  refine (h0 M j).trans ((forall_eq_zero_iff_chartRestriction Φ S.slice d (j + m)).trans
    (forall_eq_zero_iff_exactAt_of_slice S hc hσ (f := (imageMap Φ S.slice).hom) (c' := c')
      ?_ ?_ (fun i => ?_) hg (fun i => ?_) h (by rw [← hm, hq])))
  · exact (algebraIso Φ a₀).surjective.comp S.surjective_slice
  · exact (RingHom.ker_comp_of_injective ((squareRootGerbe L).p.map S.slice).hom.toRingHom
      (f := (algebraIso Φ a₀).toRingEquiv.toRingHom) (algebraIso Φ a₀).injective).trans S.ker_slice
  · exact congrArg (algebraIso Φ a₀) (he₀ i)
  · have h1 (j : Fin n) : c'.deriv i (((squareRootGerbe L).p.map S.slice).hom
        (S.coordinates.coord j)) = if j = σ i then 1 else 0 := by
      by_cases hj : j ∈ Set.range σ
      · obtain ⟨j, rfl⟩ := hj
        refine (congrArg (c'.deriv i) (he₀ j).symm).trans ((c'.deriv_coord i j).trans ?_)
        simp only [σ.injective.eq_iff, eq_comm]
      · have h2 : S.coordinates.coord j ∈ RingHom.ker ((squareRootGerbe L).p.map S.slice).hom :=
          S.ker_slice.ge (Ideal.subset_span ⟨j, not_lt.1 (mt (hσ j).2 hj), rfl⟩)
        rw [if_neg (by rintro rfl; exact hj ⟨i, rfl⟩)]
        exact (congrArg (c'.deriv i) h2).trans (map_zero _)
    have h2 : c'.deriv i (lineValue ψ a₀) = -algebraMap k _ (c (σ i)) :=
      (congrArg (c'.deriv i) hψ).trans (deriv_neg_sum c' h1 c)
    rw [hE, h2, map_neg, neg_smul, neg_neg]
    exact congrArg (· • g) (mulOperator.commutes (c (σ i)))

/-- **The coefficient of a crystal in each degree** is its cohomology on a chart around an atlas, if
there is at most one degree in which it may have it. -/
theorem forall_eq_zero_iff_exactAt_sliceKoszul {M : HoHalfTwisted L} {l₀ : ℤ}
    (h : haveI := S.smooth
      ∀ (q l : ℤ), l ≠ l₀ →
        (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj M))).ExactAt l)
    {j q : ℤ} (hq : q + l₀ + (Finset.univ.filter fun l => 0 < S.weight l).card = j + m) :
    haveI := S.smooth
    (∀ φ : unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)⟦j⟧, φ = 0) ↔
      (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj M))).ExactAt l₀ :=
  forall_eq_zero_iff_exactAt hG i he hcoeff ha₀ S hc hψ (fun q' _ => h q') hq

/-- **The coefficients of a crystal in one degree** are a Koszul complex on a chart. -/
theorem forall_eq_zero_iff_exactAt_of_isZero {M : HoHalfTwisted L} {q : ℤ}
    (h : haveI := S.smooth
      ∀ q' ≠ q, Limits.IsZero ((chartCohomology S.point q').obj ((onGerbe L).obj M))) {l j : ℤ}
    (hq : q + l + (Finset.univ.filter fun l => 0 < S.weight l).card = j + m) :
    haveI := S.smooth
    (∀ φ : unitObject (Prestack.point k) ⟶
      ((StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)⟦j⟧, φ = 0) ↔
      (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj M))).ExactAt l := by
  refine forall_eq_zero_iff_exactAt hG i he hcoeff ha₀ S hc hψ (fun q' hq' l _ => ?_) hq
  have := S.smooth
  have := ModuleCat.subsingleton_of_isZero (h q' hq')
  exact (Koszul.exactAt_koszulComplex_iff _ _).2 fun c _ _ => ⟨0, Subsingleton.elim _ _⟩

/-- **Crystals without coefficient have no cohomology on a chart** around an atlas, if there is at
most one degree in which they may have it. -/
theorem exactAt_sliceKoszul_of_isZero_coefficient {M : HoHalfTwisted L}
    (hM : Limits.IsZero ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (Prestack.point k)) coeff).obj M)) {l₀ : ℤ}
    (h : haveI := S.smooth
      ∀ (q l : ℤ), l ≠ l₀ →
        (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj M))).ExactAt l)
    (q l : ℤ) :
    haveI := S.smooth
    (S.sliceKoszul hc ((chartCohomology S.point q).obj ((onGerbe L).obj M))).ExactAt l := by
  obtain hl | rfl := ne_or_eq l l₀
  · exact h q l hl
  · exact (forall_eq_zero_iff_exactAt_sliceKoszul hG i he hcoeff ha₀ S hc hψ h
      (sub_add_cancel _ m).symm).1 fun φ => ((shiftFunctor _ _).map_isZero hM).eq_of_tgt _ _

end SatakeTheory.CoarseFunctor

end
