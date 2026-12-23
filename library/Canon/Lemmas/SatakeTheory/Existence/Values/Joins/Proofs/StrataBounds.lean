import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.DisjointClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedLifts
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GenericLocus
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.IdentifiedOperation
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds

/-!
# Bounds at charts of the Grassmannian and disjoint labels

A half-twisted sheaf over a step of Hecke kind is restricted to the Beilinson–Drinfeld Grassmannian.
The values of this crystal at charts satisfy a bound if they do so where the labels are disjoint,
for the sheaf and for all its images under identifications of labels.  This is because a chart
generically lies in a stratum, on which some labels agree and the others are disjoint, and the
strata are chains with a frame over the operation that identifies labels.

## Main results

* `SatakeTheory.LocalHecke.hasChartBound_disjointChains`: the bound on a stratum.
* `SatakeTheory.LocalHecke.hasChartBound_of_identifyLabels`: the bound on the Grassmannian.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry DerivedGeometry.Prestack
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open LanglandsStatement.FactorisationOperation (labelMap colour Label)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- A point over a domain of finite type whose image over a larger domain of finite type lifts has a
quasi-finite lift. -/
theorem exists_quasiFinite_lift_of_iso {k : Type u} [Field k] {P' P : ClassicalPrestack k}
    (Φ : P'.toBasedCategory ⥤ᵇ P.toBasedCategory) {a b : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a)
    (hb : IsDomain (P.p.obj b)) {m : a ⟶ b} (hm : (P.p.map m).hom.toRingHom.FiniteType)
    (hi : Function.Injective (P.p.map m).hom) {c : P'.obj} (e : b ≅ Φ.obj c) :
    ∃ (a' : P'.obj) (m' : a ⟶ Φ.obj a'), IsDomain (P'.p.obj a') ∧
      Algebra.FiniteType k (P'.p.obj a') ∧ HasFiniteRationalFibres P' a' ∧
      ringKrullDim (P'.p.obj a') = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map m').hom := by
  have he : Function.Bijective (P.p.map e.hom).hom :=
    (CommAlgCat.algEquivOfIso (P.p.mapIso e)).bijective
  have := (CommAlgCat.algEquivOfIso (P.p.mapIso e)).toMulEquiv.symm.isDomain _
  have hmap : (P.p.map (m ≫ e.hom)).hom.toRingHom =
      (P.p.map e.hom).hom.toRingHom.comp (P.p.map m).hom.toRingHom :=
    congrArg (fun f => (CommAlgCat.Hom.hom f).toRingHom) (P.p.map_comp m e.hom)
  refine exists_quasiFinite_lift Φ hdom hft hfin (m ≫ e.hom)
    (hmap ▸ (RingHom.FiniteType.of_surjective _ he.2).comp hm) (q := ⊥) ?_
  rw [hmap]
  exact (RingHom.injective_iff_ker_eq_bot _).1 (he.1.comp hi)

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- Disjointness of points along an isomorphism of algebras. -/
theorem liesOffGraphs_testHom_iff {A B : CommAlgCat.{u} k} (φ : A ⟶ B) [IsIso φ]
    (p q : testScheme A ⟶ X) :
    LiesOffGraphs (fun _ : PUnit.{1} => (testHom φ ≫ p).left) (𝟙 _) (testHom φ ≫ q).left ↔
      LiesOffGraphs (fun _ : PUnit.{1} => p.left) (𝟙 _) q.left := by
  refine ⟨fun h => ?_, fun h => LiesOffGraphs.restrict h (testHom φ).left⟩
  have := LiesOffGraphs.restrict h (testHom (inv φ)).left
  rw [← testHom_inv_comp φ p, ← testHom_inv_comp φ q]
  exact this

section Chains

variable (ρ : FactorisationOperation.{u + 1})

/-- The chains with a frame over an operation whose labelled points are disjoint. -/
@[reducible] def disjointChains : ClassicalPrestack k :=
  restrictPoints (framedChains hL ρ) (fun c => c.1 ∈ (labelledPoints hL ρ).locus ⊥ ⊥)
    fun {_ _} φ => PointLabels.locus_of_hom φ.1

/-- The chains with a frame and disjoint labelled points in all chains with a frame. -/
@[reducible] def disjointChainsι : (disjointChains hL ρ).toBasedCategory ⥤ᵇ
    (framedChains hL ρ).toBasedCategory :=
  restrictPointsι (framedChains hL ρ) (fun c => c.1 ∈ (labelledPoints hL ρ).locus ⊥ ⊥)
    fun {_ _} φ => PointLabels.locus_of_hom φ.1

variable {ρ} {n : ℕ} {o : ρ ⟶ FactorisationOperation.identity (heckeColour.{u} n)}

/-- Labels of the image of a chain with a frame are disjoint when those of the chain are. -/
theorem framedGrassmannian_isDisjoint (ho : KeepsStart o) (c : (framedChains hL ρ).obj)
    (i j : Label (FactorisationOperation.identity (heckeColour.{u} n))) :
    (grassmannianLabels k H X n).IsDisjoint i j ((framedGrassmannian hL hH ho).obj c) ↔
      (labelledPoints hL ρ).IsDisjoint (labelMap o i) (labelMap o j) c.1 := by
  have hlift := exists_isHomLift_of_leftFibrations hL
  let t := transportHom (RootedChainPoint.toBase k H X) hlift o c.1
  have ht := isMapOver_transportHom hlift o c.1
  have h := labelPoint_of_isMapOver hL (a := c.1) (b := (localTransport hL o).obj c.1) ht
  obtain ⟨_, _, hab, e⟩ := id ht
  have : IsIso (RootedChainPoint.Hom.chain t).map := by
    rw [show (RootedChainPoint.Hom.chain t).map = eqToHom hab from congrArg Prod.snd e]
    exact (eqToIso hab).isIso_hom
  change LiesOffGraphs (fun _ : PUnit.{1} => (labelPoint hL i ((localTransport hL o).obj c.1)).left)
    (𝟙 _) (labelPoint hL j ((localTransport hL o).obj c.1)).left ↔ _
  rw [← h i, ← h j]
  exact liesOffGraphs_testHom_iff (RootedChainPoint.Hom.chain t).map _ _

end Chains

section Identified

variable {n l : ℕ} {q : Fin (n + 1) → Fin (l + 1)} (hq : Function.Surjective q)

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hA in
/-- **The bound on a stratum**: where some labels agree and the others are disjoint, the restriction
to the Grassmannian is that of the image with the labels identified. -/
theorem hasChartBound_disjointChains {M N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    {θ : HomotopyCategory.mk M ⟶ HomotopyCategory.mk N}
    (hθ : (twistedIndex k H X).IsStronglyCocartesian (identifyLabels q hq) θ)
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n)))
    (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l))) {s : ℤ}
    (hb : HasChartBound (disjointGrassmannian k H X l) s
      ((ClassicalPrestack.dmodPullback (disjointGrassmannianι k H X l)).app _
        (grassmannianRestriction N.1 hN))) :
    HasChartBound (disjointChains hL (identifyOperation.{u} hq)) s
      ((ClassicalPrestack.dmodPullback ((disjointChainsι hL _).comp
        (framedGrassmannian hL hH (keepsStart_identifyToInput hq)))).app _
          (grassmannianRestriction M.1 hM)) := by
  let ι := disjointChainsι hL (identifyOperation.{u} hq)
  let i := disjointGrassmannianι k H X l
  let Φ := framedGrassmannian hL hH (keepsStart_identifyToInput hq)
  let Ψ₀ := framedGrassmannian hL hH (keepsStart_identifyToOutput hq)
  let Ψ : (disjointChains hL (identifyOperation.{u} hq)).toBasedCategory ⥤ᵇ
      (disjointGrassmannian k H X l).toBasedCategory :=
    restrictPointsLift (hP := fun {_ _} φ => PointLabels.locus_of_hom φ) (ι.comp Ψ₀) fun c =>
      ⟨fun i j h => congrArg (fun i => (grassmannianLabels k H X l).point i (Ψ₀.obj c.1)) h,
        fun i j h => (framedGrassmannian_isDisjoint hL hH (keepsStart_identifyToOutput hq)
          c.1 i j).2 (c.2.2 i j h)⟩
  have hΨ := hb.pullback Ψ fun b b' _ ⟨e⟩ => by
    obtain ⟨i⟩ := nonempty_iso_of_framedGrassmannian hL hH (keepsStart_identifyToOutput hq)
      (reachesSteps_identifyToOutput hq) (i.mapIso e)
    exact ⟨ObjectProperty.isoMk _ i⟩
  have e := pullbackClass_framedGrassmannian_eq hL hH hA (f := identifyLabels q hq) rfl
    (keepsStart_identifyToInput hq) (keepsStart_identifyToOutput hq) hθ hM hN
  have e' : sheafClass ((ClassicalPrestack.dmodPullback (ι.comp Φ)).app _
      (grassmannianRestriction M.1 hM)) = sheafClass ((ClassicalPrestack.dmodPullback Ψ).app _
        ((ClassicalPrestack.dmodPullback i).app _ (grassmannianRestriction N.1 hN))) := by
    have h₁ := pullbackClass_sheafClass (ClassicalPrestack.deRhamMap (ι.comp Φ))
      (grassmannianRestriction M.1 hM)
    have h₂ := pullbackClass_sheafClass (ClassicalPrestack.deRhamMap i)
      (grassmannianRestriction N.1 hN)
    have h₃ := pullbackClass_sheafClass (ClassicalPrestack.deRhamMap Ψ)
      ((ClassicalPrestack.dmodPullback i).app _ (grassmannianRestriction N.1 hN))
    have h₄ : ι.comp Ψ₀ = Ψ.comp i := rfl
    refine h₁.symm.trans (Eq.trans ?_ ((congrArg (pullbackClass _) h₂).trans h₃))
    rw [deRhamMap_comp, ← pullbackClass_pullbackClass, e, pullbackClass_pullbackClass,
      ← deRhamMap_comp, h₄, deRhamMap_comp, pullbackClass_pullbackClass]
  obtain ⟨i⟩ := sheafClass_eq_iff.1 e'
  exact hΨ.of_retract i.retract

end Identified

variable [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))

include hL hH hA in
/-- **Bounds at charts are seen where the labels are disjoint**, after the labels have been
identified in all ways. -/
theorem hasChartBound_of_identifyLabels {n : ℕ}
    {M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌}
    (hM : M.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))) {s : ℤ}
    (h : ∀ {l : ℕ} {q : Fin (n + 1) → Fin (l + 1)} (hq : Function.Surjective q),
      ∃ (N : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌)
        (hN : N.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} l)))
        (θ : HomotopyCategory.mk M ⟶ HomotopyCategory.mk N),
        (twistedIndex k H X).IsStronglyCocartesian (identifyLabels q hq) θ ∧
          HasChartBound (disjointGrassmannian k H X l) s ((ClassicalPrestack.dmodPullback
            (disjointGrassmannianι k H X l)).app _ (grassmannianRestriction N.1 hN))) :
    HasChartBound (grassmannianGerbe k H X n) s (grassmannianRestriction M.1 hM) := by
  refine fun d z hz j hj => valueVanishes_of_lifts _ s (fun a hdom hft hfin => Or.inr ?_) hz hj
  let x := grassmannianLabels k H X n
  obtain ⟨b, m, hdis, hb, hmf, hmi⟩ := x.exists_localisation hdom
  let R : Setoid (Fin (n + 1)) := Setoid.ker fun i => x.point i a
  obtain ⟨l, q, ι, hq, hι, hqι⟩ := exists_surjective_injective fun i => (Quotient.mk R i).out
  have hqR : ∀ i j, q i = q j ↔ x.point i a = x.point j a := fun i j => by
    rw [← hι.eq_iff, hqι, hqι]
    exact Quotient.out_inj.trans Quotient.eq
  obtain ⟨N, hN, θ, hθ, hbound⟩ := h hq
  have ho := keepsStart_identifyToInput.{u} hq
  obtain ⟨c, ⟨e⟩⟩ := exists_iso_framedGrassmannian hL hH ho (reachesSteps_identifyToInput hq)
    ⟨rfl, fun _ _ => trivial⟩ (a := b) ⟨fun i j hij => by
      rw [← x.map_point i m, ← x.map_point j m]
      exact congrArg _ ((hqR i j).1 hij), fun i j hij => absurd trivial hij⟩
  have hc : c.1 ∈ (labelledPoints hL (identifyOperation.{u} hq)).locus ⊥ ⊥ := by
    refine ⟨fun i j hij => congrArg (fun i => (labelledPoints hL _).point i c.1) hij,
      fun i j hij => ?_⟩
    obtain ⟨i, rfl⟩ := hq i
    obtain ⟨j, rfl⟩ := hq j
    exact (framedGrassmannian_isDisjoint hL hH ho c i j).1
      ((hdis i j fun h' => hij ((hqR i j).2 h')).of_hom e.hom)
  let c' : (disjointChains hL (identifyOperation.{u} hq)).obj := ⟨c, hc⟩
  let Φ := (disjointChainsι hL (identifyOperation.{u} hq)).comp (framedGrassmannian hL hH ho)
  obtain ⟨a', m', h₁, h₂, h₃, h₄, h₅⟩ := exists_quasiFinite_lift_of_iso Φ hdom hft hfin hb hmf hmi
    (c := c') e
  exact ⟨_, Φ, a', m', h₁, h₂, h₃, h₄, h₅, hasChartBound_disjointChains hL hH hq hA hθ hM hN hbound⟩

end LocalHecke

end SatakeTheory
