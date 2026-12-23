/-
The structures that the triangles of a two-handle turned around join.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SummandParts
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.TotalComplex

/-!
# Structures that are joined by the triangles of a two-handle

The map of a two-handle turned around, over the integers and for all generators, counts triangles
with a torsion generator in the middle corner.  It has a part for each pair of `Spin^c` structures,
which is the map of the two-handle between these structures, and this part vanishes when no
triangles join them.

## Main definition

* `RefinedNotions.SignedNaturality.HasTriangle`: structures that are joined by a triangle.

## Main results

* `RefinedNotions.SignedNaturality.exists_summandPart_eq`: the part for two structures.
* `RefinedNotions.SignedNaturality.hasTriangle_of_summandPart_ne_zero`: parts that are not zero.
-/

noncomputable section

open Set Function HeegaardFloer FloerAnalysis StatementNotions
open FurtherProofs.FloerNaturality FurtherProofs.OpenBook RefinedNotions.OpenBookClass
open FarFloer.ContactIndependence
open FurtherProofs.ContactClass hiding integralGroup
open FloerTheory.TriangleEdges (triple)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold Polynomial

namespace RefinedNotions.SignedNaturality

/-- The image of the class of a cycle under an induced map. -/
theorem hasClass_of_inducesOnHomology {R A B : Type*} [CommRing R] {a : A → A → ℤ → R}
    {b : B → B → ℤ → R} {φ} {m : levelHomology a Flavour.hat.levels →ₗ[R[X]]
      levelHomology b Flavour.hat.levels} (hm : InducesOnHomology φ m) {v x} (hv : HasClass v x) :
    HasClass (φ v) (m x) := by
  obtain ⟨hv, rfl⟩ := hv
  obtain ⟨hφ, e⟩ := hm.2.2 v hv
  exact ⟨hφ, e.symm⟩

/-- **The part of a map** between some generators. -/
theorem lcomapDomain_comp_levelMap {R A A' B B' : Type*} [CommRing R] [Finite B] [Finite B']
    {i : A → A'} {j : B → B'} (hj : Injective j) (f : A' → B' → ℤ → R) :
    Finsupp.lcomapDomain _ (hj.prodMap (injective_id (α := Flavour.hat.levels))) ∘ₗ
        levelMap f Flavour.hat.levels ∘ₗ Finsupp.lmapDomain R R (Prod.map i id) =
      levelMap (fun x y => f (i x) (j y)) Flavour.hat.levels := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  have h1 := levelMap_hat_single (fun x y => f (i x) (j y)) x y
  have h2 := levelMap_hat_single f (Prod.map i id x) (Prod.map j id y)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  exact h2.trans h1.symm

section Triangles

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (reversed X₀).orientation} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (reversed X).orientation} {J : D.StructurePath}
  (σ : TurnedTwoHandleTriple h D₀ J₀ D J)

/-- The three families of circles of a two-handle turned around. -/
abbrev turnedMulti : MultiDiagram 3 := triple σ.toTripleData (pos_of_turnedTwoHandle σ)

/-- The structures `k` and `t` are joined by a triangle with a torsion generator in the middle
corner. -/
def HasTriangle (k : (reversed X₀).SpinClass) (t : (reversed X).SpinClass) : Prop :=
  ∃ x ∈ D₀.spinGenerators k, ∃ q ∈ torsionGenerators (turnedMulti σ) (0 : Fin 1) 1 2, ∃ v,
    ∃ y ∈ D.spinGenerators t, Carries σ.surfaceEquiv.1 v.1 y.1 ∧
      Nonempty ((turnedMulti σ).TriClass (i := 0) (j := 1) (l := 2) x q v)

end Triangles

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {k : (reversed X₀).SpinClass} {s t : (reversed X).SpinClass}
  {n₀ : FloerVertex (reversed X₀) .hat k} {n : FloerVertex (reversed X) .hat s}
  {σ : TurnedTwoHandleTriple h n₀.diagram n₀.path n.diagram n.path}
  {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
  {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
    n.diagram.integralHomology o n.path .hat univ}

open Classical in
/-- **The map of a two-handle turned around** between two structures. -/
theorem exists_summandPart_eq (hm : IsIntegralTwoHandleMap σ o₀ o m)
    (ht : n.diagram.IsAdmissibleFor .hat t) :
    ∃ e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup (withClass n ht) o,
      IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
          σ.surfaceEquiv.1 o₀ o e ∧
        ∀ {x₀ a}, IsOpenBookClass.IsInSummand n₀ o₀ x₀ a →
          e x₀ = summandPart n.diagram o n.path t (m a) := by
  have : Finite n.diagram.Generator := AnalyticBridge.finite_generator n.diagram
  obtain ⟨J₂, oβ, oγ, θ, τ, L, Φ, hθ, hL, hreg, hΦ, hI, hF⟩ := hm
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion o₀ n₀.path k
  have hι' : InducesOnHomology (levelMap (fun (x : n₀.diagram.spinGenerators k)
    (y : (univ : Set n₀.diagram.Generator)) (k : ℤ) => if x.1 = y.1 ∧ k = 0 then (1 : ℤ) else 0)
      Flavour.hat.levels) ι := hι
  rw [FurtherProofs.OpenBook.levelMap_inclusion (subset_univ _)] at hι'
  have h1 := (exists_inducesOnHomology_part n.diagram o n.path t).choose_spec.comp (hF.comp hι')
  have h2 := lcomapDomain_comp_levelMap (R := ℤ)
    (i := Set.inclusion (subset_univ (n₀.diagram.spinGenerators k)))
    (inclusion_injective (subset_univ (n.diagram.spinGenerators t)))
    fun x y => middleCoefficient τ n₀.diagram.basepoint L σ.surfaceEquiv.1 θ 1 x.1 y.1.1
  refine ⟨_, ⟨J₂, oβ, oγ, θ, τ, L, Φ, hθ, hL, hreg, hΦ, hI,
    (congrArg (InducesOnHomology · _) h2).mp h1⟩, fun {x₀ a} ha => ?_⟩
  have h2 : ι x₀ = a := by
    obtain ⟨ι', hι', rfl⟩ := ha
    exact congrArg (· x₀) (InducesOnHomology.unique hι hι')
  exact congrArg (fun b => summandPart n.diagram o n.path t (m b)) h2

/-- **The map between structures without triangles** is zero. -/
theorem eq_zero_of_not_hasTriangle {ht : n.diagram.IsAdmissibleFor .hat t}
    {e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup (withClass n ht) o}
    (he : IsSignedUpperMap.ofTriple (X := reversed X₀) (X' := reversed X) σ.toTripleData σ.output
      σ.surfaceEquiv.1 o₀ o e) (h : ¬HasTriangle σ k t) : e = 0 := by
  obtain ⟨J₂, oβ, oγ, θ, τ, L, Φ, hθ, -, -, -, -, hF⟩ := he
  obtain ⟨-, -, M, d, -, hθM, -⟩ := hθ
  have h0 : levelMap (fun (x : n₀.diagram.spinGenerators k) (y : n.diagram.spinGenerators t) =>
      middleCoefficient τ n₀.diagram.basepoint L σ.surfaceEquiv.1 θ 1 x.1 y.1.1)
        Flavour.hat.levels = 0 :=
    Finsupp.lhom_ext fun p r => by
      have h1 : ∀ (y : n.diagram.spinGenerators t) (i : ℤ), middleCoefficient τ n₀.diagram.basepoint
          L σ.surfaceEquiv.1 θ 1 p.1.1 y.1.1 i = 0 := fun y i => by
        by_contra hne
        obtain ⟨v, hv, q, hq, ψ, -⟩ := exists_class_of_middleCoefficient τ hne
        exact h ⟨p.1, p.1.2, q.1, (hθM q hq).1, v, y, y.2, hv, ⟨ψ⟩⟩
      simp [levelMap, Finsupp.linearCombination_single, h1]
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, hv⟩ := exists_hasClass_of x
  exact (LinearMap.congr_fun h0 v ▸ hasClass_of_inducesOnHomology hF hv).unique hasClass_zero

/-- **A part of the image** that is not zero belongs to a structure with triangles. -/
theorem hasTriangle_of_summandPart_ne_zero (hm : IsIntegralTwoHandleMap σ o₀ o m)
    (ht : n.diagram.IsAdmissibleFor .hat t) {x₀ : integralGroup n₀ o₀} {a}
    (ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a)
    (hne : summandPart n.diagram o n.path t (m a) ≠ 0) : HasTriangle σ k t := by
  by_contra h
  obtain ⟨e, he, he'⟩ := exists_summandPart_eq hm ht
  exact hne ((he' ha).symm.trans (LinearMap.congr_fun (eq_zero_of_not_hasTriangle he h) x₀))

end RefinedNotions.SignedNaturality

end
