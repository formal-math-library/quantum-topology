import Canon.Lemmas.DerivedGeometry.ZariskiDescent.IdempotentCover

/-!
# Products from complete orthogonal idempotents

A finite family of complete orthogonal idempotents of `π₀` of an animated algebra makes it the
product of its localisations at them.

## Main results

* `SatakeTheory.isProductDiagram_sliceEnd`: arrows out of a point that split off complete orthogonal
  idempotents end in the factors of a product.
-/

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat InfinityCat.LeftLocalization
  DerivedGeometry

noncomputable section

namespace SatakeTheory

/-- A ring is the product of rings that split off complete orthogonal idempotents. -/
theorem bijective_pi_of_splitsOff {ι : Type*} [Fintype ι] {C : Type u} [CommRing C] {D : ι → Type u}
    [∀ i, CommRing (D i)] (ψ : ∀ i, C →+* D i) {e : ι → C} (he : CompleteOrthogonalIdempotents e)
    (h : ∀ i, SplitsOff (ψ i) (e i)) : Function.Bijective fun x i => ψ i x := by
  classical
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h₀ : ∀ i, e i * (x - y) = 0 := fun i =>
      (h i).2.2 _ ((map_sub _ _ _).trans (sub_eq_zero.2 (congrFun hxy i)))
    have : (∑ i, e i) * (x - y) = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => h₀ i
    rwa [he.complete, one_mul, sub_eq_zero] at this
  · choose x hx using fun i => (h i).1 (y i)
    refine ⟨∑ i, e i * x i, funext fun j => ?_⟩
    have h₀ : ∀ i, i ≠ j → ψ j (e i) = 0 := fun i hij => by
      rw [← mul_one (ψ j (e i)), ← (h j).2.1, ← map_mul, he.ortho hij, map_zero]
    change ψ j (∑ i, e i * x i) = y j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => by rw [map_mul, h₀ i hij, zero_mul])
      (fun hj => absurd (Finset.mem_univ j) hj), map_mul, (h j).2.1, one_mul, hx]

variable {k : Type u} [CommRing k]

/-- Legs that split off complete orthogonal idempotents make a bijection onto the values on the
factors. -/
theorem bijective_legs_of_idempotents {n : ℕ} {X Y : SSet.{u + 1}}
    (σ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ X) (q : X ⟶ Y) (J : Y ⟶ nerve (CommAlgCat.{u} k))
    {e : ULift.{u + 1} (Fin n) →
      (nerveEquiv (J.app _ (q.app _ (σ.app _ (coneVertex n)))) : CommAlgCat.{u} k)}
    (he : CompleteOrthogonalIdempotents e)
    (h : ∀ i, SplitsOff (nerve.homEquiv ((((DerivedGeometry.coneLeg i).map σ).map q).map
        J)).hom.toRingHom (e i)) :
    Function.Bijective fun z (i : ULift.{u + 1} (Fin n)) =>
      (nerve.homEquiv ((nerve.edgeMk (WithTerminal.starTerminal.from
        (WithTerminal.incl.obj (Discrete.mk i) : ProductShape.{u} n)).op).map
          ((σ ≫ q) ≫ J))).hom z :=
  bijective_pi_of_splitsOff _ he h

variable [Algebra ℚ k]

/-- Flat legs that split off complete orthogonal idempotents make a product. -/
theorem isProductDiagram_of_idempotents (hT : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ}
    {X : SSet.{u + 1}} (σ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ X) (q : X ⟶ animatedAlgebras k)
    {e : ULift.{u + 1} (Fin n) →
      pointRing (animatedAlgebras.piZero k) (𝟙 _) (q.app _ (σ.app _ (coneVertex n)))}
    (he : CompleteOrthogonalIdempotents e)
    (hflat : ∀ i, animatedAlgebras.IsFlat (((DerivedGeometry.coneLeg i).map σ).map q).edge)
    (hsplit : ∀ i, SplitsOff (nerve.homEquiv ((((DerivedGeometry.coneLeg i).map σ).map q).map
        (animatedAlgebras.piZero k))).hom.toRingHom (e i)) :
    IsProductDiagram (σ ≫ q) := by
  refine (isProductDiagram_iff_bijective_classes hT (σ ≫ q)).2 fun m => ?_
  let c := ((animatedAlgebras.sphereConstants m
    (q.app _ (σ.app _ (coneVertex n)))).app (0 : Fin 1)).hom
  exact bijective_legs_of_idempotents σ q _ (he.map c.toRingHom)
    fun i => animatedAlgebras.splitsOff_classesMap m _ (hflat i) (he.idem i) (hsplit i)

/-- A diagram of arrows out of a point from an invertible one to étale ones that split off complete
orthogonal idempotents ends in a product. -/
theorem isProductDiagram_sliceEnd (hT : InfinityCat.IsEquivalence (toAnimated k)) {n : ℕ}
    {s : (animatedAlgebras k) _⦋0⦌} (σ : nerve (ProductShape.{u} n)ᵒᵖ ⟶ slice s)
    {e : ULift.{u + 1} (Fin n) → pointRing (animatedAlgebras.piZero k) (𝟙 _) s}
    (he : CompleteOrthogonalIdempotents e)
    {c : (slice s) _⦋0⦌} (hc : σ.app _ (coneVertex n) = c)
    (hv : InfinityCat.IsInvertibleEdge (sliceEdge c)) {b : ULift.{u + 1} (Fin n) → (slice s) _⦋0⦌}
    (hb : ∀ i, σ.app _ (factorVertex i) = b i)
    (h : ∀ i, animatedAlgebras.IsEtale (sliceEdge (b i)).edge ∧
      SplitsOff (edgeMap (animatedAlgebras.piZero k) (sliceEdge (b i))).hom.toRingHom (e i)) :
    IsProductDiagram (σ ≫ sliceEnd s) := by
  subst hc
  have l := fun i => isEtale_and_splitsOff_of_map σ (DerivedGeometry.coneLeg i) hv (hb i) (h i).1
    (h i).2
  exact isProductDiagram_of_idempotents hT σ (sliceEnd s)
    (he.map (edgeMap (animatedAlgebras.piZero k)
      (sliceEdge (σ.app _ (coneVertex n)))).hom.toRingHom)
    (fun i => (l i).1.1) fun i => (splitsOff_edgeMap_iff _ _ _).1 (l i).2

end SatakeTheory
