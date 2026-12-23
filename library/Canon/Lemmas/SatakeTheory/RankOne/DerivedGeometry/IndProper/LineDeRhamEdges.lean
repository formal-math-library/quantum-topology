import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.LineDeRhamPoints

/-!
# The dg points of the de Rham prestack of the line are classes of cycles

A dg point of the de Rham prestack of the affine line over a semifree algebra is the point of a
cycle of degree zero, two cycles give the same point exactly when their difference is nilpotent in
homology, and an edge is determined by its start and its map of algebras: it pushes the cycle
along the map.

## Main results

* `DerivedGeometry.LinePoints.exists_eq_pointAt`, `pointAt_eq_iff`: the points.
* `DerivedGeometry.LinePoints.eq_pointAt_of_edge`: the edges.
* `DerivedGeometry.LinePoints.bijective_residue`, `bijective_aeval_of_residue`: coordinates of the
  polynomial line.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet CommDGAlgCat InfinityCat

namespace SatakeTheory.RankOne.DerivedGeometry.LinePoints

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The dg points of the de Rham prestack of the line have unique lifts. -/
theorem isDiscreteLeftFibration_algebra :
    IsDiscreteLeftFibration
      (Prestack.dgPoints.algebra (ClassicalPrestack.affineLine k).deRham) :=
  (Prestack.isDiscreteLeftFibration_functorDeRham
    (forget (CommAlgCat.{u} k))).of_isPullback
      (Prestack.isPullback_dgPoints (ClassicalPrestack.affineLine k).deRham)

/-- Every dg point over a semifree algebra is the point of a cycle. -/
theorem exists_eq_pointAt [Algebra ℚ k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R) :
    ∃ z, y = pointAt R z := by
  obtain ⟨⟨p, R'⟩, hpR⟩ := y
  obtain rfl : R' = algebraVertex R := hy
  obtain ⟨⟨c, A⟩, hcA⟩ := p
  obtain rfl : A = (toAnimated k).app _ (algebraVertex R) := hpR
  let c₀ : (ClassicalPrestack.affineLine k).obj :=
    (c : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0
  have hc : (ClassicalPrestack.affineLine k).p.obj c₀ = residueRing R :=
    congrArg (fun e : ComposableArrows (CommAlgCat.{u} k) 0 => e.obj 0) hcA
  obtain ⟨x, hx⟩ : ∃ x : residueRing R,
      c₀ = ClassicalPrestack.affineLine.point k (residueRing R) x := by
    obtain ⟨B, x⟩ := c₀
    obtain rfl : B = residueRing R := hc
    exact ⟨x, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, rfl⟩ := surjective_piZeroClass (algebraVertex R) 0 a
  exact ⟨z, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (ComposableArrows.ext₀ hx) rfl)) rfl)⟩

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The class of a cycle vanishes in the reduced ring exactly when it is nilpotent in
homology. -/
theorem residue_eq_iff [Algebra ℚ k] {a b : R.1.zeroCycles} :
    residue R a = residue R b ↔ IsNilpotent (toZeroHomology _ (b - a)) := by
  refine ⟨fun h => ?_, residue_eq⟩
  have h' : IsNilpotent (piZeroClass (algebraVertex R) 0 (b - a)) :=
    (congrArg IsNilpotent (map_sub (piZeroClass (algebraVertex R) 0) b a)).mpr
      (mem_nilradical.1 (Ideal.Quotient.eq.1 h.symm))
  exact (congrArg IsNilpotent ((zeroHomologyEquiv (algebraVertex R) 0).symm_apply_apply
    (toZeroHomology _ (b - a)))).mp (h'.map (zeroHomologyEquiv (algebraVertex R) 0).symm)

/-- The point of a cycle determines its class. -/
theorem residue_eq_of_pointAt_eq {a b : R.1.zeroCycles} (h : pointAt R a = pointAt R b) :
    residue R a = residue R b := by
  have h₀ : ClassicalPrestack.affineLine.point k (residueRing R) (residue R a) =
      ClassicalPrestack.affineLine.point k (residueRing R) (residue R b) :=
    congrArg (fun w : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham :
      SSet.{u + 1}) _⦋0⦌ =>
        (w.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0) h
  exact eq_of_heq (Sigma.mk.inj h₀).2

/-- Two cycles give the same point exactly when they differ by a nilpotent class. -/
theorem pointAt_eq_iff [Algebra ℚ k] {a b : R.1.zeroCycles} :
    pointAt R a = pointAt R b ↔ IsNilpotent (toZeroHomology _ (b - a)) :=
  ⟨fun h => residue_eq_iff.1 (residue_eq_of_pointAt_eq h), fun h => pointAt_eq (residue_eq h)⟩

/-- An edge out of the point of a cycle ends at the point of its image. -/
theorem eq_pointAt_of_edge {z : R.1.zeroCycles} (φ : R.1 ⟶ S.1)
    {v y : (Prestack.dgPoints (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (g : SSet.Edge v y) (hv : v = pointAt R z)
    (hg : (Prestack.dgPoints.algebra _).app _ g.edge = (algebraEdge φ).edge) :
    y = pointAt S (zeroCyclesMap φ z) := by
  subst hv
  have h : g.edge = pointEdge z φ := isDiscreteLeftFibration_algebra.simplex_ext hg
    ((vertexOf_zero_one _).trans (g.src_eq.trans
      ((δ_one_pointEdge z φ).symm.trans (vertexOf_zero_one _).symm)))
  exact g.tgt_eq.symm.trans ((congrArg _ h).trans (δ_zero_pointEdge z φ))

/-- The cycles of degree zero of the polynomial line are their classes in the reduced ring. -/
theorem bijective_residue [Algebra ℚ k] [IsDomain k] :
    Function.Bijective fun a : (polynomialDGAlgebra k 1).1.zeroCycles =>
      residue (polynomialDGAlgebra k 1) a := by
  let P := polynomialDGAlgebra k 1
  have hval : ∀ a : P.1.zeroCycles, IsNilpotent (toZeroHomology _ a) → a = 0 := fun a h => by
    obtain ⟨n, hn⟩ := h
    rw [← map_pow] at hn
    obtain ⟨e, he, hde⟩ := (Ideal.Quotient.eq_zero_iff_mem.1 hn :
      a ^ n ∈ zeroBoundaries P.1)
    have h₀ : (a.1 : MvPolynomial (Fin 1) k) ^ n = 0 := by
      rw [← SubmonoidClass.coe_pow, ← hde]
      rfl
    exact Subtype.ext (eq_zero_of_pow_eq_zero h₀)
  exact ⟨fun a b h => (sub_eq_zero.1 (hval _ (residue_eq_iff.1 h))).symm,
    Ideal.Quotient.mk_surjective.comp (surjective_piZeroClass (algebraVertex P) 0)⟩

/-- A cycle of degree zero of the polynomial line is a coordinate when its class in the reduced
ring is one. -/
theorem bijective_aeval_of_residue [Algebra ℚ k] [IsDomain k]
    (τ : (polynomialDGAlgebra k 1).1.zeroCycles)
    (hτ : Function.Bijective
      (Polynomial.aeval (residue (polynomialDGAlgebra k 1) τ) :
        Polynomial k →ₐ[k] residueRing (polynomialDGAlgebra k 1))) :
    Function.Bijective (Polynomial.aeval (τ.1 : MvPolynomial (Fin 1) k) :
      Polynomial k →ₐ[k] MvPolynomial (Fin 1) k) := by
  let P := polynomialDGAlgebra k 1
  let res : P.1.zeroCycles →ₐ[k] residueRing P :=
    (Ideal.Quotient.mkₐ k _).comp (piZeroClass (algebraVertex P) 0)
  have hres : Function.Bijective res := bijective_residue
  have hco : ∀ p : Polynomial k, res (Polynomial.aeval τ p) =
      Polynomial.aeval (residue P τ) p := fun p => (Polynomial.aeval_algHom_apply res τ p).symm
  have hτ' : Function.Bijective (Polynomial.aeval τ : Polynomial k →ₐ[k] P.1.zeroCycles) :=
    (Function.Bijective.of_comp_iff' hres _).1 ((congrArg Function.Bijective
      (funext hco : res ∘ (Polynomial.aeval τ : Polynomial k → P.1.zeroCycles) = _)).mpr hτ)
  refine (congrArg Function.Bijective (funext fun p =>
    (Polynomial.aeval_algHom_apply (zeroCycles P.1).val τ p).symm :
      (fun p : Polynomial k => ((Polynomial.aeval τ p : P.1.zeroCycles).1 :
        MvPolynomial (Fin 1) k)) = _)).mp ?_
  exact ⟨Subtype.val_injective.comp hτ'.1, fun c => by
    obtain ⟨p, hp⟩ := hτ'.2 ⟨c, mem_degreeZeroDeg_zero c, rfl⟩
    exact ⟨p, congrArg Subtype.val hp⟩⟩

end SatakeTheory.RankOne.DerivedGeometry.LinePoints

end
