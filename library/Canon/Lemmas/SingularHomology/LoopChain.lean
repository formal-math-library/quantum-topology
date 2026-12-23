/-
The singular chain of a closed curve, its class, and chains between homotopic or homologous curves.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.SingularHomology.PairAdditivity
import Canon.Lemmas.SingularHomology.LoopChainBoundary

/-!
# The singular chain of a closed curve

A closed curve `c` of a space `X` is a singular 1-cycle with one simplex, the curve run once from
`c 1`.  Its homology class is the Hurewicz class of the curve.  A homotopy of closed curves gives
two triangles, the annulus, whose boundary is the difference of the curves, and in a path
connected space a combination of curves whose classes in the abelianised fundamental group cancel
is a boundary.

## Main definitions

* `AlgebraicTopology.annulusChain G`: the two triangles of a homotopy of closed curves.

## Main results

* `AlgebraicTopology.cycleClass_loopChain`: its class.
* `AlgebraicTopology.singularChainBoundary_annulusChain`: the boundary of the annulus.
* `AlgebraicTopology.exists_boundary_eq_sum_loopChain`: homologous combinations of curves.
-/

open CategoryTheory Simplicial Opposite FundamentalGroup

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of the chain of a curve is the Hurewicz class of every loop that represents it. -/
theorem cycleClass_loopChain {x : X} {g : FundamentalGroup X x} {c : C(Circle, X)}
    (hg : RepresentsLoop g c) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1
        ((singularChainLinearEquivFinsupp ℤ X 1).symm (loopChain c)) =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) x (Additive.ofMul g) := by
  obtain ⟨q, hq⟩ := hg
  refine Eq.trans ?_ (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath (coeffEquiv.{0} ℤ) q
    (Additive.ofMul g))
  rw [symm_loopChain, cycleClass_ofSimplex_one ℤ (c.comp Circle.loopSimplex) (by
    simp [Circle.loopSimplex_vertex_zero, Circle.loopSimplex_vertex_one])]
  refine Eq.trans ?_ (congrArg (fun g' => Hurewicz.loopClass (coeffEquiv.{0} ℤ) (c 1)
    (Additive.ofMul g')) hq.symm)
  apply (ModuleCat.mono_iff_injective ((Hurewicz.chains X
    (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyι 1)).1 inferInstance
  rw [Hurewicz.homologyι_loopClass_mk, Hurewicz.homologyι_loopClass_mk]
  congr 4

/-- The first triangle of the square `[0, 1] × [0, 1]`, rolled up to the cylinder: the corners
`(0, 0)`, `(1, 0)`, `(1, 1)`. -/
def annulusLower : C(stdSimplex ℝ (Fin 3), unitInterval × Circle) :=
  ⟨fun z => (Set.projIcc 0 1 zero_le_one (z.1 1 + z.1 2), Circle.exp (2 * Real.pi * z.1 2)),
    have h : ∀ i, Continuous fun z : stdSimplex ℝ (Fin 3) => z.1 i :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    (continuous_projIcc.comp ((h 1).add (h 2))).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul (h 2)))⟩

/-- The second triangle: the corners `(0, 0)`, `(0, 1)`, `(1, 1)`. -/
def annulusUpper : C(stdSimplex ℝ (Fin 3), unitInterval × Circle) :=
  ⟨fun z => (Set.projIcc 0 1 zero_le_one (z.1 2), Circle.exp (2 * Real.pi * (z.1 1 + z.1 2))),
    have h : ∀ i, Continuous fun z : stdSimplex ℝ (Fin 3) => z.1 i :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    (continuous_projIcc.comp (h 2)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul ((h 1).add (h 2))))⟩

/-- The chain of a homotopy of closed curves: the two triangles of the annulus. -/
def annulusChain (G : C(unitInterval × Circle, X)) : singularChain X 2 :=
  Finsupp.single (Hurewicz.mapSimplex 2 (G.comp annulusLower)) 1 -
    Finsupp.single (Hurewicz.mapSimplex 2 (G.comp annulusUpper)) 1

/-- The push-forward of an annulus is the annulus of the composed homotopy. -/
theorem lmapDomain_annulusChain (f : C(X, Y)) (G : C(unitInterval × Circle, X)) :
    Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋2⦌)) (annulusChain G) =
      annulusChain (f.comp G) := by
  rw [annulusChain, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

/-- **The boundary of the annulus** is the last curve minus the first. -/
theorem singularChainBoundary_annulusChain (G : C(unitInterval × Circle, X))
    (c₀ c₁ : C(Circle, X)) (h₀ : ∀ z, G (0, z) = c₀ z) (h₁ : ∀ z, G (1, z) = c₁ z) :
    singularChainBoundary X 2 (annulusChain G) = loopChain c₁ - loopChain c₀ := by
  let f : Fin 3 → C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3)) := fun i =>
    ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩
  have hsum : ∀ x : stdSimplex ℝ (Fin 2), x 0 + x 1 = 1 := fun x =>
    (Fin.sum_univ_two _).symm.trans x.2.2
  have hI : ∀ x : stdSimplex ℝ (Fin 2), (stdSimplexHomeomorphUnitInterval x : ℝ) = x 1 :=
    fun x => rfl
  have hloop : ∀ x : stdSimplex ℝ (Fin 2),
      Circle.loopSimplex x = Circle.exp (2 * Real.pi * x 1) := fun x => by
    rw [Circle.loopSimplex_apply, hI]
  have hlow : ∀ y, annulusLower y =
      (Set.projIcc 0 1 zero_le_one (y 1 + y 2), Circle.exp (2 * Real.pi * y 2)) := fun _ => rfl
  have hupp : ∀ y, annulusUpper y =
      (Set.projIcc 0 1 zero_le_one (y 2), Circle.exp (2 * Real.pi * (y 1 + y 2))) := fun _ => rfl
  have hfirst : G.comp (annulusLower.comp (f 0)) = c₁.comp Circle.loopSimplex := by
    ext x
    obtain ⟨-, e1, e2⟩ := Hurewicz.face_zero_apply x
    show G (annulusLower (stdSimplex.map _ x)) = c₁ (Circle.loopSimplex x)
    rw [hlow, e1, e2, hsum, Set.projIcc_right, hloop, ← h₁]
    rfl
  have hlast : G.comp (annulusUpper.comp (f 2)) = c₀.comp Circle.loopSimplex := by
    ext x
    obtain ⟨-, e1, e2⟩ := Hurewicz.face_two_apply x
    show G (annulusUpper (stdSimplex.map _ x)) = c₀ (Circle.loopSimplex x)
    rw [hupp, e1, e2, add_zero, Set.projIcc_left, hloop, ← h₀]
    rfl
  have hdiag : annulusLower.comp (f 1) = annulusUpper.comp (f 1) := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨-, e1, e2⟩ := Hurewicz.face_one_apply x
    show annulusLower (stdSimplex.map _ x) = annulusUpper (stdSimplex.map _ x)
    rw [hlow, hupp, e1, e2, zero_add]
  have hseam : annulusLower.comp (f 2) = annulusUpper.comp (f 0) := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨-, e1, e2⟩ := Hurewicz.face_two_apply x
    obtain ⟨-, e1', e2'⟩ := Hurewicz.face_zero_apply x
    show annulusLower (stdSimplex.map _ x) = annulusUpper (stdSimplex.map _ x)
    rw [hlow, hupp, e1, e2, e1', e2', hsum, add_zero]
    simp
  simp only [annulusChain, singularChainBoundary, map_sub, LinearMap.sum_apply,
    LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Hurewicz.δ_mapSimplex, loopChain, ← hfirst, ← hlast]
  simp only [ContinuousMap.comp_assoc, f] at *
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hdiag, hseam]
  simp
  abel

/-- **Homologous curves.**  In a path connected space, a combination of closed curves whose
classes in the abelianised fundamental group sum to zero is a boundary. -/
theorem exists_boundary_eq_sum_loopChain [PathConnectedSpace X] {x : X} {ι : Type*} (s : Finset ι)
    (n : ι → ℤ) (c : ι → C(Circle, X)) (g : ι → FundamentalGroup X x)
    (hg : ∀ i ∈ s, RepresentsLoop (g i) (c i))
    (h : ∑ i ∈ s, n i • Additive.ofMul (Abelianization.of (g i)) = 0) :
    ∃ w : singularChain X 2, singularChainBoundary X 2 w = ∑ i ∈ s, n i • loopChain (c i) := by
  have hz : singularChainBoundary X 1 (∑ i ∈ s, n i • loopChain (c i)) = 0 := by
    simp only [map_sum, map_zsmul, singularChainBoundary_loopChain]
    exact Finset.sum_eq_zero fun i _ => zsmul_zero _
  have hi : ∀ i ∈ s, IsCycle ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (loopChain (c i))) := fun i _ => by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
      singularChainBoundary_loopChain, map_zero]
  have hcl : cycleClass ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (∑ i ∈ s, n i • loopChain (c i))) = 0 := by
    rw [map_sum]
    refine (cycleClass_sum ℤ 1 s _ fun i hi' => ?_).trans ?_
    · rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
        map_zsmul, singularChainBoundary_loopChain, zsmul_zero, map_zero]
    refine (Finset.sum_congr rfl fun i hi' => (?_ : _ = n i • Hurewicz.hurewiczAddEquiv
      (coeffEquiv.{0} ℤ) x (Additive.ofMul (Abelianization.of (g i))))).trans ?_
    · rw [Hurewicz.hurewiczAddEquiv_apply, ← cycleClass_loopChain (hg i hi')]
      refine Eq.trans (congrArg (cycleClass ℤ (singularChainComplexB ℤ X) 1)
        ((singularChainLinearEquivFinsupp ℤ X 1).symm.map_smul (n i) (loopChain (c i)))) ?_
      refine (cycleClass_smul ℤ 1 (n i) _ (hi i hi')).trans ?_
      exact int_smul_eq_zsmul _ _ _
    · refine Eq.trans ?_ ((congrArg (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x) h).trans
        (map_zero _))
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).symm
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) 1
      ((singularChainLinearEquivFinsupp ℤ X 1).symm (∑ i ∈ s, n i • loopChain (c i))) := by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary, hz,
      map_zero]
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 1 _ hcyc hcl
  refine ⟨singularChainLinearEquivFinsupp ℤ X 2 y, ?_⟩
  apply (singularChainLinearEquivFinsupp ℤ X 1).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply,
    hy]

end AlgebraicTopology
