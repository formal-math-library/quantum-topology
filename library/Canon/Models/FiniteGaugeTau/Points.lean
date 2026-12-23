import Canon.Models.FiniteGaugeTau.Holonomy
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

open CategoryTheory MulOpposite groupCohomology Simplicial

universe u

noncomputable section

namespace DijkgraafWitten.Tau.Tests

/-- The point, as a space of `TopCat.{u}`. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

/-- The point has at most one singular `n`-simplex. -/
theorem subsingleton_simplex_pt (n : ℕ) : Subsingleton ((TopCat.toSSet.obj pt.{u}) _⦋n⦌) :=
  haveI : Subsingleton C(stdSimplex ℝ (Fin (n + 1)), pt.{u}) :=
    ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  (TopCat.toSSetObjEquiv pt.{u} _).subsingleton

/-- The singular `n`-simplex of the point. -/
def pointSimplex (n : ℕ) : (TopCat.toSSet.obj pt.{u}) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv pt.{u} _).symm (ContinuousMap.const _ PUnit.unit)

/-- On the point, the boundary of every singular 1-chain is `0` (both faces agree). -/
theorem singularBoundary_pt_eq_zero (d : pt.{u}.SingularChain 1) :
    pt.{u}.singularBoundary 0 d = 0 := by
  have := subsingleton_simplex_pt.{u} 0
  have h : (fun σ : (TopCat.toSSet.obj pt.{u}) _⦋0 + 1⦌ => ∑ i : Fin (0 + 2),
      ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single ((TopCat.toSSet.obj pt.{u}).δ i σ) (1 : ℤ)) = 0 := by
    funext σ
    rw [Fin.sum_univ_two, Subsingleton.elim ((TopCat.toSSet.obj pt.{u}).δ 1 σ)
      ((TopCat.toSSet.obj pt.{u}).δ 0 σ)]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      add_neg_cancel, Pi.zero_apply]
  rw [TopCat.singularBoundary, h, Finsupp.linearCombination_zero, LinearMap.zero_apply]

/-- The pin of `[M]` bars the degenerate choice: `0` is NOT a fundamental cycle of the point. -/
theorem not_isFundamentalCycle_zero_point :
    ¬ AlgebraicTopology.IsFundamentalCycle pt.{u} 0 0 := by
  rintro ⟨-, h⟩
  obtain ⟨k, d, hd⟩ := h PUnit.unit (Finsupp.single (pointSimplex.{u} 0) 1) trivial
  rw [singularBoundary_pt_eq_zero, smul_zero, sub_zero, sub_zero] at hd
  have hmem : pointSimplex.{u} 0 ∈ (Finsupp.single (pointSimplex.{u} 0) (1 : ℤ)).support := by
    rw [Finsupp.support_single _ one_ne_zero]
    exact Finset.mem_singleton_self _
  exact hd _ hmem (Set.mem_range_self (stdSimplex.vertex 0)) (Subsingleton.elim _ _)

/-- `e • [pt]` is a fundamental cycle of the point for `e = ±1` (`e * e = 1`): both orientations. -/
theorem isFundamentalCycle_point (e : ℤ) (he : e * e = 1) :
    AlgebraicTopology.IsFundamentalCycle pt.{u} 0 (Finsupp.single (pointSimplex.{u} 0) e) := by
  have := subsingleton_simplex_pt.{u} 0
  refine ⟨trivial, fun x c _ => ⟨c (pointSimplex.{u} 0) * e, 0, fun σ hσ => ?_⟩⟩
  have h0 : c - (c (pointSimplex.{u} 0) * e) • Finsupp.single (pointSimplex.{u} 0) e -
      pt.{u}.singularBoundary 0 0 = 0 := by
    ext τ
    rw [map_zero, sub_zero, Subsingleton.elim τ (pointSimplex.{u} 0)]
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_assoc, he, mul_one, sub_self, Finsupp.coe_zero,
      Pi.zero_apply]
  rw [h0, Finsupp.support_zero] at hσ
  exact absurd hσ (Finset.notMem_empty σ)

/-- The point is a closed `0`-manifold: the rows at `M = pt` are not vacuous (reader §3). -/
theorem isClosedManifold_point : IsClosedManifold 0 PUnit.{u + 1} :=
  ⟨inferInstance, inferInstance,
    ⟨(Homeomorph.homeomorphOfUnique PUnit.{u + 1}
      (EuclideanSpace ℝ (Fin 0))).toOpenPartialHomeomorph.singletonChartedSpace
      (Homeomorph.toOpenPartialHomeomorph_source _)⟩⟩

/-- The circle `ℝ/ℤ` is a closed `1`-manifold: the rows on the circle are not vacuous (reader
§3). Charts: Mathlib's `Circle` chart, moved along `ℝ/ℤ ≃ₜ Circle`. -/
theorem isClosedManifold_addCircle : IsClosedManifold 1 (AddCircle (1 : ℝ)) :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  letI : ChartedSpace Circle (AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle one_ne_zero).toOpenPartialHomeomorph.singletonChartedSpace
      (Homeomorph.toOpenPartialHomeomorph_source _)
  ⟨inferInstance, inferInstance, ⟨ChartedSpace.comp (EuclideanSpace ℝ (Fin 1)) Circle _⟩⟩

variable {F : Type} [Group F] [TopologicalSpace F]

/-- Test (a), the SIGN, PROVED: at `N = pt`, `n = 0`, `c = [pt]`, a bundle map `φ` with
`φ(s) = s ⬝ a` has `χ_z(φ; s, s) = z(a⁻¹)` (the vertical step is `a⁻¹`, not `a`). With `z` a
homomorphism (B0) this is `z(a)⁻¹` (`testA`). -/
theorem character_point (z : (Fin 1 → F) → Additive ℂˣ) (P : PrincipalBundle.{0} F PUnit.{1})
    (s : Sect P) (φ : P.E → P.E) (hφ : IsBundleMap P P φ) (a : F)
    (ha : φ (s.1 PUnit.unit) = op a • s.1 PUnit.unit) :
    character z hφ s s (Finsupp.single (pointSimplex.{0} 0) 1) =
      Additive.toMul (z fun _ => a⁻¹) := by
  have key : ∀ (i : Fin 1) (t' : (Fin 0 → F) × (Fin 0 → F) × F),
      PrismIs hφ s s (pointSimplex.{0} 0) i t' ↔
        t' = ((Fin.elim0, Fin.elim0, a⁻¹) : (Fin 0 → F) × (Fin 0 → F) × F) := by
    rintro i ⟨g, g', k⟩
    have hv : simplexMap (pointSimplex.{0} 0) (stdSimplex.vertex i) = PUnit.unit := rfl
    have hg : g = Fin.elim0 := Subsingleton.elim _ _
    have hg' : g' = Fin.elim0 := Subsingleton.elim _ _
    subst hg hg'
    simp only [PrismIs, VerticalIs, Carries, HolonomyIs, IsEmpty.forall_iff, true_and, hv, ha,
      smul_smul, ← op_mul, smul_eq_self_iff, Prod.mk.injEq]
    exact ⟨eq_inv_of_mul_eq_one_right, fun h => h ▸ mul_inv_cancel a⟩
  have hp : prismArg (0 : Fin 1)
      ((Fin.elim0, Fin.elim0, a⁻¹) : (Fin 0 → F) × (Fin 0 → F) × F) = fun _ => a⁻¹ :=
    funext fun (j : Fin 1) => by
      rw [Subsingleton.elim j 0]
      exact Fin.insertNth_apply_same _ _ _
  change Additive.toMul (Finsupp.linearCombination ℤ _ (Finsupp.single _ 1)) = _
  rw [Finsupp.linearCombination_single, one_smul,
    transgressionCochain_apply z hφ s s _ (fun _ => (Fin.elim0, Fin.elim0, a⁻¹)) key,
    Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, hp]

/-- Test (f) reduced to B2, PROVED: the general face statement gives the order row. -/
theorem holonomyFaceOne_of_face [DiscreteTopology F] {M : Type u} [TopologicalSpace M]
    (h : HolonomyFace F M) : HolonomyFaceOne F M := by
  intro P s σ g g' hg hg'
  have h1 := h P s 1 σ 1 g hg
  have hu := (holonomyUnique (F := F) (M := M) P s 1
    ((TopCat.toSSet.obj (TopCat.of M)).δ 1 σ)).unique hg' h1
  rw [hu]
  exact faceTuple_one g

/-- Test (f) (B2): the order of holonomy on a 2-simplex at `F = S₃` (discrete). FALSE for a
left-action convention (`g₀₂ = g₁₂ g₀₁`), since `S₃` is not commutative. -/
def TestF (M : Type) [TopologicalSpace M] : Prop :=
  letI : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  haveI : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  HolonomyFaceOne (Equiv.Perm (Fin 3)) M

/-- The loop `t ↦ t₁ mod 1` of the circle `ℝ/ℤ`, as a singular 1-simplex. -/
def loopSimplex : (TopCat.toSSet.obj (TopCat.of (AddCircle (1 : ℝ)))) _⦋1⦌ :=
  (TopCat.toSSetObjEquiv (TopCat.of (AddCircle (1 : ℝ))) _).symm
    ⟨fun t => ((t.1 1 : ℝ) : AddCircle (1 : ℝ)),
      (AddCircle.continuous_mk' 1).comp ((continuous_apply 1).comp continuous_subtype_val)⟩

variable (F) in
/-- Test (g) at `N = pt`: on the circle with the loop `[S¹]`, a bundle whose holonomy along the
loop is `g` has weight `z(g)`. The mapping torus of `φ = L_a` over `S¹ = S¹ × pt`, glued by
`(p, 1) ∼ (φ p, 0)`, has holonomy `a⁻¹`, so its weight is `z(a)⁻¹ = χ(L_a)` by `testA`. -/
def TestG [DiscreteTopology F] : Prop :=
  ∀ (z : cocycles (coeff F) 1) (P : PrincipalBundle.{0} F (AddCircle (1 : ℝ))) (s : Sect P)
    (g : F), HolonomyIs P s loopSimplex (fun _ => g) →
    weight ((π (coeff F) 1).hom z) P (Finsupp.single loopSimplex 1) =
      Additive.toMul (cochainOf z fun _ => g)

def LoopFundamental : Prop :=
  AlgebraicTopology.IsFundamentalCycle (TopCat.of (AddCircle (1 : ℝ))) 1
    (Finsupp.single loopSimplex 1)

end DijkgraafWitten.Tau.Tests
