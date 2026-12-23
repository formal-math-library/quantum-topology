import Canon.Lemmas.CWComplex.CircleReal
import Canon.Lemmas.Manifold.FlatTorusBundle
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularHomology.ChainSupport
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Topology.ObstructionClass

/-!
# The double covering of the circle

The doubling map `x ↦ 2 x` of the circle `ℝ / ℤ` is a principal bundle for the group of the
translations by its kernel, a group with two elements.  Its obstruction class, with respect to
any universal bundle of this group, is not zero, and twice it is zero: the class is the homology
class of a loop of the classifying space whose lift to the universal bundle is not closed, while
the lift of the loop run twice is.

## Main results

* `Manifold.FlatTorus.doubleHom`: the doubling map of the circle as a homomorphism.
* `Manifold.FlatTorus.isPrincipalBundle_doubleHom`: it is a principal bundle for its kernel.
* `Manifold.FlatTorus.fundamentalClass_circle_eq_loopClass`: the fundamental class of the circle
  is the homology class of the loop `t ↦ t`.
* `Manifold.FlatTorus.addOrderOf_eq_two_of_isObstructionClass_doubleHom`: the obstruction class
  of the double covering of the circle has order two.
-/

open CategoryTheory AlgebraicTopology Set Topology

namespace Manifold.FlatTorus

/-- The doubling map `x ↦ 2 x` of the circle `ℝ / ℤ`, as a homomorphism of additive groups. -/
def doubleHom : FlatTorus 1 →+ FlatTorus 1 :=
  nsmulAddMonoidHom 2

/-- The doubling map takes a point `x` of the circle to `2 • x`. -/
@[simp]
theorem doubleHom_apply (x : FlatTorus 1) : doubleHom x = 2 • x :=
  rfl

/-- The doubling map of the circle is covered by the doubling map of the line. -/
theorem doubleHom_proj (y : EuclideanSpace ℝ (Fin 1)) : doubleHom (proj y) = proj (y + y) := by
  rw [doubleHom_apply, two_nsmul, proj_add]

/-- The doubling map of the circle is continuous. -/
theorem continuous_doubleHom : Continuous (doubleHom : FlatTorus 1 → FlatTorus 1) :=
  continuous_nsmul 2

/-- The doubling map of the circle is surjective. -/
theorem doubleHom_surjective : Function.Surjective (doubleHom : FlatTorus 1 → FlatTorus 1) := by
  intro x
  obtain ⟨y, rfl⟩ := proj_surjective x
  refine ⟨proj ((2 : ℝ)⁻¹ • y), ?_⟩
  rw [doubleHom_proj, ← two_smul ℝ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- The doubling map of the circle is a quotient map. -/
theorem isQuotientMap_doubleHom : IsQuotientMap (doubleHom : FlatTorus 1 → FlatTorus 1) :=
  continuous_doubleHom.isClosedMap.isQuotientMap continuous_doubleHom doubleHom_surjective

/-- The kernel of the doubling map of the circle is discrete. -/
theorem discreteTopology_ker_doubleHom : DiscreteTopology doubleHom.ker := by
  obtain ⟨e, he0, he⟩ := isLocalHomeomorph_proj (d := 1) 0
  have hV : IsOpen (e.source ∩ (fun y : EuclideanSpace ℝ (Fin 1) => y + y) ⁻¹' e.source) :=
    e.open_source.inter (e.open_source.preimage (continuous_id.add continuous_id))
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨_, isOpenMap_proj _ hV, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨y, ⟨hy, hy'⟩, hxy⟩ := hx
    have h1 : proj (y + y) = proj 0 := by
      rw [← doubleHom_proj, hxy, proj_zero]
      exact x.2
    rw [he] at h1
    have h2 : y + y = 0 := e.injOn hy' he0 h1
    have h3 : y = 0 := by
      have h4 : (2 : ℝ) • y = 0 := by rw [two_smul, h2]
      exact (smul_eq_zero.1 h4).resolve_left two_ne_zero
    refine Subtype.ext ?_
    rw [← hxy, h3, proj_zero]
    rfl
  · rw [mem_singleton_iff.1 hx]
    exact ⟨0, ⟨he0, by simpa using he0⟩, proj_zero⟩

/-- The doubling map of the circle is a principal bundle for the group of the translations by
its kernel. -/
theorem isPrincipalBundle_doubleHom :
    IsPrincipalBundle (Multiplicative doubleHom.ker) (doubleHom : FlatTorus 1 → FlatTorus 1) := by
  have := discreteTopology_ker_doubleHom
  exact ((isQuotientMap_doubleHom.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (f := doubleHom) DiscreteTopology.isDiscrete).toMultiplicative _).isPrincipalBundle

/-- The singular `1`-simplex `t ↦ t` of the circle: the affine path from `0` to `1` of the line,
read in the quotient. -/
noncomputable def loopSimplex : C(stdSimplex ℝ (Fin 2), FlatTorus 1) :=
  (projMap 1).comp (SingularSimplex.affine ![0, EuclideanSpace.single 0 1])

/-- The value of `loopSimplex` at a point `t` of the standard simplex is the image in the circle of
the point of the line whose coordinate is the coordinate `t 1` of `t`. -/
theorem loopSimplex_apply (t : stdSimplex ℝ (Fin 2)) :
    loopSimplex t = proj ((t : Fin 2 → ℝ) 1 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  change proj (SingularSimplex.affine ![0, EuclideanSpace.single 0 1] t) = _
  rw [SingularSimplex.affine_apply, Fin.sum_univ_two]
  simp

/-- The simplex `loopSimplex` takes the vertex `0` of the standard simplex to the point `0` of the
circle. -/
theorem loopSimplex_vertex_zero : loopSimplex (stdSimplex.vertex 0) = 0 := by
  rw [loopSimplex_apply]
  simp [stdSimplex.vertex, proj_zero]

/-- The simplex `loopSimplex` takes the vertex `1` of the standard simplex to the point `0` of the
circle. -/
theorem loopSimplex_vertex_one : loopSimplex (stdSimplex.vertex 1) = 0 := by
  rw [loopSimplex_apply]
  simp [stdSimplex.vertex, proj_single_one]

/-- The simplex `loopSimplex` takes the same value at the two vertices of the standard simplex. -/
theorem loopSimplex_vertex :
    loopSimplex (stdSimplex.vertex 1) = loopSimplex (stdSimplex.vertex 0) :=
  loopSimplex_vertex_one.trans loopSimplex_vertex_zero.symm

/-- **The fundamental class of the circle is the class of the loop `t ↦ t`.** -/
theorem fundamentalClass_circle_eq_loopClass :
    (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1).fundamentalClass =
      Hurewicz.loopClass (coeffEquiv.{0} ℤ) (loopSimplex (stdSimplex.vertex 0))
        (Additive.ofMul (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (simplexLoop loopSimplex loopSimplex_vertex)))) := by
  have hv : cubeVertex (default : Equiv.Perm (Fin 1)) = ![0, EuclideanSpace.single 0 1] := by
    funext k
    ext j
    fin_cases k <;> fin_cases j <;> simp [cubeVertex_apply]
  have hc : cubeCycle 1 = affineChain (projMap 1) ![0, EuclideanSpace.single 0 1] := by
    rw [cubeCycle, Fintype.sum_unique, hv]
    simp
  have hz : IsFundamentalCycle (orientation 1)
      (affineChain (projMap 1) ![0, EuclideanSpace.single 0 1]) :=
    hc ▸ isFundamentalCycle_cubeCycle 0
  have h1 := BordismB.ClosedOrientedManifold.fundamentalClass_eq_cycleClass
    (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1) hz
  have h2 : (singularChainLinearEquivFinsupp ℤ (FlatTorus 1) 1).symm
      (affineChain (projMap 1) ![0, EuclideanSpace.single 0 1]) =
      singularChainComplexB.ofSimplex ℤ 1 loopSimplex := by
    rw [LinearEquiv.symm_apply_eq, singularChainLinearEquivFinsupp_ofSimplex]
    rfl
  exact h1.trans ((congrArg _ h2).trans (cycleClass_ofSimplex_one ℤ loopSimplex loopSimplex_vertex))

/-- The point `1/2` of the circle `ℝ / ℤ`. -/
noncomputable def half : FlatTorus 1 :=
  proj ((2 : ℝ)⁻¹ • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

/-- The point `1/2` lies in the kernel of the doubling map. -/
theorem doubleHom_half : doubleHom half = 0 := by
  rw [half, doubleHom_proj, ← two_smul ℝ, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    proj_single_one]

/-- The point `1/2` of the circle is not the point `0`. -/
theorem half_ne_zero : half ≠ 0 := by
  intro h
  rw [half, ← proj_zero, proj_eq_proj_iff] at h
  obtain ⟨n, hn⟩ := h 0
  have h2 : (2 * n : ℝ) = -1 := by
    rw [← hn]
    simp
  have h3 : 2 * n = -1 := by exact_mod_cast h2
  omega

/-- The path `t ↦ t / 2` of the circle, from `0` to `1/2`: the lift through the doubling map of
the loop `t ↦ t`. -/
noncomputable def halfPath : Path (0 : FlatTorus 1) half where
  toFun t := proj (((t : ℝ) / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  continuous_toFun := by
    refine continuous_proj.comp ?_
    fun_prop
  source' := by simp [proj_zero]
  target' := by simp [half]

/-- The doubling map carries the path `t ↦ t / 2` to the loop `t ↦ t`. -/
theorem doubleHom_halfPath (t : unitInterval) :
    doubleHom (halfPath t) = simplexLoop loopSimplex loopSimplex_vertex t := by
  change doubleHom (proj _) = loopSimplex (stdSimplexHomeomorphUnitInterval.symm t)
  rw [doubleHom_proj, loopSimplex_apply, ← add_smul, add_halves]
  rfl

section Obstruction

open IsPrincipalBundle

variable {EG : Type*} {BG : Type} [TopologicalSpace EG] [TopologicalSpace BG]
  [MulAction (Multiplicative doubleHom.ker) EG] {π : EG → BG}

/-- The obstruction class of the double covering of the circle, with respect to a universal
bundle `π : EG → BG` of its group, is the homology class of an element `q` of the fundamental
group of `BG` with `q * q = 1` whose image in the abelianised fundamental group is not trivial:
the image of the loop `t ↦ t` under a classifying map.  The lift of this loop to `EG` through a
morphism of bundles ends at the translate of its origin by the point `1/2` of the kernel. -/
theorem exists_loopClass_of_isObstructionClass_doubleHom
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (hc : IsObstructionClass (Multiplicative doubleHom.ker) π
      (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1) (⇑doubleHom) c) :
    PathConnectedSpace BG ∧ ∃ (b : BG) (q : FundamentalGroup BG b), q * q = 1 ∧
      Abelianization.of q ≠ 1 ∧ c = Hurewicz.loopClass (coeffEquiv.{0} ℤ) b (Additive.ofMul q) := by
  obtain ⟨γ, ⟨hU, hp, f, hf, hfγ⟩, rfl⟩ := hc
  have := discreteTopology_ker_doubleHom
  have hcov := (IsPrincipalBundle.of_isUniversalPrincipalBundle hU).isQuotientCoveringMap
  have : ContractibleSpace EG := hU.2.2.2.2
  have : PathConnectedSpace BG := hcov.surjective.pathConnectedSpace hcov.continuous
  have hx0 : loopSimplex (stdSimplex.vertex 0) = 0 := loopSimplex_vertex_zero
  let e₀ : π ⁻¹' {γ (loopSimplex (stdSimplex.vertex 0))} :=
    ⟨f 0, by rw [mem_preimage, hfγ, map_zero, hx0]; rfl⟩
  let e₁ : π ⁻¹' {γ (loopSimplex (stdSimplex.vertex 0))} :=
    ⟨f half, by rw [mem_preimage, hfγ, doubleHom_half, hx0]; rfl⟩
  let q : FundamentalGroup BG (γ (loopSimplex (stdSimplex.vertex 0))) :=
    FundamentalGroup.map γ _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (simplexLoop loopSimplex loopSimplex_vertex)))
  have hmon : hcov.isCoveringMap.monodromy q e₀ = e₁ := by
    refine hcov.isCoveringMap.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk (halfPath.map f.continuous)) ?_
    change Path.Homotopic.Quotient.mk ((halfPath.map f.continuous).map hcov.continuous) =
      Path.Homotopic.Quotient.mk
        (((simplexLoop loopSimplex loopSimplex_vertex).map γ.continuous).cast e₀.2 e₁.2)
    refine congrArg _ (Path.ext (funext fun t => ?_))
    change π (f (halfPath t)) = γ (simplexLoop loopSimplex loopSimplex_vertex t)
    rw [hfγ, doubleHom_halfPath]
  let g₁ : Multiplicative doubleHom.ker := Multiplicative.ofAdd ⟨half, doubleHom_half⟩
  have hθ : hcov.fundamentalGroupToMulOpposite e₀ q = MulOpposite.op g₁ := by
    rw [hcov.fundamentalGroupToMulOpposite_apply_eq_Iff, hmon]
    change g₁ • f 0 = f half
    rw [← hf]
    congr 1
    exact add_zero _
  have hg₁ : g₁ * g₁ = 1 :=
    congrArg Multiplicative.ofAdd
      (Subtype.ext ((two_nsmul half).symm.trans doubleHom_half) :
        (⟨half, doubleHom_half⟩ + ⟨half, doubleHom_half⟩ : doubleHom.ker) = 0)
  have hg₁' : g₁ ≠ 1 := fun h =>
    half_ne_zero (congrArg (fun g => ((Multiplicative.toAdd g : doubleHom.ker) : FlatTorus 1)) h)
  refine ⟨inferInstance, γ (loopSimplex (stdSimplex.vertex 0)), q, ?_, ?_, ?_⟩
  · refine hcov.fundamentalGroupToMulOpposite_injective e₀ ?_
    rw [map_mul, hθ, map_one, ← MulOpposite.op_mul, hg₁, MulOpposite.op_one]
  · intro h1
    have h2 := congrArg (Abelianization.lift (hcov.fundamentalGroupToMulOpposite e₀)) h1
    rw [Abelianization.lift_apply_of, map_one, hθ] at h2
    exact hg₁' (MulOpposite.op_injective h2)
  · exact (congrArg _ fundamentalClass_circle_eq_loopClass).trans
      (Hurewicz.loopClass_map (coeffEquiv.{0} ℤ) γ _ _)

/-- Twice the obstruction class of the double covering of the circle is zero. -/
theorem two_nsmul_eq_zero_of_isObstructionClass_doubleHom
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (hc : IsObstructionClass (Multiplicative doubleHom.ker) π
      (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1) (⇑doubleHom) c) :
    2 • c = 0 := by
  obtain ⟨-, b, q, hq, -, rfl⟩ := exists_loopClass_of_isObstructionClass_doubleHom hc
  rw [← map_nsmul, two_nsmul, ← ofMul_mul, hq, ofMul_one, map_zero]

/-- The obstruction class of the double covering of the circle is not zero. -/
theorem ne_zero_of_isObstructionClass_doubleHom
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (hc : IsObstructionClass (Multiplicative doubleHom.ker) π
      (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1) (⇑doubleHom) c) :
    c ≠ 0 := by
  obtain ⟨_, b, q, -, hq, rfl⟩ := exists_loopClass_of_isObstructionClass_doubleHom hc
  intro h0
  refine hq ?_
  have h1 := (Hurewicz.loopClass_eq_iff (coeffEquiv.{0} ℤ) b q 1).1
    (by rw [h0, ofMul_one, map_zero])
  rwa [map_one] at h1

/-- **The obstruction class of the double covering of the circle has order two.** -/
theorem addOrderOf_eq_two_of_isObstructionClass_doubleHom
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of BG)}
    (hc : IsObstructionClass (Multiplicative doubleHom.ker) π
      (⟨FlatTorus 1, orientation 1⟩ : BordismB.ClosedOrientedManifold 1) (⇑doubleHom) c) :
    addOrderOf c = 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  addOrderOf_eq_prime (two_nsmul_eq_zero_of_isObstructionClass_doubleHom hc)
    (ne_zero_of_isObstructionClass_doubleHom hc)

end Obstruction

end Manifold.FlatTorus
