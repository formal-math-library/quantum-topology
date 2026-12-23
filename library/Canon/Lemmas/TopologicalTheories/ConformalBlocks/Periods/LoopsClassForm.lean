/-
Closed real one-forms of the classes of the first cohomology of a closed oriented surface.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.Covering.SublevelPotential
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.LoopsCup
import Canon.Lemmas.SingularCohomology.One
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Forms of classes

An integral cocycle of degree one is a transport along paths with values in the real numbers, and
its potentials, corrected by a partition of unity, are primitives of a closed real one-form, whose
periods differ from the cocycle by a coboundary.  So the period of a closed form on a class is the
integral of its product with the form of the class, and the forms of two classes integrate to
their cup product.

## Main definitions

* `FarTopology.ConformalBlocks.IsClassForm`: closed real forms of a class.

## Main results

* `FarTopology.ConformalBlocks.exists_isClassForm`: existence.
* `FarTopology.ConformalBlocks.IsClassForm.periodMap_eq`: the periods are the cup pairing.
* `FarTopology.ConformalBlocks.IsClassForm.integral_fieldWedge`: the integral against the form.
-/

open AlgebraicTopology BordismB Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

section Cocycle

variable {X : Type} [TopologicalSpace X]

/-- An integral cocycle of degree one as a transport along paths with real values. -/
theorem exists_transport_of_cocycle (α : singularCocyclesB ℤ X ℤ 1) :
    ∃ τ : PathTransport X (Multiplicative ℝ), ∀ {a b : X} (p : Path a b),
      (τ.toFun p).toAdd = (((α : singularCochain X ℤ 1) (SingularSimplex.ofPath p) : ℤ) : ℝ) := by
  have hα : (α : singularCochain X ℤ 1) ∈ SingularCochain.oneCocycles X ℤ :=
    (singularCocycles_one_eq ℤ X ℤ).le α.2
  refine ⟨⟨fun p => Multiplicative.ofAdd
    (((α : singularCochain X ℤ 1) (SingularSimplex.ofPath p) : ℤ) : ℝ), fun p p' => ?_,
      fun hp => ?_⟩, fun _ => rfl⟩
  · rw [SingularCochain.map_ofPath_trans hα, Int.cast_add, ofAdd_add]
  · rw [SingularCochain.map_ofPath_eq_of_homotopic hα hp]

/-- A singular one-simplex is the simplex of its edge. -/
theorem ofPath_vertexPath (σ : (TopCat.toSSet.obj (TopCat.of X)).obj
    (Opposite.op (SimplexCategory.mk 1))) :
    SingularSimplex.ofPath (SingularSimplex.vertexPath σ 0 1) = σ := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.toMap_ofPath]
  change SingularSimplex.toMap σ (stdSimplex.map ![0, 1]
    (stdSimplexHomeomorphUnitInterval.symm ⟨s.1 1, SingularSimplex.coord_one_mem s⟩)) = _
  have e : (![0, 1] : Fin 2 → Fin 2) = id := funext fun i => by fin_cases i <;> rfl
  rw [e, stdSimplex.map_id_apply]
  exact congrArg _ ((stdSimplexHomeomorphUnitInterval.symm_apply_eq).2 (Subtype.ext rfl))

end Cocycle

section Forms

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X]

/-- **A closed real form with the periods of a real transport**, up to the differences of the
values of a function at the ends. -/
theorem exists_closed_real_periods (τ : PathTransport X (Multiplicative ℝ)) :
    ∃ (η : CovectorField X) (h : IsClosedField η) (H : X → ℝ), (∀ x v, (η x v).im = 0) ∧
      ∀ {a b : X} (p : Path a b),
        (h.periods.toFun p).toAdd = (((τ.toFun p).toAdd - (H b - H a) : ℝ) : ℂ) := by
  classical
  have : LocallyPathConnectedSpace X :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) X
  choose N hN v hv using PathTransport.exists_isPotentialOn_of_semilocallySimplyConnected
    (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) X) τ
  set U : X → Set X := fun x => interior (N x)
  have hU : ∀ x, τ.IsPotentialOn (U x) (v x) := fun x => (hv x).mono interior_subset
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hN x)⟩
  have hcov : (univ : Set X) ⊆ ⋃ i : t, U i := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 2) isClosed_univ
    (fun i : t => U i) (fun _ => isOpen_interior) hcov
  set g : t → X → ℝ := fun i x => (v i x).toAdd
  set H : X → ℝ := fun x => ∑ j : t, ρ j x * g j x
  have hsum : ∀ x, ∑ j : t, ρ j x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hsub : ∀ (i j : t), ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, g i y - g j y = g i x - g j x := by
    intro i j x hx
    have hV : IsOpen (U i ∩ U j) := isOpen_interior.inter isOpen_interior
    obtain ⟨c, hc⟩ := PathTransport.IsPotentialOn.exists_const_mul
      ((hU j).mono (pathComponentIn_subset.trans inter_subset_right))
      ((hU i).mono (pathComponentIn_subset.trans inter_subset_left))
      (isPathConnected_pathComponentIn hx)
    filter_upwards [(hV.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hx)] with y hy
    simp only [g, hc y hy, hc x (mem_pathComponentIn_self hx), toAdd_mul]
    ring
  have hsmooth : ∀ i : t, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => g i x - H x) (U i) := by
    intro i
    have e : ∀ x, g i x - H x = ∑ j : t, ρ j x * (g i x - g j x) := fun x => by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, H]
    refine ContMDiffOn.congr (f := fun x => ∑ j : t, ρ j x * (g i x - g j x)) ?_ fun x _ => e x
    intro x hx
    refine (ContMDiffAt.sum fun j _ => ?_).contMDiffWithinAt
    by_cases hxj : x ∈ U j
    · refine ((ρ j).contMDiff.contMDiffAt.mul
        (contMDiffAt_const (c := g i x - g j x))).congr_of_eventuallyEq ?_
      filter_upwards [hsub i j x ⟨hx, hxj⟩] with y hy
      rw [Pi.mul_apply, hy]
    · have hz : x ∉ tsupport (ρ j) := fun h => hxj (hρ j h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hidx : ∀ x, ∃ i : t, x ∈ U i := fun x => mem_iUnion.1 (hcov (mem_univ x))
  choose ix hix using hidx
  set f : t → X → ℂ := fun i x => ((g i x - H x : ℝ) : ℂ)
  let η : CovectorField X := fun x => coordinateDifferential (f (ix x)) x
  have hfs : ∀ i : t, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f i) (U i) := fun i =>
    Complex.ofRealCLM.contMDiff.comp_contMDiffOn (hsmooth i)
  have hprim : ∀ i : t, IsPrimitiveOn η (U i) (f i) := fun i => by
    refine ⟨isOpen_interior, hfs i, fun x hx => ?_⟩
    have hd : ∀ j : t, x ∈ U j → MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (f j) x := fun j hj =>
      ((hfs j).contMDiffAt (isOpen_interior.mem_nhds hj)).mdifferentiableAt (by simp)
    have he : f (ix x) =ᶠ[𝓝 x] fun y => f i y + (f (ix x) x - f i x) := by
      filter_upwards [hsub (ix x) i x ⟨hix x, hx⟩] with y hy
      simp only [f]
      rw [← sub_eq_iff_eq_add']
      push_cast
      have hy' : (g (ix x) y : ℂ) - g i y = g (ix x) x - g i x := by exact_mod_cast hy
      linear_combination hy'
    change mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (f (ix x)) x = _
    rw [he.mfderiv_eq]
    exact ((hd i hx).hasMFDerivAt.add (hasMFDerivAt_const (I := 𝓡 2) _ x)).mfderiv.trans
      (add_zero _)
  have hclosed : IsClosedField η := fun x => ⟨U (ix x), f (ix x), hix x, hprim _⟩
  refine ⟨η, hclosed, H, fun x w => ?_, fun {a b} p => ?_⟩
  · change (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (f (ix x)) x w : ℂ).im = 0
    have e := mfderiv_comp_apply x (g := Complex.ofRealCLM) (f := fun y => g (ix x) y - H y)
      Complex.ofRealCLM.differentiableAt.mdifferentiableAt
      (((hsmooth (ix x)).contMDiffAt (isOpen_interior.mem_nhds (hix x))).mdifferentiableAt
        (by simp)) w
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at e
    exact (congrArg Complex.im e).trans (Complex.ofReal_im _)
  · let τ' : PathTransport X (Multiplicative ℂ) :=
      { toFun := fun {a b} q => Multiplicative.ofAdd (((τ.toFun q).toAdd - (H b - H a) : ℝ) : ℂ)
        map_trans := fun q q' => by
          rw [← ofAdd_add, τ.map_trans, toAdd_mul, ← Complex.ofReal_add]
          ring_nf
        map_homotopic := fun hq => by rw [τ.map_homotopic hq] }
    have key : hclosed.periods = τ' := hclosed.periods_eq fun x =>
      ⟨U (ix x), f (ix x), hix x, hprim _, fun c d q hq => by
        change Multiplicative.ofAdd _ = _
        rw [hU (ix x) q hq, toAdd_mul, toAdd_inv, ← ofAdd_neg, ← ofAdd_add]
        simp only [f, g]
        push_cast
        ring_nf⟩
    rw [key]
    rfl

end Forms

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A closed real form `η` is a form of the class `a`: its periods are those of a cocycle of `a`
up to a coboundary. -/
structure IsClassForm (a : singularCohomologyB ℤ S.carrier ℤ 1)
    (η : CovectorField S.carrier) : Prop where
  /-- The form is closed. -/
  closed : IsClosedField η
  /-- The form is real. -/
  real : ∀ x v, (η x v).im = 0
  /-- The periods are those of the class up to a coboundary. -/
  exists_cocycle : ∃ α : singularCocyclesB ℤ S.carrier ℤ 1, Submodule.Quotient.mk α = a ∧
    ((closed.periodCocycle : singularCochain S.carrier ℂ 1) -
      fun σ => (((α : singularCochain S.carrier ℤ 1) σ : ℤ) : ℂ)) ∈
        singularCoboundariesB ℤ S.carrier ℂ 1

/-- Every class has a form. -/
theorem exists_isClassForm (a : singularCohomologyB ℤ S.carrier ℤ 1) :
    ∃ η, IsClassForm a η := by
  obtain ⟨α, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨τ, hτ⟩ := exists_transport_of_cocycle α
  obtain ⟨η, h, H, hr, hp⟩ := exists_closed_real_periods τ
  refine ⟨η, h, hr, α, rfl, mem_singularCoboundaries_succ_iff.2
    ⟨fun σ => -(H (SingularSimplex.toMap σ (stdSimplex.vertex 0)) : ℂ), funext fun σ => ?_⟩⟩
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two]
  simp only [SingularSimplex.toMap_δ_vertex, Pi.sub_apply]
  change _ = (h.periods.toFun (SingularSimplex.vertexPath σ 0 1)).toAdd - _
  rw [hp, hτ, ofPath_vertexPath]
  simp [Fin.succAbove]
  ring

variable {a b : singularCohomologyB ℤ S.carrier ℤ 1} {η η' θ : CovectorField S.carrier}

/-- The forms of classes add. -/
theorem IsClassForm.add (h : IsClassForm a η) (h' : IsClassForm b η') :
    IsClassForm (a + b) (η + η') := by
  obtain ⟨α, rfl, hα⟩ := h.exists_cocycle
  obtain ⟨α', rfl, hα'⟩ := h'.exists_cocycle
  refine ⟨h.closed.add h'.closed, fun x v => ?_, α + α', rfl, ?_⟩
  · change (η x v + η' x v).im = 0
    rw [Complex.add_im, h.real, h'.real, add_zero]
  · refine (congrArg (· ∈ singularCoboundariesB ℤ S.carrier ℂ 1) (funext fun σ => ?_)).mpr
      (Submodule.add_mem _ hα hα')
    have e := h.closed.toAdd_periods_add h'.closed (SingularSimplex.vertexPath σ 0 1)
    change ((h.closed.add h'.closed).periods.toFun _).toAdd - _ =
      ((h.closed.periods.toFun (SingularSimplex.vertexPath σ 0 1)).toAdd - _) +
        ((h'.closed.periods.toFun (SingularSimplex.vertexPath σ 0 1)).toAdd - _)
    rw [e]
    push_cast [Submodule.coe_add, Pi.add_apply]
    ring

/-- A coboundary vanishes on cycles. -/
theorem linearCombination_eq_zero_of_mem_coboundaries {X : Type} [TopologicalSpace X] {A : Type}
    [AddCommGroup A] {n : ℕ} {φ : singularCochain X A (n + 1)}
    (hφ : φ ∈ singularCoboundariesB ℤ X A (n + 1)) {z : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z = 0) : Finsupp.linearCombination ℤ φ z = 0 := by
  obtain ⟨ψ, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hφ
  rw [linearCombination_singularCoboundary_eq, hz, map_zero]

/-- **The periods of the form of a class** are the cup pairing with the class. -/
theorem IsClassForm.periodMap_eq
    {β : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℤ β) (h : IsClassForm a η)
    (c : singularCohomologyB ℤ S.carrier ℤ 1) : h.closed.periodMap c = (β a c : ℂ) := by
  obtain ⟨α, rfl, hα⟩ := h.exists_cocycle
  obtain ⟨z, hz, hc⟩ := exists_isPoincareDual_cycleClass c
  have hk : β (Submodule.Quotient.mk α) c =
      Finsupp.linearCombination ℤ (α : singularCochain S.carrier ℤ 1) z := by
    refine (ClosedOrientedManifold.IsCupPairing.kronecker_poincareDualMap (q := 1) (p := 1) hβ
      (Submodule.Quotient.mk α) c).symm.trans ?_
    rw [(ClosedOrientedManifold.isPoincareDual_poincareDualMap c).eq hc,
      kronecker_mk_cycleClass_symm _ z hz]
  refine (h.closed.periodMap_apply hz hc).trans (Eq.trans ?_ (congrArg (Int.cast : ℤ → ℂ) hk).symm)
  have e : Finsupp.linearCombination ℤ
      (fun σ => (((α : singularCochain S.carrier ℤ 1) σ : ℤ) : ℂ)) z =
      ((Finsupp.linearCombination ℤ (α : singularCochain S.carrier ℤ 1) z : ℤ) : ℂ) := by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [← e, ← sub_eq_zero, ← linearCombination_sub_fun]
  exact linearCombination_eq_zero_of_mem_coboundaries hα hz

/-- **The integral against the form of a class**: for every closed form `θ` the integral of
`B(θ ∧ η)` is `B` of the period of `θ` on the class, and one. -/
theorem IsClassForm.integral_fieldWedge (h : IsClassForm a η) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (hθ : IsClosedField θ) :
    Manifold.integral (𝓡 2) S.orientation (fieldWedge B θ η) = B (hθ.periodMap a) 1 := by
  obtain ⟨α, rfl, hα⟩ := h.exists_cocycle
  obtain ⟨μ⟩ := FundamentalCycle.nonempty S
  have hμ := μ.isFundamentalCycle
  rw [integral_fieldWedge_eq_linearCombination B hθ h.closed hμ]
  set A : singularCochain S.carrier ℂ 1 :=
    fun σ => (((α : singularCochain S.carrier ℤ 1) σ : ℤ) : ℂ)
  obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ_iff.1 hα
  have h1 : Finsupp.linearCombination ℤ (cochainCup (additivePairing B) 1 1
      (hθ.periodCocycle : singularCochain S.carrier ℂ 1)
      ((h.closed.periodCocycle : singularCochain S.carrier ℂ 1) - A)) μ.chain = 0 := by
    have e := singularCoboundary_cochainCupAux (R := ℤ) (additivePairing B) 1 0
      (hθ.periodCocycle : singularCochain S.carrier ℂ 1) χ
    rw [mem_singularCocycles.1 hθ.periodCocycle.2, map_zero, LinearMap.zero_apply, zero_add,
      hχ, pow_one, neg_smul, one_smul] at e
    refine linearCombination_eq_zero_of_mem_coboundaries ?_
      (Manifold.IsFundamentalCycle.boundary_eq_zero hμ)
    rw [cochainCup_eq_cochainCupAux, ← neg_mem_iff]
    exact mem_singularCoboundaries_succ_iff.2 ⟨_, e⟩
  rw [map_sub, linearCombination_sub_fun, sub_eq_zero] at h1
  rw [h1, hθ.periodMap_apply
    (ClosedOrientedManifold.singularChainBoundary_capChain_cocycle (q := 1) α hμ)
    ((ClosedOrientedManifold.isPoincareDual_mk_iff α hμ).2 rfl), linearCombination_capChain]
  change _ = (B.flip 1) _
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [map_zsmul, map_zsmul]
  refine congrArg _ ?_
  simp only [cochainCup_apply, additivePairing_apply, A, ContinuousLinearMap.flip_apply]
  have e1 : ∀ (u : ℂ) (n : ℤ), B u (n : ℂ) = n • B u 1 := fun u n => by
    rw [show (n : ℂ) = n • (1 : ℂ) by simp, map_zsmul]
  exact e1 _ _

end FarTopology.ConformalBlocks

end
