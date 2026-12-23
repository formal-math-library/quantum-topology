/-
Relative two-classes detected by the integral two-cycles of the space.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Relative classes of degree two detected by integral cycles

Let the inclusion of a subspace `M` of `W` be an isomorphism on first homology, a free group.
Then a cocycle of degree two of `(W, M)`, with any coefficients, that vanishes on the integral
two-cycles of `W` is a relative coboundary: it is a coboundary as the first homology is free, and
a primitive restricts to a cocycle of `M`, which comes from one of `W` up to a coboundary.

## Main results

* `AlgebraicTopology.intCycleClass`: the class of an integral cycle, as a linear map.
* `AlgebraicTopology.exists_singularCoboundary_eq_of_forall_intCycle`: a cochain killing the
  cycles is a coboundary when the homology one degree lower is free.
* `AlgebraicTopology.mem_relativeCoboundaries_of_forall_intCycle`: the relative statement.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {k : ℕ}

/-- The boundary of a chain carried by the empty set is zero: a relative cycle of `(X, ∅)` is a
cycle. -/
theorem singularChainBoundary_eq_zero_of_mem_relativeCycles_empty
    (z : relativeCycles X (∅ : Set X) k) : singularChainBoundary X k (z : singularChain X k) = 0 :=
  eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set X))) z.2 z.2

/-- The class of an integral cycle, as a linear map. -/
def intCycleClass (X : Type) [TopologicalSpace X] (k : ℕ) :
    relativeCycles X (∅ : Set X) k →ₗ[ℤ] (singularChainComplexB ℤ X).homology k where
  toFun z := cycleClass ℤ (singularChainComplexB ℤ X) k
    ((singularChainLinearEquivFinsupp ℤ X k).symm (z : singularChain X k))
  map_add' z z' := by
    rw [Submodule.coe_add, map_add, cycleClass_add ℤ k _ _
      (isCycle_singularChainLinearEquivFinsupp_symm _
        (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty z))
      (isCycle_singularChainLinearEquivFinsupp_symm _
        (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty z'))]
  map_smul' c z := by
    have h := cycleClass_smul ℤ k c _ (isCycle_singularChainLinearEquivFinsupp_symm _
      (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty z))
    rw [RingHom.id_apply, Submodule.coe_smul]
    exact (congrArg (cycleClass ℤ _ k)
      ((singularChainLinearEquivFinsupp ℤ X k).symm.map_smul c _)).trans h

/-- The class of an integral cycle is the class of its chain. -/
theorem intCycleClass_apply (z : relativeCycles X (∅ : Set X) k) :
    intCycleClass X k z = cycleClass ℤ (singularChainComplexB ℤ X) k
      ((singularChainLinearEquivFinsupp ℤ X k).symm (z : singularChain X k)) :=
  rfl

/-- Every homology class is the class of an integral cycle. -/
theorem intCycleClass_surjective : Function.Surjective (intCycleClass X k) := by
  intro y
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ k y
  refine ⟨⟨singularChainLinearEquivFinsupp ℤ X k x, ?_⟩, ?_⟩
  · rw [mem_relativeCycles, singularChainBoundary_eq_zero_of_isCycle x hx]
    exact Submodule.zero_mem _
  · rw [intCycleClass_apply, LinearEquiv.symm_apply_apply]

/-- The class of an integral cycle vanishes exactly for a boundary. -/
theorem intCycleClass_eq_zero_iff (z : relativeCycles X (∅ : Set X) k) :
    intCycleClass X k z = 0 ↔
      ∃ w, singularChainBoundary X (k + 1) w = (z : singularChain X k) := by
  have h := cycleClass_symm_eq_iff (z : singularChain X k) 0
    (singularChainBoundary_eq_zero_of_mem_relativeCycles_empty z) (map_zero _)
  rw [map_zero, cycleClass_zero, sub_zero] at h
  exact h

/-- A chain without boundary is a relative cycle of `(X, ∅)`. -/
theorem mem_relativeCycles_empty {z : singularChain X k} (hz : singularChainBoundary X k z = 0) :
    z ∈ relativeCycles X (∅ : Set X) k := by
  rw [mem_relativeCycles, hz]
  exact Submodule.zero_mem _

variable {A : Type} [AddCommGroup A] {R : Type} [CommRing R] [Module R A]

/-- **A cochain that kills the cycles is a coboundary when the homology one degree lower is
free.** -/
theorem exists_singularCoboundary_eq_of_forall_intCycle {m : ℕ}
    [Module.Free ℤ ((singularChainComplexB ℤ X).homology m)] {φ : singularCochain X A (m + 1)}
    (h : ∀ z, singularChainBoundary X (m + 1) z = 0 → Finsupp.linearCombination ℤ φ z = 0) :
    ∃ η : singularCochain X A m, singularCoboundary R X A m η = φ := by
  classical
  let d := singularChainBoundary X (m + 1)
  -- the value of the cochain as a function of the boundary
  let ψ : LinearMap.range d →ₗ[ℤ] A :=
    (LinearMap.ker d).liftQ (Finsupp.linearCombination ℤ φ) (fun z hz => h z hz) ∘ₗ
      d.quotKerEquivRange.symm.toLinearMap
  have hψ : ∀ w, ψ ⟨d w, LinearMap.mem_range_self d w⟩ = Finsupp.linearCombination ℤ φ w := by
    intro w
    show (LinearMap.ker d).liftQ (Finsupp.linearCombination ℤ φ) (fun z hz => h z hz)
      (d.quotKerEquivRange.symm _) = _
    rw [LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply]
    rfl
  -- a projection of the chains to the cycles
  have hker : LinearMap.ker (singularChainBoundary X m) = relativeCycles X (∅ : Set X) m := by
    ext z
    refine ⟨fun hz => mem_relativeCycles_empty hz, fun hz => ?_⟩
    exact singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ⟨z, hz⟩
  obtain ⟨r, hr⟩ := (singularChainBoundary X m).exists_comp_subtype_eq_of_free
    (LinearEquiv.ofEq _ _ hker).toLinearMap
  have hr' : ∀ z : relativeCycles X (∅ : Set X) m, r (z : singularChain X m) = z := fun z =>
    LinearMap.congr_fun hr ⟨z, hker.symm ▸ z.2⟩
  -- a section of the class
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (intCycleClass X m) LinearMap.id
    intCycleClass_surjective
  have hmem : ∀ c, ((r c - s (intCycleClass X m (r c)) : relativeCycles X (∅ : Set X) m) :
      singularChain X m) ∈ LinearMap.range d := fun c => by
    obtain ⟨w, hw⟩ := (intCycleClass_eq_zero_iff (r c - s (intCycleClass X m (r c)))).1 (by
      rw [map_sub, ← LinearMap.comp_apply (f := intCycleClass X m) (g := s), hs,
        LinearMap.id_apply, sub_self])
    exact ⟨w, hw⟩
  let π : singularChain X m →ₗ[ℤ] LinearMap.range d :=
    LinearMap.codRestrict _
      ((relativeCycles X (∅ : Set X) m).subtype ∘ₗ
        (r - s ∘ₗ intCycleClass X m ∘ₗ r)) hmem
  refine ⟨cochainOfLinearMap (ψ ∘ₗ π), funext fun τ => ?_⟩
  rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply]
  have h0 : π (d (Finsupp.single τ 1)) = ⟨d (Finsupp.single τ 1), LinearMap.mem_range_self d _⟩ := by
    refine Subtype.ext ?_
    have hb : intCycleClass X m (r (d (Finsupp.single τ 1))) = 0 := by
      rw [hr' ⟨d (Finsupp.single τ 1), singularChainBoundary_mem_relativeCycles _ _ _⟩]
      exact (intCycleClass_eq_zero_iff _).2 ⟨_, rfl⟩
    show ((r (d (Finsupp.single τ 1)) -
      s (intCycleClass X m (r (d (Finsupp.single τ 1)))) : relativeCycles X (∅ : Set X) m) :
        singularChain X m) = d (Finsupp.single τ 1)
    rw [hb, map_zero, sub_zero,
      hr' ⟨d (Finsupp.single τ 1), singularChainBoundary_mem_relativeCycles _ _ _⟩]
  rw [h0, hψ, Finsupp.linearCombination_single, one_smul]

/-- **Relative classes of degree two are detected by integral cycles**, when the subspace gives
the whole first homology and that is free. -/
theorem mem_relativeCoboundaries_of_forall_intCycle {M : Type} [TopologicalSpace M] (i : C(M, X))
    (hi : Topology.IsEmbedding i)
    (hbij : Function.Bijective
      (HomologicalComplex.homologyMap (singularChainMap ℤ i) 1).hom)
    [Module.Free ℤ ((singularChainComplexB ℤ X).homology 1)] {φ : singularCochain X A 2}
    (hφ : φ ∈ relativeCocycles R X A (Set.range i) 2)
    (h : ∀ z, singularChainBoundary X 2 z = 0 → Finsupp.linearCombination ℤ φ z = 0) :
    φ ∈ relativeCoboundaries R X A (Set.range i) 2 := by
  classical
  obtain ⟨η, hη⟩ := exists_singularCoboundary_eq_of_forall_intCycle (R := R) (m := 1) h
  set ζ := singularCochainMap R A 1 i η
  have hζ : singularCoboundary R M A 1 ζ = 0 := by
    rw [← singularCochainMap_singularCoboundary, hη]
    funext σ
    rw [singularCochainMap_apply]
    exact mem_relativeCochains_iff_forall.1 hφ.1 _ fun t =>
      ⟨SingularSimplex.toMap σ t, (toMap_toSSet_map i σ t).symm⟩
  -- the functional of the restricted primitive, carried to the space
  have hcl : ∀ z : relativeCycles M (∅ : Set M) 1, intCycleClass M 1 z = 0 →
      Finsupp.linearCombination ℤ ζ (z : singularChain M 1) = 0 := fun z hz => by
    obtain ⟨w, hw⟩ := (intCycleClass_eq_zero_iff z).1 hz
    rw [← hw, ← linearCombination_singularCoboundary_eq (R := R), hζ]
    simp
  let fM : (singularChainComplexB ℤ M).homology 1 →ₗ[ℤ] A :=
    (LinearMap.ker (intCycleClass M 1)).liftQ
        (Finsupp.linearCombination ℤ ζ ∘ₗ (relativeCycles M (∅ : Set M) 1).subtype)
        (fun z hz => hcl z hz) ∘ₗ
      ((intCycleClass M 1).quotKerEquivOfSurjective intCycleClass_surjective).symm.toLinearMap
  have hfM : ∀ z, fM (intCycleClass M 1 z) =
      Finsupp.linearCombination ℤ ζ (z : singularChain M 1) := by
    intro z
    have e : ((intCycleClass M 1).quotKerEquivOfSurjective intCycleClass_surjective).symm
        (intCycleClass M 1 z) = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    show (LinearMap.ker (intCycleClass M 1)).liftQ
      (Finsupp.linearCombination ℤ ζ ∘ₗ (relativeCycles M (∅ : Set M) 1).subtype)
      (fun z hz => hcl z hz) _ = _
    rw [LinearEquiv.coe_coe, e]
    rfl
  let e := LinearEquiv.ofBijective _ hbij
  obtain ⟨η', hη'c, hη'e⟩ := exists_mem_relativeCocycles_eq_int (S := (∅ : Set X))
    ((fM ∘ₗ e.symm.toLinearMap) ∘ₗ intCycleClass X 1)
    (fun z hz => by
      rw [LinearMap.comp_apply, (intCycleClass_eq_zero_iff z).2 ⟨0, by
        rw [map_zero, eq_zero_of_mem_singularChainsIn_of_disjoint
          (disjoint_bot_left (a := (∅ : Set X))) hz hz]⟩, map_zero])
    (fun w z hz => by
      rw [LinearMap.comp_apply, (intCycleClass_eq_zero_iff z).2 ⟨w, hz.symm⟩, map_zero])
  have hη'0 : singularCoboundary R X A 1 η' = 0 := funext fun τ => by
    rw [singularCoboundary_apply_eq_linearCombination (R := R),
      ← singularCoboundary_apply_eq_linearCombination (R := ℤ)]
    exact congrFun hη'c.2 τ
  -- the restriction of the corrected primitive is exact
  set θ := singularCochainMap R A 1 i (η - η')
  have hθ0 : singularCoboundary R M A 1 θ = 0 := by
    simp only [θ]
    rw [map_sub, map_sub, hζ, ← singularCochainMap_singularCoboundary, hη'0, map_zero, sub_zero]
  have hθ : ∀ (x : M) (γ : Path x x), θ (ofPath γ) = 0 := by
    intro x γ
    have hz : singularChainBoundary M 1 (Finsupp.single (ofPath γ) 1) = 0 := by
      simp [singularChainBoundary, Fin.sum_univ_two, δ_zero_ofPath, δ_one_ofPath]
    let z : relativeCycles M (∅ : Set M) 1 := ⟨_, mem_relativeCycles_empty hz⟩
    let z' : relativeCycles X (∅ : Set X) 1 := ⟨singularChainPush 1 i (z : singularChain M 1),
      mem_relativeCycles_empty (by
        rw [singularChainBoundary_singularChainPush]
        exact (congrArg _ hz).trans (map_zero _))⟩
    have h2 : intCycleClass X 1 z' = e (intCycleClass M 1 z) :=
      (homologyMap_cycleClass_symm i (z : singularChain M 1) hz).symm
    have h1 := hη'e z'
    rw [LinearMap.comp_apply, h2, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, hfM] at h1
    have hsingle : ∀ ξ : singularCochain M A 1,
        ξ (ofPath γ) = Finsupp.linearCombination ℤ ξ (z : singularChain M 1) := fun ξ => by
      simp [z]
    rw [hsingle θ]
    show Finsupp.linearCombination ℤ (singularCochainMap R A 1 i (η - η')) _ = 0
    rw [map_sub, sub_eq_add_neg, linearCombination_add_cochain]
    have h3 : Finsupp.linearCombination ℤ (singularCochainMap R A 1 i η')
        (z : singularChain M 1) = Finsupp.linearCombination ℤ ζ (z : singularChain M 1) := by
      rw [← h1, linearCombination_singularChainPush]
      rfl
    have h4 : ∀ ξ : singularCochain M A 1, Finsupp.linearCombination ℤ (-ξ)
        (z : singularChain M 1) = -Finsupp.linearCombination ℤ ξ (z : singularChain M 1) :=
      fun ξ => by simp [z]
    rw [h4, h3, add_neg_cancel]
  have hcocycle : θ ∈ SingularCochain.oneCocycles M A :=
    (SingularCochain.mem_oneCocyclesSubmodule R).1
      ((singularCocycles_one_eq R M A).le (mem_singularCocycles_iff.2 hθ0))
  obtain ⟨g, hg⟩ := mem_singularCoboundaries_succ_iff.1 ((singularCoboundaries_one_eq R M A).ge
    ((SingularCochain.mem_oneCoboundariesSubmodule R).2
      (SingularCochain.mem_oneCoboundaries_of_forall_ofPath_eq_zero ⟨θ, hcocycle⟩ hθ)))
  refine mem_relativeCoboundaries_succ_iff.2
    ⟨η - η' - singularCoboundary R X A 0 (singularCochainExtend R A 0 i g), ?_, ?_⟩
  · refine mem_relativeCochains_range_of_singularCochainMap_eq_zero hi ?_
    rw [map_sub (singularCochainMap R A 1 i) (η - η') (singularCoboundary R X A 0 _),
      singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend 0 i hi.injective, hg, sub_self]
  · rw [map_sub, map_sub, hη, hη'0, singularCoboundary_sq_apply, sub_zero, sub_zero]

end AlgebraicTopology
