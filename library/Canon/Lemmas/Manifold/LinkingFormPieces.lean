/-
The linking form of a closed manifold split into open and closed pieces.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.AlgebraicTopology.CapCycle
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Canon.Manifold.LinkingForm

/-!
# The linking form of a disjoint union

Let a closed oriented manifold be the union of finitely many disjoint open subsets.  The sum of
the images of fundamental cycles of the pieces is a fundamental cycle, so linking values on the
pieces add up to a linking value on the manifold.  In degree one, every class is a sum of classes
of the connected components, which are open when the manifold is locally connected.

## Main results

* `Manifold.IsFundamentalCycle.sum_push_opens`: fundamental cycles of the pieces add up.
* `Manifold.isLinkingValue_sum_opens`: linking values of the pieces add up.
* `AlgebraicTopology.exists_eq_sum_map_connectedComponents`: a class of the first homology is a
  sum of classes of the connected components.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {o : Orientation I M} {ι : Type*} [Fintype ι] (U : ι → Opens M)
  (hd : Pairwise fun i j => Disjoint (U i : Set M) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)

include hd hc in
/-- The sum of the images of fundamental cycles of finitely many disjoint open subsets that
cover a manifold without boundary is a fundamental cycle of the manifold. -/
theorem IsFundamentalCycle.sum_push_opens {n : ℕ} (hn : Module.finrank ℝ E = n)
    {z : ∀ i, singularChain (U i) n}
    (hz : ∀ i, IsFundamentalCycle (o.restrictOpens (U i)) (z i)) :
    IsFundamentalCycle o
      (∑ i, singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ (z i)) := by
  classical
  have hemptyU : ∀ i, I.boundary (U i) = ∅ := fun i =>
    ModelWithCorners.Boundaryless.boundary_eq_empty
  refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x hx => ?_⟩
  · rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn _ _
      (fun y (hy : y ∈ I.boundary (U i)) => absurd hy (by rw [hemptyU]; exact id))
      (isFundamentalCycle_iff.1 (hz i)).2.1
  · obtain ⟨i, hi⟩ := hc x
    have hpush := IsLocalCycleAt.push (o := o.restrictOpens (U i)) (o' := o) hn
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U i, M))
        (x := (⟨x, hi⟩ : U i))
      BoundarylessManifold.isInteriorPoint hx
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (o.restrictOpens_preserves (U i) ⟨x, hi⟩)
      (fun y h => Subtype.ext h)
      ((isFundamentalCycle_iff.1 (hz i)).2.2 _ BoundarylessManifold.isInteriorPoint)
    refine hpush.of_homologousRel ⟨0, ∑ j ∈ Finset.univ.erase i,
      singularChainPush n (⟨Subtype.val, continuous_subtype_val⟩ : C(U j, M)) (z j),
      Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall _
        (⟨Subtype.val, continuous_subtype_val⟩ : C(U j, M))
        (T := {x}ᶜ) (fun (y : U j) (hy : (y : M) = x) => Set.disjoint_left.1 (hd
            (Finset.ne_of_mem_erase hj))
          y.2 (hy ▸ hi)) (z j), ?_⟩
    rw [map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel

include hd hc in
/-- Linking values on finitely many disjoint open subsets that cover a closed manifold add up
to a linking value on the manifold. -/
theorem isLinkingValue_sum_opens [CompactSpace M] {k : ℕ}
    (hn : Module.finrank ℝ E = k + (k + 1))
    {y z : ∀ i, ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))} {q : ι → AddCircle (1 : ℚ)}
    (h : ∀ i, IsLinkingValue (o.restrictOpens (U i)) (y i) (z i) (q i)) :
    IsLinkingValue o
      (∑ i, ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom (y i) :
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)))
      (∑ i, ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom (z i) :
          ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)))
      (∑ i, q i) := by
  classical
  choose _ _ _ hy hz μ α α' γ γ' c c' hμ hγ hγ' hcap hcy hcap' hcz hq using h
  obtain rfl : y = fun i => _ := funext fun i => (hcy i).symm
  obtain rfl : z = fun i => _ := funext fun i => (hcz i).symm
  obtain rfl : q = fun i => _ := funext hq
  set f : ∀ i, C(U i, M) := fun i => ⟨Subtype.val, continuous_subtype_val⟩ with hf
  have hemb : ∀ i, Topology.IsEmbedding (f i) := fun i => Topology.IsEmbedding.subtypeVal
  have hclopen : ∀ i, IsClopen (Set.range (f i)) := fun i => by
    rw [show Set.range (f i) = (U i : Set M) from Subtype.range_val]
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun x hx => ?_), (U i).2⟩
    obtain ⟨j, hj⟩ := hc x
    exact ⟨U j, Set.subset_compl_iff_disjoint_right.2 (hd fun h => hx (h ▸ hj)), (U j).2, hj⟩
  -- the restriction of a sum of extensions
  have hres : ∀ (A : Type) [AddCommGroup A] [Module ℤ A] (n : ℕ)
      (θ : ∀ i, singularCochain (U i) A n) (j : ι),
      singularCochainMap ℤ A n (f j) (∑ i, singularCochainExtend ℤ A n (f i) (θ i)) = θ j := by
    intro A _ _ n θ j
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_)
      (fun h => absurd (Finset.mem_univ j) h)]
    · exact singularCochainMap_singularCochainExtend (R := ℤ) n (f j) (hemb j).injective _
    refine funext fun σ => singularCochainExtend_apply_of_not_exists (R := ℤ) n (f i) _ _
      fun ⟨τ, hτ⟩ => ?_
    obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    have h := congrArg (fun ρ => SingularSimplex.toMap ρ s₀) hτ
    simp only [toMap_toSSet_map] at h
    exact Set.disjoint_left.1 (hd hij) (SingularSimplex.toMap τ s₀).2
      ((congrArg (fun p : M => p ∈ U j) h).mpr (SingularSimplex.toMap σ s₀).2)
  have hpush : ∀ (A : Type) [AddCommGroup A] [Module ℤ A] (n : ℕ) (θ : singularCochain M A n)
      (w : ∀ i, singularChain (U i) n),
      Finsupp.linearCombination ℤ θ (∑ i, singularChainPush n (f i) (w i)) =
        ∑ i, Finsupp.linearCombination ℤ (singularCochainMap ℤ A n (f i) θ) (w i) := by
    intro A _ _ n θ w
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularChainPush, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
    rfl
  -- a rational primitive of the sum
  have hcast : ∀ (β : ∀ i, singularCochain (U i) ℤ (k + 1)) (δ : ∀ i, singularCochain (U i) ℚ k),
      (∀ i σ, singularCoboundary ℤ (U i) ℚ k (δ i) σ = (β i σ : ℚ)) →
      ∀ σ, singularCoboundary ℤ M ℚ k (∑ i, singularCochainExtend ℤ ℚ k (f i) (δ i)) σ =
        (((∑ i, singularCochainExtend ℤ ℤ (k + 1) (f i) (β i)) σ : ℤ) : ℚ) := by
    intro β δ hδ σ
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← singularCochainExtend_singularCoboundary k (f i) (hemb i) (hclopen i)]
    by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom (f i))).app (op ⦋k + 1⦌) τ = σ
    · obtain ⟨τ, rfl⟩ := h
      rw [singularCochainExtend_apply_map _ _ (hemb i).injective,
        singularCochainExtend_apply_map _ _ (hemb i).injective, hδ]
    · rw [singularCochainExtend_apply_of_not_exists _ _ _ σ h,
        singularCochainExtend_apply_of_not_exists _ _ _ σ h, Int.cast_zero]
  let C : ∀ i, (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))).cycles k →ₗ[ℤ]
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).cycles k := fun i =>
    (HomologicalComplex.cyclesMap (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f i))) k).hom
  have hcapSum : ∀ (β : ∀ i, singularCochain (U i) ℤ (k + 1))
      (d : ∀ i, (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))).cycles k),
      (∀ i (φ : singularCochain (U i) ℤ k),
        singularChainEval ℤ k φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))).iCycles k).hom (d i)) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ (β i)) (μ i)) →
      ∀ φ : singularCochain M ℤ k,
        singularChainEval ℤ k φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom (∑ i, C i (d i))) =
          Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k (k + 1) φ
            (∑ i, singularCochainExtend ℤ ℤ (k + 1) (f i) (β i)))
              (∑ i, singularChainPush (k + (k + 1)) (f i) (μ i)) := by
    intro β d hdd φ
    rw [map_sum, map_sum, hpush]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h5 : ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).iCycles k).hom (C i (d i)) =
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f i))).f k).hom
            (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
              (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))).iCycles k).hom (d i)) :=
      congrArg (fun F => F.hom (d i)) (HomologicalComplex.cyclesMap_i
        (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f i))) k)
    rw [h5, ← singularChainEval_singularCochainMap, hdd]
    congr 2
    funext s
    rw [← hres ℤ (k + 1) β i]
    exact cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom (f i))) (LinearMap.mul ℤ ℤ) k
      (k + 1) φ _ s
  have hmapπ : ∀ (d : ∀ i, (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))).cycles k),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)).homologyπ k).hom (∑ i, C i (d i)) =
      ∑ i, ((((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f i))).hom
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (U i))).homologyπ k).hom (d i))) := by
    intro d
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg (fun F => F.hom (d i))
      (HomologicalComplex.homologyπ_naturality (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f i))) k)).symm
  refine ⟨inferInstance, inferInstance, inferInstance,
    sum_mem fun i _ => AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) (hy i),
    sum_mem fun i _ => AddMonoidHom.isOfFinAddOrder (LinearMap.toAddMonoidHom _) (hz i),
    ∑ i, singularChainPush (k + (k + 1)) (f i) (μ i),
    ∑ i, singularCochainExtend ℤ ℤ (k + 1) (f i) (α i),
    ∑ i, singularCochainExtend ℤ ℤ (k + 1) (f i) (α' i),
    ∑ i, singularCochainExtend ℤ ℚ k (f i) (γ i),
    ∑ i, singularCochainExtend ℤ ℚ k (f i) (γ' i),
    ∑ i, C i (c i), ∑ i, C i (c' i), IsFundamentalCycle.sum_push_opens U hd hc hn hμ,
    hcast α γ hγ, hcast α' γ' hγ', hcapSum α c hcap, hmapπ c, hcapSum α' c' hcap', hmapπ c', ?_⟩
  rw [hpush]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine congrArg (fun θ => Finsupp.linearCombination ℤ θ (μ i)) ?_
  funext s
  have h1 : singularCochainMap ℤ (AddCircle (1 : ℚ)) k (f i)
      (fun σ => (((∑ j, singularCochainExtend ℤ ℚ k (f j) (γ j)) σ : ℚ) : AddCircle (1 : ℚ))) =
      fun σ => ((γ i σ : ℚ) : AddCircle (1 : ℚ)) := funext fun σ =>
    congrArg (fun r : ℚ => (r : AddCircle (1 : ℚ))) (congrFun (hres ℚ k γ i) σ)
  rw [← h1, ← hres ℤ (k + 1) α' i]
  exact cochainCup_naturality (TopCat.toSSet.map (TopCat.ofHom (f i)))
    (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip k (k + 1)
    (fun σ => (((∑ j, singularCochainExtend ℤ ℚ k (f j) (γ j)) σ : ℚ) : AddCircle (1 : ℚ)))
    (∑ j, singularCochainExtend ℤ ℤ (k + 1) (f j) (α' j)) s

end Manifold

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- The open connected component with a given name. -/
abbrev componentOpens (a : ConnectedComponents X) : Opens X :=
  ⟨ConnectedComponents.mk ⁻¹' {a}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent⟩

/-- The finitely supported chain of a cycle of the singular chain complex has boundary zero. -/
theorem singularChainBoundary_iCycles {Y : Type} [TopologicalSpace Y]
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).cycles 1) :
    singularChainBoundary Y 1 (singularChainLinearEquivFinsupp ℤ Y 1
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).iCycles 1).hom c)) = 0 := by
  refine (LinearMap.congr_fun
    (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := Y) 0) _).trans ?_
  refine (congrArg (singularChainLinearEquivFinsupp ℤ Y 0) (congrArg (fun F => F.hom c)
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).iCycles_d 1 0))).trans ?_
  exact map_zero _

/-- The push-forward of finitely supported chains is the chain map, read on finite chains. -/
theorem singularChainPush_linearEquivFinsupp {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (x : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)).X 1) :
    singularChainPush 1 g (singularChainLinearEquivFinsupp ℤ Y 1 x) =
      singularChainLinearEquivFinsupp ℤ Z 1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom g)).f 1).hom x) := by
  have h := lmapDomain_comp_singularChainLinearEquivFinsupp g 1
  exact LinearMap.congr_fun h x

/-- The class of the sum of the images of cycles of pieces, if their chains add up to that of a
cycle. -/
theorem sum_map_homologyπ_eq {ι : Type*} [Fintype ι] {Y : ι → Type} [∀ a, TopologicalSpace (Y a)]
    (f : ∀ a, C(Y a, X))
    (d : ∀ a, (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Y a))).cycles 1)
    (c : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).cycles 1)
    (h : ∑ a, singularChainPush 1 (f a) (singularChainLinearEquivFinsupp ℤ (Y a) 1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Y a))).iCycles 1).hom (d a))) =
      singularChainLinearEquivFinsupp ℤ X 1 (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom c)) :
    ∑ a, ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f a))).hom
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Y a))).homologyπ 1).hom (d a))) =
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1).hom c := by
  have hchain : ∑ a, (HomologicalComplex.cyclesMap
      (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f a))) 1).hom (d a) = c := by
    refine (ModuleCat.mono_iff_injective ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1)).1 inferInstance
      ((singularChainLinearEquivFinsupp ℤ X 1).injective (Eq.trans ?_ h))
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [singularChainPush_linearEquivFinsupp]
    refine congrArg (singularChainLinearEquivFinsupp ℤ X 1) ?_
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.cyclesMap_i,
      ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [← hchain, map_sum]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun F => F.hom (d a))
    (HomologicalComplex.homologyπ_naturality (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (f a))) 1)

/-- In a locally connected space with finitely many components, a class of the first homology is
a sum of classes of the components. -/
theorem exists_eq_sum_map_connectedComponents [Fintype (ConnectedComponents X)]
    (y : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) :
    ∃ w : ∀ a : ConnectedComponents X, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (componentOpens a))),
      ∑ a, ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).hom (w a) :
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))) = y := by
  classical
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).homologyπ 1)).1 inferInstance y
  obtain ⟨w, hw, -, hsum, hb⟩ := exists_connectedComponents_decomposition
    (singularChainLinearEquivFinsupp ℤ X 1
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)).iCycles 1).hom c))
  rw [finsum_eq_sum_of_fintype] at hsum
  let f : ∀ a, C(componentOpens a, X) := fun a => ⟨Subtype.val, continuous_subtype_val⟩
  have hsplit : ∀ a, ∃ d : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (componentOpens a))).cycles 1,
      singularChainPush 1 (f a) (singularChainLinearEquivFinsupp ℤ _ 1
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (componentOpens a))).iCycles 1).hom d)) =
        w a := by
    intro a
    have hrange : Set.range (f a) = ConnectedComponents.mk ⁻¹' {a} := Subtype.range_val
    obtain ⟨d, hd⟩ := exists_singularChainPush_eq_of_isEmbedding
      (f := f a) Topology.IsEmbedding.subtypeVal (hrange.symm ▸ hw a)
    have hd0 : singularChainBoundary (componentOpens a) 1 d = 0 := by
      refine singularChainPush_injective _ (f := f a) Subtype.val_injective ?_
      rw [map_zero, ← singularChainBoundary_singularChainPush, hd]
      exact hb (singularChainBoundary_iCycles c) a
    obtain ⟨z, hz⟩ := exists_cycles_eq_of_singularChainBoundary_eq_zero (n := 0) d hd0
    exact ⟨z, by rw [hz, LinearEquiv.apply_symm_apply, hd]⟩
  choose d hd using hsplit
  exact ⟨_, sum_map_homologyπ_eq f d c ((Finset.sum_congr rfl fun a _ => hd a).trans hsum)⟩

end AlgebraicTopology

end
