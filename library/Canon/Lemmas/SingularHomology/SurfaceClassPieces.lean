/-
A closed surface that carries a homology class, cut into open and closed pieces.
-/
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Lemmas.SingularHomology.ChainFunctional

/-!
# The class of a disconnected surface is the sum of the classes of its pieces

Let the closed surface `S` in the space `X` carry the class `α` of `H₂(X; ℤ)`
(`AlgebraicTopology.IsSurfaceClass`), and let `S` be the union of finitely many pairwise disjoint
open subsets `C j`, for instance its connected components.  A triangle of the triangulation is
connected, so it lies in one piece; the triangles of a piece triangulate the piece, and their
signed sum is a cycle of the piece, because a singular simplex of `X` that meets the piece lies
in it or is not a simplex of the piece at all.  So every piece carries a class of its own second
homology group, and `α` is the sum of the images of these classes.

## Main results

* `AlgebraicTopology.exists_linearMap_simplexChain_lift`: an embedding `ι` of `Y` into `X` has a
  linear left inverse on singular chains, which forgets the simplices outside the image of `ι`.
* `AlgebraicTopology.IsSurfaceClass.exists_sum_of_partition`: the class carried by `S` is the sum
  of the images of classes carried by the pieces.
-/

universe u

open CategoryTheory Set

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-- **Lifting chains through an embedding.**  For an embedding `ι` of `Y` into `X` there is a
linear map from the singular `n`-chains of `X` to those of `Y` which sends the chain of a
simplex `ι ∘ τ` to the chain of `τ`, and the chain of a simplex that does not lie in the image
of `ι` to zero. -/
theorem exists_linearMap_simplexChain_lift (ι : C(Y, X)) (hι : Topology.IsEmbedding ι) (n : ℕ) :
    ∃ ρ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →ₗ[ℤ]
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X n,
      (∀ τ : C(stdSimplex ℝ (Fin (n + 1)), Y), ρ (simplexChain (ι.comp τ)) = simplexChain τ) ∧
        ∀ τ : C(stdSimplex ℝ (Fin (n + 1)), X), ¬ range τ ⊆ range ι →
          ρ (simplexChain τ) = 0 := by
  classical
  have hlift : ∀ τ : C(stdSimplex ℝ (Fin (n + 1)), X), range τ ⊆ range ι →
      ∃ τ' : C(stdSimplex ℝ (Fin (n + 1)), Y), ι.comp τ' = τ := by
    intro τ h
    choose g hg using fun t => h (mem_range_self t)
    refine ⟨⟨g, ?_⟩, ?_⟩
    · rw [hι.isInducing.continuous_iff]
      have : (ι ∘ g) = τ := funext hg
      rw [this]
      exact τ.continuous
    · ext t
      exact hg t
  obtain ⟨ρ, hρ⟩ := exists_linearMap_simplexChain_of_addCommGroup (X := X) (n := n)
    (fun τ => if h : range τ ⊆ range ι then simplexChain (hlift τ h).choose else 0)
  let ρ₀ : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X n →+
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of Y)).X n := ρ.toAddMonoidHom
  refine ⟨{ toFun := ρ₀
            map_add' := ρ₀.map_add
            map_smul' := fun m x => by simpa using map_intCast_smul ρ₀ ℤ ℤ m x },
    fun τ => ?_, fun τ hτ => ?_⟩
  · have h : range (ι.comp τ) ⊆ range ι := by
      rw [ContinuousMap.coe_comp]
      exact range_comp_subset_range _ _
    show ρ (simplexChain (ι.comp τ)) = simplexChain τ
    rw [hρ, dif_pos h]
    congr 1
    ext t
    exact hι.injective (congrArg (fun f => f t) (hlift _ h).choose_spec)
  · show ρ (simplexChain τ) = 0
    rw [hρ, dif_neg hτ]

/-- A continuous map from the standard simplex into a space that is cut into finitely many
disjoint open pieces takes all its values in one of the pieces. -/
theorem exists_forall_mem_of_partition {n : ℕ} {κ : Type*} (s : C(stdSimplex ℝ (Fin (n + 1)), Y))
    (C : κ → Set Y) (hopen : ∀ j, IsOpen (C j))
    (hdisj : Pairwise fun i j => Disjoint (C i) (C j)) (hcover : ⋃ j, C j = Set.univ) :
    ∃ j, ∀ t, s t ∈ C j := by
  have hc : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ (s (stdSimplex.vertex 0)))
  refine ⟨j, fun t => ?_⟩
  have hclopen : IsClopen (s ⁻¹' C j) := by
    refine ⟨?_, (hopen j).preimage s.continuous⟩
    have hcompl : (s ⁻¹' C j)ᶜ = s ⁻¹' ⋃ j' ∈ {j' | j' ≠ j}, C j' := by
      ext t
      simp only [mem_compl_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · intro ht
        obtain ⟨j', hj'⟩ := mem_iUnion.1 (hcover ▸ mem_univ (s t))
        exact ⟨j', fun h => ht (h ▸ hj'), hj'⟩
      · rintro ⟨j', hne, hj'⟩ ht
        exact (hdisj hne).le_bot ⟨hj', ht⟩
    rw [← isOpen_compl_iff, hcompl]
    exact (isOpen_biUnion fun j' _ => hopen j').preimage s.continuous
  have ht : t ∈ s ⁻¹' C j := by
    rw [hclopen.eq_univ ⟨stdSimplex.vertex 0, hj⟩]
    exact mem_univ t
  exact ht

/-- **A carried class splits along the pieces of its carrier.**  Let the closed surface `S`
carry the class `α` in `H₂(X; ℤ)`, and let `S` be cut into finitely many disjoint open pieces
`C j`, for instance its connected components.  Then each piece, as a space of its own, carries a
class `γ j` of its second homology group, and `α` is the sum of the images of the classes
`γ j` under the inclusions of the pieces into `X`. -/
theorem IsSurfaceClass.exists_sum_of_partition {S : Set X}
    {α : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)}
    (h : IsSurfaceClass S α) {κ : Type*} [Fintype κ] (C : κ → Set S)
    (hopen : ∀ j, IsOpen (C j)) (hdisj : Pairwise fun i j => Disjoint (C i) (C j))
    (hcover : ⋃ j, C j = Set.univ) :
    ∃ γ : ∀ j, ((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(C j)),
      (∀ j, IsSurfaceClass (Set.univ : Set ↥(C j)) (γ j)) ∧
        α = ∑ j, (((singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
            (⟨fun x : ↥(C j) => ((x : S) : X),
              continuous_subtype_val.comp continuous_subtype_val⟩ : C(↥(C j), X)))).hom
                (γ j) := by
  classical
  obtain ⟨hT2, hc, k, σ, ε, hemb, hS, hint, hedge, z, hz, hα⟩ := h
  have hsub : ∀ i, range (σ i) ⊆ S := fun i => hS ▸ subset_iUnion (fun i => range (σ i)) i
  -- the triangles as maps to `S`; each of them lies in one piece
  let s : Fin k → C(stdSimplex ℝ (Fin 3), S) := fun i =>
    ⟨fun t => ⟨σ i t, hsub i (mem_range_self t)⟩, (σ i).continuous.subtype_mk _⟩
  choose comp hcomp using fun i => exists_forall_mem_of_partition (s i) C hopen hdisj hcover
  have huniq : ∀ i t j, s i t ∈ C j → comp i = j := by
    intro i t j hj
    by_contra hne
    exact (hdisj hne).le_bot ⟨hcomp i t, hj⟩
  -- the inclusions of the pieces
  let ι : ∀ j, C(↥(C j), X) := fun j =>
    ⟨fun x => ((x : S) : X), continuous_subtype_val.comp continuous_subtype_val⟩
  have hι : ∀ j, Topology.IsEmbedding (ι j) := fun j =>
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  -- the triangles of a piece, as maps to the piece
  have hmem : ∀ j (i : {i // comp i = j}) t, s i.1 t ∈ C j := fun j i t => by
    have h := hcomp i.1 t
    rwa [i.2] at h
  let σ' : ∀ j, {i // comp i = j} → C(stdSimplex ℝ (Fin 3), ↥(C j)) := fun j i =>
    ⟨fun t => ⟨s i.1 t, hmem j i t⟩, (s i.1).continuous.subtype_mk _⟩
  have hισ' : ∀ j (i : {i // comp i = j}), (ι j).comp (σ' j i) = σ i.1 := fun j i => rfl
  -- the triangles of a piece form a cycle
  have hdz : ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
        (∑ i, ((ε i : ℤˣ) : ℤ) • simplexChain (σ i)) = 0 := by
    rw [← hz]
    exact d_iCycles_apply z
  have hd : ∀ j, ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(C j))).d 2 1).hom
        (∑ i : {i // comp i = j}, ((ε i.1 : ℤˣ) : ℤ) • simplexChain (σ' j i)) = 0 := by
    intro j
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_linearMap_simplexChain_lift (ι j) (hι j) 1
    have h1 := congrArg ρ hdz
    rw [map_zero, map_sum, map_sum] at h1
    have R1 : ∀ i : {i // comp i = j},
        ρ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
            (simplexChain (σ i.1))) =
        ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(C j))).d 2 1).hom
            (simplexChain (σ' j i)) := by
      intro i
      rw [d_simplexChain, d_simplexChain, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_zsmul, ← hισ' j i, ContinuousMap.comp_assoc, hρ1]
    have R2 : ∀ i, comp i ≠ j →
        ρ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
            (simplexChain (σ i))) = 0 := by
      intro i hne
      rw [d_simplexChain, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hr : ¬ range ((σ i).comp (stdFace a)) ⊆ range (ι j) := by
        intro hr
        obtain ⟨y, hy⟩ := hr (mem_range_self (stdSimplex.vertex 0))
        refine hne (huniq i (stdFace a (stdSimplex.vertex 0)) j ?_)
        have hys : s i (stdFace a (stdSimplex.vertex 0)) = (y : S) := Subtype.ext hy.symm
        rw [hys]
        exact y.2
      rw [map_zsmul, hρ2 _ hr]
      exact zsmul_zero _
    rw [map_sum, ← h1]
    have h2 : ∑ i, ρ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
            (((ε i : ℤˣ) : ℤ) • simplexChain (σ i))) =
        ∑ i ∈ Finset.univ.filter (fun i => comp i = j),
          ρ (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d 2 1).hom
              (((ε i : ℤˣ) : ℤ) • simplexChain (σ i))) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_).symm
      rw [map_zsmul, map_zsmul, R2 i (by simpa using hi)]
      exact zsmul_zero _
    rw [h2, Finset.sum_subtype (p := fun i => comp i = j)
      (Finset.univ.filter (fun i => comp i = j)) (fun i => by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, R1 i]
  choose z' hz' using fun j => exists_cycles_of_d_eq_zero _ (hd j)
  refine ⟨fun j => ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of ↥(C j))).homologyπ 2).hom (z' j),
      fun j => ?_, ?_⟩
  · -- each piece carries its class
    have hT2' : T2Space ↥(C j) := inferInstance
    refine IsSurfaceClass.of_fintype (ι := {i // comp i = j}) inferInstance ?_ (σ' j)
      (fun i => ε i.1) ?_ ?_ ?_ ?_ (z' j) (hz' j) rfl
    · refine exists_planeChart_of_homeomorph (Homeomorph.Set.univ ↥(C j)).symm fun y => ?_
      obtain ⟨e, he⟩ := hc (y : S)
      have : Nonempty ↥(C j) := ⟨y⟩
      refine ⟨((hopen j).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).trans e,
        ?_⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨mem_univ _, he⟩
    · intro i
      exact Topology.IsEmbedding.of_comp (σ' j i).continuous (ι j).continuous (hemb i.1)
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hS ▸ (y : S).2 : ((y : S) : X) ∈ ⋃ i, range (σ i))
      have hst : s i t = (y : S) := Subtype.ext ht
      have hi : comp i = j := huniq i t j (hst ▸ y.2)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, t, Subtype.ext hst⟩
    · intro i i' hii'
      have h1 := hint i.1 i'.1 fun h => hii' (Subtype.ext h)
      rw [← hισ' j i, ← hισ' j i', ContinuousMap.coe_comp, ContinuousMap.coe_comp, image_comp,
        range_comp] at h1
      exact (disjoint_image_iff (hι j).injective).1 h1
    · intro i i' a b
      rcases hedge i.1 i'.1 a b with h1 | h1
      · left
        ext t
        exact congrArg (fun f => f t) h1
      · right
        have e1 : (σ i.1).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0} =
            ι j '' ((σ' j i).comp (stdFace a) '' {y | ∀ c, y.1 c ≠ 0}) := by
          rw [← image_comp]
          rfl
        have e2 : range ((σ i'.1).comp (stdFace b)) =
            ι j '' range ((σ' j i').comp (stdFace b)) := by
          rw [← range_comp]
          rfl
        rw [e1, e2] at h1
        exact (disjoint_image_iff (hι j).injective).1 h1
  · -- the class is the sum of the classes of the pieces
    have hmono := (ModuleCat.mono_iff_injective
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).iCycles 2)).1 inferInstance
    have hzsum : z = ∑ j, (HomologicalComplex.cyclesMap
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (ι j))) 2).hom (z' j) := by
      apply hmono
      rw [hz, map_sum, ← Fintype.sum_fiberwise comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := congrArg (fun g => g.hom (z' j)) (HomologicalComplex.cyclesMap_i
        (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (ι j))) 2)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
      rw [h1, hz' j, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_simplexChain, hισ' j i]
    rw [← hα, hzsum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := congrArg (fun g => g.hom (z' j)) (HomologicalComplex.homologyπ_naturality
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom (ι j))) 2)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    exact h1.symm

end AlgebraicTopology
