/-
The reflection of Euclidean space in a coordinate hyperplane acts by `-1` on local homology.
-/
import Canon.Lemmas.SingularHomology.SimplexSwap
import Canon.Lemmas.SingularHomology.CellAttachment
import Canon.Lemmas.SingularHomology.LocalMap
import Canon.Lemmas.AlgebraicTopology.OpenSimplex
import Canon.Lemmas.Manifold.DoubleModels

/-!
# The reflection reverses local orientations

The reflection `x₀ ↦ -x₀` of Euclidean space `ℝⁿ`, `n > 0`, acts by `-1` on the local homology
`H_n(ℝⁿ | q; R)` at a point `q` of the mirror.  The proof is at the level of chains: the module
is free on the class of an affine simplex around `q`, the reflection exchanges two vertices of a
suitable simplex and fixes the others, and exchanging two vertices changes the sign of the class
(`AlgebraicTopology.relativeHomology.ofSimplex_affine_swap`).  By the uniqueness of locally
consistent families on a connected manifold, the reflection then carries every locally consistent
family of classes `ν` of `ℝⁿ` to its negative: `r_* ν_x = -ν_(r x)` at every point `x`.

## Main results

* `AlgebraicTopology.relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing`:
  the local homology at a suitable interior point of an embedded simplex is free on the class of
  the simplex, over every ring of coefficients.
* `AlgebraicTopology.relativeHomology.bijective_smul_ofSimplex_affine`: an affine simplex of full
  dimension generates the local homology at every point of its open interior.
* `AlgebraicTopology.relativeHomology.exists_map_reflect_eq_neg`: the reflection acts by `-1` on
  the local homology at a point of the mirror.
* `AlgebraicTopology.IsLocallyConsistent.map_reflect`: the reflection carries a locally
  consistent family of classes of `ℝⁿ` to its negative.
-/

open CategoryTheory Set Topology Module

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Embedded

/-- **The local homology at an interior point of an embedded simplex, with coefficients.**  The
standard simplex of dimension `d + 1` has a point `b`, none of whose barycentric coordinates
vanishes, such that for every topological embedding `σ` of the simplex in a space `X` with closed
points whose image is a neighbourhood of `σ b`, the module `H_(d+1)(X | σ b; R)` is free of rank
one on the class of the singular simplex `σ`. -/
theorem relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing (d : ℕ) :
    ∃ b : stdSimplex ℝ (Fin (d + 2)), (∀ i, b i ≠ 0) ∧
      ∀ {X : Type u} [TopologicalSpace X] [T1Space X] (σ : C(stdSimplex ℝ (Fin (d + 2)), X)),
        IsEmbedding σ → range σ ∈ 𝓝 (σ b) →
        Function.Bijective fun r : R =>
          r • relativeHomology.ofSimplex R univ {σ b}ᶜ (subset_univ _) (d + 1) σ := by
  obtain ⟨b, hb, e, he⟩ := stdSimplex.exists_homotopyEquiv_boundary_compl_singleton (d + 1)
  refine ⟨b, hb, fun {X} _ _ σ hσ hnhds => ?_⟩
  -- the boundary of the simplex lies in the punctured simplex, which lies in the punctured space
  have hsub₁ : σ '' {x | ∃ i, x i = 0} ⊆ σ '' {b}ᶜ := by
    refine image_mono ?_
    rintro x ⟨i, hi⟩ hxb
    rw [mem_singleton_iff] at hxb
    rw [hxb] at hi
    exact hb i hi
  have hsub₂ : Set.MapsTo (ContinuousMap.id X) (σ '' {b}ᶜ) ({σ b}ᶜ : Set X) := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hx (hσ.injective h)
  have hface : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))),
      σ (stdFace i x) ∈ σ '' {x | ∃ i, x i = 0} := fun i x =>
    ⟨_, ⟨i, stdFace_apply_self i x⟩, rfl⟩
  -- the class of the simplex generates the homology of the simplex modulo its boundary
  have h₀ := (relativeHomology.simplex R (d + 1) σ hσ).2
  -- the boundary is a deformation retract of the punctured simplex
  have iso₁ : IsIso (relativeHomology.map R (ContinuousMap.id X)
      (image_subset_range σ {x | ∃ i, x i = 0}) (image_subset_range σ {b}ᶜ)
      (fun _ hx => hx) (fun _ hx => hsub₁ hx) (d + 1)) :=
    relativeHomology.isIso_map_of_quasiIso R (ContinuousMap.id X) _ _ _ _
      (quasiIso_singularChainMap_restrictPair_id_self R _)
      (quasiIso_singularChainMap_restrictPair_of_image R hσ e he rfl rfl _) (d + 1)
  -- the complement of the simplex is excised
  have hB₂ : σ '' {b}ᶜ = {σ b}ᶜ \ (range σ)ᶜ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hx (hσ.injective h), fun h => h (mem_range_self x)⟩
    · rintro ⟨hp, hp2⟩
      obtain ⟨x, rfl⟩ := not_not.1 hp2
      exact ⟨x, fun hx => hp (congrArg σ hx), rfl⟩
  have iso₂ : IsIso (relativeHomology.map R (ContinuousMap.id X) (image_subset_range σ {b}ᶜ)
      (subset_univ ({σ b}ᶜ : Set X)) (fun _ _ => mem_univ _) hsub₂ (d + 1)) :=
    relativeHomology.isIso_map_excision' R (Z := (range σ)ᶜ) (O := {σ b}ᶜ)
      (subset_univ ({σ b}ᶜ : Set X)) (image_subset_range σ {b}ᶜ) (by simp) hB₂
      isOpen_compl_singleton
      (fun p hp hpb => by
        have h2 : p ∈ closure (range σ)ᶜ := hp.1
        rw [mem_singleton_iff.1 hpb] at h2
        obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.1 h2 _ hnhds
        exact hq2 hq1)
      (fun _ hp => hp.1) (fun _ _ => mem_univ _) hsub₂ (d + 1)
  -- the class of the simplex in the three pairs
  have hm₁ := relativeHomology.map_ofSimplex R (image_subset_range σ {x | ∃ i, x i = 0}) (d + 1)
    (ContinuousMap.id X) (image_subset_range σ {b}ᶜ) (fun _ hx => hx) (fun _ hx => hsub₁ hx) σ
    (fun x => mem_range_self x)
    (isCycle_toRelativeChainComplex_ofSimplex R _ _ _ d σ (fun x => mem_range_self x) hface)
  have hm₂ := relativeHomology.map_ofSimplex R (image_subset_range σ {b}ᶜ) (d + 1)
    (ContinuousMap.id X) (subset_univ ({σ b}ᶜ : Set X)) (fun _ _ => mem_univ _) hsub₂ σ
    (fun x => mem_range_self x)
    (isCycle_toRelativeChainComplex_ofSimplex R _ _ _ d σ (fun x => mem_range_self x)
      fun i x => hsub₁ (hface i x))
  rw [ContinuousMap.id_comp] at hm₁ hm₂
  have h₁ := (bijective_smul_apply_iff _ (ConcreteCategory.bijective_of_isIso
    (relativeHomology.map R (ContinuousMap.id X) (image_subset_range σ {x | ∃ i, x i = 0})
      (image_subset_range σ {b}ᶜ) (fun _ hx => hx) (fun _ hx => hsub₁ hx) (d + 1))) _).2 h₀
  rw [hm₁] at h₁
  have h₂ := (bijective_smul_apply_iff _ (ConcreteCategory.bijective_of_isIso
    (relativeHomology.map R (ContinuousMap.id X) (image_subset_range σ {b}ᶜ)
      (subset_univ ({σ b}ᶜ : Set X)) (fun _ _ => mem_univ _) hsub₂ (d + 1))) _).2 h₁
  rw [hm₂] at h₂
  exact h₂

end Embedded

section Affine

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}

/-- An affine simplex whose vertices are among the vertices of a simplex of full dimension, with
one of them left out, misses the open interior of that simplex. -/
theorem affine_notMem_openSimplex_of_forall_ne (a : Fin (d + 2) → F)
    (w : Basis (Fin (d + 1)) ℝ F) (hw : ∀ i, w i = a i.succ - a 0) (j : Fin (d + 2))
    (v : Fin (d + 2) → F) (hv : ∀ i, ∃ l, l ≠ j ∧ v i = a l)
    (t : stdSimplex ℝ (Fin (d + 2))) : SingularSimplex.affine v t ∉ openSimplex a := by
  choose l hl hvl using hv
  obtain rfl : v = a ∘ l := funext hvl
  rw [← SingularSimplex.affine_map a l t]
  refine affine_notMem_openSimplex a w hw ⟨j, ?_⟩
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp at hi
  exact absurd hi (hl i)

variable [FiniteDimensional ℝ F]

/-- **An affine simplex generates the local homology at its interior points.**  Let `a` be an
affine simplex of a real normed space of dimension `d + 1` whose edge vectors from the first
vertex form a basis.  For every point `q` of its open interior the module `H_(d+1)(F | q; R)` is
free of rank one on the class of the singular simplex `a`. -/
theorem relativeHomology.bijective_smul_ofSimplex_affine (a : Fin (d + 2) → F)
    (w : Basis (Fin (d + 1)) ℝ F) (hw : ∀ i, w i = a i.succ - a 0) {q : F}
    (hq : q ∈ openSimplex a) :
    Function.Bijective fun r : R =>
      r • relativeHomology.ofSimplex R univ {q}ᶜ (subset_univ _) (d + 1)
        (SingularSimplex.affine a) := by
  obtain ⟨b, hb, hgen⟩ :=
    relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing.{u} R d
  have hbpos : ∀ i, 0 < b i := fun i => lt_of_le_of_ne (b.2.1 i) (hb i).symm
  have : CompactSpace (stdSimplex ℝ (Fin (d + 2))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  have hσ : IsEmbedding (SingularSimplex.affine a) :=
    ((SingularSimplex.affine a).continuous.isClosedEmbedding
      (affine_injective_of_basis a w hw)).isEmbedding
  have hp : SingularSimplex.affine a b ∈ openSimplex a := affine_mem_openSimplex a hbpos
  have hnhds : range (SingularSimplex.affine a) ∈ 𝓝 (SingularSimplex.affine a b) := by
    refine Filter.mem_of_superset ((isOpen_openSimplex a w hw).mem_nhds hp) ?_
    rintro _ ⟨t, -, rfl⟩
    exact ⟨t, rfl⟩
  have hgen₀ := hgen (SingularSimplex.affine a) hσ hnhds
  -- the segment from the special point to `q` lies in the open interior
  have hKsub : segment ℝ (SingularSimplex.affine a b) q ⊆ openSimplex a :=
    (convex_openSimplex a w hw).segment_subset hp hq
  have hKb : Bornology.IsBounded (segment ℝ (SingularSimplex.affine a b) q) :=
    Metric.isBounded_closedBall.subset (segment_subset_closedBall_left _ _)
  have hface : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))),
      SingularSimplex.affine a (stdFace i x) ∈ (segment ℝ (SingularSimplex.affine a b) q)ᶜ :=
    fun i x hx => affine_notMem_openSimplex a w hw ⟨i, stdFace_apply_self i x⟩ (hKsub hx)
  -- the class of the simplex along the segment restricts to its class at each point
  have key : ∀ x ∈ segment ℝ (SingularSimplex.affine a b) q,
      ((Function.Bijective fun r : R => r • relativeHomology.ofSimplex R univ {x}ᶜ
          (subset_univ _) (d + 1) (SingularSimplex.affine a)) ↔
        Function.Bijective fun r : R => r • relativeHomology.ofSimplex R univ
          (segment ℝ (SingularSimplex.affine a b) q)ᶜ (subset_univ _) (d + 1)
          (SingularSimplex.affine a)) := by
    intro x hx
    have hm : MapsTo (ContinuousMap.id F) (segment ℝ (SingularSimplex.affine a b) q)ᶜ {x}ᶜ :=
      fun z hz hzx => hz ((show z = x from hzx) ▸ hx)
    have hiso := relativeHomology.isIso_map_compl_of_convex R (convex_segment _ _) hKb hx hm
      (d + 1)
    have hmap := relativeHomology.map_ofSimplex R
      (subset_univ (segment ℝ (SingularSimplex.affine a b) q)ᶜ) (d + 1) (ContinuousMap.id F)
      (subset_univ ({x}ᶜ : Set F)) (mapsTo_univ _ _) hm (SingularSimplex.affine a)
      (fun _ => mem_univ _)
      (isCycle_toRelativeChainComplex_ofSimplex R _ _ _ d (SingularSimplex.affine a)
        (fun _ => mem_univ _) hface)
    rw [ContinuousMap.id_comp] at hmap
    rw [← hmap]
    exact bijective_smul_apply_iff _ (ConcreteCategory.bijective_of_isIso _) _
  exact (key q (right_mem_segment _ _ _)).2 ((key _ (left_mem_segment _ _ _)).1 hgen₀)

end Affine

section Reflection

open DoubleModels

variable (d : ℕ)

/-- The vertices of a simplex of `ℝ^(d+1)` whose first two vertices are exchanged, and whose
other vertices are fixed, by the reflection in the hyperplane `x₀ = 0`: the points `e₀`, `-e₀`,
`e₁`, …, `e_d`. -/
noncomputable def reflectSimplex : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)) :=
  Fin.cons (EuclideanSpace.single 0 1)
    (Fin.cons (-EuclideanSpace.single 0 1) fun j : Fin d => EuclideanSpace.single j.succ 1)

/-- The vertex of index `0` of the simplex `reflectSimplex d` is the basis vector `e₀`. -/
theorem reflectSimplex_zero : reflectSimplex d 0 = EuclideanSpace.single 0 1 := rfl

/-- The vertex of index `1` of the simplex `reflectSimplex d` is the vector `-e₀`. -/
theorem reflectSimplex_one : reflectSimplex d 1 = -EuclideanSpace.single 0 1 := rfl

/-- The vertex of index `j + 2` of the simplex `reflectSimplex d` is the basis vector of index `j +
1`. -/
theorem reflectSimplex_succ_succ (j : Fin d) :
    reflectSimplex d j.succ.succ = EuclideanSpace.single j.succ 1 := rfl

/-- The reflection exchanges the first two vertices of the simplex and fixes the others. -/
theorem reflect_comp_reflectSimplex :
    reflect (d + 1) ∘ reflectSimplex d = reflectSimplex d ∘ Equiv.swap 0 1 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, reflectSimplex_zero,
      reflectSimplex_one]
    ext k
    by_cases hk : k = 0
    · subst hk
      rw [reflect_apply_zero]
      simp
    · rw [reflect_apply_of_ne _ _ hk]
      simp [hk]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Function.comp_apply, Function.comp_apply]
    have h1 : (Equiv.swap (0 : Fin (d + 2)) 1) (Fin.succ 0) = 0 := Equiv.swap_apply_right 0 1
    rw [h1]
    change reflect (d + 1) (reflectSimplex d 1) = reflectSimplex d 0
    rw [reflectSimplex_zero, reflectSimplex_one]
    ext k
    by_cases hk : k = 0
    · subst hk
      rw [reflect_apply_zero]
      simp
    · rw [reflect_apply_of_ne _ _ hk]
      simp [hk]
  · have h0 : j.succ.succ ≠ 0 := Fin.succ_ne_zero _
    have h1 : j.succ.succ ≠ 1 := fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h)
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 h1,
      reflectSimplex_succ_succ]
    ext k
    by_cases hk : k = 0
    · subst hk
      rw [reflect_apply_zero]
      simp [(Fin.succ_ne_zero j).symm]
    · rw [reflect_apply_of_ne _ _ hk]

/-- The coordinates of the first vertex. -/
theorem reflectSimplex_zero_apply (k : Fin (d + 1)) :
    reflectSimplex d 0 k = if k = 0 then 1 else 0 := by
  rw [reflectSimplex_zero]
  simp

/-- The coordinates of the second vertex. -/
theorem reflectSimplex_one_apply (k : Fin (d + 1)) :
    reflectSimplex d (Fin.succ 0) k = if k = 0 then -1 else 0 := by
  change (reflectSimplex d 1) k = _
  rw [reflectSimplex_one]
  by_cases hk : k = 0 <;> simp [hk]

/-- The coordinates of the other vertices. -/
theorem reflectSimplex_succ_succ_apply (j : Fin d) (k : Fin (d + 1)) :
    reflectSimplex d j.succ.succ k = if k = j.succ then 1 else 0 := by
  rw [reflectSimplex_succ_succ]
  simp

/-- The edge vectors of the simplex from its first vertex are linearly independent. -/
theorem linearIndependent_reflectSimplex :
    LinearIndependent ℝ fun i : Fin (d + 1) => reflectSimplex d i.succ - reflectSimplex d 0 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ k : Fin (d + 1),
      ∑ i : Fin (d + 1), g i * (reflectSimplex d i.succ k - reflectSimplex d 0 k) = 0 := by
    intro k
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x k) hg
    simpa using this
  have hsucc : ∀ j : Fin d, g j.succ = 0 := by
    intro j
    have h := hcoord j.succ
    rw [Fin.sum_univ_succ] at h
    simp only [reflectSimplex_zero_apply, reflectSimplex_one_apply,
      reflectSimplex_succ_succ_apply, Fin.succ_ne_zero, if_false, sub_zero, mul_zero, zero_add,
      Fin.succ_inj, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  intro i
  refine Fin.cases ?_ hsucc i
  have h := hcoord 0
  rw [Fin.sum_univ_succ] at h
  simp only [hsucc, zero_mul, Finset.sum_const_zero, add_zero, reflectSimplex_zero_apply,
    reflectSimplex_one_apply, if_true] at h
  linarith

/-- The basis of the edge vectors of the simplex from its first vertex. -/
noncomputable def reflectSimplexBasis :
    Basis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_reflectSimplex d) (by simp)

/-- The vector of index `i` of the basis `reflectSimplexBasis d` is the edge vector of the simplex
`reflectSimplex d` from its vertex of index `0` to its vertex of index `i + 1`. -/
theorem reflectSimplexBasis_apply (i : Fin (d + 1)) :
    reflectSimplexBasis d i = reflectSimplex d i.succ - reflectSimplex d 0 := by
  rw [reflectSimplexBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- The barycentre of the standard simplex. -/
noncomputable def stdSimplexCentre : stdSimplex ℝ (Fin (d + 2)) :=
  ⟨fun _ => ((d : ℝ) + 2)⁻¹, fun _ => by positivity, by
    have h : ((d : ℝ) + 2) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ h⟩

/-- Each barycentric coordinate of the barycentre of the standard simplex with `d + 2` vertices is
`(d + 2)⁻¹`. -/
theorem stdSimplexCentre_apply (i : Fin (d + 2)) : stdSimplexCentre d i = ((d : ℝ) + 2)⁻¹ :=
  rfl

/-- A point of the hyperplane `x₀ = 0` is fixed by the reflection. -/
theorem reflect_eq_self {n : ℕ} [NeZero n] {x : EuclideanSpace ℝ (Fin n)} (hx : x 0 = 0) :
    reflect n x = x := by
  ext k
  by_cases hk : k = 0
  · subst hk
    rw [reflect_apply_zero, hx, neg_zero]
  · rw [reflect_apply_of_ne n _ hk]

/-- The reflection is injective. -/
theorem reflect_injective (n : ℕ) [NeZero n] : Function.Injective (reflect n) :=
  (reflectHomeomorph n).injective

/-- The barycentre of the simplex lies on the mirror. -/
theorem reflect_affine_reflectSimplex_centre :
    reflect (d + 1) (SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d)) =
      SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d) := by
  refine reflect_eq_self ?_
  rw [SingularSimplex.affine_apply]
  simp only [stdSimplexCentre_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [reflectSimplex_zero_apply, reflectSimplex_one_apply,
    reflectSimplex_succ_succ_apply, if_true, (Fin.succ_ne_zero _).symm, if_false,
    Finset.sum_const_zero]
  ring

/-- The reflection of an affine simplex is the affine simplex of the reflected vertices. -/
theorem reflect_comp_affine {n k : ℕ} [NeZero n] (a : Fin (k + 1) → EuclideanSpace ℝ (Fin n)) :
    (⟨reflect n, continuous_reflect n⟩ : C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n))).comp
        (SingularSimplex.affine a) = SingularSimplex.affine (reflect n ∘ a) := by
  ext t j
  change reflect n (SingularSimplex.affine a t) j = SingularSimplex.affine (reflect n ∘ a) t j
  rw [SingularSimplex.affine_apply, SingularSimplex.affine_apply]
  by_cases hj : j = 0
  · subst hj
    rw [reflect_apply_zero]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, reflect_apply_zero, mul_neg, Finset.sum_neg_distrib]
  · rw [reflect_apply_of_ne n _ hj]
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, reflect_apply_of_ne n _ hj]

/-- **The reflection acts by `-1` on the local homology at a point of the mirror.**  There is a
point `q` of `ℝ^(d+1)` fixed by the reflection `x₀ ↦ -x₀` such that the map which the reflection
induces on `H_(d+1)(ℝ^(d+1) | q; R)` is multiplication by `-1`. -/
theorem relativeHomology.exists_map_reflect_eq_neg :
    ∃ q : EuclideanSpace ℝ (Fin (d + 1)), reflect (d + 1) q = q ∧
      ∀ (hm : MapsTo (reflect (d + 1)) ({q}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) {q}ᶜ)
        (α : homologyAlong R ({q} : Set (EuclideanSpace ℝ (Fin (d + 1)))) (d + 1)),
        (relativeHomology.map R
          (⟨reflect (d + 1), continuous_reflect (d + 1)⟩ :
            C(EuclideanSpace ℝ (Fin (d + 1)), EuclideanSpace ℝ (Fin (d + 1))))
          (subset_univ ({q}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
          (subset_univ ({q}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) (mapsTo_univ _ _) hm
          (d + 1)).hom α = -α := by
  have hw := reflectSimplexBasis_apply d
  have hq : SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d) ∈
      openSimplex (reflectSimplex d) :=
    affine_mem_openSimplex _ fun k => by
      rw [stdSimplexCentre_apply]
      positivity
  refine ⟨_, reflect_affine_reflectSimplex_centre d, fun hm α => ?_⟩
  obtain ⟨c, rfl⟩ := (relativeHomology.bijective_smul_ofSimplex_affine R (reflectSimplex d)
    (reflectSimplexBasis d) hw hq).2 α
  have hface : ∀ (i : Fin (d + 2)) (x : stdSimplex ℝ (Fin (d + 1))),
      SingularSimplex.affine (reflectSimplex d) (stdFace i x) ∈
        ({SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d)}ᶜ :
          Set (EuclideanSpace ℝ (Fin (d + 1)))) := fun i x hx =>
    affine_notMem_openSimplex (reflectSimplex d) (reflectSimplexBasis d) hw
      ⟨i, stdFace_apply_self i x⟩ ((show _ = _ from hx) ▸ hq)
  have hmap := relativeHomology.map_ofSimplex R
    (subset_univ ({SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d)}ᶜ :
      Set (EuclideanSpace ℝ (Fin (d + 1))))) (d + 1)
    (⟨reflect (d + 1), continuous_reflect (d + 1)⟩ :
      C(EuclideanSpace ℝ (Fin (d + 1)), EuclideanSpace ℝ (Fin (d + 1))))
    (subset_univ ({SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d)}ᶜ :
      Set (EuclideanSpace ℝ (Fin (d + 1))))) (mapsTo_univ _ _) hm
    (SingularSimplex.affine (reflectSimplex d)) (fun _ => mem_univ _)
    (isCycle_toRelativeChainComplex_ofSimplex R _ _ _ d _ (fun _ => mem_univ _) hface)
  have hswap := relativeHomology.ofSimplex_affine_swap R (reflectSimplex d)
    (B := ({SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d)}ᶜ :
      Set (EuclideanSpace ℝ (Fin (d + 1))))) (fun j v hv t ht => by
      have ht' : SingularSimplex.affine v t =
          SingularSimplex.affine (reflectSimplex d) (stdSimplexCentre d) := ht
      exact affine_notMem_openSimplex_of_forall_ne (reflectSimplex d) (reflectSimplexBasis d) hw
        j v hv t (ht' ▸ hq))
  change (relativeHomology.map R _ _ _ _ hm (d + 1)).hom (c • _) = -(c • _)
  rw [map_smul, hmap, reflect_comp_affine, reflect_comp_reflectSimplex, hswap, smul_neg]

end Reflection

section Family

open DoubleModels

variable {R} {n : ℕ} [NeZero n]

/-- **The reflection carries a locally consistent family to its negative.**  For a locally
consistent family `ν` of classes `ν_x ∈ H_n(ℝⁿ | x; R)` of Euclidean space of dimension `n > 0`,
the map which the reflection `r : x₀ ↦ -x₀` induces on local homology sends `ν_x` to `-ν_(r x)`,
at every point `x`. -/
theorem IsLocallyConsistent.map_reflect
    {ν : ∀ x : EuclideanSpace ℝ (Fin n), homologyAlong R ({x} : Set (EuclideanSpace ℝ (Fin n))) n}
    (hν : IsLocallyConsistent R n ν) (x : EuclideanSpace ℝ (Fin n)) :
    (homologyAlong.map R (reflect n) (continuous_reflect n) (reflect_injective n) x n).hom (ν x) =
      -ν (reflect n x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hoe : IsOpenEmbedding (reflect (d + 1)) := (reflectHomeomorph (d + 1)).isOpenEmbedding
  -- the family pulled back along the reflection
  obtain ⟨κ, hκ⟩ := homologyAlong.exists_map_eq (R := R) (reflect (d + 1)) hoe ν
  have hκ' : ∀ w, (homologyAlong.map R (reflect (d + 1)) (continuous_reflect (d + 1))
      (reflect_injective (d + 1)) w (d + 1)).hom (ν w) = κ (reflect (d + 1) w) := by
    intro w
    apply (homologyAlong.bijective_map R (reflect (d + 1)) hoe (reflect (d + 1) w) (d + 1)).1
    rw [hκ, homologyAlong.map_map]
    exact homologyAlong.map_eq_of_eq_id R _ _ _ (reflect_reflect (d + 1)) ν w
  have hκc : IsLocallyConsistent R (d + 1) κ :=
    hν.of_map_eq_of_surjective (reflect (d + 1)) hoe (reflectHomeomorph (d + 1)).surjective hκ'
  -- the two families are opposite at a point of the mirror
  obtain ⟨q, hq, hneg⟩ := relativeHomology.exists_map_reflect_eq_neg R d
  have key : ∀ (y : EuclideanSpace ℝ (Fin (d + 1))) (_ : y = q)
      (hm : MapsTo (reflect (d + 1)) ({q}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) {y}ᶜ),
      (relativeHomology.map R
        (⟨reflect (d + 1), continuous_reflect (d + 1)⟩ :
          C(EuclideanSpace ℝ (Fin (d + 1)), EuclideanSpace ℝ (Fin (d + 1))))
        (subset_univ ({q}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
        (subset_univ ({y}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1))))) (mapsTo_univ _ _) hm
        (d + 1)).hom (ν q) = -ν y := by
    rintro y rfl hm
    exact hneg hm (ν y)
  have hq' : κ (reflect (d + 1) q) = -ν (reflect (d + 1) q) :=
    (hκ' q).symm.trans (key (reflect (d + 1) q) hq _)
  rw [hq] at hq'
  have hall := IsLocallyConsistent.eq_of_eq (E := EuclideanSpace ℝ (Fin (d + 1)))
    (fun y => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) hκc hν.neg hq'
  rw [hκ' x]
  exact hall (reflect (d + 1) x)

end Family

end AlgebraicTopology
