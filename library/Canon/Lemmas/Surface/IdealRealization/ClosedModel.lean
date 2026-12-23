/-
The closed surface around a glued space of ideal triangles: its type, and the triangulation of
the complement of its vertices.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutInterior
import Canon.Lemmas.Surface.IdealRealization.SmoothExists

/-!
# The closed surface of a glued space of ideal triangles

A glued space `X` of ideal triangles without boundary sits in a compact oriented surface `K` as
the complement of finitely many points (`Surface.IdealRealization.exists_compactification`).
This file collects two facts about this picture:

* `Surface.isOfType_of_isOpenEmbedding_compl`: if `X` is connected and a surface of genus `g`
  with punctures, then `K` is the closed surface of genus `g`;
* `Surface.IdealRealization.exists_idealTriangulation_opens_isSmooth`: the image of `X` in `K`,
  an open subset, carries the triangulation by the images of the triangles, and this ideal
  triangulation is smooth for the restricted orientation.
-/

open Set Function TopologicalSpace Topology

open scoped Manifold ContDiff

universe u

noncomputable section

namespace Surface

section Closed

variable {K : Type u} [TopologicalSpace K] [T2Space K] [CompactSpace K]
  [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]

/-- **The closed surface around a connected punctured surface.**  Let `K` be a compact Hausdorff
oriented smooth surface without boundary and `P` a finite subset of `K`.  If a connected space
`X` of genus `g` without boundary circles has an open embedding into `K` whose image is the
complement of `P`, then `K` is the closed surface of genus `g`. -/
theorem isOfType_of_isOpenEmbedding_compl (oK : Manifold.Orientation (𝓡∂ 2) K)
    (hK : (𝓡∂ 2).boundary K = ∅) {P : Set K} (hP : P.Finite) {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {j : X → K} (hj : IsOpenEmbedding j) (hr : range j = Pᶜ) {g p : ℕ}
    (hX : IsOfType X g 0 p) : IsOfType K g 0 0 := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨γ, hγ⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hK (j x)
  -- the image of `X` lies in one component of `K`
  have hsub : range j ⊆ connectedComponent (j x) :=
    (isPreconnected_range hj.continuous).subset_connectedComponent (mem_range_self x)
  -- and every component of `K` meets it
  have huniv : ∀ y : K, y ∈ connectedComponent (j x) := by
    intro y
    obtain ⟨γ', hγ'⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty oK hK y
    have hinf : (connectedComponent y).Infinite := infinite_coe_iff.1 hγ'.infinite
    obtain ⟨z, hz, hzP⟩ := (hinf.sdiff hP).nonempty
    have hzr : z ∈ range j := hr ▸ hzP
    rw [connectedComponent_eq (hsub hzr), ← connectedComponent_eq hz]
    exact mem_connectedComponent
  -- so `K` is its only component
  have huniv' : connectedComponent (j x) = univ := eq_univ_of_forall huniv
  have hKγ : IsOfType K γ 0 0 :=
    hγ.of_homeomorph ((Homeomorph.setCongr huniv').trans (Homeomorph.Set.univ K))
  -- the genus of `K` is the genus of `X`
  have hXγ : IsOfType X γ 0 P.ncard :=
    (hKγ.compl_of_closed hP).of_homeomorph
      ((Homeomorph.setCongr hr.symm).trans hj.isEmbedding.toHomeomorph.symm)
  obtain rfl : g = γ := hX.genus_unique hXγ
  exact hKγ

end Closed

namespace IdealRealization

variable {F : Type*} {E : Type*} {side : F → Fin 3 → E}

/-- **The smooth triangulation of the image of a glued space.**  Let `j` be an injective local
diffeomorphism from a glued space of finitely many ideal triangles into an oriented surface
`K` which preserves the orientations, and let `U` be its image, an open subset of `K`.  Then
the images of the triangles form an ideal triangulation of `U` with the same labelling of the
sides, which is smooth for the orientation of `K` restricted to `U`. -/
theorem exists_idealTriangulation_opens_isSmooth [Finite F] [hs : Fact (SideLeTwo side)]
    (hsurj : ∀ e, ∃ f k, side f k = e)
    {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] (oK : Manifold.Orientation (𝓡∂ 2) K)
    {j : IdealRealization side → K} (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hinj : Injective j) (hjo : (orientation (side := side)).Preserves oK j)
    (U : Opens K) (hU : (U : Set K) = range j) :
    ∃ lam : IdealTriangulation U F E, lam.side = side ∧
      (∀ f x, (lam.faceMap f x : K) = j (mk side f x)) ∧
      lam.IsSmooth (𝓡∂ 2) (oK.restrictOpens U) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmem : ∀ z, j z ∈ U := fun z => by
    have h : j z ∈ (U : Set K) := hU ▸ mem_range_self z
    exact h
  -- the diffeomorphism of the glued space onto `U`
  have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun z => (⟨j z, hmem z⟩ : U) :=
    Manifold.isLocalDiffeomorph_codRestrict_opens hj U hmem
  have hbij : Bijective fun z => (⟨j z, hmem z⟩ : U) := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), fun u => ?_⟩
    have hu : (u : K) ∈ range j := hU ▸ u.2
    obtain ⟨z, hz⟩ := hu
    exact ⟨z, Subtype.ext hz⟩
  let Φ : IdealRealization side ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U := hloc.diffeomorphOfBijective hbij
  have hΦ : ∀ z, (Φ z : K) = j z := fun z => rfl
  -- it preserves the orientations
  have hΦo : (orientation (side := side)).Preserves (oK.restrictOpens U) Φ := by
    intro z
    have h1 : (orientation (side := side)).PreservesAt oK ((Subtype.val : U → K) ∘ Φ) z :=
      hjo z
    exact Manifold.Orientation.PreservesAt.of_comp_left (oK.restrictOpens_preserves U (Φ z)) h1
      ((Manifold.isLocalDiffeomorph_subtype_val (n := 1) U (Φ z)).mdifferentiableAt
        one_ne_zero)
      ((Φ.mdifferentiable hn) z)
  refine ⟨(IdealTriangulation.ofSideEquiv side (Equiv.refl F) inferInstance hsurj hs.out).congr
      Φ.toHomeomorph, rfl, fun f x => rfl,
    (IdealTriangulation.isSmooth_ofSideEquiv (ε := Equiv.refl F) inferInstance
      hsurj).congr_diffeomorph Φ hΦo⟩

end IdealRealization

end Surface
