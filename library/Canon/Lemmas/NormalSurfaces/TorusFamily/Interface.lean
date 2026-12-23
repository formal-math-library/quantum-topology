/-
What is used of incompressible tori and torus decompositions.
-/
import Canon.Lemmas.NormalSurfaces.CutAlongCollar
import Canon.Manifold3.TorusDecomposition
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.TopManifold.Boundary

/-!
# Incompressible tori and torus decompositions: the facts that are used

The other files on families of tori reach the definitions `Manifold3.IsIncompressibleTorus`,
`Manifold3.IsTorusDecomposition`, `Manifold3.IsCutAlong` and `Manifold3.IsAtoroidal` through the
lemmas of this file, and the third also through `Canon.Lemmas.NormalSurfaces.CutAlongCollar`:
an incompressible torus is compact and connected, and all four notions are carried along by
diffeomorphisms, the last two by homeomorphisms.

## Main results

* `NormalSurfaces.TorusFamily.isIncompressibleTorus_image`,
  `NormalSurfaces.TorusFamily.isTorusDecomposition_image`: invariance under diffeomorphisms.
-/

open scoped Manifold ContDiff
open Set Manifold3

namespace NormalSurfaces.TorusFamily

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space homeomorphic to an atoroidal space is atoroidal. -/
theorem isAtoroidal_congr (e : X ≃ₜ Y) (h : IsAtoroidal X) : IsAtoroidal Y := by
  intro f hf
  obtain ⟨g, hfg, hg⟩ := h ((e.symm : C(Y, X)).comp f) fun p => by
    have hinj := (FundamentalGroup.map_injective_of_leftInverse (e.symm : C(Y, X)) (e : C(X, Y))
      e.apply_symm_apply (f p)).comp (hf p)
    rintro ⟨q⟩ ⟨q'⟩ hq
    exact hinj hq
  refine ⟨(e : C(X, Y)).comp g, ?_,
    fun p => TopManifold.image_boundary (n := 3) e ▸ mem_image_of_mem e (hg p)⟩
  have he : (e : C(X, Y)).comp ((e.symm : C(Y, X)).comp f) = f := by ext; simp
  exact he ▸ (ContinuousMap.Homotopic.refl (e : C(X, Y))).comp hfg

/-- A homeomorphism carries a space cut along a subset to one cut along the image. -/
theorem isCutAlong_image (e : X ≃ₜ Y) {S Z : Set X} (h : IsCutAlong S Z) :
    IsCutAlong (e '' S) (e '' Z) := by
  obtain ⟨c, hc, h0, hcl, rfl⟩ := exists_collar_of_isCutAlong h
  let u : S ≃ₜ e '' S := e.image S
  let E : (e '' S) × ℝ ≃ₜ S × ℝ := u.symm.prodCongr (Homeomorph.refl ℝ)
  have hu : ∀ x : e '' S, e (u.symm x) = x := fun x =>
    congrArg Subtype.val (u.apply_symm_apply x)
  have himg : ∀ A : Set ℝ, (fun p => e (c (E p))) '' {p | p.2 ∈ A} = e '' (c '' {p | p.2 ∈ A}) :=
    fun A => by
      rw [image_image]
      ext y
      exact ⟨fun ⟨p, hp, hy⟩ => ⟨E p, hp, hy⟩,
        fun ⟨q, hq, hy⟩ => ⟨E.symm q, hq, by simpa using hy⟩⟩
  rw [e.image_compl, ← himg]
  refine isCutAlong_of_collar (e.isOpenEmbedding.comp (hc.comp E.isOpenEmbedding))
    (fun x => ?_) ?_
  · show e (c (u.symm x, 0)) = x
    rw [h0, hu]
  · exact (himg (Icc (-1) 1)).symm ▸ e.isClosedMap _ hcl

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {T : Set M} {𝒯 : Set (Set M)}

/-- An incompressible torus is homeomorphic to the torus. -/
theorem nonempty_homeomorph (h : IsIncompressibleTorus I T) :
    Nonempty (Circle × Circle ≃ₜ T) := by
  obtain ⟨⟨f, hf, -, rfl⟩, -⟩ := h
  exact ⟨hf.isEmbedding.toHomeomorph⟩

/-- An incompressible torus is connected. -/
theorem isConnected (h : IsIncompressibleTorus I T) : IsConnected T := by
  obtain ⟨⟨f, hf, -, rfl⟩, -⟩ := h
  exact isConnected_range hf.isEmbedding.continuous

/-- An incompressible torus is compact. -/
theorem isCompact (h : IsIncompressibleTorus I T) : IsCompact T := by
  obtain ⟨⟨f, hf, -, rfl⟩, -⟩ := h
  exact isCompact_range hf.isEmbedding.continuous

/-- An incompressible torus is injective on fundamental groups. -/
theorem isPi1Injective (h : IsIncompressibleTorus I T) : IsPi1Injective T :=
  h.2

/-- An incompressible torus has a smooth parametrisation. -/
theorem exists_isSmoothEmbedding (h : IsIncompressibleTorus I T) :
    ∃ f : Circle × Circle → M, Manifold.IsSmoothEmbedding ((𝓡 1).prod (𝓡 1)) I ∞ f ∧
      range f = T :=
  let ⟨⟨f, hf, hr⟩, _⟩ := h
  ⟨f, hf, hr⟩

/-- A torus decomposition is finite. -/
theorem finite (h : IsTorusDecomposition I 𝒯) : 𝒯.Finite :=
  h.1

/-- The tori of a decomposition are pairwise disjoint. -/
theorem pairwiseDisjoint (h : IsTorusDecomposition I 𝒯) : 𝒯.PairwiseDisjoint id :=
  h.2.1

/-- The members of a torus decomposition are incompressible tori. -/
theorem isIncompressibleTorus_of_mem (h : IsTorusDecomposition I 𝒯) (hT : T ∈ 𝒯) :
    IsIncompressibleTorus I T :=
  h.2.2.1 T hT

/-- A torus decomposition has an open product neighbourhood of the union of its tori, outside
the middle of which the components are Seifert fibred or atoroidal. -/
theorem exists_collar (h : IsTorusDecomposition I 𝒯) :
    ∃ c : ↥(⋃₀ 𝒯) × ℝ → M, Topology.IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      ∀ x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        Nonempty (SeifertFibration
          ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)) ∨
          IsAtoroidal ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  obtain ⟨-, -, -, X, hcut, hX⟩ := h
  obtain ⟨c, hc, hc0, -, rfl⟩ := exists_collar_of_isCutAlong hcut
  exact ⟨c, hc, hc0, hX⟩

/-- The cut manifold of a torus decomposition is the complement of a closed band. -/
theorem exists_closed_band (h : IsTorusDecomposition I 𝒯) :
    ∃ c : ↥(⋃₀ 𝒯) × ℝ → M, Topology.IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) ∧
      ∀ x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        Nonempty (SeifertFibration
          ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)) ∨
          IsAtoroidal ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x) := by
  obtain ⟨-, -, -, X, hcut, hX⟩ := h
  obtain ⟨c, hc, hc0, hcl, rfl⟩ := exists_collar_of_isCutAlong hcut
  exact ⟨c, hc, hc0, hcl, hX⟩

/-- A part of the tori of a decomposition is a decomposition when the manifold cut along them
has Seifert fibred or atoroidal pieces. -/
theorem isTorusDecomposition_of_subset {𝒮 : Set (Set M)} (h : IsTorusDecomposition I 𝒯)
    (hsub : 𝒮 ⊆ 𝒯) {c : ↥(⋃₀ 𝒮) × ℝ → M} (hc : Topology.IsOpenEmbedding c)
    (h0 : ∀ x, c (x, 0) = x) (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hpiece : ∀ x ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
      Nonempty (SeifertFibration
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)) ∨
        IsAtoroidal ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ x)) :
    IsTorusDecomposition I 𝒮 :=
  ⟨(finite h).subset hsub, (pairwiseDisjoint h).subset hsub,
    fun _ hT => isIncompressibleTorus_of_mem h (hsub hT), _, isCutAlong_of_collar hc h0 hcl, hpiece⟩

variable [IsManifold I ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A diffeomorphism carries an incompressible torus to an incompressible torus. -/
theorem isIncompressibleTorus_image (φ : M ≃ₘ⟮I, I⟯ N) (h : IsIncompressibleTorus I T) :
    IsIncompressibleTorus I (φ '' T) := by
  obtain ⟨⟨f, hf, rfl⟩, hinj⟩ := h
  exact ⟨⟨φ ∘ f, hf.diffeomorph_comp φ, range_comp φ f⟩, hinj.image φ.toHomeomorph⟩

/-- A diffeomorphism carries a torus decomposition to a torus decomposition. -/
theorem isTorusDecomposition_image (φ : M ≃ₘ⟮I, I⟯ N) (h : IsTorusDecomposition I 𝒯) :
    IsTorusDecomposition I (image φ '' 𝒯) := by
  obtain ⟨hfin, hdisj, htor, X, hcut, hpiece⟩ := h
  refine ⟨hfin.image _, ?_, ?_, φ.toHomeomorph '' X, ?_, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    exact (disjoint_image_iff φ.injective).2 (hdisj hA hB fun e => hne (e ▸ rfl))
  · rintro _ ⟨A, hA, rfl⟩
    exact isIncompressibleTorus_image φ (htor A hA)
  · rw [show ⋃₀ (image φ '' 𝒯) = φ.toHomeomorph '' ⋃₀ 𝒯 by simp [image_sUnion]]
    exact isCutAlong_image φ.toHomeomorph hcut
  · rintro _ ⟨x, hx, rfl⟩
    rw [← φ.toHomeomorph.image_connectedComponentIn hx]
    exact (hpiece x hx).imp (fun ⟨S⟩ => ⟨S.map (φ.toHomeomorph.image _)⟩)
      (isAtoroidal_congr (φ.toHomeomorph.image _))

/-- The tori of a decomposition of a 3-manifold miss the boundary: a neighbourhood of each of
them is a torus times the line. -/
theorem subset_interior_of_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] {𝒮 : Set (Set X)} {S : Set X}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒮) (hS : S ∈ 𝒮) : S ⊆ (𝓡∂ 3).interior X := by
  intro x hx
  obtain ⟨c, hc, h0, -⟩ := exists_collar h
  obtain ⟨φ⟩ := nonempty_homeomorph (isIncompressibleTorus_of_mem h hS)
  let j : Circle × Circle → ↥(⋃₀ 𝒮) := fun k => ⟨φ k, subset_sUnion_of_mem hS (φ k).2⟩
  have hjr : range j = (↑(⋃₀ (𝒮 \ {S})) : Set X)ᶜ.preimage Subtype.val := by
    ext ⟨y, B, hB, hyB⟩
    constructor
    · rintro ⟨k, hk⟩ ⟨B', hB', hy'⟩
      refine disjoint_left.1 (pairwiseDisjoint h hB'.1 hS hB'.2) hy' ?_
      exact congrArg Subtype.val hk ▸ (φ k).2
    · intro hy
      obtain rfl : B = S := by_contra fun hne => hy ⟨B, ⟨hB, hne⟩, hyB⟩
      exact ⟨φ.symm ⟨y, hyB⟩, Subtype.ext (by simp [j])⟩
  have hj : Topology.IsOpenEmbedding j := by
    have hjc : Continuous j := (continuous_subtype_val.comp φ.continuous).subtype_mk _
    refine ⟨(hjc.isClosedEmbedding fun a b e => φ.injective (Subtype.ext
      (congrArg (Subtype.val (p := (· ∈ ⋃₀ 𝒮))) e :))).isEmbedding, ?_⟩
    rw [hjr]
    exact ((finite h).sdiff.isCompact_sUnion fun B hB => isCompact
      (isIncompressibleTorus_of_mem h hB.1)).isClosed.isOpen_compl.preimage continuous_subtype_val
  by_contra hb
  rw [← ModelWithCorners.compl_boundary, Set.notMem_compl_iff,
    ← TopManifold.boundary_eq_modelBoundary] at hb
  let e : (Circle × Circle) × ℝ → X := fun p => c (j p.1, p.2)
  have he : e (φ.symm ⟨x, hx⟩, 0) = x := by simp [e, j, h0]
  rw [← he, TopManifold.mem_boundary_iff_of_isOpenEmbedding (f := e)
    (hc.comp (hj.prodMap .id))] at hb
  obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_prod (k := 2) (m := 1)
    (TopManifold.exists_chart_circle_prod_circle (φ.symm ⟨x, hx⟩))
    (⟨(EuclideanSpace.equiv (Fin 1) ℝ |>.toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ (0 : ℝ)⟩)
  exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ hb

end NormalSurfaces.TorusFamily
