import Canon.Lemmas.Published5.CoordinateSequence
import Canon.Lemmas.Published5.QuantumConjugation

/-!
# Laurent polynomials in the cluster coordinates of a seed

The coordinates of an ideal triangulation without self-folded triangles are the quantum cluster
coordinates of a seed. Sequences of mutations lead to further seeds, whose coordinates are elements
of the fraction algebra of the triangulation.

## Main definitions

* `Published5.seedCoordinate κ T ks`: the coordinates after the mutations `ks`.
* `Published5.seedLaurent κ T ks`: the Laurent polynomials in these coordinates.
-/

open MulOpposite Skein Skein.QuantumTorus FareySet FareySet.IdealTriangulation

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R]

/-- The cluster coordinates of the seed to which the mutations `ks` lead from the triangulation `T`,
as elements of the fraction algebra of `T`. -/
def seedCoordinate (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (ks : List {i // T.IsInnerEdge i})
    (i : {i // T.IsInnerEdge i}) : T.InnerFractionAlgebra R κ :=
  Cluster.coordinatesAlong (algebraMap R _ (κ⁻¹ : Rˣ)) (fun j k => (T.adjacency j.1 k.1 : ℚ))
    (fun j => T.innerFractionGen κ j.1 j.2) ks i

/-- The Laurent polynomials in these coordinates. -/
def seedLaurent (κ : Rˣ) (T : IdealTriangulation G p cusp ι) (ks : List {i // T.IsInnerEdge i}) :
    Subalgebra R (T.InnerFractionAlgebra R κ) :=
  Algebra.adjoin R {x | ∃ i, x = seedCoordinate κ T ks i ∨ x⁻¹ = seedCoordinate κ T ks i}

variable {κ : Rˣ}

/-- The edge form on the generators is the adjacency matrix. -/
theorem edgeFormInner_single (T : IdealTriangulation G p cusp ι) (i j : {i // T.IsInnerEdge i}) :
    T.edgeFormInner (Pi.single i 1) (Pi.single j 1) = T.adjacency i.1 j.1 := by
  have := T.isFareyAction
  rw [edgeFormInner_apply, innerExtend_single, innerExtend_single, edgeForm_single_single]

/-- The coordinates of a seed are the images of the generators of a quantum torus under an
isomorphism of skew fields. It commutes with the conjugations, and its values at the central
monomials are the central monomials. -/
theorem exists_algEquiv_seedCoordinate (T : IdealTriangulation G p cusp ι)
    (ks : List {i // T.IsInnerEdge i}) :
    ∃ (ω : ({i // T.IsInnerEdge i} → ℤ) →+ ({i // T.IsInnerEdge i} → ℤ) →+ ℤ)
      (hω : ∀ x, ω x x = 0) (g : FractionField R κ ω ≃ₐ[R] T.InnerFractionAlgebra R κ),
      (∀ i, g (toFractionField κ ω (e κ ω (Pi.single i 1))) = seedCoordinate κ T ks i) ∧
      (∀ (σ : R →+* R) (hσσ : Function.Involutive σ) (hσ : σ (κ : R) = ((κ⁻¹ : Rˣ) : R)) (x),
        innerConj hσσ hσ T (g x) =
          op (g (unop (FractionField.antiHom σ hσσ.injective hσ hω x)))) ∧
      ∀ v, (∀ w, T.edgeFormInner v w = 0) → ∃ v', g (toFractionField κ ω (e κ ω v')) =
        toFractionField κ T.edgeFormInner (e κ T.edgeFormInner v) := by
  obtain ⟨ω, hω, g, h₁, h₂, h₃⟩ :=
    exists_algEquiv_coordinatesAlong (R := R) (κ := κ) T.edgeFormInner_self ks
  simp only [edgeFormInner_single] at h₁
  refine ⟨ω, hω, g, h₁, fun σ hσσ hσ x => h₂ σ hσσ.injective hσ x, fun v hv => ?_⟩
  obtain ⟨v', -, hv'⟩ := h₃ v hv
  exact ⟨v', hv'⟩

/-- The Laurent polynomials in the coordinates of a seed are the image of that quantum torus. -/
theorem seedLaurent_eq_range {T : IdealTriangulation G p cusp ι} {ks : List {i // T.IsInnerEdge i}}
    {ω : ({i // T.IsInnerEdge i} → ℤ) →+ ({i // T.IsInnerEdge i} → ℤ) →+ ℤ}
    (hω : ∀ x, ω x x = 0) {g : FractionField R κ ω →ₐ[R] T.InnerFractionAlgebra R κ}
    (hg : ∀ i, g (toFractionField κ ω (e κ ω (Pi.single i 1))) = seedCoordinate κ T ks i) :
    seedLaurent κ T ks = (g.comp (toFractionField κ ω)).range := by
  rw [range_comp_toFractionField hω, seedLaurent]
  simp only [hg]

/-- Without mutations these are the Laurent polynomials in the coordinates of the triangulation. -/
theorem seedLaurent_nil (T : IdealTriangulation G p cusp ι) :
    seedLaurent κ T [] = (toFractionField κ T.edgeFormInner).range :=
  seedLaurent_eq_range (g := AlgHom.id R (FractionField R κ T.edgeFormInner)) T.edgeFormInner_self
    fun _ => rfl

/-- The conjugate of a Laurent polynomial in the coordinates of a seed is one. -/
theorem innerConj_mem_seedLaurent {σ : R →+* R} (hσσ : Function.Involutive σ)
    (hσ : σ (κ : R) = ((κ⁻¹ : Rˣ) : R)) {T : IdealTriangulation G p cusp ι}
    {ks : List {i // T.IsInnerEdge i}} {x : T.InnerFractionAlgebra R κ}
    (hx : x ∈ seedLaurent κ T ks) : unop (innerConj hσσ hσ T x) ∈ seedLaurent κ T ks := by
  obtain ⟨ω, hω, g, h₁, h₂, -⟩ := exists_algEquiv_seedCoordinate (R := R) (κ := κ) T ks
  rw [seedLaurent_eq_range (g := (g : _ →ₐ[R] _)) hω h₁] at hx ⊢
  obtain ⟨a, rfl⟩ := hx
  refine ⟨_, (congrArg g (congrArg unop (antiHom_toFractionField hσσ.injective hσ hω a))).symm.trans
    (congrArg unop (h₂ σ hσσ hσ _)).symm⟩

/-- A homomorphism that sends coordinates to coordinates sends Laurent polynomials to Laurent
polynomials. -/
theorem apply_mem_seedLaurent_of_forall {T T' : IdealTriangulation G p cusp ι}
    {ks : List {i // T.IsInnerEdge i}} {ks' : List {i // T'.IsInnerEdge i}}
    {f : T.InnerFractionAlgebra R κ →ₐ[R] T'.InnerFractionAlgebra R κ}
    (h : ∀ i, ∃ j, f (seedCoordinate κ T ks i) = seedCoordinate κ T' ks' j)
    {x : T.InnerFractionAlgebra R κ} (hx : x ∈ seedLaurent κ T ks) :
    f x ∈ seedLaurent κ T' ks' := by
  refine (Algebra.adjoin_le ?_ : seedLaurent κ T ks ≤ (seedLaurent κ T' ks').comap f) hx
  rintro y ⟨i, hy⟩
  obtain ⟨j, hj⟩ := h i
  rcases hy with rfl | hy
  · exact Algebra.subset_adjoin ⟨j, Or.inl hj⟩
  · exact Algebra.subset_adjoin ⟨j, Or.inr ((map_inv₀ f y).symm.trans ((congrArg f hy).trans hj))⟩

/-- Let `f` send the coordinates of `T` to those of `T'`, for a bijection of the inner edges that
matches the adjacency matrices. If `x` is a Laurent polynomial in the coordinates of every seed to
which mutations lead from `T`, then so is `f x` for `T'`. -/
theorem apply_mem_seedLaurent {T T' : IdealTriangulation G p cusp ι}
    {τ : {i // T.IsInnerEdge i} ≃ {i // T'.IsInnerEdge i}}
    (hτ : ∀ i j, T'.adjacency (τ i).1 (τ j).1 = T.adjacency i.1 j.1)
    {f : T.InnerFractionAlgebra R κ →ₐ[R] T'.InnerFractionAlgebra R κ}
    (hf : ∀ i, f (T.innerFractionGen κ i.1 i.2) = T'.innerFractionGen κ (τ i).1 (τ i).2)
    {x : T.InnerFractionAlgebra R κ} (hx : ∀ ks, x ∈ seedLaurent κ T ks)
    (ks : List {i // T'.IsInnerEdge i}) : f x ∈ seedLaurent κ T' ks := by
  refine apply_mem_seedLaurent_of_forall (fun i => ⟨τ i, ?_⟩) (hx (ks.map τ.symm))
  have h1 := map_coordinatesAlong (f : T.InnerFractionAlgebra R κ →+* T'.InnerFractionAlgebra R κ)
    (algebraMap R _ (κ⁻¹ : Rˣ)) (fun j k => (T.adjacency j.1 k.1 : ℚ))
    (fun j => T.innerFractionGen κ j.1 j.2) (ks.map τ.symm) i
  have h2 := coordinatesAlong_comp (algebraMap R (T'.InnerFractionAlgebra R κ) (κ⁻¹ : Rˣ))
    (fun j k => (T'.adjacency j.1 k.1 : ℚ)) (fun j => T'.innerFractionGen κ j.1 j.2) τ.injective
    (ks.map τ.symm) i
  simp only [hτ, ← hf, List.map_map, Equiv.self_comp_symm, List.map_id] at h2
  exact (h1.trans (congrArg (fun q => Cluster.coordinatesAlong q _ _ _ i) (f.commutes _))).trans h2

/-- A central monomial is a Laurent polynomial in the coordinates of every seed. -/
theorem toFractionField_e_mem_seedLaurent {T : IdealTriangulation G p cusp ι}
    {v : {i // T.IsInnerEdge i} → ℤ} (hv : ∀ w, T.edgeFormInner v w = 0)
    (ks : List {i // T.IsInnerEdge i}) :
    toFractionField κ T.edgeFormInner (e κ T.edgeFormInner v) ∈ seedLaurent κ T ks := by
  obtain ⟨ω, hω, g, h₁, -, h₃⟩ := exists_algEquiv_seedCoordinate (R := R) (κ := κ) T ks
  rw [seedLaurent_eq_range (g := (g : _ →ₐ[R] _)) hω h₁]
  obtain ⟨v', hv'⟩ := h₃ v hv
  exact ⟨_, hv'⟩

/-- If the coordinates of a triangulation commute, the Laurent polynomials in them are Laurent
polynomials in the coordinates of every seed. -/
theorem toFractionField_mem_seedLaurent {T : IdealTriangulation G p cusp ι}
    (h : ∀ i j, T.adjacency i j = 0) (a : T.InnerChekhovFock R κ)
    (ks : List {i // T.IsInnerEdge i}) :
    toFractionField κ T.edgeFormInner a ∈ seedLaurent κ T ks := by
  have ha : a ∈ Submodule.span R (Set.range (e κ T.edgeFormInner)) := by
    rw [span_e]
    trivial
  refine (Submodule.span_le (p := (seedLaurent κ T ks).toSubmodule.comap
    (toFractionField κ T.edgeFormInner).toLinearMap)).2 ?_ ha
  rintro _ ⟨v, rfl⟩
  refine toFractionField_e_mem_seedLaurent (fun w => ?_) ks
  rw [edgeFormInner_apply, edgeForm_apply]
  simp [h]

end Published5

end
