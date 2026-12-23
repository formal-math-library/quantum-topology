import Canon.Lemmas.StatementNotions.PLPolytope.Cells
import Canon.Lemmas.StatementNotions.PLPolytope.Sweep

/-!
# The boundary of a polytope is glued from its facets

## Main results

* `PLBlob.Polytope.isDecomposition_facets`: the facets of a polytope are a gluing decomposition of
  its boundary.
-/

open Set PLTopology

noncomputable section

namespace PLBlob

namespace Polytope

variable {n k : ℕ} {P : Polytope n (k + 1)} {o u : Fin n → ℝ}
  {S : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)}

/-- A facet of a polytope. -/
def facet (h : IsFacetSystem P.carrier o S) (ho : o ∈ P.carrier) (l : S) : Polytope n k where
  carrier := {x ∈ P.carrier | l.1 x = 0}
  isPolytope := P.isPolytope.inter (isPolyhedron_hyperplane l.1)
  nonempty := let ⟨z, hz, hlz, _⟩ := h.exists_pos ho l.2; ⟨z, hz, hlz⟩
  finrank_eq := by
    have := h.finrank_facet ho l.2
    rw [P.finrank_eq] at this
    omega

theorem facet_subset_boundary (h : IsFacetSystem P.carrier o S) (ho : o ∈ P.carrier) (l : S) :
    (facet h ho l).carrier ⊆ boundarySet (k + 1) P.carrier := fun _ hx =>
  (h.mem_boundarySet_iff P.isPolytope ho P.finrank_eq hx.1).2 ⟨l.1, l.2, hx.2⟩

/-- The union of the facets in `T`. -/
def facetUnion (P : Polytope n k) (T : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) : Set (Fin n → ℝ) :=
  {x ∈ P.carrier | ∃ l ∈ T, l x = 0}

theorem isCompact_facetUnion (P : Polytope n k) (T : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    IsCompact (P.facetUnion T) := by
  have : P.facetUnion T = ⋃ l ∈ T, P.carrier ∩ {x | l x = 0} := by
    ext x
    simp [facetUnion]
  rw [this]
  exact T.finite_toSet.isCompact_biUnion fun l _ =>
    (P.isPolytope.inter (isPolyhedron_hyperplane l)).isCompact

/-- The facets before a given one are a gluing decomposition of their union. -/
theorem exists_isDecomposition_sweep {P : Polytope n (k + 2)} (h : IsFacetSystem P.carrier o S)
    (ho : o ∈ P.carrier) (hu : u ∈ vectorSpan ℝ P.carrier)
    (hinj : InjOn (fun l : (Fin n → ℝ) →ᵃ[ℝ] ℝ => l.linear u) S)
    (T : Finset ((Fin n → ℝ) →ᵃ[ℝ] ℝ)) :
    T ⊆ S → (∀ l ∈ T, ∀ m ∈ S, m.linear u < l.linear u → m ∈ T) → ∀ hT,
      ∃ (ι : Type) (_ : Finite ι) (g : ι → S)
        (hg : ∀ i, (facet h ho (g i)).carrier ⊆ P.facetUnion T),
        Function.Injective g ∧ (∀ l : S, l.1 ∈ T ↔ l ∈ range g) ∧
          IsDecomposition fun i => (inclusion (hg i) : (facet h ho (g i)).toManifold →
            (⟨n, _, P.isCompact_facetUnion T, hT⟩ : Manifold (k + 1))) := by
  classical
  induction T using Finset.induction_on_max_value fun l : (Fin n → ℝ) →ᵃ[ℝ] ℝ => l.linear u with
  | empty =>
    intro _ _ hT
    exact ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, by simp, _,
      fun i => i.elim, .homeo (.refl _), ⟨fun i => i.elim, fun x => x.1.elim,
        fun ⟨_, _, _, h, _⟩ => absurd h (Finset.notMem_empty _)⟩, fun i => i.elim⟩
  | insert a s has hs ih =>
    intro hTS hlow hT
    have haS : a ∈ S := hTS (Finset.mem_insert_self a s)
    have hsS : s ⊆ S := (Finset.subset_insert a s).trans hTS
    -- the facets in `s` are those before `a`
    have hsa (l : (Fin n → ℝ) →ᵃ[ℝ] ℝ) : l ∈ s ↔ l ∈ S ∧ l.linear u < a.linear u := by
      refine ⟨fun hl => ⟨hsS hl, (hs l hl).lt_of_ne fun h => has ?_⟩, fun hl => ?_⟩
      · exact hinj (hsS hl) haS h ▸ hl
      · exact (Finset.mem_insert.1 (hlow a (Finset.mem_insert_self a s) l hl.1 hl.2)).resolve_left
          fun h => hl.2.ne (by rw [h])
    have hsweep : P.facetUnion s = sweep P.carrier S u (a.linear u) := by
      ext x
      simp only [facetUnion, sweep, hsa, mem_ofPred_eq, and_assoc]
    have hs' : ∀ x ∈ P.facetUnion s, IsLocallyCube (k + 1) (P.facetUnion s) x := by
      rw [hsweep]
      exact fun x hx => h.isLocallyCube_sweep P.isPolytope ho P.finrank_eq hu hx
    obtain ⟨ι, _, g, hg, hginj, hgs, hdec⟩ := ih hsS (fun l hl m hm hml =>
      (hsa m).2 ⟨hm, hml.trans ((hsa l).1 hl).2⟩) hs'
    let A (b : Bool) : Set (Fin n → ℝ) := cond b (P.facetUnion s) {x ∈ P.carrier | a x = 0}
    let X (b : Bool) : Manifold (k + 1) :=
      { ambientDim := n
        carrier := A b
        isCompact := by
          cases b
          exacts [(facet h ho ⟨a, haS⟩).isPolytope.isCompact, P.isCompact_facetUnion s]
        isLocallyCube := by
          cases b
          exacts [(facet h ho ⟨a, haS⟩).toManifold.isLocallyCube, hs'] }
    have hAT (b) : A b ⊆ P.facetUnion (insert a s) := by
      cases b
      exacts [fun x hx => ⟨hx.1, a, Finset.mem_insert_self a s, hx.2⟩,
        fun x ⟨hx, l, hl, hlx⟩ => ⟨hx, l, Finset.mem_insert_of_mem hl, hlx⟩]
    have hp : IsDecomposition (X := X) (W := ⟨n, _, P.isCompact_facetUnion (insert a s), hT⟩)
        fun b => inclusion (hAT b) := by
      refine isDecomposition_of_isCover (N := ⟨n, {x ∈ P.carrier | a x = 0} ∩
        sweep P.carrier S u (a.linear u), ?_, fun x hx => h.isLocallyCube_seam P.isPolytope ho haS
          P.finrank_eq hu hx⟩) (isCover_inclusion (hAT true) (hAT false) ?_ ?_ ?_ ?_)
      · exact (facet h ho ⟨a, haS⟩).isPolytope.isCompact.inter (hsweep ▸ P.isCompact_facetUnion s)
      · rintro x ⟨hx, l, hl, hlx⟩
        rcases Finset.mem_insert.1 hl with rfl | hl
        exacts [.inr ⟨hx, hlx⟩, .inl ⟨hx, l, hl, hlx⟩]
      · exact fun x hx => ⟨hx.2, hsweep ▸ hx.1⟩
      · have := h.seam_subset_boundary_sweep P.isPolytope ho haS P.finrank_eq hu
        rwa [← hsweep] at this ⊢
      · exact h.seam_subset_boundary_facet P.isPolytope ho haS P.finrank_eq
    let κ (b : Bool) : Type := cond b ι Unit
    let gg : ∀ b, κ b → S := Bool.rec (fun _ => ⟨a, haS⟩) g
    have hgg : ∀ b i, (facet h ho (gg b i)).carrier ⊆ A b := Bool.rec (fun _ => subset_rfl) hg
    have hq : ∀ b, IsDecomposition (W := X b)
        fun i => (inclusion (hgg b i) : (facet h ho (gg b i)).toManifold → A b) :=
      Bool.rec (facet h ho ⟨a, haS⟩).isDecomposition_refl hdec
    have : ∀ b, Finite (κ b) :=
      Bool.rec (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite ι))
    have hga (i) : (g i).1 ≠ a := fun hi => has (hi ▸ (hgs (g i)).2 ⟨i, rfl⟩)
    refine ⟨Σ b, κ b, inferInstance, fun c => gg c.1 c.2,
      fun c => (hgg c.1 c.2).trans (hAT c.1), ?_, fun l => ?_, hp.comp hq⟩
    · rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hij
      · rfl
      · exact absurd (congrArg Subtype.val hij).symm (hga j)
      · exact absurd (congrArg Subtype.val hij) (hga i)
      · exact congrArg (Sigma.mk true) (hginj hij)
    · rw [Finset.mem_insert, hgs l]
      constructor
      · rintro (hl | ⟨i, rfl⟩)
        exacts [⟨⟨false, ()⟩, Subtype.ext hl.symm⟩, ⟨⟨true, i⟩, rfl⟩]
      · rintro ⟨⟨_ | _, i⟩, rfl⟩
        exacts [.inl rfl, .inr ⟨i, rfl⟩]

/-- The facets of a polytope are a gluing decomposition of its boundary. -/
theorem isDecomposition_facets (h : IsFacetSystem P.carrier o S) (ho : o ∈ P.carrier) :
    IsDecomposition fun l => (inclusion (facet_subset_boundary h ho l) :
      (facet h ho l).toManifold → P.toManifold.boundary) := by
  have hbd : P.facetUnion S = boundarySet (k + 1) P.carrier := by
    ext x
    refine ⟨fun hx => (h.mem_boundarySet_iff P.isPolytope ho P.finrank_eq hx.1).2 hx.2,
      fun hx => ?_⟩
    have hxP := boundarySet_subset _ hx
    exact ⟨hxP, (h.mem_boundarySet_iff P.isPolytope ho P.finrank_eq hxP).1 hx⟩
  obtain _ | k := k
  · have hdisj : IsDisjointUnion fun l => (inclusion (facet_subset_boundary h ho l) :
        (facet h ho l).toManifold → P.toManifold.boundary) := by
      refine ⟨fun l => isPL_inclusion _, ?_, ?_⟩
      · rintro ⟨l, x⟩ ⟨m, y⟩ hxy
        have hxy : x.1 = y.1 := congrArg Subtype.val hxy
        obtain rfl : m = l := by
          by_contra hml
          obtain ⟨z, hz, hlz, hmz⟩ := h.exists_pos ho l.2
          have hxz : x.1 = z := (facet h ho l).subsingleton x.2 ⟨hz, hlz⟩
          exact (hmz m.1 m.2 fun h => hml (Subtype.ext h)).ne' (hxz ▸ hxy ▸ y.2.2)
        rw [Subtype.ext hxy]
      · rintro ⟨x, hx⟩
        obtain ⟨hxP, l, hl, hlx⟩ := hbd.symm.subset hx
        exact ⟨⟨⟨l, hl⟩, ⟨x, hxP, hlx⟩⟩, rfl⟩
    exact ⟨_, _, .homeo (.refl _), hdisj, fun _ _ => rfl⟩
  · obtain ⟨u, hu, hinj⟩ := h.exists_injOn ho
    have hS : ∀ x ∈ P.facetUnion S, IsLocallyCube (k + 1) (P.facetUnion S) x :=
      hbd ▸ P.toManifold.boundary.isLocallyCube
    obtain ⟨ι, _, g, hg, hginj, hgS, hdec⟩ := exists_isDecomposition_sweep h ho hu hinj S
      subset_rfl (fun _ _ m hm _ => hm) hS
    let e' : Manifold.Homeo (⟨n, _, P.isCompact_facetUnion S, hS⟩ : Manifold (k + 1))
      P.toManifold.boundary := PLHomeo.ofEq hbd
    have hdec' := hdec.isGluingMap_comp (isGluingMap_homeo e')
    let e : ι ≃ S := .ofBijective g ⟨hginj, fun l => (hgS l).1 l.2⟩
    have hdec'' := hdec'.comp_equiv e.symm
    have key (f : S → S) (hf : f = fun l => g (e.symm l)) :
        IsDecomposition fun l => (inclusion (facet_subset_boundary h ho (f l)) :
          (facet h ho (f l)).toManifold → P.toManifold.boundary) := by
      subst hf
      exact hdec''
    exact key id (funext fun l => (e.apply_symm_apply l).symm)

end Polytope

end PLBlob

end
