import Canon.Other.Proofs.Lemmas.LinkHomology.MovieMaps
import Canon.Other.Proofs.LinkHomology.Khovanov.MovieHomology

/-!
# Existence and uniqueness of the map on homology of a representation

A representation whose degree is the Euler characteristic of its surface induces exactly one map
on the Khovanov homology of chosen diagrams of the two ends.
-/

noncomputable section

namespace Canon.LinkCobordism.Representation

open LinkHomology

variable {R : Type*} [CommRing R] {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁}
  {D₀ D₁ : LinkDiagram} {V₀ : D₀.Drawing L₀} {V₁ : D₁.Drawing L₁}

/-- A representation whose degree is the Euler characteristic of its surface induces a map on
the homology of any diagrams of the ends. -/
theorem exists_isHomologyMap (J : S.Representation)
    (hd : J.movie.degree = eulerCharacteristic S.carrier) :
    ∃ θ, J.IsHomologyMap R V₀ V₁ θ := by
  obtain ⟨e₀, he₀⟩ := V₀.exists_isMatched J.firstDrawing
  obtain ⟨e₁, he₁⟩ := V₁.exists_isMatched J.lastDrawing
  obtain ⟨φ, hφ⟩ := J.movie.exists_isMovieMap R
  have h := hφ.isKhovanovChainMap
  rw [hd] at h
  have hd₀ : IsKhovanovChainMap R D₀ J.first 0 (relabelChains R e₀) :=
    isKhovanovChainMap_relabelChains e₀ V₀.isPlanar J.firstDrawing.isPlanar
  have hd₁ : IsKhovanovChainMap R D₁ J.last 0 (relabelChains R e₁) :=
    isKhovanovChainMap_relabelChains e₁ V₁.isPlanar J.lastDrawing.isPlanar
  set ψ := (relabelEquiv (R := R) e₁).symm.toLinearMap ∘ₗ φ ∘ₗ relabelChains R e₀ with hψ
  have hmem : ∀ i j, ∀ v ∈ khovanovCycles R D₀ i j,
      ψ v ∈ khovanovCycles R D₁ i (j + eulerCharacteristic S.carrier) := fun i j v hv =>
    symm_mem_khovanovCycles e₁ V₁.isPlanar J.lastDrawing.isPlanar
      (h.mem_cycles (by simpa using hd₀.mem_cycles hv))
  have hbd : ∀ i j, ∀ v ∈ khovanovBoundaries R D₀ i j,
      ψ v ∈ khovanovBoundaries R D₁ i (j + eulerCharacteristic S.carrier) := by
    rintro i j _ ⟨x, hx, rfl⟩
    refine ⟨ψ x, ?_, (relabelEquiv (R := R) e₁).injective ?_⟩
    · exact fun g hg => (symm_mem_khovanovChains e₁
        (h.mem_chains (by simpa using hd₀.mem_chains hx))) g hg
    · rw [relabelEquiv_apply, ← hd₁.differential_apply, ← relabelEquiv_apply]
      simp [hψ, h.differential_apply, hd₀.differential_apply]
  refine ⟨fun i j => Submodule.mapQ _ _ (ψ.restrict fun _ hv => hmem i j _ hv)
      fun v hv => hbd i j v.1 hv, e₀, e₁, φ, he₀, he₁, hφ, fun i j v =>
    ⟨⟨ψ v.1, hmem i j _ v.2⟩, ?_, rfl⟩⟩
  rw [← relabelEquiv_apply]
  simp [hψ]

/-- A representation induces at most one map on homology. -/
theorem IsHomologyMap.unique {J : S.Representation} {θ θ' : _}
    (hd : J.movie.degree = eulerCharacteristic S.carrier)
    (h : J.IsHomologyMap R V₀ V₁ θ) (h' : J.IsHomologyMap R V₀ V₁ θ') : θ = θ' := by
  obtain ⟨e₀, e₁, φ, he₀, he₁, hφ, h⟩ := h
  obtain ⟨e₀', e₁', φ', he₀', he₁', hφ', h'⟩ := h'
  have k₀ : e₀ = e₀' := LinkDiagram.Drawing.relabelling_eq_of_isMatched he₀ he₀'
  have k₁ : e₁ = e₁' := LinkDiagram.Drawing.relabelling_eq_of_isMatched he₁ he₁'
  subst k₀ k₁
  funext i j
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw, hθ⟩ := h i j v
  obtain ⟨w', hw', hθ'⟩ := h' i j v
  rw [hθ, hθ', Submodule.Quotient.eq]
  have hd₁ : IsKhovanovChainMap R D₁ J.last 0 (relabelChains R e₁) :=
    isKhovanovChainMap_relabelChains e₁ V₁.isPlanar J.lastDrawing.isPlanar
  have hb := hφ.sub_mem_boundaries hφ' (i := i) (j := j)
    (by simpa using (isKhovanovChainMap_relabelChains e₀ V₀.isPlanar
      J.firstDrawing.isPlanar).mem_cycles v.2)
  rw [hd, ← hw, ← hw'] at hb
  obtain ⟨y, hy, hyeq⟩ := hb
  refine ⟨(relabelEquiv (R := R) e₁).symm y, fun g hg => symm_mem_khovanovChains e₁ hy g hg,
    (relabelEquiv (R := R) e₁).injective ?_⟩
  rw [relabelEquiv_apply, ← hd₁.differential_apply, ← relabelEquiv_apply,
    LinearEquiv.apply_symm_apply, hyeq]
  simp [relabelEquiv_apply, map_sub]

end Canon.LinkCobordism.Representation

end
