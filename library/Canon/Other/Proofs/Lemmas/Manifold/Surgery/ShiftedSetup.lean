import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AdaptedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorrespondsFlags

/-!
# The triangulation and the shifts at a surgery and a link off it

Thinned new solid tori of a surgery and thin tubes of a link in its exterior have their cores
carried onto full subcomplexes of a triangulation with small stars about them, by a shift of all
the tubes and by one of the tori alone. A field with the Euler structure of given cells has the
transported one on this triangulation and on its subdivision along flags.

## Main definitions

* `Canon.Link.IsShiftedSetup`

## Main results

* `Canon.Link.HasCharge.exists_shiftedSetup`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff NNReal
open Canon.SolidTorusCore

namespace Canon.Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L U : Link}

/-- The cores of the tori thinned by `δ` and of the tubes `τU` are shifted along profiles onto the
full subcomplexes on the `Q a`, which have their stars inside the shifted tubes, by `h`; the map
`g` shifts the tori alone. Off the cores moved both are local diffeomorphisms, and `g` agrees
outside each neighbourhood of the cores with a map isotopic to the identity. -/
structure IsShiftedSetup (δ : Fin L.numComponents → ℝ) (ψ : SphereThree → M)
    (σ : Fin L.numComponents → ℝ × ℂ → M)
    (τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (T : SmoothTriangulation 3 M)
    (Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices))
    (f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ))
    (c : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ) (h g : M ≃ₜ M) : Prop where
  pos : ∀ i, 0 < δ i
  le_one : ∀ i, δ i ≤ 1
  isOpenTubeFamily : U.IsOpenTubeFamily τU
  notMem_sphereImage : ∀ j q, toSphereThree (τU j q) ∉ L.sphereImage
  eq_imp : ∀ a b x y, coresLinkTubes δ ψ σ τU a x = coresLinkTubes δ ψ σ τU b y →
    a = b ∧ y.2 = x.2 ∧ ∃ m : ℤ, y.1 = x.1 + m
  profile : ∀ a, IsSectionProfile (f a) (c a) ∧ Periodic (f a) 1 ∧ LipschitzWith 1 (f a) ∧
    ∀ t, ‖f a t‖ ≤ 1 / 4
  apply_tube : ∀ a t z, h (coresLinkTubes δ ψ σ τU a (t, z)) =
    coresLinkTubes δ ψ σ τU a (t, z + c a (‖z‖, t))
  apply_of_notMem : ∀ x, (∀ a (q : ℝ × ℂ), ‖q.2‖ < 1 → coresLinkTubes δ ψ σ τU a q ≠ x) → h x = x
  isLocalDiffeomorphAt : ∀ x, (∀ a t, coresLinkTubes δ ψ σ τU a (t, 0) ≠ x) →
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x
  homotopic : (h : C(M, M)).Homotopic (ContinuousMap.id M)
  image_core : ∀ i, h '' range (fun t => σ i (t, 0)) = T.simplex (Q (Sum.inl i))
  image_link : ∀ j, h '' range (fun t => ψ (toSphereThree (U.curve j t))) =
    T.simplex (Q (Sum.inr j))
  simplex_biUnion : T.simplex (Finset.univ.biUnion Q) = ⋃ a, T.simplex (Q a)
  exists_subset : ∀ t ∈ T.complex.faces, t ⊆ Finset.univ.biUnion Q → ∃ a, t ⊆ Q a
  star_subset : ∀ a, ∀ t ∈ T.complex.faces, (T.simplex t ∩ T.simplex (Q a)).Nonempty →
    T.simplex t ⊆ h '' range (coresLinkTubes δ ψ σ τU a)
  tori_apply_tube : ∀ i t z, g (σ i (t, squeeze (δ i) z)) =
    σ i (t, squeeze (δ i) (z + c (Sum.inl i) (‖z‖, t)))
  tori_apply_of_notMem : ∀ x, (∀ i (q : ℝ × ℂ), ‖q.2‖ < 1 → σ i (q.1, squeeze (δ i) q.2) ≠ x) → g x
      = x
  tori_isLocalDiffeomorphAt : ∀ x, (∀ i t, σ i (t, 0) ≠ x) →
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x
  tori_homotopic : (g : C(M, M)).Homotopic (ContinuousMap.id M)
  tori_stage : ∀ N : Set M, IsOpen N → (∀ i t, σ i (t, 0) ∈ N) →
    ∃ H : M → M,
      IsIsotopicToIdIn (𝓡 3) (⋃ i, (fun q : ℝ × ℂ => σ i (q.1, squeeze (δ i) q.2)) ''
          {q : ℝ × ℂ | ‖q.2‖ ≤ 1}) H ∧
        EqOn H g Nᶜ ∧ H '' N = g '' N ∧
        (∀ i (q : ℝ × ℂ), ∃ z : ℂ,
          H (σ i (q.1, squeeze (δ i) q.2)) = σ i (q.1, squeeze (δ i) z)) ∧
        ∀ x, (∀ i (q : ℝ × ℂ), ‖q.2‖ < 1 → σ i (q.1, squeeze (δ i) q.2) ≠ x) → H x = x

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [CWComplex (univ : Set M)] [RelCWComplex.Finite (univ : Set M)]
  {o : ManifoldOrientation (𝓡 3) M} {T₀ : SmoothTriangulation 3 M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- A surgery with a charge and a link off it have a setup on a subdivision of any triangulation
whose cells are the given ones and on which, and on whose subdivision along flags, the field has
the transported Euler structure. -/
theorem HasCharge.exists_shiftedSetup {u : NonsingularVectorField 3 M}
    {k : Fin L.numComponents → ℤ} {e : EulerStructure M} (hu : T₀.Corresponds e u)
    (hk : L.HasCharge o τ ψ σ u k) (U : Link) (hUL : Disjoint U.image L.image) :
    ∃ (δ : Fin L.numComponents → ℝ)
      (τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (T : SmoothTriangulation 3 M) (X : CellularSubdivision M)
      (Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices))
      (f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ))
      (c : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ) (h g : M ≃ₜ M)
      (T' : SmoothTriangulation 3 M) (X' : CellularSubdivision M)
      (F : Fin T'.numVertices → Finset (Fin T.numVertices)),
      L.HasCharge o (fun i q => τ i (q.1, squeeze (δ i) q.2)) ψ
        (fun i q => σ i (q.1, squeeze (δ i) q.2)) u k ∧
      IsShiftedSetup δ ψ σ τU T Q f c h g ∧
      (letI := X.cw; T.IsBarycentricCellStructure) ∧
      @SmoothTriangulation.Corresponds 3 M _ _ _ _ T X.cw X.finite_space (X.eulerEquiv e) u ∧
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      @SmoothTriangulation.Corresponds 3 M _ _ _ _ T' X'.cw X'.finite_space (X'.eulerEquiv e) u ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) =
            ∑ v, (x : Fin T'.numVertices → ℝ) v • simplexBarycentre (F v) ∧
          T'.homeo x = T.homeo y) ∧
      (∀ v, (F v).Nonempty) ∧ Injective F ∧ range F = T.complex.faces ∧
      (∀ s, s ∈ T'.complex.faces ↔ s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v) ∧
      ∀ P : Finset (Fin T.numVertices),
        T'.simplex (Finset.univ.filter fun v => F v ⊆ P) = T.simplex P := by
  have : IsManifold (𝓡 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨δ, τU, T₁, X₁, p, h, Q₁, f, c, hδ, hδ₁, hτU, hoff, hk', hinj, hbar, hp, hhom, hprof,
    hform, hfix, hloc, -, hcore, hlink, -, -, -⟩ := hk.exists_adaptedSetup T₀ hu.1.1 U hUL
  have g' := hk'.1
  -- the shift of the tori alone
  obtain ⟨g, hghom, hgform, -, hgfix, hgloc, hgnear⟩ :=
    exists_smoothShift g'.solid_localDiffeomorph g'.solid_periodic
      (fun i j a b e => by
        obtain ⟨rfl, hz, hm⟩ := g'.solid_eq_imp e
        exact ⟨rfl, hz, hm⟩) fun i => (hprof (Sum.inl i)).1
  have hd : ∀ a q, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (coresLinkTubes δ ψ σ τU a) q := by
    rintro (i | j) q
    · exact g'.solid_localDiffeomorph i q
    · exact ((hτU.isLocalDiffeomorphAt j q).comp
        (hg := CircleSurgery.isLocalDiffeomorphAt_toSphereThree _)).comp
        (hg := g'.exterior_localDiffeomorph _ (hoff j q))
  -- the subdivision with small stars and its flags
  obtain ⟨T, X, Q, T', X', F, hX, hXu, hset, hunion, hface, hstar, hX', hX'u, hflags⟩ :=
    hu.exists_neighbourhood_flags X₁ hbar hp Q₁
      (fun a => h '' range (coresLinkTubes δ ψ σ τU a))
      (fun a => h.isOpenMap _
        (IsLocalDiffeomorph.isOpenMap (f := coresLinkTubes δ ψ σ τU a) (hd a)).isOpen_range)
      fun a => by
        rcases a with i | j
        · rw [← hcore i]
          refine image_mono (range_subset_iff.2 fun t => ⟨(t, 0), ?_⟩)
          simp only [coresLinkTubes, Sum.elim_inl, squeeze_zero]
        · rw [← hlink j]
          refine image_mono (range_subset_iff.2 fun t => ⟨(t, 0), ?_⟩)
          simp only [coresLinkTubes, Sum.elim_inr, hτU.core]
  refine ⟨δ, τU, T, X, Q, f, c, h, g, T', X', F, hk', ?_, hX, hXu, hX', hX'u, hflags⟩
  exact
    { pos := hδ, le_one := hδ₁, isOpenTubeFamily := hτU, notMem_sphereImage := hoff
      eq_imp := hinj, profile := hprof, apply_tube := hform, apply_of_notMem := hfix
      isLocalDiffeomorphAt := hloc, homotopic := hhom
      image_core := fun i => (hcore i).trans (hset _).symm
      image_link := fun j => (hlink j).trans (hset _).symm
      simplex_biUnion := hunion, exists_subset := hface, star_subset := hstar
      tori_apply_tube := hgform, tori_apply_of_notMem := hgfix
      tori_isLocalDiffeomorphAt := fun x hx => hgloc x fun i t => by
        simpa [squeeze_zero] using hx i t
      tori_homotopic := hghom
      tori_stage := fun N hN hm => hgnear N hN fun i t => by simpa [squeeze_zero] using hm i t }

end Canon.Link
