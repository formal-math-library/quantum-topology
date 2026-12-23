/-
A function in general position on the double of a listed manifold.
-/
import Canon.Manifold3.Hierarchy.Proofs.First.SeamLevel

/-!
# A position in the double

The level around the boundary, read on both copies of a listed manifold in a double gluing, is in
general position to the tetrahedra.  Its zeros are two copies of the zeros in the manifold, so
they are injective in the double and have an obstructed homomorphism.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_seamPosition`
-/

open Set Function Topology Metric
open NormalSurfaces.Retriangulate TetrahedralGluing
open Canon (IsOrientableManifold manifoldBoundary)

namespace NormalSurfaces.Haken.Hierarchy

/-- A loop in the zeros of a function pulled back by a fold stays in the copy where it starts, so
the fold keeps it injective. -/
theorem isPi1Injective_of_sections {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
    [T2Space D] [CompactSpace X] (fold : C(D, X)) (i : Bool → C(X, D))
    (hsec : ∀ b x, fold (i b x) = x) (hcov : ∀ y, ∃ b x, i b x = y) {Z : Set X}
    (hdisj : ∀ x ∈ Z, ∀ x', i true x ≠ i false x') (hZ : Manifold3.IsPi1Injective Z) :
    Manifold3.IsPi1Injective (fold ⁻¹' Z) := by
  intro y
  obtain ⟨b, x, hbx⟩ := hcov y
  have hcl : ∀ b, IsClosed (range (i b)) := fun b => (isCompact_range (i b).continuous).isClosed
  let F : C(fold ⁻¹' Z, Z) :=
    ⟨fun y => ⟨fold y, y.2⟩, (fold.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let J : C(Z, fold ⁻¹' Z) :=
    ⟨fun z => ⟨i b z, show fold (i b z) ∈ Z by rw [hsec]; exact z.2⟩,
      ((i b).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hexcl : ∀ y : fold ⁻¹' Z, (y : D) ∈ range (i b) → (y : D) ∉ range (i (!b)) := by
    rintro y ⟨u, hu⟩ ⟨u', hu'⟩
    have hmem : u ∈ Z := by rw [← hsec b u, hu]; exact y.2
    have hmem' : u' ∈ Z := by rw [← hsec (!b) u', hu']; exact y.2
    cases b with
    | false => exact hdisj u' hmem' u (hu'.trans hu.symm)
    | true => exact hdisj u hmem u' (hu.trans hu'.symm)
  -- a loop at the point stays in its copy
  have hstay : ∀ l : Path y y, ∀ θ, i b (fold (l θ)) = l θ := fun l => by
    have hclopen : IsClopen {θ | (l θ : D) ∈ range (i b)} := by
      have hc : Continuous fun θ => (l θ : D) := continuous_subtype_val.comp l.continuous
      refine ⟨(hcl b).preimage hc, ?_⟩
      have e : {θ | (l θ : D) ∈ range (i b)} = {θ | (l θ : D) ∈ range (i (!b))}ᶜ := by
        ext θ
        refine ⟨hexcl _, fun h => ?_⟩
        obtain ⟨b', x', hx'⟩ := hcov (l θ)
        obtain rfl : b' = b := by
          cases b' <;> cases b <;> first | rfl | exact absurd ⟨x', hx'⟩ h
        exact ⟨x', hx'⟩
      rw [e]
      exact ((hcl (!b)).preimage hc).isOpen_compl
    have huniv := hclopen.eq_univ ⟨0, show (l 0 : D) ∈ range (i b) from ⟨x, by rw [l.source, hbx]⟩⟩
    intro θ
    obtain ⟨u, hu⟩ : (l θ : D) ∈ range (i b) := huniv.ge (mem_univ θ)
    rw [← hu, hsec]
  have hy : J (F y) = y := Subtype.ext (by
    show i b (fold y) = _
    rw [← hbx, hsec])
  have hleft : ∀ a, FundamentalGroup.mapOfEq J hy (FundamentalGroup.map F y a) = a := fun a => by
    obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    rw [show a = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) from hl.symm]
    change FundamentalGroup.mapOfEq J hy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (l.map F.continuous))) = _
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)
    ext θ
    exact hstay l θ
  intro a a' h
  have h' : FundamentalGroup.map
      (fold.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(fold ⁻¹' Z, D))) y a =
      FundamentalGroup.map
        (fold.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(fold ⁻¹' Z, D))) y a' :=
    (FundamentalGroup.map_comp_apply fold _ y a).trans
      ((congrArg _ h).trans (FundamentalGroup.map_comp_apply fold _ y a').symm)
  have key : ∀ a, FundamentalGroup.map
      (fold.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(fold ⁻¹' Z, D))) y a =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X)) (F y)
        (FundamentalGroup.map F y a) := fun a =>
    FundamentalGroup.map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(Z, X)) F y a
  rw [← hleft a, ← hleft a', hZ (F y) ((key a).symm.trans (h'.trans (key a')))]

variable {c : ℕ × List (List ℕ)} {m : ℕ} {V : Fin m → Fin 4 → Fin (c.1 + 1)}

/-- **The double of a listed manifold with injective boundary has a function in general position
to its tetrahedra, negative over the boundary, with injective, locally path connected zeros that
have an obstructed homomorphism.** -/
theorem exists_seamPosition (hV : ∀ t, Injective (V t))
    (hspace : Manifold3.tetrahedraSpace c =
      ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ)
    (hor : IsOrientableManifold 3 (Manifold3.tetrahedraSpace c))
    (hne : (manifoldBoundary 3 (Manifold3.tetrahedraSpace c)).Nonempty)
    (hinj : Manifold3.IsPi1Injective (manifoldBoundary 3 (Manifold3.tetrahedraSpace c)))
    (hsph : ∀ x ∈ manifoldBoundary 3 (Manifold3.tetrahedraSpace c),
      IsEmpty (connectedComponentIn (manifoldBoundary 3 (Manifold3.tetrahedraSpace c)) x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (g : TetrahedralGluing (Fin (m + m))) [T2Space g.space]
    (fold : C(g.space, Manifold3.tetrahedraSpace c))
    (i₀ i₁ : C(Manifold3.tetrahedraSpace c, g.space))
    (hplace : ∀ t z, (fold (Quot.mk g.Glued ⟨Fin.castAdd m t, z⟩) : Fin (c.1 + 1) → ℝ) =
        placeMap V t z ∧
      (fold (Quot.mk g.Glued ⟨Fin.natAdd m t, z⟩) : Fin (c.1 + 1) → ℝ) = placeMap V t z)
    (hsec : ∀ x, fold (i₀ x) = x ∧ fold (i₁ x) = x) (hcov : range i₀ ∪ range i₁ = univ)
    (hglue : ∀ x y, i₀ x = i₁ y ↔
      x = y ∧ x ∈ TopManifold.boundary 3 (Manifold3.tetrahedraSpace c)) :
    ∃ f : g.space → ℝ, IsInGeneralPosition g f ∧
      (∀ y, fold y ∈ manifoldBoundary 3 (Manifold3.tetrahedraSpace c) → f y < 0) ∧
      Manifold3.IsPi1Injective {y | f y = 0} ∧ LocallyPathConnectedSpace {y | f y = 0} ∧
      HasObstructedHom {y | f y = 0} := by
  have : CompactSpace (Manifold3.tetrahedraSpace c) := compactSpace_tetrahedraSpace
  obtain ⟨φ, hneg, hread, hpi, hlpc, hhom⟩ := exists_seamLevel hV hspace hor hne hinj hsph
  let i : Bool → C(Manifold3.tetrahedraSpace c, g.space) := fun b => bif b then i₁ else i₀
  have hsec' : ∀ b x, fold (i b x) = x := by
    intro b x
    cases b
    exacts [(hsec x).1, (hsec x).2]
  have hcov' : ∀ y, ∃ b x, i b x = y := fun y =>
    (hcov.ge (mem_univ y)).elim (fun ⟨x, hx⟩ => ⟨false, x, hx⟩) fun ⟨x, hx⟩ => ⟨true, x, hx⟩
  -- the readings are those of the listed manifold
  have hsides : ∀ u : Fin (m + m), ∃ t, ∀ (z : stdSimplex ℝ (Fin 4))
      (x : Manifold3.tetrahedraSpace c), (x : Fin (c.1 + 1) → ℝ) = placeMap V t z →
      readTetrahedron (φ ∘ fold) u z = φ x := fun u => by
    induction u using Fin.addCases with
    | left t => exact ⟨t, fun z x hx =>
        congrArg φ (Subtype.ext ((hplace t z).1.trans hx.symm))⟩
    | right t => exact ⟨t, fun z x hx =>
        congrArg φ (Subtype.ext ((hplace t z).2.trans hx.symm))⟩
  refine ⟨φ ∘ fold, ⟨φ.continuous.comp fold.continuous, fun u a => ?_, fun u => ?_, fun u => ?_⟩,
    fun y hy => hneg _ hy, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsides u
    exact (hread t _ ht).1 a
  · obtain ⟨t, ht⟩ := hsides u
    exact (hread t _ ht).2.1
  · obtain ⟨t, ht⟩ := hsides u.1
    exact (hread t _ ht).2.2 u.2
  · refine isPi1Injective_of_sections fold i hsec' hcov' (Z := {x | φ x = 0}) ?_ hpi
    intro x hx x' h
    exact (hneg x' ((TopManifold.IsTopologicalManifold.ofOther hor.1).boundary_eq_other ▸
      ((hglue x' x).1 h.symm).2)).ne (((hglue x' x).1 h.symm).1 ▸ hx)
  · let Φ : {x | φ x = 0} ⊕ {x | φ x = 0} → {y | (φ ∘ fold) y = 0} :=
      Sum.elim
        (fun x => ⟨i₀ x, show φ (fold (i₀ x)) = 0 by rw [(hsec x.1).1]; exact x.2⟩)
        fun x => ⟨i₁ x, show φ (fold (i₁ x)) = 0 by rw [(hsec x.1).2]; exact x.2⟩
    have hΦ : Continuous Φ := ((i₀.continuous.comp continuous_subtype_val).subtype_mk _).sumElim
      ((i₁.continuous.comp continuous_subtype_val).subtype_mk _)
    have : CompactSpace {x | φ x = 0} :=
      isCompact_iff_compactSpace.1 (isClosed_eq φ.continuous continuous_const).isCompact
    have := hlpc
    refine (hΦ.isClosedMap.isQuotientMap hΦ fun y => ?_).locallyPathConnectedSpace
    have hy : φ (fold y) = 0 := y.2
    rcases hcov.ge (mem_univ (y : g.space)) with ⟨x, hx⟩ | ⟨x, hx⟩
    · refine ⟨.inl ⟨x, show φ x = 0 from ?_⟩, Subtype.ext hx⟩
      rw [← (hsec x).1, hx]
      exact hy
    · refine ⟨.inr ⟨x, show φ x = 0 from ?_⟩, Subtype.ext hx⟩
      rw [← (hsec x).2, hx]
      exact hy
  · refine hhom.of_retraction
      ⟨fun x => ⟨i₀ x, show φ (fold (i₀ x)) = 0 by rw [(hsec x.1).1]; exact x.2⟩,
        (i₀.continuous.comp continuous_subtype_val).subtype_mk _⟩
      ⟨fun y => ⟨fold y, show φ (fold y) = 0 from y.2⟩,
        (fold.continuous.comp continuous_subtype_val).subtype_mk _⟩ fun x => ?_
    exact Subtype.ext (hsec x.1).1

end NormalSurfaces.Haken.Hierarchy
