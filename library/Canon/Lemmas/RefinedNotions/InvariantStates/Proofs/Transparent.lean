/-
The transparent first point of a standard sphere does not matter for invariant vectors.
-/
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.OpenSphere
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Transport

/-!
# Spheres without the transparent point

The spaces of standard spheres are read with a transparent first point.  Let a map of spaces add
this point and commute with the maps that rest on a disc around it.  Every map of the sphere without
the point is isotopic to such a map.  So a vector is invariant exactly if its image is.

## Main results

* `RefinedNotions.InvariantStates.map_mem_invariantStates_iff_of_stub`: for standard spheres.
* `RefinedNotions.InvariantStates.mem_invariantStates_iff_of_stub`: for the boundary of a drawn ball.
-/

open BordismB BordismB.MarkedSurface CategoryTheory MonoidalCategory DGGPR Set Function
open DefectTQFT.MappingCylinder
open FarTopology.ConformalBlocks (SurfaceDecoration)
open FarTopology.ConformalBlocks.Skein BordismPresentation.ModularFunctor
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.InvariantStates

/-- The boundary of a drawn ball has no first cohomology. -/
theorem subsingleton_faceSphere {C : Type 1} (B : RibbonGraphB.Boundary C) :
    Subsingleton (AlgebraicTopology.singularCohomologyB ℝ (faceSphere B).surface.carrier ℝ 1) :=
  AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl

/-- The decorated standard sphere has no first cohomology. -/
theorem subsingleton_decorate {C : Type 1} {m : ℕ} (δ : SurfaceDecoration (standardSphere m))
    (a : (standardSphere m).points → C) (s : Set (standardSphere m).points) :
    Subsingleton (AlgebraicTopology.singularCohomologyB ℝ (δ.decorate a s).surface.carrier ℝ 1) :=
  AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  {δ : SurfaceDecoration (standardSphere (n + 1))}

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (Z : DefectTQFT.RTTheory ℂ θ r)

omit [RightRigidCategory C] [Preadditive C] [Linear ℂ C] [BraidedCategory C] in
/-- A diffeomorphism of the standard sphere moves its points by a map of their numbers. -/
theorem exists_apply_standardPoint
    (φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)))
    (h₀ : φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0) {X : Fin n → C}
    (h : ∀ i j : Fin n, φ.1 (standardPoint (n + 1) i.rev.succ) = standardPoint (n + 1) j.rev.succ →
      X j = X i) :
    ∃ p : Fin (n + 1) → Fin (n + 1),
      (∀ k, φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) (p k)) ∧
        ∀ k, rowColour X (p k) = rowColour X k := by
  have hk (k : Fin (n + 1)) : ∃ l, φ.1 (standardPoint (n + 1) k) = standardPoint (n + 1) l := by
    obtain ⟨l, -, hl⟩ := Finset.mem_map.1 ((φ.2.apply_mem_points_iff _).2
      (standardNumbering (n + 1) k).2)
    exact ⟨l, hl.symm⟩
  choose p hp using hk
  refine ⟨p, hp, fun k => ?_⟩
  cases k using Fin.cases with
  | zero =>
    have e : p 0 = 0 := standardPoint_injective _ ((hp 0).symm.trans h₀)
    rw [e]
  | succ k =>
    obtain ⟨l, hl⟩ : ∃ l : Fin n, l.succ = p k.succ := Fin.exists_succ_eq.2 fun e =>
      Fin.succ_ne_zero k (standardPoint_injective _ (φ.1.injective
        ((hp k.succ).trans ((congrArg _ e).trans h₀.symm))))
    have e := h k.rev l.rev (by rw [Fin.rev_rev, Fin.rev_rev, hl]; exact hp _)
    rw [← hl, rowColour, Fin.cons_succ, Fin.cons_succ]
    exact e

/-- **The first point does not matter for invariant vectors**: a map of spaces that adds it and
commutes with all maps which rest near it carries the invariant vectors to such. -/
theorem map_mem_invariantStates_iff_of_stub {X : Fin n → C} {like : Fin n → Fin n → Prop}
    (hX : ∀ i j, like i j → X j = X i) {D : Set (standardSphere (n + 1)).surface.carrier}
    (hD : ∀ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
      φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 →
        ∃ ψ, Morphism.Isotopic φ ψ ∧ ∀ x ∈ D, ψ.1 x = x)
    {J : Z.obj (openSphere δ X) ⟶ Z.obj (colouredSphere δ (rowColour X))}
    (hJ : Injective J.hom)
    (hsq : ∀ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
      (∀ x ∈ D, φ.1 x = x) → ∀ (A : DecoratedCobordism (openSphere δ X) (openSphere δ X))
        (B : DecoratedCobordism (colouredSphere δ (rowColour X)) (colouredSphere δ (rowColour X))),
          A.IsMappingCylinder φ.1 → B.IsMappingCylinder φ.1 → Z.map A ≫ J = J ≫ Z.map B)
    (v : Z.obj (openSphere δ X)) :
    J.hom v ∈ invariantStates Z (colouredSphere δ (rowColour X))
        {f | Morphism.IsMarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)) f ∧
          f (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 ∧ ∀ i j : Fin n,
            f (standardPoint (n + 1) i.rev.succ) = standardPoint (n + 1) j.rev.succ → like i j} ↔
      v ∈ invariantStates Z (openSphere δ X) {f | ∀ i j : Fin n,
        f (standardPoint (n + 1) i.rev.succ) = standardPoint (n + 1) j.rev.succ → like i j} := by
  refine ⟨fun h f hf A hA => ?_, fun h f hf B hB => ?_⟩
  · obtain ⟨φ, h₀, hφ, hA⟩ := exists_markedDiffeo_of_isMappingCylinder hA
    obtain ⟨ψ, hψ, hrest⟩ := hD φ h₀
    have hψ₀ : ψ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 :=
      (hψ.apply_eq (standardNumbering (n + 1) 0).2).symm.trans h₀
    have hl (i j : Fin n) (hij : ψ.1 (standardPoint (n + 1) i.rev.succ) =
        standardPoint (n + 1) j.rev.succ) : like i j :=
      hf i j ((hφ _).symm.trans ((hψ.apply_eq (standardNumbering (n + 1) _).2).trans hij))
    obtain ⟨p, hp, hc⟩ := exists_apply_standardPoint ψ hψ₀ fun i j hij => hX i j (hl i j hij)
    obtain ⟨B, hB⟩ := exists_colouredCylinder (δ := δ) ψ hp hc
    have e := congrArg (fun u => u.hom v)
      (hsq ψ hrest A B (isMappingCylinder_of_isotopic hψ hA) hB)
    exact hJ (e.trans (h ψ.1 ⟨ψ.2, hψ₀, hl⟩ B hB))
  · obtain ⟨h₁, h₀, hf⟩ := hf
    obtain ⟨ψ, hψ, hrest⟩ := hD ⟨f, h₁⟩ h₀
    have hψ₀ : ψ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 :=
      (hψ.apply_eq (standardNumbering (n + 1) 0).2).symm.trans h₀
    have hl (i j : Fin n) (hij : ψ.1 (standardPoint (n + 1) i.rev.succ) =
        standardPoint (n + 1) j.rev.succ) : like i j :=
      hf i j ((hψ.apply_eq (standardNumbering (n + 1) _).2).trans hij)
    obtain ⟨p, hp, hc⟩ := exists_apply_standardPoint ψ hψ₀ fun i j hij => hX i j (hl i j hij)
    obtain ⟨A, hA⟩ := exists_openCylinder (δ := δ) ψ hψ₀ hp hc
    have e := congrArg (fun u => u.hom v)
      (hsq ψ hrest A B hA (isMappingCylinder_of_isotopic hψ hB))
    exact e.symm.trans (congrArg J.hom (h ψ.1 hl A hA))

/-- **Invariant vectors on the boundary of a drawn ball.**  Let a map of spaces add the last letter
`𝟙` of a word and commute with all maps that rest on a disc around its end.  Then the vectors
without this letter are invariant exactly if those with it are. -/
theorem mem_invariantStates_iff_of_stub (hC : ∃ A : C, A ≠ 𝟙_ C)
    {g : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (standardSphere (n + 1)).surface.carrier}
    (hg : ∀ X : Fin n → C, ∃ K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary
      (wordRow (rowWord X)))) (colouredSphere δ (rowColour X)), K.IsMappingCylinder g)
    {X : Fin n → C} {like : Fin n → Fin n → Prop} (hX : ∀ i j, like i j → X j = X i)
    {D : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hD : ∀ φ : Morphism.MarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)),
      φ.1 (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 →
        ∃ ψ, Morphism.Isotopic φ ψ ∧ ∀ x ∈ D, ψ.1 (g x) = g x)
    {J : Z.obj (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X)))) ⟶
      Z.obj (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))} (hJ : Injective J.hom)
    (hsq : ∀ f : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier, (∀ x ∈ D, f x = x) →
        ∀ (A : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X))))
            (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X)))))
          (B : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))
            (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))),
          A.IsMappingCylinder f → B.IsMappingCylinder f → Z.map A ≫ J = J ≫ Z.map B)
    {K : DecoratedCobordism (faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X))))
      (colouredSphere δ (rowColour X))} (hK : K.IsMappingCylinder g)
    (v : Z.obj (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X))))) :
    (Z.map K).hom (J.hom v) ∈ invariantStates Z (colouredSphere δ (rowColour X))
        {f | Morphism.IsMarkedDiffeo (standardSphere (n + 1)) (standardSphere (n + 1)) f ∧
          f (standardPoint (n + 1) 0) = standardPoint (n + 1) 0 ∧ ∀ i j : Fin n,
            f (standardPoint (n + 1) i.rev.succ) = standardPoint (n + 1) j.rev.succ → like i j} ↔
      v ∈ invariantStates Z (faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X))))
        {f | ∀ i j : Fin n, f (letterMark i (X i)).pt = (letterMark j (X j)).pt → like i j} := by
  have hF := subsingleton_faceSphere (RibbonDiagramB.boundary (wordRow (List.ofFn X)))
  have hF' := subsingleton_faceSphere (RibbonDiagramB.boundary (wordRow (rowWord X)))
  have hS (s) := subsingleton_decorate δ
    (fun p => rowColour X ((standardNumbering (n + 1)).symm p)) s
  obtain ⟨K', hK'⟩ := exists_ballCylinder hC hg X
  obtain ⟨N', hN'⟩ := exists_isMappingCylinder_symm hK'
  obtain ⟨N, hN⟩ := exists_isMappingCylinder_symm hK
  have e₁ : Z.map K' ≫ Z.map N' = 𝟙 _ := map_comp_map_symm Z hF hK' hN'
  have e₂ : Z.map N' ≫ Z.map K' = 𝟙 _ := map_symm_comp_map Z (hS _) hK' hN'
  have e₃ : Z.map N ≫ Z.map K = 𝟙 _ := map_symm_comp_map Z (hS _) hK hN
  have hv : (Z.map K).hom (J.hom v) = (Z.map N' ≫ J ≫ Z.map K).hom ((Z.map K').hom v) :=
    congrArg (fun x => (Z.map K).hom (J.hom x)) (congrArg (fun u => u.hom v) e₁).symm
  rw [hv, map_mem_invariantStates_iff_of_stub Z hX (D := g '' D) (fun φ hφ => ?_)
    (J := Z.map N' ≫ J ≫ Z.map K) ?_ fun φ hφ A B hA hB => ?_]
  · refine map_mem_invariantStates_iff Z hF (hS _) hK' fun φ M _ => ?_
    have h (i j : Fin n) : φ (standardPoint (n + 1) i.rev.succ) =
        standardPoint (n + 1) j.rev.succ ↔
          g.symm (φ (g (letterMark i (X i)).pt)) = (letterMark j (X j)).pt := by
      rw [← apply_letterMark hC hg i (X i), ← apply_letterMark hC hg j (X j)]
      exact ⟨fun e => (congrArg g.symm e).trans (g.symm_apply_apply _),
        fun e => (g.apply_symm_apply _).symm.trans (congrArg g e)⟩
    exact forall₂_congr fun i j => imp_congr_left (h i j)
  · exact (injective_map_of_isMappingCylinder Z hK hF').comp
      (hJ.comp (injective_map_of_isMappingCylinder Z hN' (hS _)))
  · obtain ⟨ψ, hψ, h⟩ := hD φ hφ
    exact ⟨ψ, hψ, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩
  · obtain ⟨A₁, hA₁, a₁⟩ := exists_map_eq_comp Z (hS _) hK' hA
    obtain ⟨A₂, hA₂, a₂⟩ := exists_map_eq_comp Z hF hA₁ hN'
    obtain ⟨B₁, hB₁, b₁⟩ := exists_map_eq_comp Z (hS _) hK hB
    obtain ⟨B₂, hB₂, b₂⟩ := exists_map_eq_comp Z hF' hB₁ hN
    have h := hsq _ (fun x hx => (congrArg g.symm (hφ _ (mem_image_of_mem g hx))).trans
      (g.symm_apply_apply x)) A₂ B₂ hA₂ hB₂
    rw [a₂, a₁, b₂, b₁] at h
    have h' := congrArg (fun u => Z.map N' ≫ u ≫ Z.map K) h
    simp only [Category.assoc, e₃, Category.comp_id] at h'
    rw [reassoc_of% e₂] at h'
    simpa only [Category.assoc] using h'

end RefinedNotions.InvariantStates
