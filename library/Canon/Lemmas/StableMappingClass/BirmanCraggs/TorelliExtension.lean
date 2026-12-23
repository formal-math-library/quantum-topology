/-
Extension of a representative of a Torelli mapping class to the surface of a splitting.
-/
import Canon.Lemmas.Manifold3.HeegaardRank
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.StableMappingClass.BirmanCraggs.AbelianAction
import Canon.Lemmas.StableMappingClass.BirmanCraggs.BoundaryCircle
import Canon.Surface.TorelliGroup

/-!
# Extensions of Torelli classes to a Heegaard surface

A representative of a mapping class of a surface embedded in the surface of a Heegaard splitting
extends to it by the identity.  For a Torelli class on a surface with one boundary circle the
extension fixes a point and acts trivially on the homomorphisms of the fundamental group to
commutative groups.

## Main results

* `StableMappingClass.BirmanCraggs.exists_chart_inter`: the Heegaard surface has planar charts.
* `StableMappingClass.BirmanCraggs.exists_extension`: the extension of a representative.
* `StableMappingClass.BirmanCraggs.exists_fixed_forall_hom_eq`: its action for a Torelli class.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace StableMappingClass.BirmanCraggs

variable {M : Type} [TopologicalSpace M] [T2Space M] {g' : ℕ} {H₁ H₂ : Set M}

/-- The surface of a Heegaard splitting has planar charts. -/
theorem exists_chart_inter (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (x : ↥(H₁ ∩ H₂)) :
    ∃ φ : OpenPartialHomeomorph ↥(H₁ ∩ H₂) (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source := by
  obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨φ, hφ⟩ := Surface.StandardModel.exists_chart g' (eS x)
  exact ⟨eS.toOpenPartialHomeomorph.trans φ, ⟨trivial, hφ⟩⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {g : ℕ} {e : S → M}

/-- A representative of a mapping class fixes the boundary points of the surface. -/
theorem apply_eq_of_mem_boundary (f : Surface.diffeoGroup o (∅ : Set S)) {s : S}
    (hs : s ∈ TopManifold.boundary 2 S) : (f : S ≃ₜ S) s = s := by
  rw [TopManifold.boundary_eq_modelBoundary] at hs
  exact f.2.1.2 s hs

/-- A representative of a mapping class extends by the identity to the Heegaard surface. -/
theorem exists_extension (hS : Surface.IsOfType S g 1 0)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e)
    (hr : range e ⊆ H₁ ∩ H₂) (f : Surface.diffeoGroup o (∅ : Set S)) :
    ∃ ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂),
      (∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x)) ∧
      ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y := by
  have := hS.compactSpace
  let e' : S → ↥(H₁ ∩ H₂) := fun s => ⟨e s, hr (mem_range_self s)⟩
  have he' : IsEmbedding e' := he.codRestrict _ fun s => hr (mem_range_self s)
  obtain ⟨ψ, hψ⟩ := exists_extend he'
    (isOpen_image_compl_boundary hS.isTopologicalManifold (exists_chart_inter h) he')
    (f : S ≃ₜ S) fun s hs => apply_eq_of_mem_boundary o f hs
  refine ⟨ψ, fun y x hyx => ?_, fun y hy => ?_⟩
  · obtain rfl : y = e' x := Subtype.ext hyx
    rw [hψ, extendFun_apply he'.injective]
  · rw [hψ, extendFun_of_notMem]
    rintro ⟨x, rfl⟩
    exact hy ⟨x, rfl⟩

/-- An extension of a representative of a Torelli class of a surface with one boundary circle
fixes a point of the Heegaard surface and preserves every homomorphism of its fundamental group
to a commutative group. -/
theorem exists_fixed_forall_hom_eq [T2Space S] (hS : Surface.IsOfType S g 1 0)
    (h : Manifold3.IsHeegaardSplitting g' H₁ H₂) (he : IsEmbedding e)
    (hr : range e ⊆ H₁ ∩ H₂) {f : Surface.diffeoGroup o (∅ : Set S)}
    (hf : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ∈ Surface.torelliGroup o)
    {ψ : ↥(H₁ ∩ H₂) ≃ₜ ↥(H₁ ∩ H₂)}
    (hψe : ∀ y : ↥(H₁ ∩ H₂), ∀ x : S, (y : M) = e x → (ψ y : M) = e ((f : S ≃ₜ S) x))
    (hψ' : ∀ y : ↥(H₁ ∩ H₂), (y : M) ∉ range e → ψ y = y) :
    ∃ (y₀ : ↥(H₁ ∩ H₂)) (hy₀ : ψ y₀ = y₀),
      ∀ (A : Type) [CommGroup A] (χ : FundamentalGroup ↥(H₁ ∩ H₂) y₀ →* A)
        (γ : FundamentalGroup ↥(H₁ ∩ H₂) y₀),
        χ (FundamentalGroup.mapOfEq (ψ : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))) hy₀ γ) = χ γ := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have hsurf : PathConnectedSpace ↥(H₁ ∩ H₂) := by
    obtain ⟨eS⟩ := h.nonempty_homeomorph_inter_standard
    have : PathConnectedSpace (Surface.standard g') :=
      isPathConnected_iff_pathConnectedSpace.1
        (Surface.StandardModel.isPathConnected_carrier g')
    exact eS.symm.surjective.pathConnectedSpace eS.symm.continuous
  obtain ⟨s₀, hs₀⟩ := (isPathConnected_boundary_of_isOfType hS).nonempty
  have hfix : ∀ s ∈ TopManifold.boundary 2 S, (f : S ≃ₜ S) s = s :=
    fun s hs => apply_eq_of_mem_boundary o f hs
  let e' : S → ↥(H₁ ∩ H₂) := fun s => ⟨e s, hr (mem_range_self s)⟩
  have he' : IsEmbedding e' := he.codRestrict _ fun s => hr (mem_range_self s)
  have hψ : ⇑ψ = extendFun e' (f : S ≃ₜ S) := funext fun y => by
    by_cases hy : (y : M) ∈ range e
    · obtain ⟨x, hx⟩ := hy
      obtain rfl : y = e' x := Subtype.ext hx.symm
      rw [extendFun_apply he'.injective]
      exact Subtype.ext (hψe _ x rfl)
    · rw [extendFun_of_notMem, hψ' y hy]
      rintro ⟨x, rfl⟩
      exact hy ⟨x, rfl⟩
  have hy₀ : ψ (e' s₀) = e' s₀ := by
    rw [hψ, extendFun_apply he'.injective, hfix s₀ hs₀]
  refine ⟨e' s₀, hy₀, fun A _ χ γ => hom_mapOfEq_eq hS.isTopologicalManifold
    (isPathConnected_boundary_of_isOfType hS) (exists_chart_inter h) he' (f : S ≃ₜ S) hfix hs₀
    (fun χ' γ' => ?_) (ψ : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))) hψ hy₀ χ γ⟩
  -- a Torelli class preserves the class of every loop in homology
  let ε : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  have hker := MonoidHom.mem_ker.1 hf
  have hmap : ∀ c, (Surface.torelliGroup.homology.map
      (TopCat.ofHom ((f : S ≃ₜ S) : C(S, S)))).hom c = c := fun c =>
    congrArg (fun α : CategoryTheory.Aut (Surface.torelliGroup.homology.obj (TopCat.of S)) =>
      α.hom.hom c) hker
  have key : ∀ (u : C(S, S)) {y : S} (hy : u s₀ = y),
      Hurewicz.loopClass ε y (Additive.ofMul (FundamentalGroup.mapOfEq u hy γ')) =
        (Surface.torelliGroup.homology.map (TopCat.ofHom u)).hom
          (Hurewicz.loopClass ε s₀ (Additive.ofMul γ')) := by
    intro u y hy
    subst hy
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact (Hurewicz.loopClass_map ε u s₀ (Additive.ofMul γ')).symm
  have h' := congrArg (Abelianization.lift χ')
    ((Hurewicz.loopClass_eq_iff ε s₀ _ γ').1 ((key _ (hfix s₀ hs₀)).trans (hmap _)))
  simpa only [Abelianization.lift_apply_of] using h'

end StableMappingClass.BirmanCraggs
