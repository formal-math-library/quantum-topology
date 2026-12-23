/-
Relative cohomology classes of a space covered by two disjoint open and closed pieces.
-/
import Canon.AlgebraicTopology.RelativeSum
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.RelativeCohomology.LineBundle

/-!
# Relative classes of a union of two open and closed pieces

Let `f₁ : X₁ → Y` and `f₂ : X₂ → Y` be embeddings onto disjoint open and closed subsets that
cover `Y`.  Every singular simplex of `Y` comes from exactly one of the two pieces, so a cochain
of `Y` is the sum of the extensions by zero of its restrictions to the pieces, and a relative
class of `Y` is determined by its restrictions.

* `AlgebraicTopology.singularCochainExtend_add_singularCochainExtend`: the decomposition of a
  cochain.
* `AlgebraicTopology.relativeCohomology.extend_map_add_extend_map`: the decomposition of a
  relative class.
* `AlgebraicTopology.relativeCohomology.eq_of_map_eq_of_map_eq`: two relative classes with the
  same restrictions to the two pieces are equal.
* `Bundle.eq_of_forall_map_fiberInclusion_eq`: over a base of two points, two classes of
  `H^n(E, E₀)` with the same restrictions to the two fibre pairs are equal.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X₁ X₂ Y : Type u} [TopologicalSpace X₁]
  [TopologicalSpace X₂] [TopologicalSpace Y] {A : Type v} [AddCommGroup A] [Module R A]

/-- A cochain of a space covered by the disjoint images of two embeddings onto open and closed
subsets is the sum of the extensions by zero of its restrictions to the two pieces. -/
theorem singularCochainExtend_add_singularCochainExtend (n : ℕ) (f₁ : C(X₁, Y)) (f₂ : C(X₂, Y))
    (hf₁ : Topology.IsEmbedding f₁) (hcl₁ : IsClopen (Set.range f₁))
    (hf₂ : Topology.IsEmbedding f₂) (hcl₂ : IsClopen (Set.range f₂))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcover : ∀ y, y ∈ Set.range f₁ ∨ y ∈ Set.range f₂) (φ : singularCochain Y A n) :
    singularCochainExtend R A n f₁ (singularCochainMap R A n f₁ φ) +
      singularCochainExtend R A n f₂ (singularCochainMap R A n f₂ φ) = φ := by
  funext σ
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  rw [Pi.add_apply]
  rcases hcover (SingularSimplex.toMap σ s₀) with h | h
  · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range f₁ hf₁ hcl₁ σ ⟨s₀, h⟩
    rw [singularCochainExtend_apply_map n f₁ hf₁.injective, singularCochainMap_apply,
      singularCochainExtend_apply_of_not_exists n f₂, add_zero]
    rintro ⟨τ', hτ'⟩
    refine Set.disjoint_left.1 hdisj h ?_
    rw [← hτ', toMap_toSSet_map]
    exact ⟨_, rfl⟩
  · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range f₂ hf₂ hcl₂ σ ⟨s₀, h⟩
    rw [singularCochainExtend_apply_map n f₂ hf₂.injective, singularCochainMap_apply,
      singularCochainExtend_apply_of_not_exists n f₁, zero_add]
    rintro ⟨τ', hτ'⟩
    refine Set.disjoint_right.1 hdisj h ?_
    rw [← hτ', toMap_toSSet_map]
    exact ⟨_, rfl⟩

/-- A relative class of a space covered by the disjoint images of two embeddings onto open and
closed subsets is the sum of the extensions by zero of its restrictions to the two pieces. -/
theorem relativeCohomology.extend_map_add_extend_map {S₁ : Set X₁} {S₂ : Set X₂} {T : Set Y}
    (n : ℕ) (f₁ : C(X₁, Y)) (f₂ : C(X₂, Y))
    (hf₁ : Topology.IsEmbedding f₁) (hcl₁ : IsClopen (Set.range f₁))
    (hf₂ : Topology.IsEmbedding f₂) (hcl₂ : IsClopen (Set.range f₂))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcover : ∀ y, y ∈ Set.range f₁ ∨ y ∈ Set.range f₂)
    (h₁ : Set.MapsTo f₁ S₁ T) (h₁' : f₁ ⁻¹' T ⊆ S₁) (h₂ : Set.MapsTo f₂ S₂ T)
    (h₂' : f₂ ⁻¹' T ⊆ S₂) (c : relativeCohomology R Y A T n) :
    relativeCohomology.extend R A n f₁ hf₁ hcl₁ h₁' (relativeCohomology.map R A n f₁ h₁ c) +
      relativeCohomology.extend R A n f₂ hf₂ hcl₂ h₂' (relativeCohomology.map R A n f₂ h₂ c) =
        c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk
    (relativeCocycleExtend R A n f₁ hf₁ hcl₁ h₁' (relativeCocycleMap R A n f₁ h₁ φ) +
      relativeCocycleExtend R A n f₂ hf₂ hcl₂ h₂' (relativeCocycleMap R A n f₂ h₂ φ)) =
    Submodule.Quotient.mk φ
  exact congrArg _ (Subtype.ext (singularCochainExtend_add_singularCochainExtend (R := R) n f₁ f₂
    hf₁ hcl₁ hf₂ hcl₂ hdisj hcover (φ : singularCochain Y A n)))

/-- Two relative classes of a space covered by the disjoint images of two embeddings onto open
and closed subsets are equal if they have the same restrictions to the two pieces. -/
theorem relativeCohomology.eq_of_map_eq_of_map_eq {S₁ : Set X₁} {S₂ : Set X₂} {T : Set Y}
    (n : ℕ) (f₁ : C(X₁, Y)) (f₂ : C(X₂, Y))
    (hf₁ : Topology.IsEmbedding f₁) (hcl₁ : IsClopen (Set.range f₁))
    (hf₂ : Topology.IsEmbedding f₂) (hcl₂ : IsClopen (Set.range f₂))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcover : ∀ y, y ∈ Set.range f₁ ∨ y ∈ Set.range f₂)
    (h₁ : Set.MapsTo f₁ S₁ T) (h₁' : f₁ ⁻¹' T ⊆ S₁) (h₂ : Set.MapsTo f₂ S₂ T)
    (h₂' : f₂ ⁻¹' T ⊆ S₂) {c d : relativeCohomology R Y A T n}
    (e₁ : relativeCohomology.map R A n f₁ h₁ c = relativeCohomology.map R A n f₁ h₁ d)
    (e₂ : relativeCohomology.map R A n f₂ h₂ c = relativeCohomology.map R A n f₂ h₂ d) :
    c = d := by
  rw [← relativeCohomology.extend_map_add_extend_map n f₁ f₂ hf₁ hcl₁ hf₂ hcl₂ hdisj hcover h₁
      h₁' h₂ h₂' c,
    ← relativeCohomology.extend_map_add_extend_map n f₁ f₂ hf₁ hcl₁ hf₂ hcl₂ hdisj hcover h₁
      h₁' h₂ h₂' d, e₁, e₂]

end AlgebraicTopology

namespace Bundle

open AlgebraicTopology

/-- **Two fibres.**  Over a base of two points, two classes of `H^n(E, E₀)` of a fibre bundle of
vector spaces with the same restrictions to the two fibre pairs are equal. -/
theorem eq_of_forall_map_fiberInclusion_eq (R : Type w) [CommRing R] (A : Type v)
    [AddCommGroup A] [Module R A] (F : Type*) (E : Bool → Type) [TopologicalSpace F]
    [∀ b, Zero (E b)] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] (n : ℕ)
    {c d : relativeCohomology R (TotalSpace F E) A (deletedSpace F E) n}
    (h : ∀ b, relativeCohomology.map R A n (fiberInclusion F E b) (mapsTo_fiberInclusion F E b)
        c =
      relativeCohomology.map R A n (fiberInclusion F E b) (mapsTo_fiberInclusion F E b) d) :
    c = d := by
  have hcl : ∀ b, IsClopen (Set.range (fiberInclusion F E b)) := fun b => by
    have hr : Set.range (fiberInclusion F E b) = TotalSpace.proj ⁻¹' {b} :=
      TotalSpace.range_mk b
    rw [hr]
    exact (isClopen_discrete {b}).preimage (FiberBundle.continuous_proj F E)
  refine relativeCohomology.eq_of_map_eq_of_map_eq n (fiberInclusion F E false)
    (fiberInclusion F E true) (FiberBundle.totalSpaceMk_isEmbedding F E false) (hcl false)
    (FiberBundle.totalSpaceMk_isEmbedding F E true) (hcl true) ?_ ?_
    (mapsTo_fiberInclusion F E false) (fun _ hx => hx) (mapsTo_fiberInclusion F E true)
    (fun _ hx => hx) (h false) (h true)
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Bool.noConfusion (congrArg TotalSpace.proj hy)
  · rintro ⟨b, x⟩
    cases b
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩

end Bundle
