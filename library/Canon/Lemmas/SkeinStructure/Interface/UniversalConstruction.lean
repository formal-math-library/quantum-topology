/-
What the proofs read from the universal construction.
-/
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.ReshetikhinTuraev.UniversalConstruction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The universal construction: the properties that are used

The proofs of the graph bases use of the universal construction only that the vectors of the
fillings span and that the cobordisms into the empty surface separate, and they reach these two
properties through this file alone.  For a functor on cobordisms the two properties and the values
of the closed cobordisms are all of it.

## Main results

* `SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings`: the fillings span.
* `SkeinStructure.GraphBasis.IsUniversalConstruction.separates`: the cobordisms separate.
* `SkeinStructure.GraphBasis.IsUniversalConstruction.intro`: for a functor the two properties and
  the closed values suffice.
-/

open CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {τ : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- The vector of a closed cobordism is its number times that of the unit. -/
theorem vector_closed {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty} (h : u.hom ≫ map X ≫ u.inv = τ X • 𝟙 (𝟙_ (ModuleCat.{w} k))) :
    (u.hom ≫ map X).hom (1 : k) = τ X • u.hom.hom (1 : k) := by
  have h1 : u.hom ≫ map X = τ X • u.hom := by
    have := congrArg (· ≫ u.hom) h
    simpa using this
  rw [h1]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The value at the unit is not zero. -/
theorem unit_vector_ne_zero : u.hom.hom (1 : k) ≠ 0 := fun h0 => one_ne_zero (α := k) (by
  have := congrArg u.inv.hom h0
  simp at this)

/-- A cobordism into the empty surface pairs a combination by the closed values of the composites. -/
theorem map_cobordismVector {S : DecoratedSurface C}
    {N : DecoratedCobordism S DecoratedSurface.empty}
    {X : DecoratedCobordism DecoratedSurface.empty S →
      DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty}
    (hmap : ∀ H, (map N).hom ((u.hom ≫ map H).hom (1 : k)) = (u.hom ≫ map (X H)).hom (1 : k))
    (hτ : ∀ H, u.hom ≫ map (X H) ≫ u.inv = τ (X H) • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    (c : DecoratedCobordism DecoratedSurface.empty S →₀ k) :
    (map N).hom (ReshetikhinTuraev.cobordismVector k map u S c) =
      Finsupp.linearCombination k (τ ∘ X) c • u.hom.hom (1 : k) := by
  rw [ReshetikhinTuraev.cobordismVector, Finsupp.apply_linearCombination,
    show ((map N).hom ∘ fun H => (u.hom ≫ map H).hom (1 : k)) =
      fun H => τ (X H) • u.hom.hom (1 : k) from
      funext fun H => (hmap H).trans (vector_closed (hτ H))]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

/-- The vectors of the fillings of a surface span its space. -/
theorem IsUniversalConstruction.span_fillings
    (h : ReshetikhinTuraev.IsUniversalConstruction k τ obj map u) (S : DecoratedSurface C) :
    Submodule.span k (Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
      (u.hom ≫ map M).hom (1 : k)) = ⊤ := by
  rw [← Finsupp.range_linearCombination]
  exact LinearMap.range_eq_top.2 (h.surjective_vector S)

/-- A vector killed by all cobordisms into the empty surface is zero. -/
theorem IsUniversalConstruction.separates
    (h : ReshetikhinTuraev.IsUniversalConstruction k τ obj map u) {S : DecoratedSurface C}
    (x : obj S) (hx : ∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) :
    x = 0 := by
  obtain ⟨c, rfl⟩ := h.surjective_vector S x
  refine (h.vector_eq_zero_iff S c).2 fun N X hX => ?_
  have hN := hx N
  rw [map_cobordismVector (fun H => h.map_vector H N (X H) (hX H))
    (fun H => h.map_closed (X H))] at hN
  exact (smul_eq_zero.1 hN).resolve_right unit_vector_ne_zero

/-- For a functor, spanning fillings, separating cobordisms and the values of the closed
cobordisms make the universal construction. -/
theorem IsUniversalConstruction.intro {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
    (hfun : IsGraphFunctor obj map μ u)
    (hτ : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty, u.hom ≫ map X ≫ u.inv = τ X • 𝟙 (𝟙_ (ModuleCat.{w} k)))
    (hspan : ∀ S : DecoratedSurface C, Submodule.span k (Set.range fun
      M : DecoratedCobordism DecoratedSurface.empty S => (u.hom ≫ map M).hom (1 : k)) = ⊤)
    (hsep : ∀ (S : DecoratedSurface C) (x : obj S),
      (∀ N : DecoratedCobordism S DecoratedSurface.empty, (map N).hom x = 0) → x = 0) :
    ReshetikhinTuraev.IsUniversalConstruction k τ obj map u := by
  have hmap : ∀ {S T : DecoratedSurface C} (H : DecoratedCobordism DecoratedSurface.empty S)
      (M : DecoratedCobordism S T) (X : DecoratedCobordism DecoratedSurface.empty T),
      H.IsGluing M X →
        (map M).hom ((u.hom ≫ map H).hom (1 : k)) = (u.hom ≫ map X).hom (1 : k) := by
    intro S T H M X hX
    rw [hfun.map_comp H M X hX]
    rfl
  refine ⟨fun S => ?_, fun S c => ⟨fun hc N X hX => ?_, fun hc => hsep S _ fun N => ?_⟩, hmap, hτ⟩
  · exact LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination k).trans (hspan S))
  · have hN : (map N).hom (ReshetikhinTuraev.cobordismVector k map u S c) = 0 := by
      rw [hc, map_zero]
    rw [map_cobordismVector (fun H => hmap H N (X H) (hX H)) (fun H => hτ (X H))] at hN
    exact (smul_eq_zero.1 hN).resolve_right unit_vector_ne_zero
  · choose X hX using fun H : DecoratedCobordism DecoratedSurface.empty S =>
      DecoratedCobordism.exists_isGluing H N
    rw [map_cobordismVector (fun H => hmap H N (X H) (hX H)) (fun H => hτ (X H)), hc N X hX,
      zero_smul]

end SkeinStructure.GraphBasis

end
