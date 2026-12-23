/-
Framed surfaces in a 4-manifold, with an embedding and a whisker.
-/
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.KernelCovering.Basic
import Canon.TopManifold.FramedSurface

/-!
# Framed surfaces with a whisker

An `N`-surface of Cochran, Orr and Teichner is a map of a closed oriented surface together with a
whisker, a path from the base point to the image of the base point of the surface, along which the
loops of the surface land in the normal subgroup `N` of the fundamental group.  For an embedding
with trivial normal bundle this depends only on the image.

## Main results

* `TopManifold.isFramedSurface_iff_exists_whisker`: framed `N`-surfaces.
* `TopManifold.isFramedDerivedSurface_iff_exists_whisker`: framed `(n)`-surfaces.
-/

open CategoryTheory Topology FundamentalGroup

universe u

namespace TopManifold

variable {W : Type u} [TopologicalSpace W] {M : ∀ x : W, Subgroup (FundamentalGroup W x)}
  {S : Set W}

/-- Transport along the image of a path. -/
theorem map_mulEquivOfPath {F : Type*} [TopologicalSpace F] (f : C(F, W)) {x y : F} (δ : Path x y)
    (p : FundamentalGroup F x) :
    FundamentalGroup.map f y (fundamentalGroupMulEquivOfPath δ p) =
      fundamentalGroupMulEquivOfPath (δ.map f.continuous) (FundamentalGroup.map f x p) := by
  induction p using Quotient.ind with
  | _ ε => exact congrArg (Quotient.mk _) (by simp [Path.map_trans, Path.map_symm])

/-- **Framed `N`-surfaces.**  Let paths carry the subgroups `M x` of the fundamental groups at the
points `x` into each other, as for a normal subgroup `N`.  A subset is a framed surface if and only
if it is the image of a closed surface `F` under an embedding `f` with trivial normal bundle that
has a whisker from the base point `x₀` along which the loops of `F` land in `M x₀`. -/
theorem isFramedSurface_iff_exists_whisker [PathConnectedSpace W]
    (hM : ∀ {x y : W} (γ : Path x y),
      (M x).map (fundamentalGroupMulEquivOfPath γ).toMonoidHom = M y) (x₀ : W) :
    IsFramedSurface M S ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (g : ℕ) (f : C(F, W)) (y : F)
      (γ : Path x₀ (f y)), Surface.IsOfType F g 0 0 ∧ Set.range f = S ∧
        (∃ ν : F × EuclideanSpace ℝ (Fin 2) → W, IsOpenEmbedding ν ∧ ∀ x, ν (x, 0) = f x) ∧
        ∀ p, (fundamentalGroupMulEquivOfPath γ).symm (FundamentalGroup.map f y p) ∈ M x₀ := by
  constructor
  · rintro ⟨⟨g, hg⟩, hν, hS⟩
    have := hg.pathConnectedSpace
    obtain ⟨y⟩ : Nonempty S := inferInstance
    let γ := PathConnectedSpace.somePath x₀ (y : W)
    refine ⟨S, inferInstance, g, ⟨Subtype.val, continuous_subtype_val⟩, y, γ, hg,
      Subtype.range_coe, hν, fun p => ?_⟩
    obtain ⟨q, hq, h⟩ := (hM γ).symm ▸ hS y ⟨p, rfl⟩
    rwa [← h, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.symm_apply_apply]
  · rintro ⟨F, _, g, f, y, γ, hF, rfl, ⟨ν, hν, hf⟩, hp⟩
    have := hF.pathConnectedSpace
    have hfe : IsEmbedding f := by
      rw [show (f : F → W) = ν ∘ fun x => (x, 0) from funext fun x => (hf x).symm]
      exact hν.isEmbedding.comp (isEmbedding_prodMkLeft 0)
    let e : F ≃ₜ Set.range f := hfe.toHomeomorph
    let r : C(Set.range f, F) := ⟨e.symm, e.symm.continuous⟩
    have hr : f.comp r = ⟨Subtype.val, continuous_subtype_val⟩ :=
      ContinuousMap.ext fun s => congrArg Subtype.val (e.apply_symm_apply s)
    refine ⟨⟨g, hF.of_homeomorph e⟩, ⟨fun a => ν (e.symm a.1, a.2), ?_, fun s => ?_⟩, ?_⟩
    · exact hν.comp (e.symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
    · exact (hf _).trans (congrArg (fun k : C(Set.range f, W) => k s) hr)
    · suffices ∀ x, (FundamentalGroup.map (f.comp r) x).range ≤ M (f.comp r x) by rwa [hr] at this
      rintro x _ ⟨p, rfl⟩
      obtain ⟨δ⟩ := PathConnectedSpace.joined y (r x)
      obtain ⟨q, hq⟩ := (fundamentalGroupMulEquivOfPath δ).surjective (FundamentalGroup.map r x p)
      have h : FundamentalGroup.map (f.comp r) x p =
          FundamentalGroup.map f (r x) (FundamentalGroup.map r x p) := by
        induction p using Quotient.ind with
        | _ ε => rfl
      change _ ∈ M (f (r x))
      rw [h, ← hq, map_mulEquivOfPath, ← hM (δ.map f.continuous), ← hM γ]
      exact ⟨_, ⟨_, hp q, MulEquiv.apply_symm_apply ..⟩, rfl⟩

/-- **Framed `(n)`-surfaces.**  A subset is a framed `(n)`-surface if and only if it is the image of
a closed surface `F` under an embedding `f` with trivial normal bundle that has a whisker from the
base point `x₀` along which the loops of `F` land in the `n`-th derived subgroup. -/
theorem isFramedDerivedSurface_iff_exists_whisker [PathConnectedSpace W] (n : ℕ) (x₀ : W) :
    IsFramedDerivedSurface n S ↔ ∃ (F : Type u) (_ : TopologicalSpace F) (g : ℕ) (f : C(F, W))
      (y : F) (γ : Path x₀ (f y)), Surface.IsOfType F g 0 0 ∧ Set.range f = S ∧
        (∃ ν : F × EuclideanSpace ℝ (Fin 2) → W, IsOpenEmbedding ν ∧ ∀ x, ν (x, 0) = f x) ∧
        ∀ p, (fundamentalGroupMulEquivOfPath γ).symm (FundamentalGroup.map f y p) ∈
          derivedSeries (FundamentalGroup W x₀) n :=
  isFramedSurface_iff_exists_whisker (fun γ => map_derivedSeries_eq
    (fundamentalGroupMulEquivOfPath γ).surjective n) x₀

end TopManifold
