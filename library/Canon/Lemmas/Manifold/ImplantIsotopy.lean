/-
An isotopy of the parameter space with compact support, implanted along a parametrisation of an
open set of an oriented manifold.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Knot.TubeCone

/-!
# Implanting a compactly supported isotopy

The end of an isotopy of a finite-dimensional space, supported in a compact subset of the domain
of a parametrisation of an open set of an oriented manifold, implants as a diffeomorphism of the
manifold which preserves the orientation.

## Main result

* `Manifold.exists_diffeomorph_implantOn`: the implanted diffeomorphism.
-/

open Set Function CompactFamily
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- An isotopy supported in a subset of a set carries the set into itself. -/
theorem mapsTo_of_isIsotopy {C W : Set V} {φ : ℝ → V → V} (hφ : IsIsotopy C φ) (hCW : C ⊆ W)
    (s : ℝ) : MapsTo (φ s) W W := fun p hp => by
  by_cases hpC : p ∈ C
  · exact hCW (hφ.apply_mem hpC)
  · rwa [hφ.eq_self s p hpC]

/-- **The implanted diffeomorphism.**  It is the end of the isotopy, read through the
parametrisation, on the image of its domain, and the identity outside the image of the
support. -/
theorem exists_diffeomorph_implantOn (o : Orientation I M) {q : V → M} {W : Set V} (hW : IsOpen W)
    (hloc : ∀ p ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q p) (hinj : InjOn q W) {C : Set V}
    {φ : ℝ → V → V} (hφ : IsIsotopy C φ) (hCW : C ⊆ W) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M, o.Preserves o Ψ ∧ (∀ x, x ∉ q '' C → Ψ x = x) ∧
      ∀ p ∈ W, Ψ (q p) = q (φ 1 p) := by
  classical
  have hsm : ∀ {θ : ℝ → V → V}, IsIsotopy C θ →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => implantOn q W (θ p.1) p.2 := fun {θ} hθ =>
    contMDiff_implantOn hW hloc hinj hθ.isCompact hCW hθ.contDiff (fun s => hθ.eq_self s)
      fun s => mapsTo_of_isIsotopy hθ hCW s
  have hinv : ∀ {θ η : ℝ → V → V}, IsIsotopy C θ → (∀ s p, η s (θ s p) = p) → ∀ s x,
      implantOn q W (η s) (implantOn q W (θ s) x) = x := fun {θ η} hθ he s x => by
    by_cases hx : x ∈ q '' W
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [implantOn_apply hinj _ hp, implantOn_apply hinj _ (mapsTo_of_isIsotopy hθ hCW s hp), he]
    · rw [implantOn_of_notMem _ hx, implantOn_of_notMem _ hx]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun s =>
    { toFun := implantOn q W (φ s)
      invFun := implantOn q W (invFun (φ s))
      left_inv := hinv hφ (fun s => leftInverse_invFun (hφ.bijective s).1) s
      right_inv := hinv hφ.inverse (fun s => rightInverse_invFun (hφ.bijective s).2) s
      contMDiff_toFun := (hsm hφ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hφ.inverse).comp (contMDiff_const.prodMk contMDiff_id) }
  have h0 : ψ 0 = Diffeomorph.refl I M ∞ := Diffeomorph.ext fun x =>
    implantOn_of_notMem_image hinj (C := ∅) (h := φ 0) (fun p _ => hφ.zero p) (by simp)
  exact ⟨ψ 1, o.preserves_of_diffeomorph_family ψ (hsm hφ) h0 1,
    fun x hx => implantOn_of_notMem_image hinj (hφ.eq_self 1) hx,
    fun p hp => implantOn_apply hinj _ hp⟩

end Manifold
