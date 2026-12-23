/-
Isotopies read through a parametrisation of an open set.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Implanted isotopies

A smooth family of diffeomorphisms of a vector space with compact support in an open set is read
through a parametrisation by that set and gives an isotopy of the manifold.

## Main results

* `Manifold.exists_isSmoothlyIsotopicRefl_implant`
-/

open Set
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A supported family read through a parametrisation of an open set is the end of a smooth
family of diffeomorphisms. -/
theorem exists_isSmoothlyIsotopicRefl_implant {q : V → M} {W : Set V} (hW : IsOpen W)
    (hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ q z) (hinj : InjOn q W) {Θ : ℝ → V → V}
    (hΘ : IsSupportedFamily W Θ) :
    ∃ Φ : M ≃ₘ⟮I, I⟯ M, IsSmoothlyIsotopicRefl Φ ∧ ∀ z ∈ W, Φ (q z) = q (Θ 1 z) := by
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hs : ∀ {A : ℝ → V → V}, IsSupportedFamily W A →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => implantOn q W (A p.1) p.2 := fun {A} hA => by
    obtain ⟨-, -, -, C, hC, hCW, hid⟩ := id hA
    exact contMDiff_implantOn (V := ℝ) hW hq hinj hC hCW hA.1 hid fun t z hz => hA.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → V → V} (t : ℝ), IsSupportedFamily W B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn q W (A t) (implantOn q W (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ q '' W
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hinj _ hz, implantOn_apply hinj _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let ψ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t =>
    { toEquiv :=
        { toFun := implantOn q W (Θ t)
          invFun := implantOn q W (Θ' t)
          left_inv := hinv' t hΘ fun z => (hinv t z).1
          right_inv := hinv' t hΘ' fun z => (hinv t z).2 }
      contMDiff_toFun := (hs hΘ).comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
      contMDiff_invFun := (hs hΘ').comp ((contMDiff_const (c := t)).prodMk contMDiff_id) }
  exact ⟨ψ 1, IsSmoothlyIsotopicRefl.of_family (Ψ := ψ) (hs hΘ)
    (fun x => implantOn_of_notMem_image (C := ∅) hinj (fun z _ => hΘ.2.1 z) (by simp))
    (fun _ => rfl), fun z hz => implantOn_apply hinj _ hz⟩

end Manifold
