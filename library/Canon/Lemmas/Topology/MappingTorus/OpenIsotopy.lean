/-
Isotopies with continuous inverse and mapping tori of non-compact spaces.
-/
import Canon.Lemmas.Topology.MappingTorus.Presentation

/-!
# Isotopic homeomorphisms of a non-compact space have the same mapping torus

Let `F t` be homeomorphisms of a space `X`, continuous in `(x, t)` together with their inverses,
from `φ` at `0` to `ψ` at `1`.  The maps `(x, t) ↦ (F t (φ⁻¹ x), t)` and
`(y, t) ↦ (φ (F t⁻¹ y), t)` of the cylinder descend to inverse maps of the mapping tori.  No
compactness is needed, in contrast with
`MappingTorusB.IsPresentation.exists_homeomorph_of_isotopicB`.

## Main statements

* `MappingTorusB.IsPresentation.nonempty_homeomorph_of_continuous_isotopy`
-/

open Set Topology

namespace MappingTorusB.IsPresentation

variable {X M M' : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace M']
  {φ ψ : X ≃ₜ X} {q : X × ℝ → M} {q' : X × ℝ → M'}

/-- A map of the cylinder with the same values at `(x, 0)` and `(φ x, 1)` descends to the mapping
torus. -/
theorem exists_continuous_apply_Icc (hq : IsPresentation φ q) {Z : Type*} [TopologicalSpace Z]
    {u : X × Icc (0 : ℝ) 1 → Z} (hu : Continuous u) (h : ∀ x, u (x, 0) = u (φ x, 1)) :
    ∃ g : M → Z, Continuous g ∧ ∀ a, g (q (a.1, (a.2 : ℝ))) = u a := by
  have hc := hq.isQuotientMap_restrict_Icc
  have hf : ∀ a b : X × Icc (0 : ℝ) 1, q (a.1, (a.2 : ℝ)) = q (b.1, (b.2 : ℝ)) → u a = u b := by
    rintro ⟨x, t⟩ ⟨y, s⟩ hab
    rcases (hq.apply_eq_iff_of_mem_Icc t.2 s.2).1 hab with
      ⟨rfl, hts⟩ | ⟨ht, hs, hy⟩ | ⟨ht, hs, hx⟩
    · obtain rfl : t = s := Subtype.ext hts
      rfl
    · obtain rfl : t = 0 := Subtype.ext ht
      obtain rfl : s = 1 := Subtype.ext hs
      obtain rfl : y = φ x := hy
      exact h x
    · obtain rfl : t = 1 := Subtype.ext ht
      obtain rfl : s = 0 := Subtype.ext hs
      obtain rfl : x = φ y := hx
      exact (h y).symm
  let g : M → Z := fun m => u (Function.surjInv hc.surjective m)
  have hg : ∀ a : X × Icc (0 : ℝ) 1, g (q (a.1, (a.2 : ℝ))) = u a := fun a =>
    hf _ _ (Function.surjInv_eq hc.surjective (q (a.1, (a.2 : ℝ))))
  exact ⟨g, hc.continuous_iff.2 (hu.congr fun a => (hg a).symm), hg⟩

/-- **Isotopic homeomorphisms have the same mapping torus**, for isotopies whose inverses are
continuous too, on any space. -/
theorem nonempty_homeomorph_of_continuous_isotopy (hq : IsPresentation φ q)
    (hq' : IsPresentation ψ q') {F : ℝ → X ≃ₜ X} (hF : Continuous fun a : X × ℝ => F a.2 a.1)
    (hF' : Continuous fun a : X × ℝ => (F a.2).symm a.1) (h0 : ∀ x, F 0 x = φ x)
    (h1 : ∀ x, F 1 x = ψ x) : Nonempty (M ≃ₜ M') := by
  let u : X × Icc (0 : ℝ) 1 → M' := fun a => q' (F a.2 (φ.symm a.1), a.2)
  let v : X × Icc (0 : ℝ) 1 → M := fun a => q (φ ((F a.2).symm a.1), a.2)
  have hu : Continuous u := by
    refine hq'.continuous.comp (Continuous.prodMk ?_ (by fun_prop))
    exact hF.comp ((φ.symm.continuous.comp continuous_fst).prodMk (by fun_prop))
  have hv : Continuous v := by
    refine hq.continuous.comp (Continuous.prodMk ?_ (by fun_prop))
    exact φ.continuous.comp (hF'.comp (continuous_fst.prodMk (by fun_prop)))
  obtain ⟨g, hg, hgu⟩ := hq.exists_continuous_apply_Icc hu fun x => by
    refine (hq'.apply_eq_iff_of_mem_Icc (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)).2 (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
    simp [h0, h1]
  obtain ⟨g', hg', hgv⟩ := hq'.exists_continuous_apply_Icc hv fun y => by
    refine (hq.apply_eq_iff_of_mem_Icc (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)).2 (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
    have e : (F 1).symm (ψ y) = y := by rw [← h1, Homeomorph.symm_apply_apply]
    have e0 : φ ((F 0).symm y) = y := by rw [← h0, Homeomorph.apply_symm_apply]
    simp only [Icc.coe_zero, Icc.coe_one, e, e0]
  refine ⟨⟨⟨g, g', fun m => ?_, fun m => ?_⟩, hg, hg'⟩⟩
  · obtain ⟨x, t, ht, rfl⟩ := hq.exists_mem_Icc m
    rw [hgu (x, ⟨t, ht⟩)]
    refine (hgv (F t (φ.symm x), ⟨t, ht⟩)).trans ?_
    simp [v]
  · obtain ⟨y, t, ht, rfl⟩ := hq'.exists_mem_Icc m
    rw [hgv (y, ⟨t, ht⟩)]
    refine (hgu (φ ((F t).symm y), ⟨t, ht⟩)).trans ?_
    simp [u]

end MappingTorusB.IsPresentation
