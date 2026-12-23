/-
The mapping torus depends only on the isotopy class of the homeomorphism.
-/
import Canon.Topology.Isotopy
import Canon.Lemmas.Topology.MappingTorus.Bundle
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# Isotopic homeomorphisms have the same mapping torus

Let `φ` and `ψ` be isotopic homeomorphisms of a compact Hausdorff space `X`, and `F` an isotopy
from `φ` to `ψ`.  The mapping torus of `φ` is the cylinder `X × [0, 1]` with `(x, 0)` glued to
`(φ x, 1)`, and the map `(x, t) ↦ (F t (φ⁻¹ x), t)` of the cylinder is the identity on the end
`t = 0`, is `ψ ∘ φ⁻¹` on the end `t = 1`, and so carries the gluing by `φ` to the gluing by `ψ`.
It descends to a continuous bijection of the mapping tori, which are compact Hausdorff spaces.

## Main statements

* `MappingTorusB.IsPresentation.exists_homeomorph_of_isotopicB`: the homeomorphism keeps the
  height in the cylinder.
* `MappingTorusB.IsPresentation.nonempty_homeomorph_of_isotopicB`: spaces presented as the
  mapping tori of two isotopic homeomorphisms are homeomorphic.
* `MappingTorusB.IsPresentation.exists_isPresentation_of_isotopicB`: a space presented as the
  mapping torus of `φ` is presented as the mapping torus of every homeomorphism isotopic to `φ`.
* `MappingTorusB.IsPresentation.nonempty_homeomorph_of_isotopicB_refl`: a space presented as the
  mapping torus of a homeomorphism isotopic to the identity is homeomorphic to `Circle × X`.
* `MappingTorusB.IsPresentation.conj_homeomorph`: the mapping torus may be presented on any
  space homeomorphic to the fibre.
* `MappingTorusB.IsPresentation.nonempty_homeomorph_circle_prod_of_forall_isotopicB`: if every
  homeomorphism of the fibre is isotopic to the identity or to `ρ`, a mapping torus is the
  product with the circle or the mapping torus of `ρ`.
-/

open Set Topology

namespace MappingTorusB

namespace IsPresentation

variable {X M M' : Type*} [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace M']
  {φ ψ : X ≃ₜ X} {q : X × ℝ → M} {q' : X × ℝ → M'}

/-- **Isotopic homeomorphisms have the same mapping torus, level by level.**  If `φ` and `ψ` are
isotopic homeomorphisms of a compact Hausdorff space, a space presented as the mapping torus of `φ`
is carried onto a space presented as the mapping torus of `ψ` by a homeomorphism that keeps the
height in the cylinder. -/
theorem exists_homeomorph_of_isotopicB [T2Space X] [CompactSpace X]
    (hq : IsPresentation φ q) (hq' : IsPresentation ψ q') (hφ : Homeomorph.IsotopicB φ ψ) :
    ∃ e : M ≃ₜ M', ∀ x : X, ∀ t ∈ Icc (0 : ℝ) 1, ∃ y : X, e (q (x, t)) = q' (y, t) := by
  obtain ⟨F⟩ := hφ
  have hinj : ∀ (t : unitInterval) (u v : X), F (t, u) = F (t, v) → u = v := fun t u v h =>
    (F.prop t).injective h
  have hsurj : ∀ (t : unitInterval) (y : X), ∃ u, F (t, u) = y := fun t y =>
    (F.prop t).surjective y
  have h0 : ∀ u, F (0, u) = φ u := fun u => F.apply_zero u
  have h1 : ∀ u, F (1, u) = ψ u := fun u => F.apply_one u
  -- the cylinder maps onto both mapping tori
  have hcq : IsQuotientMap fun a : X × unitInterval => q (a.1, (a.2 : ℝ)) :=
    hq.isQuotientMap_restrict_Icc
  have hΨc : Continuous fun a : X × unitInterval => q' (F (a.2, φ.symm a.1), (a.2 : ℝ)) :=
    hq'.continuous.comp ((F.continuous.comp (by fun_prop)).prodMk (by fun_prop))
  -- with the same identifications
  have hfib : ∀ (x y : X) (t s : unitInterval),
      q (x, (t : ℝ)) = q (y, (s : ℝ)) ↔
        q' (F (t, φ.symm x), (t : ℝ)) = q' (F (s, φ.symm y), (s : ℝ)) := by
    intro x y t s
    rw [hq.apply_eq_iff_of_mem_Icc t.2 s.2, hq'.apply_eq_iff_of_mem_Icc t.2 s.2]
    refine or_congr ?_ (or_congr ?_ ?_)
    · constructor
      · rintro ⟨rfl, hts⟩
        obtain rfl : t = s := Subtype.ext hts
        exact ⟨rfl, hts⟩
      · rintro ⟨hF, hts⟩
        obtain rfl : t = s := Subtype.ext hts
        exact ⟨φ.symm.injective (hinj t _ _ hF), hts⟩
    · refine and_congr_right fun ht => and_congr_right fun hs => ?_
      obtain rfl : t = 0 := Subtype.ext ht
      obtain rfl : s = 1 := Subtype.ext hs
      rw [h0, h1, φ.apply_symm_apply, ψ.injective.eq_iff]
      exact ⟨fun h => by rw [h, φ.symm_apply_apply], fun h => by rw [← h, φ.apply_symm_apply]⟩
    · refine and_congr_right fun ht => and_congr_right fun hs => ?_
      obtain rfl : t = 1 := Subtype.ext ht
      obtain rfl : s = 0 := Subtype.ext hs
      rw [h0, h1, φ.apply_symm_apply, ψ.injective.eq_iff]
      exact ⟨fun h => by rw [h, φ.symm_apply_apply], fun h => by rw [← h, φ.apply_symm_apply]⟩
  -- the map of the cylinder descends to a continuous bijection
  have : CompactSpace M := hq.compactSpace
  have : T2Space M' := hq'.t2Space
  let g : M → M' := fun m =>
    q' (F ((Function.surjInv hcq.surjective m).2, φ.symm (Function.surjInv hcq.surjective m).1),
      ((Function.surjInv hcq.surjective m).2 : ℝ))
  have hg : ∀ a : X × unitInterval,
      g (q (a.1, (a.2 : ℝ))) = q' (F (a.2, φ.symm a.1), (a.2 : ℝ)) := fun a =>
    (hfib _ _ _ _).1 (Function.surjInv_eq hcq.surjective (q (a.1, (a.2 : ℝ))))
  have hgc : Continuous g := by
    rw [hcq.continuous_iff]
    exact hΨc.congr fun a => (hg a).symm
  have hgi : Function.Injective g := by
    intro m m' h
    obtain ⟨a, rfl⟩ := hcq.surjective m
    obtain ⟨b, rfl⟩ := hcq.surjective m'
    rw [hg, hg] at h
    exact (hfib _ _ _ _).2 h
  have hgs : Function.Surjective g := by
    intro m'
    obtain ⟨y, s, hs, rfl⟩ := hq'.exists_mem_Icc m'
    obtain ⟨u, hu⟩ := hsurj ⟨s, hs⟩ y
    refine ⟨q (φ u, s), ?_⟩
    have h := hg (φ u, ⟨s, hs⟩)
    rw [φ.symm_apply_apply, hu] at h
    exact h
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hgc, hgi, hgs⟩).homeomorph, fun x t ht =>
    ⟨_, hg (x, ⟨t, ht⟩)⟩⟩

/-- **Isotopic homeomorphisms have the same mapping torus.**  If `φ` and `ψ` are isotopic
homeomorphisms of a compact Hausdorff space, a space presented as the mapping torus of `φ` is
homeomorphic to a space presented as the mapping torus of `ψ`. -/
theorem nonempty_homeomorph_of_isotopicB [T2Space X] [CompactSpace X]
    (hq : IsPresentation φ q) (hq' : IsPresentation ψ q') (hφ : Homeomorph.IsotopicB φ ψ) :
    Nonempty (M ≃ₜ M') :=
  let ⟨e, _⟩ := hq.exists_homeomorph_of_isotopicB hq' hφ
  ⟨e⟩

/-- A space presented as the mapping torus of a homeomorphism `φ` of a compact Hausdorff space
is also presented as the mapping torus of every homeomorphism isotopic to `φ`. -/
theorem exists_isPresentation_of_isotopicB [T2Space X] [CompactSpace X]
    (hq : IsPresentation φ q) (hφ : Homeomorph.IsotopicB φ ψ) :
    ∃ q' : X × ℝ → M, IsPresentation ψ q' := by
  obtain ⟨e⟩ := hq.nonempty_homeomorph_of_isotopicB (isPresentation_mk ψ) hφ
  exact ⟨e.symm ∘ mk ψ, (isPresentation_mk ψ).homeomorph_comp e.symm⟩

/-- If `φ` is isotopic to the identity of a compact Hausdorff space `X`, a space presented as
the mapping torus of `φ` is homeomorphic to the product `Circle × X`. -/
theorem nonempty_homeomorph_of_isotopicB_refl [T2Space X] [CompactSpace X]
    (hq : IsPresentation φ q) (hφ : Homeomorph.IsotopicB φ (Homeomorph.refl X)) :
    Nonempty (M ≃ₜ Circle × X) := by
  obtain ⟨e⟩ := hq.nonempty_homeomorph_of_isotopicB (isPresentation_prod_circle X) hφ
  exact ⟨e.trans (Homeomorph.prodComm X Circle)⟩

/-- A presentation of the mapping torus of `φ` and a homeomorphism `e` of the fibre onto a space
`Y` give a presentation of the mapping torus of the conjugate `e ∘ φ ∘ e⁻¹`, a homeomorphism of
`Y`, with the same target. -/
theorem conj_homeomorph {Y : Type*} [TopologicalSpace Y] (hq : IsPresentation φ q) (e : X ≃ₜ Y) :
    IsPresentation ((e.symm.trans φ).trans e) fun a : Y × ℝ => q (e.symm a.1, a.2) := by
  have key : ∀ (n : ℤ) (y : Y),
      e.symm ((((e.symm.trans φ).trans e) ^ n) y) = (φ ^ n) (e.symm y) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [zpow_add_one, zpow_add_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih]
      simp
    | pred n ih =>
      intro y
      rw [zpow_sub_one, zpow_sub_one, Homeomorph.mul_apply, Homeomorph.mul_apply, ih,
        Homeomorph.inv_apply, Homeomorph.inv_apply]
      simp
  exact hq.comp_homeomorph (e.symm.prodCongr (Homeomorph.refl ℝ)) fun n a =>
    Prod.ext (key n a.1) rfl

/-- Let `Y` be a compact Hausdorff space each of whose homeomorphisms is isotopic to the identity
or to a homeomorphism `ρ`.  A space presented as the mapping torus of a homeomorphism of a space
homeomorphic to `Y` is homeomorphic to `Circle × Y`, unless it is presented as the mapping torus
of `ρ`. -/
theorem nonempty_homeomorph_circle_prod_of_forall_isotopicB {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] (hq : IsPresentation φ q) (e : X ≃ₜ Y) (ρ : Y ≃ₜ Y)
    (hcls : ∀ θ : Y ≃ₜ Y,
      Homeomorph.IsotopicB θ (Homeomorph.refl Y) ∨ Homeomorph.IsotopicB θ ρ)
    (hρ : ∀ q' : Y × ℝ → M, ¬ IsPresentation ρ q') : Nonempty (M ≃ₜ Circle × Y) := by
  have hq' := hq.conj_homeomorph e
  rcases hcls ((e.symm.trans φ).trans e) with h | h
  · exact hq'.nonempty_homeomorph_of_isotopicB_refl h
  · obtain ⟨q'', hq''⟩ := hq'.exists_isPresentation_of_isotopicB h
    exact absurd hq'' (hρ q'')

end IsPresentation

end MappingTorusB
