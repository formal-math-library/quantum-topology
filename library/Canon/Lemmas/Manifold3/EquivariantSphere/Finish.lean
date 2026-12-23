/-
A bad trace with equal or disjoint translates contradicts irreducibility below.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.EmbeddedImage
import Canon.Lemmas.Manifold3.EquivariantSphere.EquivariantFill
import Canon.Lemmas.Manifold3.EquivariantSphere.FixedPointSquare

/-!
# The end of the equivariant sphere theorem

A group of translations without involutions acts freely on the polyhedron and the orbits are the
fibres of a covering of an irreducible space.  If a trace has only bad fills and its translates
are equal or disjoint, an equivariant fill is a bad sphere with equal or disjoint translates.  A
translation keeping it squares to one with a fixed point, so it is trivial; the sphere has an
embedded image, so it bounds a ball after all.

## Main results

* `EquivariantSphere.false_of_disjoint_translates`
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} {T : Set (Finset V)} {τ : Set (V → ℝ)} {G : Subgroup (Equiv.Perm V)}
  {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Descent of a bad trace**: over an irreducible space there is no bad trace whose translates
are equal or disjoint. -/
theorem false_of_disjoint_translates (hT : IsManifoldComplex T)
    (hG : ∀ g ∈ G, ∀ s ∈ T, g.finsetCongr s ∈ T)
    (hfree : ∀ g ∈ G, g ≠ 1 → ∀ p ∈ polyhedron T, translate g p ≠ p)
    (h2 : ∀ g ∈ G, g * g = 1 → g = 1) {π : polyhedron T → M} (hπ : IsCoveringMap π)
    (horbit : ∀ a b, π a = π b → ∃ g ∈ G, translate g (a : V → ℝ) = b)
    (hM : Manifold3.IsIrreducible M) (hτ : IsTrace T τ)
    (hτG : ∀ g ∈ G, translate g '' τ = τ ∨ Disjoint τ (translate g '' τ))
    (hbad : ∀ q r, IsFillData T τ q r → IsBadSphere T (fill T τ q r)) : False := by
  obtain ⟨q, r, hdata, hmove⟩ := exists_fillData_translate hT hτ hG hfree hτG
  obtain ⟨c, hc, hcS, hnb⟩ := hbad q r hdata
  refine hnb (Manifold3.boundsBall_of_injOn hπ hM hc ?_)
  rintro a ha b hb hab
  obtain ⟨g, hg, hgab⟩ := horbit a b hab
  suffices hg1 : g = 1 by
    subst hg1
    exact Subtype.ext (translate_one.symm.trans hgab)
  have haS : (a : V → ℝ) ∈ fill T τ q r := hcS ▸ mem_image_of_mem _ ha
  have hbS : (b : V → ℝ) ∈ fill T τ q r := hcS ▸ mem_image_of_mem _ hb
  rcases hmove g hg with heq | hdisj
  · -- the translation moves the sphere to itself, so its square has a fixed point
    let j : sphere (0 : E3) 1 → V → ℝ := fun s => (c (s, 0) : V → ℝ)
    have hj : IsEmbedding j :=
      IsEmbedding.subtypeVal.comp (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    have hjr : range j = fill T τ q r := by
      rw [← hcS, ← range_comp]
      rfl
    let e : sphere (0 : E3) 1 ≃ₜ range j := hj.toHomeomorph
    let f : C(sphere (0 : E3) 1, sphere (0 : E3) 1) :=
      ⟨fun s => e.symm ⟨translate g (j s), hjr ▸ heq ▸ mem_image_of_mem _ (hjr ▸ mem_range_self s)⟩,
        e.symm.continuous.comp
          (((translate g).continuous.comp hj.continuous).subtype_mk _)⟩
    have hf : ∀ s, j (f s) = translate g (j s) := fun s =>
      congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨x, hx⟩ := exists_apply_apply_eq f
    refine h2 g hg (Classical.byContradiction fun hne => hfree (g * g) (mul_mem hg hg) hne (j x)
      (c (x, 0)).2 ?_)
    rw [translate_mul, ← hf, ← hf, hx]
  · exact absurd (hgab ▸ mem_image_of_mem _ haS) (disjoint_left.1 hdisj hbS)

end EquivariantSphere

end
