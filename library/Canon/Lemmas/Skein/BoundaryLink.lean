/-
Framed links of a boundary surface pushed into a collar: the operator of a framed link of the
boundary exists and is unique.
-/
import Canon.Lemmas.Skein.CollarAction
import Canon.Lemmas.Skein.FlatBand

/-!
# Framed links of a boundary surface in a collar

A framed link `Φ` of a surface `F`, a union of disjoint annuli in `F`, gives the framed link
`Φ × {0}` of the thickened surface `F × ℝ`.  Along an end collar `e : F × ℝ → M` the class of
this framed link acts on the skein module of `M`; the operator is the only linear map which
sends the class of a framed link `L` of `M` to the class of `e (Φ × {2}) ∪ s (L)`, where `s` is
the shrinking along the collar.

## Main results

* `Skein.FramedLink.exists_coe_eq_prod_zero`: the flat copy `Φ × {0}` is a framed link.
* `Skein.IsCollarOfEnd.existsUnique_linearMap_boundaryLink`: existence and uniqueness of the
  operator of a framed link of the boundary.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {oF : Manifold.Orientation I F} {o : Manifold.Orientation I' M}
  {e : F × ℝ → M}

omit [FiniteDimensional ℝ E] in
/-- The annuli of a framed link `Φ` of a surface `F`, placed at the height `0`, form a framed
link of the thickened surface `F × ℝ`. -/
theorem FramedLink.exists_coe_eq_prod_zero [T2Space F] (Φ : FramedLink I F) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = (Φ : Set F) ×ˢ {0} := by
  obtain ⟨n, τ, hτ, h⟩ := Φ.exists_bands
  have h' : (Φ : Set F) = bandSet τ := h
  exact ⟨⟨_, n, fun i => tilt (τ i) 0, isBandFamily_tilt hτ 0, rfl⟩, by
    rw [h', ← bandSet_tilt_zero]
    rfl⟩

omit [TopologicalSpace F] [TopologicalSpace M] in
/-- The outer copy of a subset of the level of height `0` of the thickened surface is its copy
at the height `2` of the collar. -/
theorem Collar.outer_image_prod_zero (e : F × ℝ → M) (S : Set F) :
    Collar.outer e '' (S ×ˢ {0}) = e '' (S ×ˢ {2}) := by
  have h2 : Collar.lift 0 = 2 := by
    unfold Collar.lift
    rw [Real.exp_zero]
    norm_num
  ext w
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht' : t = 0 := ht
    subst ht'
    exact ⟨(x, 2), ⟨hx, rfl⟩, by rw [Collar.outer, h2]⟩
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht' : t = 2 := ht
    subst ht'
    exact ⟨(x, 0), ⟨hx, rfl⟩, by rw [Collar.outer, h2]⟩

variable (R : Type*) [CommRing R] (A : Rˣ) [T2Space F] [T2Space M]

/-- **The operator of a framed link of the boundary.**  Let `e` be an end collar of `M` and `Φ`
a framed link of the surface `F`.  There is exactly one linear endomorphism of the skein module
of `M` which sends the class of every framed link `L` of `M` to the class of the framed link
`e (Φ × {2}) ∪ s (L)`, where `s` is the shrinking along the collar.  It is the action of the
class of the flat framed link `Φ × {0}` of the thickened surface. -/
theorem IsCollarOfEnd.existsUnique_linearMap_boundaryLink (h : IsCollarOfEnd oF o e)
    (Φ : FramedLink I F) :
    ∃! T : Module.End R (SkeinModule o R A), ∀ L K : FramedLink I' M,
      (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) →
        T (SkeinModule.mk o R A L) = SkeinModule.mk o R A K := by
  obtain ⟨Φ₀, hΦ₀⟩ := Φ.exists_coe_eq_prod_zero
  have key : ∀ L K : FramedLink I' M,
      (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) →
        collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A Φ₀)
          (SkeinModule.mk o R A L) = SkeinModule.mk o R A K := fun L K hK =>
    h.collarAction_mk_mk R A (by rw [hK, hΦ₀, Collar.outer_image_prod_zero])
  refine ⟨collarAction h R A (SkeinModule.mk (thickenedOrientation oF) R A Φ₀), key,
    fun T hT => SkeinModule.hom_ext o R A fun L => ?_⟩
  obtain ⟨K, hK⟩ := FramedLink.exists_coe_eq_image_union_image
    (Collar.contMDiff_level h.1.contMDiff Collar.contDiff_lift)
    (Collar.injective_level h.2.1 Collar.deriv_lift_pos)
    (Collar.preserves_level h.1.contMDiff h.2.2.1 Collar.contDiff_lift Collar.deriv_lift_pos)
    (Collar.contMDiff_shrink h.1 h.2.1 h.2.2.2) (Collar.injective_shrink h.2.1)
    (Collar.preserves_shrink h.1 h.2.1 h.2.2.1 h.2.2.2)
    (Collar.disjoint_range_outer_shrink h.2.1) Φ₀ L
  have hK' : (K : Set M) = e '' ((Φ : Set F) ×ˢ {2}) ∪ Collar.shrink e '' (L : Set M) := by
    rw [hK, hΦ₀, ← Collar.outer_image_prod_zero]
    rfl
  exact (hT L K hK').trans (key L K hK').symm

end Skein
