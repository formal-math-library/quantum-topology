import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.LinkCircle

/-!
# The framing of the solid tori beside the triangles

The solid torus over a triangle is charted by a circle times a disc so that the first coordinate
is the meridional angle, which the radial projections of the simplices keep.

## Main results

* `Canon.CraneYetter.exists_triangleTorusChart`: the chart by meridional angles.
-/

open Set Metric

noncomputable section

namespace Canon.CraneYetter

variable {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V} {c d : ℝ}

/-- The solid torus over a triangle with a circle as link, charted on all of the plane: the first
coordinate is the meridional angle. -/
theorem exists_triangleTorusChart {p : Fin 3 → V} (hp : Function.Injective p)
    (hdim : ∀ f ∈ K.faces, Finset.univ.image p ⊆ f → f.card ≤ 5)
    (hconn : (SimplicialComplex.linkGraph K (Finset.univ.image p)).Connected)
    (h2 : ∀ x, ((SimplicialComplex.linkGraph K (Finset.univ.image p)).neighborSet x).ncard = 2)
    (hV : 4 ≤ Fintype.card V) (hc : 0 < c) (hd : 0 < d) (hcd : c + 3 * d < 1) :
    ∃ σ : Circle × ℂ → V → ℝ, Continuous σ ∧ InjOn σ {x | ‖x.2‖ ≤ 1} ∧
      σ '' {x | ‖x.2‖ ≤ 1} = triangleTorus K c d (Finset.univ.image p) ∧
      (∀ x, σ x ∈ triangleTorus K c d (Finset.univ.image p)) ∧
      (∀ x, ‖x.2‖ ≤ 1 → (drop (σ x) = d ↔ ‖x.2‖ = 1)) ∧
      ∀ x, meridian p (σ x) = x.1 := by
  obtain ⟨σ, hrim, hmer⟩ := exists_triangleTorusHomeomorph K hp hdim hconn h2 hV hc hd hcd
  let clamp : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    have h1 : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1, mul_one]
    exact le_max_right _ _⟩
  have hcl : ∀ z, ‖z‖ ≤ 1 → (clamp z : ℂ) = z := fun z hz => by simp [clamp, max_eq_left hz]
  have hclc : Continuous clamp := by
    refine (((continuous_const.max continuous_norm).inv₀ fun z => ?_).smul continuous_id).subtype_mk
      _
    exact (zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖z‖)).ne'
  refine ⟨fun x => (σ (x.1, clamp x.2)).1, continuous_subtype_val.comp
    (σ.continuous.comp (continuous_fst.prodMk (hclc.comp continuous_snd))),
    fun x hx y hy h => ?_, ?_, fun x => (σ _).2, fun x hx => ?_, fun x => hmer _ _⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (σ.injective (Subtype.ext h))
    exact Prod.ext h1 (by rw [← hcl _ hx, h2, hcl _ hy])
  · refine Subset.antisymm (image_subset_iff.2 fun x _ => (σ _).2) fun y hy => ?_
    obtain ⟨⟨θ, z⟩, h⟩ := σ.surjective ⟨y, hy⟩
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    refine ⟨(θ, z.1), hz, ?_⟩
    show (σ (θ, clamp z)).1 = y
    rw [show clamp z = z from Subtype.ext (hcl _ hz), h]
  · rw [hrim, hcl _ hx]

end Canon.CraneYetter

end
