/-
Excision for a space glued along a collared seam.
-/
import Canon.Lemmas.Topology.GluedSpaceCollar
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.AlgebraicTopology.RelativeMap

/-!
# Relative cohomology of a glued space modulo its second piece

For a seam collared on both sides, the first inclusion induces a bijection
`H^k(GluedSpace a b, B) → H^k(A, N)`.

Route: replace each subspace by its thickening along the collar and excise.

## Main results

* `GluedSpace.bijective_relativeCohomology_inl`: the excision isomorphism.
-/

universe u v w

open AlgebraicTopology Function Set Topology
open scoped unitInterval NNReal

noncomputable section

namespace GluedSpace

variable {A B N : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace N]
  {R : Type w} [CommRing R] {K : Type v} [AddCommGroup K] [Module R K]

/-- Modulo the second piece a glued space has the relative cohomology of the first piece modulo
the seam. -/
theorem bijective_relativeCohomology_inl {a : C(N, A)} {b : C(N, B)} (ha : IsClosedEmbedding a)
    (hb : IsClosedEmbedding b) {c₁ : C(ℝ≥0 × N, A)} {c₂ : C(ℝ≥0 × N, B)}
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂) (h₁ : ∀ y, c₁ (0, y) = a y)
    (h₂ : ∀ y, c₂ (0, y) = b y) (k : ℕ)
    (hm : MapsTo (⟨inl a b, continuous_inl⟩ : C(A, GluedSpace a b)) (range a)
      (range (inr a b))) :
    Bijective (relativeCohomology.map R K k
      (⟨inl a b, continuous_inl⟩ : C(A, GluedSpace a b)) hm) := by
  set f : C(A, GluedSpace a b) := ⟨inl a b, continuous_inl⟩
  set B' := range (inr a b) ∪ range (bicollar a b c₁ c₂) with hB'
  have hB'o : IsOpen B' :=
    isOpen_inr_thickening ha.injective hb.injective hc₁ hc₂.injective h₁ h₂
  -- the thickened second piece
  have hid : MapsTo (ContinuousMap.id (GluedSpace a b)) (range (inr a b)) B' :=
    fun _ hx => Or.inl hx
  have m1 := relativeCohomology.bijective_map_id_of_subsingleton R K (S := B')
    (T := range (inr a b)) (fun j => by
      obtain ⟨H, h0, h1, hfix⟩ :=
        exists_deformation_inr ha hb hc₁.isEmbedding hc₂.injective h₁ h₂
      exact relativeCohomology.subsingleton_of_homotopy R K j
        ⟨fun q => H (q.2, q.1), by fun_prop⟩ h0
        (fun t x hx => by
          show (H (x, t)).1 ∈ range (inr a b)
          rw [hfix x t hx]
          exact hx) h1) k hid
  -- the thickened seam
  have hfc : MapsTo f (range c₁) B' := fun x hx =>
    (preimage_inl_thickening ha.injective hb.injective hc₂.injective h₁ h₂).symm.subset hx
  have hac : MapsTo (ContinuousMap.id A) (range a) (range c₁) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨(0, y), h₁ y⟩
  have m3 := relativeCohomology.bijective_map_id_of_subsingleton R K (S := range c₁)
    (T := range a) (fun j => by
      let e : ℝ≥0 × N ≃ₜ range c₁ := hc₁.isEmbedding.toHomeomorph
      have hbot : ∀ x : range c₁, x.1 ∈ range a → (e.symm x).1 = 0 := by
        rintro x ⟨y, hy⟩
        have h : x = e (0, y) := Subtype.ext (hy.symm.trans (h₁ y).symm)
        rw [h, e.symm_apply_apply]
      refine relativeCohomology.subsingleton_of_homotopy R K j
        ⟨fun q => e (unitInterval.toNNReal (σ q.1) * (e.symm q.2).1, (e.symm q.2).2), by
          refine e.continuous.comp ((Continuous.mul ?_ (by fun_prop)).prodMk (by fun_prop))
          exact unitInterval.toNNReal_continuous.comp
            (unitInterval.continuous_symm.comp continuous_fst)⟩
        (fun x => by simp) (fun t x hx => ?_) fun x => ⟨(e.symm x).2, ?_⟩
      · show (e (_, (e.symm x).2)).1 ∈ range a
        rw [hbot x hx, mul_zero]
        exact ⟨(e.symm x).2, (h₁ _).symm⟩
      · show a _ = (e (_, (e.symm x).2)).1
        simp only [unitInterval.symm_one, show unitInterval.toNNReal 0 = 0 from rfl, zero_mul]
        exact (h₁ _).symm) k hac
  have m2 : Bijective (relativeCohomology.map R K k f hfc) := by
    have key : ∀ S : Set A, S = f ⁻¹' B' → ∀ h : MapsTo f S B',
        Bijective (relativeCohomology.map R K k f h) := by
      rintro S rfl h
      refine relativeCohomology.bijective_map_excision R K f
        (isClosedEmbedding_inl ha hb).isEmbedding B' ?_ k h
      refine eq_univ_of_forall fun x => ?_
      rw [hB'o.interior_eq]
      by_cases hx : x ∈ range (inr a b)
      · exact Or.inr (Or.inl hx)
      · refine Or.inl (mem_interior.2 ⟨(range (inr a b))ᶜ, fun y hy => ?_,
          (isClosedEmbedding_inr ha hb).isClosed_range.isOpen_compl, hx⟩)
        rcases exists_inl_or_inr y with ⟨p, rfl⟩ | ⟨q, rfl⟩
        · exact mem_range_self p
        · exact absurd (mem_range_self q) hy
    exact key _ (preimage_inl_thickening ha.injective hb.injective hc₂.injective h₁ h₂).symm hfc
  have e : (relativeCohomology.map R K k f hm).comp
      (relativeCohomology.map R K k (ContinuousMap.id _) hid) =
      (relativeCohomology.map R K k (ContinuousMap.id A) hac).comp
        (relativeCohomology.map R K k f hfc) := by
    rw [← relativeCohomology.map_comp R K k (ContinuousMap.id _) f hid hm
        (fun x hx => hid (hm hx)),
      ← relativeCohomology.map_comp R K k f (ContinuousMap.id A) hfc hac
        (fun x hx => hfc (hac hx))]
    exact relativeCohomology.map_congr R K k _ _ (ContinuousMap.ext fun _ => rfl)
  have h := m3.comp m2
  rw [← LinearMap.coe_comp, ← e, LinearMap.coe_comp, Bijective.of_comp_iff _ m1] at h
  exact h

end GluedSpace
