/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.Developed
import Canon.Lemmas.Teichmuller.Penner.IdealArea

/-!
# The Fuchsian group of a family of horocycle vectors

When the vectors of the cusps develop the universal cover, the matrices that move the vectors as
deck transformations move the cusps form a discrete group acting freely; the projection read on
the upper half-plane is its quotient map, and finitely many ideal triangles, of finite area,
cover the surface.

## Main statements

* `Teichmuller.exists_isUniformization_developed`: the uniformisation.
* `Teichmuller.exists_finite_area_developed`: a set of finite area maps onto the surface.
-/

open UpperHalfPlane Topology Filter MeasureTheory FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

namespace Teichmuller

/-- The side function does not change when the vectors change their signs. -/
theorem horoSide_congr_of_eq_or_neg (z : ℍ) {U V U' V' : ℝ × ℝ} (hU : U' = U ∨ U' = -U)
    (hV : V' = V ∨ V' = -V) : horoSide z U' V' = horoSide z U V := by
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;>
    simp only [horoSide, horoPair, vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ}

/-- **The uniformisation.**  The matrices moving the vectors as deck transformations move the
cusps form a Fuchsian group uniformising the surface. -/
theorem exists_isUniformization_developed (T : IdealTriangulation G p cusp ι) (Φ : E ≃ₜ ℍ)
    (heq : ∀ (g : G) (N : SL(2, ℝ)),
      (∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) →
        ∀ e, Φ (g • e) = N • Φ e)
    (hex : ∀ g : G, ∃ N : SL(2, ℝ), ∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) :
    ∃ Δ : Subgroup SL(2, ℝ), IsUniformization Δ (p ∘ Φ.symm) ∧
      ∀ N, N ∈ Δ ↔ ∃ g : G, ∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c) := by
  let Δ : Subgroup SL(2, ℝ) :=
    { carrier := {N | ∃ g : G, ∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)}
      one_mem' := ⟨1, fun c => Or.inl (by rw [mobVec_one, one_smul])⟩
      mul_mem' := by
        rintro M N ⟨g, hg⟩ ⟨g', hg'⟩
        refine ⟨g * g', fun c => ?_⟩
        rw [mobVec_mul, mul_smul]
        rcases hg' c with h' | h' <;> rcases hg (g' • c) with h | h <;>
          simp [h', h, mobVec_neg]
      inv_mem' := by
        rintro N ⟨g, hg⟩
        refine ⟨g⁻¹, fun c => ?_⟩
        have key : ∀ w, mobVec N⁻¹ (mobVec N w) = w := fun w => by
          rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
        have h := hg (g⁻¹ • c)
        rw [smul_inv_smul] at h
        rcases h with h | h
        · exact Or.inl ((congrArg _ h.symm).trans (key _))
        · right
          have := (congrArg (mobVec N⁻¹) h.symm).trans (key _)
          rw [mobVec_neg] at this
          rw [← this, neg_neg] }
  have hp := T.isQuotientCoveringMap
  have hloc : IsLocalHomeomorph (p ∘ Φ.symm) :=
    hp.isCoveringMap.isLocalHomeomorph.comp Φ.symm.isLocalHomeomorph
  have hfib : ∀ z w : ℍ, p (Φ.symm z) = p (Φ.symm w) ↔ ∃ N ∈ Δ, N • z = w := by
    intro z w
    constructor
    · intro h
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 h.symm
      obtain ⟨N, hN⟩ := hex g
      refine ⟨N, ⟨g, hN⟩, ?_⟩
      have e := heq g N hN (Φ.symm z)
      simp only at hg
      rw [hg, Φ.apply_symm_apply, Φ.apply_symm_apply] at e
      exact e.symm
    · rintro ⟨N, ⟨g, hN⟩, rfl⟩
      have e := heq g N hN (Φ.symm z)
      rw [Φ.apply_symm_apply] at e
      rw [← e, Φ.symm_apply_apply]
      exact (hp.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).symm
  refine ⟨Δ, ⟨discreteTopology_of_wandering Δ fun z => ?_, hp.toIsQuotientMap.comp
    Φ.symm.isQuotientMap, hloc, hfib⟩, fun N => Iff.rfl⟩
  obtain ⟨U, hU, hz, hinj⟩ := hloc.isLocallyInjective z
  refine ⟨U, hU.mem_nhds hz, fun N w hw hNw => hinj hNw hw ?_⟩
  exact ((hfib w _).2 ⟨N, N.2, rfl⟩).symm

/-- **Finite area.**  Finitely many ideal triangles of vectors cover the surface. -/
theorem exists_finite_area_developed (T : IdealTriangulation G p cusp ι) (Φ : E ≃ₜ ℍ) {m M : ℝ}
    (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) (hm : 0 < m)
    (hlo : ∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|)
    (hhi : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M)
    (heq : ∀ (g : G) (N : SL(2, ℝ)),
      (∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) →
        ∀ e, Φ (g • e) = N • Φ e)
    (hex : ∀ g : G, ∃ N : SL(2, ℝ), ∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) :
    ∃ D : Set ℍ, (p ∘ Φ.symm) '' D = Set.univ ∧ volume D < ⊤ := by
  obtain ⟨n, T₀, π, -, -, h3, h4, -⟩ := T.exists_surface
  choose cv cx cy hc hπ using h3
  refine ⟨⋃ q, {z | horoSide z (u (cv q)) (u (cx q)) ≤ 0 ∧ horoSide z (u (cx q)) (u (cy q)) ≤ 0 ∧
    horoSide z (u (cy q)) (u (cv q)) ≤ 0}, Set.eq_univ_of_forall fun s => ?_, ?_⟩
  · obtain ⟨e, rfl⟩ := T.isQuotientCoveringMap.toIsQuotientMap.surjective s
    obtain ⟨a, b, c, habc, h5, h6, h7⟩ := exists_corner_horoSide_nonpos hin hu hm hlo hhi (Φ e)
    obtain ⟨g, hg⟩ := (h4 _ _ _ a b c (hc (π (a, b, c))) habc).1 (hπ _)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    obtain ⟨ga, gb, gc⟩ := hg
    obtain ⟨N, hN⟩ := hex g
    refine ⟨N⁻¹ • Φ e, Set.mem_iUnion.2 ⟨π (a, b, c), ?_⟩, ?_⟩
    · have key : ∀ x y, horoSide (N⁻¹ • Φ e) (u x) (u y) =
          horoSide (Φ e) (u (g • x)) (u (g • y)) := fun x y => by
        rw [← horoSide_smul N, smul_inv_smul]
        exact horoSide_congr_of_eq_or_neg _ (hN x) (hN y)
      simp only [Set.mem_ofPred_eq, key, ga, gb, gc]
      exact ⟨h5, h6, h7⟩
    · obtain ⟨x, hx⟩ := Φ.surjective (N⁻¹ • Φ e)
      have e1 : Φ (g • x) = Φ e := by rw [heq g N hN, hx, smul_inv_smul]
      rw [← hx, Function.comp_apply, Φ.symm_apply_apply, ← Φ.injective e1]
      exact (T.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩).symm
  · refine (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun q _ => ?_)
    refine volume_horoSide_nonpos_lt_top ?_
    exact hu _ _ _ (T.isEdge_comm.mp (hc q).2.2.2) (hc q).1

end Teichmuller
