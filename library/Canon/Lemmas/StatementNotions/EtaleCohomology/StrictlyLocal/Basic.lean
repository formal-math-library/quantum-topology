import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Rings over which étale covers split

A ring `C` *has étale sections* if every faithfully flat étale `C`-algebra has a map of
`C`-algebras to `C`. A local ring with this property is what is called strictly local. Higher étale
cohomology of such a ring is zero.

## Main results

* `HasEtaleSections.exists_algHom_comap_eq`: over a local ring with étale sections, an étale
  algebra has a section through every given prime over the closed point.
* `HasEtaleSections.exists_completeOrthogonalIdempotents`: over such a ring, a finite algebra is a
  finite product of local rings.
-/

universe u v

open IsLocalRing TensorProduct

namespace StatementNotions

/-- A ring `C` *has étale sections* if every faithfully flat étale `C`-algebra `E` has a map of
`C`-algebras `E → C`. -/
class HasEtaleSections (C : Type u) [CommRing C] : Prop where
  /-- Every faithfully flat étale algebra has a section. -/
  nonempty_algHom (E : Type u) [CommRing E] [Algebra C E] [Algebra.Etale C E]
    [Module.FaithfullyFlat C E] : Nonempty (E →ₐ[C] C)

namespace HasEtaleSections

variable (C : Type u) [CommRing C] [IsLocalRing C]

/-- A flat algebra over a local ring with a prime over the closed point is faithfully flat. -/
theorem faithfullyFlat_of_liesOver {E : Type v} [CommRing E] [Algebra C E] [Module.Flat C E]
    (P : Ideal E) [P.IsPrime] [hP : P.LiesOver (maximalIdeal C)] : Module.FaithfullyFlat C E := by
  refine ⟨fun m hm h => ?_⟩
  rw [Ideal.smul_top_eq_map, eq_maximalIdeal hm, Submodule.restrictScalars_eq_top_iff] at h
  refine ‹P.IsPrime›.ne_top (top_le_iff.1 (h ▸ Ideal.map_le_iff_le_comap.2 ?_))
  exact (hP.over).le

variable [HasEtaleSections C]

/-- Over a local ring with étale sections, an étale algebra has a section through every given prime
over the closed point. -/
theorem exists_algHom_comap_eq (E : Type u) [CommRing E] [Algebra C E] [Algebra.Etale C E]
    (P : Ideal E) [P.IsPrime] [P.LiesOver (maximalIdeal C)] :
    ∃ s : E →ₐ[C] C, (maximalIdeal C).comap s = P := by
  obtain ⟨r, hr, h⟩ := Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver (maximalIdeal C) P
  have : Algebra.Etale C (Localization.Away r) :=
    .comp C E (Localization.Away r)
  have hd : Disjoint (Submonoid.powers r : Set E) P := by
    rwa [Ideal.disjoint_powers_iff_notMem_of_isPrime]
  let Q := P.map (algebraMap E (Localization.Away r))
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers r) _ _ ‹_› hd
  have : Q.LiesOver P := IsLocalization.liesOver_map_of_isPrime_disjoint (.powers r) _ hd
  have : Q.LiesOver (maximalIdeal C) := .trans _ P _
  have := faithfullyFlat_of_liesOver C Q
  obtain ⟨s⟩ := nonempty_algHom (C := C) (Localization.Away r)
  refine ⟨s.comp (IsScalarTower.toAlgHom C E _), ?_⟩
  by_contra hne
  have hover : ((maximalIdeal C).comap (s.comp (IsScalarTower.toAlgHom C E _))).LiesOver
      (maximalIdeal C) := ⟨by
    ext x
    simp [Ideal.mem_comap]⟩
  have hmem := h _ inferInstance hne hover
  rw [Ideal.mem_comap, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', mem_maximalIdeal] at hmem
  exact hmem ((IsLocalization.Away.algebraMap_isUnit r).map s)

/-- Over a local ring with étale sections, a finite algebra is a finite product of local rings: it
has complete orthogonal idempotents each of which lies outside at most one maximal ideal. -/
theorem exists_completeOrthogonalIdempotents (D : Type v) [CommRing D] [Algebra C D]
    [Module.Finite C D] : ∃ (n : ℕ) (e : Fin n → D), CompleteOrthogonalIdempotents e ∧
      ∀ i (Q Q' : Ideal D), Q.IsMaximal → Q'.IsMaximal → e i ∉ Q → e i ∉ Q' → Q = Q' := by
  obtain ⟨E, _, _, _, P, _, _, n, e, he, P', _, _, -, -, h⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (S := D) (maximalIdeal C)
  obtain ⟨s, hs⟩ := exists_algHom_comap_eq C E P
  let φ : E ⊗[C] D →ₐ[C] D := Algebra.TensorProduct.lift ((Algebra.ofId C D).comp s)
    (AlgHom.id C D) fun _ _ => .all _ _
  have hφ : Function.Surjective φ := fun d => ⟨1 ⊗ₜ d, by simp [φ]⟩
  have hQ (Q : Ideal D) (hQ : Q.IsMaximal) : (Q.comap φ).LiesOver P := by
    refine ⟨?_⟩
    have : Q.under C = maximalIdeal C := eq_maximalIdeal inferInstance
    rw [← hs, ← this]
    ext x
    simp [φ, Ideal.mem_comap, Algebra.ofId_apply]
  refine ⟨n + 1, φ ∘ e, he.map φ.toRingHom, fun i Q Q' hQm hQm' hi hi' => ?_⟩
  have hp := h (Q.comap φ) inferInstance (hQ Q hQm)
  have hp' := h (Q'.comap φ) inferInstance (hQ Q' hQm')
  induction i using Fin.lastCases with
  | last => exact absurd hp.1 hi
  | cast i =>
    exact Ideal.comap_injective_of_surjective φ hφ ((hp.2 i hi).trans (hp'.2 i hi').symm)

end HasEtaleSections

end StatementNotions
