/-
Homeomorphisms and mapping classes permute the bracelets of integer laminations.
-/
import Canon.MarkedSurface.Lamination
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Surface.MappingClassGroup

/-!
# Naturality of the bracelets

A homeomorphism that maps the marked points onto themselves carries integer laminations to
integer laminations and acts on the skein algebra, sending bracelets to bracelets. A smooth
isotopy through the group of the mapping class group fixes each of the finitely many marked
points at all times, so the mapping class group acts.

## Main results

* `MarkedSurface.exists_algEquiv_image_bracelet`: the action of one homeomorphism;
* `MarkedSurface.exists_mod_action_bracelet`: the action of the mapping class group.
-/

open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- A homeomorphism that preserves the marked points carries integer laminations to integer
laminations. -/
theorem IsIntegerLamination.equivMapDomain {μ : Set S →₀ ℕ} (hμ : IsIntegerLamination M μ)
    (f : S ≃ₜ S) (hf : f '' M = M) :
    IsIntegerLamination M (Finsupp.equivMapDomain (Equiv.Set.congr f.toEquiv) μ) := by
  have hmem : ∀ D ∈ (Finsupp.equivMapDomain (Equiv.Set.congr f.toEquiv) μ).support,
      ∃ C ∈ μ.support, f '' C = D := fun D hD => by
    rw [Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply, ← Finsupp.mem_support_iff] at hD
    exact ⟨_, hD, (Equiv.Set.congr f.toEquiv).apply_symm_apply D⟩
  refine ⟨fun D hD => ?_, fun D hD D' hD' hne => ?_⟩
  · obtain ⟨C, hC, rfl⟩ := hmem D hD
    refine ⟨hf ▸ (hμ.1 C hC).1.image f, ?_⟩
    rw [← hf, ← Set.image_sdiff f.injective]
    exact (hμ.1 C hC).2.image f f.continuous.continuousOn
  · obtain ⟨C, hC, rfl⟩ := hmem D hD
    obtain ⟨C', hC', rfl⟩ := hmem D' hD'
    obtain ⟨h1, h2⟩ := hμ.2 C hC C' hC' fun e => hne (by rw [e])
    refine ⟨?_, fun h => h2 ?_⟩
    · rw [← Set.image_inter f.injective, ← hf]
      exact Set.image_mono h1
    · have h' := h.image f.symm
      conv at h' => arg 1; arg 2; rw [← hf]
      simpa [Set.image_image] using h'

/-- A homeomorphism that preserves the marked points acts on the skein algebra, sending the
class of each subset to that of its image and bracelets of laminations to bracelets. -/
theorem exists_algEquiv_image_bracelet (f : S ≃ₜ S) (hf : f '' M = M) :
    ∃ φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M,
      (∀ K : Set S, φ (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M (f '' K)) ∧
      ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
        φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ} := by
  have key := SkeinAlgebra.exists_ringEquiv_image f M
  rw [hf] at key
  obtain ⟨e, he⟩ := key
  let φ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M :=
    AlgEquiv.ofRingEquiv (f := e) fun n => map_intCast e n
  refine ⟨φ, he, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  refine ⟨_, hμ.equivMapDomain f hf, ?_⟩
  unfold bracelet
  rw [Finsupp.prod_equivMapDomain, map_finsuppProd φ]
  refine Finsupp.prod_congr fun C _ => ?_
  change (if f '' C ∩ M = ∅ then
      Polynomial.aeval (SkeinAlgebra.mk M (f '' C)) (Polynomial.Chebyshev.C ℤ (μ C))
    else SkeinAlgebra.mk M (f '' C) ^ μ C) = φ (if C ∩ M = ∅ then
      Polynomial.aeval (SkeinAlgebra.mk M C) (Polynomial.Chebyshev.C ℤ (μ C))
    else SkeinAlgebra.mk M C ^ μ C)
  have hiff : f '' C ∩ M = ∅ ↔ C ∩ M = ∅ := by
    conv_lhs => rw [← hf, ← Set.image_inter f.injective, Set.image_eq_empty]
  rw [show SkeinAlgebra.mk M (f '' C) = φ (SkeinAlgebra.mk M C) from (he C).symm]
  by_cases h : C ∩ M = ∅
  · rw [if_pos h, if_pos (hiff.2 h)]
    exact Polynomial.aeval_algHom_apply φ (SkeinAlgebra.mk M C) _
  · rw [if_neg h, if_neg (mt hiff.1 h), map_pow]

/-- Two automorphisms of the skein algebra that agree on the classes of curve diagrams are
equal. -/
theorem SkeinAlgebra.algEquiv_ext {φ ψ : SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M}
    (h : ∀ K : Set S, IsCurveDiagram M K → φ (SkeinAlgebra.mk M K) = ψ (SkeinAlgebra.mk M K)) :
    φ = ψ :=
  AlgEquiv.ext fun x => RingHom.congr_fun
    (SkeinAlgebra.ringHom_ext (F := φ.toRingEquiv.toRingHom) (G := ψ.toRingEquiv.toRingHom) h) x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The mapping class group acts on the skein algebra, the class of a diffeomorphism moving each
diagram by it, and preserves the bracelets. -/
theorem exists_mod_action_bracelet (o : Manifold.Orientation I S) (hM : M.Finite) :
    ∃ ρ : Surface.Mod o M →* (SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M),
      (∀ (f : Surface.diffeoGroup o M) (K : Set S), IsCurveDiagram M K →
        ρ (QuotientGroup.mk f) (SkeinAlgebra.mk M K) =
          SkeinAlgebra.mk M ((f : S ≃ₜ S) '' K)) ∧
      ∀ φ : Surface.Mod o M, ∀ b ∈ bracelet M '' {μ | IsIntegerLamination M μ},
        ρ φ b ∈ bracelet M '' {μ | IsIntegerLamination M μ} := by
  choose A hA hAb using fun f : Surface.diffeoGroup o M =>
    exists_algEquiv_image_bracelet (M := M) (f : S ≃ₜ S) f.2.2
  let P : Surface.diffeoGroup o M →* (SkeinAlgebra M ≃ₐ[ℤ] SkeinAlgebra M) :=
    MonoidHom.mk' A fun f g => SkeinAlgebra.algEquiv_ext fun K _ => by
      rw [AlgEquiv.mul_apply, hA, hA, hA, Subgroup.coe_mul, ← Set.image_comp]
      rfl
  have hker : Surface.smoothIsotopicToOne o M ≤ P.ker := fun f hf => by
    refine MonoidHom.mem_ker.2 (SkeinAlgebra.algEquiv_ext fun K hK => ?_)
    obtain ⟨F, hFG, hFs, hF0, hF1⟩ := Surface.mem_smoothIsotopicToOne.1 hf
    have hc : Continuous fun p : ℝ × S => F p.1 p.2 := hFs.continuous
    -- a marked point runs in the finite set of marked points, so it rests
    have hfix : ∀ t, ∀ x ∈ M, F t x = x := fun t x hx => by
      have hcx : Continuous fun s : ℝ => F s x := hc.comp (continuous_id.prodMk continuous_const)
      have h : F t x = F 1 x :=
        isPreconnected_univ.constant_of_mapsTo hM.isDiscrete hcx.continuousOn
          (fun s _ => (hFG s).2.subset ⟨x, hx, rfl⟩) (Set.mem_univ t) (Set.mem_univ 1)
      rw [h, hF1]
      rfl
    show A f (SkeinAlgebra.mk M K) = SkeinAlgebra.mk M K
    rw [hA]
    have hK' : IsCurveDiagram M ((f : S ≃ₜ S) '' K) := by
      have := hK.image (f : S ≃ₜ S)
      rwa [f.2.2] at this
    refine (SkeinAlgebra.mk_eq_of_ambientIsotopic hK hK'
      ⟨fun t => F (1 - t), hc.comp ((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd), ?_,
        fun t => hfix _, ?_⟩).symm
    · show F (1 - ((0 : unitInterval) : ℝ)) = Homeomorph.refl S
      rw [Set.Icc.coe_zero, sub_zero, hF1]
      rfl
    · show F (1 - ((1 : unitInterval) : ℝ)) '' K = _
      rw [Set.Icc.coe_one, sub_self, hF0]
  refine ⟨QuotientGroup.lift (Surface.smoothIsotopicToOne o M) P hker, fun f K _ => hA f K, ?_⟩
  intro φ
  induction φ using QuotientGroup.induction_on with
  | H f => exact hAb f

end MarkedSurface
