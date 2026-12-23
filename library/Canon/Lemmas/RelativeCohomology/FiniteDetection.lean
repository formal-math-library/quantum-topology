/-
Finitely many chains detect the cohomology of a space with finitely generated homology.
-/
import Canon.Lemmas.RelativeCohomology.IntegralDetection

/-!
# Finite detection of cohomology

When the integral homology of a space is finitely generated in two neighbouring degrees, finitely
many integral chains detect the cohomology in the upper one, for every group of coefficients: cycles
that generate the upper homology, and chains that are bounded by the relations between generators of
the lower one.

## Main results

* `AlgebraicTopology.exists_finite_detecting`.
-/

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- **Finite detection.**  If the homology of degrees `m` and `m + 1` is finitely generated, there
are finitely many integral chains of degree `m + 1` such that every cocycle with the value zero on
them is a coboundary. -/
theorem exists_finite_detecting (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (m : ℕ)
    [Module.Finite ℤ ((singularChainComplexB ℤ X).homology m)]
    [Module.Finite ℤ ((singularChainComplexB ℤ X).homology (m + 1))] :
    ∃ S : Set (singularChain X (m + 1)), S.Finite ∧ ∀ φ : singularCochain X A (m + 1),
      singularCoboundary R X A (m + 1) φ = 0 →
        (∀ c ∈ S, Finsupp.linearCombination ℤ φ c = 0) →
          ∃ η : singularCochain X A m, singularCoboundary R X A m η = φ := by
  classical
  let Z := relativeCycles X (∅ : Set X) m
  let d : singularChain X (m + 1) →ₗ[ℤ] Z :=
    (singularChainBoundary X (m + 1)).codRestrict Z (singularChainBoundary_mem_relativeCycles _ _)
  -- generators of the upper homology, and generators and relations of the lower one
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ)
    (M := (singularChainComplexB ℤ X).homology (m + 1))
  choose z hz using intCycleClass_surjective (X := X) (k := m + 1)
  obtain ⟨s, f, hf⟩ := Module.Finite.exists_fin' ℤ ((singularChainComplexB ℤ X).homology m)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (intCycleClass X m) f
    intCycleClass_surjective
  have hd : ∀ y : Z, intCycleClass X m y = 0 ↔ y ∈ LinearMap.range d := fun y =>
    (intCycleClass_eq_zero_iff y).trans ⟨fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩,
      fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩⟩
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (LinearMap.ker f)
  have hw : ∀ a ∈ LinearMap.ker f, ∃ w, d w = g a := fun a ha =>
    (hd _).1 ((LinearMap.congr_fun hg a).trans ha)
  choose! w hw using hw
  refine ⟨((fun h => (z h : singularChain X (m + 1))) '' G) ∪ (w '' T),
    (G.finite_toSet.image _).union (T.finite_toSet.image _), fun φ hφ hS => ?_⟩
  set e := Finsupp.linearCombination ℤ φ
  -- the cocycle has the value zero on all cycles
  have hcyc : ∀ c, singularChainBoundary X (m + 1) c = 0 → e c = 0 := by
    have htop : (LinearMap.ker (e ∘ₗ (relativeCycles X (∅ : Set X) (m + 1)).subtype)).map
        (intCycleClass X (m + 1)) = ⊤ := by
      rw [eq_top_iff, ← hG, Submodule.span_le]
      exact fun h hh => ⟨z h, hS _ (Or.inl ⟨h, hh, rfl⟩), hz h⟩
    intro c hc
    obtain ⟨c', hc', hcc⟩ : intCycleClass X (m + 1) ⟨c, mem_relativeCycles_empty hc⟩ ∈
        (LinearMap.ker (e ∘ₗ (relativeCycles X (∅ : Set X) (m + 1)).subtype)).map
          (intCycleClass X (m + 1)) := htop ▸ Submodule.mem_top
    obtain ⟨u, hu⟩ := (intCycleClass_eq_zero_iff
      (⟨c, mem_relativeCycles_empty hc⟩ - c')).1 (by rw [map_sub, hcc, sub_self])
    have h0 : e (singularChainBoundary X (m + 2) u) = 0 := by
      rw [← linearCombination_singularCoboundary_eq (R := R), hφ]
      exact Finsupp.linearCombination_zero_apply _ _
    rw [hu, Submodule.coe_sub, map_sub, sub_eq_zero] at h0
    exact h0.trans hc'
  -- its value as a function on the lower cycles
  let Φ : singularChain X (m + 1) × (Fin s → ℤ) →ₗ[ℤ] Z := d.coprod g
  have hΦ : Function.Surjective Φ := fun y => by
    obtain ⟨a, ha⟩ := hf (intCycleClass X m y)
    obtain ⟨c, hc⟩ := (hd (y - g a)).1 (by
      rw [map_sub, ← ha]
      exact sub_eq_zero.2 (LinearMap.congr_fun hg a).symm)
    exact ⟨(c, a), by simp [Φ, hc]⟩
  have hker : LinearMap.ker Φ ≤ LinearMap.ker (e ∘ₗ LinearMap.fst ℤ _ _) := by
    have hK : LinearMap.ker f ≤ ((LinearMap.ker e).map d).comap g := by
      rw [← hT, Submodule.span_le]
      exact fun a ha => ⟨w a, hS _ (Or.inr ⟨a, ha, rfl⟩), hw a (hT ▸ Submodule.subset_span ha)⟩
    rintro ⟨c, a⟩ h
    have h1 : d c + g a = 0 := h
    obtain ⟨c', hc', hca⟩ := hK (x := a) (by
      have h2 := congrArg (intCycleClass X m) h1
      rw [map_add, (hd (d c)).2 ⟨c, rfl⟩, zero_add, map_zero] at h2
      exact (LinearMap.congr_fun hg a).symm.trans h2)
    have h3 := hcyc (c + c') (congrArg Subtype.val (show d (c + c') = 0 by rw [map_add, hca, h1]))
    rw [map_add, LinearMap.mem_ker.1 hc', add_zero] at h3
    exact h3
  let L : Z →ₗ[ℤ] A := (LinearMap.ker Φ).liftQ _ hker ∘ₗ
    (Φ.quotKerEquivOfSurjective hΦ).symm.toLinearMap
  have hL : ∀ c, L (d c) = e c := fun c => by
    have h : (Φ.quotKerEquivOfSurjective hΦ).symm (d c) = (LinearMap.ker Φ).mkQ (c, 0) := by
      rw [LinearEquiv.symm_apply_eq]
      simp [Φ]
    show (LinearMap.ker Φ).liftQ _ hker ((Φ.quotKerEquivOfSurjective hΦ).symm (d c)) = _
    rw [h]
    rfl
  -- its extension to all chains
  have hZ : LinearMap.ker (singularChainBoundary X m) = Z := by
    ext y
    exact ⟨fun hy => mem_relativeCycles_empty hy,
      fun hy => singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ⟨y, hy⟩⟩
  obtain ⟨r, hr⟩ := (singularChainBoundary X m).exists_comp_subtype_eq_of_free
    (L ∘ₗ (LinearEquiv.ofEq _ _ hZ).toLinearMap)
  refine ⟨cochainOfLinearMap r, funext fun τ => ?_⟩
  rw [singularCoboundary_cochainOfLinearMap_apply]
  refine (LinearMap.congr_fun hr ⟨_, hZ.symm ▸ (d (Finsupp.single τ 1)).2⟩).trans
    ((hL (Finsupp.single τ 1)).trans ?_)
  rw [Finsupp.linearCombination_single, one_smul]

end AlgebraicTopology

end
