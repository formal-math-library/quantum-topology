/-
The boundary strata under forgetting a third point.
-/
import Canon.Lemmas.StableMappingClass.Recon.Givental.Edgeless
import Canon.Lemmas.StableMappingClass.Recon.Givental.Facts

/-!
# The boundary strata under forgetting

A stratum of `M(G, 3)` over the boundary of `M(G, 2)` is invisible on the smooth curves.  One in
the section at the `i`th point is the class `D_i` times a class `y` from below: it pushes to `y`
and restricts to `-ψ_i y` on its section and to zero on the other.  So the coefficient of a
push-forward of an action is that of its term without edges less two coefficients on the sections.

## Main results

* `IsStableCoefficient.stratum_eq_zero`: the identity for one stratum.
* `IsStableCoefficient.apply_push_action`: the coefficient for an action.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {G : ℕ} {hG2 : 2 < 2 * G + 2} {z : ℂ} {N : ℕ}
  {φ : ℕ → ℕ → ComplexCohomology (M.space G 2) →ₗ[ℂ] ℂ} (hφ : IsStableCoefficient M G z N φ)
  {Q : ComplexCohomology (M.space G 3) →ₗ[ℂ] ComplexCohomology (M.space G 2)}
  (H : IntersectionFacts M) (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M) (hG : ForgetFacts M)
  (hS : StrataFacts M) (pt : M.space 0 3)

include hF hG pt in
/-- The class of one section restricts to zero on the other. -/
theorem pullback_sectionMap_sectionClass_of_ne {g m : ℕ} (h : 2 < 2 * g + (m + 1))
    {i j : Fin (m + 1)} (hij : j ≠ i) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M j pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    ComplexCohomology.pullback (sectionMap M i pt) D = 0 := by
  have hψ := hG.psiClass_castSucc g m h j pt D hD
  rw [show D = M.psiClass j.castSucc - ComplexCohomology.pullback (M.forget h) (M.psiClass j) from
      eq_sub_of_add_eq' hψ.symm, map_sub, singularCohomologyRingMap_map,
    hG.forget_sectionMap g m h, singularCohomologyRingMap_id, AlgHom.id_apply,
    pullback_sectionMap_psiClass_of_ne hF h hij pt, sub_self]

include hφ H hM hF hG hS pt

/-- **One stratum.** -/
theorem IsStableCoefficient.stratum_eq_zero (hQ : IsForgetMap M hG2 Q) {k : ℕ} (hk : k + 1 ≤ N)
    (Γ : StableGraph G 3) (hΓ : Γ.numEdges ≠ 0)
    {α : ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w))}
    {β : ComplexCohomology (M.space G 3)}
    (hβ : IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral G 3)
      α β) :
    φ k 0 (Q β) + φ (k + 1) 0 (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt) β) +
      φ k 1 (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt) β) = 0 := by
  have hcomp : IsPushforward ((M.forget hG2).comp (M.glueGraph Γ))
      (M.productIntegral Γ.genus Γ.valence) (M.integral G 2) α (Q β) := IsPushforward.comp hβ (hQ β)
  rcases hS.strata G hG2 pt Γ hΓ with hout | ⟨i, hi⟩
  · -- over the boundary
    have h1 : ComplexCohomology.pullback (smoothInclusion M G 2) (Q β) = 0 :=
      hS.restrict_eq_zero G 2 hG2 _ _ _ _ _
        ((M.toModularGluingData.boundary G 2)ᶜ : Set (M.space G 2))
        (hS.isOpen_smooth G 2)
        (fun x hx => hx (hout x)) hcomp
    have h2 : ∀ i : Fin 2, ComplexCohomology.pullback (smoothInclusion M G 2)
        (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) i pt) β) = 0 := by
      intro i
      let U : Set (M.space G 3) := M.forget hG2 ⁻¹' (M.toModularGluingData.boundary G 2)ᶜ
      have hU : ComplexCohomology.pullback ((ContinuousMap.id (M.space G 3)).restrict U) β = 0 :=
        hS.restrict_eq_zero G 3 (by omega) _ _ _ _ _ U
          ((hS.isOpen_smooth G 2).preimage (M.forget hG2).continuous) (fun x hx => hx (hout x)) hβ
      have hmem : ∀ y : ((M.toModularGluingData.boundary G 2)ᶜ : Set (M.space G 2)),
          sectionMap M (g := G) (m := 1) i pt (y : M.space G 2) ∈ U := fun y => by
        show M.forget hG2 (sectionMap M i pt (y : M.space G 2)) ∈
          ((M.toModularGluingData.boundary G 2)ᶜ : Set (M.space G 2))
        rw [← ContinuousMap.comp_apply, hG.forget_sectionMap G 1 hG2]
        exact y.2
      let j : C(((M.toModularGluingData.boundary G 2)ᶜ : Set (M.space G 2)), U) :=
        ⟨fun y => ⟨sectionMap M (g := G) (m := 1) i pt y, hmem y⟩,
          ((sectionMap M (g := G) (m := 1) i pt).continuous.comp
            continuous_subtype_val).subtype_mk _⟩
      rw [singularCohomologyRingMap_map,
        show (sectionMap M (g := G) (m := 1) i pt).comp (smoothInclusion M G 2) =
          ((ContinuousMap.id (M.space G 3)).restrict U).comp j from rfl,
        ← singularCohomologyRingMap_map, hU, map_zero]
    rw [hφ.map_eq_zero k 0 (by omega) _ h1, hφ.map_eq_zero (k + 1) 0 (by omega) _ (h2 0),
      hφ.map_eq_zero k 1 (by omega) _ (h2 1), add_zero, add_zero]
  · -- in a section
    obtain ⟨D, hD, hψ⟩ := exists_sectionClass hM (g := G) (m := 1) hG2 i pt
    set s := sectionMap M (g := G) (m := 1) i pt with hs
    have hps := hG.forget_sectionMap G 1 hG2 i pt
    have hfac : s.comp ((M.forget hG2).comp (M.glueGraph Γ)) = M.glueGraph Γ := by
      ext x
      obtain ⟨y, hy⟩ := hi x
      show s (M.forget hG2 (M.glueGraph Γ x)) = M.glueGraph Γ x
      rw [← hy, ← ContinuousMap.comp_apply (M.forget hG2), hps, ContinuousMap.id_apply]
    have hsy : IsPushforward s (M.integral G 2) (M.integral G 3) (Q β)
        (D * ComplexCohomology.pullback (M.forget hG2) (Q β)) := by
      have e := IsPushforward.projection hD (ComplexCohomology.pullback (M.forget hG2) (Q β))
      rwa [one_mul, singularCohomologyRingMap_map, hps, singularCohomologyRingMap_id,
        AlgHom.id_apply] at e
    have hβ' : β = D * ComplexCohomology.pullback (M.forget hG2) (Q β) := by
      have e := IsPushforward.comp hcomp hsy
      rw [hfac] at e
      exact IsPushforward.unique (H.eq_zero_of_integral_mul G 3 (by omega)) hβ e
    have hsec : ∀ j : Fin 2, ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) j pt) β =
        ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) j pt) D * Q β := fun j => by
      conv_lhs => rw [hβ']
      rw [map_mul, singularCohomologyRingMap_map, hG.forget_sectionMap G 1 hG2,
        singularCohomologyRingMap_id, AlgHom.id_apply]
    have hself : ComplexCohomology.pullback s D = -M.psiClass i := by rw [hψ, neg_neg]
    rw [hsec 0, hsec 1]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rw [show ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt) D =
          -M.psiClass (0 : Fin 2) from hself,
        pullback_sectionMap_sectionClass_of_ne hF hG pt hG2 (i := 1) (by decide) hD,
        zero_mul, map_zero, add_zero, neg_mul, map_neg, hφ.psi_zero_mul k 0 (by omega),
        add_neg_cancel]
    · rw [show ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt) D =
          -M.psiClass (1 : Fin 2) from hself,
        pullback_sectionMap_sectionClass_of_ne hF hG pt hG2 (i := 0) (by decide) hD,
        zero_mul, map_zero, add_zero, neg_mul, map_neg, hφ.psi_one_mul k 0 (by omega),
        add_neg_cancel]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}
  {R : RMatrix F.pairing} {Θ Ω : M.ClassFamily V}

/-- **The coefficient of a push-forward of an action.** -/
theorem IsStableCoefficient.apply_push_action
    (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
    (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω) (f : Frame F)
    (hQ : IsForgetMap M hG2 Q) {k : ℕ} (hk : k + 1 ≤ N) (u : Fin 3 → V) :
    φ k 0 (Q (Ω G 3 u)) =
      f.tqftValue G ![R.invCoeff (k + 1) (u 0), u 1, u 2] +
        f.tqftValue G ![R.invCoeff k (u 0), R.invCoeff 1 (u 1), u 2] +
        z * f.tqftValue G ![R.invCoeff k (u 0), u 1, R.invCoeff 1 (u 2)] +
        z * f.tqftValue G (Fin.snoc ![R.invCoeff k (u 0), u 1, u 2]
          (R.translationCoeff F.unit 2)) -
      φ (k + 1) 0 (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt) (Ω G 3 u)) -
      φ k 1 (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt) (Ω G 3 u)) := by
  have hst : 2 < 2 * G + 3 := by omega
  obtain ⟨β, hβ, hv⟩ := hΩ G 3 hst u _ (Module.finBasis ℂ V)
  let L : ComplexCohomology (M.space G 3) →ₗ[ℂ] ℂ := (φ k 0).comp Q +
    (φ (k + 1) 0).comp
      (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 0 pt)).toLinearMap +
    (φ k 1).comp (ComplexCohomology.pullback (sectionMap M (g := G) (m := 1) 1 pt)).toLinearMap
  have hsum : L (Ω G 3 u) = L (edgelessClass M R Θ u) := by
    rw [hv, map_sum, Finset.sum_eq_single (smoothGraph G 3 hst)]
    rotate_left
    · intro Γ _ hne
      rw [map_smul]
      refine smul_eq_zero.2 (Or.inr ?_)
      exact hφ.stratum_eq_zero H hM hF hG hS pt hQ hk Γ
        (fun hE => hne (eq_smoothGraph hst Γ hE)) (hβ Γ)
    · simp
    have hw : (smoothGraph G 3 hst).weight = 1 := by simp [StableGraph.weight, smoothGraph]
    rw [hw, Rat.cast_one, one_smul]
    exact congrArg L (H.eq_of_isPushforward_smoothGraph hst u (hβ _))
  simp only [L, LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hsum
  rw [hφ.apply_sectionMap_edgelessClass H hM hF hG pt hS.exists_pushforward hΘ f 0 (by omega)
      (by simp) hG2,
    hφ.apply_sectionMap_edgelessClass H hM hF hG pt hS.exists_pushforward hΘ f 1 (by omega)
      (by simp) hG2,
    hφ.apply_push_edgelessClass H hM hF hG pt hS.exists_pushforward hΘ f hQ hk, add_zero,
    add_zero] at hsum
  linear_combination hsum

end StableMappingClass.Recon
