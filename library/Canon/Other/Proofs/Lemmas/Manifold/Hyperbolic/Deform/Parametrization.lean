import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CompletedFilling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyConjugacy
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.MeridianHoroballs

/-!
# The analytic parametrisation of deformed structures

A family of deformed structures in the frames of a horoball truncation, with holonomies analytic
in the traces of the meridians and containing every representation near the inclusion up to
conjugation, gives the parametrisation of deformed structures by the complex lengths of the
meridians and by the surgery coefficients, for any choice of peripheral pairs.

## Main results

* `Canon.IsHoroballTruncationBy.exists_parametrization_of_family`
-/

noncomputable section

open Set Topology Metric
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 DeformedEnd CoefficientMap

/-- Conjugation by a Poincaré extension keeps complex lengths. -/
theorem HasComplexLengths.conj_of_smul {f f' Q : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3} {C : SL(2, ℂ)}
    (hC : ∀ p, Q p = C • p) {u v : ℂ} (h : HasComplexLengths f f' u v) :
    HasComplexLengths (Q * f * Q⁻¹) (Q * f' * Q⁻¹) u v := by
  have key : ∀ (f : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (q : UpperHalfSpace3),
      (Q * f * Q⁻¹) (C • q) = C • f q := fun f q => by
    rw [← hC, ← hC, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  rcases h with ⟨g, h1, h2⟩ | ⟨hu, hv, g, a, b, hab⟩
  · refine .inl ⟨C * g, fun r w => ?_, fun r w => ?_⟩
    · rw [mul_smul, mul_smul, key, h1]
    · rw [mul_smul, mul_smul, key, h2]
  · refine .inr ⟨hu, hv, C * g, a, b, fun p => ⟨?_, ?_⟩⟩
    · rw [mul_smul, mul_smul, key, (hab p).1]
    · rw [mul_smul, mul_smul, key, (hab p).2]

namespace DeformedEnd

variable {ι : Type*}

/-- A deformation family read in frames moved by elements of the group. -/
theorem IsDeformationFamily.conj {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {g : ι → SL(2, ℂ)} {τ : ι → ℂ} {H : ι → ℝ} {U : Set (ι → ℂ)}
    {F : (ι → ℂ) → HyperbolicDevelopingPair Γ} {k : (ι → ℂ) → ι → SL(2, ℂ)}
    {T : (ι → ℂ) → ι → ℂ} (hF : IsDeformationFamily g τ H U F k T) (δ : ι → Γ) {A : ι → SL(2, ℂ)}
    (hA : ∀ i (p : UpperHalfSpace3), δ i • p = A i • p) {Q : (ι → ℂ) → ι → SL(2, ℂ)}
    (hQ : ∀ u ∈ U, ∀ i p, (F u).holonomy (δ i) p = Q u i • p)
    (hQc : ∀ i a c, ContinuousOn (fun u => Q u i a c) U) :
    IsDeformationFamily (fun i => A i * g i) τ H U F (fun u i => Q u i * k u i) T :=
  { hF with
    continuousOn_conjugator := fun i a c => by
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hQc i a 0).mul (hF.continuousOn_conjugator i 0 c)).add
        ((hQc i a 1).mul (hF.continuousOn_conjugator i 1 c))
    developingMap_eq := fun u hu i p hp => by
      rw [mul_smul, ← hA, (F u).map_smul, hF.developingMap_eq u hu i p hp, hQ u hu, mul_smul] }

end DeformedEnd

namespace IsHoroballTruncationBy

variable {ι M : Type} [Fintype ι] [TopologicalSpace M] {e : ι → Torus → M}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ UpperHalfSpace3}

/-- A complete analytic family of deformed structures in the meridian frames of an orientable
truncation gives the analytic parametrisation of its deformed structures. -/
theorem exists_parametrization_of_family (H : IsHoroballTruncationBy Γ g h a b j e)
    (hΓ : ∀ γ : Γ, ∃ B : SL(2, ℂ), ∀ p : UpperHalfSpace3, γ • p = B • p)
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (hφ : (φ : C(manifoldInterior 3 M, MulAction.orbitRel.Quotient Γ UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
    (m l : ι → Γ) (hml : ∀ i, IsPeripheralPair e φ i (m i) (l i))
    {h' : ι → ℝ} (hh : ∀ i, h i ≤ ‖b i‖ * h' i) {U₀ : Set (ι → ℂ)} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    {K : (ι → ℂ) → Γ → SL(2, ℂ)}
    {ρ : (ι → ℂ) → Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    {F : (ι → ℂ) → HyperbolicDevelopingPair Γ} {k : (ι → ℂ) → ι → SL(2, ℂ)}
    {T : (ι → ℂ) → ι → ℂ}
    (hρ : ∀ z ∈ U₀, ∀ (γ : Γ) q, ρ z γ q = K z γ • γ • q)
    (htr : ∀ z ∈ U₀, ∀ i, (K z (H.translation i 0 1) *
      (H.meridianFrame i * translationMatrix 1 * (H.meridianFrame i)⁻¹)).1.trace = 2 + z i)
    (hF : IsDeformationFamily H.meridianFrame (fun i => a i / b i) (fun i => 2 * h' i)
      (ball 0 ε₁) F k T)
    (hhol : ∀ u ∈ ball (0 : ι → ℂ) ε₁,
      traceParameter u ∈ U₀ ∧ (F u).holonomy = ρ (traceParameter u))
    (hT : ∀ i, AnalyticOnNhd ℂ (fun u => T u i) (ball 0 ε₁))
    (hKan : ∀ γ p q, AnalyticOnNhd ℂ (fun u => K (traceParameter u) γ p q) (ball 0 ε₁))
    (hlen : ∀ u ∈ ball (0 : ι → ℂ) ε₁, ∀ i,
      HasComplexLengths ((F u).holonomy (H.translation i 0 1))
        ((F u).holonomy (H.translation i 1 0)) (u i) (u i * T u i))
    (hsym : ∀ u ∈ ball (0 : ι → ℂ) ε₁, ∀ u', (∀ i, u' i = u i ∨ u' i = -u i) →
      u' ∈ ball (0 : ι → ℂ) ε₁ ∧ (F u').holonomy = (F u).holonomy ∧ T u' = T u)
    (hrig : ∃ S : Finset (Γ × UpperHalfSpace3), ∀ N ∈ 𝓝 (0 : ι → ℂ), ∃ δ > (0 : ℝ),
      ∀ ρ' : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
        (∀ x ∈ S, dist (ρ' x.1 x.2) (x.1.1 x.2) < δ) →
        ∃ z ∈ N, z ∈ U₀ ∧ ∃ C : SL(2, ℂ), ∀ γ p, ρ' γ (C • p) = C • ρ z γ p) :
    ∃ (U : Set (ι → ℂ)) (F : (ι → ℂ) → HyperbolicDevelopingPair Γ)
      (A : (ι → ℂ) → Γ → SL(2, ℂ)) (v : (ι → ℂ) → ι → ℂ)
      (c : (ι → ℂ) → ι → OnePoint (ℝ × ℝ)) (P : (ι → ℂ) → ι → ℝ × ℝ)
      (g : (ι → OnePoint (ℝ × ℝ)) → ι → ℂ),
      IsOpen U ∧ (0 : ι → ℂ) ∈ U ∧
      (∀ u ∈ U, ∀ i, ∃ u' ∈ U, u' i = -u i ∧ v u' i = -v u i ∧ ∀ j ≠ i, u' j = u j) ∧
      (F 0).developingMap = id ∧
      ContinuousOn (fun x : (ι → ℂ) × UpperHalfSpace3 => (F x.1).developingMap x.2)
        (U ×ˢ Set.univ) ∧
      (∀ u ∈ U, ∀ γ p, (F u).holonomy γ p = A u γ • p) ∧
      (∀ γ a b, AnalyticOnNhd ℂ (fun u => A u γ a b) U) ∧
      v 0 = 0 ∧ AnalyticOnNhd ℂ v U ∧
      (∀ u ∈ U, ∀ i,
        HasComplexLengths ((F u).holonomy (m i)) ((F u).holonomy (l i)) (u i) (v u i) ∧
        HasSurgeryCoefficient e φ (F u) i (m i) (l i) (u i) (v u i) (c u i) ∧
        (u i = 0 → c u i = OnePoint.infty) ∧
        (u i ≠ 0 → c u i = (P u i : OnePoint (ℝ × ℝ)) ∧
          ∀ p q : ℝ, (p : ℂ) * u i + (q : ℂ) * v u i = 2 * Real.pi * Complex.I →
            (p, q) = P u i)) ∧
      (∀ i, AnalyticOnNhd ℝ (fun u => P u i) (U ∩ {u | u i ≠ 0})) ∧
      IsOpenEmbedding (fun u : U => c u) ∧ (∀ u ∈ U, g (c u) = u) ∧
      (∀ γ a b, ContinuousOn (fun d => A (g d) γ a b) (c '' U) ∧
        AnalyticOnNhd ℝ (fun d : ι → ℝ × ℝ => A (g fun i => (d i : OnePoint (ℝ × ℝ))) γ a b)
          {d | (fun i => (d i : OnePoint (ℝ × ℝ))) ∈ c '' U}) ∧
      (∀ u ∈ U, ∀ d : ι → PrimitiveSurgeryCoefficient, (∀ i, c u i = (d i).toReal) →
        ∀ (N : Type) [TopologicalSpace N] (jN : C(M, N))
          (f : {i : ι // (d i).isSome} → SolidTorus → N),
          IsDehnFillingBy (fun i : {i : ι // (d i).isSome} => e i.1)
              (fun i => Slope.ofCoprime _ _ ((d i.1).get i.2).2) jN f →
            ∃ k : C(manifoldInterior 3 M, N), IsCompletedBy φ (F u) k ∧
              (jN.restrict (manifoldInterior 3 M)).HomotopicWith k
                fun g => Set.range g ⊆ Set.range k) ∧
      (∀ u ∈ U, ∀ u' ∈ U,
        (∃ h : SL(2, ℂ), ∀ γ p, (F u').holonomy γ (h • p) = h • (F u).holonomy γ p) ↔
          ∀ i, u' i = u i ∨ u' i = -u i) ∧
      ∃ S : Finset (Γ × UpperHalfSpace3), ∃ ε > (0 : ℝ),
        ∀ ρ : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
          (∀ x ∈ S, dist (ρ x.1 x.2) (x.1.1 x.2) < ε) →
          ∃ u ∈ U, ∃ h : SL(2, ℂ), ∀ γ p, ρ γ (h • p) = h • (F u).holonomy γ p := by
  classical
  have hD := H.isCuspData hh
  obtain ⟨ε₀, hε₀, hchart⟩ := exists_coefficientChart (τ := fun i u => T u i)
    (fun i => hT i 0 (mem_ball_self hε₁))
    (fun i => hF.modulus_im_ne_zero 0 (mem_ball_self hε₁) i)
  set ε := min (min ε₁ ε₀) 1
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₀) one_pos
  have hεε₁ : ball (0 : ι → ℂ) ε ⊆ ball 0 ε₁ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hTim, hemb, gi, hgi, hgc, hga⟩ :=
    hchart ε hε ((min_le_left _ _).trans (min_le_right _ _))
  have hF' := hF.mono isOpen_ball (mem_ball_self hε) hεε₁
  -- the given pairs are conjugate to those of the standard frames
  choose δ hδm hδl using fun i => H.exists_conj_of_isPeripheralPair φ hφ
    (H.isPeripheralPair φ hφ i) (hml i)
  choose B hB using hΓ
  have hol : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ (γ : Γ) p,
      (F u).holonomy γ p = (K (traceParameter u) γ * B γ) • p := fun u hu γ p => by
    rw [(hhol u (hεε₁ hu)).2, hρ _ (hhol u (hεε₁ hu)).1, mul_smul, hB]
  have hAan : ∀ γ a c, AnalyticOnNhd ℂ
      (fun u => (K (traceParameter u) γ * B γ) a c) (ball 0 ε) := fun γ a c u hu => by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hKan γ a 0 u (hεε₁ hu)).fun_mul analyticAt_const).fun_add
      ((hKan γ a 1 u (hεε₁ hu)).fun_mul analyticAt_const)
  have hFm := hF'.conj δ (fun i => hB (δ i)) (Q := fun u i => K (traceParameter u) (δ i) * B (δ i))
    (fun u hu i => hol u hu (δ i)) fun i a c => (hAan (δ i) a c).continuousOn
  have hDm : IsCuspData Γ (fun i => B (δ i) * H.meridianFrame i) h' m l fun i => a i / b i := by
    have := hD.conj δ (fun i => B (δ i)) fun i => hB (δ i)
    rwa [show (fun i => δ i * H.translation i 0 1 * (δ i)⁻¹) = m from
        funext fun i => (hδm i).symm,
      show (fun i => δ i * H.translation i 1 0 * (δ i)⁻¹) = l from
        funext fun i => (hδl i).symm] at this
  have hnhds : ∀ (i : ι) (t : ℝ), cuspRegion e φ
      (fun j => (fun p => (B (δ j) * H.meridianFrame j) • p) '' {p | t < p.height}) i ∈
        𝓝ˢ (range (e i)) := fun i t => by
    rw [cuspRegion_image_conj (g := H.meridianFrame) (A := fun i => B (δ i))
      (fun i => hB (δ i)) (fun _ => {p : UpperHalfSpace3 | t < p.height}) i]
    exact H.cuspRegion_meridianFrame_mem_nhdsSet φ hφ i t
  have hsym' : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ u', (∀ i, u' i = u i ∨ u' i = -u i) →
      u' ∈ ball (0 : ι → ℂ) ε ∧ (F u').holonomy = (F u).holonomy ∧ T u' = T u :=
    fun u hu u' huu' => by
      refine ⟨?_, (hsym u (hεε₁ hu) u' huu').2⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff hε] at hu ⊢
      intro i
      rcases huu' i with e | e <;> simpa [e] using hu i
  have hgmem : MapsTo gi ((fun u i => coefficient (T u i) (u i)) '' ball 0 ε) (ball 0 ε) := by
    rintro _ ⟨u, hu, rfl⟩
    rwa [hgi u hu]
  refine ⟨ball 0 ε, F, fun u γ => K (traceParameter u) γ * B γ, fun u i => u i * T u i,
    fun u i => coefficient (T u i) (u i),
    fun u i => realCoords (T u i) (2 * Real.pi * Complex.I / u i), gi, isOpen_ball,
    mem_ball_self hε, fun u hu i => ?_, hF.developingMap_zero, hF'.continuousOn, hol, hAan,
    funext fun i => by simp, ?_, fun u hu i => ⟨?_, ?_, ?_, ?_⟩, ?_, hemb, hgi,
    fun γ x y => ⟨?_, ?_⟩, ?_, fun u hu u' hu' => ⟨?_, ?_⟩, ?_⟩
  · -- changing the sign of one length
    set u' := Function.update u i (-u i)
    have huu' : ∀ j, u' j = u j ∨ u' j = -u j := fun j => by
      rcases eq_or_ne j i with rfl | hj <;> simp [u', *]
    obtain ⟨hmem, -, hTe⟩ := hsym' u hu u' huu'
    refine ⟨u', hmem, by simp [u'], ?_, fun j hj => by simp [u', hj]⟩
    show u' i * T u' i = -(u i * T u i)
    rw [hTe]
    simp [u']
  · exact AnalyticOnNhd.pi fun i u hu =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt u).fun_mul
        (hT i u (hεε₁ hu))
  · rw [hδm i, hδl i, map_mul, map_mul, map_mul, map_mul, map_inv]
    exact (hlen u (hεε₁ hu) i).conj_of_smul (hol u hu (δ i))
  · exact hFm.hasSurgeryCoefficient_coefficient hDm hu (hnhds i)
  · intro hui
    show coefficient _ _ = _
    rw [hui, coefficient_zero]
  · exact fun hui => ⟨coefficient_of_ne_zero _ hui, fun p q hpq =>
      (realCoords_eq_iff (hTim u hu i).2 hui p q).1 hpq⟩
  · intro i u hu
    exact analyticAt_realCoords (τ := fun i u => T u i) i
      (hTim u hu.1 i).1.restrictScalars (hTim u hu.1 i).2 hu.2
  · exact ((hAan γ x y).continuousOn).comp hgc hgmem
  · exact fun d hd => ((hAan γ x y _ (hgmem hd)).restrictScalars (𝕜 := ℝ)).comp
      (f := fun d : ι → ℝ × ℝ => gi fun i => (d i : OnePoint (ℝ × ℝ))) (hga d hd)
  · intro u hu d hd N _ jN f hf
    exact hF'.exists_isCompletedBy H φ hφ hu hd jN hf
  · rintro ⟨C, hC⟩ i
    have hone := fun {u : ι → ℂ} (hu : u ∈ ball 0 ε) => (norm_le_pi_norm u i).trans_lt
      ((mem_ball_zero_iff.1 hu).trans_le (min_le_right _ _))
    have hact : ∀ u ∈ ball (0 : ι → ℂ) ε, ∀ p, (F u).holonomy (H.translation i 0 1) p =
        (K (traceParameter u) (H.translation i 0 1) *
          (H.meridianFrame i * translationMatrix 1 * (H.meridianFrame i)⁻¹)) • p := fun u hu p => by
      rw [(hhol u (hεε₁ hu)).2, hρ _ (hhol u (hεε₁ hu)).1, mul_smul, mul_smul, mul_smul,
        ← hD.meridian_smul, smul_inv_smul]
    have hconj : ∀ p, (F u').holonomy (H.translation i 0 1) (C • p) =
        C • (F u).holonomy (H.translation i 0 1) p := fun p => hC (H.translation i 0 1) p
    exact eq_or_eq_neg_of_conj_of_trace (C := C)
      (fun p => by rw [← hact u' hu', ← hact u hu]; exact hconj p)
      (htr _ (hhol u (hεε₁ hu)).1 i) (htr _ (hhol u' (hεε₁ hu')).1 i) (hone hu) (hone hu')
  · intro huu'
    refine ⟨1, fun γ p => ?_⟩
    rw [(hsym' u hu u' huu').2.1, one_smul, one_smul]
  · obtain ⟨S, hS⟩ := hrig
    obtain ⟨η, hη, hηS⟩ := hS _ (image_traceParameter_mem_nhds (ball_mem_nhds 0 hε))
    refine ⟨S, η, hη, fun ρ' hρ' => ?_⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, -, C, hC⟩ := hηS ρ' hρ'
    refine ⟨u, hu, C, fun γ p => ?_⟩
    rw [(hhol u (hεε₁ hu)).2]
    exact hC γ p

end IsHoroballTruncationBy

end Canon

end
