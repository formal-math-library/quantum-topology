/-
Maps between developed flat bundles.
-/
import Canon.Lemmas.Gauge.FlatDeformation.Connection
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.ConnectionCover
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.DevelopedForms

/-!
# Maps between developed flat bundles

A local diffeomorphism of the sphere that respects two groups of left translations and their
holonomies covers a map of the developed flat bundles.

## Main result

* `StatementNotions.Berger.IsDevelopment.exists_isConnectionCover`.
-/

open Metric Module Set MulOpposite Filter Gauge Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace StatementNotions.Berger

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle S3 M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡 3) (𝓡 3) I'} {Θ : P.flatConnections (𝓡 3) I' hP}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {Q : PrincipalBundle S3 N} [ChartedSpace H'' Q.E]
  [IsManifold I'' ∞ Q.E] {hQ : Q.IsSmooth (𝓡 3) (𝓡 3) I''} {Θ' : Q.flatConnections (𝓡 3) I'' hQ}
  {Γ Γ' : Subgroup S3} {ρ ρ' : S3 → S3} {π : S3 → M} {π' : S3 → N} {σ : S3 → P.E} {σ' : S3 → Q.E}

/-- A map of lifts of one space into two principal bundles extends to an equivariant map. -/
private theorem exists_equivariant {G A B S : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace A] [TopologicalSpace B] {P : PrincipalBundle G A} {Q : PrincipalBundle G B}
    {σ : S → P.E} {σ' : S → Q.E} (hσ : ∀ p, ∃ (x : S) (a : G), op a • σ x = p)
    (h : ∀ (x y : S) (a : G), σ y = op a • σ x → σ' y = op a • σ' x) :
    ∃ Φ : P.E → Q.E, (∀ (a : G) (x : S), Φ (op a • σ x) = op a • σ' x) ∧ (∀ x, Φ (σ x) = σ' x) ∧
      ∀ (a : G) (p : P.E), Φ (op a • p) = op a • Φ p := by
  choose y b hyb using hσ
  have key : ∀ (a : G) (x : S), op (b (op a • σ x)) • σ' (y (op a • σ x)) = op a • σ' x := by
    intro a x
    have h1 := h x (y (op a • σ x)) (a * (b (op a • σ x))⁻¹) (by
      rw [eq_inv_smul_iff.2 (hyb (op a • σ x)), smul_smul, ← op_inv, ← op_mul])
    rw [h1, smul_smul, ← op_mul, inv_mul_cancel_right]
  refine ⟨fun p => op (b p) • σ' (y p), key, fun x => ?_, fun a p => ?_⟩
  · simpa using key 1 x
  · obtain ⟨x, c, rfl⟩ : ∃ (x : S) (c : G), op c • σ x = p := ⟨y p, b p, hyb p⟩
    show op (b (op a • op c • σ x)) • σ' (y (op a • op c • σ x)) =
      op a • op (b (op c • σ x)) • σ' (y (op c • σ x))
    rw [key c x, smul_smul (op a) (op c) (σ x), smul_smul, ← op_mul, key]

/-- The value of a form on the derivative of a map depends only on the germ of the map. -/
private theorem apply_mfderiv_congr {E₁ H₁ X₁ E₂ H₂ X₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace X₁]
    [ChartedSpace H₁ X₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace X₂] [ChartedSpace H₂ X₂]
    (Θ : ∀ q : X₂, TangentSpace I₂ q → F) {f f' : X₁ → X₂} {p : X₁} (h : f =ᶠ[𝓝 p] f')
    (v : TangentSpace I₁ p) :
    Θ (f p) (mfderiv I₁ I₂ f p v) = Θ (f' p) (mfderiv I₁ I₂ f' p v) := by
  have key : ∀ (q q' : X₂) (w : E₂), q = q' → Θ q w = Θ q' w := by
    rintro q _ w rfl
    rfl
  refine (key _ _ _ h.self_of_nhds).trans (congrArg (Θ (f' p)) ?_)
  rw [h.mfderiv_eq]
  rfl

/-- **Maps between developments.**  A local diffeomorphism of the sphere that carries the action of
`Γ` and its holonomy to those of `Γ'` covers a map of the flat bundles. -/
theorem IsDevelopment.exists_isConnectionCover (hd : IsDevelopment Θ Γ ρ π σ)
    (hd' : IsDevelopment Θ' Γ' ρ' π' σ') {h : S3 → S3}
    (hh : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h)
    (he : ∀ γ ∈ Γ, ∀ x, ∃ γ' ∈ Γ', h (γ * x) = γ' * h x ∧ ρ' γ' = ρ γ) :
    ∃ (φ : M → N) (Φ : P.E → Q.E), IsConnectionCover Θ Θ' φ Φ ∧ (∀ x, φ (π x) = π' (h x)) ∧
      ∀ x, Φ (σ x) = σ' (h x) := by
  choose pre hpre using hd.surjective
  let φ : M → N := fun m => π' (h (pre m))
  have hφ : ∀ x, φ (π x) = π' (h x) := fun x => by
    obtain ⟨γ, hγ, hx⟩ := (hd.eq_iff _ _).1 (hpre (π x))
    obtain ⟨γ', hγ', hx', -⟩ := he γ hγ (pre (π x))
    exact (hd'.eq_iff _ _).2 ⟨γ', hγ', (congrArg h hx).trans hx'⟩
  obtain ⟨Φ, hΦ, hΦσ, hΦs⟩ := exists_equivariant (σ' := σ' ∘ h) hd.exists_smul_eq fun x y a hy => by
    have hproj : π x = π y := by
      rw [← hd.proj, ← hd.proj, hy, P.proj_smul]
    obtain ⟨γ, hγ, rfl⟩ := (hd.eq_iff _ _).1 hproj
    obtain ⟨γ', hγ', hx', hρ⟩ := he γ hγ x
    have h2 : (ρ γ)⁻¹ = a := P.smul_left_injective _ ((hd.smul γ hγ x).symm.trans hy)
    show σ' (h (γ * x)) = op a • σ' (h x)
    rw [hx', hd'.smul γ' hγ', hρ, h2]
  have hloc : ∀ p : P.E, ∃ (U : Set P.E) (a x : P.E → S3), IsOpen U ∧ p ∈ U ∧
      ContMDiffOn I' (𝓡 3) ∞ a U ∧ ContMDiffOn I' (𝓡 3) ∞ x U ∧
      ∀ q ∈ U, op (a q) • σ (x q) = q := fun p => by
    obtain ⟨x₀, a₀, rfl⟩ := hd.exists_smul_eq p
    obtain ⟨U, ψ, hs, hxU, hψ, -, -⟩ := hd.exists_section x₀
    obtain ⟨a, ha, hap, -⟩ := hP.exists_localCoordinate hs.1 hs.2.1 fun m hm => (hs.2.2 m hm).1
    refine ⟨P.proj ⁻¹' U, a, fun q => ψ (P.proj q), hs.1.preimage P.continuous_proj, ?_, ha,
      hψ.comp hP.contMDiff_proj.contMDiffOn fun q hq => hq, hap⟩
    show P.proj (op a₀ • σ x₀) ∈ U
    rwa [P.proj_smul, hd.proj]
  refine ⟨φ, Φ, ⟨fun m => ?_, fun p => ?_, fun p => ?_, hΦs, fun p v => ?_⟩, hφ, hΦσ⟩
  · obtain ⟨x, rfl⟩ := hd.surjective m
    have hx := hd.isLocalDiffeomorph x
    obtain ⟨e, hxe, heq⟩ := (hh x).comp _ _ (hd'.isLocalDiffeomorph (h x))
    refine ⟨hx.localInverse.trans e, ⟨hx.localInverse_mem_source, ?_⟩, fun m hm => ?_⟩
    · show hx.localInverse (π x) ∈ e.source
      rwa [hx.localInverse_left_inv hx.localInverse_mem_target]
    · exact (congrArg φ (hx.localInverse_right_inv hm.1).symm).trans ((hφ _).trans (heq hm.2))
  · obtain ⟨U, a, x, hU, hp, ha, hx, hax⟩ := hloc p
    refine ((hQ.contMDiff_smul.comp_contMDiffOn (((hd'.contMDiff.comp hh.contMDiff).comp_contMDiffOn
      hx).prodMk ha)).contMDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (congrArg Φ (hax q hq).symm).trans (hΦ _ _)
  · obtain ⟨x, a, rfl⟩ := hd.exists_smul_eq p
    rw [hΦ, Q.proj_smul, P.proj_smul, hd.proj, hφ]
    exact hd'.proj _
  · obtain ⟨U, a, x, hU, hp, ha, hx, hax⟩ := hloc p
    have ha' : MDifferentiableAt I' (𝓡 3) a p :=
      (ha.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hx' : MDifferentiableAt I' (𝓡 3) x p :=
      (hx.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
    have hhd := hh.mdifferentiable (by simp) (x p)
    have h1 : Φ =ᶠ[𝓝 p] fun q => op (a q) • (σ' ∘ h ∘ x) q := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact (congrArg Φ (hax q hq).symm).trans (hΦ _ _)
    have h2 : (id : P.E → P.E) =ᶠ[𝓝 p] fun q => op (a q) • (σ ∘ x) q := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact (hax q hq).symm
    have h3 := Θ'.2.1.apply_mfderiv_smul_of_horizontal (n := p) (w := v)
      ((hd'.contMDiff.mdifferentiable (by simp) _).comp p (hhd.comp p hx')) ha' (by
        rw [mfderiv_comp (I' := 𝓡 3) p (hd'.contMDiff.mdifferentiable (by simp) _)
          (hhd.comp p hx')]
        exact hd'.parallel _ _)
    have h4 := Θ.2.1.apply_mfderiv_smul_of_horizontal (n := p) (w := v)
      ((hd.contMDiff.mdifferentiable (by simp) _).comp p hx') ha' (by
        rw [mfderiv_comp (I' := 𝓡 3) p (hd.contMDiff.mdifferentiable (by simp) _) hx']
        exact hd.parallel _ _)
    have e1 := apply_mfderiv_congr (fun q => Θ'.1 q) h1 v
    have e2 := apply_mfderiv_congr (fun q => Θ.1 q) h2 v
    rw [mfderiv_id] at e2
    exact e1.trans (h3.trans (h4.symm.trans e2.symm))

end StatementNotions.Berger

end
