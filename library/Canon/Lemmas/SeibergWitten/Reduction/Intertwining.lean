/-
Linear equivalences which intertwine two linearised Seiberg-Witten operators.
-/
import Canon.SeibergWitten.Linearization
import Canon.Lemmas.SeibergWitten.CubeLinearization
import Canon.Lemmas.SpectralFlow.Conjugation

/-!
# Intertwined linearised operators

Let `U` be a linear equivalence of classes of triples, for two framed manifolds, such that the
images under `U` of the classes of `L²_1` and of their images under one operator are the classes of
`L²_1` and their images under the other.  Then `U` carries eigenspaces to eigenspaces; so two
configurations intertwined along their paths have one sign, and, if `U` also preserves the
square integrable classes, one operator is invertible exactly when the other is.

## Main results

* `SeibergWitten.eigenspace_linearizationOperator_eq_map_of_intertwining`: the eigenspaces.
* `SeibergWitten.monopoleSign_eq_of_intertwining`: the signs.
* `SeibergWitten.injective_and_range_iff_of_intertwining`: invertibility.
-/

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory Filter

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [MeasurableSpace M']
  [BorelSpace M'] [BoundarylessManifold I' M'] [T2Space M']
  {e : Fin 3 → (x : M) → TangentSpace I x} {e' : Fin 3 → (x : M') → TangentSpace I' x}
  {he : IsLocalFrameOn I E ∞ e univ} {he' : IsLocalFrameOn I' E ∞ e' univ}
  {u : (x : M) → TangentSpace I x} {u' : (x : M') → TangentSpace I' x}

omit [T2Space M] in
/-- The class of an element of `L²_1` is that of the values of any representative of its jet. -/
theorem sobolevInclusion_eq_coe_of_ae (he : IsLocalFrameOn I E ∞ e univ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    {F : M → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = F x) :
    sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J =
      ((fun x => (F x).1 : M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) :
        (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  Germ.coe_eq.mpr (hJ.mono fun _ hx => congrArg Prod.fst hx)

omit [T2Space M] in
/-- The image of an element of `L²_1` is computed on any representative of its jet. -/
theorem linearization_eq_coe_of_ae (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ)
    (J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he))
    {F : M → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
    (hJ : ∀ᵐ x ∂frameVolume e, J.1 x = F x) :
    linearization he u ψ a J =
      ((fun x => linearizationSymbol he u x (ψ x) (a x) (F x) :
        M → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  Germ.coe_eq.mpr (hJ.mono fun x hx => congrArg (linearizationSymbol he u x (ψ x) (a x)) hx)

/-- Weak derivatives are unique, so an element of `L²_1` is determined by its class. -/
theorem injective_sobolevInclusion [SigmaCompactSpace M] (he : IsLocalFrameOn I E ∞ e univ) :
    Function.Injective (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :=
  (injective_iff_map_eq_zero _).mpr fun J hJ =>
    frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J (Germ.coe_eq.mp hJ)

/-- The eigenvectors for `μ` are the classes of the elements of `L²_1` carried by the operator
to `μ` times their class. -/
theorem mem_eigenspace_linearizationOperator_iff [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ])
    (a : M → Fin 3 → ℝ) (μ : ℝ) (g : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    g ∈ SpectralFlow.eigenspace (linearizationOperator he u ψ a) μ ↔
      ∃ J, sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J = g ∧
        linearization he u ψ a J = μ • sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J := by
  have hg : ∀ p ∈ LinearMap.range ((sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).prod
      (linearization he u ψ a)), p.1 = 0 → p.2 = 0 := by
    rintro _ ⟨J, rfl⟩ h0
    simp [(injective_iff_map_eq_zero _).mp (injective_sobolevInclusion he) J h0]
  have hgraph : (g, μ • g) ∈ (linearizationOperator he u ψ a).graph ↔
      ∃ J, sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J = g ∧
        linearization he u ψ a J = μ • g := by
    rw [linearizationOperator, Submodule.toLinearPMap_graph_eq _ hg]
    exact ⟨fun ⟨J, hJ⟩ => ⟨J, congrArg Prod.fst hJ, congrArg Prod.snd hJ⟩,
      fun ⟨J, h1, h2⟩ => ⟨J, Prod.ext h1 h2⟩⟩
  rw [SpectralFlow.mem_eigenspace]
  refine Iff.trans ⟨fun ⟨hx, h⟩ => h ▸ LinearPMap.mem_graph _ ⟨g, hx⟩, fun h => ?_⟩
    (hgraph.trans (exists_congr fun J => and_congr_right fun h => by rw [h]))
  obtain ⟨⟨y, hy⟩, h1, h2⟩ := (LinearPMap.mem_graph_iff _).mp h
  obtain rfl : y = g := h1
  exact ⟨hy, h2⟩

omit [T2Space M] [T2Space M'] in
/-- Configurations whose paths have the same spectral flows, on fields which are both smooth and
free of zeros and manifolds compact together, have one sign. -/
theorem monopoleSign_eq_of_isSpectralFlow_iff
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' M')) ∧ ∀ x, u' x ≠ 0)
    (hM : CompactSpace M' ↔ CompactSpace M)
    {c : Configuration he} {c' : Configuration he'}
    (h : ∀ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he' u' c') 0 1 n ↔
      SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n) :
    monopoleSign he' u' c' = monopoleSign he u c := by
  unfold monopoleSign
  classical
  exact if_congr (and_congr hM (and_congr (iff_of_true hu' hu)
    (exists_congr fun n => and_congr (h n) Iff.rfl))) rfl rfl

/-- The two operators given by the spinors and one-forms `(ψ, a)` and `(ψ', a')` are intertwined
by `U`: every element of `L²_1` of either side has a partner on the other side, with class and
image corresponding under `U`. -/
def IsIntertwining (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I' E ∞ e' univ)
    (u : (x : M) → TangentSpace I x) (u' : (x : M') → TangentSpace I' x)
    (U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
      (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ))
    (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) (ψ' : M' → ℍ[ℝ]) (a' : M' → Fin 3 → ℝ) : Prop :=
  (∀ J, ∃ J', sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
      U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
    linearization he' u' ψ' a' J' = U (linearization he u ψ a J)) ∧
  ∀ J', ∃ J, sobolevInclusion he' (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J' =
      U (sobolevInclusion he (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) J) ∧
    linearization he' u' ψ' a' J' = U (linearization he u ψ a J)

variable {U : (ae (frameVolume e)).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ]
      (ae (frameVolume e')).Germ (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)}
  {ψ : M → ℍ[ℝ]} {a : M → Fin 3 → ℝ} {ψ' : M' → ℍ[ℝ]} {a' : M' → Fin 3 → ℝ}

/-- Intertwined operators have corresponding eigenspaces. -/
theorem eigenspace_linearizationOperator_eq_map_of_intertwining [SigmaCompactSpace M]
    [SigmaCompactSpace M']
    (h : IsIntertwining he he' u u' U ψ a ψ' a') (μ : ℝ) :
    SpectralFlow.eigenspace (linearizationOperator he' u' ψ' a') μ =
      (SpectralFlow.eigenspace (linearizationOperator he u ψ a) μ).map (U : _ →ₗ[ℝ] _) := by
  apply le_antisymm
  · intro g hg
    obtain ⟨J', rfl, hJ'⟩ := (mem_eigenspace_linearizationOperator_iff he' _ _ _ μ g).mp hg
    obtain ⟨J, h1, h2⟩ := h.2 J'
    refine ⟨_, (mem_eigenspace_linearizationOperator_iff he _ _ _ μ _).mpr ⟨J, rfl, ?_⟩, h1.symm⟩
    apply U.injective
    rw [← h2, hJ', map_smul, h1]
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨J, rfl, hJ⟩ := (mem_eigenspace_linearizationOperator_iff he _ _ _ μ g).mp hg
    obtain ⟨J', h1, h2⟩ := h.1 J
    refine (mem_eigenspace_linearizationOperator_iff he' _ _ _ μ _).mpr ⟨J', h1, ?_⟩
    rw [h2, hJ, map_smul, h1]

/-- **Configurations intertwined along their paths have one sign.** -/
theorem monopoleSign_eq_of_intertwining [SigmaCompactSpace M] [SigmaCompactSpace M']
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hu' : ContMDiff I' I'.tangent ∞ (fun x => (⟨x, u' x⟩ : TangentBundle I' M')) ∧ ∀ x, u' x ≠ 0)
    (hM : CompactSpace M' ↔ CompactSpace M)
    {c : Configuration he} {c' : Configuration he'}
    (h : ∀ t : ℝ, IsIntertwining he he' u u' U (fun x => t • (c.1 x).1.1) (fun x => (c.1 x).1.2)
      (fun x => t • (c'.1 x).1.1) fun x => (c'.1 x).1.2) :
    monopoleSign he' u' c' = monopoleSign he u c := by
  have hiff : ∀ n : ℤ, SpectralFlow.IsSpectralFlow (linearizationPath he' u' c') 0 1 n ↔
      SpectralFlow.IsSpectralFlow (linearizationPath he u c) 0 1 n := fun n =>
    SpectralFlow.isSpectralFlow_iff_of_eigenspace_eq_map U
      (fun t μ => eigenspace_linearizationOperator_eq_map_of_intertwining (h t) μ)
  exact monopoleSign_eq_of_isSpectralFlow_iff hu hu' hM hiff

/-- **Intertwined operators are invertible together**, if the equivalence preserves the square
integrable classes. -/
theorem injective_and_range_iff_of_intertwining [SigmaCompactSpace M] [SigmaCompactSpace M']
    (h : IsIntertwining he he' u u' U ψ a ψ' a')
    (hsq : ∀ g, U g ∈ squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ↔
      g ∈ squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) :
    (Function.Injective (linearization he u ψ a) ∧ LinearMap.range (linearization he u ψ a) =
        squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) ↔
    (Function.Injective (linearization he' u' ψ' a') ∧
      LinearMap.range (linearization he' u' ψ' a') =
        squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)) := by
  have hr : LinearMap.range (linearization he' u' ψ' a') =
      (LinearMap.range (linearization he u ψ a)).map (U : _ →ₗ[ℝ] _) := by
    ext g
    constructor
    · rintro ⟨J', rfl⟩
      obtain ⟨J, -, h2⟩ := h.2 J'
      exact ⟨_, LinearMap.mem_range_self _ J, h2.symm⟩
    · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
      obtain ⟨J', -, h2⟩ := h.1 J
      exact ⟨J', h2⟩
  have hq : squareIntegrableGerms (frameVolume e') (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) =
      (squareIntegrableGerms (frameVolume e) (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ)).map (U : _ →ₗ[ℝ] _) := by
    ext g
    refine ⟨fun hg => ⟨U.symm g, (hsq _).1 (by rwa [U.apply_symm_apply]), U.apply_symm_apply g⟩,
      ?_⟩
    rintro ⟨g₀, hg₀, rfl⟩
    exact (hsq g₀).2 hg₀
  refine and_congr ⟨fun hi => ?_, fun hi => ?_⟩ ?_
  · refine (injective_iff_map_eq_zero _).mpr fun J' hJ' => ?_
    obtain ⟨J, e1, e2⟩ := h.2 J'
    rw [hJ', eq_comm, LinearEquiv.map_eq_zero_iff] at e2
    rw [(injective_iff_map_eq_zero _).mp hi J e2, map_zero, map_zero] at e1
    exact injective_sobolevInclusion he' (e1.trans (map_zero _).symm)
  · refine (injective_iff_map_eq_zero _).mpr fun J hJ => ?_
    obtain ⟨J', e1, e2⟩ := h.1 J
    rw [hJ, map_zero] at e2
    rw [(injective_iff_map_eq_zero _).mp hi J' e2, map_zero, eq_comm,
      LinearEquiv.map_eq_zero_iff] at e1
    exact injective_sobolevInclusion he (e1.trans (map_zero _).symm)
  · rw [hr, hq]
    exact ⟨fun h1 => by rw [h1], fun h1 => Submodule.map_injective_of_injective U.injective h1⟩

end SeibergWitten
