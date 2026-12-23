import Canon.Export.Invariant.SO3KirbyMelvinValue
import Canon.Lemmas.SharedLemmasB.Proofs.SO3Normalisation
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Lemmas.WRT.SurgeryTransport

/-!
# The SO(3) invariant of Kirby and Melvin and the invariant of pairs

Let `r ≥ 3` be odd and `a` a primitive `2r`-th or `4r`-th root of unity.  For a connected manifold
the invariant that is multiplicative under connected sum, times `η = (a² - a⁻²) / (i √r)`, is the
invariant of the pair of the manifold and the empty link.

## Main results

* `SharedLemmasB.SO3KirbyMelvin.eta_mul_diagramValue`: the numbers of a diagram.
* `SharedLemmasB.SO3KirbyMelvin.isPairValue_empty_iff`: the invariants of a connected manifold.
* `SharedLemmasB.SO3KirbyMelvin.isSO3KirbyMelvinValue_iff`: several components.
-/

open Export Set TopologicalSpace WRT
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB.SO3KirbyMelvin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M} {r : ℕ} {a : ℂˣ} {z : ℂ}
  {D : Diagram.PD} {o : D.Orientation} {f : D.Component → ℤ}

/-- `η` times the number of a framed link diagram is its number in the invariant of pairs, all
components being surgery components. -/
theorem eta_mul_diagramValue (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) :
    eta r a * IsSO3KirbyMelvinValue.diagramValue r a D o f =
      pairDiagramValue r a D o f fun _ => true := by
  rw [Checks.SO3Colours.pairDiagramValue_true, IsSO3KirbyMelvinValue.diagramValue,
    ← inv_kappa_eq hr h3 a ha, inv_zpow', pow_add]
  ring

/-- A manifold and an open subset that is all of it have the same surgery diagrams. -/
theorem isSurgeryDiagram_restrictOpens_iff [IsManifold I ∞ M] {U : Opens M}
    (hU : (U : Set M) = univ) :
    IsSurgeryDiagram D o f U (oM.restrictOpens U) ↔ IsSurgeryDiagram D o f M oM := by
  let φ : U ≃ₜ M :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hU.symm.subset (mem_univ x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  have hφ : ContMDiff I I ∞ φ.symm := Manifold.contMDiff_opens_iff.2 contMDiff_id
  refine exists₂_congr fun n L => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact h.of_homeomorph φ contMDiff_subtype_val (oM.restrictOpens_preserves U)
  · exact h.of_homeomorph φ.symm hφ
      (Manifold.Orientation.Preserves.of_inverse (oM.restrictOpens_preserves U) (fun _ => rfl)
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
        (hφ.mdifferentiable (by norm_num)))

/-- The values of the invariant of the pair with the empty link, read on surgery diagrams. -/
theorem isPairValue_empty_iff_exists [IsManifold I ∞ M] [T2Space M] (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) :
    IsPairValue r a M oM (∅ : Skein.FramedLink I M) (eta r a * z) ↔
      ∃ (D : Diagram.PD) (o : D.Orientation) (f : D.Component → ℤ), IsSurgeryDiagram D o f M oM ∧
        z = IsSO3KirbyMelvinValue.diagramValue r a D o f := by
  constructor
  · rintro ⟨D, o, f, c, hc, hz⟩
    obtain ⟨rfl, hD⟩ := isPairDiagram_empty_iff.1 hc
    rw [← eta_mul_diagramValue hr h3 ha] at hz
    exact ⟨D, o, f, hD, mul_left_cancel₀ (eta_ne_zero_and_kappa_ne_zero hr h3 a ha).1 hz⟩
  · rintro ⟨D, o, f, hD, rfl⟩
    exact ⟨D, o, f, _, isPairDiagram_empty_iff.2 ⟨rfl, hD⟩, eta_mul_diagramValue hr h3 ha⟩

/-- **The two SO(3) invariants.** The invariant that is multiplicative under connected sum is the
product over the connected components of `η⁻¹` times the invariant of the pair with the empty
link. -/
theorem isSO3KirbyMelvinValue_iff [IsManifold I ∞ M] [T2Space M] (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) :
    IsSO3KirbyMelvinValue r a M oM z ↔
      ∃ (k : ℕ) (U : Fin k → Opens M) (w : Fin k → ℂ),
        (∀ i, IsConnected (U i : Set M)) ∧ (∀ x : M, ∃! i, x ∈ U i) ∧
          (∀ i, IsPairValue r a (U i) (oM.restrictOpens (U i)) (∅ : Skein.FramedLink I (U i))
            (eta r a * w i)) ∧ z = ∏ i, w i := by
  simp only [isPairValue_empty_iff_exists hr h3 ha]
  exact and_iff_right ⟨h3, hr, ha⟩

/-- **The two SO(3) invariants of a connected manifold** differ by the factor `η`. -/
theorem isPairValue_empty_iff [IsManifold I ∞ M] [T2Space M] (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) :
    IsPairValue r a M oM (∅ : Skein.FramedLink I M) (eta r a * z) ↔
      ConnectedSpace M ∧ IsSO3KirbyMelvinValue r a M oM z := by
  rw [isPairValue_empty_iff_exists hr h3 ha]
  constructor
  · rintro ⟨D, o, f, hD, rfl⟩
    have : ConnectedSpace M := by
      obtain ⟨n, L, -, hS⟩ := hD
      exact hS.connectedSpace
    exact ⟨this, ⟨h3, hr, ha⟩, 1, fun _ => ⊤, fun _ => _, fun _ => isConnected_univ,
      fun x => ⟨0, trivial, fun i _ => Subsingleton.elim i 0⟩,
      fun _ => ⟨D, o, f, (isSurgeryDiagram_restrictOpens_iff rfl).2 hD, rfl⟩, by simp⟩
  · rintro ⟨hM, -, k, U, w, hc, hx, hv, rfl⟩
    obtain ⟨x⟩ := hM.toNonempty
    obtain ⟨i, hi, -⟩ := hx x
    have hcl : IsClosed (U i : Set M) := by
      rw [← isOpen_compl_iff, show (U i : Set M)ᶜ = ⋃ j ∈ {j | j ≠ i}, (U j : Set M) from ?_]
      · exact isOpen_biUnion fun j _ => (U j).2
      · ext y
        obtain ⟨j, hj, hj'⟩ := hx y
        simp only [mem_compl_iff, SetLike.mem_coe, mem_iUnion, mem_ofPred_eq, exists_prop]
        exact ⟨fun h => ⟨j, fun e => h (e ▸ hj), hj⟩,
          fun ⟨l, hl, hy⟩ h => hl ((hj' l hy).trans (hj' i h).symm)⟩
    have hU : (U i : Set M) = univ := IsClopen.eq_univ ⟨hcl, (U i).2⟩ ⟨x, hi⟩
    have huniq : ∀ j, j = i := fun j => by
      obtain ⟨y, hy⟩ := (hc j).nonempty
      exact (hx y).unique hy (hU.symm.subset (mem_univ y))
    obtain ⟨D, o, f, hD, hw⟩ := hv i
    refine ⟨D, o, f, (isSurgeryDiagram_restrictOpens_iff hU).1 hD, ?_⟩
    rw [← hw, Fintype.prod_eq_single i fun j hj => absurd (huniq j) hj]

end SharedLemmasB.SO3KirbyMelvin
