/-
Equivalences in low degrees between the complexes of data with hills.
-/
import Canon.Lemmas.MonopoleFloer.Complex.Cancel
import Canon.Lemmas.MonopoleFloer.Complex.LowDegrees
import Canon.Lemmas.MonopoleFloer.Complex.Shift
import Canon.Lemmas.MonopoleFloer.Push.HillRanges
import Canon.Lemmas.MonopoleFloer.Push.LineMaps
import Canon.Lemmas.MonopoleFloer.Push.LowDegrees
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Data with hills of one class

Two data for one torsion class give sequences of data with hills.  Their complexes are equivalent in
low degrees, if the hills are high, deep and small.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isEquivalenceBelow`: **the equivalence**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {p : D.Slice} {σ : BlownUp D.Slice → ℂ} {k : ℝ → ℝ} {P : D.Push p σ k}

/-- A number of trajectories which is not zero counts one. -/
private theorem exists_isTrajectory_of_integralRigid_ne_zero {d : D.OrientationData}
    {a b : D.BlownUpClass} (h : integralRigid d a b ≠ 0) : ∃ γ, IsTrajectory _ _ _ a b γ := by
  rw [integralRigid] at h
  split_ifs at h with h1
  · obtain ⟨_, γ, hγ, -⟩ := nonempty_of_integralRigidReducible_ne_zero d h
    exact ⟨γ, hγ⟩
  · obtain ⟨_, γ, hγ, -⟩ := nonempty_of_signedCount_ne_zero h
    exact ⟨γ, hγ⟩

namespace Push.IsClosedRange

variable {R R' L L' : ℝ} {n : ℕ} {A A' : Set (P.datum n).BlownUpClass}

/-- **The complex of a closed set** is a part of those of larger sets. -/
theorem lmapDomain_differential (h : P.IsClosedRange R L A) (h' : P.IsClosedRange R' L' A')
    (hA : A ⊆ A') (d : (P.datum n).OrientationData) (x : A →₀ ℤ) :
    Finsupp.lmapDomain ℤ ℤ (inclusion hA) (P.differential d A x) =
      P.differential d A' (Finsupp.lmapDomain ℤ ℤ (inclusion hA) x) := by
  have := h.finite.to_subtype
  have := h'.finite.to_subtype
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, map_smul, map_smul]
    congr 1
    ext y
    rw [Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, differential,
      differential, matrixEndomorphism_single_apply (Set.toFinite _)]
    by_cases hy : (y : (P.datum n).BlownUpClass) ∈ A
    · obtain ⟨y, rfl⟩ : ∃ z : A, inclusion hA z = y := ⟨⟨y, hy⟩, rfl⟩
      rw [Finsupp.mapDomain_apply (inclusion_injective hA),
        matrixEndomorphism_single_apply (Set.toFinite _)]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ => hy (hz ▸ z.2)]
      by_contra h0
      obtain ⟨γ, hγ⟩ := exists_isTrajectory_of_integralRigid_ne_zero (Ne.symm h0)
      exact hy (h.mem_of_isTrajectory x.2 hγ)

end Push.IsClosedRange

/-- The bound for the rates in closed sets of classes may be as large as one likes. -/
private theorem exists_isClosedRange_of_le (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (R₀ M : ℝ) :
    ∃ L ≥ M, ∀ {p : D.Slice} {σ : BlownUp D.Slice → ℂ} k, D.IsHillFor L k → ∀ P : D.Push p σ k,
      ∀ᶠ n in atTop, ∃ A : Set (P.datum n).BlownUpClass, P.IsClosedRange R₀ L A := by
  obtain ⟨L, hL⟩ := Push.exists_isClosedRange hf ha R₀
  exact ⟨max L M, le_max_right _ _, fun k hk P => (hL k (hk.mono (le_max_left _ _)) P).mono
    fun n ⟨A, hA⟩ => ⟨A, { hA with
      rate_le := fun hx hc => (hA.rate_le hx hc).trans (le_max_left _ _) }⟩⟩

/-- **The complexes of data with hills** of one torsion class are equivalent in low degrees.  The
shift of the degrees does not depend on the perturbations. -/
theorem exists_isEquivalenceBelow {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y} {D' : SliceDatum}
    {f : D.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : D'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} (h : D.IsOver o s f)
    (h' : D'.IsOver o s f') (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (hf' : HasFlatConnection D'.isLocalFrameOn D'.field) :
    ∃ c : ℤ, ∀ {q q'} (hq : IsTame D.isLocalFrameOn D.field q)
      (hq' : IsTame D'.isLocalFrameOn D'.field q'),
      IsAdmissiblePerturbation D.isLocalFrameOn D.field q →
      IsAdmissiblePerturbation D'.isLocalFrameOn D'.field q' → ∀ N R₀, ∃ R, ∀ k,
      (D.perturb hq).IsHillFor R k → (D'.perturb hq').IsHillFor R k →
      ∀ {p σ p' σ'} (P : (D.perturb hq).Push p σ k) (P' : (D'.perturb hq').Push p' σ' k)
        (d : ∀ n, (P.datum n).OrientationData) (d' : ∀ n, (P'.datum n).OrientationData),
        ∀ᶠ n in atTop, ∃ L L' A A',
          P.IsClosedRange R₀ L (n := n) A ∧ P'.IsClosedRange R₀ L' (n := n) A' ∧
          ∃ f, IsEquivalenceBelow N (fun x : A => (P.datum n).degree x) (P.differential (d n) A)
            (P.action (d n) A) (fun x : A' => (P'.datum n).degree x + c)
            (P'.differential (d' n) A') (P'.action (d' n) A') f ∧
            ∃ H, f ∘ₗ P.action (d n) A - P'.action (d' n) A' ∘ₗ f =
              P'.differential (d' n) A' ∘ₗ H + H ∘ₗ P.differential (d n) A := by
  obtain ⟨c, hc⟩ := exists_lineMaps h h' hf hf'
  refine ⟨c, fun hq hq' ha ha' N R₀ => ?_⟩
  by_contra hgoal
  obtain ⟨K, hK⟩ := hc hq hq' ha ha'
  obtain ⟨M, hM⟩ := exists_rate_le_of_degree_le (D := D.perturb hq) hf ha N
  obtain ⟨M', hM'⟩ := exists_rate_le_of_degree_le (D := D'.perturb hq') hf' ha' (N - c)
  obtain ⟨L, hL⟩ := Push.exists_isClosedRange (D := D.perturb hq) hf ha (max R₀ M)
  obtain ⟨L₁, h1, hL₁⟩ :=
    exists_isClosedRange_of_le (D := D'.perturb hq') hf' ha' (max (max R₀ M') (K L)) (K L)
  obtain ⟨L₂, h2, hL₂⟩ :=
    exists_isClosedRange_of_le (D := D.perturb hq) hf ha (max L (K L₁)) (K L₁)
  obtain ⟨L₃, h3, hL₃⟩ :=
    exists_isClosedRange_of_le (D := D'.perturb hq') hf' ha' (max L₁ (K L₂)) (K L₂)
  obtain ⟨R, hR⟩ := hK L L₁ L₂ L₃ h1 h2 h3
  obtain ⟨B, hB⟩ := (Set.toFinite {0, L, L₁, L₂, L₃, R}).bddAbove
  simp only [upperBounds_insert, mem_inter_iff, mem_Ici, upperBounds_singleton] at hB
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
  refine hgoal ⟨B, fun k hk hk' _ _ _ _ P P' d d' => ?_⟩
  filter_upwards [hM P (hk.mono b0), hM' P' (hk'.mono b0), hL k (hk.mono b1) P,
    hL₁ k (hk'.mono b2) P', hL₂ k (hk.mono b3) P, hL₃ k (hk'.mono b4) P',
    hR k (hk.mono b5) (hk'.mono b5) P P' d d'] with n hM hM' ⟨A, hA⟩ ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ ⟨A₃, hA₃⟩
      hR
  have h2 := hA.subset hA₂ (le_max_left _ _)
  have h3 := hA₁.subset hA₃ (le_max_left _ _)
  obtain ⟨F, G, F', hF, hG', hFδ, hGδ, ⟨H, hH⟩, h4, h5⟩ := hR _ A A₂ A₁ A₃ h2 h3 hA
    (hA₁.mono (le_max_right _ _)) (hA₂.mono (le_max_right _ _)) (hA₃.mono (le_max_right _ _))
  have hV (x) (hx : P.differential (d n) A x = 0) : F (P.action (d n) A x) -
      P'.action (d' n) A₁ (F x) ∈ LinearMap.range (P'.differential (d' n) A₁) :=
    ⟨H x, by simpa [hx] using (LinearMap.congr_fun hH x).symm⟩
  refine ⟨L, L₁, A, A₁, hA.mono (le_max_left _ _),
    hA₁.mono ((le_max_left _ _).trans (le_max_left _ _)), F, ?_, H, hH⟩
  refine isEquivalenceBelow_of_inverse (hA₂.isGradedComplex hf _)
    ((hA₃.isGradedComplex hf' _).add_const c)
    (inclusion_injective h2) (fun _ => rfl) (fun y hy => ?_) (hA.lmapDomain_differential hA₂ h2 _)
    (inclusion_injective h3) (fun _ => rfl) (fun y hy => ?_) (hA₁.lmapDomain_differential hA₃ h3 _)
    hF hFδ hG' hGδ hV (fun x hx => (h4 x hx).1) h5 fun x hx => (h4 x hx).2
  · obtain ⟨c₀, hc, hr⟩ := (hA₂.isRange y).2 y.2
    exact ⟨⟨y, (hA.isRange y).1 ⟨c₀, hc, hr, (hM y hy c₀ hc hr).trans (le_max_right _ _)⟩⟩, rfl⟩
  · obtain ⟨c₀, hc, hr⟩ := (hA₃.isRange y).2 y.2
    exact ⟨⟨y, (hA₁.isRange y).1 ⟨c₀, hc, hr, (hM' y (by omega) c₀ hc hr).trans
      ((le_max_right _ _).trans (le_max_left _ _))⟩⟩, rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
