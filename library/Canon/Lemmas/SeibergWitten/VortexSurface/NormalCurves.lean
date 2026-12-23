/-
The solutions in the flux region of a line are counted by normal maps.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearGenerators
import Canon.Lemmas.MonopoleFloer.Lines.UniqueCounts
import Canon.Lemmas.MonopoleFloer.Lines.WaysExist
import Canon.Lemmas.SeibergWitten.VortexSurface.MovingCounts
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalLines
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalRegions

/-!
# Curves with normal regions

A line that follows a curve can be the last one of a family of lines with regions, which begins with
a line at rest. Then the solutions in its region are counted by normal maps, up to a boundary.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_hasNormalRegion`
-/

open Filter Finsupp Manifold MonopoleFloer Set
open FurtherProofs.AdmissibleFloer (mapOfMatrix)
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

section Line

variable {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  {L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q}

/-- The early generator has a representative with the first label. -/
private theorem CurveEquations.eventually_exists_mem {X : ℕ → (P.datum s).LabelledDatum lab a}
    (S : CurveEquations L X) (hl : A (l 0).label ≤ a) :
    ∀ᶠ n in atTop, ∃ y ∈ lab (l 0), (S.generator n).IsRepresentedBy y := by
  obtain ⟨b, hb⟩ := L.isCurveEnd.exists_isClusterLabelling
  have hn := L.isNondegenerate_left (hb.isTame 0)
  obtain ⟨y, hy, hyL, h1⟩ := hb.exists_tendsto_isRepresentedBy (t := 0) (by simp) S.tendsToForm hn
    L.isOnlyPair_left.mem hl L.isOnlyPair_left.exists_eq
  obtain ⟨k, r, hr, h2⟩ := hb.isLabelling.exists_forall_mem L.isOnlyPair_left.mem hn.1.smooth
  filter_upwards [h1, (hyL k).eventually_lt_const hr] with n h1 h3
  obtain ⟨σ, h4, h5⟩ := h1 (S.early n) rfl
  exact ⟨y n, h2 _ (hy n) h3, (h4 _).1 (S.label_generator n) ▸ h5⟩

end Line

private theorem eq_add_of_smul_eq {ι ι' : Type*} {M F f : (ι →₀ ℤ) →ₗ[ℤ] (ι' →₀ ℤ)}
    {d : (ι' →₀ ℤ) →ₗ[ℤ] (ι' →₀ ℤ)} {η : ℤˣ} {x : ι →₀ ℤ} {z : ι' →₀ ℤ} {g : ι'} (h : η • M = f)
    (h' : f x g = F x g + d z g) : M x g = η * F x g + d ((η : ℤ) • z) g := by
  obtain rfl : M = η • f := by rw [← h, smul_smul, Int.units_mul_self, one_smul]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_add, ← h', LinearMap.smul_apply,
    Finsupp.smul_apply, Units.smul_def, smul_eq_mul]

/-- **The solutions in the flux region of a line** are counted by normal maps, if this line is the
last one of a region family that begins with a line at rest. -/
theorem exists_forall_hasNormalRegion (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {κ Q : Type*}
    {l : Fin 2 → GradedLabel A} {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ}
    {c : Q → ℝ → κ → ℝ} {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ}
    {r R E₁ h₁ a ε₁ E₂ C₁ v₁ α v₁' : ℝ} {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
    (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₁ h₁ a ε₁ E₂ C₁ v₁ α v₁' ξ₁ k q)
    {E₀ h ε E C v v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionFamily lab (l 0) R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ →
    Ξ 1 = L.primitive → φ 1 = (P.datum s).velocityFlux L.primitive L.path → 0 < h → ε ≤ 1 / 2 →
    0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A (l 0).label ≤ a →
    v ∈ Ioo (α / 2) α → α < v' → (∀ t, Ξ 0 t = Ξ 0 (-S)) → |φ 0| < R →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
      (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) →
      ∀ {κ' γ η' E' : ℝ} {b : ℝ → ℝ}, hw.toPath.HasClusters (Icc 0 1) lab a κ' b γ η' E' α →
    ∀ (N : hw.toPath.Net (Icc 0 1)) {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
      (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
      (P.datum s).TendsToForm p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) →
      HasNormalRegion L hp fun _ X X' F =>
        X.IsEquiv X' F ∧ IsNormalWay N α (X.on hw 0) (X'.on hw 1) F := by
  obtain ⟨C₀, hC₀, hD⟩ := exists_forall_isNormalWay hP
  refine ⟨C₀, hC₀, ?_⟩
  intro s Λ A lab κ Q l ρ η x c V J r R E₁ h₁ a ε₁ E₂ C₁ v₁ α v₁' ξ₁ k q L E₀ h ε E C v v' S Ξ φ hC
    hΞ hφ hΞL hφL hh hε hR hE₀ hE hl hv hv' hrest hφ0 w hw hwΞ κ' γ η' E' b hcl N p hp hpt ψ hψ X T
    β hX hβ
  borelize Y
  -- the ends
  have hleft : L.primitive (-L.time) = Ξ 0 S := by
    rw [← L.eq_left (t := -max L.time S) (neg_le_neg (le_max_left _ _)), ← hΞL,
      hΞ.eq_left 1 (neg_le_neg (le_max_right _ _)), hrest S]
  have hright : ξ₁ = Ξ 1 S := by
    rw [← L.eq_right (le_max_left _ S), ← hΞL, hΞ.eq_right 1 (le_max_right _ _)]
  have hX' (n) : (X n).perturbation = p (ψ n) := congrArg SliceDatum.Change.perturbation (hX n)
  have h2 : (P.datum s).TendsToForm (fun n => (X n).perturbation)
      (exactForm (P.datum s).isLocalFrameOn ξ₁) := by
    simp only [hX']
    exact hpt.comp hψ.tendsto_atTop
  obtain ⟨p', hp', hcount⟩ := T.exists_isLineSequence h2
  have h1 := hD hC hΞ hφ hh hε hR hE₀ hE hl hv hv' hrest hφ0 hw hwΞ hcl N (X := T.early)
    (fun n => SliceDatum.eq_lowChange (hX n)) (S' := L.time + 22)
    (fun t ht => by
      rw [hΞL, L.eq_left (by linarith), L.eq_left (t := -(L.time + 22)) (by linarith)])
    (fun t ht => by rw [hΞL, L.eq_right (by linarith), L.eq_right (t := L.time + 22) (by linarith)])
    (by linarith [L.nonneg]) (hΞL ▸ hp') hβ
  -- some normal map
  have h3 : (P.datum s).TendsToForm (fun n => (T.early n).perturbation) (w 0) := by
    rw [hwΞ, ← hleft]
    exact T.tendsToForm
  have h4 : (P.datum s).TendsToForm (fun n => (X n).perturbation) (w 1) := by
    rw [hwΞ, ← hright]
    exact h2
  replace h4 := hcl.exists_isNormalWay isPreconnected_Icc N ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ ⟨h3, fun n => ((T.early n).on hw 0).isAdmissible⟩
      ⟨h4, fun n => ((X n).on hw 1).isAdmissible⟩
  filter_upwards [h1, h4, T.eventually_exists_mem hl] with n h1 h4 h5
  rw [hΞL, hφL] at h1
  by_cases h6 : ∃ f, IsCountMap (T.early n) (X n) (p' n) (fluxBorder P s L.primitive
      ((P.datum s).velocityFlux L.primitive L.path) R (β n)) f
  · obtain ⟨f, hf⟩ := h6
    obtain ⟨F, hF, hF', z, hz, hz'⟩ := h1 h5 (T.eq_generator n) hf
    refine ⟨F, ⟨hF, hF'⟩, fun {η₀} hη₀ hV => ⟨(η₀ : ℤ) • z, fun g hg => hz g ?_, fun g hg => ?_⟩⟩
    · intro h7
      exact hg (by simp [h7])
    · have h7 := (hcount n hη₀ _).eq hf
      exact eq_add_of_smul_eq (d := (X n).counted.differential) h7 (hz' g hg)
  · obtain ⟨F, hF, hF'⟩ := h4 ((T.early n).on hw 0) ((X n).on hw 1) rfl rfl
    exact ⟨F, ⟨hF', hF⟩, fun hη₀ _ => (h6 ⟨_, hcount n hη₀ _⟩).elim⟩

end FurtherProofs.MonopoleKnot.DataPath
