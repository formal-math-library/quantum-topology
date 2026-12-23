/-
The region of a line contains a solution.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterValues
import Canon.Lemmas.SeibergWitten.VortexSurface.CountedRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalLines

/-!
# The region of a line contains a solution

A family of moving exact one-forms begins with one that rests. Each of these lines has a region of
solutions of the Seiberg-Witten equations. If at both ends of the last line there is only one
monopole with a given label, then the solutions between them are counted by an equivalence of
complexes, and so there is such a solution.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_exists_isMovingLine`
-/

open Filter Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- **The region of a line contains a solution** between the only monopoles with a label, if the
line belongs to a family that begins with a line at rest. -/
theorem exists_forall_exists_isMovingLine (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
    {l l' : GradedLabel A} {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ},
    C₀ ≤ C →
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ → 0 < h →
    ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A l.label ≤ a →
    v ∈ Ioo (α / 2) α → α < v' → (∀ t, Ξ 0 t = Ξ 0 (-S)) → |φ 0| < R →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
    (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) →
    ∀ {κ γ η E' : ℝ} {b : ℝ → ℝ}, hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E' α →
    ∀ {x y : MonopoleFloer.Field Y}, (P.datum s).IsOnlyPair lab l (Ξ 1 (-S)) x →
    l'.label = l.label → (P.datum s).IsOnlyPair lab l' (Ξ 1 S) y →
    ∀ {hS : IsTame (P.datum s).isLocalFrameOn (P.datum s).field
        (exactPerturbation (P.datum s).isLocalFrameOn (Ξ 1 (-S)))}
      {hS' : IsTame (P.datum s).isLocalFrameOn (P.datum s).field
        (exactPerturbation (P.datum s).isLocalFrameOn (Ξ 1 S))},
    ((P.datum s).perturb hS).IsNondegenerate x → ((P.datum s).perturb hS').IsNondegenerate y →
    ∃ x' y' w, IsMovingLine (P.datum s).isLocalFrameOn (P.datum s).field
        (fun t => exactForm (P.datum s).isLocalFrameOn (Ξ 1 t)) x' y' w ∧
      (∃ g ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g x' = x) ∧
      (∃ g ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g y' = y) ∧
      |(P.datum s).velocityFlux (Ξ 1) w - φ 1| < R ∧
      ∀ t t', t ≤ t' → ∫ τ in t..t', fieldNorm (P.datum s).frame 0 (timeDeriv 1 w τ) ^ 2 ≤
        5 * (E₀ + (a + 5) / h + R + 20) + 2 := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_isRegionMap hP
  obtain ⟨C₂, hC₂, h2⟩ := exists_forall_isNormalWay hP
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁,
    fun {s Λ A lab l l' R E₀ h a ε E C v α v' S Ξ φ} hC H hφ h0 hε hR hE₀ hE hla hv hα hΞ hφ0 w hw
      hwΞ κ γ η E' b hcl x y hx hl hy hS hS' hxN hyN => ?_⟩
  obtain rfl : w = fun u => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S) := funext hwΞ
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h3 := H.isRegionLine h1'
  obtain ⟨b₁, b₂, h₁, h₂, -⟩ := h3.exists_isLevelEnd
  have hl0 : Ξ 1 (-S) = Ξ 0 S := (H.eq_left 1 le_rfl).trans (hΞ S).symm
  -- the data
  have h₁' : (P.datum s).IsLevelEnd lab h b₁ a ε E (α / 2) (4 * α) (Ξ 0 S) :=
    ⟨hl0 ▸ h₁.isClusterLabelling, fun hξ y hf hy => hcl.value h0' hf y hy⟩
  obtain ⟨X, hX, hXα⟩ := h₁'.exists_labelledDatum hcl.exists_lt (α := (α / 2 + v) / 2)
    ⟨by linarith [hv.1], by linarith [hv.2, hcl.pos]⟩
  obtain ⟨X', hX', hXα'⟩ := h₂.exists_labelledDatum hcl.exists_lt ⟨hv.2, hα⟩
  obtain ⟨p, β, hp, hβ, hf⟩ := h1 ((le_max_left _ _).trans hC) h3 (α₀ := (α / 2 + v) / 2)
    (by linarith [hv.1]) (hl0 ▸ hX) hX' (fun n => (congrArg _ (hXα n)).le)
    (fun n => (congrArg _ (hXα' n)).ge) (le_max_left S 1) (le_max_right S 1)
  have h8 : 5 * ((a + 4) / κ) + 2 ≤ E' := by
    have h8 : (a + 4) / κ ≤ (|a| + 4) / κ :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self a]) hcl.factor_pos.le
    have h9 : 0 ≤ (|a| + 4) / κ := div_nonneg (by positivity) hcl.factor_pos.le
    linarith [hcl.le_energy]
  have hδ {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {X : ℕ → (P.datum s).LabelledDatum lab a}
      (hX : (P.datum s).TendsToForm (fun n => (X n).perturbation)
        (exactForm (P.datum s).isLocalFrameOn (Ξ u S))) : ∀ᶠ n in atTop,
      IsClusterMap A a (X n).label (X n).degree (X n).label (X n).degree (-1)
        (X n).counted.differential := by
    filter_upwards [(hcl.isClusterLabelling hu).eventually_isClusterMap hcl.factor_pos
      hcl.error_le_one h8 (t := 0) (by simp) (q := fun n => (X n).perturbation) hX] with n hn
    exact (hn ((X n).on hw u) rfl).1
  refine H.exists_isMovingLine h0 hε hR hE hla h1' hx hl hy hxN hyN (le_max_left S 1) hp hβ
    (Eventually.frequently ?_)
  filter_upwards [h2 ((le_max_right _ _).trans hC) H hφ h0 hε hR hE₀ hE hla hv hα hΞ hφ0 hw hwΞ hcl
    ⟨1, one_pos, fun _ => univ, fun _ _ _ => .of_forall fun _ => mem_univ _⟩ hXα'
    (fun _ => (h3.mono (le_max_left S 1)).eq_left) (fun _ => (h3.mono (le_max_left S 1)).eq_right)
    (le_max_right S 1) hp hβ, hf, hδ h0' hX, hδ h1' hX'] with n h4 ⟨f, hf⟩ h5 h6
  refine ⟨f, hf.isCountMap, fun σ g hσ hσ' hg => ?_⟩
  obtain ⟨F, hF, -, z, hz, hfz⟩ := h4 hσ (fun g hg => (hσ' g).1 hg) hf.isCountMap
  obtain ⟨F', hF'⟩ := hF.exists_inverse
  have hσl := (hσ' σ).2 rfl
  have hgl := (hg g).2 rfl
  have h7 : (X' n).counted.differential z g = 0 := by
    refine apply_eq_zero_of_forall fun i hi => by_contra fun h7 => ?_
    obtain rfl := (hg i).1 (hz i hi)
    obtain ⟨-, h8⟩ | ⟨h8, -⟩ := h6 i (hgl ▸ hla) i h7
    · omega
    · exact h8.false
  rw [hfz g hgl, h7, add_zero]
  exact (hF'.isUnit_apply_single h5 (hσl ▸ hla) (fun i hi => (hσ' i).1 (hi.trans hσl)) fun i hi =>
    (hg i).1 (hi.trans hσl)).ne_zero

end FurtherProofs.MonopoleKnot.DataPath
