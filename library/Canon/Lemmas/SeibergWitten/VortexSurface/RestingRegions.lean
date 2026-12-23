/-
Normal maps count the solutions in the regions of lines at rest.
-/
import Canon.Lemmas.MonopoleFloer.Lines.RestrictedSteps
import Canon.Lemmas.SeibergWitten.VortexSurface.EqualCounts
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionSteps

/-!
# Solutions in the regions of lines at rest

Along a line at rest the solutions of late equations are counted by maps of the monopole Floer
complexes, and all of them lie in the region of the line.  So any late equations for this line have
as many solutions in the region as a short normal map says, up to boundaries.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isNormalWay_rest`
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- The flux through a line at rest is zero. -/
private theorem fluxBorder_of_rest {ξ : ℝ → Y → Fin 3 → ℝ} {S φ R β : ℝ} (hξ : ∀ t, ξ t = ξ S)
    (z : ℝ → MonopoleFloer.Field Y) : fluxBorder P s ξ φ R β z = φ ^ 2 - R ^ 2 - β := by
  have h1 : (P.datum s).velocityFlux ξ z = 0 := by
    refine (integral_congr_ae (.of_forall fun t => ?_)).trans (integral_zero _ _)
    refine (integral_congr_ae (.of_forall fun y => ?_)).trans (integral_zero _ _)
    have h2 : deriv (fun t => ξ t y) t = 0 := by
      rw [funext hξ]
      exact deriv_const _ _
    simp only [h2, zero_dotProduct]
  rw [fluxBorder, h1, zero_sub, neg_sq]

/-- More pairs are allowed if their values may be larger. -/
private theorem lowChange_subset {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {X Z : D.LabelledDatum lab a}
    (h : X.IsVariant Z) {α β : ℝ}
    (hα : HasFlatConnection D.isLocalFrameOn D.field → α ≤ β) :
    (D.lowChange X.isTame α).allowed ⊆ (D.lowChange Z.isTame β).allowed := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  exact fun x hx hf => (hx hf).imp fun g hg => ⟨hg.1, hg.2.trans_le (hα hf)⟩

private theorem isRestriction_on {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w) {t : ℝ}
    {X Z : (P.datum s).LabelledDatum lab a} {E} (h : X.IsRestriction Z E) :
    (X.on hw t).IsRestriction (Z.on hw t) E := by
  obtain ⟨⟨S, hS, hr, l, deg, hc, hm, rfl⟩, h⟩ := h
  exact ⟨⟨S, hS, hr, l, deg, hc, hm, rfl⟩, h⟩

private theorem toChange_on {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w) {t α : ℝ}
    {Z : (P.datum s).LabelledDatum lab a} (hZ : Z.toChange = (P.datum s).lowChange Z.isTame α) :
    (Z.on hw t).toChange = (hw.toPath.datum t).lowChange (Z.on hw t).isTame α := by
  obtain ⟨⟨q, hq, S, hS⟩, _, _, _, _, _, _, _, _, _⟩ := Z
  obtain rfl : S = ((P.datum s).lowChange hq α).allowed := congrArg SliceDatum.Change.allowed hZ
  rfl

/-- A labelled step after a restriction. -/
private theorem comp_on {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w) {t t' ρ α β : ℝ}
    {X Z X' : (P.datum s).LabelledDatum lab a} {E} (h : X.IsRestriction Z E)
    (hZ : Z.toChange = (P.datum s).lowChange Z.isTame α)
    {F : (Z.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)}
    (hF : hw.toPath.IsLabelledStep ρ α β (Z.on hw t) (X'.on hw t') F) :
    hw.toPath.IsLabelledStep ρ α β (X.on hw t) (X'.on hw t') (F ∘ₗ E) :=
  IsLabelledStep.comp_isRestriction (isRestriction_on hw h) (toChange_on hw hZ) hF

/-- A line at rest needs no higher values. -/
private theorem lt_of_rest {D : SliceDatum}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S φ : ℝ} {ξ : ℝ → D.Slice → Fin 3 → ℝ}
    (H : D.IsRegionLine lab l R E₀ h a ε E C v α v' S ξ φ) {ξ₀ : D.Slice → Fin 3 → ℝ}
    (hξ : ∀ t, ξ t = ξ₀) (hf : HasFlatConnection D.isLocalFrameOn D.field) : v < α := by
  have h1 := H.add_integral_lt hf
  have h2 (t : ℝ) : timeDeriv 1 (fun t => ((ξ t, 0) : MonopoleFloer.Field D.Slice)) t = 0 := by
    rw [funext hξ]
    simp only [timeDeriv, iteratedDeriv_const, one_ne_zero, if_false]
    rfl
  simpa only [h2, fieldNorm_zero_right, zero_mul, integral_zero, add_zero] using h1

/-- **BASE.**  The solutions in the region of a line at rest are counted by normal maps. -/
theorem exists_forall_isNormalWay_rest (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ → ContDiff ℝ ∞ φ → 0 < h →
    ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → A l.label ≤ a →
    (∀ t, Ξ 0 t = Ξ 0 (-S)) → |φ 0| < R → ∀ {α₀ : ℝ}, α₀ < v →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
    (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) →
    ∀ {κ γ η E' : ℝ} {b : ℝ → ℝ}, hw.toPath.HasClusters (Icc 0 1) lab a κ b γ η E' α →
    ∀ (N : hw.toPath.Net (Icc 0 1)) {X₀ X Z X' : ℕ → (P.datum s).LabelledDatum lab a}
      {e : ∀ n, ((X₀ n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
        ((X n).toChange.datum.CriticalClass →₀ ℤ)}
      {e' : ∀ n, ((X n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
        ((Z n).toChange.datum.CriticalClass →₀ ℤ)},
      (∀ n, (X₀ n).IsRestriction (X n) (e n)) → (∀ n, (X n).IsRestriction (Z n) (e' n)) →
      (∀ n, (X₀ n).allowed ⊆ ((P.datum s).lowChange (X₀ n).isTame α₀).allowed) →
      (∀ n, (Z n).toChange = (P.datum s).lowChange (Z n).isTame α) →
      (∀ n, (X' n).toChange = (P.datum s).lowChange (X' n).isTame α) → ∀ {S' : ℝ}, 1 ≤ S' →
      ∀ {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {β : ℕ → ℝ},
      IsLineSequence X₀ X' (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ 0 t)) S' p →
      Tendsto β atTop (𝓝 0) → ∀ᶠ n in atTop,
        ∀ {σ : (X₀ n).toChange.datum.CriticalClass}, (∃ y ∈ lab l, σ.IsRepresentedBy y) →
          (∀ g, (X₀ n).label g = l.label → g = σ) → ∀ {f},
          IsCountMap (X₀ n) (X' n) (p n) (fluxBorder P s (Ξ 0) (φ 0) R (β n)) f →
          ∃ F, (X n).IsEquiv (X' n) F ∧ IsNormalWay N α ((X n).on hw 0) ((X' n).on hw 0) F ∧
            ∃ z : (X' n).toChange.datum.CriticalClass →₀ ℤ,
              (∀ g, z g ≠ 0 → (X' n).label g = l.label) ∧ ∀ g, (X' n).label g = l.label →
                f (single σ 1) g = F (e n (single σ 1)) g +
                  (X' n).counted.differential z g := by
  borelize Y
  obtain ⟨C₀, hC₀, h1⟩ := exists_forall_isCountMap_eq hP
  refine ⟨C₀, hC₀, fun {s Λ A lab l R E₀ h a ε E C v α v' S Ξ φ} hC H hφ hh hε hR hE₀ hE hl hΞ hφR
    {α₀} hα₀ {w} hw hwΞ {κ γ η E' b} hK N {X₀ X Z X' e e'} he he' hX₀ hZ hX' {S'} hS {p β} hp
    hβ => ?_⟩
  have hΞ' (t t' : ℝ) : Ξ 0 t = Ξ 0 t' := (hΞ t).trans (hΞ t').symm
  have hw0 : (fun t => exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ 0 t)) = fun _ => w 0 :=
    funext fun t => by rw [hwΞ, hΞ' t]
  rw [hw0] at hp
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hq (n : ℕ) := ((he n).1.trans (he' n).1).perturbation_eq
  obtain ⟨δ, hδ, h2⟩ := hw.exists_isLineSequence hK i0 N.size_pos
  obtain ⟨W, E, G, p', hW, hWα, hp', h2⟩ := h2 0 i0 0 i0 (by simpa using hδ.le)
    (by simpa using hδ.le) (by simpa only [← hq] using hp.tendsToForm_left) hp.tendsToForm_right
    hZ hX'
  have hstep : (fun t => w ((TimeLine.step 0 0).toFun t)) = fun _ => w 0 := by
    funext t
    simp [TimeLine.step]
  replace hp' := hp'.congr hq fun n => (hW n).1.perturbation_eq.symm
  rw [hstep] at hp'
  filter_upwards [h2, h1 hC H hφ hh hε hR hE₀ hE hl hα₀ i0 hX₀
    (fun n => (congrArg SliceDatum.Change.allowed (hX' n)).ge) (fun t _ => hΞ' t _)
    (fun t _ => hΞ' t _) (by norm_num) (fun t _ => hΞ' t _) (fun t _ => hΞ' t _) hS (hw0 ▸ hp')
    (hw0 ▸ hp) (β := fun _ => 0) tendsto_const_nhds hβ,
    N.eventually_mem i0 (AreForms.tendsTo (hw := hw) (q := fun n => (X n).perturbation)
      ⟨by simpa only [(he _).1.perturbation_eq] using hp.tendsToForm_left,
        fun k => (X k).isAdmissible⟩ rfl),
    N.eventually_mem i0 (AreForms.tendsTo (hw := hw) ⟨hp.tendsToForm_right,
      fun k => (X' k).isAdmissible⟩ rfl)] with n ⟨k1, k2, k3⟩ k4 k5 k6 σ hσ hσ' f hf
  obtain ⟨E₂, k7⟩ := ((he n).1.trans (he' n).1).exists_isRestriction
  have k8 : IsCountMap (X₀ n) (X' n) (p' n) (fluxBorder P s (Ξ 0) (φ 0) R 0)
      ((E n ∘ₗ G n) ∘ₗ E₂) := by
    refine ((k1.isCountMap.comp_isRestriction (hW n) ?_).isRestriction_comp k7 ?_).congr fun z => ?_
    · exact (congrArg SliceDatum.Change.allowed (hX' n)).le.trans
        ((lowChange_subset (hW n).1.symm fun _ => le_rfl).trans (hWα n))
    · exact (hX₀ n).trans ((lowChange_subset k7.1 fun hf => (hα₀.trans (lt_of_rest
        (H.isRegionLine i0) (hΞ' · 0) hf)).le).trans (congrArg SliceDatum.Change.allowed (hZ n)).ge)
    · rw [fluxBorder_of_rest fun t => hΞ' t 0]
      exact iff_of_true (by norm_num) (by linarith [sq_lt_sq' (abs_lt.1 hφR).1 (abs_lt.1 hφR).2])
  obtain ⟨z, hz, h3⟩ := (k4 hσ k8).2 hσ' hf
  refine ⟨(E n ∘ₗ G n) ∘ₗ e' n, k3.comp (he' n).isEquiv,
    .step i0 i0 k5 k6 (comp_on hw (he' n) (hZ n) k2), z, hz, fun g hg => ?_⟩
  have hσl : A ((X₀ n).label σ) ≤ a :=
    (congrArg A (SliceDatum.LabelledDatum.label_eq hσ)).trans_le hl
  rw [h3 g hg]
  exact congrArg (fun x => (E n ∘ₗ G n) x g + (X' n).counted.differential z g)
    ((he n).comp_apply (he' n) k7 hσl).symm

end FurtherProofs.MonopoleKnot.DataPath
