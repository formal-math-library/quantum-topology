/-
Normal maps between data which differ by their allowed pairs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.WaysExist

/-!
# Normal maps between data which differ by their allowed pairs

Late data near one point of a family may differ by their allowed pairs only.  They are joined by a
normal map, and it keeps a generator that is the only one with its label.  So the entries of normal
maps may be computed for other allowed pairs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.LabelledDatum.IsVariant.exists_forall_label_eq_iff`: the
  only generator with a label.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.eventually_exists_isNormalWay`: **normal maps**
  between such data.
* `FurtherProofs.MonopoleKnot.DataPath.HasClusters.hasEntry_of_isVariant`: **entries**.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Λ : Type*} {A : Λ → ℝ} {a : ℝ}

namespace SliceDatum.LabelledDatum

variable {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
  {X Z Z' : D.LabelledDatum lab a}

/-- Restrictions to two data agree at common generators. -/
private theorem IsRestriction.apply_eq_apply {E E'} (h : X.IsRestriction Z E)
    (h' : X.IsRestriction Z' E') {g : Z.toChange.datum.CriticalClass}
    {g' : Z'.toChange.datum.CriticalClass} {x : MonopoleFloer.Field D.Slice}
    (hx : g.IsRepresentedBy x) (hx' : g'.IsRepresentedBy x)
    (v : X.toChange.datum.CriticalClass →₀ ℤ) : E v g = E' v g' := by
  classical
  suffices h1 : Finsupp.lapply g ∘ₗ E = Finsupp.lapply g' ∘ₗ E' from LinearMap.congr_fun h1 v
  refine lhom_ext' fun w => LinearMap.ext_ring ?_
  refine (h.2 w g).trans (.trans (if_congr ⟨fun ⟨y, hy, hy'⟩ => ?_, fun ⟨y, hy, hy'⟩ => ?_⟩ rfl rfl)
    (h'.2 w g').symm)
  · obtain ⟨γ, hγ, rfl⟩ := hx.iff.1 hy'
    exact ⟨_, hy, hx'.gaugeField hγ⟩
  · obtain ⟨γ, hγ, rfl⟩ := hx'.iff.1 hy'
    exact ⟨_, hy, hx.gaugeField hγ⟩

/-- Generators of small action are generators for other allowed pairs. -/
private theorem IsVariant.exists_label_eq (h : X.IsVariant Z) {g : X.toChange.datum.CriticalClass}
    (hg : A (X.label g) ≤ a) : ∃ g' : Z.toChange.datum.CriticalClass, Z.label g' = X.label g ∧
      ∃ x, g.IsRepresentedBy x ∧ g'.IsRepresentedBy x := by
  obtain ⟨S, hS, hr, l', deg, hc, hm, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := X.hasClusters.exists_label_eq hc hm g hg
  obtain ⟨x, hx⟩ := g.exists_isRepresentedBy
  exact ⟨⟨g.1, h1⟩, h2, x, hx, hx⟩

/-- The only generator with a label is the only one for other allowed pairs. -/
theorem IsVariant.exists_forall_label_eq_iff (h : X.IsVariant Z) {l : Λ} (hl : A l ≤ a)
    {g : X.toChange.datum.CriticalClass} (hg : ∀ j, X.label j = l ↔ j = g) :
    ∃ g', (∀ j, Z.label j = l ↔ j = g') ∧ ∃ x, g.IsRepresentedBy x ∧ g'.IsRepresentedBy x := by
  have hgl := (hg g).2 rfl
  obtain ⟨g', h1, x, hx, hx'⟩ := h.exists_label_eq (g := g) (hgl ▸ hl)
  refine ⟨g', fun j => ⟨fun hj => ?_, fun hj => hj ▸ h1.trans hgl⟩, x, hx, hx'⟩
  obtain ⟨i, h2, y, hy, hy'⟩ := h.symm.exists_label_eq (g := j) (hj ▸ hl)
  obtain rfl := (hg i).1 (h2.trans hj)
  obtain ⟨γ, hγ, rfl⟩ := hx.iff.1 hy'
  exact hy.eq (hx'.gaugeField hγ)

end SliceDatum.LabelledDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  {P : DataPath Y V}

/-- The end of a step may have other allowed pairs. -/
private theorem IsLabelledStep.exists_of_isVariant {ρ α β : ℝ} {p p' : V}
    {X : (P.datum p).LabelledDatum lab a} {X' Z : (P.datum p').LabelledDatum lab a} {F}
    (hF : P.IsLabelledStep ρ α β X X' F) (hZ : X'.IsVariant Z) :
    ∃ F', P.IsLabelledStep ρ α β X Z F' ∧ ∀ {g g' g'' x}, g'.IsRepresentedBy x →
      g''.IsRepresentedBy x → F (single g 1) g' = F' (single g 1) g'' := by
  obtain ⟨Z₁, Z₂, E, G, E', h1, h2, h3, h4, h5, h6⟩ := hF
  obtain ⟨E'', hE⟩ := (h2.1.trans hZ).exists_isRestriction
  refine ⟨E'' ∘ₗ G ∘ₗ E, ⟨Z₁, Z₂, E, G, E'', h1, hE, h3, h4.trans ?_, h5, rfl⟩,
    fun {g g' g'' x} hx hx' => ?_⟩
  · obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hZ
    rfl
  · exact (congrArg (fun T : (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
      (X'.toChange.datum.CriticalClass →₀ ℤ) => T (single g 1) g') h6).trans
        (h2.apply_eq_apply hE hx hx' (G (E (single g 1))))

variable {C : Set V} {κ γ η E i : ℝ} {b : V → ℝ} (h : P.HasClusters C lab a κ b γ η E i)
  (hP : P.HasWays C i lab a) {p p' : V} (hp : p ∈ C)
include h hP hp

/-- **Late data with other allowed pairs** are joined by a normal map that keeps the only generator
with a label. -/
theorem HasClusters.eventually_exists_isNormalWay (N : P.Net C) {q} (hq : P.TendsTo p q) :
    ∀ᶠ k in atTop, ∀ X Z : (P.datum p).LabelledDatum lab a, X.perturbation = q k →
      X.IsVariant Z → ∃ F, IsNormalWay N i X Z F ∧
        IsClusterMap A a X.label X.degree Z.label Z.degree 0 F ∧ ∀ {l g g'}, A l ≤ a →
          (∀ j, X.label j = l ↔ j = g) → (∀ j, Z.label j = l ↔ j = g') → F (single g 1) g' = 1 := by
  obtain ⟨N₀, hN₀⟩ := hP.exists_isFine
  obtain ⟨δ, hδ, h1⟩ := h.exists_forall_isLabelledStep hp (N.inf N₀).size_pos
  have hpδ : ‖p - p‖ ≤ δ := by simpa using hδ.le
  filter_upwards [h1 p hp p hp hpδ hpδ hq.1 hq.1, (N.inf N₀).eventually_mem hp hq,
    hP.eventually_isClusterMap hp hq] with k h1 h2 h3 X Z hX hXZ
  have hZ : Z.perturbation = q k := by
    obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hXZ
    exact hX
  obtain ⟨F, hF, hFe⟩ := h1 X Z hX hZ
  obtain ⟨F', hF'⟩ := hFe.exists_inverse
  refine ⟨F, (IsNormalWay.step hp hp (hX ▸ h2) (hZ ▸ h2) hF).left, hF'.isClusterMap,
    fun {l g g'} hl hg hg' => ?_⟩
  have hgl : X.label g = l := (hg g).2 rfl
  obtain ⟨g₁, hg₁, x, hx, hx'⟩ := hXZ.exists_forall_label_eq_iff hl hg
  obtain rfl : g₁ = g' := (hg' g₁).1 ((hg₁ g₁).2 rfl)
  obtain ⟨F₀, hF₀, h4⟩ := hF.exists_of_isVariant hXZ.symm
  have h5 : IsNormalWay N₀ i X X F₀ :=
    (IsNormalWay.step (N := N.inf N₀) hp hp (hX ▸ h2) (hX ▸ h2) hF₀).right
  rw [h4 hx' hx]
  refine ((hN₀.areFilteredHomotopic h5 (.refl hp (hX ▸ h2.2))).apply_eq (h3 X hX) (h3 X hX) (g := g)
    (g' := g) (hgl ▸ hl) (fun i hi => (hg i).1 (hi.trans hgl)) (hgl ▸ hg)).trans ?_
  rw [LinearMap.id_apply, single_eq_same]

/-- **The entries of normal maps** may be computed for other allowed pairs. -/
theorem HasClusters.hasEntry_of_isVariant (hp' : p' ∈ C) {l : Λ} (hl : A l ≤ a) {σ : SignSystem A a}
    {c : ℤ} (H : ∀ (N : P.Net C) {q q'}, P.TendsTo p q → P.TendsTo p' q' → ∀ᶠ k in atTop,
      ∀ (X : (P.datum p).LabelledDatum lab a) (X' : (P.datum p').LabelledDatum lab a) (g g')
        (μ μ' : ℤ), X.perturbation = q k → X'.perturbation = q' k → (∀ i, X.label i = l ↔ i = g) →
        (∀ i, X'.label i = l ↔ i = g') → σ _ _ X g μ → σ _ _ X' g' μ' → ∃ Z Z' j j' F,
          X.IsVariant Z ∧ X'.IsVariant Z' ∧ (∀ i, Z.label i = l ↔ i = j) ∧
          (∀ i, Z'.label i = l ↔ i = j') ∧ IsNormalWay N i Z Z' F ∧
          IsClusterMap A a Z.label Z.degree Z'.label Z'.degree 0 F ∧
          F (single j 1) j' = c * (μ * μ')) : P.HasEntry C i lab l σ p p' c := by
  intro N q q' hq hq'
  filter_upwards [H N hq hq', h.eventually_exists_isNormalWay hP hp N hq,
    h.eventually_exists_isNormalWay hP hp' N hq'] with k h1 h2 h3 X X' g g' μ μ' hX hX' hg hg' hμ
    hμ'
  obtain ⟨Z, Z', j, j', F, hZ, hZ', hj, hj', hF, hFc, hFj⟩ := h1 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  have hZk : Z'.perturbation = q' k := by
    obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := hZ'
    exact hX'
  obtain ⟨F₀, hF₀, hF₀c, hF₀g⟩ := h2 X Z hX hZ
  obtain ⟨F₁, hF₁, hF₁c, hF₁g⟩ := h3 Z' X' hZk hZ'.symm
  have hgl : X.label g = l := (hg g).2 rfl
  have hjl : Z.label j = l := (hj j).2 rfl
  have h4 : IsClusterMap A a Z.label Z.degree X'.label X'.degree 0 (F₁ ∘ₗ F) := by
    simpa using hFc.comp hF₁c
  refine ⟨_, hF₀.comp (hF.comp hF₁), by simpa using hF₀c.comp h4, ?_⟩
  rw [LinearMap.comp_apply, hF₀c.comp_apply h4.isFilteredMap (hgl ▸ hl) (hgl ▸ hj)
    (hgl ▸ (hg' g').2 rfl), hF₀g hl hg hj, one_mul, LinearMap.comp_apply,
    hFc.comp_apply hF₁c.isFilteredMap (hjl ▸ hl) (hjl ▸ hj') (hjl ▸ (hg' g').2 rfl),
    hF₁g hl hj' hg', mul_one, hFj]

end DataPath

end FurtherProofs.MonopoleKnot
