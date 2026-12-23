/-
The entries of maps along ways between clusters of one generator.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalWays

/-!
# Entries of normal maps

Let the data at two points of a family have only one generator with a given label.  Normal maps
have an entry between these two generators.  It depends on the two points only, if signs of the
generators are given.  So it can be found along a way with several parts, and in other families
which contain the same way.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.HasWays`: late data are joined by normal maps, which depend
  on their ends only.
* `FurtherProofs.MonopoleKnot.DataPath.HasEntry`: the entry of normal maps.
* `FurtherProofs.MonopoleKnot.DataPath.HasOnly`: only one generator with a label.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.HasEntry.trans`: one way after the other.
* `FurtherProofs.MonopoleKnot.DataPath.HasEntry.eq`: two ways with the same ends.
* `FurtherProofs.MonopoleKnot.DataPath.HasEntry.of_comp`,
  `FurtherProofs.MonopoleKnot.DataPath.HasEntry.comp`: other parameters.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace MonopoleFloer

/-- The entry of a composition on clusters of one generator. -/
theorem IsClusterMap.comp_apply {R Λ G G' G'' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ}
    {lab : G → Λ} {lab' : G' → Λ} {lab'' : G'' → Λ} {deg : G → ℤ} {deg' : G' → ℤ} {e : ℤ}
    {F : (G →₀ R) →ₗ[R] (G' →₀ R)} {F' : (G' →₀ R) →ₗ[R] (G'' →₀ R)}
    (hF : IsClusterMap A a lab deg lab' deg' e F) (hF' : IsFilteredMap A a lab' lab'' F') {g : G}
    {g' : G'} {g'' : G''} (hg : A (lab g) ≤ a) (h1 : ∀ i, lab' i = lab g ↔ i = g')
    (h2 : lab'' g'' = lab g) :
    F' (F (single g 1)) g'' = F (single g 1) g' * F' (single g' 1) g'' := by
  suffices h : F' (F (single g 1) - F (single g 1) g' • single g' 1) g'' = 0 by
    rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, sub_eq_zero] at h
    exact h
  refine apply_eq_zero_of_forall fun i hi => by_contra fun h0 => ?_
  obtain rfl | hne := eq_or_ne i g'
  · simp at hi
  have h3 : F (single g 1) i ≠ 0 := by simpa [single_apply, hne.symm] using hi
  obtain ⟨h4, -⟩ | ⟨h4, -⟩ := hF g hg i h3
  · exact hne ((h1 i).1 h4)
  · exact absurd (hF' i (h4.le.trans hg) g'' h0) (by rw [h2]; exact h4.not_ge)

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {Λ : Type*}
  {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- Signs of the generators of data with labels: the generator `g` of the datum `X` has the sign
`μ`. -/
abbrev GeneratorSigns (D : SliceDatum) {Λ : Type*} {A : Λ → ℝ}
    (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) (a : ℝ) : Type _ :=
  ∀ X : D.LabelledDatum lab a, X.toChange.datum.CriticalClass → ℤ → Prop

/-- Signs of the generators of all data. -/
abbrev SignSystem {Λ : Type*} (A : Λ → ℝ) (a : ℝ) : Type _ :=
  ∀ (D : SliceDatum) (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)),
    GeneratorSigns D lab a

/-- Some late data near the one-form `v` have only one generator with the label `l`, and it has a
sign. -/
def SliceDatum.HasOnly (D : SliceDatum) {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    (v : D.Slice → Fin 3 → ℝ) (l : Λ) (σ : GeneratorSigns D lab a) : Prop :=
  ∃ q, D.TendsTo q v ∧ ∀ᶠ k in atTop, ∃ (X : D.LabelledDatum lab a) (g : _) (μ : ℤˣ),
    X.perturbation = q k ∧ (∀ i, X.label i = l ↔ i = g) ∧ σ X g μ

namespace DataPath

variable (P : DataPath Y V) {C : Set V}

/-- Over the set `C` late data are joined by normal maps, and for a fine net these depend on their
ends only. -/
structure HasWays (C : Set V) (h : ℝ) (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (a : ℝ) :
    Prop where
  exists_isFine : ∃ N : P.Net C, N.IsFine h lab a
  eventually_isClusterMap {p} (hp : p ∈ C) {q} (hq : P.TendsTo p q) :
    ∀ᶠ k in atTop, ∀ X : (P.datum p).LabelledDatum lab a, X.perturbation = q k →
      IsClusterMap A a X.label X.degree X.label X.degree (-1) X.counted.differential
  exists_isNormalWay (N : P.Net C) {p p'} (hp : p ∈ C) (hp' : p' ∈ C) {q q'} (hq : P.TendsTo p q)
    (hq' : P.TendsTo p' q') : ∀ᶠ k in atTop, ∀ (X : (P.datum p).LabelledDatum lab a)
      (X' : (P.datum p').LabelledDatum lab a), X.perturbation = q k → X'.perturbation = q' k →
        ∃ F, IsNormalWay N h X X' F ∧ IsActionEquiv A a X.label X.degree X'.label X'.degree
          X.counted.differential X.action X'.counted.differential X'.action F

/-- Some normal maps from late data at `p` to late data at `p'` have the entry `c` between the only
generators with the label `l`, beside their signs. -/
def HasEntry (C : Set V) (h : ℝ) (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (l : Λ)
    (σ : SignSystem A a) (p p' : V) (c : ℤ) : Prop :=
  ∀ (N : P.Net C) {q q'}, P.TendsTo p q → P.TendsTo p' q' → ∀ᶠ k in atTop,
    ∀ (X : (P.datum p).LabelledDatum lab a) (X' : (P.datum p').LabelledDatum lab a) (g g')
      (μ μ' : ℤ), X.perturbation = q k → X'.perturbation = q' k → (∀ i, X.label i = l ↔ i = g) →
      (∀ i, X'.label i = l ↔ i = g') → σ _ _ X g μ → σ _ _ X' g' μ' → ∃ F, IsNormalWay N h X X' F ∧
        IsClusterMap A a X.label X.degree X'.label X'.degree 0 F ∧ F (single g 1) g' = c * (μ * μ')

/-- Some late data at the point `p` have only one generator with the label `l`, and it has a
sign. -/
abbrev HasOnly (lab : GradedLabel A → Set (MonopoleFloer.Field Y)) (l : Λ) (σ : SignSystem A a)
    (p : V) : Prop :=
  (P.datum p).HasOnly (P.form p) l (σ (P.datum p) lab)

variable {P} {h : ℝ} {l : Λ} {σ : SignSystem A a} {p p' p'' : V} {c c' : ℤ}

/-- **One way after the other.** -/
theorem HasEntry.trans (hl : A l ≤ a) (h1 : P.HasEntry C h lab l σ p p' c)
    (h2 : P.HasEntry C h lab l σ p' p'' c') (h3 : P.HasOnly lab l σ p') :
    P.HasEntry C h lab l σ p p'' (c * c') := by
  intro N q q'' hq hq''
  obtain ⟨q', hq', h3⟩ := h3
  filter_upwards [h1 N hq hq', h2 N hq' hq'', h3] with k h1 h2 h3 X X'' g g'' μ μ'' hX hX'' hg hg''
    hμ hμ''
  obtain ⟨X', g', μ', hX', hg', hμ'⟩ := h3
  obtain ⟨F, hF, hFc, hFg⟩ := h1 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  obtain ⟨F', hF', hFc', hFg'⟩ := h2 X' X'' g' g'' μ' μ'' hX' hX'' hg' hg'' hμ' hμ''
  have hgl : X.label g = l := (hg g).2 rfl
  refine ⟨_, hF.comp hF', by simpa using hFc.comp hFc', ?_⟩
  rw [LinearMap.comp_apply, hFc.comp_apply hFc'.isFilteredMap (hgl ▸ hl) (hgl ▸ hg')
    (hgl ▸ (hg'' g'').2 rfl), hFg, hFg']
  have h4 : (μ' : ℤ) * μ' = 1 := Int.units_coe_mul_self μ'
  linear_combination c * c' * μ * μ'' * h4

/-- **Two ways with the same ends** have the same entry. -/
theorem HasEntry.eq (hP : P.HasWays C h lab a) (hp : p ∈ C) (hp' : p' ∈ C) (hl : A l ≤ a)
    (h1 : P.HasEntry C h lab l σ p p' c) (h2 : P.HasEntry C h lab l σ p p' c')
    (h3 : P.HasOnly lab l σ p) (h4 : P.HasOnly lab l σ p') : c = c' := by
  obtain ⟨N, hN⟩ := hP.exists_isFine
  obtain ⟨q, hq, h3⟩ := h3
  obtain ⟨q', hq', h4⟩ := h4
  obtain ⟨k, h1, h2, h3, h4, h5, h6⟩ := ((h1 N hq hq').and ((h2 N hq hq').and (h3.and (h4.and
    ((hP.eventually_isClusterMap hp hq).and (hP.eventually_isClusterMap hp' hq')))))).exists
  obtain ⟨X, g, μ, hX, hg, hμ⟩ := h3
  obtain ⟨X', g', μ', hX', hg', hμ'⟩ := h4
  obtain ⟨F, hF, -, hFg⟩ := h1 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  obtain ⟨F', hF', -, hFg'⟩ := h2 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  have hgl : X.label g = l := (hg g).2 rfl
  have h7 := (hN.areFilteredHomotopic hF hF').apply_eq (h5 X hX) (h6 X' hX') (g := g) (g' := g')
    (hgl ▸ hl) (fun i hi => (hg i).1 (hi.trans hgl)) (hgl ▸ hg')
  rw [hFg, hFg'] at h7
  have h8 : ((μ : ℤ) * μ') * (μ * μ') = 1 := by
    rw [mul_mul_mul_comm, Int.units_coe_mul_self, Int.units_coe_mul_self, one_mul]
  linear_combination (μ * μ' : ℤ) * h7 + (c' - c) * h8

variable {τ : W → V} (hτ : ContDiff ℝ ∞ τ) {C' : Set W} (hC' : IsCompact C') (hC : MapsTo τ C' C)
include hC' hC

/-- **The side of a square** has an entry, and so does the square. -/
theorem HasEntry.of_comp {u u' : W} (hc : (P.comp hτ).HasEntry C' h lab l σ u u' c) :
    P.HasEntry C h lab l σ (τ u) (τ u') c := by
  intro N q q' hq hq'
  obtain ⟨N', hN'⟩ := N.exists_comp h lab a hτ hC' hC
  filter_upwards [hc N' hq hq'] with k hk X X' g g' μ μ' h1 h2 h3 h4 h5 h6
  obtain ⟨F, hF, hFc, hFg⟩ := hk X X' g g' μ μ' h1 h2 h3 h4 h5 h6
  exact ⟨F, hN' hF, hFc, hFg⟩

/-- **The square** has an entry, and so does its side. -/
theorem HasEntry.comp (hP : P.HasWays C h lab a) (hB : (P.comp hτ).HasWays C' h lab a) {u u' : W}
    (hu : u ∈ C') (hu' : u' ∈ C') (hl : A l ≤ a) (hc : P.HasEntry C h lab l σ (τ u) (τ u') c) :
    (P.comp hτ).HasEntry C' h lab l σ u u' c := by
  intro N q q' hq hq'
  obtain ⟨N₀, hN₀⟩ := hP.exists_isFine
  obtain ⟨N', hN'⟩ := N₀.exists_comp h lab a hτ hC' hC
  filter_upwards [hc N₀ hq hq', hB.exists_isNormalWay (N.inf N') hu hu' hq hq',
    hP.eventually_isClusterMap (hC hu) hq, hP.eventually_isClusterMap (hC hu') hq']
    with k h1 h2 h3 h4 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  obtain ⟨F₀, hF₀, -, hF₀g⟩ := h1 X X' g g' μ μ' hX hX' hg hg' hμ hμ'
  obtain ⟨F, hF, hFe⟩ := h2 X X' hX hX'
  obtain ⟨F', hF'⟩ := hFe.exists_inverse
  refine ⟨F, hF.left, hF'.isClusterMap, ?_⟩
  have hgl : X.label g = l := (hg g).2 rfl
  rw [← hF₀g]
  exact (hN₀.areFilteredHomotopic (hN' hF.right) hF₀).apply_eq (h3 X hX) (h4 X' hX') (g := g)
    (g' := g') (hgl ▸ hl) (fun i hi => (hg i).1 (hi.trans hgl)) (hgl ▸ hg')

end DataPath

end FurtherProofs.MonopoleKnot
