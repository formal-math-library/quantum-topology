/-
Differentials that are sums over curves, with the signs of the curves and of their ends.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FunctionalMaps
import Canon.Lemmas.MonopoleFloer.Lines.NormalTurns
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Signed sums over curves

Let a one-form lead to several others.  For data near the last one a coefficient of the differential
is a sum over curves, which begin near other one-forms.  Normal maps compare these beginnings with
the data near one given one-form, and so the signs of the curves are seen there.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.HasCurveSum`: signed sums over curves.
* `FurtherProofs.MonopoleKnot.SliceDatum.HasSigns`: the generators with a label have signs.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.HasCurveSum.exists_nets`: **the differential between single
  generators** is the sum over the curves.
-/

open Filter Finsupp MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Subsequences of perturbations near a one-form. -/
private theorem SliceDatum.TendsTo.comp {D : SliceDatum}
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {v : D.Slice → Fin 3 → ℝ}
    (h : D.TendsTo q v) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : D.TendsTo (q ∘ φ) v := by
  obtain ⟨⟨E, _, _, _, Q, e, he, h⟩, h'⟩ := h
  exact ⟨⟨E, _, _, inferInstance, Q, e ∘ φ, he.comp hφ, fun n => h (φ n)⟩, fun n => h' (φ n)⟩

end FurtherProofs.MonopoleKnot

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ} (Q : DataPath Y) (r h : ℝ)

/-- For some late data near the one-form `v'` the coefficient of the differential from the label `l`
to the only generator with the label `l'` is a sum over curves `u`.  They begin near the one-forms
`b u`, at data with the free property `Ψ`, and have the signs `s u`, beside those of their ends. -/
def HasCurveSum (v₀ v' : Y → Fin 3 → ℝ) {U : Type} (b : U → Y → Fin 3 → ℝ) (l l' : Λ)
    (σ : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a) (s : U → ℤ) : Prop :=
  let D := Q.datum r
  ∃ N : Q.Nets r, ∀ {q₀ q}, D.TendsTo q₀ v₀ → D.TendsTo q v' →
    ∀ {Ψ : U → ℕ → D.LabelledDatum lab a → Prop},
      (∀ u (φ : ℕ → ℕ), StrictMono φ → ∀ X : ℕ → D.LabelledDatum lab a,
        D.TendsTo (fun k => (X k).perturbation) (b u) → ∀ᶠ k in atTop, Ψ u (φ k) (X k)) →
      ∀ᶠ k in atTop, ∃ (X : D.LabelledDatum lab a) (t : _) (_ : Fintype U) (ε : U → ℤˣ)
        (ζ : U → (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ), X.perturbation = q k ∧
        (∀ i, X.label i = l' ↔ i = t) ∧ X.degree t = 0 ∧
        IsFunctionalSum A X.label X.degree X.counted.differential l t ε ζ ∧
          ∀ u, ∃ X' F g, Ψ u k X' ∧ Q.IsNormalMap r h v₀ (b u) v' N (q₀ k) X' X F ∧
            (∀ i, X'.label i = l ↔ i = g) ∧ ∀ μ μ', σ (b u) X' g μ → σ v' X t μ' →
              ε u * ζ u (F (single g 1)) = s u * (μ * μ')

variable {Q r h}

/-- The generators with the label `l` of late data near the one-form `v` have signs. -/
def _root_.FurtherProofs.MonopoleKnot.SliceDatum.HasSigns (D : SliceDatum)
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} (v : D.Slice → Fin 3 → ℝ) (l : Λ)
    (σ : GeneratorSigns D lab a) : Prop :=
  ∀ {q}, D.TendsTo q v → ∀ᶠ k in atTop, ∀ X : D.LabelledDatum lab a, X.perturbation = q k →
    ∀ g, X.label g = l → ∃ μ : ℤˣ, σ X g μ

/-- **Fewer signs.** -/
theorem HasCurveSum.mono {v₀ v' : Y → Fin 3 → ℝ} {U : Type} {b : U → Y → Fin 3 → ℝ} {l l' : Λ}
    {σ σ' : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a} {s : U → ℤ}
    (hs : Q.HasCurveSum r h v₀ v' b l l' σ s) (hσ : ∀ v X g μ, σ' v X g μ → σ v X g μ) :
    Q.HasCurveSum r h v₀ v' b l l' σ' s := by
  obtain ⟨N, hN⟩ := hs
  refine ⟨N, fun hq₀ hq _ hΨ => (hN hq₀ hq hΨ).mono
    fun k ⟨X, t, i, ε, ζ, h1, h2, h3, h4, h5⟩ => ⟨X, t, i, ε, ζ, h1, h2, h3, h4, fun u => ?_⟩⟩
  obtain ⟨X', F, g, j1, j2, j3, j4⟩ := h5 u
  exact ⟨X', F, g, j1, j2, j3, fun μ μ' hμ hμ' => j4 μ μ' (hσ _ _ _ _ hμ) (hσ _ _ _ _ hμ')⟩

/-- **Finitely many nets** have a common refinement. -/
theorem exists_nets_forall {I : Type*} [Finite I] (N : I → Q.Nets r) : ∃ N' : Q.Nets r,
    ∀ (i : I) {v v' t t'} {X X' : (Q.datum r).LabelledDatum lab a} {F},
      Q.IsNormalAlong r v v' N' h t t' X X' F → Q.IsNormalAlong r v v' (N i) h t t' X X' F := by
  have h1 {w : ℝ → Y → Fin 3 → ℝ} (hw : Q.AreForms r w) : ∃ N' : hw.toPath.Net (Icc 0 1),
      ∀ i, N'.size ≤ (N i hw).size ∧ ∀ p, N'.good p ⊆ (N i hw).good p := by
    obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 fun i =>
      (eventually_le_nhds (N i hw).size_pos).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨⟨d, hd0, fun p => ⋂ i, (N i hw).good p, fun hp q hq => by
      simpa only [mem_iInter] using eventually_all.2 fun i => (N i hw).eventually_mem hp hq⟩,
      fun i => ⟨hd i, fun p => iInter_subset _ i⟩⟩
  choose N' hN' using @h1
  exact ⟨N', fun i v v' t t' X X' F ⟨hF, hw, h⟩ => ⟨hF, hw, h.mono (hN' hw i).1 fun p _ =>
    (hN' hw i).2 p⟩⟩

/-- One normal map after the other. -/
theorem IsNormalAlong.comp {v v' : Y → Fin 3 → ℝ} {N : Q.Nets r} {t t' t'' : ℝ}
    {X X' X'' : (Q.datum r).LabelledDatum lab a} {F F'}
    (hF : Q.IsNormalAlong r v v' N h t t' X X' F)
    (hF' : Q.IsNormalAlong r v v' N h t' t'' X' X'' F') :
    Q.IsNormalAlong r v v' N h t t'' X X'' (F' ∘ₗ F) :=
  ⟨hF'.1.comp hF.1, hF.2.choose, hF.2.choose_spec.comp hF'.2.choose_spec⟩

/-- **Normal maps along a segment**, there and back. -/
theorem HasSegment.eventually_exists_isNormalAlong {v₀ v : Y → Fin 3 → ℝ}
    (hv : Q.HasSegment r h v₀ v lab a) (N : Q.Nets r) {q₀ q} (hq₀ : (Q.datum r).TendsTo q₀ v₀)
    (hq : (Q.datum r).TendsTo q v) : ∀ᶠ k in atTop, ∀ X₀ X : (Q.datum r).LabelledDatum lab a,
      X₀.perturbation = q₀ k → X.perturbation = q k →
        IsClusterMap A a X.label X.degree X.label X.degree (-1) X.counted.differential ∧
        (∃ K, Q.IsNormalAlong r v₀ v N h 1 0 X X₀ K) ∧
        ∃ P, Q.IsNormalAlong r v₀ v N h 0 1 X₀ X P := by
  obtain ⟨hw, hv⟩ := hv
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have t0 : hw.toPath.TendsTo 0 q₀ := AreForms.tendsTo hq₀ (by simp)
  have t1 : hw.toPath.TendsTo 1 q := AreForms.tendsTo hq (by simp)
  filter_upwards [hv.eventually_isClusterMap i1 t1, hv.exists_isNormalWay (N hw) i1 i0 t1 t0,
    hv.exists_isNormalWay (N hw) i0 i1 t0 t1] with k k1 k2 k3 X₀ X hX₀ hX
  obtain ⟨K, hK, hKe⟩ := k2 (X.on hw 1) (X₀.on hw 0) hX hX₀
  obtain ⟨P, hP, hPe⟩ := k3 (X₀.on hw 0) (X.on hw 1) hX₀ hX
  exact ⟨k1 (X.on hw 1) hX, ⟨K, hKe, hw, hK⟩, P, hPe, hw, hP⟩

/-- **The differential between single generators** of data near the one-forms `v` and `v'` is a
signed sum over curves.  Normal maps from `v` to the beginning of the curve `u` have the entry
`c u`. -/
theorem HasCurveSum.exists_nets {v₀ v v' : Y → Fin 3 → ℝ} {U : Type} [Finite U]
    {b : U → Y → Fin 3 → ℝ} {l l' : Λ} {σ : (Y → Fin 3 → ℝ) → GeneratorSigns (Q.datum r) lab a}
    {s : U → ℤ} (hs : Q.HasCurveSum r h v₀ v' b l l' σ s) (hl : A l ≤ a) {c : U → ℤ}
    (hc : ∀ u, Q.HasTurn r h v₀ v (b u) l σ (c u)) (hv : Q.HasSegment r h v₀ v lab a)
    (hv' : Q.HasSegment r h v₀ v' lab a) (hb : ∀ u, Q.HasSegment r h v₀ (b u) lab a)
    (hσ : ∀ u, (Q.datum r).HasSigns (b u) l (σ (b u))) (hσ' : (Q.datum r).HasSigns v' l' (σ v'))
    (hsame : Q.HasTurn r h v₀ v' v' l' σ 1) :
    let D := Q.datum r
    ∃ N : Q.Nets r, ∀ {q₀ q q'}, D.TendsTo q₀ v₀ → D.TendsTo q v → D.TendsTo q' v' →
      ∀ᶠ k in atTop, ∀ (X₀ X X' : D.LabelledDatum lab a) {K P} (g g') (μ μ' : ℤˣ),
        X₀.perturbation = q₀ k → X.perturbation = q k → X'.perturbation = q' k →
        Q.IsNormalAlong r v₀ v N h 1 0 X X₀ K → Q.IsNormalAlong r v₀ v' N h 0 1 X₀ X' P →
        (∀ i, X.label i = l ↔ i = g) → X.degree g = 0 → (∀ i, X'.label i = l' ↔ i = g') →
        X'.degree g' = 0 → σ v X g μ → σ v' X' g' μ' →
          P (X₀.counted.differential (K (single g 1))) g' = (∑ᶠ u, s u * c u) * (μ * μ') := by
  intro D
  obtain ⟨N₁, hs⟩ := hs
  choose N₂ hc using hc
  obtain ⟨N₂', hN₂⟩ := exists_nets_forall (lab := lab) (a := a) (h := h) N₂
  obtain ⟨N₃, hN₃⟩ := Q.exists_nets r h lab a
  obtain ⟨N₄, hsame⟩ := hsame
  let N : Q.Nets r := fun hw => (((N₁ hw).inf (N₂' hw)).inf (N₃ hw)).inf (N₄ hw)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 (v : Y → Fin 3 → ℝ) : v₀ + (0 : ℝ) • (v - v₀) = v₀ := by rw [zero_smul, add_zero]
  have e1 (v : Y → Fin 3 → ℝ) : v₀ + (1 : ℝ) • (v - v₀) = v := by rw [one_smul, add_sub_cancel]
  obtain ⟨hw, hv⟩ := hv
  obtain ⟨hw', hv'⟩ := hv'
  refine ⟨N, fun {q₀ q q'} hq₀ hq hqv' => ?_⟩
  have t0 : hw'.toPath.TendsTo 0 q₀ := AreForms.tendsTo hq₀ (e0 v')
  have t1 : hw'.toPath.TendsTo 1 q' := AreForms.tendsTo hqv' (e1 v')
  let Ψ (u : U) (k : ℕ) (X₁ : D.LabelledDatum lab a) : Prop := ∀ X₀ : D.LabelledDatum lab a,
    X₀.perturbation = q₀ k → ∃ K₁ P₁, Q.IsNormalAlong r v₀ (b u) N h 1 0 X₁ X₀ K₁ ∧
      X₀.IsEquiv X₁ P₁ ∧ AreFilteredHomotopic A a X₀.label X₀.label X₀.counted.differential
        X₀.counted.differential .id (K₁ ∘ₗ P₁) ∧ ∀ g₁, (∀ i, X₁.label i = l ↔ i = g₁) →
          ∃ μ₁ : ℤˣ, σ (b u) X₁ g₁ μ₁ ∧ ∀ (X : D.LabelledDatum lab a) {K} (g) (μ : ℤ),
            X.perturbation = q k → Q.IsNormalAlong r v₀ v N h 1 0 X X₀ K →
            (∀ i, X.label i = l ↔ i = g) → σ v X g μ → P₁ (K (single g 1)) g₁ = c u * (μ * μ₁)
  have hΨ (u) (φ : ℕ → ℕ) (hφ : StrictMono φ) (X₁ : ℕ → D.LabelledDatum lab a)
      (hX₁ : D.TendsTo (fun k => (X₁ k).perturbation) (b u)) : ∀ᶠ k in atTop, Ψ u (φ k) (X₁ k) := by
    obtain ⟨hs2, s2⟩ := hb u
    have t0 : hs2.toPath.TendsTo 0 (q₀ ∘ φ) :=
      AreForms.tendsTo (hq₀.comp hφ.tendsto_atTop) (e0 (b u))
    have t1 : hs2.toPath.TendsTo 1 fun k => (X₁ k).perturbation := AreForms.tendsTo hX₁ (e1 (b u))
    filter_upwards [hc u (hq₀.comp hφ.tendsto_atTop) (hq.comp hφ.tendsto_atTop) hX₁,
      s2.exists_isNormalWay (N hs2) i1 i0 t1 t0, s2.exists_isNormalWay (N hs2) i0 i1 t0 t1,
      (N₃ hs2).eventually_mem i0 t0, hσ u hX₁] with k k1 k2 k3 k4 k5 X₀ hX₀
    obtain ⟨K₁, hK₁, hKe⟩ := k2 ((X₁ k).on _ 1) (X₀.on _ 0) rfl hX₀
    obtain ⟨P₁, hP₁, hPe⟩ := k3 (X₀.on _ 0) ((X₁ k).on _ 1) hX₀ rfl
    refine ⟨K₁, P₁, ⟨hKe, hs2, hK₁⟩, hPe, (hN₃ hs2 s2).areFilteredHomotopic (X := X₀.on hs2 0)
      (X' := X₀.on hs2 0) (.refl i0 (hX₀ ▸ k4)) (hP₁.left.right.comp hK₁.left.right),
        fun g₁ hg₁ => ?_⟩
    obtain ⟨μ₁, hμ₁⟩ := k5 (X₁ k) rfl g₁ ((hg₁ g₁).2 rfl)
    exact ⟨μ₁, hμ₁, fun X K g μ hX hK hg hμ => k1 X₀ X (X₁ k) g g₁ μ μ₁ hX₀ hX rfl
      (hN₂ u ⟨hK.1, hK.2.choose, hK.2.choose_spec.left.left.right⟩)
        (hN₂ u ⟨hPe, hs2, hP₁.left.left.right⟩) hg hg₁ hμ hμ₁⟩
  filter_upwards [hs hq₀ hqv' hΨ, hv.eventually_isClusterMap i1 (AreForms.tendsTo hq (e1 v)),
    hv'.eventually_isClusterMap i1 t1, hv'.exists_isNormalWay (N hw') i0 i1 t0 t1,
    hv'.exists_isNormalWay (N hw') i1 i0 t1 t0, hsame hq₀ hqv' hqv', hσ' hqv']
    with k k1 k2 k3 k4 k5 k6 k7
  intro X₀ X X' K P g g' μ μ' hX₀ hX hX' hK hP hg hg0 hg' hg0' hμ hμ'
  obtain ⟨Z, t, _, ε, ζ, hZ, ht, ht0, h1, h2⟩ := k1
  obtain ⟨H, hH, hHe⟩ := k4 (X₀.on _ 0) (Z.on _ 1) hX₀ hZ
  obtain ⟨K', hK', hKe'⟩ := k5 (X'.on _ 1) (X₀.on _ 0) hX' hX₀
  obtain ⟨μt, hμt⟩ := k7 Z hZ t ((ht t).2 rfl)
  have hKn : Q.IsNormalAlong r v₀ v' N h 1 0 X' X₀ K' := ⟨hKe', hw', hK'⟩
  have hHn : Q.IsNormalAlong r v₀ v' N h 0 1 X₀ Z H := ⟨hHe, hw', hH⟩
  have hPn := (hP.comp hKn).comp hHn
  obtain ⟨K₁, hK₁⟩ := hK.1.exists_inverse
  obtain ⟨P₁, hP₁⟩ := hP.1.exists_inverse
  obtain ⟨P₂, hP₂⟩ := hPn.1.exists_inverse
  obtain ⟨K₂, hK₂⟩ := hKe'.exists_inverse
  obtain ⟨H₂, hH₂⟩ := hHe.exists_inverse
  have hgl : X.label g = l := (hg g).2 rfl
  -- the values of the functionals
  have h3 (u) : ε u * ζ u (H (K' (P (K (single g 1))))) = s u * c u * (μ * μt) := by
    by_contra hG
    obtain ⟨X₁, F, g₁, h3, hF, hg₁, hFg⟩ := h2 u
    obtain ⟨K₃, P₃, hK₃, hP₃, h4, h5⟩ := h3 X₀ hX₀
    obtain ⟨μ₁, hμ₁, h6⟩ := h5 g₁ hg₁
    obtain ⟨P₄, hP₄⟩ := hP₃.exists_inverse
    obtain ⟨F₁, hF₁⟩ := hF.1.exists_inverse
    have j1 : ζ u (H (K' (P (K (single g 1))))) = P₃ (K (single g 1)) g₁ * ζ u (F (single g₁ 1)) :=
      h1.apply_apply_eq_mul (k3 (Z.on hw' 1) hZ) (k2 (X.on hw 1) hX) hK₁ hP₂ hP₄ hF₁ h4
        (hF.2 hX₀ ⟨hK₃.1, hK₃.2.choose, hK₃.2.choose_spec.left.left.left⟩
          ⟨hPn.1, hPn.2.choose, hPn.2.choose_spec.left.left.left⟩) hl hgl
            (fun i hi => (hg i).1 hi) (fun i hi => (hg₁ i).1 hi) u
    have j2 := h6 X g μ hX hK hg hμ
    have j3 := hFg μ₁ μt hμ₁ hμt
    have j4 : (μ₁ : ℤ) * μ₁ = 1 := Int.units_coe_mul_self μ₁
    refine hG ?_
    rw [j1, j2]
    linear_combination c u * (μ * μ₁) * j3 + s u * c u * μ * μt * j4
  -- the data near `v'`
  have h4 : H (K' (single g' 1)) t = 1 * (μ' * μt) := k6 X₀ X' Z g' t μ' μt hX₀ hX' hZ
    ⟨hKe', hw', hK'.right⟩ ⟨hHe, hw', hH.right⟩ hg' ht hμ' hμt
  have h5 : X'.counted.differential (P (K (single g 1))) g' * H (K' (single g' 1)) t =
      ∑ u, ε u * ζ u (H (K' (P (K (single g 1))))) :=
    h1.apply_mul_apply_eq_sum (k3 (Z.on hw' 1) hZ) (k2 (X.on hw 1) hX) (hK₁.trans hP₁)
      (hK₂.trans hH₂) hl ⟨hgl, hg0, fun i hi => (hg i).1 hi⟩
      ⟨(hg' g').2 rfl, hg0', fun i hi => (hg' i).1 hi⟩ ⟨(ht t).2 rfl, ht0, fun i hi => (ht i).1 hi⟩
  have h6 : P (X₀.counted.differential (K (single g 1))) =
      X'.counted.differential (P (K (single g 1))) :=
    hK₁.isClusterMap.isFilteredMap.congr (X := P ∘ₗ X₀.counted.differential)
      (Y := X'.counted.differential ∘ₗ P) hP₁.comp_differential (hgl ▸ hl)
  rw [Finset.sum_congr rfl fun u _ => h3 u, h4, ← Finset.sum_mul] at h5
  rw [h6, finsum_eq_sum_of_fintype]
  have j1 : (μ' : ℤ) * μ' = 1 := Int.units_coe_mul_self μ'
  have j2 : (μt : ℤ) * μt = 1 := Int.units_coe_mul_self μt
  linear_combination (μ' * μt : ℤ) * h5 - X'.counted.differential (P (K (single g 1))) g' *
    (μt * μt * j1 + j2) + (∑ u, s u * c u) * μ * μ' * j2

end FurtherProofs.MonopoleKnot.DataPath
