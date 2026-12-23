/-
The differential as a signed sum over curves, for all late data.
-/
import Canon.Lemmas.MonopoleFloer.Lines.ClusterDifferential
import Canon.Lemmas.MonopoleFloer.Lines.CurveSums
import Canon.Lemmas.SeibergWitten.VortexSurface.SignedSum

/-!
# Signed sums over curves through normal maps

The solutions near the line of a curve may be counted by a normal map, from data near the beginning
of the line. If this holds for all curves between two labels, then the differential for late data is
a signed sum over these curves, up to one universal sign.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_sign_hasCurveSum`
* `FurtherProofs.MonopoleKnot.DataPath.hasCurveSum_of_isEmpty`: labels without curves.
-/

open Filter Finsupp Function Manifold MeasureTheory MonopoleFloer Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Perturbations that tend to a one-form are tame. -/
private theorem SliceDatum.TendsToForm.isTame {D : SliceDatum}
    {p : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {w : D.Slice → Fin 3 → ℝ}
    (h : D.TendsToForm p w) (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) (n : ℕ) :
    IsTame D.isLocalFrameOn D.field (p n) := by
  obtain ⟨_, _, _, _, Z, e, -, hZ⟩ := h
  rw [show p n = (fun _ => (w, 0)) + Z.map (e n) from funext (hZ n)]
  exact isTame_add D.contMDiff_field D.field_ne_zero hw (Z.isTame (e n))

namespace DataPath

section Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {P : DataPath Y} {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}
  (L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q)

/-- The ends of a line have limits. -/
private theorem exists_isLimitAt_curveLine :
    ∃ s₀ s₁, (P.datum s).IsLimitAt (exactForm (Y := Y) (P.isLocalFrameOn s)
        (L.primitive (-L.time))) L.left s₀ ∧
      (P.datum s).IsLimitAt (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) L.right s₁ := by
  obtain ⟨s₀, h₀⟩ := L.isRigidLine.isNondegenerate_left.exists_isLimitAt
  obtain ⟨s₁, h₁⟩ := L.isRigidLine.isNondegenerate_right.exists_isLimitAt
  rw [L.eq_left (neg_le_neg (le_add_of_nonneg_right (by norm_num)))] at h₀
  rw [L.eq_right (le_add_of_nonneg_right (by norm_num))] at h₁
  exact ⟨s₀, s₁, h₀, h₁⟩

end Line

/-- **The sum without curves**: the coefficient vanishes if the degrees of the two labels do not
differ by one. -/
theorem hasCurveSum_of_isEmpty {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {P : DataPath Y} {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a h : ℝ} {v₀ v' : Y → Fin 3 → ℝ}
    (hlab : IsLabelling (P.datum s).isLocalFrameOn (P.datum s).field lab)
    (hv' : IsTame (P.datum s).isLocalFrameOn (P.datum s).field fun _ => (v', 0)) {l l' : Λ}
    (hl : A l ≤ a) (hl' : A l' ≤ a)
    (hll : ∀ m : Fin 2 → GradedLabel A, (m 0).label = l → (m 1).label = l' →
      (m 0).degree = (m 1).degree + 1 → ∃ i, ∀ x ∈ lab (m i), ¬ IsSmoothField x)
    (hX : ∀ {p} (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
      (P.datum s).TendsTo p v' → ∀ᶠ n in atTop, ∃ (X : (P.datum s).LabelledDatum lab a) (t : _),
        X.toChange = (P.datum s).lowChange (hp n) h ∧ (∀ g, X.label g = l' ↔ g = t) ∧
          X.degree t = 0) {U : Type} [IsEmpty U] (b : U → Y → Fin 3 → ℝ)
    (σ : (Y → Fin 3 → ℝ) → GeneratorSigns (P.datum s) lab a) (k : U → ℤ) :
    P.HasCurveSum s h v₀ v' b l l' σ k := by
  obtain ⟨N, -⟩ := P.exists_nets s h lab a
  have := Fintype.ofIsEmpty (α := U)
  refine ⟨N, fun {q₀ p} _ hp Ψ _ => (hX (hp.1.isTame hv') hp).mono fun n ⟨X, t, hX, ht, ht0⟩ =>
    ⟨X, t, this, isEmptyElim, isEmptyElim, congrArg _ hX, ht, ht0,
      ⟨fun {g} hg hg0 => ?_, fun _ u => isEmptyElim u, fun _ u => isEmptyElim u, isEmptyElim⟩,
        isEmptyElim⟩⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty]
  exact X.differential_apply_eq_zero hlab hl hl' hll hg hg0 ((ht t).2 rfl) ht0

/-- **The differential is a signed sum over curves**, if the solutions near the curves are counted
by normal maps. There is one universal sign `χ`. -/
theorem exists_sign_hasCurveSum : ∃ χ : ℤˣ, ∀ {κ Q : Type} [Fintype Q] {δ : κ → κ}
      {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ} {k : Q → κ}, x 0 ≠ x 1 →
      (∀ q k τ, HasDerivAt (fun τ => c q τ k) (c q τ (δ k)) τ) →
      (∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1))) →
      (Injective fun p : Q × ℝ => c p.1 p.2) → (∀ q τ i, c q τ ≠ x i) →
      (∀ q, c q 0 (δ (k q)) ≠ 0) →
    ∃ (K₀ : Q → Finset κ) (r₀ : Q → ℝ), (∀ q, 0 < r₀ q) ∧ ∀ (K : Q → Finset κ) (r : Q → ℝ),
      (∀ q, K₀ q ⊆ K q ∧ r q ∈ Ioo 0 (r₀ q)) → ∃ V ∈ 𝓤 (κ → ℝ),
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y),
      (∀ t, P.frame t = P.frame 0) → ∃ C > 0, ∀ {s : ℝ} {Λ : Type} {A : Λ → ℝ}
        {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
        {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {h a ε R E₀ E v α v' : ℝ} {ξ₁ : Y → Fin 3 → ℝ},
      (P.datum s).HasShifts lab → (∀ i, ∃ x ∈ lab (l i), IsSmoothField x) →
      A (l 1).label < A (l 0).label → (l 0).degree = (l 1).degree + 1 → A (l 0).label ≤ a →
      (∃ l, a < A l) →
      (∀ j, ρ (δ j) = (ρ j).velocity ∧ η (δ j) = η j ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) →
      0 < h → ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → α < v' →
      (P.datum s).IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁ →
      ∀ (L : ∀ q, (P.datum s).CurveLine lab l ρ η x c V (K q) (r q) R E₀ h a ε E C v α v' ξ₁
        (k q) q)
        {ς : (P.datum s).Limit → (P.datum s).Limit → BorderFunction (P.datum s).spinc.pairs.jets
          (Lp PairSpace 2 (P.datum s).metric.cylinder.volume)} {σ : (P.datum s).LimitPath → ℤ}
        {n₀ : Q → ℤ} {v₀ : Y → Fin 3 → ℝ}, (P.datum s).IsLimitLine ς → SliceDatum.IsPathSign ς σ →
      (∀ q s₀ s₁, (P.datum s).IsLimitAt (exactForm (Y := Y) (P.isLocalFrameOn s)
          ((L q).primitive (-(L q).time))) (L q).left s₀ →
        (P.datum s).IsLimitAt (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) (L q).right s₁ →
        (P.datum s).HasClockSign ς (fun _ : Fin 1 => (ρ (k q)).1) (fun _ => η (k q)) s₀ s₁
          (L q).path (n₀ q)) →
      (∀ {p} (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
        (P.datum s).TendsTo p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) →
          ∀ᶠ n in atTop, ∃ (X : (P.datum s).LabelledDatum lab a) (t : _),
            X.toChange = (P.datum s).lowChange (hp n) α ∧
              (∀ g, X.label g = (l 1).label ↔ g = t) ∧ X.degree t = 0) →
      (∀ q, ∃ N : P.Nets s, ∀ {q₀ p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
        (P.datum s).TendsTo q₀ v₀ →
        (P.datum s).TendsTo p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) →
          HasNormalRegion (L q) hp fun n => P.IsNormalMap s α v₀ (exactForm (Y := Y)
            (P.isLocalFrameOn s) ((L q).primitive (-(L q).time))) (exactForm (Y := Y)
              (P.isLocalFrameOn s) ξ₁) N (q₀ n)) →
      ∃ r₁ > 0, P.HasCurveSum (lab := lab) (a := a) s α v₀
        (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁)
        (fun q => exactForm (Y := Y) (P.isLocalFrameOn s) ((L q).primitive (-(L q).time)))
        (l 0).label (l 1).label (fun v X g μ => X.HasSign ς σ r₁ v g μ) fun q =>
           χ * ((if 0 < c q 0 (δ (k q)) then -1 else 1) * n₀ q) := by
  obtain ⟨χ, H⟩ := exists_sign_isFunctionalSum
  refine ⟨χ, fun {κ Q} _ {δ x c k} h₁ h₂ h₃ h₄ h₅ h₆ => ?_⟩
  obtain ⟨K₀, r₀, hr₀, H⟩ := H h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨K₀, r₀, hr₀, fun K r hK => ?_⟩
  obtain ⟨V, hV, H⟩ := H K r hK
  refine ⟨V, hV, fun {Y} _ _ _ _ _ _ P hP => ?_⟩
  obtain ⟨C, hC, H⟩ := H P hP
  refine ⟨C, hC, ?_⟩
  intro s Λ A lab l ρ η h a ε R E₀ E v α v' ξ₁ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ g₁₁ g₁₂ g₁₃ g₁₄ L ς σ
    n₀ v₀ hς hσ hn hX hN
  choose s₀ s₁ hs₀ hs₁ using fun q => exists_isLimitAt_curveLine (L q)
  obtain ⟨r₁, hr₁, H⟩ := H g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ g₉ g₁₀ g₁₁ g₁₂ g₁₃ g₁₄ L hς hσ fun q =>
    ⟨hs₀ q, hs₁ q, hn q _ _ (hs₀ q) (hs₁ q)⟩
  choose N hN using hN
  obtain ⟨N₀, hN₀⟩ := exists_nets_forall (lab := lab) (a := a) (h := α) N
  refine ⟨r₁, hr₁, N₀, fun {q₀ p} hq₀ hp Ψ hΨ => ?_⟩
  have hpt := hp.1.isTame (g₁₄.exists_isClusterLabelling.choose_spec.isTame 0)
  have hN' (q) : HasNormalRegion (L q) hpt fun n X X' F =>
      Ψ q n X ∧ P.IsNormalMap s α v₀ (exactForm (Y := Y) (P.isLocalFrameOn s) ((L q).primitive
        (-(L q).time))) (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) (N q) (q₀ n) X X' F := by
    intro φ hφ X S β hX hβ
    filter_upwards [hN q hpt hq₀ hp hφ S hX hβ,
      hΨ q φ hφ S.early ⟨S.tendsToForm, fun n => (S.early n).isAdmissible⟩] with n ⟨F, hF, h⟩ hΨ
    exact ⟨F, ⟨hΨ, hF⟩, h⟩
  filter_upwards [hX hpt hp, H hpt hp.2 hp.1 hN']
    with n ⟨X, t, hX, ht, ht0⟩ H
  obtain ⟨ε, ζ, h, H⟩ := H X hX t ((ht t).2 rfl) ht0 fun g => (ht g).1
  refine ⟨X, t, ‹_›, ε, ζ, congrArg _ hX, ht, ht0, h, fun q => ?_⟩
  obtain ⟨X', F, g, ⟨hX', hF⟩, hg, hg0, hg1, H⟩ := H q
  refine ⟨X', F, g, hX', ⟨hF.1, fun hX₀ hK hP => hF.2 hX₀ (hN₀ q hK) (hN₀ q hP)⟩,
    fun g' => ⟨hg1 g', fun h => h ▸ hg⟩, fun μ μ' hμ hμ' => ?_⟩
  rw [H μ μ' hμ hμ']
  ring

end DataPath

end FurtherProofs.MonopoleKnot
