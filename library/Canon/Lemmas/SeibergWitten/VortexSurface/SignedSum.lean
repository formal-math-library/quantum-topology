/-
The differential as a sum over curves, with signs.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NormalMaps
import Canon.Lemmas.SeibergWitten.VortexSurface.GeneratorEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LineSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalRegions
import Canon.Lemmas.SeibergWitten.VortexSurface.SumOverCurves

/-!
# The signs of the sum over curves

For late data the differential is a sum over curves, with signs. Here these signs are given: up to
one universal sign, the sign of a curve is the product of the signs of the generators at its ends,
of the sign of the linearised equations at its line, and of the direction of its clock.

The signs belong to maps that count monopoles on the moving cylinders of the lines: each of them is
known up to boundaries, and up to the complex sign of the cylinder.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_sign_isFunctionalSum`
-/

open Filter Finsupp Function MeasureTheory MonopoleFloer Set
open FurtherProofs.AdmissibleFloer SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot SpincBundle

/-- A functional that does not see the generators of a chain vanishes there. -/
private theorem functional_eq_zero {G : Type*} {ζ : (G →₀ ℤ) →ₗ[ℤ] ℤ} {u : G →₀ ℤ}
    (h : ∀ g, u g ≠ 0 → ζ (single g 1) = 0) : ζ u = 0 := by
  rw [← sum_single u, map_finsuppSum]
  refine Finset.sum_eq_zero fun g hg => ?_
  beta_reduce
  rw [← smul_single_one, map_smul, h g (mem_support_iff.1 hg), smul_zero]

namespace DataPath

section Region

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}

variable {L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q}
  {X : ℕ → (P.datum s).LabelledDatum lab a}

/-- **The image of the early generator** under a normal map, for a functional that sees the cycle of
the line. -/
private theorem CurveEquations.IsSeen.clockEntries_eq {S : CurveEquations L X} {β : ℝ} {n : ℕ}
    {t : (X n).toChange.datum.CriticalClass}
    {ζ : ((X n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ} (hS : S.IsSeen β n t ζ) {η₀ : ℤˣ}
    {F : ((S.early n).toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ]
      ((X n).toChange.datum.CriticalClass →₀ ℤ)}
    (hF : let V := curveEnds L (S.early n) (X n)
      let B (v : ℝ × Y → PairSpace) := fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2 - β
      ∀ hV : V.IsRegion (S.family n) B, ∃ w : (X n).toChange.datum.CriticalClass →₀ ℤ,
        (∀ g, w g ≠ 0 → (X n).label g = (l 0).label) ∧ ∀ g, (X n).label g = (l 0).label →
          mapOfMatrix (V.clockEntries hV.isRegularOver.hasRegularEnds.toIsCylindrical (fun _ => ())
            B) (single (S.generator n) 1) g =
              η₀ * F (single (S.generator n) 1) g + (X n).counted.differential w g)
    (h0 : ∀ g, (X n).label g ≠ (l 0).label → ζ (single g 1) = 0)
    (h1 : ∀ g, (X n).label g = (l 0).label → ζ ((X n).counted.differential (single g 1)) = 0) :
    let V := curveEnds L (S.early n) (X n)
    let T (v : ℝ × Y → PairSpace) :=
      (P.datum s).curvatureMeans ρ η (((curvePath L).datum 0).pathEquiv.symm v).2
    V.clockEntries (S.isRegularOver n).hasRegularEnds.toIsCylindrical
      (fun v => T v k - (P.datum s).curvatureMeans ρ η L.path k)
      (fun v => jointRegion (∑ j ∈ J, (T v j - c q 0 j) ^ 2 - r)
        (fluxRegion L (((curvePath L).datum 0).pathEquiv.symm v).2)) (S.generator n) t =
          Continuation.lateClockSign * (η₀ * ζ (F (single (S.generator n) 1))) := by
  intro V T
  obtain ⟨hV, z, hz, hz', hN⟩ := hS
  obtain ⟨w, hw, hwz⟩ := hF hV
  refine hN.trans (congrArg ((Continuation.lateClockSign : ℤ) * ·) ?_)
  let d : (X n).toChange.datum.CriticalClass →₀ ℤ := (X n).counted.differential w
  have h2 : ζ d = 0 :=
    functional_eq_zero (ζ := ζ ∘ₗ (X n).counted.differential) fun g hg => h1 g (hw g hg)
  have h3 : ζ (z - ((η₀ : ℤ) • F (single (S.generator n) 1) + d)) = 0 :=
    functional_eq_zero fun g hg => h0 g fun h4 => hg <|
      sub_eq_zero.2 ((hz' g h4).2.trans (hwz g h4))
  rwa [map_sub, map_add, h2, add_zero, map_smul, smul_eq_mul, sub_eq_zero] at h3

end Region

/-- **The differential is a sum over curves, with signs.**  There is one universal sign `χ`. -/
theorem exists_sign_isFunctionalSum : ∃ χ : ℤˣ, ∀ {κ Q : Type} [Fintype Q] {δ : κ → κ}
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
        {s₀ s₁ : Q → (P.datum s).Limit} {n₀ : Q → ℤ},
      (P.datum s).IsLimitLine ς → SliceDatum.IsPathSign ς σ →
      (∀ q, (P.datum s).IsLimitAt
        (exactForm (P.datum s).isLocalFrameOn ((L q).primitive (-(L q).time))) (L q).left (s₀ q) ∧
        (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn ξ₁) (L q).right (s₁ q) ∧
        (P.datum s).HasClockSign ς (fun _ : Fin 1 => (ρ (k q)).1) (fun _ => η (k q)) (s₀ q) (s₁ q)
          (L q).path (n₀ q)) →
      ∃ r₁ > 0, ∀ {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
        (∀ n, IsAdmissiblePerturbation (P.datum s).isLocalFrameOn (P.datum s).field (p n)) →
        (P.datum s).TendsToForm p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) →
        ∀ {IsNormal : Q → ℕ → ∀ X X' : (P.datum s).LabelledDatum lab a,
          ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) →
            Prop},
        (∀ q, HasNormalRegion (L q) hp (IsNormal q)) →
        ∀ᶠ n in atTop, ∀ X : (P.datum s).LabelledDatum lab a,
          X.toChange = (P.datum s).lowChange (hp n) α →
          ∀ t, X.label t = (l 1).label → X.degree t = 0 → (∀ g, X.label g = (l 1).label → g = t) →
            ∃ (ε : Q → ℤˣ) (ζ : Q → (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ),
              IsFunctionalSum A X.label X.degree X.counted.differential (l 0).label t ε ζ ∧
              ∀ q, ∃ X' F g, IsNormal q n X' X F ∧ X'.label g = (l 0).label ∧ X'.degree g = 0 ∧
                (∀ g', X'.label g' = (l 0).label → g' = g) ∧
                ∀ μ μ', X'.HasSign ς σ r₁
                    (exactForm (P.datum s).isLocalFrameOn ((L q).primitive (-(L q).time))) g μ →
                  X.HasSign ς σ r₁ (exactForm (P.datum s).isLocalFrameOn ξ₁) t μ' →
                  ε q * ζ q (F (single g 1)) =
                    χ * (μ * μ') * ((if 0 < c q 0 (δ (k q)) then -1 else 1) * n₀ q) := by
  let b := basisSign (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hb : b * b = 1 := basisSign_mul_self _
  refine ⟨Continuation.lateClockSign * .mkOfMulEqOne b b hb, ?_⟩
  intro κ Q _ δ x c k hx hc hcx hci hcn hk
  obtain ⟨K₀, r₀, hr₀, h1⟩ := exists_forall_isFunctionalSum_of_isSeen hx hc hcx hci hcn hk
  refine ⟨K₀, r₀, hr₀, fun K r hK => (h1 K r hK).imp fun V hV => ⟨hV.1, fun {Y} _ _ _ _ _ _ P hP =>
    (hV.2 P hP).imp fun C hC => ⟨hC.1, ?_⟩⟩⟩
  intro s Λ A lab l ρ η h a ε R E₀ E v α v' ξ₁ hS hl hA hd ha ha' hη hh hε hR hE₀ hE hα hend L
    ς σ s₀ s₁ n₀ hς hσ hn
  obtain ⟨hJ, h2⟩ := hC.2 hS hl hA hd ha ha' hη hh hε hR hE₀ hE hα hend L
  choose r₂ hr₂ h3 using fun q => exists_eventually_clockEntries_eq (L q) (fun j => (hη j).2.2) hR
    (hJ q) hς hσ (hn q).1 (hn q).2.1 (hn q).2.2
  obtain ⟨r₁, hr₁, h4⟩ : ∃ r₁ > 0, ∀ q, r₁ ≤ r₂ q :=
    (eventually_mem_nhdsWithin.and (eventually_all.2 fun q =>
      nhdsWithin_le_nhds (Iic_mem_nhds (hr₂ q)))).exists (f := 𝓝[>] 0)
  refine ⟨r₁, hr₁, fun {p} hp _ hpw {IsNormal} hN => ?_⟩
  -- what is asked of the functionals
  refine (h2 hp hpw (Φ := fun q n X t ζ => X.label t = (l 1).label →
    (∀ g, X.label g ≠ (l 0).label → ζ (single g 1) = 0) →
    (∀ g, X.label g = (l 0).label → ζ (X.counted.differential (single g 1)) = 0) →
    ∃ X' F g, IsNormal q n X' X F ∧ X'.label g = (l 0).label ∧ X'.degree g = 0 ∧
      (∀ g', X'.label g' = (l 0).label → g' = g) ∧
      ∀ μ μ', X'.HasSign ς σ r₁
          (exactForm (P.datum s).isLocalFrameOn ((L q).primitive (-(L q).time))) g μ →
        X.HasSign ς σ r₁ (exactForm (P.datum s).isLocalFrameOn ξ₁) t μ' →
        ζ (F (single g 1)) = Continuation.lateClockSign * b * (μ * μ') * n₀ q)
      fun q {φ} hφ {X} S {t β} hX ht hS hβ => ?_).mono fun n h5 X hX t ht ht0 ht1 => ?_
  · filter_upwards [hN q hφ S hX hβ, h3 q S ht] with n h5 h6 ζ hζ ht1 h7 h8
    obtain ⟨F, hF, h5⟩ := h5
    obtain ⟨η₀, hη₀⟩ := Continuation.exists_isComplexSign (W := curveEnds (L q) (S.early n) (X n))
      fun _ => (curvePath (L q)).isSmooth_pairI (L := curveTime (L q))
    refine ⟨S.early n, F, S.generator n, hF, S.label_generator n, hS n, S.eq_generator n,
      fun μ μ' hμ hμ' => ?_⟩
    obtain ⟨_, hs, e, he, hE⟩ :=
      (hμ.mono (h4 q)).exists_hasEndSign hσ (L q).isOnlyPair_left (S.label_generator n)
    obtain ⟨_, hs', e', he', hE'⟩ :=
      (hμ'.mono (h4 q)).exists_hasEndSign hσ (L q).isOnlyPair_right ht1
    obtain rfl := hs.eq (hn q).1
    obtain rfl := hs'.eq (hn q).2.1
    have h9 := hζ.clockEntries_eq (h5 hη₀) h7 h8
    have h10 := h9.symm.trans (h6 hη₀ he he' hE hE')
    have h11 := Int.units_coe_mul_self η₀
    have h12 := Int.units_coe_mul_self Continuation.lateClockSign
    linear_combination (Continuation.lateClockSign * η₀ : ℤ) * h10 -
      ζ (F (single (S.generator n) 1)) * (h11 + (η₀ * η₀ : ℤ) * h12) +
      Continuation.lateClockSign * b * (μ * μ') * n₀ q * h11
  · obtain ⟨ζ, hζ, h6⟩ := h5 X hX t ht ht0 ht1
    refine ⟨_, ζ, hζ, fun q => ?_⟩
    obtain ⟨X', F, g, h7, h8, h9, h10, h11⟩ :=
      (h6 q).2 ht (h6 q).1 fun g hg => hζ.apply_differential hg q
    refine ⟨X', F, g, h7, h8, h9, h10, fun μ μ' hμ hμ' => ?_⟩
    rw [h11 μ μ' hμ hμ']
    split_ifs <;> simp [b]

end DataPath

end FurtherProofs.MonopoleKnot
