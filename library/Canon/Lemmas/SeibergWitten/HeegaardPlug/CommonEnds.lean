/-
The ends of holomorphic discs with the same limits.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideDiscCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingTurns

/-!
# Discs with the same limits

Holomorphic discs in a plug with the same limits at one end come to rest over the same arcs. So
functions on their wide strips have common limits there.

## Main definitions

* `SeibergWitten.HeegaardPlug.DiscSetting.HasLimits`: the limits of a disc at one end.
* `SeibergWitten.HeegaardPlug.AlignedField.IsDiscEnd`: a wide curve whose disc has given limits.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_restingSheets`: the arcs.
* `SeibergWitten.HeegaardPlug.AlignedField.IsDiscEnd.exists_common_liftEnd`: **common limits.**
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation
open FloerAnalysis.TR HeegaardFloer Manifold MeasureTheory Metric SeibergWitten.DiscSurface
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H H' : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t μ B : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}
  {A : Set M} {s : S}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Fields and values in another normal section. -/
private theorem restingValue_derivMap {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {s₀ s₁ : M → ℍ[ℝ]} {y : M} {w : ℍ[ℝ]} (h : ∀ b, pathDeriv e (fun _ => s₁) 0 y b =
      pathDeriv e (fun _ => s₀) 0 y b * w) (c : ℝ) {v₀ v₁ : ℍ[ℝ]} (hv : v₀ = v₁)
    (Θ : ℂ × ℂ →L[ℝ] ℍ[ℝ]) (b : ℂ) :
    let D (s : M → ℍ[ℝ]) := derivMap e (fun _ => s) (0, y)
    D s₁ (Θ (0, b)) = D s₀ (Θ (0, b)) * w ∧
      restingValue c v₁ (D s₁) Θ b = restingValue c v₀ (D s₀) Θ b * w := by
  subst hv
  intro D
  have h1 : D s₁ = ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip w).comp (D s₀) :=
    ContinuousLinearMap.ext fun b => by simp [D, derivMap_apply, h]
  exact ⟨DFunLike.congr_fun h1 _, by rw [h1, restingValue_mul]⟩

/-- The disc `R` in the setting `D`, with the frame `G`, has limits at its end `ς`: the tuple `z`,
the frame `Λ₀`, the points `Λ` of the lines behind the edges, the unit field `v₀`, and the normal
section `s₀`. -/
structure DiscSetting.HasLimits
    (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t)
    (R : RegularDisc p a b s x y u n) (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (ς : ℤˣ)
    (z : SymmetricProductSpace S g) (Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ))
    (Λ : Fin g ⊕ Fin g → ℝ → ℂ) (v₀ s₀ : M → ℍ[ℝ]) : Prop where
  tuple : ς = 1 ∧ z = y ∨ ς = -1 ∧ z = x
  frame : ConvergesAtEnd (fun q => ((Transverse.chartRep R.chart (complexStructurePath _)
    (CR.rep R.curve)).frameInChart z q).comp (G q)) Λ₀ ς
  line (j : Fin g ⊕ Fin g) (r : ℝ) (hr : r ∈ Ioo (-ℓ) (D.field.delay j)) :
    Tendsto (fun t => D.curve j (((ς : ℤ) : ℝ) * t, r)) atTop (𝓝 (Λ j r))
  continuous : Continuous v₀
  unit : HasEnd D.field.frame v₀ fun t y => imQ (D.v (((ς : ℤ) : ℝ) * t) y)
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀
  normal : HasEnd D.field.frame s₀ fun t => D.σ (((ς : ℤ) : ℝ) * t)

/-- The curve `X` is that of a disc in the plug with the field `N`, and at the end `ς` this disc has
the limits `z`, `Λ₀`, `Λ`, `v₀`, `s₀`. -/
inductive AlignedField.IsDiscEnd (N : AlignedField F A H' P ν ε δ μ B)
    (Γ : Fin g ⊕ Fin g → EdgeAxis w d) (ℓ' : ℝ) (x₁ : Fin g ⊕ Fin g → ℝ)
    (v : (y : M) → TangentSpace (𝓡 3) y) (z : SymmetricProductSpace S g)
    (Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (Λ : Fin g ⊕ Fin g → ℝ → ℂ) (ς : ℤˣ)
    (v₀ s₀ : M → ℍ[ℝ]) (X : WideCurve M g) : Prop
  | intro {H : Handle w d} {K κ ℓ l a₀ a₁ b₁ t : ℝ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {f : Fin g ⊕ Fin g → ℂ → ℂ}
    (isDiscPlan : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    (isOver : D.IsOver N) (eq : D.u = v) (le : 8 * μ ≤ ℓ) (le' : ℓ' ≤ ℓ / 8) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g} {n : ℕ}
    {R : RegularDisc p a b s x y u n} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {K₁ : ℝ}
    {x₀ : Fin g ⊕ Fin g → ℝ} (isWideCurve : D.IsWideCurve R G Γ K₁ ℓ' x₀ x₁ X) (isCurveSetting :
      IsCurveSetting N.isFrame v X.v X.Ω X.σ X.P X.B X.d X.foot X.R) (isCompact : IsCompact X.Z)
    (hasLimits : D.HasLimits R G ς z Λ₀ Λ v₀ s₀)

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
private theorem AlignedField.IsDiscEnd.hasEnd {N : AlignedField F A H' P ν ε δ μ B}
    {Γ : Fin g ⊕ Fin g → EdgeAxis w d} {ℓ' : ℝ} {x₁ : Fin g ⊕ Fin g → ℝ}
    {v : (y : M) → TangentSpace (𝓡 3) y} {z : SymmetricProductSpace S g}
    {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {Λ : Fin g ⊕ Fin g → ℝ → ℂ} {ς : ℤˣ}
    {v₀ s₀ : M → ℍ[ℝ]} {X : WideCurve M g} (h : N.IsDiscEnd Γ ℓ' x₁ v z Λ₀ Λ ς v₀ s₀ X) :
    IsCurveSetting N.isFrame v X.v X.Ω X.σ X.P X.B X.d X.foot X.R ∧
      (Continuous v₀ ∧ HasEnd N.frame v₀ fun t y => imQ (X.v (((ς : ℤ) : ℝ) * t) y)) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀ ∧ HasEnd N.frame s₀ fun t => X.σ (((ς : ℤ) : ℝ) * t) := by
  obtain ⟨-, hD, -, -, -, hX, hXS, -, hL⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
  obtain rfl := eq_of_heq hN
  rw [hX.setting_eq.1, hX.setting_eq.2.1] at hXS ⊢
  exact ⟨hXS, ⟨hL.continuous, hL.unit⟩, hL.contMDiff, hL.normal⟩

/-- The places where the sheets behind an edge have limits. -/
private theorem subset_edgeInterval {r ℓ : ℝ} (hr : 0 < r) (hℓ : 0 < ℓ) (q : Fin g → Bool → ℝ)
    (κ : Fin g × Bool) : (if κ.2 then Icc (1 - ℓ / 2) (q κ.1 true + r / 2)
      else Icc (q κ.1 false - r / 2) (ℓ / 2)) ⊆ edgeInterval r ℓ q κ := by
  rw [edgeInterval]
  split_ifs <;> exact Icc_subset_Ioo (by linarith) (by linarith)

private theorem re_edgeCoord_mem {r ℓ x : ℝ} {x₁ : Fin g ⊕ Fin g → ℝ} {κ : Fin g × Bool}
    (hx : x ∈ edgeInterval r ℓ (edgePlaces x₁) κ) :
    (edgeCoord (zeroSign (edgeHandle κ.1 κ.2)) x).re ∈ Ioo (x₁ (edgeHandle κ.1 κ.2) - r) ℓ := by
  have h1 : (x : ℂ) ∈ sheetPart r ℓ (edgePlaces x₁) κ.1 κ.2 := by
    obtain ⟨i, s⟩ := κ
    cases s <;> simpa [edgeInterval, sheetPart] using hx
  exact mem_sheetPart_edgePlaces.1 h1

section

variable (hT : IsPlugDiagram a b c T) {N : AlignedField F A H' P ν ε δ μ B} (hμ : 0 < μ)
  (hε : ε ∈ Ioo 0 (1 / 2)) (hν : ∀ j, IsSqueeze w δ (P j) (ν j)) {ℓ' : ℝ} (hℓ' : 0 < ℓ')
  {x₁ : Fin g ⊕ Fin g → ℝ} (hx₁ : ∀ j, x₁ j ≤ 0) {z : SymmetricProductSpace S g}
  (hz : (points z).Nodup) (hz₀ : c.symm 0 ∉ points z)
  {Λ₀ : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hΛ₀ : ContinuousOn Λ₀ (Ioo 0 1))
  (hΛ₀' : ∀ x ∈ Ioo (0 : ℝ) 1, Function.Surjective (Λ₀ x))
include hT hμ hε hν hℓ' hx₁ hz hz₀ hΛ₀ hΛ₀'

/-- **The sheets of all discs with the same limits** come to rest over the same arcs. -/
theorem AlignedField.exists_restingSheets (Γ : Fin g ⊕ Fin g → EdgeAxis w d)
    (v : (y : M) → TangentSpace (𝓡 3) y) (Λ : Fin g ⊕ Fin g → ℝ → ℂ) :
    let q := edgePlaces x₁
    let δ' := min ℓ' (μ / (1 - 2 * ε))
    let I : Fin g ⊕ Fin g × Bool → Set ℝ := Sum.elim (fun _ => Ioo 0 1) (edgeInterval (4 * μ) δ' q)
    let J : Fin g ⊕ Fin g × Bool → Set ℝ := Sum.elim (fun _ => Icc (δ' / 4) (1 - δ' / 4)) fun κ =>
      if κ.2 then Icc (1 - δ' / 2) (q κ.1 true + 4 * μ / 2)
      else Icc (q κ.1 false - 4 * μ / 2) (δ' / 2)
    ∃ (E : Fin g ⊕ Fin g × Bool → ℝ → M)
      (l : (M → ℍ[ℝ]) → Fin g ⊕ Fin g × Bool → ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ])
      (l' : (M → ℍ[ℝ]) → (M → ℍ[ℝ]) → Fin g ⊕ Fin g × Bool → ℝ →
        EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]),
      -- the arcs
      (∀ i, ∃ p ∈ points z, ∀ x : ℝ, E (.inl i) x = (F.pagePoint ε x p).2) ∧
      (∀ κ, let j := edgeHandle κ.1 κ.2; E (.inr κ) = N.restingPoint j (Γ j) (Λ j)) ∧
      -- the limits in another normal section
      (∀ κ, ∀ x ∈ I κ, ∀ {s₀ s₁ v₀ v₁ : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₀ →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s₁ → v₀ (E κ x) = v₁ (E κ x) → ∀ {w : ℍ[ℝ]},
        (∀ b, pathDeriv N.frame (fun _ => s₁) 0 (E κ x) b =
          pathDeriv N.frame (fun _ => s₀) 0 (E κ x) b * w) →
        ∀ b, l s₁ κ x b = l s₀ κ x b * w ∧ l' s₁ v₁ κ x b = l' s₀ v₀ κ x b * w) ∧
      -- the sheets
      ∀ {ς : ℤˣ} {v₀ s₀ : M → ℍ[ℝ]} {X : WideCurve M g},
        N.IsDiscEnd Γ ℓ' x₁ v z Λ₀ Λ ς v₀ s₀ X → (∀ κ, InjOn (E κ) (I κ)) ∧
        (∀ κ, ∀ x ∈ J κ, ∃ j b, x ∈ Ioo (q j false - 4 * μ) (q j true + 4 * μ) ∧
          l s₀ κ x (EuclideanSpace.single j b) ≠ 0) ∧
        ∃ T₁ F', AreRestingSheets N.isFrame v (1 - 2 * ε) ((ς : ℤ) : ℝ) T₁
          (fun i => Icc (q i false - 4 * μ / 2) (q i true + 4 * μ / 2)) X.v X.Ω X.σ X.π X.L X.L'
          I J E (l s₀) (l' s₀ v₀) F' := by
  intro q δ' I J
  have hδ' : δ' ∈ Ioc 0 (μ / (1 - 2 * ε)) :=
    ⟨lt_min hℓ' (div_pos hμ (by linarith [hε.2])), min_le_right _ _⟩
  obtain ⟨φ, m, ρ, hφ⟩ := exists_arePointCharts hz
  choose Θ hΘ using fun j => N.exists_edgeEnd hμ hε.2 (hν j) (Γ j) (Λ j)
  let w (i : Fin g) : ℂ := m i + coordinate (φ i) (m i) (ρ i) z
  let Q (i : Fin g) (ζ v : ℂ) : ℝ × M := F.pagePoint ε ζ ((φ i).symm v)
  choose h hh using fun (i : Fin g) (x : ℝ) =>
    surjective_tangentVector (he := N.isFrame) (p := Q i x (w i))
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => Q i ζ (w i)) x (1 : ℂ))
  let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
  let Λ' (σ₀ : M → ℍ[ℝ]) (i : Fin g) (x : ℝ) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ] :=
    (fderiv ℝ (fun v => σ₀ (Q i x v).2) (w i)).comp ((fderiv ℝ (fun v =>
      coordinate (φ i) (m i) (ρ i) ((extChartAt 𝓘(ℝ, Fin g → ℂ) z).symm v))
        (extChartAt 𝓘(ℝ, Fin g → ℂ) z z)).comp ((Λ₀ (discPlace ε μ x).re).comp e))
  let pr (i : Fin g) : EuclideanSpace ℂ (Fin g) →L[ℝ] ℂ := (EuclideanSpace.proj i).restrictScalars ℝ
  let E₁ (κ : Fin g × Bool) : ℝ → M :=
    N.restingPoint (edgeHandle κ.1 κ.2) (Γ (edgeHandle κ.1 κ.2)) (Λ (edgeHandle κ.1 κ.2))
  let D₀ (σ₀ : M → ℍ[ℝ]) (κ : Fin g × Bool) (x : ℝ) := derivMap N.frame (fun _ => σ₀) (0, E₁ κ x)
  refine ⟨Sum.elim (fun i x => (Q i x (w i)).2) E₁, fun σ₀ => Sum.elim (Λ' σ₀) fun κ x =>
    ((D₀ σ₀ κ x).comp ((Θ (edgeHandle κ.1 κ.2) x).comp (.inr ℝ ℂ ℂ))).comp (pr κ.1),
    fun σ₀ v₀ => Sum.elim (fun i x => (ContinuousLinearMap.mul ℝ ℍ[ℝ] (h i x)⁻¹).comp
      ((Λ' σ₀ i x).comp (Complex.I • .id ℝ (EuclideanSpace ℂ (Fin g))))) fun κ x =>
        (restingValue (1 - 2 * ε) (v₀ (E₁ κ x)) (D₀ σ₀ κ x) (Θ (edgeHandle κ.1 κ.2) x)).comp
          (pr κ.1), fun i => ?_, fun κ => rfl, ?_, ?_⟩
  · obtain ⟨t, ht, -⟩ := exists_points_eq_cons_coordinate (hφ.mem_onePoint i) rfl
    exact ⟨_, ht ▸ Multiset.mem_cons_self _ _, fun x => rfl⟩
  · rintro (i | κ) x hx s₀ s₁ v₀ v₁ hs₀ hs₁ hv w' hw' b
    · have h1 := hφ.fderiv_eq_mul (F := F) N.isFrame hz₀ hε i hx hs₀ hs₁ hw'
      exact ⟨h1 _, (congrArg ((h i x)⁻¹ * ·) (h1 _)).trans (mul_assoc _ _ _).symm⟩
    · exact restingValue_derivMap (y := E₁ κ x) hw' (1 - 2 * ε) hv (Θ (edgeHandle κ.1 κ.2) x)
        (pr κ.1 b)
  · rintro ς v₀ s₀ X ⟨hP, hD, rfl, hμℓ, hℓ, hX, hXS, hXZ, hL⟩
    rename_i H K κ ℓ l a₀ a₁ b₁ t u f D p _ s x y n R G K₁ x₀
    obtain ⟨rfl, rfl, rfl, rfl, hN⟩ := hD
    obtain rfl := eq_of_heq hN
    obtain ⟨⟨hv, hσ, hPf, hB, hd, hfoot⟩, -, r, E', π, N₁, N₁', F₁, E₂, k₁, n₁, n₂, S₀, B, m', c',
      hZE, hr, hE', hm, hS, -, -, hA, hj⟩ := hX
    have hς : ((ς : ℤ) : ℝ) = 1 ∨ ((ς : ℤ) : ℝ) = -1 := by
      rcases Int.units_eq_one_or ς with rfl | rfl <;> simp
    have hmem (κ : Fin g × Bool) (x : ℝ) (hx : x ∈ edgeInterval (4 * D.μ) δ' q κ) :
        (edgeCoord (zeroSign (edgeHandle κ.1 κ.2)) x).re ∈
          Ioo (x₁ (edgeHandle κ.1 κ.2) - 8 * D.μ) (D.μ / (1 - 2 * ε)) :=
      ⟨by linarith [(re_edgeCoord_mem hx).1, D.pos], (re_edgeCoord_mem hx).2.trans_le hδ'.2⟩
    have hedge (κ : Fin g × Bool) (x : ℝ) (hx : x ∈ edgeInterval (4 * D.μ) δ' q κ) :=
      hΘ (edgeHandle κ.1 κ.2) hP ⟨rfl, rfl, rfl, rfl, .rfl⟩ hμℓ (hS _) hς (hL.line _) hL.contMDiff
        hL.continuous hL.normal hL.unit (hmem κ x hx)
    obtain ⟨T₀, hT₀⟩ := hXZ.bddAbove_image (f := fun z : ℂ => ((ς : ℤ) : ℝ) * z.im) (by fun_prop)
    have hZT (z : ℂ) (hz : z ∈ X.Z) : ((ς : ℤ) : ℝ) * z.im < T₀ + 1 := by
      linarith [hT₀ (mem_image_of_mem _ hz)]
    rw [hv, hσ, hPf, hB, hd, hfoot] at hA hXS
    obtain ⟨T₁, F', hF⟩ := DiscSetting.exists_areRestingSheets hT R hP hXS hr hE' hm hZE
      hXZ.isClosed hL.tuple hZT hL.frame hΛ₀ hL.contMDiff hL.normal hφ hS hx₁ hℓ hA hj
      ⟨hδ'.1, min_le_left _ _⟩ (fun κ x hx => (hedge κ x hx).1) fun i x hx => (hh i x).symm
    rw [hv, hσ]
    refine ⟨?_, ?_, T₁, F', hF⟩
    · rintro (i | κ)
      · exact hφ.injOn_pagePoint hz₀ hε i
      · exact ((hS _).injOn_restingPoint hP hμℓ (hL.line _)).mono (hmem κ)
    · have hq (i : Fin g) : q i false ≤ 0 ∧ 1 ≤ q i true := by
        simp only [q, edgePlaces, if_true, Bool.false_eq_true, if_false]
        exact ⟨hx₁ _, by linarith [hx₁ (.inl i)]⟩
      have hδ1 : δ' ≤ 1 := by linarith [hP.edge_mem_Ioc.2, min_le_left ℓ' (D.μ / (1 - 2 * ε))]
      have hplace {x : ℝ} (hx : x ∈ Ioo 0 1) : (discPlace ε D.μ x).re ∈ Ioo 0 1 := by
        have h1 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [hε.2, D.pos]
        rw [re_discPlace, ofReal_re, mem_Ioo, lt_div_iff₀ h1, div_lt_iff₀ h1]
        constructor <;> nlinarith [hx.1, hx.2, hε.2, D.pos]
      rintro (i | κ) x hx
      · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1, hδ'.1], by linarith [hx.2, hδ'.1]⟩
        have h1 {x : ℝ} (hx : x ∈ Ioo 0 1) := hF.apply_arc (κ := Sum.inl i) hXS
          (by rcases hς with h | h <;> simp [h]) (by linarith [hε.2]) hL.contMDiff hL.normal
          (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) hx
        obtain ⟨j, b, h2⟩ := hφ.exists_fderiv_ne_zero (e := D.field.frame) hz₀ hε hL.contMDiff
          (fun x hx => (h1 hx).1) hx' (h1 hx').2 (hΛ₀' (discPlace ε D.μ x).re (hplace hx'))
        exact ⟨j, b, ⟨by linarith [(hq j).1, D.pos, hx'.1],
          by linarith [(hq j).2, D.pos, hx'.2]⟩, h2⟩
      · have hx' := subset_edgeInterval (by linarith [D.pos]) hδ'.1 q κ hx
        refine ⟨κ.1, 1, ?_, fun h => ?_⟩
        · have h1 := hq κ.1
          rw [edgeInterval] at hx'
          split_ifs at hx' <;> constructor <;> linarith [hx'.1, hx'.2, D.pos]
        · have h1 := (hedge κ x hx').2.1 1
          have h2 : D₀ s₀ κ x (Θ (edgeHandle κ.1 κ.2) x (0, 1)) = 0 := by
            simpa [pr] using h
          rw [h2] at h1
          norm_num at h1

/-- **Functions on the strips of two discs with the same limits** have common limits, if the unit
fields agree on the arcs. -/
theorem AlignedField.IsDiscEnd.exists_common_liftEnd {Γ : Fin g ⊕ Fin g → EdgeAxis w d}
    {v : (y : M) → TangentSpace (𝓡 3) y} {Λ : Fin g ⊕ Fin g → ℝ → ℂ} {ς : ℤˣ}
    {v₀ s₀ v₁ s₁ : M → ℍ[ℝ]} {X X₁ : WideCurve M g} (h : N.IsDiscEnd Γ ℓ' x₁ v z Λ₀ Λ ς v₀ s₀ X)
    (h₁ : N.IsDiscEnd Γ ℓ' x₁ v z Λ₀ Λ ς v₁ s₁ X₁)
    (hv : ∀ p ∈ points z, ∀ x ∈ Ioo (0 : ℝ) 1,
      v₀ (F.pagePoint ε x p).2 = v₁ (F.pagePoint ε x p).2)
    (hv' : ∀ (j : Fin g ⊕ Fin g) (x : ℝ),
      (edgeCoord (zeroSign j) x).re ∈ Ioo (x₁ j - 4 * μ) (μ / (1 - 2 * ε)) →
        v₀ (N.restingPoint j (Γ j) (Λ j) x) = v₁ (N.restingPoint j (Γ j) (Λ j) x)) :
    let q := edgePlaces x₁
    ∃ Q : LiftEnd M g, IsClosed Q.Z ∧ (∀ y ∈ Q.Z,
        (∃ j b, Q.s y ∈ Ioo (q j false - 4 * μ) (q j true + 4 * μ) ∧
          pathDeriv N.frame (fun _ => s₀) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0 ∧
          pathDeriv N.frame (fun _ => s₁) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0) ∧
        v₀ y = v₁ y ∧ ∀ᶠ z in 𝓝 y, s₀ z = 0 ↔ s₁ z = 0) ∧
      ∀ X' ∈ ({X, X₁} : Set (WideCurve M g)), Q.IsEnd N.frame (1 - 2 * ε) ((ς : ℤ) : ℝ)
        (fun j => Icc (q j false - 4 * μ / 2) (q j true + 4 * μ / 2)) X'.σ X'.π X'.L X'.L' := by
  intro q
  obtain ⟨E, l, l', hE, hE', hl, key⟩ := AlignedField.exists_restingSheets (N := N) hT hμ hε hν hℓ'
    hx₁ hz hz₀ hΛ₀ hΛ₀' Γ v Λ
  obtain ⟨hinj, hne, T₁, F₁, h2⟩ := key h
  obtain ⟨-, -, T₂, F₂, h3⟩ := key h₁
  obtain ⟨hS, ⟨hv₀, hXv⟩, hs₀, hXs⟩ := h.hasEnd
  obtain ⟨hS₁, ⟨hv₁, hXv₁⟩, hs₁, hXs₁⟩ := h₁.hasEnd
  have hδ' : 0 < min ℓ' (μ / (1 - 2 * ε)) := lt_min hℓ' (div_pos hμ (by linarith [hε.2]))
  have hνν : ∀ κ, ∀ x ∈ Sum.elim (fun _ : Fin g => Ioo (0 : ℝ) 1)
      (edgeInterval (4 * μ) (min ℓ' (μ / (1 - 2 * ε))) q) κ, v₀ (E κ x) = v₁ (E κ x) := by
    rintro (i | κ) x hx
    · obtain ⟨p, hp, h4⟩ := hE i
      simpa only [h4] using hv p hp x hx
    · have h4 := re_edgeCoord_mem hx
      simpa only [hE' κ] using hv' _ x ⟨h4.1, h4.2.trans_le (min_le_right _ _)⟩
  obtain ⟨Q, hQ, hQZ, hQ₀, hQ₁⟩ := h2.exists_common_liftEnd h3 hS hS₁
    (by rcases Int.units_eq_one_or ς with rfl | rfl <;> simp) (by linarith [hε.2]) hs₀ hs₁ hXs hXs₁
    hv₀ hv₁ hXv hXv₁
    (by
      rintro (i | κ)
      exacts [isOpen_Ioo, isOpen_edgeInterval _ _ _ _])
    (by
      rintro (i | κ)
      · exact isCompact_Icc
      · simp only [Sum.elim_inr]
        split_ifs <;> exact isCompact_Icc)
    (by
      rintro (i | κ)
      · exact Icc_subset_Ioo (by linarith) (by linarith)
      · exact subset_edgeInterval (by linarith) hδ' q κ) hinj hνν
    (fun κ x hx w hw b => hl κ x hx hs₀ hs₁ (hνν κ x hx) hw b) hne
  exact ⟨Q, hQ, hQZ, by rintro X' (rfl | rfl); exacts [hQ₀, hQ₁]⟩

end

end SeibergWitten.HeegaardPlug
