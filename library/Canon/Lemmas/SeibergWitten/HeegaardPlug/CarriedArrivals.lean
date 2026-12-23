/-
Ends of monopoles that an isometry carries.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ArrivedEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GeneratorUnique
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedGauges
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedNearbyEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedReadings
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedVortices
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactStaticEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.TrivialTurns

/-!
# The end of a leg of copies

The signs of static monopoles are compared along paths of fields. On one leg of such a path the
fields are copies of each other, and an isometry carries the monopoles. If the leg begins at an end
near a static holomorphic curve, then it arrives with an end near the carried curve. For this the
spinors are turned with a phase that makes the isometry parallel along the curve, so the gauge
changes.

## Main results

* `SeibergWitten.VortexSurface.FrameTurn.Carries.exists_isStaticEnd`: carried static ends.
* `SeibergWitten.HeegaardPlug.AlignedField.exists_isArrivedEnd_carried`: **the end that arrives.**
-/

open Complex Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer FurtherProofs.InstantonKnot
open FurtherProofs.MonopoleKnot SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open UniformSpace
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.FrameTurn.Carries

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u' : (y : Y) → TangentSpace (𝓡 3) y} {T T' : FrameTurn Y} {g : ℕ} {f : ℂ → ℝ}
  {η : Fin g → ℝ → ℝ} {X : WideCurve Y g}

/-- **Static ends are carried to static ends**, in a gauge with the phase of the isometry. -/
theorem exists_isStaticEnd {Z : StripSize g} (hT : T.Carries he u he' u') (hα : Z.α ≤ 0)
    (hβ : 1 ≤ Z.β) (hX : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hXZ : X.Z = ∅) {d : ℝ} (hd : 0 < d) (hdX : 2 * d ≤ X.d) {θ : Y → ℝ} {b : Y → Fin 3 → ℝ}
    (hT'T : T' = { T with
      unit := fun y => spinorSMul (direction he' u' y) (exp (θ y * I)) (T.unit y)
      base := b })
    (hT' : T'.Carries he u he' u') (hu0' : ∀ y, u' y ≠ 0)
    (hX' : (T'.curve { X with d := d }).IsWide he' u' Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q')
    (hs' : (T'.curve { X with d := d }).IsStatic Z.c) (hf : IsProfile (1 / 2) f)
    (hη : IsEdgeCutoff Z.p₁ Z.q η) : ∃ C ρ₀ : ℝ,
    ∀ {ρ : ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : DataPath Y V) (a a' : V),
      let D := Q.datum a; let D' := Q.datum a'
      ∀ {β : D.ZeroTerm} {β' b' : D'.ZeroTerm} {γ : Y → ℂ} {v w v' w' : Y → Fin 3 → ℝ} {c : ℝ}
        {A φ : Y → ℍ[ℝ]} {x' : MonopoleFloer.Field Y}
        {L : Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D'.pairs)}
        {s : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))},
        let γ' (q : Y) : ℂ := γ (T.map q) * exp (-(θ q * I))
        ρ₀ ≤ ρ → (D'.line (.const ℝ β')).IsInvertible → AreOpposite e D.frame u D.field 0 0 →
        AreOpposite e' D'.frame u' D'.field 0 0 → γ ∈ gaugeGroup Y → γ' ∈ gaugeGroup Y →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w' → 0 < c →
        (∀ y, c ≤ 1 + w y ⬝ᵥ v y) → (∀ y, c ≤ 1 + w' y ⬝ᵥ v' y) → IsSmoothField x' →
        (∀ V, IsTestField univ V →
          L.compLpL 2 volume (D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) =
            D'.oppositePath 1 (turnBack (fun _ => v') w' 1 (T.pair V))) →
        X.IsStaticEnd he u Z f η ρ A φ (fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V))
          (oppositeOperator (D.green β)) s →
        IsPairOperator he' u' (fun V => D'.oppositePath 1 (turnBack (fun _ => v') w' 1 V))
          (oppositeOperator (D'.green β')) (.const ℝ b')
          (fun _ y => imQ ((gaugeField he' u' γ' x').1 y)) (fun _ => (gaugeField he' u' γ' x').2) →
        ∃ s' : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D'.pairs)),
          s'.β₁ = s.β₁ ∧ s'.β₂ = b' ∧
          (T'.curve { X with d := d }).IsStaticEnd he' u' Z f η ρ (fun y => imQ (x'.1 y)) x'.2
            (fun V => D'.oppositePath γ' (turnBack (fun _ => v') w' 1 V))
            (oppositeOperator (D'.green β')) s' ∧
          ‖s'.n - L ∘L s.n‖ ≤ C / ρ ∧ ‖s'.n' - L ∘L s.n'‖ ≤ C / ρ := by
  by_cases hS : ∀ t, X.stripTerm Z t = X.stripTerm Z 0
  swap
  · exact ⟨0, 0, fun Q a a' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ =>
      (hS fun t => (hs.stripTerm_eq t).trans (hs.stripTerm_eq 0).symm).elim⟩
  have hS' (t : ℝ) : (T'.curve { X with d := d }).stripTerm Z t =
      (T'.curve { X with d := d }).stripTerm Z 0 := hS t
  have hZ' : (T'.curve { X with d := d }).Z = ∅ := hXZ
  have h1 := hX'.exists_isStaticEnd_of_gaugeField hs' hZ' hS' hf hη
  obtain ⟨ρ₀, h1⟩ := h1
  have h2 := hT'.exists_norm_static_sub_le hα hβ hX hXZ hd hdX hX' hf hη
  obtain ⟨C, ρ₁, h2⟩ := h2
  have h0 := BorelSpace.measurable_eq (α := Y)
  subst h0
  let _ : MeasurableSpace Y := borel Y
  refine ⟨C, max ρ₀ ρ₁, fun {ρ V _ _} Q a a' => ?_⟩
  intro D D' β β' b' γ v w v' w' c A φ x' L s γ' hρ hβ' ho ho' hγ hγ' hv hw hv' hw' hc hvw hvw' hx'
    hL hs h
  obtain ⟨s', h3, h4⟩ := h1 Q a' (le_of_max_le_left hρ) hβ' ho' hγ' hv' hw' hc hvw' hx' h
  refine ⟨s', (h4.stripTerm_eq 0).symm.trans (hs.stripTerm_eq 0), h3, h4, ?_⟩
  have h5 : SliceDatum.IsTurned D γ 0 (fun _ => v) w := ⟨hγ, contMDiff_const, hv.comp contMDiff_snd,
    hw, fun _ y => hc.trans_le (hvw y), fun h => (h rfl).elim⟩
  have h6 : SliceDatum.IsTurned D' γ' 0 (fun _ => v') w' := ⟨hγ', contMDiff_const,
    hv'.comp contMDiff_snd, hw', fun _ y => hc.trans_le (hvw' y), fun h => (h rfl).elim⟩
  refine h2 (le_of_max_le_right hρ) (fun V W hV hW => h5.inner_oppositePath he ho hV hW)
    (fun V W hV hW => h6.inner_oppositePath he' ho' hV hW) (fun V hV => ?_) hs.isPairOperator
    hs.isNearCoupling h4.isPairOperator h4.isNearCoupling
  subst hT'T
  exact hT.compLpL_eq hX.isCurveSetting.contMDiff_field hX.isCurveSetting.field_ne_zero hu0' θ b hγ
    (ι := fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
    (κ := fun V => D.oppositePath γ (turnBack (fun _ => v) w 1 V))
    (ι' := fun V => D'.oppositePath 1 (turnBack (fun _ => v') w' 1 V))
    (κ' := fun V => D'.oppositePath γ' (turnBack (fun _ => v') w' 1 V)) (L := L)
    (fun V => oppositePath_turnBack_gauge (D := D) (he := he) ho γ (fun _ => v) w 1 V)
    (fun V => oppositePath_turnBack_gauge (D := D') (he := he') ho' γ' (fun _ => v') w' 1 V) hL hV

end SeibergWitten.VortexSurface.FrameTurn.Carries

/-- Pairs near a smooth pair in the mean are smooth. -/
private theorem SeibergWitten.VortexSurface.IsNearbyMean.isSmoothField {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {τ δ ρ : ℝ}
    {A φ : ℝ → Y → ℍ[ℝ]} {V : Y → SpinorPair} {x : MonopoleFloer.Field Y}
    (h : IsNearbyMean e τ δ ρ (A 0) (φ 0) V x)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) :
    IsSmoothField x := by
  have h0 : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y) := by
    simp only [← h.form_eq]
    exact (hA.comp h0).sub ((ContinuousLinearMap.mul ℝ ℍ[ℝ] 2).contMDiff.comp
      (contMDiff_star_quaternion ((WithLp.fstL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h.contMDiff)))
  refine ⟨contMDiff_pi_space.2 fun k => ?_, ?_⟩
  · exact ((FrameHodge.imCoord k).contMDiff.comp h1).congr fun y =>
      (FrameHodge.imCoord_imQCLM (x.1 y) k).symm
  · exact ((hφ.comp h0).add ((WithLp.sndL 2 ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h.contMDiff)).congr fun y =>
      (h.spinor_eq y).symm

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {Y : Type} {S : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) Y} {ι : S → Y}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set Y} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {m : Y → Fin 3 → ℝ} {Z : StripSize g} {G G' : ExactField o}
  {X : WideCurve Y g}

/-- The distance to a carried operator. -/
private theorem norm_sub_le_of_comp {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {J : F ≃ₗᵢ[ℝ] F'} {n n₁ : E →L[ℝ] F} {k k₁ : E →L[ℝ] F'} {a b : ℝ}
    (hk : k = J.toContinuousLinearEquiv.toContinuousLinearMap ∘L n) (h : ‖n - n₁‖ ≤ a)
    (h' : ‖k₁ - J.toContinuousLinearEquiv.toContinuousLinearMap ∘L n₁‖ ≤ b) : ‖k - k₁‖ ≤ a + b := by
  have h1 : k - k₁ = J.toLinearIsometry.toContinuousLinearMap ∘L (n - n₁) -
      (k₁ - J.toContinuousLinearEquiv.toContinuousLinearMap ∘L n₁) := by
    ext x
    simp [hk]
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add
    ((J.toLinearIsometry.norm_toContinuousLinearMap_comp).trans_le h) h')

omit [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The directions of a field and of `N` in its frame are smooth. -/
private theorem contMDiff_exchangeUnits (hB : 1 / 10 < B) (hH : H.core < B)
    (hG0 : ∀ y, G.field y = 0 → N.field y = 0) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit G.field) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (N.exchangeUnit (N.inFrame G).field) :=
  ⟨contMDiff_exchangeUnit hB hH G.contMDiff hG0,
    contMDiff_exchangeUnit hB hH (N.inFrame G).contMDiff fun _ =>
      (ExactField.field_eq_zero_iff (F := N.toExactField) (G := N.inFrame G) rfl).1⟩

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Two fields which are nowhere opposite to `N`. -/
private theorem exists_le {v w v' w' : Y → Fin 3 → ℝ}
    (h : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w)
    (h' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v' ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w')
    (h0 : ∀ y, 0 < 1 + w y ⬝ᵥ v y) (h0' : ∀ y, 0 < 1 + w' y ⬝ᵥ v' y) :
    ∃ c > 0, (∀ y, c ≤ 1 + w y ⬝ᵥ v y) ∧ ∀ y, c ≤ 1 + w' y ⬝ᵥ v' y := by
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_const.add (h.2.continuous.dotProduct h.1.continuous)).continuousOn
  obtain ⟨z, -, hz⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_const.add (h'.2.continuous.dotProduct h'.1.continuous)).continuousOn
  exact ⟨min (1 + w y ⬝ᵥ v y) (1 + w' z ⬝ᵥ v' z), lt_min (h0 y) (h0' z),
    fun q => (min_le_left _ _).trans (hy (mem_univ q)),
    fun q => (min_le_right _ _).trans (hz (mem_univ q))⟩

/-- **The end of a leg of copies**: the isometry `R` carries an end `a` near the static curve `X` to
an end `a'`. With the phase `θ` it carries `X` to a curve near `a'`. -/
theorem exists_isArrivedEnd_carried {R : FrameTurn Y}
    (hR : R.Carries G.isFrame (fun y => G.vector (m y) y) G'.isFrame fun y => G'.vector (m y) y)
    (hB : s.right + s.room ≤ B) (hB' : 1 / 10 < B) (hH : H.core < B)
    (hG0 : ∀ y, G.field y = 0 → N.field y = 0) (hG0' : ∀ y, G'.field y = 0 → N.field y = 0)
    (hGN : ∀ y, 0 < 1 + N.exchangeUnit (N.inFrame G).field y ⬝ᵥ N.exchangeUnit G.field y)
    (hGN' : ∀ y, 0 < 1 + N.exchangeUnit (N.inFrame G').field y ⬝ᵥ N.exchangeUnit G'.field y)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    (hX : X.IsWide G.isFrame (fun y => G.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
      Z.q')
    (hs : X.IsStatic Z.c) (hXZ : X.Z = ∅) (hZ : N.IsStripSize s Z)
    (hη : ∃ η, IsEdgeCutoff Z.p₁ Z.q η)
    (hU : ∀ y ∈ N.exchangeRoom s, R.map y = y ∧ R.matrix y = 1 ∧ R.unit y = 1) :
    ∃ (θ : Y → ℝ) (b : Y → Fin 3 → ℝ), (∀ y ∈ N.exchangeRoom s, θ y = 0) ∧
      let R' : FrameTurn Y := { R with
        unit := fun y => spinorSMul (m y) (exp (θ y * I)) (R.unit y)
        base := b }
      R'.Carries G.isFrame (fun y => G.vector (m y) y) G'.isFrame (fun y => G'.vector (m y) y) ∧
      ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, let X₁ := R'.curve { X with d := d }
        X₁.IsWide G'.isFrame (fun y => G'.vector (m y) y) Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q
          Z.q' ∧ X₁.IsStatic Z.c ∧ X₁.Z = ∅ ∧ ∀ C : ℝ, ∃ C' : ℝ, ∀ δ₁ > 0, ∀ᶠ r in atTop,
        ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (Q : DataPath Y V) (v₀ v : V)
          (β₀ : (Q.datum v₀).ZeroTerm) (β : (Q.datum v).ZeroTerm) (y y' : MonopoleFloer.Field Y)
          (x : (Q.datum v₀).Limit) (x' : (Q.datum v).Limit) (a a' : MovedEnd _ _)
          (J : Completion (SmoothSection (Q.datum v₀).pairs) ≃ₗᵢ[ℝ]
            Completion (SmoothSection (Q.datum v).pairs)), Q.direction = m →
          ((Q.datum v).line (.const ℝ β)).IsInvertible →
          N.IsArrivedEnd s m r C δ₁ G Z β₀ X y x a → N.IsOwnEnd m r G' β y' x' a' → a'.β₁ = a.β₁ →
          -- the monopole and the coupling are carried
          (∀ q, imQ (y'.1 q) = R.form (fun _ q => imQ (y.1 q)) 0 q ∧
            y'.2 q = R.spinor (fun _ => y.2) 0 q) →
          (∀ V, IsTestField univ V → J.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2
              volume ((Q.datum v₀).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G.field)
                (N.exchangeUnit (N.inFrame G).field) 1 V)) =
            (Q.datum v).oppositePath 1 (turnBack (fun _ => N.exchangeUnit G'.field)
              (N.exchangeUnit (N.inFrame G').field) 1 (R.pair V))) →
          a'.n = J.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n →
          a'.n' = J.toContinuousLinearEquiv.toContinuousLinearMap ∘L a.n' →
          N.IsArrivedEnd s m r C' δ₁ G' Z β X₁ y' x' a' := by
  have hdir : direction G'.isFrame (fun y => G'.vector (m y) y) = m := ExactField.direction_eq hm1
  have hu' := G'.contMDiff_vector_comp hm
  have hu0' := G'.vector_ne_zero hm1
  have hη := StripSize.isEdgeCutoff_cutoff hη
  have hf : IsProfile (1 / 2) vortexProfile := (exists_isProfile (by norm_num)).choose_spec
  have hα : Z.α ≤ 0 := by
    rw [hZ.α_eq, neg_nonpos, ← hZ.r_eq]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) Z.r_pos.le
  have hβ : 1 ≤ Z.β := by
    rw [hZ.β_eq]
    linarith
  have hv := contMDiff_exchangeUnits hB' hH hG0
  have hv' := contMDiff_exchangeUnits hB' hH hG0'
  have hc := exists_le hv hv' hGN hGN'
  obtain ⟨c₀, hc, hc₁, hc₂⟩ := hc
  have hUo : IsOpen (N.exchangeRoom s) := isOpen_interior
  have h1 := hR.exists_isParallel hu' hu0' hX.isCurveSetting.isNormalSection
    hX.isCurveSetting.contMDiff hX.isCurveSetting.dotProduct_self hs.field_eq hs.section_eq
  obtain ⟨θ, hθ, hθ0, h1⟩ := h1
  have hθU (y : Y) (hy : y ∈ N.exchangeRoom s) : θ y = 0 := hθ0 y <| by
    filter_upwards [hUo.mem_nhds hy] with z hz
    rw [FrameTurn.turn, FrameTurn.turn, (hU z hz).2.1, (hU z hz).2.2, (hU y hy).2.1, (hU y hy).2.2]
  rw [hdir] at h1
  refine ⟨θ, (gaugeField G'.isFrame (fun y => G'.vector (m y) y) (fun y => exp (θ y * I))
    (R.base, 0)).1, hθU, ?_⟩
  intro R'
  have hR'R : R' = { R with
      unit := fun y => spinorSMul (direction G'.isFrame (fun y => G'.vector (m y) y) y)
        (exp (θ y * I)) (R.unit y)
      base := (gaugeField G'.isFrame (fun y => G'.vector (m y) y) (fun y => exp (θ y * I))
        (R.base, 0)).1 } := by rw [hdir]
  have hR' : R'.Carries G.isFrame (fun y => G.vector (m y) y) G'.isFrame
    (fun y => G'.vector (m y) y) := h1.1
  have hp : R'.IsParallel G.isFrame (fun y => G.vector (m y) y) G'.frame X.v X.Ω X.σ := h1.2
  clear_value R'
  clear h1
  have hU' (y) (hy : y ∈ N.exchangeRoom s) : R'.map y = y ∧ R'.matrix y = 1 ∧ R'.unit y = 1 := by
    rw [hR'R]
    exact ⟨(hU y hy).1, (hU y hy).2.1, by simp [spinorSMul, hθU y hy, (hU y hy).2.2]⟩
  refine ⟨hR', ?_⟩
  have h2 := hR'.exists_isWide hu' hu0' hX hp
  obtain ⟨d₀, hd₀, h2⟩ := h2
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  replace h2 := h2 d hd
  have hdX := h2.1
  have hX₁ := h2.2
  intro X₁
  have hs₁ : X₁.IsStatic Z.c := hR'.isStatic
    { hs with foot_eq := fun t y h => hs.foot_eq t y (h.trans_le (by linarith [hd.1])) }
  refine ⟨hX₁, hs₁, hXZ, fun C => ?_⟩
  have h3 := hR.exists_isStaticEnd hα hβ hX hXZ hd.1 hdX hR'R hR' hu0' hX₁ hs₁ hf hη
  obtain ⟨C', ρ₀, h3⟩ := h3
  refine ⟨C + C', fun δ₁ hδ₁ => ?_⟩
  filter_upwards [Real.tendsto_sqrt_atTop.eventually_ge_atTop ρ₀] with r hr
  intro V _ _ Q v₀ v β₀ β y y' x x' a a' J hQ hβ' h h' hβ₁ hy hJ hn hn'
  have h4 := h.exists_gauge
  obtain ⟨γ, hγ, hγ1, y₁, rfl, ⟨A', φ', V', hV, hnear, hpair⟩, s₁, h5, h6, h7, h8, h9⟩ := h4
  have h10 := hR.exists_gaugeField_eq hu0' hθ hγ hy
  have hγ' := h10.1
  replace h10 := h10.2
  rw [← hR'R] at h10
  obtain ⟨y₁', h11, rfl⟩ := h10
  have h12 := hR'.isNearbyMean hV h11
  have h13 := hR'.isNear (a := fun _ => A') (φ := fun _ => φ') (δ := δ₁) (ρ := √r) hf
    (hX.narrow hd.1 hdX) ⟨hnear.1, hnear.2, hnear.3⟩
  have h14 : IsSmoothField y₁' := h12.isSmoothField h13.contMDiff_form h13.contMDiff_spinor
  have h15 := h'.isPairOperator 1
  rw [a'.terms.target] at h15
  have h16 := h3 Q v₀ v (γ := γ) (v := N.exchangeUnit G.field) (v' := N.exchangeUnit G'.field)
    (w := N.exchangeUnit (N.inFrame G).field) (w' := N.exchangeUnit (N.inFrame G').field)
    (L := J.toContinuousLinearEquiv.toContinuousLinearMap) hr hβ' (h.toIsOwnEnd.areOpposite hQ)
    (h'.areOpposite hQ) hγ hγ' hv.1 hv.2 hv'.1 hv'.2 hc hc₁ hc₂ h14 hJ h7 h15
  obtain ⟨s', h17, h18, h19, h20, h21⟩ := h16
  refine { h' with exists_gauge := ⟨_, hγ', fun q hq => ?_, y₁', rfl, ⟨_, _, _, h12, h13,
    fun j p hp => ?_⟩, s', h17.trans (h5.trans hβ₁.symm), h18, h19, ?_, ?_⟩ }
  · rw [(hU q hq).1, hγ1 q hq, hθU q hq, ofReal_zero, zero_mul, neg_zero, exp_zero, one_mul]
  · have h22 := hR'.eq_of_mem_closure hUo hU' hu0' (N.mem_closure_exchangeRoom s hB j hp)
      (fun _ => A') (fun _ => φ') 0
    rw [h22.1, h22.2]
    exact hpair j p hp
  · rw [add_div]
    exact norm_sub_le_of_comp hn h8 h20
  · rw [add_div]
    exact norm_sub_le_of_comp hn' h9 h21

end SeibergWitten.HeegaardPlug.AlignedField
