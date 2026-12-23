/-
Approximate solutions along a surface, changed to static pairs where two copies exchange their
fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBoxes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.CarriedStarts
import Canon.Lemmas.SeibergWitten.VortexEnd.MixedErrors

/-!
# Static pairs in the place of approximate solutions

Approximate solutions along a surface may be changed to pairs that do not move, on the support of a
function that is one near the planes where the flat coordinates end, if both are close to each other
elsewhere. Two surfaces with the same field near the handles then have the same pairs there.

## Main definition

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.IsPlaced`: what is asked of such a pair.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreStarts.exists_placed`
* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.AreStarts.exists_placed_room`: the case
  where the function is one near the exchange of two copies.
-/

open Filter Manifold FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface SeibergWitten.ZeroLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}

/-- **The static pair `(A', φ')` may take the place of the pair `(A, φ)`** on the support of `χ`: it
is near the same solutions on the planes, elsewhere both are close to each other, and its error is
small where `χ` is not zero. -/
structure AlignedField.SolvableSurface.IsPlaced (R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁)
    (χ : M → ℝ) (ε ρ C : ℝ) (A φ : ℝ → M → ℍ[ℝ]) (A' φ' : M → ℍ[ℝ]) : Prop where
  contMDiff_form : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A'
  contMDiff_spinor : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ'
  exists_isNearSlices (j : Fin g ⊕ Fin g) : ∃ q, IsNearSlices he u (R.still.chart j).line
    (R.still.chart j).side (R.still.chart j).spin (R.still.chart j).turn (R.still.chart j).region
    (R.still.chart j).toFun (1 / 2) ε (ρ ^ 2 * (R.still.chart j).rate)
    (fun t => ρ ^ 2 * (R.still.chart j).length t) q (fun _ => A') fun _ => φ'
  norm_sub_le (t : ℝ) (y : M) (hy : y ∈ tsupport χ)
    (hy' : y ∉ interior R.still.carrier \ R.still.core) :
    ‖A' y - A t y‖ ≤ C / ρ ∧ ‖φ' y - φ t y‖ ≤ C / ρ
  norm_le (y : M) (hy : χ y ≠ 0) : ‖A' y‖ ≤ C * ρ ∧ ‖φ' y‖ ≤ C * ρ
  norm_pathError_le (y : M) : ‖χ y • pathError he u (fun _ => ρ ^ 2 • N.field) (fun _ => A')
    (fun _ => φ') 0 y‖ ≤ C
  windowMean_le : windowMean e (fun _ y => χ y • pathError he u (fun _ => ρ ^ 2 • N.field)
    (fun _ => A') (fun _ => φ') 0 y) 0 ≤ C / ρ

/-- **The approximate solutions along a surface may be changed** to static pairs on the support of a
function. -/
theorem AlignedField.SolvableSurface.AreStarts.exists_placed
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {f : ℂ → ℝ} {ε₂ l ε' S' r K τ C C₀ : ℝ}
    {σ P' B' : ℝ → M → ℍ[ℝ]} {A₁ φ : ℝ → ℝ → M → ℍ[ℝ]} {A' φ' : ℝ → M → ℍ[ℝ]}
    (h : R.AreStarts f ε₂ l ε' S' r K τ C σ P' B' A₁ φ) {χ : M → ℝ}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0)
    (hr : 2 * r ≤ R.radius) (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ y, χ y ∈ Icc 0 1)
    (hχN : ∀ y, χ y ≠ 0 → ∀ t, (R.field t).field y = N.field y)
    (hχ1 : ∀ y ∈ interior R.still.carrier \ R.still.core, ∀ᶠ z in 𝓝 y, χ z = 1)
    (h' : ∀ᶠ ρ in atTop, R.IsPlaced χ ε₂ ρ C₀ (A₁ ρ) (φ ρ) (A' ρ) (φ' ρ)) :
    ∃ C', R.AreStarts f ε₂ l ε' S' r K τ C' σ P' B'
      (fun ρ t y => A₁ ρ t y + χ y • (A' ρ y - A₁ ρ t y))
      fun ρ t y => φ ρ t y + χ y • (φ' ρ y - φ ρ t y) := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : M) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨K₁, hK₁⟩ := exists_norm_pathError_joined_le (he := he) (u := u) hn hn1 hχ hχI
  obtain ⟨D, hD⟩ := R.isMovingField.exists_derivSize_stoppedField_le 0
  set X : ℝ := |C₀| + |K₁| * |C₀|
  have hX : |C₀| ≤ X := le_add_of_nonneg_right (by positivity)
  refine ⟨C + X, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop 1, eventually_ge_atTop |C₀|] with ρ ⟨h1, h2, h3, h4⟩ h5
    hρ hρC
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have hχs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => χ p.2 :=
    hχ.comp contMDiff_snd
  have hA' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A' ρ p.2 :=
    h5.contMDiff_form.comp contMDiff_snd
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => φ' ρ p.2 :=
    h5.contMDiff_spinor.comp contMDiff_snd
  have hC : C₀ ≤ |C₀| := le_abs_self C₀
  have hd : C₀ / ρ ≤ |C₀| / ρ := by gcongr
  have hd' : |C₀| / ρ ≤ |C₀| := div_le_self (abs_nonneg C₀) hρ
  have hK : K₁ * (|C₀| / ρ) ≤ |K₁| * |C₀| / ρ := by
    rw [← mul_div_assoc]
    gcongr
    exact le_abs_self K₁
  have hw : Continuous fun p : ℝ × M => R.perturbation (ρ ^ 2) p.1 p.2 :=
    (hD _).1.continuous.const_smul (ρ ^ 2)
  -- the error of the static pair
  have hE : (fun t y => χ y • pathError he u (R.perturbation (ρ ^ 2)) (fun _ => A' ρ)
      (fun _ => φ' ρ) t y) = fun _ y => χ y • pathError he u (fun _ => ρ ^ 2 • N.field)
        (fun _ => A' ρ) (fun _ => φ' ρ) 0 y := by
    funext t y
    obtain h0 | h0 := eq_or_ne (χ y) 0
    · rw [h0, zero_smul, zero_smul]
    · have h8 : R.perturbation (ρ ^ 2) t y = ρ ^ 2 • N.field y :=
        congrArg (ρ ^ 2 • ·) (R.isMovingField.stoppedField_mem (K := {N.field y})
          (convex_singleton _) isClosed_singleton (hχN y h0) (sq_nonneg _) t)
      rw [← pathError_const_apply t, pathError, pathError, h8]
      rfl
  have hNc : Continuous fun p : ℝ × M => ρ ^ 2 • N.field p.2 :=
    (N.contMDiff.continuous.comp continuous_snd).const_smul (ρ ^ 2)
  have hEc : Continuous fun y => χ y • pathError he u (fun _ => ρ ^ 2 • N.field) (fun _ => A' ρ)
      (fun _ => φ' ρ) 0 y :=
    hχ.continuous.smul (Continuous.uncurry_left (f := pathError he u (fun _ => ρ ^ 2 • N.field)
      (fun _ => A' ρ) fun _ => φ' ρ) 0 (continuous_pathError hn hNc hA' hφ'))
  -- the errors
  obtain ⟨h6, h7⟩ := hK₁ (A := A₁ ρ) (φ := φ ρ) (A' := fun _ => A' ρ) (φ' := fun _ => φ' ρ)
    (d := |C₀| / ρ) hw (by
      rintro q (rfl | rfl | rfl | rfl)
      exacts [h2.contMDiff_form, h2.contMDiff_spinor, hA', hφ'])
    ⟨by positivity, (div_le_one hρ0).2 hρC⟩ fun y => by
      by_cases hy : y ∈ tsupport χ
      · by_cases hy' : y ∈ interior R.still.carrier \ R.still.core
        · exact .inr (.inl (hχ1 y hy'))
        · exact .inr (.inr fun t => (h5.norm_sub_le t y hy hy').imp hd.trans' hd.trans')
      · exact .inl (notMem_tsupport_iff_eventuallyEq.1 hy)
  rw [hE] at h7
  -- sizes
  have hs {a b : ℍ[ℝ]} (y : M) (ha : ‖a‖ ≤ C * ρ) (hb : χ y ≠ 0 → ‖b‖ ≤ C₀ * ρ) :
      ‖a + χ y • (b - a)‖ ≤ (C + X) * ρ := by
    have h8 : a + χ y • (b - a) = (1 - χ y) • a + χ y • b := by module
    have h9 : ‖χ y • b‖ ≤ |C₀| * ρ := by
      obtain h0 | h0 := eq_or_ne (χ y) 0
      · rw [h0, zero_smul, norm_zero]
        positivity
      · rw [norm_smul, Real.norm_of_nonneg (hχI y).1]
        exact (mul_le_of_le_one_left (norm_nonneg b) (hχI y).2).trans ((hb h0).trans (by gcongr))
    have h10 : ‖(1 - χ y) • a‖ ≤ ‖a‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hχI y).2)]
      exact mul_le_of_le_one_left (norm_nonneg a) (by linarith [(hχI y).1])
    have h11 : |C₀| * ρ ≤ X * ρ := by gcongr
    rw [h8]
    linarith [norm_add_le ((1 - χ y) • a) (χ y • b)]
  refine ⟨fun s hs t ht => ?_, ?_, fun t y => ⟨hs y (h3 t y).1 fun h0 => (h5.norm_le y h0).1,
    hs y (h3 t y).2.1 fun h0 => (h5.norm_le y h0).2, ?_⟩, fun s => ?_⟩
  · obtain ⟨h8, h9⟩ := h1 s hs t ht
    simp only [h8, h9, and_self]
  · rw [add_div]
    refine h2.add_smul_sub (by norm_num) (by positivity) (fun _ => ⟨hr, ?_⟩) hχI
      (hχs.smul (hA'.sub h2.contMDiff_form)) (hχs.smul (hφ'.sub h2.contMDiff_spinor))
      (fun t y hy hy' => (h5.norm_sub_le t y (subset_tsupport χ hy) hy').imp ?_ ?_)
      h5.exists_isNearSlices
    · exact (R.hasSurface.disjoint_domain ()).mono_left subset_union_right
    all_goals exact fun h8 => h8.trans (hd.trans (by gcongr))
  · have h8 := congrFun (congrFun hE t) y
    have h9 : |K₁| * |C₀| / ρ ≤ |K₁| * |C₀| := div_le_self (by positivity) hρ
    have h10 := h6 t y
    rw [h8] at h10
    linarith [(h3 t y).2.2, h5.norm_pathError_le y]
  · have h8 := windowMean_const he hEc
    have h9 := h5.windowMean_le
    have h10 := h7 s
    rw [h8] at h9 h10
    rw [add_div, add_div]
    linarith [h4 s]

/-- **The approximate solutions may be changed near the exchange** of two copies. -/
theorem AlignedField.SolvableSurface.AreStarts.exists_placed_room
    {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {f : ℂ → ℝ} {ε₂ l ε' S' r K τ C C₀ : ℝ}
    {σ P' B' : ℝ → M → ℍ[ℝ]} {A₁ φ : ℝ → ℝ → M → ℍ[ℝ]} {A' φ' : ℝ → M → ℍ[ℝ]}
    (h : R.AreStarts f ε₂ l ε' S' r K τ C σ P' B' A₁ φ) {s : FineScale w d}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) (hμ : 0 < μ)
    (hB : s.right + s.room ≤ B) (hR : R.HasRoom s) (hr : 2 * r ≤ R.radius)
    (h' : ∀ᶠ ρ in atTop, R.IsPlaced (N.roomCutoff s) ε₂ ρ C₀ (A₁ ρ) (φ ρ) (A' ρ) (φ' ρ)) :
    ∃ C', R.AreStarts f ε₂ l ε' S' r K τ C' σ P' B'
      (fun ρ t y => A₁ ρ t y + N.roomCutoff s y • (A' ρ y - A₁ ρ t y))
      fun ρ t y => φ ρ t y + N.roomCutoff s y • (φ' ρ y - φ ρ t y) := by
  refine h.exists_placed hu hu0 hr (N.contMDiff_roomCutoff s hB) (N.roomCutoff_mem s)
    (fun y hy => ?_) (fun y hy => ?_) h'
  · obtain ⟨j, p, -, hp, rfl⟩ := N.exists_of_roomCutoff_ne_zero s hy
    obtain ⟨⟨h1, h2⟩, h3⟩ := s.tsupport_roomPart_subset (subset_tsupport _ hp)
    have h4 := (hR.eventually_eq j (⟨p 0, p 1⟩, p 2) ⟨by linarith, by linarith⟩
      (h3.trans (by norm_num))).self_of_nhds.1
    rwa [show spacePoint (⟨p 0, p 1⟩, p 2) = p by ext k; fin_cases k <;> rfl] at h4
  · rw [hR.hasBoxes.interior_sdiff_core] at hy
    obtain ⟨j, hy⟩ := mem_iUnion.1 hy
    have hσ : zeroSign j = 1 ∨ zeroSign j = -1 := by cases j <;> simp [zeroSign]
    rw [(hR.isRayChart j).image_rayBox hσ hμ (by norm_num)] at hy
    obtain ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hy
    have h4 := s.hasLongRay
    exact N.eventually_roomCutoff_eq_one s hB j
      ⟨by linarith, by linarith [h4.nine_le, h4.add_le, h4.lt]⟩ (h3.le.trans (by norm_num))

end SeibergWitten.HeegaardPlug
