/-
The area of the ends of a surface with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.EndZeros
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTangent
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveArea
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# The area of the ends with many sheets

Between two late times the ends of a surface in the tubes about closed orbits are finitely many
graphs with small slopes over the core.

## Main result

* `SeibergWitten.VortexEnd.IsSurfaceSection.exists_curveIntegral_le`: their area is bounded.
-/

open Complex Filter MeasureTheory Set SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SeibergWitten.LargeField SeibergWitten.VortexPosition SeibergWitten.VortexLine.LinearTube
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

/-- A sheet in a flat tube, with its tangent vectors. -/
private theorem exists_vectors (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {T : LinearTube e} {ν : ℝ} (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {ς S : ℝ}
    (hς : ς = 1 ∨ ς = -1) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {b | S < b.re})
    (hf1 : ∀ b, S < b.re → ‖f b‖ < T.radius ∧ ‖deriv f b‖ ≤ 1) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (fun z => T.flatBox ν (z, f (ς * z)))
      {z | S < ς * z.re} ∧ ∃ h h' : ℂ → ℍ[ℝ], ∀ z : ℂ, S < ς * z.re →
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => T.flatBox ν (z, f (ς * z))) z (1 : ℂ) =
          tangentVector e (T.flatBox ν (z, f (ς * z))) (h z) ∧
        mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => T.flatBox ν (z, f (ς * z))) z I =
          tangentVector e (T.flatBox ν (z, f (ς * z))) (h' z) ∧
        LinearIndependent ℝ ![h z, h' z] ∧ ‖h z‖ ≤ 2 ∧ ‖h' z‖ ≤ 2 := by
  have hW (z : ℂ) (hz : S < ς * z.re) : S < ((ς : ℂ) * z).re := hz.trans_eq (re_ofReal_mul ς z).symm
  have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => (z, f (ς * z))) {z | S < ς * z.re} :=
    contDiffOn_id.prodMk (((hf.contDiffOn ho (n := ∞)).restrict_scalars ℝ).comp
      (contDiff_const.mul contDiff_id).contDiffOn hW)
  let H (a z : ℂ) : ℍ[ℝ] :=
    boxQuaternion he (T.flatBox ν) (z, f (ς * z)) (a, a * (deriv f (ς * z) * ς))
  refine ⟨(T.contMDiffOn_flatBox ν).comp h1.contMDiffOn fun z hz => (hf1 _ (hW z hz)).1, H 1, H I,
    fun z hz => ?_⟩
  obtain ⟨h2, h3⟩ := hf1 (ς * z) (hW z hz)
  have h4 := ((T.contMDiffOn_flatBox ν).contMDiffAt (x := (z, f (ς * z))) ((isOpen_lt
    continuous_snd.norm continuous_const).mem_nhds h2)).mdifferentiableAt (by simp)
  have h5 : HasDerivAt (fun z : ℂ => f (ς * z)) (deriv f (ς * z) * ς) z :=
    (hf.differentiableAt (ho.mem_nhds (hW z hz))).hasDerivAt.comp z (by
      simpa using (hasDerivAt_id z).const_mul (ς : ℂ))
  have h6 (a : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun z => T.flatBox ν (z, f (ς * z))) z a =
      tangentVector e (T.flatBox ν (z, f (ς * z))) (H a z) := by
    rw [tangentVector_boxQuaternion, boxDeriv_eq_mfderiv h4]
    exact DFunLike.congr_fun (h4.hasMFDerivAt.comp z ((hasFDerivAt_id z).prodMk
      (h5.hasFDerivAt.restrictScalars ℝ)).hasMFDerivAt).mfderiv a
  have h7 (a : ℂ) (ha : ‖a‖ = 1) : ‖H a z‖ ≤ 2 := by
    have h8 : ‖(ς : ℂ)‖ = 1 := by rcases hς with rfl | rfl <;> simp
    refine (norm_boxQuaternion_flatBox_le hν h2 _).trans (mul_le_of_le_one_right zero_le_two
      (max_le ha.le ?_))
    rwa [norm_mul, norm_mul, ha, h8, one_mul, mul_one]
  refine ⟨h6 1, h6 I, LinearIndependent.pair_iff.2 fun s t hst => ?_, h7 1 norm_one, h7 I norm_I⟩
  have h8 := congrArg QuaternionAlgebra.re hst
  have h9 := congrArg QuaternionAlgebra.imI hst
  have h10 (a : ℂ) : (H a z).re = a.re ∧ (H a z).imI = a.im :=
    (boxQuaternion_flatBox hν h2 _).imp id fun h => h.1
  simpa [h10] using And.intro h8 h9

variable {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Finite ι]
  {v : ℝ → Y → Fin 3 → ℝ} {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y}
  {Z : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ : ℝ → Y → ℍ[ℝ]}

/-- At the times `s` with `S < ς s` the function `f` has small values and derivatives, and its graph
consists of zeros of `σ`. -/
private structure IsLateSheet (σ : ℝ → Y → ℍ[ℝ]) (T : LinearTube e) (ν ς S : ℝ) (f : ℂ → ℂ) :
    Prop where
  sign_eq : ς = 1 ∨ ς = -1
  differentiableOn : DifferentiableOn ℂ f {b | S < b.re}
  norm_lt (b : ℂ) (hb : S < b.re) : 2 * ‖f b‖ < T.radius ∧ ‖deriv f b‖ ≤ 1
  eq_zero (z : ℂ) (hz : S < ς * z.re) :
    σ z.re (T (z.im, exp (ν * z.im * I) * f (ς * z))) = 0

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Late sheets are the zeros in the tubes. -/
private theorem eventually_isLateSheet {ς : ℝ} (hς : ς = 1 ∨ ς = -1) (h : IsSheetedEnd T ν ς a σ) :
    ∀ᶠ S : ℝ in atTop, ∀ i, 1 < m i → (∀ j, IsLateSheet σ (T i) (ν i) ς S (a i j)) ∧
      ∀ s p, S < ς * s → 2 * ‖p.2‖ < (T i).radius → σ s (T i p) = 0 →
        ∃ j, p.2 = exp (ν i * p.1 * I) * a i j (ς * ⟨s, p.1⟩) := by
  have h1 (x w : ℂ) : exp (-x) * (exp x * w) = w := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have h2 : ∀ᶠ S : ℝ in atTop, ∀ i, 1 < m i → ∀ j, DifferentiableOn ℂ (a i j) {b | S < b.re} ∧
      ∀ b : ℂ, S < b.re → 2 * ‖a i j b‖ < (T i).radius ∧ ‖deriv (a i j) b‖ ≤ 1 := by
    obtain ⟨c, d, S₀, h⟩ := h
    refine eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi => ?_
    have h2 := ((h i).2.1 hi).isSheets
    obtain ⟨S₁, -, h3⟩ := h2.exists_norm_deriv_sheet_le one_pos
    have h4 : ∀ᶠ b in comap re atTop, ∀ j, ‖a i j b‖ < (T i).radius / 2 := eventually_all.2 fun j =>
      (tendsto_zero_iff_norm_tendsto_zero.1 (h2.tendsto j)).eventually_lt_const
        (half_pos (T i).radius_pos)
    obtain ⟨S₂, -, h5⟩ := (atTop_basis.comap re).eventually_iff.1 h4
    filter_upwards [eventually_ge_atTop S₀, eventually_ge_atTop S₁, eventually_ge_atTop S₂]
      with S hS₀ hS₁ hS₂ j
    exact ⟨(h2.differentiableOn j).mono fun b hb => hS₀.trans_lt hb, fun b hb =>
      ⟨by linarith [h5 (hS₂.trans hb.le) j], h3 j b (hS₁.trans_lt hb)⟩⟩
  filter_upwards [h2, h.eventually_eq_zero_iff hς] with S h2 h3 i hi
  refine ⟨fun j => ⟨hς, (h2 i hi j).1, (h2 i hi j).2, fun z hz => (h3 i hi _ _ hz ?_).2
    ⟨j, h1 _ _⟩⟩, fun s p hs hp h0 => ?_⟩
  · rw [norm_exp_mul_snd _ (z, _)]
    exact ((h2 i hi j).2 _ (hz.trans_eq (re_ofReal_mul _ z).symm)).1
  · obtain ⟨j, hj⟩ := (h3 i hi s p hs hp).1 h0
    have h4 := h1 (-(ν i * p.1 * I)) p.2
    rw [neg_neg, hj] at h4
    exact ⟨j, h4.symm⟩

/-- **The area of the ends with many sheets** between two late times is bounded. -/
theorem IsSurfaceSection.exists_curveIntegral_le [T2Space Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ) (L : ℝ) : ∃ C : ℝ, ∀ᶠ S : ℝ in atTop,
      ∀ {Ω : Set (ℝ × Y)} {σ' P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
        {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, IsCurveSetting he u v Ω σ' P B d foot R →
      (∀ p ∈ Ω, σ' p.1 p.2 = 0 ↔ σ p.1 p.2 = 0) → ∀ φ : ℝ → Y → ℝ,
      Continuous (fun p : ℝ × Y => φ p.1 p.2) → (∀ t y, φ t y ∈ Icc 0 1) →
      (∀ p ∈ tsupport fun p : ℝ × Y => φ p.1 p.2, σ' p.1 p.2 = 0 → p ∈ interior Ω ∧
        ∃ i, p.2 ∈ (T i).image (1 / 2 * (T i).radius) ∧
          (1 < m i ∧ p.1 ∈ Icc (-(S + L)) (-S) ∨ 1 < m' i ∧ p.1 ∈ Icc S (S + L))) →
      curveIntegral e σ' foot φ ≤ C := by
  obtain ⟨S₀, hl, hr⟩ := ((eventually_isLateSheet (.inr rfl) h.isSheetedEnd_left).and
    (eventually_isLateSheet (.inl rfl) h.isSheetedEnd_right)).exists
  let E : Set (ι × ℝ × (ℂ → ℂ)) := {q | q.2.1 = -1 ∧ 1 < m q.1 ∧ q.2.2 ∈ range (a q.1) ∨
    q.2.1 = 1 ∧ 1 < m' q.1 ∧ q.2.2 ∈ range (a' q.1)}
  have hE : E.Finite := by
    refine (finite_range fun q : (i : ι) × (Fin (m i) ⊕ Fin (m' i)) =>
      (q.1, Sum.elim (fun j => ((-1 : ℝ), a q.1 j)) (fun j => (1, a' q.1 j)) q.2)).subset ?_
    rintro ⟨i, ς, f⟩ (⟨h1, -, j, h2⟩ | ⟨h1, -, j, h2⟩)
    exacts [⟨⟨i, .inl j⟩, Prod.ext rfl (Prod.ext h1.symm h2)⟩,
      ⟨⟨i, .inr j⟩, Prod.ext rfl (Prod.ext h1.symm h2)⟩]
  have := hE.fintype
  have hE1 (q : E) : IsLateSheet σ (T q.1.1) (ν q.1.1) q.1.2.1 S₀ q.1.2.2 ∧
      ∀ t, (T q.1.1).rotation t = ν q.1.1 ∧ (T q.1.1).shear t = 0 := by
    obtain ⟨⟨i, ς, f⟩, h1 | h1⟩ := q <;> obtain ⟨h1, h2, j, h3⟩ := h1 <;> dsimp only at h1 h2 h3 ⊢
    · exact ⟨h1 ▸ h3 ▸ (hl i h2).1 j, h.rotation_eq i (.inl h2)⟩
    · exact ⟨h1 ▸ h3 ▸ (hr i h2).1 j, h.rotation_eq i (.inr h2)⟩
  -- the sheets in coordinates
  let F (q : E) (z : ℂ) : ℝ × Y := (T q.1.1).flatBox (ν q.1.1) (z, q.1.2.2 (q.1.2.1 * z))
  have hF (q : E) := exists_vectors he (hE1 q).2 (hE1 q).1.sign_eq (hE1 q).1.differentiableOn
    fun b hb => ⟨(by linarith [((hE1 q).1.norm_lt b hb).1, norm_nonneg (q.1.2.2 b)]),
      ((hE1 q).1.norm_lt b hb).2⟩
  choose hFs H H' hH using hF
  let W (q : E) : Set ℂ := {z | S₀ < q.1.2.1 * z.re}
  have hW (q : E) : IsOpen (W q) := isOpen_lt continuous_const (continuous_const.mul continuous_re)
  refine ⟨∑ q : E × Fin 2, 4 * volume.real (Metric.closedBall (0 : ℂ) (|L| + (T q.1.1.1).period)),
    (eventually_gt_atTop S₀).mono fun S hS Ω σ' P B d foot R hc hσ' φ hφ hφ1 hφ2 => ?_⟩
  let τ (q : E) : ℝ := (T q.1.1).period
  let U (q : E × Fin 2) : Set ℂ := {z ∈ W q.1 | F q.1 z ∈ interior Ω} ∩
    {z | z.im ∈ Ioo (τ q.1 * (q.2 / 2 - 1 / 5)) (τ q.1 * (q.2 / 2 + 7 / 10))}
  let K₀ (q : E × Fin 2) : Set ℂ := {z | q.1.1.2.1 * z.re ∈ Icc S (S + L) ∧
    z.im ∈ Icc (τ q.1 * (q.2 / 2)) (τ q.1 * (q.2 / 2 + 1 / 2))}
  let K (q : E × Fin 2) : Set ℂ := {z ∈ K₀ q | F q.1 z ∈ tsupport (fun p : ℝ × Y => φ p.1 p.2) ∩
    {p | σ' p.1 p.2 = 0}}
  have hK₀W (q : E × Fin 2) : K₀ q ⊆ W q.1 := fun z hz => hS.trans_le hz.1.1
  have hq (q : E × Fin 2) : 0 ≤ ((q.2 : ℕ) : ℝ) ∧ ((q.2 : ℕ) : ℝ) ≤ 1 ∧ 0 < τ q.1 :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 q.2.2, (T q.1.1.1).period_pos⟩
  have hK₀b (q : E × Fin 2) : K₀ q ⊆ Metric.closedBall (⟨q.1.1.2.1 * S, 0⟩ : ℂ) (|L| + τ q.1) := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hq q
    refine mem_closedBall_iff_norm.2 ((norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_))
    · obtain ⟨h4, h5⟩ := hz.1
      have h6 := le_abs_self L
      rw [sub_re]
      rcases (hE1 q.1).1.sign_eq with h | h <;> rw [h] at h4 h5 ⊢ <;>
        exact abs_le.2 ⟨by linarith, by linarith⟩
    · obtain ⟨h4, h5⟩ := hz.2
      rw [sub_im, sub_zero]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have hK₀ (q : E × Fin 2) : IsCompact (K₀ q) := by
    refine (isCompact_closedBall _ _).of_isClosed_subset ?_ (hK₀b q)
    exact (isClosed_Icc.preimage (continuous_const.mul continuous_re)).inter
      (isClosed_Icc.preimage continuous_im)
  have hK (q : E × Fin 2) : IsCompact (K q) :=
    (hK₀ q).of_isClosed_subset (((hFs q.1).continuousOn.mono (hK₀W q)).preimage_isClosed_of_isClosed
      (hK₀ q).isClosed ((isClosed_tsupport _).inter (isClosed_eq
        hc.isNormalSection.contMDiff.continuous continuous_const))) inter_subset_left
  have hKU (q : E × Fin 2) : K q ⊆ U q := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hq q
    exact ⟨⟨hK₀W q hz.1, (hφ2 _ hz.2.1 hz.2.2).1⟩, by linarith [hz.1.2.1], by linarith [hz.1.2.2]⟩
  refine (curveIntegral_le_sum (he := he) hc.contMDiff_field hc.field_ne_zero hc.contMDiff
    hc.dotProduct_self hc.isNormalSection hc.isRetraction hc.exists_norm_le (U := U) (K := K)
    (fun q => ?_) hK hKU (F := fun q => F q.1) (fun q => (hFs q.1).mono fun z hz => hz.1.1)
    (fun q z hz z' hz' hzz => ?_) (fun q z hz => ⟨hz.1.2, ?_⟩) (h := fun q => H q.1)
    (h' := fun q => H' q.1) (fun q z hz => ?_) (fun t y => (hφ1 t y).1) hφ
    fun t y h1 h2 => ?_).trans (Finset.sum_le_sum fun q _ => ?_)
  · exact ((hFs q.1).continuousOn.isOpen_inter_preimage (hW q.1) isOpen_interior).inter
      (isOpen_Ioo.preimage continuous_im)
  · obtain ⟨-, -, h3⟩ := hq q
    have h1 (z : ℂ) (hz : z ∈ U q) : ‖exp (ν q.1.1.1 * z.im * I) * q.1.1.2.2 (q.1.1.2.1 * z)‖ <
        (T q.1.1.1).radius := by
      have h2 := ((hE1 q.1).1.norm_lt (q.1.1.2.1 * z) (hz.1.1.trans_eq (re_ofReal_mul _ z).symm)).1
      rw [norm_exp_mul_snd _ (z, _)]
      linarith [norm_nonneg (q.1.1.2.2 (q.1.1.2.1 * z))]
    obtain ⟨-, k, hk⟩ := ((T q.1.1.1).eq_iff (z.im, _) (z'.im, _) (h1 z hz) (h1 z' hz')).1
      (congrArg Prod.snd hzz)
    obtain ⟨h4, h5⟩ := hz.2
    obtain ⟨h6, h7⟩ := hz'.2
    change z'.im = z.im + k * τ q.1 at hk
    have h8 : k = 0 := Int.abs_lt_one_iff.1 (by
      have h9 : |(k : ℝ)| < 1 := abs_lt.2 ⟨lt_of_mul_lt_mul_right (by linarith) h3.le,
        lt_of_mul_lt_mul_right (by linarith) h3.le⟩
      exact_mod_cast h9)
    exact Complex.ext (congrArg Prod.fst hzz) (by rw [hk, h8]; simp)
  · exact (hσ' _ (interior_subset hz.1.2)).2 ((hE1 q.1).1.eq_zero z hz.1.1)
  · obtain ⟨h1, h2, h3, -⟩ := hH q.1 z hz.1.1
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h3, i, ⟨p, hp, h4⟩, h5⟩ := hφ2 (t, y) (subset_tsupport _ h2) h1
    have h6 : σ t y = 0 := (hσ' _ (interior_subset h3)).1 h1
    have key (q : E) {x : ℝ} {w : ℂ} (hx : x ∈ Ico 0 (τ q)) (hy : T q.1.1 (x, w) = y)
        (ht : q.1.2.1 * t ∈ Icc S (S + L))
        (hw : w = exp (ν q.1.1 * x * I) * q.1.2.2 (q.1.2.1 * ⟨t, x⟩)) :
        ∃ j : E × Fin 2, (t, y) ∈ F j.1 '' K j := by
      have h7 : F q ⟨t, x⟩ = (t, y) :=
        Prod.ext rfl ((congrArg (fun w => T q.1.1 (x, w)) hw.symm).trans hy)
      have h8 : F q ⟨t, x⟩ ∈ tsupport (fun p : ℝ × Y => φ p.1 p.2) ∩ {p | σ' p.1 p.2 = 0} :=
        h7 ▸ ⟨subset_tsupport _ h2, h1⟩
      rcases le_total x (τ q / 2) with h9 | h9
      · refine ⟨(q, 0), _, ⟨⟨ht, ?_⟩, h8⟩, h7⟩
        constructor <;> norm_num <;> linarith [hx.1]
      · refine ⟨(q, 1), _, ⟨⟨ht, ?_⟩, h8⟩, h7⟩
        constructor <;> norm_num <;> linarith [hx.2]
    replace hp : 2 * ‖p.2‖ < (T i).radius := by
      have hp : ‖p.2‖ < 1 / 2 * (T i).radius := hp
      linarith
    obtain ⟨x, hx, h7⟩ : ∃ x ∈ Ico 0 (T i).period, T i (x, p.2) = y := by
      have h7 : ‖p.2‖ < (T i).radius := by linarith [norm_nonneg p.2]
      have h8 := toIcoMod_mem_Ico (T i).period_pos 0 p.1
      rw [zero_add] at h8
      exact ⟨_, h8, (((T i).eq_iff (toIcoMod (T i).period_pos 0 p.1, p.2) p h7 h7).2
        ⟨rfl, toIcoDiv (T i).period_pos 0 p.1, by
          rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩).trans h4⟩
    rcases h5 with ⟨hm, ht⟩ | ⟨hm, ht⟩
    · obtain ⟨j, hj⟩ := (hl i hm).2 t (x, p.2) (by linarith [ht.2]) hp (h7 ▸ h6)
      exact key ⟨(i, -1, a i j), .inl ⟨rfl, hm, j, rfl⟩⟩ hx h7
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ hj
    · obtain ⟨j, hj⟩ := (hr i hm).2 t (x, p.2) (by linarith [ht.1]) hp (h7 ▸ h6)
      exact key ⟨(i, 1, a' i j), .inr ⟨rfl, hm, j, rfl⟩⟩ hx h7
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ hj
  · have h1 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K q) (C := 4)
      (hK q).measure_lt_top (f := fun z => φ (F q.1 z).1 (F q.1 z).2 *
        √(‖H q.1 z‖ ^ 2 * ‖H' q.1 z‖ ^ 2 - inner ℝ (H q.1 z) (H' q.1 z) ^ 2)) fun z hz => by
      obtain ⟨-, -, -, h1, h2⟩ := hH q.1 z (hK₀W q hz.1)
      obtain ⟨h3, h4⟩ := hφ1 (F q.1 z).1 (F q.1 z).2
      rw [Real.norm_of_nonneg (mul_nonneg h3 (Real.sqrt_nonneg _))]
      refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) h4).trans ((Real.sqrt_le_sqrt
        (sub_le_self _ (sq_nonneg _))).trans ?_)
      rw [← mul_pow, Real.sqrt_sq (by positivity)]
      nlinarith [norm_nonneg (H q.1 z), norm_nonneg (H' q.1 z)]
    refine (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    refine (measureReal_mono (inter_subset_left.trans (hK₀b q)) ?_).trans_eq
      (Measure.addHaar_real_closedBall_center _ _ _)
    exact (isCompact_closedBall _ _).measure_lt_top.ne

end SeibergWitten.VortexEnd
