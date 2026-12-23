/-
The surfaces of regular holomorphic discs are rigid.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClockChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.JoinedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFunctions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtEnds

/-!
# The surfaces of discs are rigid

Solutions of the Seiberg-Witten equations near the surface of a regular holomorphic disc are
determined by finitely many clocks. We show that the surface has the geometric properties that are
needed for this: its clocks lie in coordinates along its sheets, it is connected, and near the short
orbit its sheets are stable.

## Main results

* `SeibergWitten.HeegaardPlug.eventually_exists_ball`: the clocks of a disc lie between the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.isRigidSurface`
-/

open Complex EmbeddedContact Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open Metric Set SeibergWitten.VortexEnd SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A clock of a disc lies between the pages, if the strip is only a little narrower. -/
theorem eventually_exists_ball {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {q : ℂ → SymmetricProductSpace S g} {K : Set S} (Q : StripClock q K) {ε : ℝ}
    (hε : ε ∈ Ioo 0 (1 / 4)) :
    ∀ᶠ μ in 𝓝[>] 0, ∃ z, ∃ s > 0, tsupport Q.re ×ℂ tsupport Q.im ⊆ ball z s ∧
      ∀ ζ ∈ closedBall z (2 * s), (ζ.re ∈ Ioo 0 1 ∧
        q ζ ∈ onePoint Q.chart Q.center Q.radius g ∧
        ‖coordinate Q.chart Q.center Q.radius (q ζ)‖ < Q.radius / 8) ∧
          (1 - 2 * ε + 2 * μ) * ζ.re + (ε - μ) ∈ Ioo ε (1 - ε) := by
  obtain ⟨z, s, hs, h1, h2⟩ := Q.isStripClock.exists_subset_ball
  have h3 (r : ℝ) (hr : |r| ≤ 2 * s) : z.re + r ∈ Ioo 0 1 := by
    have h3 := (h2 (z + r) (by simpa using hr)).1
    rwa [add_re, ofReal_re] at h3
  have h4 := h3 (2 * s) (by rw [abs_of_pos (by positivity)])
  have h5 := h3 (-(2 * s)) (by rw [abs_neg, abs_of_pos (by positivity)])
  filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min h5.1 (sub_pos.2 h4.2)))] with μ hμ
  refine ⟨z, s, hs, h1, fun ζ hζ => ⟨h2 ζ hζ, ?_⟩⟩
  have h6 := abs_le.1 ((abs_re_le_norm (ζ - z)).trans (mem_closedBall_iff_norm.1 hζ))
  rw [sub_re] at h6
  have h7 := min_le_left (z.re + -(2 * s)) (1 - (z.re + 2 * s))
  have h8 := min_le_right (z.re + -(2 * s)) (1 - (z.re + 2 * s))
  have h9 := (h2 ζ hζ).1
  constructor <;> nlinarith [hμ.1, hμ.2, hε.1, hε.2, h9.1, h9.2]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {x y z : SymmetricProductSpace S g} {f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {k m n : ℕ}

/-- **The surface of a regular disc is rigid**, up to its clocks. -/
theorem AlignedField.RigidSurface.isRigidSurface
    (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm f (ζ.re, ζ.im)) u G₁ G₂ z k m n δ₁ η₁)
    (hD : IsPlugDiagram a b c T) (hℓ : 0 < ℓ) (hμ : 0 < μ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 2))
    (hB : H.radius 1 < B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page x ∉ A ∧ F.toExactField.IsProductAt F.height F.page x)
    (hFR : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ R.still.domain)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
    (hu : ∀ y ∈ F.short.image F.short.radius, direction N.isFrame u y = ![-1, 0, 0])
    (hf : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y f)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) f)
    (hfc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)
    (hfin : {ζ ∈ verticalStrip 0 1 | c.symm 0 ∈ points (stripForm f (ζ.re, ζ.im))}.Finite)
    (hm : m = k + {ζ : ℂ | ζ.re ∈ Icc ε (1 - ε) ∧
      c.symm 0 ∈ points (narrowDisc ε μ (fun ζ => stripForm f (ζ.re, ζ.im)) ζ)}.ncard)
    (hmT : m ≤ T)
    {Q : Fin n → StripClock (fun ζ => stripForm f (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)}
    (hQ : R.HasClocks Q)
    (hQμ : ∀ i, ∃ z, ∃ s > 0, tsupport (Q i).re ×ℂ tsupport (Q i).im ⊆ ball z s ∧
      ∀ ζ ∈ closedBall z (2 * s), (ζ.re ∈ Ioo 0 1 ∧
        stripForm f (ζ.re, ζ.im) ∈ onePoint (Q i).chart (Q i).center (Q i).radius g ∧
        ‖coordinate (Q i).chart (Q i).center (Q i).radius (stripForm f (ζ.re, ζ.im))‖ <
          (Q i).radius / 8) ∧ (1 - 2 * ε + 2 * μ) * ζ.re + (ε - μ) ∈ Ioo ε (1 - ε)) :
    R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
      (fun _ => m) (fun _ => F.short.rotation 0) R.ends
      (N.surface (fun ζ => stripForm f (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test := by
  have hG := R.isGuided
  have hFA (x) (hx : x ∈ F.page.source) (hx2 : x.2 ∈ Ioo (1 + ε) (2 - ε)) := (hF x hx hx2).1
  have hB0 : H.radius 0 < B := (H.strictMono_radius one_pos).trans hB
  have hl0 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  obtain ⟨l, hl, hc⟩ := R.exists_isRayChart
  have hends (y : M) (hy : y ∈ R.ends) : y ∈ R.still.domain :=
    (R.still.carrier_subset (interior_subset (R.hasSurface.subset_interior hy))).imp
      (fun h => interior_subset h) fun h => iUnion_mono (fun j => image_mono subset_closure) h
  have hshort (x : S × ℝ) (hx : x ∈ F.page.source) (t : ℝ) : F.short (t, 0) ≠ F.page x :=
    fun ht => exp_ne_zero _ ((F.winding_page x hx).symm.trans ((F.winding_eq_zero_iff _).2
      ⟨t, ht.symm⟩))
  refine
    { isInvertible := R.isInvertibleWith.isInvertible
      exists_end := fun ς => ?_
      exists_isAxisChart := fun i => ?_
      exists_length_eq := fun j => (hc j).isCubic (zeroSign_eq j) hμ hl.1 (by norm_num)
        H.isRayProfile.eventually_eq
      exists_isPreconnected := fun ε' hε' => ⟨0, fun s x _ hx A' hA' hA'R => ?_⟩
      ne_core := fun p hp _ t h =>
        hG.ne_short_of_mem_surface hD.lt hD.irrational hμ hd hB0 hε.1 hp t h.symm
      exists_isStableTube := fun _ => ?_ }
  · obtain ⟨v', μ', σ', L, h1, h2, h3⟩ := R.hasSurface.exists_end hn hn1 ς
    exact ⟨v', μ', σ', _, L, h1, h2, h3, (R.isInvertibleWith_end ς v' σ' h1).isInvertible⟩
  · obtain ⟨z, s, hs, hQs, hz⟩ := hQμ i
    have hQi := (Q i).isStripClock
    obtain ⟨K', Ψ, D, hDc, hDp, hΨD, hΨ, h1⟩ := hG.exists_isAxisChart hμ hd hB0 hε hF
      (fun ζ hζ => contMDiffAt_stripForm hJ hζ) hQi.mem_maximalAtlas hQi.closedBall_subset
      hQi.disjoint hs (fun ζ hζ => (hz ζ hζ).1) fun ζ hζ => (hz ζ hζ).2
    have hDR (y : M) (hy : y ∈ D) : y ∉ R.still.domain := by
      obtain ⟨x, hx, hx2, -, rfl⟩ := hDp y hy
      exact hFR x hx hx2
    obtain ⟨θ, hθ, hθQ⟩ := (hQ i).2
    have hsupp : tsupport (R.weight i) ×ˢ tsupport (R.test i) ⊆ Ψ '' ball 0 1 := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      rw [hθ] at hy
      obtain ⟨x, hx, rfl⟩ := F.tsupport_indicator_subset _ (tsupport_smul_subset_left _ _ hy)
      rw [(hQ i).1] at ht
      have h2 : t / (1 - 2 * ε + 2 * μ) ∈ tsupport (Q i).im :=
        tsupport_comp_subset_preimage (Q i).im (f := fun t => t / (1 - 2 * ε + 2 * μ))
          (by fun_prop) ht
      have h3 : x ∈ (fun x : S × ℝ => (2 - x.2 - ε + μ) / (1 - 2 * ε + 2 * μ)) ⁻¹'
          tsupport (Q i).re ∩ Prod.fst ⁻¹' tsupport (Q i).weight := by
        refine closure_minimal (fun x hx => ?_) (((isClosed_tsupport _).preimage
          (by fun_prop)).inter ((isClosed_tsupport _).preimage continuous_fst)) hx
        rw [Function.mem_support, ← Prod.mk.eta (p := x), hθQ, mul_assoc] at hx
        have h3 := right_ne_zero_of_mul hx
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul h3),
          subset_tsupport _ (right_ne_zero_of_mul h3)⟩
      obtain ⟨w, hw, h4⟩ := (Q i).tsupport_subset h3.2
      have h5 := hΨ ⟨_, _⟩ (hQs ⟨h3.1, h2⟩) w hw
      simp only [mul_div_cancel₀ _ hl0.ne', h4] at h5
      rwa [show 2 - (2 - x.2 - ε + μ + (ε - μ)) = x.2 by ring] at h5
    refine ⟨K', Ψ, _, D, h1 (fun t y hy => ?_) fun p hp => ?_, hDc,
      fun y hy => ⟨fun h => (hDR y hy h).elim, fun _ t ht => ?_⟩, hΨD, fun p _ x => ?_, hsupp,
      disjoint_left.2 fun y hy => ?_⟩
    · obtain ⟨x, hx, hx2, -, rfl⟩ := hDp y hy
      obtain ⟨h2, h3, -⟩ := (hG.field_eq_page hB0 hFA hx hx2).self_of_nhds
      have h4 := R.isFilled t
      have h5 := h4.field_eq (F.page x) fun h => hDR _ hy (hends _ h)
      rw [h2 t] at h5
      have h6 := congrArg (fun v => v ⬝ᵥ v) h5
      simp only [smul_dotProduct, dotProduct_smul, h4.dotProduct_self, h3, smul_eq_mul,
        mul_one] at h6
      have h7 : R.length t (F.page x) = 1 := by nlinarith [h4.pos (F.page x)]
      rw [StillSet.unitField, if_neg (hDR _ hy), h5, h7, one_smul]
    · exact ⟨fun h => h.elim And.left fun ⟨j, t, h, _, h2⟩ => absurd
        (.inr (mem_iUnion.2 ⟨j, _, subset_closure h, h2⟩)) (hDR _ hp),
        fun h => .inl ⟨h, fun h => hDR _ hp (hends _ h)⟩⟩
    · obtain ⟨x, hx, -, -, rfl⟩ := hDp y hy
      exact hshort x hx t ht
    · change ‖I • x - I • x‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · obtain ⟨t, ht⟩ : ∃ t, R.weight i t ≠ 0 := by
        by_contra! h
        refine R.clockField_ne_zero i (funext₂ fun t y => ?_)
        rw [clockField, h t, mul_zero, zero_smul]
        rfl
      obtain ⟨p, hp, h2⟩ := hsupp (show (t, y) ∈ _ from ⟨subset_tsupport _ ht, hy⟩)
      have h3 := (hΨD (ball_subset_ball one_le_two hp)).2
      rw [h2] at h3
      exact hDR y h3
  · have hq : ContinuousOn (fun ζ : ℂ => stripForm f (ζ.re, ζ.im)) (verticalStrip 0 1) :=
      (StripDisc.continuousOn_stripForm f).comp (continuous_re.prodMk continuous_im).continuousOn
        fun ζ hζ => ⟨Ioo_subset_Icc_self hζ, trivial⟩
    obtain ⟨W, -, hW, hWs⟩ := R.exists_isOpen
    obtain ⟨A₁, h1, h2, h3⟩ := hG.exists_isPreconnected_still (V := R.ends)
      (by linarith [hD.lt]) hℓ hμ hε hd hB hFA hq hfin (hD.exists_forall_notMem hf) (by norm_num)
      hc hl.2.le (fun p hp hpV => by
        obtain ⟨j, t, h1, h2, h3⟩ :=
          hWs p hp (hW (interior_subset (R.hasSurface.subset_interior hpV)))
        obtain ⟨r, hr, -, h4⟩ := (hc j).exists_spacePoint_eq H.isRayProfile hμ h1 h2
        exact ⟨j, r, hr, h4.trans h3⟩)
      (fun y _ hy => AlignedField.exists_handle_eq ((H.le_radius 0 le_rfl).trans_lt hB0)
        (R.still_field_eq ▸ hy)) R.frame_eq R.radius_pos R.radius_le hx A' hA' hA'R
    refine ⟨A₁, h1, h2, fun p hp hpA => ?_⟩
    obtain ⟨C', h4, h5, h6, h7⟩ := h3 p (hp.elim And.left fun ⟨j, t, h4, h5, h6⟩ => by
      obtain ⟨r, hr, -, h7⟩ := (hc j).exists_spacePoint_eq H.isRayProfile hμ h4 h5.le
      exact .inr ⟨j, r, ⟨hr.1, (hr.2.trans hl.2).le⟩, h7.trans h6⟩) hpA
    exact ⟨C', h4, h5, h6, .inl h7⟩
  · have h1 := hG.exists_isStableTube hD hℓ hμ hd hε hB0 hf hJ hfc R.frame_eq hu R.radius_pos
      R.radius_le (k := k)
    simp only at h1
    obtain ⟨S₁, r, a', h2, h3, h4, h5⟩ := h1 (hm ▸ hmT)
    obtain ⟨i₀, hi₀⟩ := F.short_rotation
    exact ⟨S₁, r, _, 0, a', Fin.elim0, ⟨rfl, hm⟩,
      fun t => ⟨(hi₀ t).trans (hi₀ 0).symm, F.short_shear t⟩, h2 _, h3,
      fun c hc => ⟨h4 c hc, fun j => j.elim0⟩, fun c x hc hx => ⟨(h5 c x hc hx).1,
        iff_of_false (h5 c x hc hx).2 fun ⟨j, _⟩ => j.elim0⟩⟩

end SeibergWitten.HeegaardPlug
