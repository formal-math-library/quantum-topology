/-
The curve of the lines at rest, carried to the next field at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineInHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlidingCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.CarriedZeros

/-!
# Carried curves of lines at rest

A full turn of a handle carries a field with lines at rest to another one. It carries the wide curve
of these lines, too. In the neck of the handle the lines make one turn less than before, and all
else stays.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.carried`
-/

open Complex Filter FloerAnalysis.GenericCurves HeegaardFloer Manifold Matrix Metric
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ}

/-- The zeros of a carried curve, with the frames of their normal planes. -/
private theorem curve_eq {e e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    {u u' : (y : M) → TangentSpace (𝓡 3) y} {R : FrameTurn M} (hR : R.Carries he u he' u')
    {X : WideCurve M g} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} {p q : E}
    (hf : ContinuousAt f p) (h : ∀ᶠ y in 𝓝 p, R.map (f y) = f (y + (q - p))) {z : ℂ}
    {D : EuclideanSpace ℂ (Fin g) → E} (h0 : X.σ 0 (f q) = 0) (hπ : X.π (0, f q) = z)
    (hL : ∀ b, X.L (0, f q) b = fderiv ℝ (fun y => X.σ 0 (f y)) q (D b)) :
    (R.curve X).σ 0 (f p) = 0 ∧ (R.curve X).π (0, f p) = z ∧ ∀ b, (R.curve X).L (0, f p) b =
      fderiv ℝ (fun y => (R.curve X).σ 0 (f y)) p (D b) := by
  have h1 := h.self_of_nhds
  have h2 := hR.fderiv_spinor hf h (σ := X.σ) (t := 0) (by rwa [add_sub_cancel])
  rw [fderiv_comp_add_right (f := fun y => X.σ 0 (f y)), add_sub_cancel] at h2
  rw [add_sub_cancel] at h1
  refine ⟨?_, ?_, fun b => ?_⟩
  · change R.turn _ (X.σ 0 (R.map (f p))) = 0
    rw [h1, h0, map_zero]
  · change X.π (0, R.map (f p)) = z
    rw [h1, hπ]
  · change R.turn (f p) (X.L (0, R.map (f p)) b) = fderiv ℝ (fun y => R.spinor X.σ 0 (f y)) p (D b)
    rw [h2, h1, hL]
    rfl

/-- The field of a copy in terms of the field. -/
private theorem ExactField.IsCopy.field_eq {o : Manifold.Orientation (𝓡 3) M} {G G' : ExactField o}
    {R : FrameTurn M} (hG : G'.IsCopy G R.map) {u u' : (y : M) → TangentSpace (𝓡 3) y}
    (hR : R.Carries G.isFrame u G'.isFrame u') (y : M) :
    G'.field y = R.matrix y *ᵥ G.field (R.map y) := by
  have h1 : ∑ k, (G'.field y ᵥ* R.matrix y) k • G.frame k (R.map y) =
      ∑ k, G.field (R.map y) k • G.frame k (R.map y) := by
    refine Eq.trans ?_ (hG.mfderiv_field y)
    refine .trans ?_ (map_sum (mfderiv (𝓡 3) (𝓡 3) R.map y) _ _).symm
    simp only [vecMul, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      .trans ?_ (map_smul (mfderiv (𝓡 3) (𝓡 3) R.map y) _ _).symm
    rw [hR.mfderiv_frame, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_smul _ _ _
  have h2 : G'.field y ᵥ* R.matrix y = G.field (R.map y) := funext fun k => sub_eq_zero.1 <|
    Fintype.linearIndependent_iff.1 (G.isFrame.linearIndependent (mem_univ (R.map y)))
      (fun k => (G'.field y ᵥ* R.matrix y) k - G.field (R.map y) k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]) k
  rw [← h2, ← mulVec_transpose, mulVec_mulVec, hR.mul_transpose, one_mulVec]

variable [TopologicalSpace S] [ChartedSpace ℂ S] {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B} {j : Fin g ⊕ Fin g} {φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {C : Set (EuclideanSpace ℝ (Fin 3))}

/-- The diffeomorphism rests near the points off its support. -/
private theorem eventually_map_eq [T2Space M] (hCB : C ⊆ ball 0 B) (hC : IsCompact C)
    (hφ : ∀ y ∉ N.handle j '' C, φ y = y) {y : M} (hy : y ∉ N.handle j '' C) :
    ∀ᶠ q in 𝓝 y, φ q = q :=
  ((hC.image_of_continuousOn ((N.handle j).continuousOn.mono
    (hCB.trans_eq (N.isScaled j).source_eq.symm))).isClosed.isOpen_compl.eventually_mem hy).mono hφ

/-- The pages do not meet the handles. -/
private theorem page_notMem_image (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) (hCB : C ⊆ ball 0 B)
    {p : S} (hp : p ≠ c.symm 0) {t : ℝ} (ht : t ∈ Icc (1 + ε) (2 - ε)) :
    F.page (p, t) ∉ N.handle j '' C := by
  rintro ⟨q, hq, hqp⟩
  have h1 : (p, t) ∈ F.page.source := PlugField.mem_page_source_of_mem_Ioo hp
    ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩
  rw [← closure_Ioo (by linarith [hε.2])] at ht
  obtain ⟨t', ht', ht1⟩ := mem_closure_iff.1 ht _ ((F.page.isOpen_inter_preimage
    (N.handle j).open_target).preimage (Continuous.prodMk_right p)) ⟨h1, mem_preimage.2 (hqp ▸
      (N.handle j).map_source ((N.isScaled j).source_eq.ge (hCB hq)))⟩
  exact hF _ ht'.1 ht1 (N.handle_subset j ht'.2)

/-- The lines of other handles. -/
private theorem line_notMem_image (hδ : 0 < δ) (hCB : C ⊆ ball 0 B) {k : Fin g ⊕ Fin g}
    (hk : k ≠ j) (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay k)) :
    N.line k (x, t) ∉ N.handle j '' C := by
  rintro ⟨q, hq, hqp⟩
  exact disjoint_left.1 (N.disjoint hk) (.inr ⟨(x, t), ⟨⟨by linarith [ht.1], ht.2⟩,
    by simpa using mul_pos hδ (Real.exp_pos _)⟩, rfl⟩) (.inl (hqp ▸ (N.handle j).map_source
      ((N.isScaled j).source_eq.ge (hCB hq))))

/-- The axes of the handles. -/
private theorem axis_notMem_image (hB : H.radius 0 < B) (hCB : C ⊆ ball 0 B)
    (hC : ∀ p ∈ C, p 2 = 0 → H.radius 1 ≤ ‖p‖) (k : Fin g ⊕ Fin g) {r : ℝ}
    (hr : r ∈ Icc 0 (H.radius 0)) : N.handle k (spacePoint (r, 0)) ∉ N.handle j '' C := by
  rintro ⟨q, hq, hqp⟩
  have hs (j) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ ball 0 B) : q ∈ (N.handle j).source :=
    (N.isScaled j).source_eq.ge hq
  have h1 : ‖spacePoint (r, 0)‖ = r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hr.1, norm_spacePoint_sq, norm_real, Real.norm_of_nonneg hr.1]
    simp
  have h2 : spacePoint (r, 0) ∈ ball 0 B := mem_ball_zero_iff.2 (h1.trans_lt (hr.2.trans_lt hB))
  obtain rfl | hk := eq_or_ne k j
  · obtain rfl := (N.handle k).injOn (hs k (hCB hq)) (hs k h2) hqp
    exact (h1 ▸ hC _ hq rfl).not_gt (hr.2.trans_lt (H.strictMono_radius one_pos))
  · exact disjoint_left.1 (N.disjoint hk) (.inl ((N.handle k).map_source (hs k h2)))
      (.inl (hqp ▸ (N.handle j).map_source (hs j (hCB hq))))

/-- Behind the neck the turn is complete. -/
private theorem neckStep_eq_one (hd : 2 < d) {t : ℝ} (ht : d ≤ t) : neckStep d t = 1 :=
  Real.smoothTransition.one_of_one_le <| by
    rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
    linarith

/-- The lines in the neck of their handle. -/
private theorem eventually_line_eq_neck (hμ : 0 < μ) (x : ℝ) {t : ℝ} (ht : t < N.delay j)
    (hB : H.radius ((N.delay j - t) / μ) < B) : ∀ᶠ z in 𝓝 (x : ℂ), N.line j (z, t) =
      N.neck j (⟨z.re, zeroSign j * z.im / μ ^ 2⟩, (N.delay j - t) / μ) := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have h0 := div_pos (sub_pos.2 ht) hμ
  set t' := (N.delay j - t) / μ with ht'
  set ζ : ℂ → ℂ := fun z => ⟨z.re, zeroSign j * z.im / μ ^ 2⟩
  have h1 : Continuous ζ := by
    simp only [ζ, mk_eq_add_mul_I]
    fun_prop
  have h2 : ζ x = x := Complex.ext rfl (by simp [ζ])
  have h3 : ContinuousAt (fun z => neckPoint w H.radius (ζ z, t')) (x : ℂ) :=
    ContinuousAt.comp (f := fun z => (ζ z, t')) (contDiffAt_neckPoint w H.contDiff_radius
      (H.radius_pos h0.le).ne').continuousAt (by fun_prop)
  have h4 : ∀ᶠ z in 𝓝 (x : ℂ), neckPoint w H.radius (ζ z, t') ∈ ball 0 B :=
    h3.eventually_mem (isOpen_ball.mem_nhds (by
      rwa [h2, mem_ball_zero_iff, H.norm_neckPoint_ofReal x h0.le]))
  have h5 : ∀ᶠ z in 𝓝 (x : ℂ), |(ζ z).im| < H.stretch t' ^ 2 :=
    (by fun_prop : ContinuousAt (fun z => |(ζ z).im|) (x : ℂ)).eventually_lt_const
      (by simpa [h2] using pow_pos (H.stretch_pos t') 2)
  filter_upwards [h4, h5] with z hz hz'
  rw [neck, ← N.line_eq_handle j (ζ z) t' h0 hz' hz]
  congr 1
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [ζ, ← ofReal_pow]
  · have h6 : zeroSign j * μ ^ 2 * (zeroSign j * z.im / μ ^ 2) = z.im := by
      field_simp
      linear_combination z.im * hσ
    simpa [ζ, ← ofReal_pow, ← ofReal_mul, ← ofReal_div] using h6.symm
  · rw [ht']
    field_simp
    ring

/-- **The lines of the turned handle.** -/
private theorem eventually_map_line [T2Space M] (hμ : 0 < μ) (hδ : 0 < δ) (hd : 2 < d)
    (hB : H.radius d < B) (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0)
    (hneck : ∃ κ > 0, ∀ (z : ℂ) (t : ℝ), t ∈ Ioo 0 d → |z.im| ≤ κ →
      φ (N.neck j (z, t)) = N.neck j (z + (w * neckStep d t : ℝ), t))
    (hCB : C ⊆ ball 0 B) (hC : IsCompact C)
    (hC' : ∀ p ∈ C, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (d - 1)) (hφ : ∀ y ∉ N.handle j '' C, φ y = y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) : ∀ᶠ z in 𝓝 (x : ℂ), φ (N.line j (z, t)) =
      N.line j (z + (w * neckStep d ((N.delay j - t) / μ) : ℝ), t) := by
  have h0 := div_pos (sub_pos.2 ht.2) hμ
  obtain h | h := lt_or_ge ((N.delay j - t) / μ) d
  · obtain ⟨κ, hκ, h1⟩ := hneck
    have h2 := (H.strictMono_radius h).trans hB
    set a : ℝ := w * neckStep d ((N.delay j - t) / μ)
    have h3 : Tendsto (fun z : ℂ => z + a) (𝓝 x) (𝓝 (x + a : ℝ)) :=
      (by fun_prop : Continuous fun z : ℂ => z + a).tendsto' _ _ (ofReal_add x a).symm
    have h4 : ∀ᶠ z in 𝓝 (x : ℂ), |zeroSign j * z.im / μ ^ 2| < κ :=
      (by fun_prop : ContinuousAt (fun z : ℂ => |zeroSign j * z.im / μ ^ 2|) x).eventually_lt_const
        (by simpa using hκ)
    filter_upwards [N.eventually_line_eq_neck hμ x ht.2 h2,
      h3.eventually (N.eventually_line_eq_neck hμ (x + a) ht.2 h2), h4] with z hz hz' hz1
    rw [hz, hz', h1 _ _ ⟨h0, h⟩ hz1.le]
    congr 2
    exact Complex.ext (by simp [a]) (by simp)
  · have h1 := neckStep_eq_one hd h
    have h2 : N.line j (x, t) ∉ N.handle j '' C := by
      rintro ⟨p, hp, hpx⟩
      have h2 := hline p (hCB hp) x t ht hpx.symm
      have h3 : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, h2]
        simp
      have h4 := hC' p hp
      have h5 := N.eq_neckPoint hμ hδ j (hCB hp) h2 (h3.trans_le (h4.trans
        (H.strictMono_radius.monotone (by linarith)))) ht hpx.symm
      rw [← h3, h5, H.norm_neckPoint_ofReal x h0.le] at h4
      linarith [H.strictMono_radius.le_iff_le.1 h4]
    have h3 : ∀ᶠ z in 𝓝 (x : ℂ), (z, t) ∈ lineDomain δ μ (-δ) (N.delay j) :=
      ((isOpen_lineDomain δ μ (-δ) (N.delay j)).preimage (Continuous.prodMk_left t)).mem_nhds
        ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩
    have h4 : ContinuousAt (fun z : ℂ => N.line j (z, t)) x :=
      ContinuousAt.comp (f := fun z : ℂ => (z, t))
        ((N.isLineStrip j).contMDiffAt _ h3.self_of_nhds).continuousAt (by fun_prop)
    filter_upwards [h4.eventually (eventually_map_eq hCB hC hφ h2), h3] with z hz hz'
    rw [hz, h1, mul_one]
    exact ((N.isLineStrip j).eq_iff _ (z + w, t) hz' ⟨hz'.1, by simpa using hz'.2⟩).2 ⟨1, by simp⟩

/-- The quarter turns behind the edge do not see the turn of the handle. -/
private theorem eventually_turn_eq {δ' : ℝ} (hν : IsSqueeze w δ' (P j) (ν j)) (hμ : 0 < μ)
    (hd : 2 < d) (x : ℂ) (t : ℝ) : (fun p : ℂ × ℝ => N.turn j (p + (((w * neckStep d
      ((N.delay j - t) / μ) : ℝ) : ℂ), 0))) =ᶠ[𝓝 (x, t)] N.turn j := by
  obtain h | h := lt_or_ge μ t
  · filter_upwards [continuousAt_snd.eventually_const_lt h] with p hp
    simp [turn, stripTurn, hp.not_gt]
  · have h1 : neckStep d ((N.delay j - t) / μ) = 1 := neckStep_eq_one hd <| by
      rw [le_div_iff₀ hμ]
      nlinarith [N.lt_delay j]
    refine .of_forall fun p => ?_
    simp [h1, turn, stripTurn, hν.add_period]

/-- The points of the axes on the wide strip. -/
private theorem point_mem_Icc [T2Space M] [RiemannSurface S] {s : FineScale w d}
    (hs : 156 ≤ s.room) (hw : 0 < w) (hd : 2 < d) (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 2))
    (hH : H.radius = s.handle.radius) {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioc (N.rayPlace s s.strip j - 4 * μ) (N.axisPlace 0 j)) :
    (s.axis o ι a b c T L j).point (N.neckTime j z) ∈ Icc 0 (H.radius 0) := by
  have hA := (s.isCommon_axis hs hw hd o ι a b c T L).2 j
  have h1 := s.hasLongRay_strip hs
  have h2 : 90 ≤ s.strip := by
    rw [FineScale.strip]
    linarith [s.hasLongRay.one_le]
  have h3 : s.strip ≤ s.handle.tubeLength - 1 / 2 := by linarith [h1.lt, h1.add_le_tubeLength]
  have h4 := N.point_rayPlace (s := s) hs hw hd hε.2 hμ.ne' h3 j
  constructor
  · have h5 : (N.delay j + (1 - 2 * ε) * N.rayPlace s s.strip j) / μ - 4 ≤ N.neckTime j z := by
      rw [neckTime, div_sub' hμ.ne', div_le_div_iff_of_pos_right hμ]
      nlinarith [hz.1, hε.1, hε.2]
    refine le_trans ?_ (hA.strictMono.monotone h5)
    rw [(hA.ray (.refl _ _ _) _ (h4.trans_le h3)).2.2.2 _ (by linarith), h4]
    linarith
  · rw [hH, ← hA.point_zero]
    refine hA.strictMono.monotone (div_nonpos_of_nonpos_of_nonneg ?_ hμ.le)
    have h5 := hz.2
    rw [axisPlace, Pi.zero_apply, mul_zero, zero_sub, le_div_iff₀ (by linarith [hε.2])] at h5
    linarith

end AlignedField

variable [RiemannSurface S] [Nonempty S] {N : AlignedField F A H P ν ε δ μ B} {s : FineScale w d}
  {G G' : ExactField o} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
  {X : WideCurve M g} {j : Fin g ⊕ Fin g} {Φ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {R : FrameTurn M}
  {u u' : (y : M) → TangentSpace (𝓡 3) y}

/-- **The carried curve of the lines at rest** is the curve of the lines at rest of the copy `G'` of
the field. In the neck of the handle that is turned the lines make one turn less. -/
theorem AlignedField.IsStillCurve.carried [T2Space M] (hX : N.IsStillCurve s G x W ξ h X)
    (hμ : 0 < μ) (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2)) (hw : 0 < w) (hd : 2 < d)
    (hB : H.radius d < B) (hs : 156 ≤ s.room) (hH : H.radius = s.handle.radius)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {δ' : ℝ} (hδ' : 0 < δ')
    (hP : IsCollar (range (Sum.elim a b j)) w δ' (P j) ∧ IsSqueeze w δ' (P j) (ν j))
    (hx : c.symm 0 ∉ points x) (hΦ : N.IsFullTurn j Φ Θ) (hG : G'.IsCopy G (Φ 1))
    (hR : R.Carries G.isFrame u G'.isFrame u') (hRΦ : R.map = Φ 1) :
    N.IsStillCurve s G' x W (Function.update ξ j fun t =>
      ξ j t - w * neckStep d ((N.delay j - t) / μ)) h (R.curve X) := by
  have hneck := hΦ.turn_neck
  obtain ⟨C, hCB, hC, hC1, hCΦ⟩ := hΦ.exists_isCompact
  rw [← hRΦ] at hneck hCΦ hG
  have hrest {y : M} (hy : y ∉ N.handle j '' C) : ∀ᶠ q in 𝓝 y, R.map q = q :=
    eventually_map_eq hCB hC hCΦ hy
  have hturn (r : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (N.delay j)) :=
    eventually_map_line hμ hδ hd hB hline hneck hCB hC (fun p hp => (hC1 p hp).1) hCΦ r ht
  have hB₀ : H.radius 0 < B := (H.strictMono_radius (by linarith)).trans hB
  have hc₁ : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hpage {z : ℝ} (hz : z ∈ Icc 0 1) :
      2 - (ε + (1 - 2 * ε) * z : ℂ).re ∈ Icc (1 + ε) (2 - ε) := by
    have h1 : (ε + (1 - 2 * ε) * z : ℂ).re = ε + (1 - 2 * ε) * z := by simp
    rw [h1]
    constructor <;> nlinarith [hz.1, hz.2]
  have hplace {k : Fin g ⊕ Fin g} {r : ℝ} (hr : r ∈ Ioo (N.axisPlace 0 k) 0) :
      -(1 - 2 * ε) * r ∈ Ioo 0 (N.delay k) := by
    have h1 : -N.delay k / (1 - 2 * ε) < r := by simpa [axisPlace] using hr.1
    rw [div_lt_iff₀ hc₁] at h1
    exact ⟨by nlinarith [hr.2], by linarith⟩
  have hzero {y : M} (h0 : R.turn y (X.σ 0 (R.map y)) = 0) : X.σ 0 (R.map y) = 0 := by
    rwa [← norm_eq_zero, hR.norm_turn, norm_eq_zero] at h0
  have hslope {y : M} (hL : R.turn y ∘L X.L (0, R.map y) ≠ 0 ∨ R.turn y ∘L X.L' (0, R.map y) ≠ 0) :
      X.L (0, R.map y) ≠ 0 ∨ X.L' (0, R.map y) ≠ 0 :=
    hL.imp (fun h h' => h (by rw [h', ContinuousLinearMap.comp_zero])) fun h h' =>
      h (by rw [h', ContinuousLinearMap.comp_zero])
  exact {
    contDiffOn k := by
      obtain rfl | hk := eq_or_ne k j
      · rw [Function.update_self]
        exact (hX.contDiffOn k).sub (contDiff_const.mul ((contDiff_neckStep d).comp
          ((contDiff_const.sub contDiff_id).div_const μ))).contDiffOn
      · rw [Function.update_of_ne hk]
        exact hX.contDiffOn k
    mem_points k := by
      obtain rfl | hk := eq_or_ne k j
      · rw [Function.update_self, neckStep_eq_one hd (by
          rw [sub_zero, le_div_iff₀ hμ]
          nlinarith [N.lt_delay k]), mul_one, (hP.1.eq_iff _ (ξ k 0) (by simpa) (by simpa)).2
            ⟨1, by simp⟩]
        exact hX.mem_points k
      · rw [Function.update_of_ne hk]
        exact hX.mem_points k
    eventually_eq_zero k := by
      obtain rfl | hk := eq_or_ne k j
      · rw [Function.update_self]
        have h1 : ∀ᶠ t in 𝓝 (N.delay k), 5 * ((N.delay k - t) / μ) / d < 2 :=
          (by fun_prop : ContinuousAt (fun t => 5 * ((N.delay k - t) / μ) / d)
            (N.delay k)).eventually_lt_const (by simp)
        filter_upwards [hX.eventually_eq_zero k, nhdsWithin_le_nhds h1] with t ht ht'
        rw [ht, neckStep, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]
      · rw [Function.update_of_ne hk]
        exact hX.eventually_eq_zero k
    pos := hX.pos
    page z hz φ hφ y r hy hx' := by
      intro f y₀
      obtain ⟨h1, h2, h3⟩ := hX.page z hz hφ hy hx'
      obtain ⟨t, ht, hφs, hr, -⟩ := exists_points_eq_cons_coordinate hx' rfl
      have hp : φ.symm y₀ ∈ points x := ht ▸ Multiset.mem_cons_self _ _
      have hy₀ : φ (φ.symm y₀) = y₀ := by
        have h4 : coordinate φ y r x = φ (φ.symm y₀) - y := coordinate_eq_of_mem hx' hp hφs hr
        rw [eq_sub_iff_add_eq'] at h4
        exact h4.symm
      have hf : ContinuousAt f y₀ :=
        ContinuousAt.comp (f := fun y => (φ.symm y, 2 - (ε + (1 - 2 * ε) * z : ℂ).re))
          (F.page.continuousAt (PlugField.mem_page_source_of_mem_Ioo (fun h => hx (h ▸ hp))
            ⟨by linarith [(hpage hz).1, hε.1], by linarith [(hpage hz).2, hε.1]⟩))
          ((φ.continuousAt_symm (hy₀ ▸ φ.map_source hφs)).prodMk continuousAt_const)
      exact curve_eq hR hf ((hf.eventually (hrest (page_notMem_image hε hF hCB
        (fun h => hx (h ▸ hp)) (hpage hz)))).mono fun q hq => by rw [sub_self, add_zero, hq])
          h1 h2 h3
    line k z hz := by
      intro i c₁ p t f
      have ht : t ∈ Ioo 0 (N.delay k) := hplace hz
      have hf (r : ℝ) : ContinuousAt f r :=
        ContinuousAt.comp (f := fun y : ℂ => (y, t)) ((N.isLineStrip k).contMDiffAt (r, t)
          ⟨⟨by linarith [ht.1], ht.2⟩, by simpa using mul_pos hδ (Real.exp_pos _)⟩).continuousAt
            (by fun_prop)
      obtain ⟨h1, h2, h3, h4⟩ := hX.line k z hz
      obtain rfl | hk := eq_or_ne k j
      · simp only [Function.update_self]
        set r : ℝ := w * neckStep d ((N.delay k - t) / μ)
        have h5 := eventually_turn_eq (N := N) hP.2 hμ hd ((ξ k t - r : ℝ) : ℂ) t
        have h6 : (((ξ k t - r : ℝ) : ℂ), t) + ((r : ℂ), (0 : ℝ)) = ((ξ k t : ℂ), t) := by simp
        have h7 : N.turn k (ξ k t, t) = N.turn k ((ξ k t - r : ℝ), t) := h6 ▸ h5.self_of_nhds
        have h8 : stripRate (N.turn k) (ξ k t, t) = stripRate (N.turn k) ((ξ k t - r : ℝ), t) := by
          rw [stripRate, stripRate, ← h5.fderiv_eq, fderiv_comp_add_right, h6, h7]
        obtain ⟨h9, h10, h11⟩ := curve_eq hR (f := f) (q := ξ k t) (hf (ξ k t - r))
          ((hturn (ξ k t - r) ⟨ht.1.le, ht.2⟩).mono fun q hq => hq.trans (by
            rw [ofReal_sub, sub_sub_cancel])) h1 h2 h4
        refine ⟨h9, h10, fun t' => ⟨(h3 t').1.trans ?_, (h3 t').2.trans ?_⟩, h7 ▸ h11⟩
        · exact congrArg (fun v : ℂ => -zeroSign k * (-(c₁ / 2) * v.im + _)) h8
        · exact congrArg (fun v : ℂ => -zeroSign k * (-(c₁ / 2) * v.re)) h8
      · simp only [Function.update_of_ne hk]
        obtain ⟨h5, h6, h7⟩ := curve_eq hR (hf (ξ k t)) (((hf (ξ k t)).eventually (hrest
          (line_notMem_image hδ hCB hk _ ⟨ht.1.le, ht.2⟩))).mono fun q hq => by
            rw [sub_self, add_zero, hq]) h1 h2 h4
        exact ⟨h5, h6, h3, h7⟩
    axis k z hz := by
      intro i Γ τ p
      obtain ⟨h1, h2, h3, h4⟩ := hX.axis k z hz
      have h5 : Γ.point τ ∈ Icc 0 (H.radius 0) := point_mem_Icc hs hw hd hμ hε hH hz
      have hf : ContinuousAt (N.handle k) p := by
        refine (N.handle k).continuousAt ((N.isScaled k).source_eq.ge (mem_ball_zero_iff.2 ?_))
        have h6 : ‖p‖ ^ 2 = Γ.point τ ^ 2 := by simp [p, norm_spacePoint_sq]
        exact ((sq_eq_sq₀ (norm_nonneg _) h5.1).1 h6).trans_lt (h5.2.trans_lt hB₀)
      obtain ⟨h6, h7, h8⟩ := curve_eq hR hf ((hf.eventually (hrest (axis_notMem_image hB₀ hCB
        (fun p hp => (hC1 p hp).2) k h5))).mono fun q hq => by rw [sub_self, add_zero, hq]) h1 h2 h4
      exact ⟨h6, h7, h3, h8⟩
    field_eq {y} h0 hL := by
      obtain ⟨k, hk, h1⟩ := hX.field_eq (hzero h0) (hslope hL)
      refine ⟨k, hk, ?_⟩
      rw [hG.field_eq hR, h1, mulVec_smul]
      rfl
    cases {y} h0 hL := by
      have h1 {y' : M} (hy : R.map y' = R.map y) : y' = y := R.map.injective hy
      obtain ⟨z, hz, p, hp, hpy⟩ | ⟨k, z, ⟨hz, hzy⟩ | ⟨hz, hzy⟩⟩ := hX.cases (hzero h0) (hslope hL)
      · exact .inl ⟨z, hz, p, hp, h1 ((hCΦ _ (page_notMem_image hε hF hCB (fun h => hx (h ▸ hp))
          (hpage hz))).trans hpy)⟩
      · refine .inr ⟨k, z, .inl ⟨hz, h1 (.trans ?_ hzy)⟩⟩
        have ht := hplace hz
        obtain rfl | hk := eq_or_ne k j
        · rw [Function.update_self, (hturn _ ⟨ht.1.le, ht.2⟩).self_of_nhds, ← ofReal_add,
            sub_add_cancel]
        · rw [Function.update_of_ne hk, hCΦ _ (line_notMem_image hδ hCB hk _ ⟨ht.1.le, ht.2⟩)]
      · exact .inr ⟨k, z, .inr ⟨hz, h1 ((hCΦ _ (axis_notMem_image hB₀ hCB (fun p hp => (hC1 p hp).2)
          k (point_mem_Icc hs hw hd hμ hε hH hz))).trans hzy)⟩⟩ }

end SeibergWitten.HeegaardPlug
