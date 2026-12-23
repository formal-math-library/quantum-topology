import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.LocalPicture
import Canon.Other.Proofs.Lemmas.Manifold.MorseLemmaTwo
import Mathlib.Analysis.Complex.Basic

/-!
# Coordinates at a nondegenerate tangency

About a nondegenerate tangency whose nearby tangencies lie over the graph of `ψ` the pairs of
heights read `(c + u, ψ (c + u) + s v w)`, for any `s ≠ 0`, at a saddle, and
`(c + u, ψ (c + u) + s (v² + w²))` at a centre.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.HasSaddleCharts`
* `Canon.GordonLuecke.SurgeryPair.HasCentreChart`

## Main results

* `Canon.GordonLuecke.SurgeryPair.exists_saddle_or_centre_chart`
* `Canon.GordonLuecke.SurgeryPair.IsCrossing.exists_charts`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition BirthJet

variable {S : SurgeryPair} {b : Bool} {q : ℝ × ℂ}

/-- In a level chart the second heights on a level near a nondegenerate tangency are in the plane
a Morse function, with two signed squares as coordinates depending on the height. -/
private theorem exists_squares_chart (hq : levelPoint b q ∉ coreCircle S.tube)
    (h0 : spaceD (S.levelFamily b) q = 0) (hnd : ∀ v, ¬IsDegenerateJet (S.levelFamily b) q v) :
    ∃ (e : OpenPartialHomeomorph SphereThree (ℝ × ℝ × ℝ)) (fold : ℝ → ℝ) (σ τ : ℝ),
      levelPoint b q ∈ e.source ∧ e (levelPoint b q) = 0 ∧
      e.source ⊆ (coreCircle S.tube)ᶜ ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ z ∈ e.source, S.heights z = ((S.heights (levelPoint b q)).1 + (e z).1,
          fold (e z).1 + (σ * (e z).2.1 ^ 2 + τ * (e z).2.2 ^ 2)) ∧
        ((e z).2 = 0 → z ∈ S.tangencies) := by
  set G := S.levelFamily b
  set U := levelPoint b ⁻¹' (coreCircle S.tube)ᶜ
  have hU : IsOpen U := S.isOpen_levelPoint_offCore b
  have hG : ContDiffOn ℝ ∞ G U := S.contDiffOn_levelFamily b
  set ε : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  set J : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ε
  set p : ℝ × (ℝ × ℝ) := J.symm q
  have hJp : J p = q := J.apply_symm_apply q
  -- the derivatives of a slice
  have hslice : ∀ y ∈ J ⁻¹' U, HasFDerivAt (fun w => G (J (y.1, w)))
      ((spaceD G (J y)).comp (ε : (ℝ × ℝ) →L[ℝ] ℂ)) y.2 := fun y hy =>
    ((differentiableAt_of_mem hU hG hy).hasFDerivAt.comp y.2
      (f := fun w : ℝ × ℝ => J (y.1, w))
      ((J : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ × ℂ).hasFDerivAt.comp y.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2))).congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hcrit : fderiv ℝ (fun w => G (J (p.1, w))) p.2 = 0 := by
    rw [(hslice p (show J p ∈ U by rwa [hJp])).fderiv, hJp, h0, ContinuousLinearMap.zero_comp]
  have hsecond : ∀ u v, fderiv ℝ (fderiv ℝ fun w => G (J (p.1, w))) p.2 u v =
      spaceD (dir (ε v) G) q (ε u) := fun u v => by
    have hc : DifferentiableAt ℝ (fderiv ℝ fun w => G (J (p.1, w))) p.2 := by
      have h2 : ContDiffAt ℝ 2 (fun w => G (J (p.1, w))) p.2 :=
        ((hG.contDiffAt (hU.mem_nhds (show J p ∈ U by rwa [hJp]))).of_le
          (WithTop.coe_le_coe.2 le_top)).comp p.2 (f := fun w : ℝ × ℝ => J (p.1, w))
          (J.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
      exact (h2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
    have hev : (fun w => fderiv ℝ (fun w' => G (J (p.1, w'))) w v) =ᶠ[𝓝 p.2]
        fun w => dir (ε v) G (J (p.1, w)) := by
      filter_upwards [((hU.preimage J.continuous).preimage
        (Continuous.prodMk_right p.1)).mem_nhds (show J p ∈ U by rwa [hJp])] with w hw
      rw [(hslice (p.1, w) hw).fderiv]
      rfl
    have hd := ((differentiableAt_of_mem hU (contDiffOn_dir hU hG (ε v))
      (show J p ∈ U by rwa [hJp])).hasFDerivAt.comp p.2 (f := fun w : ℝ × ℝ => J (p.1, w))
      ((J : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ × ℂ).hasFDerivAt.comp p.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2))).fderiv
    have h := DFunLike.congr_fun (fderiv_clm_apply hc (differentiableAt_const v)) u
    rw [hev.fderiv_eq] at h
    simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] at h
    rw [← h]
    refine (DFunLike.congr_fun hd u).trans ?_
    rw [← hJp]
    rfl
  have hnd' : Injective (fderiv ℝ (fderiv ℝ fun w => G (J (p.1, w))) p.2) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hne => ?_
    refine hnd (ε u) ⟨fun e => hne (ε.injective (e.trans (map_zero ε).symm)), h0,
      ContinuousLinearMap.ext fun w => ?_⟩
    obtain ⟨v, rfl⟩ := ε.surjective w
    rw [spaceD_dir_comm hU hG hq, ← hsecond u v, hu]
    rfl
  obtain ⟨ψ, σ, τ, φ, hpψ, hψO, hψp, hσ, hτ, hψs, -, -, -, heq⟩ :=
    exists_morse_chart_family (hU.preimage J.continuous)
      (hG.comp J.contDiff.contDiffOn fun _ hy => hy) (p := p) (show J p ∈ U by rwa [hJp])
      hcrit hnd'
  have : Nonempty (ℝ × ℂ) := ⟨q⟩
  set P := (isOpenEmbedding_levelPoint b).toOpenPartialHomeomorph (levelPoint b)
  set c := levelHeight q.1
  set T := (levelHeightHomeomorph.trans (Homeomorph.addLeft (-c)).toOpenPartialHomeomorph).prod
    (OpenPartialHomeomorph.refl (ℝ × ℝ))
  have hPs : P.symm (levelPoint b q) = q :=
    (isOpenEmbedding_levelPoint b).toOpenPartialHomeomorph_left_inv _
  refine ⟨(P.symm.trans (J.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ)).trans T,
    fun a => φ (levelHeightHomeomorph.symm (c + a)), σ, τ,
    ⟨⟨⟨q, mem_univ _, rfl⟩, ⟨trivial, by simpa [hPs] using hpψ⟩⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
    ?_, ?_, hσ, hτ, fun z hz => ?_⟩
  · show T (ψ (J.symm (P.symm (levelPoint b q)))) = 0
    rw [hPs, hψp]
    exact Prod.ext (show -c + levelHeight q.1 = 0 from neg_add_cancel _) (by simp [T])
  · rintro z ⟨⟨hzP, -, hzψ⟩, -⟩
    obtain ⟨w, -, rfl⟩ := hzP
    have := hψO hzψ
    simpa [U, P, J, (isOpenEmbedding_levelPoint b).toOpenPartialHomeomorph_left_inv] using this
  obtain ⟨⟨hzP, -, hzψ⟩, -⟩ := hz
  obtain ⟨w, -, rfl⟩ := hzP
  have hw : P.symm (levelPoint b w) = w :=
    (isOpenEmbedding_levelPoint b).toOpenPartialHomeomorph_left_inv _
  change J.symm (P.symm (levelPoint b w)) ∈ ψ.source at hzψ
  rw [hw] at hzψ
  obtain ⟨h1, h2⟩ := heq _ hzψ
  have he : (((P.symm.trans (J.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ)).trans T)
      (levelPoint b w)) = (-c + levelHeight w.1, (ψ (J.symm w)).2) := by
    show T (ψ (J.symm (P.symm (levelPoint b w)))) = _
    rw [hw]
    exact Prod.ext (by
      show -c + levelHeight (ψ (J.symm w)).1 = _
      rw [h1]
      rfl) rfl
  have hwU : w ∈ U := by simpa [U] using hψO hzψ
  have hJw : J (J.symm w) = w := J.apply_symm_apply w
  have hfst : (J.symm w).1 = w.1 := rfl
  rw [he]
  refine ⟨?_, fun hzero => ?_⟩
  · have hback : levelHeightHomeomorph.symm (levelHeight w.1) = w.1 :=
      levelHeightHomeomorph.left_inv (mem_univ w.1)
    simp only [comp_apply, hJw] at h2
    rw [heights_levelPoint, heights_levelPoint]
    refine Prod.ext (by simp [c]) ?_
    simp only [add_neg_cancel_left, hback]
    rw [show S.levelFamily b w = G w from rfl, h2, hfst]
    ring
  · -- on the axis the family is critical in space
    replace hzero : (ψ (J.symm w)).2 = 0 := hzero
    refine (levelPoint_mem_tangencies_iff hwU).2 ?_
    set u := J.symm w
    set Q : ℝ × ℝ → ℝ × ℝ := fun v => (ψ (u.1, v)).2
    have hQ : HasFDerivAt Q (fderiv ℝ Q u.2) u.2 :=
      ((((hψs.contDiffAt (ψ.open_source.mem_nhds hzψ)).comp u.2
        (contDiffAt_const.prodMk contDiffAt_id)).snd).differentiableAt (by simp)).hasFDerivAt
    have hsum := ((((hQ.fst.pow 2).const_mul σ).add ((hQ.snd.pow 2).const_mul τ)).const_add
      (φ u.1))
    have hev : (fun v => G (J (u.1, v))) =ᶠ[𝓝 u.2]
        fun v => φ u.1 + (σ * (Q v).1 ^ 2 + τ * (Q v).2 ^ 2) := by
      filter_upwards [(ψ.open_source.preimage (Continuous.prodMk_right u.1)).mem_nhds hzψ]
        with v hv
      simpa [Q, add_assoc] using (heq _ hv).2
    have hder := (hslice u (show J u ∈ U by rwa [hJw])).fderiv
    rw [hev.fderiv_eq, (show HasFDerivAt (fun v => φ u.1 + (σ * (Q v).1 ^ 2 + τ * (Q v).2 ^ 2)) _
      u.2 from hsum).fderiv, hJw] at hder
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨v, rfl⟩ := ε.surjective z
    refine (DFunLike.congr_fun hder v).symm.trans ?_
    simp [Q, u, hzero]

/-- The change of the two coordinates `(v, w)` to `(v - w, r (v + w))`. -/
private def productCoord (r : ℝ) (hr : r ≠ 0) : (ℝ × ℝ) ≃ₜ ℝ × ℝ where
  toFun y := (y.1 - y.2, r * (y.1 + y.2))
  invFun y := ((y.1 + r⁻¹ * y.2) / 2, (r⁻¹ * y.2 - y.1) / 2)
  left_inv y := by
    have h : r⁻¹ * (r * (y.1 + y.2)) = y.1 + y.2 := inv_mul_cancel_left₀ hr _
    exact Prod.ext (by simp only [h]; ring) (by simp only [h]; ring)
  right_inv y := Prod.ext (by ring) (by field_simp; ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (S) in
/-- About `z`, over the pair `p`, the two heights read `(p₁ + u, ψ (p₁ + u) + r v w)` in suitable
coordinates, for each `r ≠ 0`. -/
def HasSaddleCharts (p : ℝ × ℝ) (ψ : ℝ → ℝ) (z : SphereThree) : Prop :=
  ∀ r : ℝ, r ≠ 0 → ∃ e : OpenPartialHomeomorph SphereThree (ℝ × ℝ × ℝ),
    z ∈ e.source ∧ e z = 0 ∧ e.source ⊆ (coreCircle S.tube)ᶜ ∧
    ∀ x ∈ e.source,
      S.heights x = (p.1 + (e x).1, ψ (p.1 + (e x).1) + r * ((e x).2.1 * (e x).2.2))

variable (S) in
/-- About `z`, over the pair `p`, the two heights read `(p₁ + u, ψ (p₁ + u) + r (v² + w²))` in
suitable coordinates, for some `r ≠ 0`. -/
def HasCentreChart (p : ℝ × ℝ) (ψ : ℝ → ℝ) (z : SphereThree) : Prop :=
  ∃ r : ℝ, r ≠ 0 ∧ ∃ e : OpenPartialHomeomorph SphereThree (ℝ × ℝ × ℝ),
    z ∈ e.source ∧ e z = 0 ∧ e.source ⊆ (coreCircle S.tube)ᶜ ∧
    ∀ x ∈ e.source,
      S.heights x = (p.1 + (e x).1, ψ (p.1 + (e x).1) + r * ((e x).2.1 ^ 2 + (e x).2.2 ^ 2))

/-- About a nondegenerate tangency whose nearby tangencies lie over the graph of `ψ` the heights
are the graph plus a product or plus or minus a sum of two squares. -/
theorem exists_saddle_or_centre_chart (hq : levelPoint b q ∉ coreCircle S.tube)
    (h0 : spaceD (S.levelFamily b) q = 0) (hnd : ∀ v, ¬IsDegenerateJet (S.levelFamily b) q v)
    {ψ : ℝ → ℝ}
    (hev : ∀ᶠ z in 𝓝 (levelPoint b q), z ∈ S.tangencies → (S.heights z).2 = ψ (S.heights z).1) :
    S.HasSaddleCharts (S.heights (levelPoint b q)) ψ (levelPoint b q) ∨
      S.HasCentreChart (S.heights (levelPoint b q)) ψ (levelPoint b q) := by
  obtain ⟨e, fold, σ, τ, hx, hx0, hcore, hσ, hτ, he⟩ := exists_squares_chart hq h0 hnd
  set c := (S.heights (levelPoint b q)).1
  -- near the point the fold is the graph
  obtain ⟨δ, hδ, hfold⟩ : ∃ δ > 0, ∀ a ∈ ball (0 : ℝ) δ, fold a = ψ (c + a) := by
    have ht : ((0 : ℝ), (0 : ℝ × ℝ)) ∈ e.target := by
      have := e.map_source hx
      rwa [hx0] at this
    have hax : Tendsto (fun a : ℝ => e.symm (a, (0 : ℝ × ℝ))) (𝓝 0) (𝓝 (levelPoint b q)) := by
      have hc : ContinuousAt e.symm ((0 : ℝ), (0 : ℝ × ℝ)) :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds ht)
      have := hc.comp (f := fun a : ℝ => (a, (0 : ℝ × ℝ))) (by fun_prop)
      simpa [ContinuousAt, comp_def, show e.symm ((0 : ℝ), (0 : ℝ × ℝ)) = levelPoint b q by
        rw [show ((0 : ℝ), (0 : ℝ × ℝ)) = e (levelPoint b q) from hx0.symm]
        exact e.left_inv hx] using this
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 ((hax.eventually hev).and
      ((Continuous.prodMk_left (0 : ℝ × ℝ)).continuousAt.eventually (e.open_target.mem_nhds ht)))
    refine ⟨δ, hδ, fun a ha => ?_⟩
    obtain ⟨hg, hat⟩ := h a ha
    obtain ⟨hh, htan⟩ := he _ (e.map_target hat)
    rw [e.right_inv hat] at hh htan
    have := hg (htan rfl)
    rw [hh] at this
    simpa using this
  set B : Set (ℝ × (ℝ × ℝ)) := Prod.fst ⁻¹' ball (0 : ℝ) δ
  have hB : IsOpen B := isOpen_ball.preimage continuous_fst
  rcases eq_or_ne σ τ with rfl | hne
  · refine .inr ⟨σ, by rcases hσ with rfl | rfl <;> norm_num,
      e.trans (OpenPartialHomeomorph.ofSet B hB), ⟨hx, ?_⟩, hx0, fun z hz => hcore hz.1,
      fun z hz => ?_⟩
    · show (e (levelPoint b q)).1 ∈ ball (0 : ℝ) δ
      rw [hx0]
      exact mem_ball_self hδ
    · show S.heights z =
        (c + (e z).1, ψ (c + (e z).1) + σ * ((e z).2.1 ^ 2 + (e z).2.2 ^ 2))
      rw [(he z hz.1).1, hfold _ (show (e z).1 ∈ ball (0 : ℝ) δ from hz.2)]
      simp only [Prod.mk.injEq, true_and]
      ring
  · refine .inl fun s hs => ?_
    obtain rfl : τ = -σ := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    set M := ((Homeomorph.refl ℝ).prodCongr
      (productCoord (σ / s) (div_ne_zero hσ0 hs))).toOpenPartialHomeomorph
    refine ⟨(e.trans (OpenPartialHomeomorph.ofSet B hB)).trans M, ⟨⟨hx, ?_⟩, trivial⟩, ?_,
      fun z hz => hcore hz.1.1, fun z hz => ?_⟩
    · show (e (levelPoint b q)).1 ∈ ball (0 : ℝ) δ
      rw [hx0]
      exact mem_ball_self hδ
    · show M (e (levelPoint b q)) = 0
      rw [hx0]
      simp [M, productCoord, Prod.ext_iff]
    · show S.heights z = (c + (e z).1, ψ (c + (e z).1) +
        s * (((e z).2.1 - (e z).2.2) * (σ / s * ((e z).2.1 + (e z).2.2))))
      rw [(he z hz.1.1).1, hfold _ (show (e z).1 ∈ ball (0 : ℝ) δ from hz.1.2)]
      simp only [Prod.mk.injEq, true_and]
      field_simp
      ring

/-- At a crossing there are such coordinates about both tangencies, with the two graphs. -/
theorem IsCrossing.exists_charts {p : ℝ × ℝ} {x y : SphereThree} {ψ χ : ℝ → ℝ} {δ : ℝ}
    (h : S.IsCrossing p x y ψ χ δ) :
    (S.HasSaddleCharts p ψ x ∨ S.HasCentreChart p ψ x) ∧
      (S.HasSaddleCharts p χ y ∨ S.HasCentreChart p χ y) := by
  constructor
  · obtain ⟨b, q, rfl, h0, hnd⟩ := h.nondegenerate x (.inl rfl)
    exact h.heights_x ▸ exists_saddle_or_centre_chart h.mem_x.1 h0 hnd h.eventually_x
  · obtain ⟨b, q, rfl, h0, hnd⟩ := h.nondegenerate y (.inr rfl)
    exact h.heights_y ▸ exists_saddle_or_centre_chart h.mem_y.1 h0 hnd h.eventually_y

end Canon.GordonLuecke.SurgeryPair

end
