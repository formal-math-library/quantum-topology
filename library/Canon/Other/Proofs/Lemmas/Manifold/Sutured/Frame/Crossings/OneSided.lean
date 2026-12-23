import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Components
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Count
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.CutDiscs

/-!
# Pieces of a disc that cross the new sutures less than twice

The boundary of a piece that reaches no core is a circle, which the new sutures cross
transversally. So if there are fewer than two crossings there is none, and the suture function of
the cut has one sign on it. At small widths the region of the piece off the sheet then sees the
edge with that sign and the sheet from the side that gives the new sutures that sign.

## Main results

* `Canon.Sutured.Frame.mem_manifoldBoundary_disc_iff`
* `Canon.Sutured.Frame.IsTransversal.eventually_one_sided`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

/-- The boundary of the closed unit disc is the circle. -/
theorem mem_manifoldBoundary_disc_iff {w : closedBall (0 : ℂ) 1} :
    w ∈ manifoldBoundary 2 (closedBall (0 : ℂ) 1) ↔ ‖(w : ℂ)‖ = 1 := by
  let e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e.toOpenPartialHomeomorph (mem_univ w)]
  exact mem_manifoldBoundary_closedBall_iff.trans (by simp [e, Homeomorph.subtype])

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- The suture function of a cut has one sign on the boundary of a piece of a disc that is a disc,
reaches no core and crosses the new sutures less than twice. -/
private theorem exists_sign_boundary (hφ : P.IsSheet φ) {δ : ℝ} (hδ : 0 < δ)
    (hX : IsTopologicalManifoldWithBoundary 2
      ↥(discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}))
    (hbd : manifoldBoundary 2 ↥(discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) =
      {x : ↥(discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) |
        P.cutHeight φ δ x = 0 ∨ ∃ i, F.core i x = 0})
    (htrans : ∀ y ∈ discSet P F.core F.disc, P.cutHeight φ δ y = 0 → P.cutSign φ y = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z => (Piece.cutGauge φ z * P.height z, P.cutSign φ z, (F.disc z).im)) y))
    {x : N} (hx : x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y})
    (e : connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ≃ₜ
      closedBall (0 : ℂ) 1)
    (hk : ∀ i, Disjoint
      (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x)
      {y | F.core i y = 0})
    (hfin : (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
      {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).Finite)
    (hlt : (connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x ∩
      {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard < 2) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x,
        P.cutHeight φ δ z = 0 → 0 < σ * P.cutSign φ z := by
  set A := discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}
  set E := connectedComponentIn A x
  have hcs := Piece.contMDiff_cutSign (P := P) hφ.contMDiff
  -- the part at the level is a circle
  have := hX.locallyPathConnectedSpace
  set Cz := connectedComponent (⟨x, hx⟩ : A)
  have hEC : E = Subtype.val '' Cz := connectedComponentIn_eq_image hx
  let ι : Cz ≃ₜ E := (IsEmbedding.subtypeVal.homeomorphImage Cz).trans
    (Homeomorph.setCongr hEC.symm)
  let g : Cz ≃ₜ closedBall (0 : ℂ) 1 := ι.trans e
  have hopen : IsOpenEmbedding (Subtype.val : Cz → A) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have hmem : ∀ a : Cz, ((a : A) : N) ∈ E := fun a => hEC.ge ⟨a, a.2, rfl⟩
  have hlevel : ∀ a : Cz, P.cutHeight φ δ (a : A) = 0 ↔ ‖(g a : ℂ)‖ = 1 := fun a => by
    rw [← mem_manifoldBoundary_disc_iff, ← image_manifoldBoundary g, g.injective.mem_set_image,
      ← mem_manifoldBoundary_iff_of_isOpenEmbedding hopen, hbd]
    exact ⟨Or.inl, fun h => h.resolve_right fun ⟨i, hi⟩ =>
      disjoint_left.1 (hk i) (hmem a) hi⟩
  let ψ : Circle → Cz := fun z => g.symm ⟨z, mem_closedBall_zero_iff.2 (Circle.norm_coe z).le⟩
  have hψ : Continuous ψ := g.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hψinj : Injective ψ := fun a b h =>
    Subtype.ext (congrArg (fun w : closedBall (0 : ℂ) 1 => (w : ℂ)) (g.symm.injective h))
  set c : Circle → ℝ := fun z => P.cutSign φ (ψ z : A)
  have hc : Continuous c :=
    hcs.continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp hψ))
  have hψlevel : ∀ z, P.cutHeight φ δ (ψ z : A) = 0 := fun z =>
    (hlevel _).2 (by rw [g.apply_symm_apply]; exact Circle.norm_coe z)
  have hsurj : ∀ z ∈ E, P.cutHeight φ δ z = 0 → ∃ w, ((ψ w : A) : N) = z := by
    intro z hz h0
    obtain ⟨a, ha, rfl⟩ := hEC.subset hz
    refine ⟨⟨g ⟨a, ha⟩, mem_sphere_zero_iff_norm.2 ((hlevel ⟨a, ha⟩).1 h0)⟩, ?_⟩
    simp [ψ]
  have hone : ∀ z w, c z = 0 → c w = 0 → z = w := fun z w hz hw =>
    hψinj (Subtype.val_injective (Subtype.val_injective
      ((ncard_le_one hfin).1 (Nat.le_of_lt_succ hlt) _ ⟨hmem _, hψlevel z, hz⟩ _
        ⟨hmem _, hψlevel w, hw⟩)))
  by_cases hzero : ∃ z, c z = 0
  swap
  · push Not at hzero
    obtain ⟨σ, hσ, hσ1⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * c 1 := by
      rcases (hzero 1).lt_or_gt with h | h
      exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
    refine ⟨σ, hσ, fun z hz h0 => ?_⟩
    obtain ⟨w, rfl⟩ := hsurj z hz h0
    by_contra! hle
    obtain ⟨v, -, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ w) (mem_univ 1)
      (continuous_const.mul hc).continuousOn (show (0 : ℝ) ∈ Icc (σ * c w) (σ * c 1) from
        ⟨hle, hσ1.le⟩)
    exact hzero v ((mul_eq_zero.1 hv).resolve_left (by rcases hσ with rfl | rfl <;> norm_num))
  obtain ⟨z₀, hz₀⟩ := hzero
  set y₀ : N := ((ψ z₀ : A) : N)
  have hy₀ : y₀ ∈ A := (ψ z₀ : A).2
  have hu₀ : Piece.cutGauge φ y₀ * P.height y₀ = δ := sub_eq_zero.1 (hψlevel z₀)
  -- both signs occur beside a transversal crossing
  have hboth : ∀ s : ℝ, s ≠ 0 → ∃ w, 0 < s * c w := by
    intro s hs
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
      Complex.imCLM.contMDiff.comp F.contMDiff
    have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => Piece.cutGauge φ y * P.height y :=
      (Piece.contMDiff_cutGauge hφ.contMDiff).mul P.isCompactSide.contMDiff
    have hh₀ : 0 < P.height y₀ :=
      pos_of_mul_pos_right (hu₀ ▸ hδ) (Complex.normSq_nonneg _)
    have hd₀ : (F.disc y₀).im = 0 := by simp [show F.disc y₀ = 1 from hy₀.1.2]
    obtain ⟨W, -, hyW, hWU, himg, -, hbox⟩ := exists_submersion_box
      (hu.prodMk_space (hcs.prodMk_space hd)) (htrans y₀ hy₀.1 (hψlevel z₀) hz₀)
      ((F.eventually_mem_discSet_iff hy₀.1).and
        (continuousAt_const.eventually_lt P.continuous_height.continuousAt hh₀))
    have hmemA : ∀ y ∈ W, (F.disc y).im = 0 → y ∈ discSet P F.core F.disc := fun y hy h =>
      (hWU hy).1.2 ⟨(hWU hy).2.le, fun i hi => absurd hi (disjoint_left.1 (hk i) (hmem _)), h⟩
    set G := fun y => (Piece.cutGauge φ y * P.height y, P.cutSign φ y, (F.disc y).im)
    have hG₀ : G y₀ = (δ, 0, 0) := by simp [G, hu₀, hd₀, show P.cutSign φ y₀ = 0 from hz₀]
    have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), ((δ, r * s, 0) : ℝ × ℝ × ℝ) ∈ G '' W :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (((continuous_const.prodMk ((continuous_id.mul continuous_const).prodMk
          continuous_const)).tendsto' 0 (δ, 0, 0) (by simp)).eventually
          (himg.mem_nhds ⟨y₀, hyW, hG₀⟩))
    obtain ⟨r, ⟨z, hzW, hz⟩, hr : 0 < r⟩ := (hnear.and self_mem_nhdsWithin).exists
    simp only [G, Prod.mk.injEq] at hz
    obtain ⟨hzu, hzs, hzd⟩ := hz
    obtain ⟨hpre, -⟩ := hbox _ ((convex_Ici δ).prod (convex_univ.prod (convex_singleton (0 : ℝ))))
    have hzE : z ∈ E := by
      rw [show E = connectedComponentIn A y₀ from connectedComponentIn_eq (hmem (ψ z₀))]
      refine hpre.subset_connectedComponentIn ⟨hyW, hu₀.ge, mem_univ _, hd₀⟩ ?_
        ⟨hzW, hzu.ge, mem_univ _, hzd⟩
      rintro y ⟨hyW', hyu, -, hyd⟩
      exact ⟨hmemA y hyW' hyd, sub_nonneg.2 (show δ ≤ _ from hyu)⟩
    obtain ⟨w, hw⟩ := hsurj z hzE (sub_eq_zero.2 hzu)
    refine ⟨w, ?_⟩
    show 0 < s * P.cutSign φ (ψ w : A)
    rw [hw, hzs]
    nlinarith [mul_pos hr (mul_self_pos.2 hs)]
  obtain ⟨a, ha⟩ := hboth (-1) (by norm_num)
  obtain ⟨b, hb⟩ := hboth 1 one_ne_zero
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z₀
  have hrep : ∀ w : Circle, c w ≠ 0 →
      ∃ t ∈ Ioo t₀ (t₀ + 2 * Real.pi), Circle.exp t = w := by
    intro w hw
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    have hexp : Circle.exp (toIcoMod Real.two_pi_pos t₀ t) = Circle.exp t :=
      Circle.periodic_exp.sub_zsmul_eq _
    obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos t₀ t
    exact ⟨_, ⟨lt_of_le_of_ne h1 fun h => hw (by rw [← hexp, ← h]; exact hz₀), h2⟩, hexp⟩
  obtain ⟨ta, hta, rfl⟩ := hrep a fun h => by simp [h] at ha
  obtain ⟨tb, htb, rfl⟩ := hrep b fun h => by simp [h] at hb
  obtain ⟨t, ht, ht0⟩ := isPreconnected_Ioo.intermediate_value hta htb
    (hc.comp Circle.exp.continuous).continuousOn
    (show (0 : ℝ) ∈ Icc ((c ∘ Circle.exp) ta) ((c ∘ Circle.exp) tb) from
      ⟨by simp only [comp_apply]; linarith, by simp only [comp_apply]; linarith⟩)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hone _ _ ht0 hz₀)
  have h0m : (0 : ℝ) < m := by nlinarith [ht.1, Real.two_pi_pos]
  have hm1 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.two_pi_pos]
  norm_cast at h0m hm1
  omega

variable [T2Space N]

/-- A region of the discs off the sheet in which cuts of arbitrarily small width reach no core and
have the sign `σ` at their edge misses the cores and sees edge and sheet with that sign. -/
private theorem one_sided_of_frequently (hφ : P.IsSheet φ) (hF : F.IsTransversal φ) {x : N}
    {σ : ℝ}
    (h : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ i, Disjoint (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x ∩
        {y | 0 ≤ P.cutHeight φ δ y}) {y | F.core i y = 0}) ∧
      ∀ z ∈ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x,
        P.cutHeight φ δ z = 0 → 0 < σ * P.cutSign φ z) :
    (∀ i, Disjoint (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x)
        {y | F.core i y = 0}) ∧
      (∀ y ∈ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x,
        P.height y = 0 → 0 < σ * P.sign y) ∧
      ∀ z ∈ closure (connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x),
        φ z = 1 → 0 < P.height z →
          ∀ᶠ y in 𝓝 z, y ∈ connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x →
            σ * (φ y).im < 0 := by
  set Y := connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x
  have hY : Y ⊆ discSet P F.core F.disc \ φ ⁻¹' {1} := connectedComponentIn_subset _ _
  have hsub : ∀ {S : Set N}, IsPreconnected S → S ⊆ discSet P F.core F.disc \ φ ⁻¹' {1} →
      ∀ y ∈ S, y ∈ Y → S ⊆ Y := fun {S} hS hSd y hy hyY =>
    (hS.subset_connectedComponentIn hy hSd).trans (connectedComponentIn_eq hyY).ge
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hh := P.isCompactSide.contMDiff
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have huc : Continuous u :=
    (Piece.contMDiff_cutGauge hφ.contMDiff).continuous.mul P.continuous_height
  have hupos : ∀ y ∈ Y, 0 < P.height y → 0 < u y := fun y hy h0 =>
    mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 (hY hy).2)) h0
  -- a width at which the sign is known
  have hlevel : ∀ {S : Set N}, IsPreconnected S → S ⊆ Y → ∀ q ∈ S, 0 < u q →
      (∀ δ ∈ Ioo 0 (u q), ∃ p ∈ S, u p < δ) → ∃ p ∈ S, 0 < σ * P.cutSign φ p := by
    intro S hS hSY q hq hq0 hlow
    obtain ⟨δ, ⟨-, hσ⟩, hδ⟩ := (h.and_eventually (Ioo_mem_nhdsGT hq0)).exists
    obtain ⟨p, hp, hpδ⟩ := hlow δ hδ
    obtain ⟨p', hp', hp'δ⟩ := hS.intermediate_value hp hq huc.continuousOn
      (show δ ∈ Icc (u p) (u q) from ⟨hpδ.le, hδ.2.le⟩)
    exact ⟨p', hp', hσ p' (hSY hp') (sub_eq_zero.2 hp'δ)⟩
  -- off the cores
  have hcore₀ : ∀ i, ∀ y ∈ Y, 0 < P.height y → F.core i y ≠ 0 := fun i y hy h0 hi => by
    obtain ⟨δ, ⟨hno, -⟩, hδ⟩ := (h.and_eventually (Ioo_mem_nhdsGT (hupos y hy h0))).exists
    exact disjoint_left.1 (hno i)
      ⟨hy, show 0 ≤ P.cutHeight φ δ y from sub_nonneg.2 (le_of_lt hδ.2)⟩ hi
  have hcore : ∀ i, ∀ y ∈ Y, F.core i y ≠ 0 := by
    intro i y hy hi
    have hys := (hY hy).1
    rcases hys.1.1.eq_or_lt with h0 | h0
    swap
    · exact hcore₀ i y hy h0 hi
    have hdy : (F.disc y).im = 0 := by simp [show F.disc y = 1 from hys.2]
    obtain ⟨W, -, hyW, hWU, -, -, hbox⟩ := exists_submersion_box
      (hh.prodMk_space ((F.isStage i).isCompactSide.contMDiff.prodMk_space hd))
      (F.transverse_mouth i y hys h0.symm hi) ((F.eventually_mem_discSet_iff hys).and
        (hφ.contMDiff.continuous.continuousAt.eventually_ne (hY hy).2))
    obtain ⟨q, hqW, hq0, hqi, hqd⟩ := Set.Nonempty.of_closure ⟨y, (hbox _
      ((convex_Ioi (0 : ℝ)).prod ((convex_singleton (0 : ℝ)).prod (convex_singleton (0 : ℝ))))).2
      y hyW (by simp [closure_prod_eq, ← h0, hi, hdy])⟩
    refine hcore₀ i q (hsub (hbox _ ((convex_Ici (0 : ℝ)).prod
      ((convex_singleton (0 : ℝ)).prod (convex_singleton (0 : ℝ))))).1 ?_ y
        ⟨hyW, h0.le, hi, hdy⟩ hy ⟨hqW, mem_Ici.2 (le_of_lt hq0), hqi, hqd⟩) hq0 hqi
    rintro p ⟨hpW, hp0, hpi, hpd⟩
    refine ⟨(hWU hpW).1.2 ⟨hp0, fun j hj => ?_, hpd⟩, (hWU hpW).2⟩
    obtain rfl : j = i := by_contra fun hne => (F.disjoint hne).le_bot ⟨hj.ge, hi.ge⟩
    exact le_of_eq hpi
  refine ⟨fun i => disjoint_left.2 fun y hy hi => hcore i y hy hi, fun y hy h0 => ?_,
    fun z hz hz1 hz0 => ?_⟩
  · -- on the edge
    have hys := (hY hy).1
    have hs : P.sign y ≠ 0 := fun hs => by
      set D := connectedComponentIn (discSet P F.core F.disc) y
      have hD : D ∈ F.discs := mem_image_of_mem _ hys
      have hDs := F.subset_discSet hD
      have hnear : ∀ᶠ z in 𝓝 y, z ∈ discSet P F.core F.disc → z ∈ Y := by
        obtain ⟨W, hW, hyW, hWU, hconn, -⟩ := F.exists_disc_box hys
          (hφ.contMDiff.continuous.continuousAt.eventually_ne (hY hy).2)
        filter_upwards [hW.mem_nhds hyW] with z hz hzs
        exact hsub hconn (fun p hp => ⟨hp.2, hWU hp.1⟩) y ⟨hyW, hys⟩ hy ⟨hz, hzs⟩
      have hev := eventually_exists_bijOn_crossings F hφ hD hF.off_cores
        (fun p hp => hF.off_sutures p (hDs hp.1) hp.2)
        (fun p hp => hF.transverse_edge p (hDs hp))
        (U := fun p => {z | p = y → z ∈ discSet P F.core F.disc → z ∈ Y}) fun p _ => by
          by_cases hp : p = y
          · subst hp
            exact hnear.mono fun z hz _ => hz
          · exact Eventually.of_forall fun z h' => absurd h' hp
      obtain ⟨δ, ⟨-, hσ⟩, τ, hτ, hτU⟩ := (h.and_eventually hev).exists
      have hyT : y ∈ D ∩ P.sutures ∪ D ∩ P.rim φ :=
        .inl ⟨mem_connectedComponentIn hys, h0, hs⟩
      obtain ⟨hτD, hτh, hτs⟩ := hτ.mapsTo hyT
      have := hσ _ (hτU y hyT rfl (hDs hτD)) hτh
      simp [hτs] at this
    have hdy : (F.disc y).im = 0 := by simp [show F.disc y = 1 from hys.2]
    have hgy : 0 < Piece.cutGauge φ y := Complex.normSq_pos.2 (sub_ne_zero.2 (hY hy).2)
    have hsy : 0 < P.sign y * P.cutSign φ y := by
      simp only [Piece.cutSign, h0, zero_mul, sub_zero]
      nlinarith [mul_pos hgy (mul_self_pos.2 hs)]
    obtain ⟨W, -, hyW, hWU, -, -, hbox⟩ := exists_submersion_box (hh.prodMk_space hd)
      (F.transverse_edge y hys h0) ((F.eventually_mem_discSet_iff hys).and
        ((hφ.contMDiff.continuous.continuousAt.eventually_ne (hY hy).2).and
          ((continuous_const.mul (Piece.contMDiff_cutSign (P := P) hφ.contMDiff).continuous
            ).continuousAt.eventually_const_lt hsy)))
    obtain ⟨q, hqW, hq0, hqd⟩ := Set.Nonempty.of_closure ⟨y, (hbox _
      ((convex_Ioi (0 : ℝ)).prod (convex_singleton (0 : ℝ)))).2 y hyW
        (by simp [closure_prod_eq, h0, hdy])⟩
    set S := W ∩ (fun z => (P.height z, (F.disc z).im)) ⁻¹' (Ici (0 : ℝ) ×ˢ ({0} : Set ℝ))
    have hS : IsPreconnected S := (hbox _ ((convex_Ici _).prod (convex_singleton _))).1
    have hyS : y ∈ S := ⟨hyW, h0.ge, hdy⟩
    have hSY : S ⊆ Y := hsub hS (fun p hp => ⟨(hWU hp.1).1.2
      ⟨hp.2.1, fun i hi => absurd hi (hcore i y hy), hp.2.2⟩, (hWU hp.1).2.1⟩) y hyS hy
    have hqS : q ∈ S := ⟨hqW, mem_Ici.2 (le_of_lt hq0), hqd⟩
    obtain ⟨p, hp, hpσ⟩ := hlevel hS hSY q hqS (hupos q (hSY hqS) hq0) fun δ hδ =>
      ⟨y, hyS, by simpa [u, h0] using hδ.1⟩
    have hp' : 0 < P.sign y * P.cutSign φ p := (hWU hp.1).2.2
    by_contra! hle
    nlinarith [mul_pos hp' hpσ,
      mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg (P.cutSign φ p))]
  · -- at the sheet
    have hzs : z ∈ discSet P F.core F.disc :=
      F.isCompact_discSet.isClosed.closure_subset (closure_mono (fun y hy => (hY hy).1) hz)
    have hdz : (F.disc z).im = 0 := by simp [show F.disc z = 1 from hzs.2]
    have hcont : ContinuousAt (fun y => P.height y - 2 * |(φ y).im| * |P.sign y|) z :=
      (P.continuous_height.sub ((continuous_const.mul (hφ.contMDiff_im.continuous.abs)).mul
        P.contMDiff_sign.continuous.abs)).continuousAt
    obtain ⟨W, hW, hzW, hWU, -, -, hbox⟩ := exists_submersion_box
      (hφ.contMDiff_im.prodMk_space hd) (hF.transverse z hzs hz1)
      ((F.eventually_mem_discSet_iff hzs).and
        ((continuousAt_const.eventually_lt (Complex.continuous_re.comp
          hφ.contMDiff.continuous).continuousAt (show (0 : ℝ) < (φ z).re by simp [hz1])).and
          (hcont.eventually_const_lt (show (0 : ℝ) < _ by simpa [hz1] using hz0))))
    filter_upwards [hW.mem_nhds hzW] with y hyW hy
    have hpos : ∀ p ∈ W, 0 < P.height p := fun p hp => by
      have := (hWU hp).2.2
      nlinarith [mul_nonneg (abs_nonneg (φ p).im) (abs_nonneg (P.sign p))]
    have hvy : (φ y).im ≠ 0 := fun hv => (hY hy).2
      (hφ.eq_one_of_im_eq_zero (hY hy).1.1.1 hv (hWU hyW).2.1.le)
    set I : Set ℝ := {a | 0 < (φ y).im * a}
    have hI : Convex ℝ I :=
      (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ (φ y).im)
    have hI0 : (0 : ℝ) ∈ closure I := by
      refine mem_closure_of_tendsto (f := fun t => t * (φ y).im) (b := 𝓝[>] (0 : ℝ))
        (((continuous_id.mul continuous_const).tendsto' 0 0 (zero_mul _)).mono_left
          nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      show 0 < (φ y).im * (t * (φ y).im)
      nlinarith [mul_pos ht (mul_self_pos.2 hvy)]
    obtain ⟨hpre, hcl⟩ := hbox _ (hI.prod (convex_singleton (0 : ℝ)))
    set S := W ∩ (fun p => ((φ p).im, (F.disc p).im)) ⁻¹' (I ×ˢ ({0} : Set ℝ))
    have hyS : y ∈ S := ⟨hyW, mul_self_pos.2 hvy, by simp [show F.disc y = 1 from (hY hy).1.2]⟩
    have hSY : S ⊆ Y := hsub hpre (fun p hp => ⟨(hWU hp.1).1.2 ⟨(hpos p hp.1).le,
      fun i hi => absurd hz1 (hF.off_cores i z hzs.1.1 hi.ge), hp.2.2⟩, fun hp1 => by
        have := hp.2.1
        simp [I, show φ p = 1 from hp1] at this⟩) y hyS hy
    have hzcl : z ∈ closure S := hcl z hzW (by simp [closure_prod_eq, hz1, hdz, hI0])
    obtain ⟨p, hp, hpσ⟩ := hlevel hpre hSY y hyS (hupos y hy (hpos y hyW)) fun δ hδ => by
      obtain ⟨p, hpδ, hpS⟩ := mem_closure_iff.1 hzcl {p | u p < δ}
        (isOpen_lt huc continuous_const) (show u z < δ by simpa [u, Piece.cutGauge, hz1] using hδ.1)
      exact ⟨p, hpS, hpδ⟩
    -- near the sheet the suture function of the cut has the sign of `-Im φ`
    have hv : 0 < (φ y).im * (φ p).im := hp.2.1
    have hneg : (φ p).im * P.cutSign φ p < 0 := by
      obtain ⟨-, hre, hsm⟩ := hWU hp.1
      have hn : (φ p).re * (φ p).re + (φ p).im * (φ p).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
          hφ.norm_eq_one p (hpos p hp.1).le, one_pow]
      have hg : Piece.cutGauge φ p = 2 - 2 * (φ p).re := by
        simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im]
        linear_combination hn
      have hg2 : Piece.cutGauge φ p ≤ 2 * ((φ p).im * (φ p).im) := by
        have hre' : 0 < (φ p).re := hre
        nlinarith [mul_nonneg hre'.le (sub_nonneg.2 (show (φ p).re ≤ 1 by
          nlinarith [mul_self_nonneg (φ p).im]))]
      have hg0 : 0 ≤ Piece.cutGauge φ p := Complex.normSq_nonneg _
      have h1 : (φ p).im * P.sign p ≤ |(φ p).im| * |P.sign p| :=
        (le_abs_self _).trans (abs_mul _ _).le
      have hv0 : 0 < (φ p).im * (φ p).im := mul_self_pos.2 fun h' => by simp [h'] at hv
      calc (φ p).im * P.cutSign φ p
          = Piece.cutGauge φ p * ((φ p).im * P.sign p) -
            P.height p * ((φ p).im * (φ p).im) := by simp only [Piece.cutSign]; ring
        _ ≤ 2 * ((φ p).im * (φ p).im) * (|(φ p).im| * |P.sign p|) -
            P.height p * ((φ p).im * (φ p).im) :=
          sub_le_sub_right ((mul_le_mul_of_nonneg_left h1 hg0).trans
            (mul_le_mul_of_nonneg_right hg2 (by positivity))) _
        _ < 0 := by nlinarith [mul_pos hv0 hsm]
    have hσp : σ * (φ p).im < 0 := by
      by_contra! hle
      nlinarith [mul_neg_of_pos_of_neg hpσ hneg,
        mul_nonneg hle (mul_self_nonneg (P.cutSign φ p))]
    by_contra! hle
    nlinarith [mul_neg_of_pos_of_neg hv hσp, mul_nonneg hle (mul_self_nonneg (φ p).im)]

/-- At small width the region off the sheet of a piece that reaches no core and crosses the new
sutures less than twice misses the cores, sees the edge with one sign and the sheet from one side,
the one that gives the new sutures that sign. -/
theorem IsTransversal.eventually_one_sided [SigmaCompactSpace N] (hφ : P.IsSheet φ)
    (hF : F.IsTransversal φ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y},
      let E := connectedComponentIn (discSet P F.core F.disc ∩ {y | 0 ≤ P.cutHeight φ δ y}) x
      let Y := connectedComponentIn (discSet P F.core F.disc \ φ ⁻¹' {1}) x
      (∀ i, Disjoint E {y | F.core i y = 0}) →
      (E ∩ {y | P.cutHeight φ δ y = 0 ∧ P.cutSign φ y = 0}).ncard < 2 →
      (∀ i, Disjoint Y {y | F.core i y = 0}) ∧
      ∃ σ : ℝ, (∀ y ∈ Y, P.height y = 0 → 0 < σ * P.sign y) ∧
        ∀ z ∈ closure Y, φ z = 1 → 0 < P.height z →
          ∀ᶠ y in 𝓝 z, y ∈ Y → σ * (φ y).im < 0 := by
  set A₀ := discSet P F.core F.disc \ φ ⁻¹' {1}
  have hcomp : ∀ D ∈ F.discs, ∀ y ∈ D \ φ ⁻¹' {1},
      connectedComponentIn A₀ y = connectedComponentIn (D \ φ ⁻¹' {1}) y := fun D hD y hy => by
    have hy₀ : y ∈ A₀ := ⟨F.subset_discSet hD hy.1, hy.2⟩
    refine Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hy₀) fun z hz => ⟨?_, (connectedComponentIn_subset _ _ hz).2⟩)
      (connectedComponentIn_mono _ fun z hz => ⟨F.subset_discSet hD hz.1, hz.2⟩)
    rw [← F.eq_of_mem_discs hD hy.1]
    exact connectedComponentIn_mono _ sdiff_subset hz
  have hdisc : ∀ {y}, y ∈ discSet P F.core F.disc →
      connectedComponentIn (discSet P F.core F.disc) y ∈ F.discs :=
    fun hy => mem_image_of_mem _ hy
  have hregion := fun D (hD : D ∈ F.discs) => eventually_isPreconnected_region F hφ hD
    hF.off_cores (fun y hy => hF.transverse y (F.subset_discSet hD hy))
    (fun y hy => hF.transverse_edge y (F.subset_discSet hD hy))
  have hfin : (connectedComponentIn A₀ '' A₀).Finite := by
    refine (F.finite_discs.biUnion fun D hD => (hregion D hD).1).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ connectedComponentIn (discSet P F.core F.disc) y \ φ ⁻¹' {1} :=
      ⟨mem_connectedComponentIn hy.1, hy.2⟩
    exact mem_biUnion (hdisc hy.1) ⟨y, hy', (hcomp _ (hdisc hy.1) y hy').symm⟩
  have hkey : ∀ Y ∈ connectedComponentIn A₀ '' A₀, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ i, Disjoint (Y ∩ {y | 0 ≤ P.cutHeight φ δ y}) {y | F.core i y = 0}) →
      ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ z ∈ Y, P.cutHeight φ δ z = 0 → 0 < σ * P.cutSign φ z) →
      (∀ i, Disjoint Y {y | F.core i y = 0}) ∧
      ∃ τ : ℝ, (∀ y ∈ Y, P.height y = 0 → 0 < τ * P.sign y) ∧
        ∀ z ∈ closure Y, φ z = 1 → 0 < P.height z →
          ∀ᶠ y in 𝓝 z, y ∈ Y → τ * (φ y).im < 0 := by
    rintro _ ⟨w, -, rfl⟩
    by_cases hC : (∀ i, Disjoint (connectedComponentIn A₀ w) {y | F.core i y = 0}) ∧
      ∃ τ : ℝ, (∀ y ∈ connectedComponentIn A₀ w, P.height y = 0 → 0 < τ * P.sign y) ∧
        ∀ z ∈ closure (connectedComponentIn A₀ w), φ z = 1 → 0 < P.height z →
          ∀ᶠ y in 𝓝 z, y ∈ connectedComponentIn A₀ w → τ * (φ y).im < 0
    · exact .of_forall fun _ _ _ _ _ => hC
    have hnot : ∀ σ : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ¬((∀ i, Disjoint (connectedComponentIn A₀ w ∩ {y | 0 ≤ P.cutHeight φ δ y})
          {y | F.core i y = 0}) ∧
          ∀ z ∈ connectedComponentIn A₀ w, P.cutHeight φ δ z = 0 → 0 < σ * P.cutSign φ z) :=
      fun σ => not_frequently.1 fun hfr => hC <| by
        obtain ⟨h1, h2⟩ := one_sided_of_frequently hφ hF hfr
        exact ⟨h1, σ, h2⟩
    filter_upwards [hnot 1, hnot (-1)] with δ hp hn hk σ hσ hs
    rcases hσ with rfl | rfl
    exacts [absurd ⟨hk, hs⟩ hp, absurd ⟨hk, hs⟩ hn]
  have hcorner : ∀ D ∈ F.discs, ∀ y ∈ D ∩ P.sutures, φ y ≠ 1 := fun D hD y hy =>
    hF.off_sutures y (F.subset_discSet hD hy.1) hy.2
  filter_upwards [(eventually_all_finite hfin).2 hkey, hF.eventually_isDisc_pieces hφ,
    hF.eventually_isTopologicalManifoldWithBoundary_discSet_cut hφ, self_mem_nhdsWithin,
    (eventually_all_finite F.finite_discs).2 fun D hD => (hregion D hD).2.and
      ((eventually_ncard_crossings F hφ hD hF.off_cores (hcorner D hD)
        fun y hy => hF.transverse_edge y (F.subset_discSet hD hy)).and
      (eventually_surjective_crossings F hφ hD hF.off_cores (hcorner D hD)
        fun y hy => hF.transverse_edge y (F.subset_discSet hD hy)))]
    with δ hone hball ⟨hX, hbd⟩ (hδ : 0 < δ) hdiscs x hx E Y hk hlt
  have hxA : x ∈ A₀ := ⟨hx.1, fun h1 => by
    have := hx.2
    simp [Piece.cutHeight, Piece.cutGauge, show φ x = 1 from h1] at this
    linarith⟩
  set D := connectedComponentIn (discSet P F.core F.disc) x
  have hxD : x ∈ D \ φ ⁻¹' {1} := ⟨mem_connectedComponentIn hx.1, hxA.2⟩
  obtain ⟨hpre, ⟨hDfin, -⟩, -⟩ := hdiscs D (hdisc hx.1)
  have hYE : Y ∩ {y | 0 ≤ P.cutHeight φ δ y} = E := by
    have hpreY : IsPreconnected (Y ∩ {y | 0 ≤ P.cutHeight φ δ y}) := by
      simpa only [Y, hcomp D (hdisc hx.1) x hxD] using hpre x hxD
    refine Subset.antisymm (hpreY.subset_connectedComponentIn ⟨mem_connectedComponentIn hxA, hx.2⟩
        fun z hz => ⟨(connectedComponentIn_subset _ _ hz.1).1, hz.2⟩) fun z hz => ⟨?_,
          (connectedComponentIn_subset _ _ hz).2⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) (fun y hy => ?_) hz
    obtain ⟨hys, hy0⟩ := connectedComponentIn_subset _ _ hy
    refine ⟨hys, fun h1 => ?_⟩
    simp [Piece.cutHeight, Piece.cutGauge, show φ y = 1 from h1] at hy0
    linarith
  obtain ⟨e⟩ := hball x hx
  obtain ⟨σ, hσ, hsign⟩ := exists_sign_boundary hφ hδ hX hbd
    (fun y hy h0 hs => (hdiscs _ (hdisc hy)).2.2 y ⟨mem_connectedComponentIn hy, h0, hs⟩)
    hx e hk
    (hDfin.subset fun z hz => ⟨connectedComponentIn_mono _ inter_subset_left hz.1, hz.2⟩) hlt
  exact hone Y (mem_image_of_mem _ hxA) (fun i => hYE ▸ hk i) σ hσ
    fun z hz h0 => hsign z (hYE.subset ⟨hz, h0.ge⟩) h0

end Canon.Sutured.Frame

end
