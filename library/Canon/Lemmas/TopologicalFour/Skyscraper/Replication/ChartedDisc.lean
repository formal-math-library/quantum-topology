/-
A flat framed disc from a map onto the bidisc of a space with charts.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.Replication.CentreShift
import Canon.Lemmas.TopologicalFour.Skyscraper.Replication.FramedDisc
import Canon.Lemmas.TopologicalFour.Skyscraper.Replication.Model

/-!
# The disc in a space with charts

A compact space is mapped onto the bidisc with countably many singular values inside, nowhere
dense, and each of its points has a neighbourhood embedded in the model space, openly over the
open bidisc.  All fibres smaller than a Lebesgue number lie in one of these neighbourhoods, so
their values have local models; the other values form a compact countable set, which a horizontal
disc avoids.

* `TopologicalFour.Skyscraper.exists_isModel`: a model at a value with fibre in one chart.
* `TopologicalFour.Skyscraper.exists_framedDisc_of_charts`: the disc.
-/

open Metric Set Function
open scoped Topology

namespace TopologicalFour.Skyscraper

open BallToBall (IsBallMap IsModel over)

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A singular value inside the image whose fibre lies in a chart has a model. -/
theorem exists_isModel {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hrk : 1 < Module.rank ℝ W) {f : X → W} (hf : Continuous f) {S : Set W} (hSc : S.Countable)
    (hSd : IsNowhereDense S) (hinj : ∀ x y, f x = f y → f x ∉ S → x = y)
    (hsurj : ∀ z : W, ‖z‖ ≤ 1 → ∃ x, f x = z) {y : W} (hy : ‖y‖ < 1)
    (hys : ¬ (f ⁻¹' {y}).Subsingleton) {V : Set X} (hV : IsOpen V) (hyV : f ⁻¹' {y} ⊆ V)
    {j : X → W} (hj : ContinuousOn j V) (hji : InjOn j V)
    (hjo : ∀ O, IsOpen O → O ⊆ V ∩ f ⁻¹' ball 0 1 → IsOpen (j '' O)) :
    ∃ (φ : W → W) (z : W) (r : ℝ) (a : W → X) (c : W → W),
      IsBallMap φ ∧ IsModel φ {p : X × W | f p.1 = p.2} y z r a c := by
  -- a closed ball at `y` in the open bidisc, with preimage in the chart
  have hN : ball (0 : W) 1 ∩ (f '' Vᶜ)ᶜ ∈ 𝓝 y := by
    refine (isOpen_ball.inter (hV.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl).mem_nhds
      ⟨mem_ball_zero_iff.2 hy, ?_⟩
    rintro ⟨x, hxV, hx⟩
    exact hxV (hyV hx)
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hN
  have hpre : f ⁻¹' closedBall y r ⊆ V := fun x hx =>
    not_not.1 fun h => (hsub hx).2 ⟨x, h, rfl⟩
  obtain ⟨φ, T, z, s, a, c, ⟨hφc, hφm, hφs, hφid, hφsph, hTc, hTb, hTd, hφi⟩, hs, hzs, hc, hci,
    hco, hcz, hac, hai, him, heq⟩ := exists_model hrk hr
    ((isClosed_closedBall.preimage hf).isCompact) hf.continuousOn
    (fun v hv => hsurj v (mem_ball_zero_iff.1 (hsub hv).1).le) hSc hSd
    (fun x x' _ => hinj x x') (hj.mono hpre) (hji.mono hpre)
    (hjo _ (isOpen_ball.preimage hf) fun x hx =>
      ⟨hpre (ball_subset_closedBall hx), (hsub (ball_subset_closedBall hx)).1⟩)
  have hsT : BallToBall.singular φ ⊆ T := fun v hv => not_not.1 fun hvT =>
    hv fun x hx x' hx' => hφi x hx.1 x' hx'.1 (hx.2.trans hx'.2.symm) (by
      rwa [show φ x = v from hx.2])
  have hφ : IsBallMap φ := ⟨hφc, hφm, hφs,
    fun x hx => ⟨hφsph x hx, fun h => (hφid x h).symm ▸ h⟩, hTc.mono hsT, hsT.trans hTb,
    subset_empty_iff.1 ((interior_mono (closure_mono hsT)).trans hTd.le)⟩
  have hover : ∀ x, f x ∈ c '' closedBall z s →
      ∃ m ∈ over φ (closedBall z s), a m = x ∧ c (φ m) = f x := fun x hx => by
    have hx' : x ∈ a '' (closedBall 0 1 ∩ φ ⁻¹' closedBall z s) := him.symm.subset hx
    obtain ⟨m, hm, rfl⟩ := hx'
    exact ⟨m, hm, rfl, (heq m hm).symm⟩
  have hzsing : z ∈ BallToBall.singular φ := fun hz => hys fun x hx x' hx' => by
    obtain ⟨m, hm, hmx, hm'⟩ := hover x
      ⟨z, mem_closedBall_self hs.le, hcz.trans (show f x = y from hx).symm⟩
    obtain ⟨n, hn, hnx, hn'⟩ := hover x'
      ⟨z, mem_closedBall_self hs.le, hcz.trans (show f x' = y from hx').symm⟩
    have e1 : φ m = z := hci hm.2 (mem_closedBall_self hs.le)
      (hm'.trans ((show f x = y from hx).trans hcz.symm))
    have e2 : φ n = z := hci hn.2 (mem_closedBall_self hs.le)
      (hn'.trans ((show f x' = y from hx').trans hcz.symm))
    rw [← hmx, ← hnx, hz ⟨hm.1, e1⟩ ⟨hn.1, e2⟩]
  have hao : IsOpen (a '' over φ (ball z s)) := by
    convert hco.preimage hf using 1
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨φ m, hm.2, (heq m ⟨hm.1, ball_subset_closedBall hm.2⟩).symm⟩
    · rintro ⟨q, hq, e⟩
      obtain ⟨m, hm, hmx, hm'⟩ := hover x ⟨q, ball_subset_closedBall hq, e⟩
      refine ⟨m, ⟨hm.1, ?_⟩, hmx⟩
      rw [mem_preimage, hci hm.2 (ball_subset_closedBall hq) (hm'.trans e.symm)]
      exact hq
  refine ⟨φ, z, s, a, c, hφ, hcz ▸ BallToBall.isModel_graph hs hzsing hzs hac hai hao hc hci hco
    heq him.symm.subset⟩

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A map of a compact space with charts onto the bidisc, with countably many singular values
inside, nowhere dense, gives a box around the central disc that embeds with open interior and, on
its side, the values of the map, which it takes nowhere else on the boundary sphere. -/
theorem exists_framedDisc_of_charts (hrk : 1 < Module.rank ℝ (E₁ × E)) {f : X → E₁ × E}
    (hf : Continuous f) (hsurj : ∀ z : E₁ × E, ‖z‖ ≤ 1 → ∃ x, f x = z) {S : Set (E₁ × E)}
    (hSc : S.Countable) (hSd : IsNowhereDense S) (hSb : ∀ z ∈ S, ‖z‖ < 1)
    (hinj : ∀ x y, f x = f y → f x ∉ S → x = y)
    (hchart : ∀ x, ∃ V ∈ 𝓝 x, ∃ j : X → E₁ × E, ContinuousOn j V ∧ InjOn j V ∧
      ∀ O, IsOpen O → O ⊆ V ∩ f ⁻¹' ball 0 1 → IsOpen (j '' O)) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ < 1 ∧
      ∃ Φ : closedBall (0 : E₁ × E) 1 → X, Topology.IsEmbedding Φ ∧
        (∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E).1‖ = 1 →
          f (Φ z) = boxChart 0 hρ.ne' z) ∧
        (∀ z : closedBall (0 : E₁ × E) 1, ‖f (Φ z)‖ = 1 → ‖(z : E₁ × E).1‖ = 1) ∧
        IsOpen (Φ '' {z : closedBall (0 : E₁ × E) 1 | ‖(z : E₁ × E)‖ < 1}) := by
  have : ProperSpace E₁ := FiniteDimensional.proper ℝ E₁
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  choose V hVx j hj hji hjo using hchart
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
    (fun x => isOpen_interior (s := V x))
    (fun x _ => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hVx x)⟩)
  -- the values of the big fibres
  set P : Set (X × X) := {p | f p.1 = f p.2 ∧ δ ≤ dist p.1 p.2}
  set F : Set (E₁ × E) := (fun p : X × X => f p.1) '' P
  have hP : IsCompact P := ((isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).inter
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))).isCompact
  have hFS : F ⊆ S := by
    rintro _ ⟨⟨x, x'⟩, ⟨he, hd⟩, rfl⟩
    by_contra hS
    rw [hinj x x' he hS, dist_self] at hd
    exact hd.not_gt hδ
  obtain ⟨T, hTfix, hTlt, hTF⟩ := exists_centreShift (hSc.mono hFS)
    (hP.image (hf.comp continuous_fst)) fun z hz => hSb z (hFS hz)
  have hsurj' : ∀ z : E₁ × E, ‖z‖ ≤ 1 → ∃ x, (T ∘ f) x = z := fun z hz => by
    have hz' : ‖T.symm z‖ ≤ 1 := not_lt.1 fun h => by
      have h1 := hTfix _ h.le
      rw [T.apply_symm_apply] at h1
      rw [← h1] at h
      exact h.not_ge hz
    obtain ⟨x, hx⟩ := hsurj _ hz'
    exact ⟨x, by simp [hx]⟩
  have hdense : IsNowhereDense (T '' S) := by
    rw [IsNowhereDense] at hSd ⊢
    rw [← T.image_closure, ← T.image_interior, hSd, image_empty]
  suffices hmodel : ∀ v ∉ T '' F, ¬ ((T ∘ f) ⁻¹' {v}).Subsingleton →
      ∃ (φ : E₁ × E → E₁ × E) (z : E₁ × E) (r : ℝ) (a : E₁ × E → X) (c : E₁ × E → E₁ × E),
        IsBallMap φ ∧ IsModel φ {p : X × (E₁ × E) | (T ∘ f) p.1 = p.2} v z r a c by
    obtain ⟨ρ, hρ, hρ1, Φ, hΦ, hrange, hbd, hopen⟩ := exists_framedDisc_of_models (E₁ × E)
      (T.continuous.comp hf) hsurj' (p := (0 : E)) (by simp)
      (F := T '' F) (by rintro ⟨_, ⟨w, hw, rfl⟩, h⟩; exact hTF w hw h)
      ((hP.image (hf.comp continuous_fst)).image T.continuous) (hSc.image T) hdense
      (by rintro _ ⟨w, hw, rfl⟩; exact (hTlt w).2 (hSb w hw))
      (fun x y hxy hx => hinj x y (T.injective hxy) fun h => hx ⟨_, h, rfl⟩) hmodel
    rw [norm_zero, zero_add] at hρ1
    have hbox : ∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E).1‖ = 1 →
        ‖boxChart (0 : E) hρ.ne' (z : E₁ × E)‖ = 1 := fun z hz => by
      have h2 := (norm_snd_le (z : E₁ × E)).trans (mem_closedBall_zero_iff.1 z.2)
      rw [Prod.norm_def, boxChart_apply, hz, zero_add, norm_smul, Real.norm_of_nonneg hρ.le,
        max_eq_left]
      nlinarith [norm_nonneg (z : E₁ × E).2]
    have hside : ∀ z : closedBall (0 : E₁ × E) 1, ‖(z : E₁ × E).1‖ = 1 →
        f (Φ z) = boxChart 0 hρ.ne' z := fun z hz => by
      refine T.injective ?_
      rw [hTfix _ (hbox z hz).ge]
      exact hbd z (le_antisymm (mem_closedBall_zero_iff.1 z.2) (hz.symm.trans_le (norm_fst_le _)))
    refine ⟨ρ, hρ, hρ1, Φ, hΦ, hside, fun z hz => ?_, hopen⟩
    -- a value on the sphere lies on the side of the box, over which the map is injective
    have hmem : T (f (Φ z)) ∈ closedBall (0 : E₁) 1 ×ˢ closedBall (0 : E) ρ :=
      hrange.subset (mem_range_self z)
    rw [hTfix _ hz.ge] at hmem
    set w := (boxChart (0 : E) hρ.ne').symm (f (Φ z)) with hw
    have hwf : boxChart 0 hρ.ne' w = f (Φ z) := Homeomorph.apply_symm_apply _ _
    have hw1 : ‖w‖ ≤ 1 := (boxChart_mem_closedBall_iff hρ w).1 (by rw [hwf]; exact hmem)
    have hw2 : ‖w.1‖ = 1 := by
      rw [show w.1 = (f (Φ z)).1 by rw [← hwf, boxChart_apply]]
      refine le_antisymm (mem_closedBall_zero_iff.1 hmem.1) (not_lt.1 fun hlt => ?_)
      refine hz.not_lt ?_
      rw [Prod.norm_def]
      exact max_lt hlt ((mem_closedBall_zero_iff.1 hmem.2).trans_lt hρ1)
    have hzw : (⟨w, mem_closedBall_zero_iff.2 hw1⟩ : closedBall (0 : E₁ × E) 1) = z :=
      hΦ.injective (hinj _ _ ((hside ⟨w, _⟩ hw2).trans hwf) fun hS =>
        (hSb _ hS).ne (by rw [hside ⟨w, _⟩ hw2, hwf, hz]))
    exact hzw ▸ hw2
  intro v hvF hv
  have hfib : (T ∘ f) ⁻¹' {v} = f ⁻¹' {T.symm v} := by
    ext x
    exact ⟨fun h => show f x = T.symm v by rw [← show T (f x) = v from h, T.symm_apply_apply],
      fun h => show T (f x) = v by rw [show f x = T.symm v from h, T.apply_symm_apply]⟩
  have hv' : ¬ (f ⁻¹' {T.symm v}).Subsingleton := hfib ▸ hv
  obtain ⟨x, hx, x', hx', hne⟩ : ∃ x ∈ f ⁻¹' {T.symm v}, ∃ x' ∈ f ⁻¹' {T.symm v}, x ≠ x' := by
    simpa only [Set.Subsingleton, not_forall, exists_prop] using hv'
  have hvS : T.symm v ∈ S := not_not.1 fun h => hne
    (hinj x x' ((show f x = T.symm v from hx).trans (show f x' = T.symm v from hx').symm)
      (by rwa [show f x = T.symm v from hx]))
  obtain ⟨i, hi⟩ := hleb x (mem_univ x)
  have hpre : (T ∘ f) ⁻¹' ball 0 1 = f ⁻¹' ball 0 1 := by
    ext w; simp [hTlt]
  refine exists_isModel hrk (T.continuous.comp hf) (hSc.image T)
    hdense
    (fun a b h ha => hinj a b (T.injective h) fun h' => ha ⟨_, h', rfl⟩)
    hsurj' (by rw [← T.apply_symm_apply v]; exact (hTlt _).2 (hSb _ hvS)) hv
    isOpen_interior
    (fun w hw => hi (mem_ball.2 (not_le.1 fun hd => hvF ⟨T.symm v, ⟨(w, x),
      ⟨(show f w = T.symm v from hfib.subset hw).trans (show f x = T.symm v from hx).symm, hd⟩,
      hfib.subset hw⟩, T.apply_symm_apply v⟩))) ((hj i).mono interior_subset)
    ((hji i).mono interior_subset) fun O hO hsub => hjo i O hO
      (hsub.trans (hpre ▸ inter_subset_inter_left _ interior_subset))

end TopologicalFour.Skyscraper
