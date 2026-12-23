/-
Staircases in an open set in general position to a given one.
-/
import Canon.Lemmas.Surface.FlatCover.Parity.Model
import Canon.Lemmas.Surface.FlatCover.Germs
import Canon.Lemmas.Surface.FlatCover.Star
import Mathlib.Data.Int.SuccPred
import Mathlib.Logic.Relation

/-!
# Staircases in general position

Any two regular points of a connected open set off a staircase are joined in the set by finitely
many segments whose ends are off the staircase and which meet it in finitely many points, none
of them an end of one of its pieces.

## Main results

* `Surface.FlatCover.StaircaseJoined`: joined by such segments.
* `Surface.FlatCover.IsPieces.staircaseJoined`: the existence.
* `Surface.FlatCover.StaircaseJoined.exists_pieces`: the segments as a family of pieces.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] (D : FlatCover G X)

/-- A segment of `U` from `x` to `y` in general position to a family of pieces: its ends are off
the family and it meets it in finitely many points, none of them an end of a piece. -/
def GeneralStep (g : ι → ℝ → X) (a : ι → ℝ) (U : Set X) (x y : X) : Prop :=
  ∃ (h : ℝ → X) (b : ℝ), 0 < b ∧ (D.IsHSeg h (Icc 0 b) ∨ D.IsVSeg h (Icc 0 b)) ∧ h 0 = x ∧
    h b = y ∧ MapsTo h (Icc 0 b) U ∧ x ∉ pieceSet g a ∧ y ∉ pieceSet g a ∧
      {r ∈ Icc 0 b | h r ∈ pieceSet g a}.Finite ∧ ∀ r ∈ Icc 0 b, ends g a (h r) = 0

/-- Points joined by segments of `U` in general position. -/
def StaircaseJoined (g : ι → ℝ → X) (a : ι → ℝ) (U : Set X) : X → X → Prop :=
  Relation.ReflTransGen (D.GeneralStep g a U)

variable {D} {g : ι → ℝ → X} {a : ι → ℝ} {U : Set X} {e : OpenPartialHomeomorph X ℂ}

/-- A finite set leaves some numbers of an interval. -/
theorem exists_mem_Ioo_notMem {A : Set ℝ} (hA : A.Finite) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    ∃ u ∈ Ioo (c - r) (c + r), u ∉ A := by
  obtain ⟨u, hu⟩ := ((Ioo_infinite (show c - r < c + r by linarith)).sdiff hA).nonempty
  exact ⟨u, hu.1, hu.2⟩

/-- Near a point there are points avoiding given coordinates in two charts. -/
theorem exists_near_avoiding {e' : OpenPartialHomeomorph X ℂ} {z : X} (he : e ∈ D.charts)
    (he' : e' ∈ D.charts) (hz : z ∈ e.source) (hz' : z ∈ e'.source) {W : Set X} (hW : W ∈ 𝓝 z)
    {A B A' B' : Set ℝ} (hA : A.Finite) (hB : B.Finite) (hA' : A'.Finite) (hB' : B'.Finite) :
    ∃ b ∈ W, b ∈ e.source ∧ b ∈ e'.source ∧ ((e b).re ∉ A ∧ (e b).im ∉ B) ∧
      (e' b).re ∉ A' ∧ (e' b).im ∉ B' := by
  obtain ⟨s, c, hc⟩ := D.compatible e he e' he' z ⟨hz, hz'⟩
  have hs : ((s : ℤ) : ℝ) ≠ 0 := by exact_mod_cast s.ne_zero
  have hsymm := e.continuousAt_symm (e.map_source hz)
  rw [ContinuousAt, e.left_inv hz] at hsymm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds
    (e.map_source hz)) (hsymm (inter_mem (inter_mem hW (e'.open_source.mem_nhds hz')) hc)))
  have hinj : ∀ t : ℝ, Function.Injective fun u : ℝ => ((s : ℤ) : ℝ) * u + t := fun t u v h =>
    mul_left_cancel₀ hs (add_right_cancel h)
  obtain ⟨u, hu, huA⟩ := exists_mem_Ioo_notMem (hA.union (hA'.preimage (hinj c.re).injOn))
    (half_pos hr) (e z).re
  obtain ⟨v, hv, hvB⟩ := exists_mem_Ioo_notMem (hB.union (hB'.preimage (hinj c.im).injOn))
    (half_pos hr) (e z).im
  have hw : (⟨u, v⟩ : ℂ) ∈ Metric.ball (e z) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |u - (e z).re| < r / 2 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 : |v - (e z).im| < r / 2 := abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
    simpa using by linarith
  obtain ⟨ht, ⟨hbW, hbs⟩, hbc⟩ := hball hw
  have hew := e.right_inv ht
  refine ⟨e.symm ⟨u, v⟩, hbW, e.map_target ht, hbs, ?_, ?_⟩
  · rw [hew]
    exact ⟨fun h => huA (Or.inl h), fun h => hvB (Or.inl h)⟩
  · simp only [mem_ofPred_eq] at hbc
    rw [hbc, hew]
    exact ⟨fun h => huA (Or.inr (by simpa using h)), fun h => hvB (Or.inr (by simpa using h))⟩

/-- **Bad coordinates.** In a compact piece of a chart the points of a family lie on finitely many
lines and the ends of pieces have finitely many coordinates. -/
theorem IsPieces.exists_bad [T2Space X] (hP : D.IsPieces g a) (he : e ∈ D.charts) {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ e.target) :
    ∃ A B : Set ℝ, A.Finite ∧ B.Finite ∧
      (∀ w ∈ K, e.symm w ∈ pieceSet g a → w.re ∈ A ∨ w.im ∈ B) ∧
      ∀ w ∈ K, ends g a (e.symm w) ≠ 0 → w.re ∈ A ∧ w.im ∈ B := by
  classical
  have hloc : ∀ w ∈ K, ∃ V ∈ 𝓝 w, ∀ v ∈ V, e.symm v ∈ pieceSet g a →
      v.re = w.re ∨ v.im = w.im := by
    intro w hw
    have ht := hKt hw
    by_cases hL : e.symm w ∈ pieceSet g a
    · obtain ⟨ρ, m, hρ, htar, -, hcount, hon, -⟩ := hP.exists_model he (e.map_target ht)
      rw [e.right_inv ht] at htar hon
      refine ⟨Metric.ball w ρ, Metric.ball_mem_nhds w hρ, fun v hv hvL => ?_⟩
      rcases eq_or_ne (e.symm v) (e.symm w) with h | h
      · exact Or.inl (by rw [← e.right_inv (htar hv), h, e.right_inv ht])
      obtain ⟨k, r, -, hk⟩ := hon _ (e.map_target (htar hv))
        (by rwa [e.right_inv (htar hv)]) hvL h
      rw [e.right_inv (htar hv)] at hk
      fin_cases k <;> simp [hk, pow_succ]
    · have h1 := (e.continuousAt_symm ht).tendsto (hP.isClosed_pieceSet.isOpen_compl.mem_nhds hL)
      exact ⟨_, h1, fun v hv hvL => absurd hvL hv⟩
  choose! V hV hVw using hloc
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover V hV
  have hC : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  set P : Set X := (fun i => g i 0) '' {i | (g i '' Icc 0 (a i) ∩ e.symm '' K).Nonempty} ∪
    (fun i => g i (a i)) '' {i | (g i '' Icc 0 (a i) ∩ e.symm '' K).Nonempty}
  have hPf : P.Finite := ((hP.locallyFinite.finite_nonempty_inter_compact hC).image _).union
    ((hP.locallyFinite.finite_nonempty_inter_compact hC).image _)
  refine ⟨Complex.re '' (T : Set ℂ) ∪ (fun x => (e x).re) '' P,
    Complex.im '' (T : Set ℂ) ∪ (fun x => (e x).im) '' P,
    (T.finite_toSet.image _).union (hPf.image _), (T.finite_toSet.image _).union (hPf.image _),
    fun w hw hL => ?_, fun w hw hend => ?_⟩
  · obtain ⟨t, ht, htw⟩ := mem_iUnion₂.1 (hT hw)
    exact (hVw t (hTK t ht) w htw hL).imp (fun h => Or.inl ⟨t, ht, h.symm⟩)
      fun h => Or.inl ⟨t, ht, h.symm⟩
  · obtain ⟨⟨i, t⟩, ⟨ht, hgt⟩, h0⟩ : ∃ p ∈ passages g a (e.symm w),
        p.2 = 0 ∨ p.2 = a p.1 := by
      by_contra! hno
      refine hend ?_
      rw [ends, (Set.ncard_eq_zero ((hP.finite_passages _).subset (sep_subset _ _))).2
        (eq_empty_iff_forall_notMem.2 fun p hp => (hno p hp.1).1 hp.2),
        (Set.ncard_eq_zero ((hP.finite_passages _).subset (sep_subset _ _))).2
        (eq_empty_iff_forall_notMem.2 fun p hp => (hno p hp.1).2 hp.2)]
    have hmeet : (g i '' Icc 0 (a i) ∩ e.symm '' K).Nonempty :=
      ⟨_, ⟨t, ht, hgt⟩, mem_image_of_mem _ hw⟩
    have hmem : e.symm w ∈ P := by
      simp only at h0 hgt
      rcases h0 with h0 | h0 <;> rw [h0] at hgt
      exacts [Or.inl ⟨i, hmeet, hgt⟩, Or.inr ⟨i, hmeet, hgt⟩]
    exact ⟨Or.inr ⟨_, hmem, by simp only [e.right_inv (hKt hw)]⟩,
      Or.inr ⟨_, hmem, by simp only [e.right_inv (hKt hw)]⟩⟩

/-- **Two legs.** Two points of a small chart ball which avoid the bad coordinates are joined by
a horizontal and a vertical segment in general position. -/
theorem staircaseJoined_of_avoiding (he : e ∈ D.charts) {w₀ : ℂ} {ρ : ℝ}
    (hsub : Metric.ball w₀ ρ ⊆ e.target ∩ e.symm ⁻¹' U) {A B : Set ℝ} (hA : A.Finite)
    (hB : B.Finite)
    (hAB : ∀ w ∈ Metric.ball w₀ ρ, e.symm w ∈ pieceSet g a → w.re ∈ A ∨ w.im ∈ B)
    (hend : ∀ w ∈ Metric.ball w₀ ρ, ends g a (e.symm w) ≠ 0 → w.re ∈ A ∧ w.im ∈ B)
    {p q : ℂ} (hp : p ∈ Metric.ball w₀ (ρ / 2)) (hq : q ∈ Metric.ball w₀ (ρ / 2))
    (hp' : p.re ∉ A ∧ p.im ∉ B) (hq' : q.re ∉ A ∧ q.im ∉ B) :
    D.StaircaseJoined g a U (e.symm p) (e.symm q) := by
  have hball : ∀ u v : ℂ, u ∈ Metric.ball w₀ (ρ / 2) → v ∈ Metric.ball w₀ (ρ / 2) →
      (⟨u.re, v.im⟩ : ℂ) ∈ Metric.ball w₀ ρ := by
    intro u v hu hv
    rw [Metric.mem_ball, dist_eq_norm] at hu hv ⊢
    refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 := (abs_re_le_norm (u - w₀)).trans_lt hu
    have h2 := (abs_im_le_norm (v - w₀)).trans_lt hv
    simp at h1 h2 ⊢
    linarith
  set c : ℂ := ⟨q.re, p.im⟩
  have hcm : c ∈ Metric.ball w₀ ρ := hball q p hq hp
  have hρ2 : ρ / 2 ≤ ρ := by linarith [dist_nonneg.trans_lt (Metric.mem_ball.1 hp)]
  have hpm := Metric.ball_subset_ball hρ2 hp
  have hqm := Metric.ball_subset_ball hρ2 hq
  -- a straight segment inside the ball
  have key : ∀ (u v : ℂ), u ∈ Metric.ball w₀ ρ → v ∈ Metric.ball w₀ ρ →
      u.re ∉ A → u.im ∉ B → v.re ∉ A → v.im ∉ B → (u.im = v.im ∨ u.re = v.re) →
      D.StaircaseJoined g a U (e.symm u) (e.symm v) := by
    intro u v hu hv huA huB hvA hvB hax
    rcases eq_or_ne u v with rfl | hne
    · exact Relation.ReflTransGen.refl
    refine Relation.ReflTransGen.single ?_
    set L := ‖v - u‖
    have hL : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    set γ : ℝ → ℂ := fun r => ((r / L : ℝ) : ℂ) * (v - u) + u
    have hγ : ∀ r ∈ Icc 0 L, γ r ∈ Metric.ball w₀ ρ := by
      intro r hr
      have := (convex_ball w₀ ρ).add_smul_sub_mem hu hv
        (t := r / L) ⟨div_nonneg hr.1 hL.le, (div_le_one hL).2 hr.2⟩
      rwa [add_comm, Complex.real_smul] at this
    have hγt : ∀ r ∈ Icc 0 L, γ r ∈ e.target := fun r hr => (hsub (hγ r hr)).1
    have hnat := D.isNatural_symm he
    refine ⟨fun r => e.symm (γ r), L, hL, ?_, by simp [γ], by simp [γ, hL.ne'],
      fun r hr => (hsub (hγ r hr)).2, fun h => (hAB u hu h).elim huA huB,
      fun h => (hAB v hv h).elim hvA hvB, ?_, fun r hr => ?_⟩
    · rcases hax with h | h
      · obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, v - u = ((σ : ℤ) : ℂ) * L := by
          have him : (v - u).im = 0 := by simp [h]
          rcases eq_or_eq_neg_of_abs_eq (abs_re_eq_norm.2 him) with h1 | h1
          · exact ⟨1, Complex.ext (by rw [h1]; simp [L]) (by rw [him]; simp)⟩
          · exact ⟨-1, Complex.ext (by rw [h1]; simp [L]) (by rw [him]; simp)⟩
        refine Or.inl (IsHSeg.congr (isHSeg_comp (f := e.symm) hnat σ u ?_) fun r _ => ?_)
        · intro r hr
          convert hγt r hr using 1
          simp only [γ, hσ]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hL.ne']
        · simp only [γ, hσ]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.2 hL.ne']
      · obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, v - u = ((σ : ℤ) : ℂ) * (L * I) := by
          have hre : (v - u).re = 0 := by simp [h]
          rcases eq_or_eq_neg_of_abs_eq (abs_im_eq_norm.2 hre) with h1 | h1
          · exact ⟨1, Complex.ext (by rw [hre]; simp) (by rw [h1]; simp [L])⟩
          · exact ⟨-1, Complex.ext (by rw [hre]; simp) (by rw [h1]; simp [L])⟩
        refine Or.inr (IsVSeg.congr (isVSeg_comp (f := e.symm) hnat σ u ?_) fun r _ => ?_)
        · intro r hr
          convert hγt r hr using 1
          simp only [γ, hσ]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hL.ne']
        · simp only [γ, hσ]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.2 hL.ne']
    · rcases hax with h | h
      · have hd : (v - u).re ≠ 0 := fun h0 => sub_ne_zero.2 hne.symm
          (Complex.ext h0 (by simp [h]))
        refine ((hA.preimage (f := fun r : ℝ => r / L * (v - u).re + u.re)
          (Function.Injective.injOn fun r s hrs => ?_))).subset fun r hr => ?_
        · exact (div_left_inj' hL.ne').1 (mul_right_cancel₀ hd (add_right_cancel hrs))
        · have := (hAB _ (hγ r hr.1) hr.2).resolve_right (by simp [γ, h]; exact hvB)
          simpa [γ] using this
      · have hd : (v - u).im ≠ 0 := fun h0 => sub_ne_zero.2 hne.symm
          (Complex.ext (by simp [h]) h0)
        refine ((hB.preimage (f := fun r : ℝ => r / L * (v - u).im + u.im)
          (Function.Injective.injOn fun r s hrs => ?_))).subset fun r hr => ?_
        · exact (div_left_inj' hL.ne').1 (mul_right_cancel₀ hd (add_right_cancel hrs))
        · have := (hAB _ (hγ r hr.1) hr.2).resolve_left (by simp [γ, h]; exact hvA)
          simpa [γ] using this
    · by_contra h0
      obtain ⟨h1, h2⟩ := hend _ (hγ r hr) h0
      rcases hax with h | h
      · exact hvB (by simpa [γ, h] using h2)
      · exact hvA (by simpa [γ, h] using h1)
  exact (key p c hpm hcm hp'.1 hp'.2 hq'.1 hp'.2 (Or.inl rfl)).trans
    (key c q hcm hqm hq'.1 hp'.2 hq'.1 hq'.2 (Or.inr rfl))

/-- A regular point of an open set has a small chart ball in the set, which misses the family if
the point does. -/
theorem exists_ball {z : X} (hz : z ∈ e.source) (hU : U ∈ 𝓝 z) :
    ∃ ρ > 0, Metric.closedBall (e z) ρ ⊆ e.target ∩ e.symm ⁻¹' U := by
  have h := e.continuousAt_symm (e.map_source hz)
  rw [ContinuousAt, e.left_inv hz] at h
  exact Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem (e.open_target.mem_nhds (e.map_source hz)) (h hU))

/-- Around a special point of an open set the regular points contain a connected punctured
star. -/
theorem exists_punctured_star {q : D.Special} {x : X} (hq : D.point q = some x) (hU : U ∈ 𝓝 x) :
    ∃ P : Set X, IsPreconnected P ∧ P.Nonempty ∧ P ⊆ U ∧ (∀ y ∈ P, ∃ e ∈ D.charts, y ∈ e.source) ∧
      insert x P ∈ 𝓝 x := by
  have hper : D.period q ≠ 0 := fun h => by
    rw [(D.period_eq_zero_iff q).1 h] at hq
    simp at hq
  have hev : ∀ j ∈ Finset.range (D.period q), ∀ᶠ s in 𝓝[>] (0 : ℝ),
      D.quarter q (j : ℤ) '' quarterDisc s ⊆ U := by
    intro j _
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (D.tendsto_point q x hq (j : ℤ) hU)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ D.radius_pos)] with s hs
    rintro _ ⟨z, hz, rfl⟩
    refine hsub ⟨?_, quarterDisc_mono (hs.2.le.trans (min_le_right _ _)) hz⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact hz.2.2.2.trans (hs.2.trans_le (min_le_left _ _))
  obtain ⟨s, hsU, hs⟩ := (((eventually_all_finset (Finset.range (D.period q))).2 hev).and
    (Ioo_mem_nhdsGT D.radius_pos)).exists
  have hmono := quarterDisc_mono (le_of_lt hs.2)
  have hcont : ∀ k, ContinuousOn (D.quarter q k) (quarterDisc s) := by
    intro k
    have h := (IsNatural.continuousOn (D.quarter_natural q k)).comp
      (f := fun z => I ^ k * z) (by fun_prop) (mapsTo_image _ (quarterDisc D.radius))
    exact (h.congr fun z _ => by simp [mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero)]).mono
      hmono
  refine ⟨⋃ k, D.quarter q k '' quarterDisc s, ?_, ?_, ?_, ?_, D.mem_nhds_point q x hq s hs⟩
  · refine IsPreconnected.iUnion_of_chain
      (fun k => ((convex_quarterDisc s).isPreconnected).image _ (hcont k)) fun k => ?_
    have h1 : ((s / 2 : ℝ) : ℂ) * I ∈ quarterDisc s :=
      ofReal_mul_I_mem_quarterDisc (by linarith [hs.1]) (by linarith [hs.1])
    refine ⟨_, mem_image_of_mem _ h1, ((s / 2 : ℝ) : ℂ),
      ofReal_mem_quarterDisc ⟨by linarith [hs.1], by linarith [hs.1]⟩, ?_⟩
    rw [Order.succ_eq_add_one, ← D.quarter_glue q k (s / 2) (by linarith [hs.1])
      (by linarith [hs.1, hs.2])]
  · exact ⟨_, mem_iUnion.2 ⟨0, mem_image_of_mem _
      (ofReal_mem_quarterDisc (t := s / 2) ⟨by linarith [hs.1], by linarith [hs.1]⟩)⟩⟩
  · refine iUnion_subset fun k => ?_
    have hp : (0 : ℤ) < D.period q := by exact_mod_cast Nat.pos_of_ne_zero hper
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hp.ne')
    rw [← quarter_eq_of_dvd q (Int.dvd_sub_self_of_emod_eq hj)]
    refine hsU j (Finset.mem_range.2 ?_)
    exact_mod_cast hj ▸ Int.emod_lt_of_pos k hp
  · rintro y hy
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact D.quarter_mem_source q k (hmono hz)

/-- Every neighbourhood of a point contains a regular point. -/
theorem exists_regular_mem (D : FlatCover G X) {z : X} {W : Set X} (hW : W ∈ 𝓝 z) :
    ∃ w ∈ W, ∃ e ∈ D.charts, w ∈ e.source := by
  by_cases h : ∀ q, D.point q ≠ some z
  · exact ⟨z, mem_of_mem_nhds hW, D.exists_chart _ h⟩
  · push Not at h
    obtain ⟨q, hq⟩ := h
    obtain ⟨P, -, ⟨p, hp⟩, hPW, hPr, -⟩ := exists_punctured_star hq hW
    exact ⟨p, hPW hp, hPr p hp⟩

/-- **Staircases in general position.** In a connected open set two regular points off a family
are joined by segments in general position to it. -/
theorem IsPieces.staircaseJoined [T2Space X] (hP : D.IsPieces g a) (hU : IsOpen U)
    (hUc : IsPreconnected U) {x y : X} (hxU : x ∈ U) (hyU : y ∈ U)
    (hxs : ∀ q, D.point q ≠ some x) (hys : ∀ q, D.point q ≠ some y) (hx : x ∉ pieceSet g a)
    (hy : y ∉ pieceSet g a) : D.StaircaseJoined g a U x y := by
  classical
  -- the regular points near which every position is reached
  let T : X → Prop := fun z => ∀ W ∈ 𝓝 z, ∀ e ∈ D.charts, z ∈ e.source → ∀ A B : Set ℝ,
    A.Finite → B.Finite → ∃ b ∈ W, b ∈ e.source ∧ ((e b).re ∉ A ∧ (e b).im ∉ B) ∧
      D.StaircaseJoined g a U x b
  let Reg : X → Prop := fun z => ∃ e ∈ D.charts, z ∈ e.source
  have hstep : ∀ z ∈ U, Reg z → ∀ᶠ w in 𝓝 z, Reg w ∧ (T z → T w) ∧ (T w → T z) := by
    rintro z hzU ⟨e, he, hz⟩
    obtain ⟨ρ, hρ, hsub⟩ := exists_ball hz (hU.mem_nhds hzU)
    obtain ⟨A, B, hA, hB, hAB, hend⟩ := hP.exists_bad he (isCompact_closedBall (e z) ρ)
      fun w hw => (hsub hw).1
    have legs : ∀ {p q : X}, p ∈ e.source → q ∈ e.source → dist (e p) (e z) < ρ / 2 →
        dist (e q) (e z) < ρ / 2 → (e p).re ∉ A ∧ (e p).im ∉ B → (e q).re ∉ A ∧ (e q).im ∉ B →
          D.StaircaseJoined g a U p q := by
      intro p q hp hq hpd hqd hp' hq'
      have := staircaseJoined_of_avoiding he ((Metric.ball_subset_closedBall).trans hsub) hA hB
        (fun w hw => hAB w (Metric.ball_subset_closedBall hw))
        (fun w hw => hend w (Metric.ball_subset_closedBall hw)) (Metric.mem_ball.2 hpd)
        (Metric.mem_ball.2 hqd) hp' hq'
      rwa [e.left_inv hp, e.left_inv hq] at this
    have hnear : ∀ᶠ w in 𝓝 z, w ∈ e.source ∧ dist (e w) (e z) < ρ / 2 :=
      (e.open_source.eventually_mem hz).and ((e.continuousAt hz).eventually
        (Metric.ball_mem_nhds _ (half_pos hρ)))
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hnear
    filter_upwards [hVo.mem_nhds hzV] with w hwV
    have move : ∀ {z₁ z₂ : X}, z₁ ∈ V → z₂ ∈ V → T z₁ → T z₂ := by
      intro z₁ z₂ h₁ h₂ hT W hW e' he' hz' A' B' hA' hB'
      obtain ⟨p, hpV, hps, hp', hxp⟩ := hT V (hVo.mem_nhds h₁) e he (hV z₁ h₁).1 A B hA hB
      obtain ⟨b, ⟨hbW, hbV⟩, hbs, hbs', hb, hb'⟩ := exists_near_avoiding he he' (hV z₂ h₂).1 hz'
        (inter_mem hW (hVo.mem_nhds h₂)) hA hB hA' hB'
      exact ⟨b, hbW, hbs', hb', hxp.trans (legs hps hbs (hV p hpV).2 (hV b hbV).2 hp' hb)⟩
    exact ⟨⟨e, he, (hV w hwV).1⟩, move hzV hwV, move hwV hzV⟩
  have hreg : ∀ {z : X}, (∀ q, D.point q ≠ some z) → Reg z := fun h => D.exists_chart _ h
  -- near the start every position is reached
  have hTx : T x := by
    intro W hW e' he' hx' A' B' hA' hB'
    obtain ⟨e, he, hxe⟩ := hreg hxs
    obtain ⟨ρ, hρ, hsub⟩ := exists_ball hxe
      (inter_mem (hU.mem_nhds hxU) (hP.isClosed_pieceSet.isOpen_compl.mem_nhds hx))
    obtain ⟨b, ⟨hbW, hbd⟩, hbs, hbs', -, hb'⟩ := exists_near_avoiding he he' hxe hx'
      (inter_mem hW ((e.continuousAt hxe) (Metric.ball_mem_nhds _ (half_pos hρ))))
      finite_empty finite_empty hA' hB'
    refine ⟨b, hbW, hbs', hb', ?_⟩
    have hfree : ∀ w ∈ Metric.ball (e x) ρ, e.symm w ∉ pieceSet g a := fun w hw =>
      (hsub (Metric.ball_subset_closedBall hw)).2.2
    have := staircaseJoined_of_avoiding (g := g) (a := a) (U := U) he (w₀ := e x) (ρ := ρ)
      (fun w hw => ⟨(hsub (Metric.ball_subset_closedBall hw)).1,
        (hsub (Metric.ball_subset_closedBall hw)).2.1⟩) finite_empty finite_empty
      (fun w hw h => absurd h (hfree w hw))
      (fun w hw h => absurd (hP.mem_pieceSet_iff.2 fun h0 => h (ends_eq_zero_of_multiplicity
        (hP.finite_passages _) h0)) (hfree w hw))
      (Metric.mem_ball_self (half_pos hρ)) hbd ⟨notMem_empty _, notMem_empty _⟩
      ⟨notMem_empty _, notMem_empty _⟩
    rwa [e.left_inv hxe, e.left_inv hbs] at this
  -- the two open pieces of the set
  set R := {z | ∀ᶠ w in 𝓝 z, Reg w → T w}
  set R' := {z | ∀ᶠ w in 𝓝 z, Reg w → ¬ T w}
  have hR : IsOpen R := isOpen_setOfPred_eventually_nhds
  have hR' : IsOpen R' := isOpen_setOfPred_eventually_nhds
  have hregdense : ∀ z : X, ∀ W ∈ 𝓝 z, (∃ w ∈ W, Reg w) := fun z W hW =>
    D.exists_regular_mem hW
  have hdisj : R ∩ R' = ∅ := eq_empty_iff_forall_notMem.2 fun z ⟨h1, h2⟩ => by
    obtain ⟨w, ⟨hw1, hw2⟩, hw⟩ := hregdense z _ (inter_mem h1 h2)
    exact hw2 hw (hw1 hw)
  have hcover : U ⊆ R ∪ R' := by
    intro z hzU
    by_cases h : ∀ q, D.point q ≠ some z
    · by_cases hT : T z
      · exact Or.inl ((hstep z hzU (hreg h)).mono fun w hw _ => hw.2.1 hT)
      · exact Or.inr ((hstep z hzU (hreg h)).mono fun w hw _ hTw => hT (hw.2.2 hTw))
    · push Not at h
      obtain ⟨q, hq⟩ := h
      obtain ⟨P, hPc, -, hPU, hPr, hPn⟩ := exists_punctured_star hq (hU.mem_nhds hzU)
      have hzreg : ¬ Reg z := fun ⟨e, he, hze⟩ => D.notMem_source q z hq e he hze
      have hconst : ∀ p ∈ P, ∀ p' ∈ P, T p → T p' := by
        intro p hp p' hp' hT
        refine hPc.induction₂ (fun u v => T u ↔ T v) (fun u hu => ?_) (fun _ _ _ _ _ _ => Iff.trans)
          (fun _ _ _ _ => Iff.symm) hp hp' |>.1 hT
        exact eventually_nhdsWithin_of_eventually_nhds
          ((hstep u (hPU hu) (hPr u hu)).mono fun w hw => ⟨hw.2.1, hw.2.2⟩)
      by_cases hT : ∃ p ∈ P, T p
      · obtain ⟨p, hp, hTp⟩ := hT
        refine Or.inl (mem_of_superset hPn ?_)
        rintro w (rfl | hw) hwr
        exacts [absurd hwr hzreg, hconst p hp w hw hTp]
      · refine Or.inr (mem_of_superset hPn ?_)
        rintro w (rfl | hw) hwr hTw
        exacts [hzreg hwr, hT ⟨w, hw, hTw⟩]
  have hxR : x ∈ R := (hstep x hxU (hreg hxs)).mono fun w hw _ => hw.2.1 hTx
  have hUR : U ⊆ R := hUc.subset_left_of_subset_union hR hR'
    (disjoint_iff_inter_eq_empty.2 hdisj) hcover ⟨x, hxU, hxR⟩
  have hTy : T y := (hUR hyU).self_of_nhds (hreg hys)
  -- the last two legs
  obtain ⟨e, he, hye⟩ := hreg hys
  obtain ⟨ρ, hρ, hsub⟩ := exists_ball hye
    (inter_mem (hU.mem_nhds hyU) (hP.isClosed_pieceSet.isOpen_compl.mem_nhds hy))
  obtain ⟨b, hbd, hbs, -, hxb⟩ := hTy _
    ((e.continuousAt hye) (Metric.ball_mem_nhds _ (half_pos hρ))) e he hye ∅ ∅ finite_empty
    finite_empty
  have hfree : ∀ w ∈ Metric.ball (e y) ρ, e.symm w ∉ pieceSet g a := fun w hw =>
    (hsub (Metric.ball_subset_closedBall hw)).2.2
  have := staircaseJoined_of_avoiding (g := g) (a := a) (U := U) he (w₀ := e y) (ρ := ρ)
    (fun w hw => ⟨(hsub (Metric.ball_subset_closedBall hw)).1,
      (hsub (Metric.ball_subset_closedBall hw)).2.1⟩) finite_empty finite_empty
    (fun w hw h => absurd h (hfree w hw))
    (fun w hw h => absurd (hP.mem_pieceSet_iff.2 fun h0 => h (ends_eq_zero_of_multiplicity
      (hP.finite_passages _) h0)) (hfree w hw))
    hbd (Metric.mem_ball_self (half_pos hρ)) ⟨notMem_empty _, notMem_empty _⟩
    ⟨notMem_empty _, notMem_empty _⟩
  rw [e.left_inv hbs, e.left_inv hye] at this
  exact hxb.trans this

/-- The segments of a staircase in general position as a finite family of pieces, each beginning
at one of the vertices and ending at the next. -/
theorem StaircaseJoined.exists_pieces {x y : X} (h : D.StaircaseJoined g a U x y) :
    ∃ (n : ℕ) (k : Fin n → ℝ → X) (b : Fin n → ℝ) (v : Fin (n + 1) → X), D.IsPieces k b ∧
      v 0 = x ∧ v (Fin.last n) = y ∧ (∀ i, k i 0 = v i.castSucc ∧ k i (b i) = v i.succ) ∧
      (∀ i, MapsTo (k i) (Icc 0 (b i)) U) ∧ (∀ i, k i 0 ∉ pieceSet g a ∧ k i (b i) ∉ pieceSet g a) ∧
      ∀ i, {r ∈ Icc 0 (b i) | k i r ∈ pieceSet g a}.Finite ∧
        ∀ r ∈ Icc 0 (b i), ends g a (k i r) = 0 := by
  induction h with
  | refl =>
    exact ⟨0, Fin.elim0, Fin.elim0, fun _ => x,
      ⟨fun i => i.elim0, fun i => i.elim0, locallyFinite_of_finite _⟩, rfl, rfl,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | @tail p q _ hstep ih =>
    obtain ⟨n, k, b, v, hk, h0, h1, hvv, hU, hoff, hgen⟩ := ih
    obtain ⟨f, c, hc, hseg, hf0, hf1, hfU, hpL, hqL, hfin, hend⟩ := hstep
    refine ⟨n + 1, Fin.snoc k f, Fin.snoc b c, Fin.snoc v q,
      ⟨fun i => ?_, fun i => ?_, locallyFinite_of_finite _⟩, ?_, ?_, fun i => ?_, fun i => ?_,
      fun i => ?_, fun i => ?_⟩
    all_goals try induction i using Fin.lastCases
    all_goals try simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.succ_last, Fin.succ_castSucc]
    · exact hc
    · exact hk.length_pos _
    · exact hseg
    · exact hk.isSeg _
    · rw [show (0 : Fin (n + 1 + 1)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc, h0]
    · exact ⟨hf0.trans h1.symm, hf1⟩
    · exact hvv _
    · exact hfU
    · exact hU _
    · exact ⟨hf0 ▸ hpL, hf1 ▸ hqL⟩
    · exact hoff _
    · exact ⟨hfin, hend⟩
    · exact hgen _

end Surface.FlatCover
