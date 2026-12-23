/-
Connectedness of the local models and of what is left after cutting discs out.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Discs
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Proper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Convex

/-!
# Connectedness in a model curve

Every model is connected: it is a double cover of a disc that is connected over one value.
Cutting closed discs out of a surface disconnects nothing: a locally constant function on the
core extends over the discs, because the collars are connected.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A set mapped to a disc, on which near any point every nearby value is taken, with finite
fibres, is connected if the fibre over one value lies in a connected subset. -/
theorem isPreconnected_of_fibre {f : ℂ → ℂ} {W S : Set ℂ} {R K : ℝ} {z₀ : ℂ}
    (hW : MapsTo f W (ball 0 R)) (hS : IsPreconnected S) (hSW : S ⊆ W) (hz₀ : z₀ ∈ ball (0 : ℂ) R)
    (hfib : ∀ u ∈ W, f u = z₀ → u ∈ S)
    (key : ∀ u ∈ W, ∀ z ∈ ball (0 : ℂ) R, ∃ r ∈ W, f r = z ∧ ‖u - r‖ ^ 2 ≤ K * ‖f u - z‖)
    (hfin : ∀ z, (W ∩ f ⁻¹' {z}).Finite) : IsPreconnected W := by
  suffices h : ∀ u v : Set ℂ, IsOpen u → IsOpen v → W ⊆ u ∪ v → W ∩ (u ∩ v) = ∅ → S ⊆ u → W ⊆ u by
    refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hWuv hd => ?_
    rcases (isPreconnected_iff_subset_of_disjoint.1 hS) u v hu hv (hSW.trans hWuv)
      (subset_eq_empty (inter_subset_inter_left _ hSW) hd) with hSu | hSv
    · exact Or.inl (h u v hu hv hWuv hd hSu)
    · exact Or.inr (h v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) hSv)
  intro u v hu hv hWuv hd hSu
  set G : Set ℂ := {z | z ∈ ball (0 : ℂ) R ∧ ∀ r ∈ W, f r = z → r ∈ u}
  set B : Set ℂ := {z | z ∈ ball (0 : ℂ) R ∧ ∃ r ∈ W, f r = z ∧ r ∈ v}
  have hsq : ∀ {a b : ℝ}, 0 < b → 0 ≤ a → a ^ 2 < b ^ 2 → a < b := fun hb _ h =>
    lt_of_pow_lt_pow_left₀ 2 hb.le h
  have hBo : IsOpen B := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hz, r, hrW, hrz, hrv⟩ => ?_
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv r hrv
    have hlim : Tendsto (fun z' => K * ‖f r - z'‖) (𝓝 z) (𝓝 0) := by
      have : Continuous fun z' => K * ‖f r - z'‖ := by fun_prop
      simpa [hrz] using this.tendsto z
    filter_upwards [isOpen_ball.mem_nhds hz, hlim.eventually_lt_const (pow_pos hε 2)]
      with z' hz' hlt
    obtain ⟨r', hr'W, hr'z, hle⟩ := key r hrW z' hz'
    refine ⟨hz', r', hr'W, hr'z, hεv ?_⟩
    rw [mem_ball, dist_comm, dist_eq_norm]
    exact hsq hε (norm_nonneg _) (hle.trans_lt hlt)
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun z ⟨hz, hall⟩ => ?_
    have hex : ∀ r ∈ W ∩ f ⁻¹' {z}, ∃ ε > 0, ball r ε ⊆ u := fun r hr =>
      Metric.isOpen_iff.1 hu r (hall r hr.1 hr.2)
    choose! e he heu using hex
    have hev : ∀ᶠ z' in 𝓝 z, ∀ r ∈ W ∩ f ⁻¹' {z}, K * ‖z' - z‖ < e r ^ 2 := by
      refine (hfin z).eventually_all.2 fun r hr => ?_
      have : Continuous fun z' => K * ‖z' - z‖ := by fun_prop
      exact (this.tendsto z).eventually_lt_const (by simpa using pow_pos (he r hr) 2)
    filter_upwards [isOpen_ball.mem_nhds hz, hev] with z' hz' hlt
    refine ⟨hz', fun x hxW hxz => ?_⟩
    obtain ⟨r, hrW, hrz, hle⟩ := key x hxW z hz
    refine heu r ⟨hrW, hrz⟩ ?_
    rw [mem_ball, dist_eq_norm]
    exact hsq (he r ⟨hrW, hrz⟩) (norm_nonneg _) (hle.trans_lt (hxz ▸ hlt r ⟨hrW, hrz⟩))
  by_contra hnot
  obtain ⟨x, hxW, hxu⟩ := Set.not_subset.1 hnot
  have hcover : ball (0 : ℂ) R ⊆ G ∪ B := fun z hz => by
    by_cases h : ∀ r ∈ W, f r = z → r ∈ u
    · exact Or.inl ⟨hz, h⟩
    · push Not at h
      obtain ⟨r, hrW, hrz, hru⟩ := h
      exact Or.inr ⟨hz, r, hrW, hrz, (hWuv hrW).resolve_left hru⟩
  obtain ⟨z, -, ⟨-, hG⟩, -, r, hrW, hrz, hrv⟩ := (convex_ball (0 : ℂ) R).isPreconnected G B hGo hBo
    hcover ⟨z₀, hz₀, hz₀, fun r hr hrz => hSu (hfib r hr hrz)⟩
    ⟨f x, hW hxW, hW hxW, x, hxW, rfl, (hWuv hxW).resolve_left hxu⟩
  exact (Set.ext_iff.1 hd r).1 ⟨hrW, hG r hrW hrz, hrv⟩

variable {c N n : ℕ} {w : Param c N n}

/-- The model at a critical point is connected. -/
theorem isPreconnected_pieceDom_inl (hw : ‖w‖ < 1 / 8) (j : Fin c) :
    IsPreconnected (pieceDom w (.inl j)) := by
  have hd := Param.norm_crit_lt hw j
  have hdom : pieceDom w (.inl j) = {u | ‖u ^ 2 + w.1 j‖ < 4} := by
    ext u
    simp only [mem_pieceDom, pieceRoom, mem_univ, true_and, pieceRadius, mem_ofPred_eq,
      Real.sqrt_lt' two_pos]
    norm_num
  rw [hdom]
  refine isPreconnected_of_fibre (f := fun u => u ^ 2 + w.1 j) (R := 4) (K := 1)
    (z₀ := 9 / 4 + w.1 j) (S := (fun r : ℝ => (r : ℂ)) '' Icc (-3 / 2) (3 / 2))
    (fun u hu => mem_ball_zero_iff.2 hu)
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [hr.1, hr.2]
  · rw [mem_ball_zero_iff]
    refine (norm_add_le _ _).trans_lt ?_
    norm_num
    linarith
  · intro u _ hu
    have hu' : u ^ 2 = ((3 / 2 : ℝ) : ℂ) ^ 2 := by
      have := add_right_cancel hu
      push_cast
      linear_combination this
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hu' with rfl | rfl
    · exact ⟨3 / 2, ⟨by norm_num, le_rfl⟩, rfl⟩
    · exact ⟨-(3 / 2), ⟨by norm_num, by norm_num⟩, by push_cast; ring⟩
  · intro u _ z hz
    obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (z - w.1 j) two_pos
    have hne : ∀ r : ℂ, r ^ 2 = z - w.1 j → r ^ 2 + w.1 j = z := fun r h => by
      rw [h, sub_add_cancel]
    have hmul : ∀ r : ℂ, r ^ 2 = z - w.1 j → ‖u ^ 2 + w.1 j - z‖ = ‖u - r‖ * ‖u + r‖ := by
      intro r h
      rw [← norm_mul]
      congr 1
      linear_combination h
    have hpick : ∀ r : ℂ, r ^ 2 = z - w.1 j → ‖u - r‖ ≤ ‖u + r‖ →
        ∃ r' ∈ {v : ℂ | ‖v ^ 2 + w.1 j‖ < 4},
        r' ^ 2 + w.1 j = z ∧ ‖u - r'‖ ^ 2 ≤ 1 * ‖u ^ 2 + w.1 j - z‖ := by
      intro r h hle
      refine ⟨r, by simpa [hne r h] using hz, hne r h, ?_⟩
      rw [one_mul, hmul r h, sq]
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    rcases le_total ‖u - r₀‖ ‖u + r₀‖ with h | h
    · exact hpick r₀ hr₀ h
    · exact hpick (-r₀) (by rw [neg_sq, hr₀]) (by simpa [← sub_eq_add_neg] using h)
  · intro z
    obtain ⟨r₀, hr₀⟩ := IsAlgClosed.exists_pow_nat_eq (z - w.1 j) two_pos
    refine ((finite_singleton (-r₀)).insert r₀).subset fun u hu => ?_
    have hu' : u ^ 2 = r₀ ^ 2 := by
      rw [hr₀, ← (hu.2 : u ^ 2 + w.1 j = z), add_sub_cancel_right]
    simpa using sq_eq_sq_iff_eq_or_eq_neg.1 hu'

/-- The model at a node is connected. -/
theorem isPreconnected_pieceDom_inr (hw : ‖w‖ < 1 / 8) (k : Fin N) (b : Bool) :
    IsPreconnected (pieceDom w (.inr (k, b))) := by
  obtain ⟨hd, ht'⟩ := Param.norm_node_lt hw k
  set d := (w.2.1 k).1
  set t := (w.2.1 k).2 with htdef
  by_cases ht : t = 0
  · have : pieceDom w (.inr (k, b)) = ball (-d) 2 := by
      ext u
      simp [mem_pieceDom, pieceRoom, pieceRadius, ← htdef, ht, d, dist_eq_norm]
    rw [this]
    exact (convex_ball _ _).isPreconnected
  cases b with
  | true =>
    have : pieceDom w (.inr (k, true)) = ∅ := by
      ext u
      simp [mem_pieceDom, pieceRoom, ← htdef, ht]
    rw [this]
    exact isPreconnected_empty
  | false =>
    have hdom : pieceDom w (.inr (k, false)) = {u | u ≠ 0 ∧ ‖u + t / u + d‖ < 2} := by
      ext u
      simp [mem_pieceDom, pieceRoom, pieceRadius, ← htdef, ht, d]
    rw [hdom]
    have htp : 0 < ‖t‖ := norm_pos_iff.2 ht
    obtain ⟨ω₀, hω⟩ := IsAlgClosed.exists_pow_nat_eq (t / (‖t‖ : ℂ)) two_pos
    have hωn : ‖ω₀‖ = 1 := by
      have := congrArg norm hω
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg htp.le, div_self htp.ne']
        at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
    have htω : t = (‖t‖ : ℂ) * ω₀ ^ 2 := by
      rw [hω, mul_div_cancel₀ _ (by exact_mod_cast htp.ne')]
    have hω0 : ω₀ ≠ 0 := norm_pos_iff.1 (by rw [hωn]; exact one_pos)
    have hval : ∀ r : ℝ, 0 < r →
        ((r : ℂ) * ω₀) + t / ((r : ℂ) * ω₀) = ((r + ‖t‖ / r : ℝ) : ℂ) * ω₀ := by
      intro r hr
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      conv_lhs => rw [htω]
      push_cast
      field_simp
    refine isPreconnected_of_fibre (f := fun u => u + t / u + d) (R := 2) (K := 3)
      (z₀ := ((5 / 4 + 4 * ‖t‖ / 5 : ℝ) : ℂ) * ω₀ + d)
      (S := (fun r : ℝ => (r : ℂ) * ω₀) '' Icc (4 * ‖t‖ / 5) (5 / 4))
      (fun u hu => mem_ball_zero_iff.2 hu.2)
      (isPreconnected_Icc.image _ (by fun_prop)) ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨r, ⟨hr₁, hr₂⟩, rfl⟩
      have hr : 0 < r := by linarith
      refine ⟨mul_ne_zero (by exact_mod_cast hr.ne') hω0, ?_⟩
      rw [hval r hr]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hωn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : r + ‖t‖ / r ≤ 5 / 4 + 4 * ‖t‖ / 5 := by
        rw [← sub_nonneg]
        have e : 5 / 4 + 4 * ‖t‖ / 5 - (r + ‖t‖ / r) = (5 / 4 - r) * (r - 4 * ‖t‖ / 5) / r := by
          field_simp
          ring
        rw [e]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hr.le
      linarith
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hωn, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · intro u hu he
      have hu0 : u ≠ 0 := hu.1
      have he' : u + t / u = ((5 / 4 + 4 * ‖t‖ / 5 : ℝ) : ℂ) * ω₀ := add_right_cancel he
      have hfac : (u - ((5 / 4 : ℝ) : ℂ) * ω₀) * (u - ((4 * ‖t‖ / 5 : ℝ) : ℂ) * ω₀) = 0 := by
        field_simp at he'
        push_cast at he' ⊢
        linear_combination he' + (-1 : ℂ) * htω
      rcases mul_eq_zero.1 hfac with h | h
      · exact ⟨5 / 4, ⟨by linarith, le_rfl⟩, (sub_eq_zero.1 h).symm⟩
      · exact ⟨4 * ‖t‖ / 5, ⟨le_rfl, by linarith⟩, (sub_eq_zero.1 h).symm⟩
    · intro u hu z hz
      obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq ((z - d) ^ 2 - 4 * t) two_pos
      set r := ((z - d) + q) / 2 with hr
      have hquad : r ^ 2 - (z - d) * r + t = 0 := by
        rw [hr]
        linear_combination hq / 4
      have hr0 : r ≠ 0 := fun h => ht (by simpa [h] using hquad)
      have hroot : r + t / r + d = z := by
        field_simp
        linear_combination hquad
      have hroot' : t / r + t / (t / r) + d = z := by
        rw [div_div_cancel₀ ht]
        linear_combination hroot
      have hu0 : u ≠ 0 := hu.1
      have hmul : ‖u - r‖ * ‖u - t / r‖ = ‖u‖ * ‖u + t / u + d - z‖ := by
        rw [← norm_mul, ← norm_mul]
        congr 1
        field_simp
        linear_combination (-u) * hquad
      have hu3 : ‖u‖ ≤ 3 := by
        refine (norm_lt_three hw (p := .inr (k, false)) ?_).le
        simpa [pieceRadius, ← htdef, d] using hu.2
      have hb : ‖u - r‖ * ‖u - t / r‖ ≤ 3 * ‖u + t / u + d - z‖ := by
        rw [hmul]
        exact mul_le_mul_of_nonneg_right hu3 (norm_nonneg _)
      rcases le_total ‖u - r‖ ‖u - t / r‖ with h | h
      · refine ⟨r, ⟨hr0, by rw [hroot]; exact mem_ball_zero_iff.1 hz⟩, hroot, ?_⟩
        calc ‖u - r‖ ^ 2 = ‖u - r‖ * ‖u - r‖ := sq _
          _ ≤ ‖u - r‖ * ‖u - t / r‖ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
          _ ≤ _ := hb
      · refine ⟨t / r, ⟨div_ne_zero ht hr0, by rw [hroot']; exact mem_ball_zero_iff.1 hz⟩, hroot',
          ?_⟩
        calc ‖u - t / r‖ ^ 2 = ‖u - t / r‖ * ‖u - t / r‖ := sq _
          _ ≤ ‖u - r‖ * ‖u - t / r‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
          _ ≤ _ := hb
    · intro z
      obtain ⟨q, hq⟩ := IsAlgClosed.exists_pow_nat_eq ((z - d) ^ 2 - 4 * t) two_pos
      refine ((finite_singleton ((z - d - q) / 2)).insert ((z - d + q) / 2)).subset ?_
      rintro u ⟨⟨hu0, -⟩, (hu : u + t / u + d = z)⟩
      have h : (u - (z - d + q) / 2) * (u - (z - d - q) / 2) = 0 := by
        field_simp at hu
        linear_combination (-1 / 4 : ℂ) * hq + hu
      simpa [sub_eq_zero] using mul_eq_zero.1 h

/-- Every model is connected. -/
theorem isPreconnected_pieceDom (hw : ‖w‖ < 1 / 8) : ∀ p, IsPreconnected (pieceDom w p)
  | .inl j => isPreconnected_pieceDom_inl hw j
  | .inr (k, b) => isPreconnected_pieceDom_inr hw k b

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C)

/-- The collars are connected. -/
theorem isPreconnected_collar (s : Cut F.crit C.nodes) : IsPreconnected (F.collar s) :=
  (Necks.isPreconnected_ring (0 : ℂ) zero_le_one 2).image _ ((F.coord _).continuousOn_symm.mono
    (sdiff_subset.trans (ball_subset_closedBall.trans (F.closedBall_subset _))))

/-- A locally constant function on the core extends over the cut discs. -/
theorem exists_extension {β : Type*} [TopologicalSpace β] [DiscreteTopology β] [Nonempty β]
    (φ : F.core → β) (hφ : Continuous φ) :
    ∃ ψ : C.carrier → β, Continuous ψ ∧ (∀ x : F.core, ψ x = φ x) ∧
      ∀ (s : Cut F.crit C.nodes) (z : ℂ), ‖z‖ < 2 →
        ψ ((F.coord (.inl s)).symm z) = ψ (F.center (.inl s)) := by
  classical
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  let base : Cut F.crit C.nodes → F.core := fun s => ⟨(F.coord (.inl s)).symm (3 / 2),
    F.collar_subset_core s (F.symm_mem_collar (by rw [h32]; norm_num) (by rw [h32]; norm_num))⟩
  have hcol : ∀ (s : Cut F.crit C.nodes) (x : F.core), (x : C.carrier) ∈ F.collar s →
      φ x = φ (base s) := by
    intro s x hx
    have hpre : IsPreconnected (Subtype.val ⁻¹' F.collar s : Set F.core) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 (by
        refine (congrArg IsPreconnected ?_).mpr (F.isPreconnected_collar s)
        exact Subset.antisymm (image_preimage_subset _ _) fun y hy =>
          ⟨⟨y, F.collar_subset_core s hy⟩, hy, rfl⟩)
    exact hpre.constant hφ.continuousOn hx
      (F.symm_mem_collar (s := s) (by rw [h32]; norm_num) (by rw [h32]; norm_num))
  let ψ : C.carrier → β := fun x => if hx : x ∈ F.core then φ ⟨x, hx⟩
    else if hs : ∃ s, x ∈ (F.coord (.inl s)).symm '' closedBall 0 1 then φ (base hs.choose)
    else Classical.arbitrary β
  have hdisc : ∀ (s : Cut F.crit C.nodes) (z : ℂ), ‖z‖ < 2 →
      ψ ((F.coord (.inl s)).symm z) = φ (base s) := by
    intro s z hz
    by_cases h1 : 1 < ‖z‖
    · have hx := F.symm_mem_collar (s := s) h1 hz
      exact (dif_pos (F.collar_subset_core s hx)).trans
        (hcol s ⟨_, F.collar_subset_core s hx⟩ hx)
    · have hn : (F.coord (.inl s)).symm z ∉ F.core := fun h =>
        h1 ((F.symm_mem_core_iff hz.le).1 h rfl)
      have hs : ∃ s', (F.coord (.inl s)).symm z ∈ (F.coord (.inl s')).symm '' closedBall 0 1 :=
        ⟨s, z, mem_closedBall_zero_iff.2 (not_lt.1 h1), rfl⟩
      simp only [ψ, dif_neg hn, dif_pos hs]
      obtain ⟨z', hz', he⟩ := hs.choose_spec
      rw [Sum.inl_injective (F.eq_of_symm_eq ((mem_closedBall_zero_iff.1 hz').trans one_le_two)
        hz.le he).1]
  refine ⟨ψ, ?_, fun x => dif_pos x.2, fun s z hz => ?_⟩
  · refine IsLocallyConstant.continuous (IsLocallyConstant.iff_eventually_eq _ |>.2 fun x => ?_)
    by_cases hx : x ∈ F.core
    · have h := (IsLocallyConstant.iff_continuous φ).2 hφ
      have h' := h.eventually_eq ⟨x, hx⟩
      rw [← F.core.2.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩]
      exact eventually_map.2 (h'.mono fun y hy => by simpa [ψ, hx] using hy)
    · obtain ⟨s, z, hz, rfl⟩ : ∃ s : Cut F.crit C.nodes,
          x ∈ (F.coord (.inl s)).symm '' closedBall 0 1 :=
        mem_iUnion.1 (not_not.1 hx)
      have hz2 : ‖z‖ < 2 := (mem_closedBall_zero_iff.1 hz).trans_lt one_lt_two
      filter_upwards [(F.isOpen_image_symm (.inl s) isOpen_ball ball_subset_closedBall).mem_nhds
        ⟨z, mem_ball_zero_iff.2 hz2, rfl⟩]
      rintro _ ⟨z', hz', rfl⟩
      rw [hdisc s z' (mem_ball_zero_iff.1 hz'), hdisc s z hz2]
  · rw [center, hdisc s z hz, hdisc s 0 (by simp)]

/-- Cutting the discs out leaves each component of `C` connected and not empty. -/
theorem isConnected_component_inter_core (x : C.carrier) :
    IsConnected (Subtype.val ⁻¹' connectedComponent x : Set F.core) := by
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have := C.compactSpace
  have hloc : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  refine ⟨?_, ?_⟩
  · by_cases hx : x ∈ F.core
    · exact ⟨⟨x, hx⟩, mem_connectedComponent⟩
    obtain ⟨s, z, hz, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    refine ⟨⟨(F.coord (.inl s)).symm (3 / 2), F.collar_subset_core s
      (F.symm_mem_collar (by rw [h32]; norm_num) (by rw [h32]; norm_num))⟩, ?_⟩
    have hpre : IsPreconnected ((F.coord (.inl s)).symm '' closedBall 0 2) :=
      (convex_closedBall _ _).isPreconnected.image _
        ((F.coord _).continuousOn_symm.mono (F.closedBall_subset _))
    exact hpre.subset_connectedComponent
      ⟨z, closedBall_subset_closedBall one_le_two hz, rfl⟩
      ⟨3 / 2, mem_closedBall_zero_iff.2 (by rw [h32]; norm_num), rfl⟩
  · refine isPreconnected_of_forall_constant fun f hf a ha b hb => ?_
    classical
    let φ : F.core → Bool := fun y =>
      if (y : C.carrier) ∈ connectedComponent x then f y else true
    have hK : IsClopen (connectedComponent x) :=
      ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
    have hK' : IsClopen (Subtype.val ⁻¹' connectedComponent x : Set F.core) :=
      hK.preimage continuous_subtype_val
    have hφ : Continuous φ := by
      refine continuous_if (fun y hy => ?_) ?_ continuous_const.continuousOn
      · change y ∈ frontier (Subtype.val ⁻¹' connectedComponent x : Set F.core) at hy
        rw [hK'.frontier_eq] at hy
        exact hy.elim
      · change ContinuousOn f (closure (Subtype.val ⁻¹' connectedComponent x : Set F.core))
        rwa [hK'.1.closure_eq]
    obtain ⟨ψ, hψ, hψφ, -⟩ := F.exists_extension φ hφ
    have h := isPreconnected_connectedComponent.constant hψ.continuousOn ha hb
    rwa [hψφ, hψφ, show φ a = f a from if_pos ha, show φ b = f b from if_pos hb] at h

end CoverDiscs

end StableMappingClass.Moduli
