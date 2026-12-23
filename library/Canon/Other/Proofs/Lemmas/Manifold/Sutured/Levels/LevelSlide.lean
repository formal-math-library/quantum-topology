import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath

/-!
# Sliding a level to the levels near it

Where a level is transversal to the edge of a piece, to its sutures and to the rim of a sheet, off
their common points, so are the levels near it. A homeomorphism of the piece then takes the level
to each of them and keeps edge, sutures, filled sutures, rim and the circles parallel to filled
sutures.

## Main definitions

* `Canon.Sutured.Piece.IsTransverseLevel`: a level transversal to all of these.

## Main results

* `Canon.Sutured.Piece.IsTransverseLevel.eventually`
* `Canon.Sutured.Piece.IsTransverseLevel.eventually_transport`
* `Canon.Sutured.HasBigon.image`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A map that is continuous and injective on the ambient set carries bigons along. -/
theorem HasBigon.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U A B : Set X}
    {U' A' B' : Set Y} (h : HasBigon U A B) {f : X → Y} (hf : ContinuousOn f U)
    (hi : InjOn f U) (hU : MapsTo f U U') (hA : MapsTo f (U ∩ A) A')
    (hB : MapsTo f (U ∩ B) B') : HasBigon U' A' B' := by
  obtain ⟨g, ⟨⟨hc, hgi⟩, hu, hl⟩, hgU⟩ := h
  have hs : ∀ z : ℂ, ‖z‖ = 1 → g z ∈ U := fun z hz => hgU (mem_closedBall_zero_iff.2 hz.le)
  exact ⟨f ∘ g, ⟨⟨hf.comp hc hgU, hi.comp hgi hgU⟩, fun z hz => hA ⟨hs z hz.1, hu hz⟩,
    fun z hz => hB ⟨hs z hz.1, hl hz⟩⟩, hU.comp hgU⟩

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ}

/-- The level is regular and transversal to edge, sutures and rim, off the common points of the
last two. -/
structure IsTransverseLevel (P : Piece N) (φ : N → ℂ) (z : N → ℝ) (r : ℝ) : Prop where
  level : P.IsRegularLevel z r
  sutures : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)
  rim : ∀ x, P.height x = 0 → φ x = 1 → z x = r →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x)
  off_triple : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → z x ≠ r

/-- The functions cutting out edge, sutures and rim. -/
private def cutters (P : Piece N) (φ : N → ℂ) : Fin 3 → N → ℝ :=
  ![P.height, P.sign, fun y => (φ y).im]

/-- Edge, sutures and rim. -/
private def strata (P : Piece N) (φ : N → ℂ) : Fin 3 → Set N :=
  ![P.edge, P.sutures, P.rim φ]

/-- The height and the functions whose sets pass through the point are independent. -/
private def IsFree (P : Piece N) (φ : N → ℂ) (z : N → ℝ) (x : N) : Prop :=
  ∀ (c : ℝ) (v : Fin 3 → ℝ), ∃ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x w = c ∧
    ∀ i, x ∈ strata P φ i → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (cutters P φ i) x w = v i

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
private theorem contMDiff_cutters (hφ : P.IsSheet φ) :
    ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (cutters P φ i) :=
  Fin.forall_fin_succ.2 ⟨P.isCompactSide.contMDiff, Fin.forall_fin_two.2
    ⟨P.contMDiff_sign, Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
private theorem isClosed_strata (hφ : P.IsSheet φ) : ∀ i, IsClosed (strata P φ i) := by
  have hh : IsClosed P.edge := isClosed_eq P.isCompactSide.contMDiff.continuous continuous_const
  exact Fin.forall_fin_succ.2 ⟨hh, Fin.forall_fin_two.2
    ⟨hh.inter (isClosed_eq P.contMDiff_sign.continuous continuous_const),
      hh.inter (isClosed_eq hφ.contMDiff.continuous continuous_const)⟩⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Each point of a transverse level is free. -/
private theorem IsTransverseLevel.isFree (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (h : P.IsTransverseLevel φ z r) {x : N} (hx : z x = r) : IsFree P φ z x := fun c v => by
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    fun hf => (hf x).mdifferentiableAt (by simp)
  have hH := hd P.isCompactSide.contMDiff
  have hS := hd P.contMDiff_sign
  have hI := hd (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)
  by_cases he : x ∈ P.edge
  swap
  · obtain ⟨w, hw⟩ := exists_mfderiv_single (h.level.regular x hx) c
    exact ⟨w, hw, Fin.forall_fin_succ.2 ⟨fun h' => absurd h' he,
      Fin.forall_fin_two.2 ⟨fun h' => absurd h'.1 he, fun h' => absurd h'.1 he⟩⟩⟩
  by_cases hs : x ∈ P.sutures
  · obtain ⟨w, h1, h2, h3⟩ := exists_mfderiv_triple hH hS (hd hz) (h.sutures x hs.1 hs.2 hx)
      (v 0) (v 1) c
    exact ⟨w, h3, Fin.forall_fin_succ.2 ⟨fun _ => h1, Fin.forall_fin_two.2
      ⟨fun _ => h2, fun h' => absurd hx (h.off_triple x hs.1 hs.2 h'.2)⟩⟩⟩
  by_cases hr : x ∈ P.rim φ
  · obtain ⟨w, h1, h2, h3⟩ := exists_mfderiv_triple hH hI (hd hz) (h.rim x hr.1 hr.2 hx)
      (v 0) (v 2) c
    exact ⟨w, h3, Fin.forall_fin_succ.2 ⟨fun _ => h1, Fin.forall_fin_two.2
      ⟨fun h' => absurd h' hs, fun _ => h2⟩⟩⟩
  obtain ⟨w, h1, h2⟩ := exists_mfderiv_pair hH (hd hz) (h.level.transverse x he hx) (v 0) c
  exact ⟨w, h2, Fin.forall_fin_succ.2 ⟨fun _ => h1, Fin.forall_fin_two.2
    ⟨fun h' => absurd h' hs, fun h' => absurd h' hr⟩⟩⟩

omit [T2Space N] in
/-- Near a transverse level all points are free and none lies on sutures and rim. -/
private theorem IsTransverseLevel.eventually_isFree (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (h : P.IsTransverseLevel φ z r) :
    ∀ᶠ c in 𝓝 r, ∀ x, z x = c → IsFree P φ z x ∧ x ∉ P.sutures ∩ P.rim φ := by
  have hopen : ∀ x, z x = r → ∀ᶠ y in 𝓝 x, IsFree P φ z y ∧ y ∉ P.sutures ∩ P.rim φ :=
    fun x hx => (eventually_independent hz (contMDiff_cutters hφ) (isClosed_strata hφ)
      (h.isFree hφ hz hx)).and (((isClosed_strata hφ 1).inter (isClosed_strata hφ 2))
        |>.isOpen_compl.eventually_mem fun h' => h.off_triple x h'.1.1 h'.1.2 h'.2.2 hx)
  set G := interior {y | IsFree P φ z y ∧ y ∉ P.sutures ∩ P.rim φ} with hG
  have hclosed := ((isOpen_interior (s := {y | IsFree P φ z y ∧ y ∉ P.sutures ∩ P.rim φ})
    ).isClosed_compl.isCompact.image hz.continuous).isClosed
  have hr : r ∉ z '' Gᶜ := fun ⟨x, hx, hxr⟩ => hx (mem_interior_iff_mem_nhds.2 (hopen x hxr))
  filter_upwards [hclosed.isOpen_compl.eventually_mem hr] with c hc x hx
  exact interior_subset (s := {y | IsFree P φ z y ∧ y ∉ P.sutures ∩ P.rim φ})
    (not_not.1 fun h' => hc ⟨x, h', hx⟩)

omit [T2Space N] in
/-- The levels near a transverse one are transverse. -/
theorem IsTransverseLevel.eventually (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    (h : P.IsTransverseLevel φ z r) : ∀ᶠ c in 𝓝 r, P.IsTransverseLevel φ z c := by
  filter_upwards [h.eventually_isFree hφ hz] with c hc
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    fun hf x => (hf x).mdifferentiableAt (by simp)
  have hH := hd P.isCompactSide.contMDiff
  have hS := hd P.contMDiff_sign
  have hI := hd (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff)
  refine ⟨⟨fun x hx h0 => ?_, fun x hx hxc p => ?_⟩, fun x hx hs hxc p => ?_,
    fun x hx h1 hxc p => ?_, fun x hx hs h1 hxc => (hc x hxc).2 ⟨⟨hx, hs⟩, hx, h1⟩⟩
  · obtain ⟨w, hw, -⟩ := (hc x hx).1 1 0
    rw [h0] at hw
    exact one_ne_zero (α := ℝ) (hw.symm.trans rfl)
  · obtain ⟨w, hw, hwi⟩ := (hc x hxc).1 p.2 ![p.1, 0, 0]
    exact ⟨w, (mfderiv_pair_apply (hH x) (hd hz x) w).trans (Prod.ext (hwi 0 hx) hw)⟩
  · obtain ⟨w, hw, hwi⟩ := (hc x hxc).1 p.2.2 ![p.1, p.2.1, 0]
    exact ⟨w, (mfderiv_pair_apply (hH x) ((hS x).prodMk_space (hd hz x)) w).trans
      (Prod.ext (hwi 0 hx) ((mfderiv_pair_apply (hS x) (hd hz x) w).trans
        (Prod.ext (hwi 1 ⟨hx, hs⟩) hw)))⟩
  · obtain ⟨w, hw, hwi⟩ := (hc x hxc).1 p.2.2 ![p.1, 0, p.2.1]
    exact ⟨w, (mfderiv_pair_apply (hH x) ((hI x).prodMk_space (hd hz x)) w).trans
      (Prod.ext (hwi 0 hx) ((mfderiv_pair_apply (hI x) (hd hz x) w).trans
        (Prod.ext (hwi 2 ⟨hx, h1⟩) hw)))⟩

/-- A homeomorphism of the line that fixes all numbers outside an interval about `r` and takes `r`
to a given number in it. -/
private theorem exists_shift {δ c : ℝ} (hc : |c - r| < δ) :
    ∃ G : ℝ ≃ₜ ℝ, G r = c ∧ ∀ u, u ∉ Ioo (r - δ) (r + δ) → G u = u := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hc
  let g : ℝ → ℝ := fun u => u + (c - r) * max 0 (1 - |u - r| / δ)
  have hout : ∀ u, u ∉ Ioo (r - δ) (r + δ) → g u = u := fun u hu => by
    have h1 : δ ≤ |u - r| := by
      by_contra! h'
      exact hu ⟨by linarith [(abs_lt.1 h').1], by linarith [(abs_lt.1 h').2]⟩
    simp only [g, max_eq_left (sub_nonpos.2 ((one_le_div hδ).2 h1)), mul_zero, add_zero]
  have hmono : StrictMono g := by
    intro u v huv
    have hlip : |max 0 (1 - |u - r| / δ) - max 0 (1 - |v - r| / δ)| ≤ (v - u) / δ := by
      have h0 : |(0 : ℝ) - 0| ≤ (v - u) / δ := by
        rw [sub_zero, abs_zero]
        exact div_nonneg (sub_nonneg.2 huv.le) hδ.le
      refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le h0 ?_)
      rw [show 1 - |u - r| / δ - (1 - |v - r| / δ) = (|v - r| - |u - r|) / δ by ring,
        abs_div, abs_of_pos hδ]
      refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans ?_) hδ.le
      rw [show v - r - (u - r) = v - u by ring, abs_of_pos (sub_pos.2 huv)]
    have h2 : |(c - r) * (max 0 (1 - |u - r| / δ) - max 0 (1 - |v - r| / δ))| < v - u := by
      rw [abs_mul]
      calc |c - r| * _ ≤ |c - r| * ((v - u) / δ) :=
            mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
        _ < δ * ((v - u) / δ) := mul_lt_mul_of_pos_right hc (div_pos (sub_pos.2 huv) hδ)
        _ = v - u := mul_div_cancel₀ _ hδ.ne'
    show g u < g v
    simp only [g]
    linarith [(abs_lt.1 h2).2]
  have hcont : Continuous g := by fun_prop
  have hsurj : Surjective g := fun y => by
    have ha : g (min y (r - δ)) = min y (r - δ) := hout _ fun h' =>
      (min_le_right y (r - δ)).not_gt h'.1
    have hb : g (max y (r + δ)) = max y (r + δ) := hout _ fun h' =>
      (le_max_right y (r + δ)).not_gt h'.2
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc ((min_le_left _ _).trans (le_max_left _ _))
      hcont.continuousOn (show y ∈ Icc (g (min y (r - δ))) (g (max y (r + δ))) from
        ⟨by rw [ha]; exact min_le_left _ _, by rw [hb]; exact le_max_left _ _⟩)
    exact ⟨u, hu⟩
  refine ⟨(hmono.orderIsoOfSurjective g hsurj).toHomeomorph, ?_, hout⟩
  show g r = c
  simp [g]

/-- Sliding along a band: a homeomorphism of the piece lying over one of the line. -/
private theorem exists_slide (hφ : P.IsSheet φ) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {a b : ℝ}
    (hfree : ∀ x, z x ∈ Icc a b → IsFree P φ z x) :
    ∀ G : ℝ ≃ₜ ℝ, (∀ u, u ∉ Ioo a b → G u = u) → ∃ f g : N → N,
      ContinuousOn f P.side ∧ ContinuousOn g P.side ∧ LeftInvOn g f P.side ∧
      RightInvOn g f P.side ∧ MapsTo g P.side P.side ∧
      ∀ x ∈ P.side, f x ∈ P.side ∧ z (f x) = G (z x) ∧ (f x ∈ P.edge ↔ x ∈ P.edge) ∧
        (f x ∈ P.sutures ↔ x ∈ P.sutures) ∧ (f x ∈ P.rim φ ↔ x ∈ P.rim φ) ∧
        (f x ∈ P.filled ↔ x ∈ P.filled) ∧
        (P.IsParallelToFilled φ (f x) ↔ P.IsParallelToFilled φ x) := by
  have hZ0 : ∀ i x, x ∈ strata P φ i → cutters P φ i x = 0 :=
    Fin.forall_fin_succ.2 ⟨fun _ h => h, Fin.forall_fin_two.2
      ⟨fun _ h => h.2, fun x h => show (φ x).im = 0 by simp [h.2]⟩⟩
  have hre : ∀ x ∈ P.rim φ, ∀ᶠ y in 𝓝 x, 0 < (φ y).re := fun x hx =>
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).eventually_mem
      (show 0 < (φ x).re by simp [hx.2])
  have hrim : ∀ x y, 0 < (φ y).re → y ∈ P.side → x ∈ P.rim φ →
      (∀ k, x ∈ strata P φ k → cutters P φ k y = 0) → y ∈ P.rim φ := fun x y hy hys hx hk => by
    have hn : ‖φ y‖ = 1 := hφ.norm_eq_one y hys
    have him : (φ y).im = 0 := hk 2 hx
    refine ⟨hk 0 hx.1, Complex.ext ?_ (by simp [him])⟩
    rw [← Complex.abs_re_eq_norm.2 him, abs_of_pos hy] at hn
    simpa using hn
  obtain ⟨Φ, hΦ, h0, hadd, hpush⟩ := exists_band_push (K := P.side) (J := {(0 : Fin 3)}) (a := a)
    (b := b) hz (contMDiff_cutters hφ) ((P.isCompactSide.isCompact).inter_right
      (isClosed_Icc.preimage hz.continuous)) (isClosed_strata hφ)
    (fun x hx => hfree x hx.2) (fun i x _ => hZ0 i x)
    (fun x hx j hj => by
      rw [mem_singleton_iff.1 hj]
      exact ⟨hx.1, fun h => h⟩)
    (fun x _ => Eventually.of_forall fun y _ hy _ => hy 0 rfl)
    (Fin.forall_fin_succ.2 ⟨fun x _ hx => Eventually.of_forall fun y _ hk => hk 0 hx,
      Fin.forall_fin_two.2 ⟨fun x _ hx => Eventually.of_forall fun y _ hk =>
        ⟨hk 0 hx.1, hk 1 hx⟩, fun x _ hx => (hre x hx).mono fun y hy hyC hk =>
          hrim x y hy hyC.1 hx hk⟩⟩)
  intro G hG
  -- a point of the band goes along the flow as far as `H` asks
  have hkey : ∀ H : ℝ ≃ₜ ℝ, (∀ u, u ∉ Ioo a b → H u = u) → ∀ x ∈ P.side,
      let y := Φ (H (z x) - z x) x
      y ∈ P.side ∧ z y = H (z x) ∧ (∀ i, y ∈ strata P φ i ↔ x ∈ strata P φ i) ∧
        (y ∈ P.filled ↔ x ∈ P.filled) ∧
        (P.IsParallelToFilled φ y ↔ P.IsParallelToFilled φ x) := by
    intro H hH x hx
    by_cases hxb : z x ∈ Ioo a b
    swap
    · simp [hH _ hxb, h0, show x ∈ P.side from hx]
    have hIcc : H (z x) ∈ Icc a b := by
      by_contra hout
      have h1 := hH _ (fun h => hout (Ioo_subset_Icc_self h))
      exact hout ((H.injective h1).symm ▸ Ioo_subset_Icc_self hxb)
    set τ := H (z x) - z x
    have hxC : x ∈ P.side ∩ z ⁻¹' Icc a b := ⟨hx, Ioo_subset_Icc_self hxb⟩
    have hmove : ∀ t ∈ uIcc 0 τ, t ∈ Icc (a - z x) (b - z x) := fun t ht =>
      (uIcc_subset_Icc ⟨by linarith [hxb.1], by linarith [hxb.2]⟩
        ⟨by simp only [τ]; linarith [hIcc.1], by simp only [τ]; linarith [hIcc.2]⟩) ht
    obtain ⟨hy, hzy, hyi⟩ := hpush x hxC τ (hmove τ right_mem_uIcc)
    refine ⟨hy, by linarith [hzy], hyi, ?_, ?_⟩
    all_goals
      have hline : ∀ i, x ∈ strata P φ i →
          Φ τ x ∈ connectedComponentIn (strata P φ i) x := fun i hi => by
        refine (isPreconnected_uIcc.image _ ((hΦ.comp (continuous_id.prodMk continuous_const)
          ).continuousOn)).subset_connectedComponentIn ⟨0, left_mem_uIcc, h0 x⟩ ?_
          ⟨τ, right_mem_uIcc, rfl⟩
        rintro _ ⟨t, ht, rfl⟩
        exact ((hpush x hxC t (hmove t ht)).2.2 i).2 hi
    · constructor <;> intro hf
      · have hxs : x ∈ P.sutures := (hyi 1).1 (P.filled_subset hf)
        refine P.filled_components _ hf ?_
        show x ∈ connectedComponentIn (strata P φ 1) (Φ τ x)
        rw [← connectedComponentIn_eq (hline 1 hxs)]
        exact mem_connectedComponentIn hxs
      · exact P.filled_components _ hf (hline 1 (P.filled_subset hf))
    · constructor <;> intro hp
      · have hxr : x ∈ P.rim φ := (hyi 2).1 hp.1
        refine hp.of_mem_component ?_
        show x ∈ connectedComponentIn (strata P φ 2) (Φ τ x)
        rw [← connectedComponentIn_eq (hline 2 hxr)]
        exact mem_connectedComponentIn hxr
      · exact hp.of_mem_component (hline 2 hp.1)
  have hGs : ∀ u, u ∉ Ioo a b → G.symm u = u := fun u hu =>
    G.injective ((G.apply_symm_apply u).trans (hG u hu).symm)
  have hcont : ∀ H : ℝ ≃ₜ ℝ, Continuous fun x => Φ (H (z x) - z x) x := fun H =>
    hΦ.comp (((H.continuous.comp hz.continuous).sub hz.continuous).prodMk continuous_id)
  have hinv : ∀ H H' : ℝ ≃ₜ ℝ, (∀ u, H' (H u) = u) → (∀ u, u ∉ Ioo a b → H u = u) →
      ∀ x ∈ P.side, Φ (H' (z (Φ (H (z x) - z x) x)) - z (Φ (H (z x) - z x) x))
        (Φ (H (z x) - z x) x) = x := fun H H' hHH' hH x hx => by
    rw [(hkey H hH x hx).2.1, hHH', ← hadd, show z x - H (z x) + (H (z x) - z x) = 0 by ring, h0]
  refine ⟨fun x => Φ (G (z x) - z x) x, fun x => Φ (G.symm (z x) - z x) x, (hcont G).continuousOn,
    (hcont G.symm).continuousOn, fun x hx => hinv G G.symm G.symm_apply_apply hG x hx,
    fun x hx => hinv G.symm G G.apply_symm_apply hGs x hx,
    fun x hx => (hkey G.symm hGs x hx).1, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hkey G hG x hx
  exact ⟨h1, h2, h3 0, h3 1, h3 2, h4, h5⟩

/-- A homeomorphism of the piece takes a transverse level to each level near it and keeps edge,
sutures, filled sutures, rim and the circles parallel to filled sutures. -/
theorem IsTransverseLevel.eventually_transport (hφ : P.IsSheet φ)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (h : P.IsTransverseLevel φ z r) :
    ∀ᶠ c in 𝓝 r, ∃ f g : N → N,
      Pattern.IsTransport P.pattern P.pattern (z ⁻¹' {r}) (z ⁻¹' {c}) f g ∧
      ∀ x ∈ P.side, (f x ∈ P.rim φ ↔ x ∈ P.rim φ) ∧
        (P.IsParallelToFilled φ (f x) ↔ P.IsParallelToFilled φ x) := by
  obtain ⟨δ, hδ, hfree⟩ := Metric.eventually_nhds_iff.1 (h.eventually_isFree hφ hz)
  filter_upwards [ball_mem_nhds r (half_pos hδ)] with c hc
  rw [mem_ball, Real.dist_eq] at hc
  obtain ⟨G, hGr, hG⟩ := exists_shift hc
  obtain ⟨f, g, hf, hg, hgf, hfg, hgs, hkeep⟩ := exists_slide hφ hz
    (a := r - δ / 2) (b := r + δ / 2) (fun x hx => (hfree (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]) x rfl).1) G hG
  have hes : P.edge ⊆ P.side := fun x hx => (show P.height x = 0 from hx).ge
  refine ⟨f, g, ⟨hes, hes, hf, hg, fun x hx => (hkeep x hx).1, hgs, hgf, hfg,
    fun x hx => (hkeep x hx).2.2.1, fun x hx => (hkeep x (hes hx)).2.2.2.1,
    fun x hx => (hkeep x (hes hx)).2.2.2.2.2.1, fun x hx => ?_⟩,
    fun x hx => ⟨(hkeep x hx).2.2.2.2.1, (hkeep x hx).2.2.2.2.2.2⟩⟩
  show z (f x) = c ↔ z x = r
  rw [(hkeep x hx).2.1, ← hGr, G.injective.eq_iff]

end Piece

end Canon.Sutured

end
