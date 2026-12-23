import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Tube
import Canon.Other.Proofs.Lemmas.Topology.GaugeSlab

/-!
# The band about the part of a disc that goes

The open part that goes has a product neighbourhood off the patches, with what is swept on one side
of it and nothing swept on the other.

## Main results

* `Canon.Sutured.Frame.IsReroute.subset_or_disjoint_swept`
* `Canon.Sutured.Frame.IsReroute.exists_bridge`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}

/-- A connected set off what moves is swept wholly or not at all. -/
theorem IsReroute.subset_or_disjoint_swept (h : F.IsReroute b s D B G X) {S : Set N}
    (hS : IsPreconnected S) (hside : S ⊆ P.side) (hmove : Disjoint S (D \ B ∪ G)) :
    S ⊆ X ∨ Disjoint S X := by
  refine or_iff_not_imp_right.2 fun hne w hw => ?_
  obtain ⟨v, hv, hvX⟩ := not_disjoint_iff.1 hne
  by_contra hwX
  let U := interior {y | y ∈ P.side → y ∈ X}
  have hU : ∀ z ∈ S, z ∈ X → z ∈ U := fun z hz hzX => mem_interior_iff_mem_nhds.2
    ((h.eventually_swept z (hside hz) (disjoint_left.1 hmove hz)).mono fun y hy hs => (hy hs).2 hzX)
  obtain ⟨z, hz, hzU, hzX⟩ := hS U Xᶜ isOpen_interior h.isClosed_swept.isOpen_compl
    (fun z hz => (em (z ∈ X)).imp (hU z hz) id) ⟨v, hv, hU v hv hvX⟩ ⟨w, hw, hwX⟩
  exact hzX (interior_subset hzU (hside hz))

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A band about the open part that goes: it is simply connected and its two halves, swept and
not, are path connected. -/
theorem IsReroute.exists_bridge (h : F.IsReroute b s D B G X) {R : Set N}
    (hR : R = {y | 0 < P.height y ∧ (∀ i, F.core i y < 0) ∧ F.disc y ≠ 1} \ G) :
    ∃ W : Set N, IsOpen W ∧ (D \ B) ∩ {y | 0 < P.height y} ⊆ W ∧
      W ⊆ R ∪ (D \ B) ∩ {y | 0 < P.height y} ∧ IsSimplyConnected W ∧
      IsPathConnected (W ∩ R ∩ X) ∧ IsPathConnected ((W ∩ R) \ X) := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hDd := F.subset_discSet h.mem_discs
  set K := (D \ B) ∩ {y | 0 < P.height y}
  let g : N → ℝ := fun y => s * (F.disc y).im
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := contMDiff_const.mul him
  have hmd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  have hgd : ∀ x (w : TangentSpace (𝓡 3) x),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x w) =
        s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x w) := fun x w => by
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x = _ from ((hmd him x).hasMFDerivAt.const_smul s).mfderiv]
    rfl
  let σ : Bool → N → ℝ := fun j => bif j then b else P.height
  let Z : Bool → Set N := fun j => bif j then B ∩ G else P.edge
  have hσ : ∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (σ j) := by
    rintro (_ | _); exacts [P.isCompactSide.contMDiff, h.contMDiff]
  have hZ : ∀ j, IsClosed (Z j) := by
    rintro (_ | _)
    exacts [P.isCompact_edge.isClosed, h.isClosed_kept.inter h.isCompact_patches.isClosed]
  set Kc := (D \ B ∪ G) ∩ D
  have hKc : IsCompact Kc := (F.isCompact_of_mem_discs h.mem_discs).inter_left h.isClosed_moved
  have hKcG : ∀ x ∈ Kc, x ∈ G → x ∈ B ∩ G :=
    fun x hx hG => ⟨h.inter_discSet ⟨hG, hDd hx.2⟩, hG⟩
  have hind : ∀ x ∈ Kc, ∀ (c : ℝ) (v : Bool → ℝ), ∃ w,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x w = c ∧
        ∀ j, x ∈ Z j → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ j) x w = v j := by
    intro x hx c v
    have key : ∀ w, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x w = (s * c : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x w = (c : ℝ) := fun w hw => by
      refine (hgd x w).trans ?_
      show s * _ = c
      rw [hw, ← mul_assoc, h.mul_self_sign, one_mul]
    by_cases hA : x ∈ B ∩ G
    · by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2, hw3⟩ := exists_mfderiv_triple (hmd P.isCompactSide.contMDiff x)
          (hmd h.contMDiff x) (hmd him x) (h.transverse_edge x hA h0) (v false) (v true) (s * c)
        exact ⟨w, key w hw3, fun j _ => by cases j; exacts [hw1, hw2]⟩
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd h.contMDiff x) (hmd him x)
          (h.transverse_disc x hA) (v true) (s * c)
        refine ⟨w, key w hw2, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj h0, hw1]
    · by_cases h0 : P.height x = 0
      · obtain ⟨w, hw1, hw2⟩ := exists_mfderiv_pair (hmd P.isCompactSide.contMDiff x) (hmd him x)
          (F.transverse_edge x (hDd hx.2) h0) (v false) (s * c)
        refine ⟨w, key w hw2, ?_⟩
        rintro (_ | _) hj
        exacts [hw1, absurd hj hA]
      · obtain ⟨w, hw⟩ := exists_mfderiv_single (F.regular x (hDd hx.2)) (s * c)
        refine ⟨w, key w hw, ?_⟩
        rintro (_ | _) hj
        exacts [absurd hj h0, absurd hj hA]
  -- where the discs read in their imaginary part and what stays near the arcs in `b`
  set O₁ : Set N := interior {y | (∀ c : ℝ, ∀ v : Bool → ℝ, ∃ w,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y w = c ∧
        ∀ j, y ∈ Z j → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (σ j) y w = v j) ∧
    (∀ i, F.core i y < 0) ∧ 0 < (F.disc y).re ∧ (y ∈ discSet P F.core F.disc → y ∈ D)}
  have hO₁ : Kc ⊆ O₁ := fun x hx => mem_interior_iff_mem_nhds.2 <|
    (eventually_independent hg hσ hZ (hind x hx)).and <|
      (eventually_all.2 fun i => (F.continuous_core i).continuousAt.eventually_lt
        continuousAt_const (h.core_neg x hx.1 i)).and <|
      (continuousAt_const.eventually_lt
        (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt
        (show (0 : ℝ) < (F.disc x).re by simp [show F.disc x = 1 from (hDd hx.2).2])).and
        (F.eventually_mem_of_mem_discs h.mem_discs hx.2)
  obtain ⟨C, hC, hKcC, hCO⟩ := exists_compact_between hKc isOpen_interior hO₁
  obtain ⟨Y, L, V, W, hY, hL, hY0, hV, hCV, hYg, hW⟩ := exists_constrained_field hg hσ hC hZ
    fun x hx => (interior_subset (hCO hx)).1
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hL hY0
  have hΦ := contMDiff_flow_of_eq_zero hY h0 hint hL hY0
  set O₂ : Set N := interior {y | y ∈ D → (y ∈ B ↔ 0 ≤ b y)}
  obtain ⟨U, hU, hKcU, hUC⟩ := exists_compact_between hKc isOpen_interior hKcC
  have hAK : B ∩ G ⊆ Kc := fun x hx => ⟨.inr hx.2, h.subset_disc hx.1⟩
  obtain ⟨Ua, hUa, hAUa, hUaW⟩ := exists_compact_between
    (h.isCompact_patches.inter_left h.isClosed_kept) ((hW true).1.inter isOpen_interior)
    (show B ∩ G ⊆ W true ∩ O₂ from fun x hx => ⟨(hW true).2.1
      ⟨interior_subset (hKcC (hAK hx)), hx⟩,
      mem_interior_iff_mem_nhds.2 (h.eventually_kept_arcs x hx)⟩)
  obtain ⟨Uo, hUo, hKUo, hUoG⟩ := exists_compact_between (hKc.diff isOpen_interior)
    h.isCompact_patches.isClosed.isOpen_compl
    (show Kc \ interior Ua ⊆ Gᶜ from fun x hx hG => hx.2 (hAUa (hKcG x hx.1 hG)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((hU.eventually_forall_of_forall_eventually (P := fun (t : ℝ) x => Φ t x ∈ interior C)
      fun x hx => hΦ.continuous.continuousAt.eventually_mem (isOpen_interior.mem_nhds
        (show Φ ((0 : ℝ), x).1 ((0 : ℝ), x).2 ∈ interior C by simpa [h0] using hUC hx))).and
    ((hUa.eventually_forall_of_forall_eventually (P := fun (t : ℝ) x => Φ t x ∈ W true)
      fun x hx => hΦ.continuous.continuousAt.eventually_mem ((hW true).1.mem_nhds
        (show Φ ((0 : ℝ), x).1 ((0 : ℝ), x).2 ∈ W true by simpa [h0] using (hUaW hx).1))).and
    (hUo.eventually_forall_of_forall_eventually (P := fun (t : ℝ) x => Φ t x ∈ Gᶜ)
      fun x hx => hΦ.continuous.continuousAt.eventually_mem
        (h.isCompact_patches.isClosed.isOpen_compl.mem_nhds
        (show Φ ((0 : ℝ), x).1 ((0 : ℝ), x).2 ∈ Gᶜ by simpa [h0] using hUoG hx)))))
  set ρ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hsmall : ∀ t ∈ Icc (-ρ) ρ, dist t 0 < r := fun t ht => by
    rw [Real.dist_eq, sub_zero, abs_lt]
    have : ρ = r / 2 := rfl
    constructor <;> linarith [ht.1, ht.2, half_lt_self hr]
  have hgflow : ∀ x ∈ U, ∀ t ∈ Icc (-ρ) ρ, g (Φ t x) = g x + t := fun x hx t ht => by
    have := map_curve_eq_add_smul (v := (1 : ℝ)) (hint x) hg.continuous hV
      (fun y hy => ⟨hmd hg y, hYg y hy⟩) (a := -ρ) (b := ρ) (t₀ := 0) ⟨by linarith, by linarith⟩
      (fun t' ht' _ => hCV (interior_subset ((hball (hsmall t' ht')).1 x hx))) t ht
    simpa [h0] using this
  have hheight : ∀ x ∈ U, ∀ t ∈ Icc (-ρ) ρ, (0 < P.height (Φ t x) ↔ 0 < P.height x) :=
    fun x hx t ht => by
    have := sign_along P.isCompactSide.contMDiff (hW false).1 (hW false).2.2 (hint x)
      (fun t' ht' h' => (hW false).2.1 ⟨interior_subset ((hball (hsmall t' ht')).1 x hx), h'⟩) ht
    simpa [h0] using this.1
  -- the feet of the band
  set W₀ : Set N := interior U ∩ ({y | 0 < P.height y} ∩ Bᶜ) ∩ (interior Ua ∪ interior Uo)
  have hW₀ : IsOpen W₀ := (isOpen_interior.inter ((isOpen_lt continuous_const
    P.continuous_height).inter h.isClosed_kept.isOpen_compl)).inter
      (isOpen_interior.union isOpen_interior)
  have hKW₀ : K ⊆ W₀ := fun x hx => by
    have hxc : x ∈ Kc := ⟨.inl hx.1, hx.1.1⟩
    exact ⟨⟨hKcU hxc, hx.2, hx.1.2⟩,
      (em (x ∈ interior Ua)).imp id fun hn => hKUo ⟨hxc, hn⟩⟩
  have hfoot : ∀ x ∈ W₀, g x = 0 → x ∈ K := fun x hx hx0 => by
    obtain ⟨-, hk, hre, hd⟩ := interior_subset (hCO (interior_subset
      (hUC (interior_subset hx.1.1))))
    have hoff : x ∈ offCores P F.core :=
      ⟨(show 0 < P.height x from hx.1.2.1).le, fun i => (hk i).le⟩
    refine ⟨⟨hd ⟨hoff, Complex.ext ?_ ?_⟩, hx.1.2.2⟩, hx.1.2.1⟩
    · have h1 : (F.disc x).re * (F.disc x).re + (F.disc x).im * (F.disc x).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, F.norm_eq_one x hoff, one_pow]
      have h2 : (F.disc x).im = 0 :=
        (mul_eq_zero.1 hx0).resolve_left (by rcases h.sign_eq with rfl | rfl <;> norm_num)
      rw [Complex.one_re]
      nlinarith
    · rw [Complex.one_im]
      exact (mul_eq_zero.1 hx0).resolve_left (by rcases h.sign_eq with rfl | rfl <;> norm_num)
  have hg0 : ∀ x ∈ K, g x = 0 := fun x hx => by
    simp [g, show F.disc x = 1 from (hDd hx.1.1).2]
  have horb : ∀ x ∈ K, ∀ t, |t| < ρ → g (Φ t x) = t ∧
      ((Φ t x ∈ R ∧ t ≠ 0) ∨ (t = 0 ∧ Φ t x ∈ K)) := fun x hx t ht => by
    have hxU := interior_subset (hKW₀ hx).1.1
    have htI : t ∈ Icc (-ρ) ρ := abs_le.1 ht.le
    have e : g (Φ t x) = t := by rw [hgflow x hxU t htI, hg0 x hx, zero_add]
    refine ⟨e, ?_⟩
    by_cases ht0 : t = 0
    · exact .inr ⟨ht0, by rw [ht0, h0]; exact hx⟩
    refine .inl ⟨?_, ht0⟩
    rw [hR]
    obtain ⟨-, hk, -, -⟩ :=
      interior_subset (hCO (interior_subset ((hball (hsmall t htI)).1 x hxU)))
    refine ⟨⟨(hheight x hxU t htI).2 hx.2, hk, fun h1 => ht0 (by rw [← e]; simp [g, h1])⟩,
      fun hG => ?_⟩
    rcases (hKW₀ hx).2 with ha | ho
    · -- near the arcs the flow keeps `b`, which is negative there
      have hneg : b x < 0 := not_le.1 fun hle => hx.1.2
        ((interior_subset (hUaW (interior_subset ha)).2 hx.1.1).2 hle)
      have := map_curve_eq_add_smul (v := (0 : ℝ)) (hint x) h.contMDiff.continuous (hW true).1
        (fun y hy => ⟨hmd h.contMDiff y, (hW true).2.2 y hy⟩) (a := -ρ) (b := ρ) (t₀ := 0)
        ⟨by linarith, by linarith⟩
        (fun t' ht' _ => (hball (hsmall t' ht')).2.1 x (interior_subset ha)) t htI
      rw [h0, smul_zero, add_zero, h.eq_zero_of_mem_patches hG] at this
      linarith
    · exact (hball (hsmall t htI)).2.2 x (interior_subset ho) hG
  -- the band
  let foot : N → N := fun x => Φ (-g x) x
  have hfootc : Continuous foot := hΦ.continuous.comp (hg.continuous.neg.prodMk continuous_id)
  set W' : Set N := {x | |g x| < ρ} ∩ foot ⁻¹' W₀
  have hback : ∀ x, Φ (g x) (foot x) = x := fun x => by
    show Φ (g x) (Φ (-g x) x) = x
    rw [← hadd, add_neg_cancel, h0]
  have hmem : ∀ x ∈ W', foot x ∈ K := fun x hx => by
    refine hfoot _ hx.2 ?_
    have := hgflow (foot x) (interior_subset hx.2.1.1) (g x) (abs_le.1 (le_of_lt hx.1))
    rw [hback] at this
    linarith
  have himg : ∀ x ∈ K, ∀ t, |t| < ρ → Φ t x ∈ W' ∧ foot (Φ t x) = x := fun x hx t ht => by
    obtain ⟨e, -⟩ := horb x hx t ht
    have ef : foot (Φ t x) = x := by
      show Φ (-g (Φ t x)) (Φ t x) = x
      rw [e, ← hadd, neg_add_cancel, h0]
    exact ⟨⟨show |g (Φ t x)| < ρ by rwa [e], show foot (Φ t x) ∈ W₀ by rw [ef]; exact hKW₀ hx⟩,
      ef⟩
  have : SimplyConnectedSpace K := h.simplyConnected_removed
  have : SimplyConnectedSpace (Ioo (-ρ) ρ) := by
    have : ContractibleSpace (Ioo (-ρ) ρ) :=
      (convex_Ioo (-ρ) ρ).contractibleSpace ⟨0, by linarith, hρ⟩
    infer_instance
  have : SimplyConnectedSpace (K × Ioo (-ρ) ρ) := simplyConnectedSpace_prod
  let e : K × Ioo (-ρ) ρ ≃ₜ W' :=
    { toFun := fun q => ⟨Φ q.2 q.1, (himg q.1 q.1.2 q.2 (abs_lt.2 q.2.2)).1⟩
      invFun := fun y => (⟨foot y, hmem y y.2⟩, ⟨g y, abs_lt.1 y.2.1⟩)
      left_inv := fun q => Prod.ext (Subtype.ext (himg q.1 q.1.2 q.2 (abs_lt.2 q.2.2)).2)
        (Subtype.ext (horb q.1 q.1.2 q.2 (abs_lt.2 q.2.2)).1)
      right_inv := fun y => Subtype.ext (hback y)
      continuous_toFun := (hΦ.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))).subtype_mk _
      continuous_invFun := ((hfootc.comp continuous_subtype_val).subtype_mk _).prodMk
        ((hg.continuous.comp continuous_subtype_val).subtype_mk _) }
  have hKp : IsPathConnected K := isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hhalf : ∀ S : Set ℝ, IsPathConnected S → S ⊆ Ioo (-ρ) ρ → (0 : ℝ) ∉ S →
      IsPathConnected ((fun q : ℝ × N => Φ q.1 q.2) '' (S ×ˢ K)) ∧
        (fun q : ℝ × N => Φ q.1 q.2) '' (S ×ˢ K) ⊆ R := fun S hS hSI hS0 =>
    ⟨(hS.prod hKp).image hΦ.continuous, by
      rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact ((horb x hx t (abs_lt.2 (hSI ht))).2.resolve_right fun h' => hS0 (h'.1 ▸ ht)).1⟩
  have hpos := hhalf (Ioo 0 ρ) ((convex_Ioo 0 ρ).isPathConnected ⟨ρ / 2, by linarith, by linarith⟩)
    (Ioo_subset_Ioo_left (by linarith)) fun hm => lt_irrefl _ hm.1
  have hneg := hhalf (Ioo (-ρ) 0)
    ((convex_Ioo (-ρ) 0).isPathConnected ⟨-(ρ / 2), by linarith, by linarith⟩)
    (Ioo_subset_Ioo_right hρ.le) fun hm => lt_irrefl _ hm.2
  -- the positive half is swept, the negative one is not
  have hRsub : ∀ S ⊆ R, S ⊆ P.side ∧ Disjoint S (D \ B ∪ G) := fun S hS => by
    rw [hR] at hS
    exact ⟨fun y hy => le_of_lt (hS hy).1.1, disjoint_left.2 fun y hy hm =>
      hm.elim (fun hd => (hS hy).1.2.2 (hDd hd.1).2) (hS hy).2⟩
  obtain ⟨p, hp⟩ := hKp.nonempty
  obtain ⟨δ, hδ, hδX⟩ := Metric.eventually_nhds_iff.1
    ((hΦ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' (0 : ℝ) p
      (h0 p) (h.eventually_swept_disc p hp.1))
  obtain ⟨t, ht, htρ⟩ : ∃ t, 0 < t ∧ t < min δ ρ :=
    ⟨min δ ρ / 2, half_pos (lt_min hδ hρ), half_lt_self (lt_min hδ hρ)⟩
  have htest : ∀ u, |u| = t → (Φ u p ∈ X ↔ 0 ≤ u) := fun u hu => by
    have hur : |u| < ρ := hu ▸ htρ.trans_le (min_le_right _ _)
    have hs' : Φ u p ∈ P.side := le_of_lt
      ((hheight p (interior_subset (hKW₀ hp).1.1) u (abs_le.1 hur.le)).2 hp.2)
    have := hδX (y := u)
      (by rw [Real.dist_eq, sub_zero, hu]; exact htρ.trans_le (min_le_left _ _)) hs'
    change Φ u p ∈ X ↔ 0 ≤ g (Φ u p) at this
    rwa [(horb p hp u hur).1] at this
  have hposX : (fun q : ℝ × N => Φ q.1 q.2) '' (Ioo 0 ρ ×ˢ K) ⊆ X := by
    obtain ⟨h1, h2⟩ := hRsub _ hpos.2
    refine (h.subset_or_disjoint_swept hpos.1.isConnected.isPreconnected h1 h2).resolve_right
      (not_disjoint_iff.2 ⟨_, ⟨(t, p), ⟨⟨ht, htρ.trans_le (min_le_right _ _)⟩, hp⟩, rfl⟩,
        (htest t (abs_of_pos ht)).2 ht.le⟩)
  have hnegX : Disjoint ((fun q : ℝ × N => Φ q.1 q.2) '' (Ioo (-ρ) 0 ×ˢ K)) X := by
    obtain ⟨h1, h2⟩ := hRsub _ hneg.2
    refine (h.subset_or_disjoint_swept hneg.1.isConnected.isPreconnected h1 h2).resolve_left
      fun hsub => ?_
    have := (htest (-t) (by rw [abs_neg, abs_of_pos ht])).1
      (hsub ⟨(-t, p), ⟨⟨by linarith [htρ.trans_le (min_le_right δ ρ)], by linarith⟩, hp⟩, rfl⟩)
    linarith
  have hsplit : ∀ x ∈ W', x ∈ R → g x ≠ 0 := fun x hx hxR h0' => by
    have := hmem x hx
    rw [show foot x = x by simp [foot, h0', h0]] at this
    rw [hR] at hxR
    exact hxR.1.2.2 (hDd this.1.1).2
  have h1 : W' ∩ R ∩ X = (fun q : ℝ × N => Φ q.1 q.2) '' (Ioo 0 ρ ×ˢ K) := by
    refine Subset.antisymm (fun x hx => ?_) fun y hy => ⟨⟨?_, hpos.2 hy⟩, hposX hy⟩
    · refine (lt_or_gt_of_ne (hsplit x hx.1.1 hx.1.2).symm).elim (fun hlt => ?_) fun hlt => ?_
      · exact ⟨(g x, foot x), ⟨⟨hlt, (abs_lt.1 hx.1.1.1).2⟩, hmem x hx.1.1⟩, hback x⟩
      · exact absurd hx.2 (disjoint_left.1 hnegX
          ⟨(g x, foot x), ⟨⟨(abs_lt.1 hx.1.1.1).1, hlt⟩, hmem x hx.1.1⟩, hback x⟩)
    · obtain ⟨⟨u, q⟩, ⟨hu, hq⟩, rfl⟩ := hy
      exact (himg q hq u (abs_lt.2 ⟨by linarith [hu.1], hu.2⟩)).1
  have h2 : (W' ∩ R) \ X = (fun q : ℝ × N => Φ q.1 q.2) '' (Ioo (-ρ) 0 ×ˢ K) := by
    refine Subset.antisymm (fun x hx => ?_) fun y hy => ⟨⟨?_, hneg.2 hy⟩, disjoint_left.1 hnegX hy⟩
    · refine (lt_or_gt_of_ne (hsplit x hx.1.1 hx.1.2)).elim (fun hlt => ?_) fun hlt => ?_
      · exact ⟨(g x, foot x), ⟨⟨(abs_lt.1 hx.1.1.1).1, hlt⟩, hmem x hx.1.1⟩, hback x⟩
      · exact absurd (hposX
          ⟨(g x, foot x), ⟨⟨hlt, (abs_lt.1 hx.1.1.1).2⟩, hmem x hx.1.1⟩, hback x⟩) hx.2
    · obtain ⟨⟨u, q⟩, ⟨hu, hq⟩, rfl⟩ := hy
      exact (himg q hq u (abs_lt.2 ⟨hu.1, by linarith [hu.2]⟩)).1
  refine ⟨W', (isOpen_lt hg.continuous.abs continuous_const).inter (hW₀.preimage hfootc),
    fun x hx => ?_, fun x hx => ?_, e.symm.toHomotopyEquiv.simplyConnectedSpace,
    h1 ▸ hpos.1, h2 ▸ hneg.1⟩
  · simpa [h0] using (himg x hx 0 (by rwa [abs_zero])).1
  · rcases (horb _ (hmem x hx) (g x) hx.1).2 with h' | h'
    · rw [hback] at h'; exact .inl h'.1
    · rw [hback] at h'; exact .inr h'.2

end Canon.Sutured.Frame

end
