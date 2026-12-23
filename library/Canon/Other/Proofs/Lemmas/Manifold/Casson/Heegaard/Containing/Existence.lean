import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Height
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.HeightSplitting
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Squeeze
import Canon.Other.Proofs.Lemmas.Topology.Shrinking

/-!
# A splitting which runs along a given thick surface

The height of a thick surface is extended to a Morse function with a flow. The cut of the flow is
crossed by all but finitely many points of the surface; these are avoided by squeezing the surface
to two bands about generic circles, and the cut is then slid along the flow onto the bands.

## Main results

* `Canon.CassonHeegaard.IsThickSurface.exists_isHeegaardSplitting_splitsAlong`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real unitInterval

namespace Canon.CassonHeegaard

/-- The smaller cosine of the two angles. -/
private def lowCos (z : Circle × Circle) : ℝ := min (z.1 : ℂ).re (z.2 : ℂ).re

private theorem continuous_lowCos : Continuous lowCos :=
  (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)).min
    (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd))

private theorem lowCos_lt_thickDomain {p : (Circle × Circle) × ℝ}
    (hp : lowCos p.1 < Real.cos 1) : p ∈ thickDomain := by
  rintro ⟨v, hv, e⟩
  have key : ∀ x : ℝ, x ^ 2 ≤ 1 → Real.cos 1 ≤ (Circle.exp x : ℂ).re := fun x hx => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) (by linarith [Real.pi_gt_three])
      (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  rw [← e] at hp
  exact absurd hp (not_lt.2 (le_min (key v.1 (by nlinarith [hv.out]))
    (key v.2 (by nlinarith [hv.out]))))

/-- Off the disc of radius `15 / 8` one angle is at least `13 / 10`. -/
private theorem lowCos_le_of_notMem {z : Circle × Circle} (hz : z ∉ angleDisc (15 / 8)) :
    lowCos z ≤ Real.cos (13 / 10) := by
  by_contra! h
  have key : ∀ w : Circle, Real.cos (13 / 10) < (w : ℂ).re → (w : ℂ).arg ^ 2 ≤ (13 / 10) ^ 2 :=
    fun w hw => by
      refine sq_le_sq.2 ?_
      rw [abs_of_pos (show (0 : ℝ) < 13 / 10 by norm_num)]
      by_contra! hlt
      have hre : (w : ℂ).re = Real.cos |(w : ℂ).arg| := by
        conv_lhs => rw [← Circle.exp_arg w]
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_abs]
      rw [hre] at hw
      exact absurd hw (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num)
        (Complex.abs_arg_le_pi _) hlt.le))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  exact hz ⟨((z.1 : ℂ).arg, (z.2 : ℂ).arg),
    (by nlinarith [key _ h1, key _ h2] : (z.1 : ℂ).arg ^ 2 + (z.2 : ℂ).arg ^ 2 ≤ (15 / 8) ^ 2),
    Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩

/-- An angle away from `0` near which no angle gives one of finitely many points. -/
private theorem exists_generic_angle {S : Set Circle} (hS : S.Finite) :
    ∃ a δ : ℝ, 0 < δ ∧ 13 / 10 ≤ a - δ ∧ a + δ ≤ 2 * π - 13 / 10 ∧
      ∀ y ∈ Icc (a - δ) (a + δ), Circle.exp y ∉ S := by
  have hπ := Real.pi_gt_three
  have hfin : (Ioo (2 : ℝ) 3 ∩ Circle.exp ⁻¹' S).Finite := by
    refine Set.Finite.of_finite_image (hS.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2))
      fun x hx y hy e => ?_
    exact eq_of_circleExp_eq (abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩)
      (abs_lt.2 ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩) e
  obtain ⟨a, ha, haS⟩ := ((Ioo_infinite (show (2 : ℝ) < 3 by norm_num)).sdiff hfin).nonempty
  have hopen : IsOpen (Ioo (2 : ℝ) 3 ∩ Circle.exp ⁻¹' Sᶜ) :=
    isOpen_Ioo.inter (hS.isClosed.isOpen_compl.preimage Circle.exp.continuous)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen a ⟨ha, fun h => haS ⟨ha, h⟩⟩
  refine ⟨a, min (δ / 2) (1 / 2), lt_min (by linarith) (by norm_num), ?_, ?_, fun y hy => ?_⟩
  · linarith [ha.1, min_le_right (δ / 2) (1 / 2 : ℝ)]
  · linarith [ha.2, min_le_right (δ / 2) (1 / 2 : ℝ)]
  · refine (hball ?_).2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2, min_le_left (δ / 2) (1 / 2 : ℝ)]

/-- A homeomorphism of the thick torus, fixed off a compact part, which keeps the heights and
squeezes the surface off the disc about the puncture into two bands missing finitely many points. -/
private theorem exists_squeeze_homeomorph {S : Set (Circle × Circle)} (hS : S.Finite) :
    ∃ Θ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ, (∀ p, (Θ p).2 = p.2) ∧
      (∀ p ∉ {z | lowCos z ≤ Real.cos (21 / 20)} ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4), Θ p = p) ∧
      Θ '' ({z | lowCos z ≤ Real.cos (13 / 10)} ×ˢ {0}) ⊆
        ({z | lowCos z < Real.cos (21 / 20)} \ S) ×ˢ Ioo (-(1 / 4)) (1 / 4) := by
  have hπ := Real.pi_gt_three
  have h1 : Real.cos (13 / 10) < Real.cos (11 / 10) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num)
  have h2 : Real.cos (11 / 10) < Real.cos (21 / 20) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num)
  set A : Set ((Circle × Circle) × ℝ) :=
    {z | lowCos z ≤ Real.cos (21 / 20)} ×ˢ Icc (-(1 / 4)) (1 / 4)
  obtain ⟨a, δ, hδ, ha, ha', haB⟩ := exists_generic_angle (hS.image Prod.fst)
  obtain ⟨b, η, hη, hb, hb', hbB⟩ := exists_generic_angle (hS.image Prod.snd)
  obtain ⟨G, hG2, hG0, hGfix, hGband⟩ := exists_circle_squeeze (s₀ := 11 / 10) (s₁ := 13 / 10)
    (by norm_num) (by norm_num) (by linarith) hδ ha ha'
  obtain ⟨H, hH2, hH0, hHfix, hHband⟩ := exists_circle_squeeze (s₀ := 11 / 10) (s₁ := 13 / 10)
    (by norm_num) (by norm_num) (by linarith) hη hb hb'
  set lam : ℝ → I := fun t => projIcc 0 1 zero_le_one (1 - 4 * |t|)
  have hlam : Continuous lam := continuous_projIcc.comp (by fun_prop)
  set sq : (Circle × I ≃ₜ Circle × I) → (Circle × I ≃ₜ Circle × I) →
      (Circle × Circle) × ℝ → (Circle × Circle) × ℝ :=
    fun G H p => (((G (p.1.1, lam p.2)).1, (H (p.1.2, lam p.2)).1), p.2) with hsq
  have hsqc : ∀ G H, Continuous (sq G H) := fun G H => by fun_prop
  have hinv : ∀ G : Circle × I ≃ₜ Circle × I, (∀ q, (G q).2 = q.2) → ∀ z l,
      (G.symm ((G (z, l)).1, l)).1 = z ∧ (G ((G.symm (z, l)).1, l)).1 = z := fun G hG z l => by
    constructor
    · rw [show ((G (z, l)).1, l) = G (z, l) from Prod.ext rfl (hG (z, l)).symm,
        G.symm_apply_apply]
    · have h' : (G.symm (z, l)).2 = l := by simpa using (hG (G.symm (z, l))).symm
      rw [show ((G.symm (z, l)).1, l) = G.symm (z, l) from Prod.ext rfl h'.symm,
        G.apply_symm_apply]
  let Θ : (Circle × Circle) × ℝ ≃ₜ (Circle × Circle) × ℝ :=
    { toFun := sq G H
      invFun := sq G.symm H.symm
      left_inv := fun p => Prod.ext (Prod.ext (hinv G hG2 _ _).1 (hinv H hH2 _ _).1) rfl
      right_inv := fun p => Prod.ext (Prod.ext (hinv G hG2 _ _).2 (hinv H hH2 _ _).2) rfl
      continuous_toFun := hsqc G H
      continuous_invFun := hsqc _ _ }
  have hfix : ∀ p ∉ A, Θ p = p := fun p hp => by
    change sq G H p = p
    by_cases ht : p.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 4)
    · obtain ⟨u1, u2⟩ := lt_min_iff.1 (not_le.1 fun hle => hp ⟨hle, ht⟩ : _ < lowCos p.1)
      simp [sq, hGfix _ _ (h2.le.trans u1.le), hHfix _ _ (h2.le.trans u2.le)]
    · have hl : lam p.2 = 0 := projIcc_of_le_left _ (by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with ht | ht <;> linarith [le_abs_self p.2, neg_le_abs p.2])
      simp [sq, hl, hG0, hH0]
  refine ⟨Θ, fun _ => rfl, hfix, ?_⟩
  rintro _ ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
  have hl : lam 0 = 1 := by simp [lam]
  have e0 : Θ (z, 0) = (((G (z.1, 1)).1, (H (z.2, 1)).1), 0) := by
    change sq G H (z, 0) = _
    simp [sq, hl]
  have hzA' : (Θ (z, 0)).1 ∈ {w | lowCos w < Real.cos (21 / 20)} := by
    by_contra hn
    have hw : Real.cos (11 / 10) ≤ lowCos (Θ (z, 0)).1 := h2.le.trans (not_lt.1 hn)
    obtain ⟨u1, u2⟩ := le_min_iff.1 hw
    rw [e0] at u1 u2
    have q1 := G.injective (((hGfix _ 1 u1).trans (Prod.ext rfl (hG2 (z.1, 1)).symm)) :
      G ((G (z.1, 1)).1, 1) = G (z.1, 1))
    have q2 := H.injective (((hHfix _ 1 u2).trans (Prod.ext rfl (hH2 (z.2, 1)).symm)) :
      H ((H (z.2, 1)).1, 1) = H (z.2, 1))
    rw [(Prod.ext_iff.1 q1).1] at u1
    rw [(Prod.ext_iff.1 q2).1] at u2
    exact absurd (le_min u1 u2) (not_le.2 (hz.out.trans_lt h1))
  refine ⟨⟨hzA', fun hbad => ?_⟩, by rw [e0]; norm_num⟩
  rw [e0] at hbad
  rcases min_le_iff.1 hz.out with h' | h'
  · obtain ⟨y, hy, hyz⟩ := hGband z.1 h'
    exact haB y hy ⟨_, hbad, hyz⟩
  · obtain ⟨y, hy, hyz⟩ := hHband z.2 h'
    exact hbB y hy ⟨_, hbad, hyz⟩

variable {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {K : Set M.carrier}
  {e : (Circle × Circle) × ℝ → M.carrier}

/-- **A knot with a thick surface bounds one which a Heegaard splitting runs along.** -/
theorem IsThickSurface.exists_isHeegaardSplitting_splitsAlong
    (he : IsThickSurface M.orientation K e) :
    ∃ (g : ℕ) (U V : Set M.carrier) (e' : (Circle × Circle) × ℝ → M.carrier),
      IsThickSurface M.orientation K e' ∧ IsHeegaardSplitting g U V ∧ SplitsAlong U V e' := by
  have hπ := Real.pi_gt_three
  have h3 : Real.cos (21 / 20) < Real.cos 1 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by norm_num)
  -- the part of the thick surface in play, and the height on it
  set A : Set ((Circle × Circle) × ℝ) :=
    {z | lowCos z ≤ Real.cos (21 / 20)} ×ˢ Icc (-(1 / 4)) (1 / 4)
  have hA : IsCompact A :=
    (isClosed_le continuous_lowCos continuous_const).isCompact.prod isCompact_Icc
  have hAd : A ⊆ thickDomain := fun p hp => lowCos_lt_thickDomain (hp.1.out.trans_lt h3)
  obtain ⟨f, hf, hf01, hfc, hfe⟩ := he.exists_height hA hAd fun p hp =>
    (abs_le.2 hp.2).trans_lt (by norm_num)
  have hCc : IsClosed (e '' A) :=
    (hA.image_of_continuousOn (he.contMDiffOn.continuousOn.mono hAd)).isClosed
  obtain ⟨k, X, φ, h, B, hB, hφ, hh, hsplit, hcross, hmono⟩ :=
    exists_heegaardSplitting_of_height hf hf01 hCc hfc (1 / 2)
  -- the finitely many bad points of the surface, and the squeeze off them
  set B' : Set (Circle × Circle) := {z | (z, (0 : ℝ)) ∈ A ∧ e (z, 0) ∈ B}
  have hB' : B'.Finite :=
    Set.Finite.of_finite_image (f := fun z => e (z, 0))
      (hB.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      fun z hz w hw hzw => (Prod.ext_iff.1 (he.injOn (hAd hz.1) (hAd hw.1) hzw)).1
  obtain ⟨Θ, hΘ2, hfix, hΘZ⟩ := exists_squeeze_homeomorph hB'
  have hdom : ∀ p, p ∈ thickDomain ↔ Θ p ∈ thickDomain := fun p => by
    by_cases hp : p ∈ A
    · refine iff_of_true (hAd hp) ?_
      by_contra hn
      have e' : Θ p = p := Θ.injective (hfix _ fun h' => hn (hAd h'))
      exact hn (e'.symm ▸ hAd hp)
    · rw [hfix p hp]
  have hj : IsOpenEmbedding (thickDomain.domRestrict e) :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiffOn.continuousOn.domRestrict
      he.injOn.injective fun O hO => by
      rw [show thickDomain.domRestrict e = e ∘ Subtype.val from rfl, image_comp]
      exact he.isOpen_image (isOpen_thickDomain.isOpenMap_subtype_val O hO)
        (Subtype.coe_image_subset _ _)
  obtain ⟨Ψ, hΨ, -⟩ := exists_homeomorph_extend hj (Θ.subtype hdom)
    (K := Subtype.val ⁻¹' A) (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (by simpa using hAd) |>.2 hA) fun p hp => Subtype.ext (hfix p hp)
  -- the squeezed surface misses the bad points
  set W : Set ((Circle × Circle) × ℝ) := ({z | lowCos z < Real.cos (21 / 20)} \ B') ×ˢ
    Ioo (-(1 / 4)) (1 / 4)
  have hW : IsOpen W := (((isOpen_lt continuous_lowCos continuous_const).sdiff
    hB'.isClosed)).prod isOpen_Ioo
  have hWA : W ⊆ A := fun p hp => ⟨hp.1.1.out.le, Ioo_subset_Icc_self hp.2⟩
  set Z : Set (Circle × Circle) := {z | lowCos z ≤ Real.cos (13 / 10)}
  have hZ : IsCompact Z := (isClosed_le continuous_lowCos continuous_const).isCompact
  obtain ⟨P, hP, hPint, hPW⟩ :=
    exists_compact_between ((hZ.prod isCompact_singleton).image Θ.continuous) hW hΘZ
  have hPA : P ⊆ A := hPW.trans hWA
  set S : Set M.carrier := e '' (P ∩ {p | p.2 = 0})
  have hSA : S ⊆ e '' A := image_mono (inter_subset_left.trans hPA)
  have hSf : ∀ x ∈ S, f x = 1 / 2 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hfe p (hPA hp.1), hp.2.out, add_zero]
  obtain ⟨ψ, hψ⟩ := hh.exists_homeomorph_shift hφ (C := S)
    ((hP.inter_right (isClosed_eq continuous_snd continuous_const)).image_of_continuousOn
      (he.contMDiffOn.continuousOn.mono (inter_subset_left.trans (hPA.trans hAd))))
    (fun x hx => hcross x (hSA hx) (hSf x hx) fun hxB => by
      obtain ⟨p, hp, rfl⟩ := hx
      refine (hPW hp.1).1.2 ⟨?_, ?_⟩ <;>
        rw [show (p.1, (0 : ℝ)) = p from Prod.ext rfl hp.2.out.symm]
      exacts [hPA hp.1, hxB])
    fun x hx s hs => (hmono x (hSA hx)).injOn (show φ s x ∈ e '' A from hSA hs)
      (show φ 0 x ∈ e '' A by rw [hφ.map_zero]; exact hSA hx)
      (by simp only [hφ.map_zero, hSf _ hs, hSf _ hx])
  -- near the squeezed surface the moved cut has the sides of the height
  set good : Set M.carrier := {x | (x ∈ ψ '' {y | h y ≤ 0} ↔ f x ≤ 1 / 2) ∧
    (x ∈ ψ '' {y | 0 ≤ h y} ↔ 1 / 2 ≤ f x)}
  have hgood : ∀ q ∈ interior P, q.2 = 0 → good ∈ 𝓝 (e q) := fun q hq hq0 =>
    hφ.eventually_sides_iff hf.continuous hmono
      (he.isOpen_image isOpen_interior (interior_subset.trans (hPA.trans hAd)))
      (image_mono (interior_subset.trans hPA)) (mem_image_of_mem e hq)
      (by rw [hfe q (hPA (interior_subset hq)), hq0, add_zero])
      (by
        rintro _ ⟨p, hp, rfl⟩ hp0
        rw [hfe p (hPA (interior_subset hp)), add_eq_left] at hp0
        exact ⟨p, ⟨interior_subset hp, hp0⟩, rfl⟩)
      hψ
  -- the heights for which this holds on the whole squeezed surface
  set ok : Set ((Circle × Circle) × ℝ) := {p | Θ p ∈ interior P ∧ e (Θ p) ∈ good}
  have hok : Z ×ˢ {(0 : ℝ)} ⊆ interior ok := by
    rintro ⟨z, t⟩ ⟨hz, rfl : t = 0⟩
    have hq : Θ (z, 0) ∈ interior P := hPint (mem_image_of_mem Θ ⟨hz, rfl⟩)
    have hec : ContinuousAt e (Θ (z, 0)) :=
      (he.isLocalDiffeomorphAt (hAd (hPA (interior_subset hq)))).contMDiffAt.continuousAt
    exact mem_interior_iff_mem_nhds.2 (Filter.inter_mem
      (Θ.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hq))
      ((hec.comp Θ.continuous.continuousAt).preimage_mem_nhds (hgood _ hq (hΘ2 _))))
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma hZ isCompact_singleton isOpen_interior hok
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨k, Ψ.symm '' (ψ '' {y | h y ≤ 0}), Ψ.symm '' (ψ '' {y | 0 ≤ h y}),
    e ∘ shrinkDomain ε, he.comp_shrinkDomain hε, (hsplit.image ψ).image Ψ.symm, ?_⟩
  have key : ∀ p ∈ thickDomain,
      ((e ∘ shrinkDomain ε) p ∈ Ψ.symm '' (ψ '' {y | h y ≤ 0}) ↔ p.2 ≤ 0) ∧
      ((e ∘ shrinkDomain ε) p ∈ Ψ.symm '' (ψ '' {y | 0 ≤ h y}) ↔ 0 ≤ p.2) := by
    intro p hp
    set q := shrinkDomain ε p
    have hq2 : q.2 = ε * heightProfile p.2 := shrinkDomain_snd hp
    have hqv : q.2 ∈ v := hεv (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, hq2, abs_mul, abs_of_pos hε]
      nlinarith [abs_heightProfile_lt p.2, abs_nonneg (heightProfile p.2)])
    have hqu : q.1 ∈ u := hu (lowCos_le_of_notMem (shrinkDomain_notMem hp))
    obtain ⟨hqP, hqg⟩ := interior_subset (huv (show q ∈ u ×ˢ v from ⟨hqu, hqv⟩))
    have hval : f (e (Θ q)) = 1 / 2 + ε * heightProfile p.2 := by
      rw [hfe _ (hPA (interior_subset hqP)), hΘ2, hq2]
    have hmem : ∀ T : Set M.carrier, e q ∈ Ψ.symm '' T ↔ e (Θ q) ∈ T := fun T => by
      rw [Homeomorph.image_symm, mem_preimage]
      exact iff_of_eq (congrArg (· ∈ T) (hΨ ⟨q, shrinkDomain_mem hp⟩))
    have hle : heightProfile p.2 ≤ 0 ↔ p.2 ≤ 0 := by
      conv_lhs => rw [← heightProfile_zero, strictMono_heightProfile.le_iff_le]
    have hge : 0 ≤ heightProfile p.2 ↔ 0 ≤ p.2 := by
      conv_lhs => rw [← heightProfile_zero, strictMono_heightProfile.le_iff_le]
    refine ⟨(hmem _).trans (hqg.1.trans ?_), (hmem _).trans (hqg.2.trans ?_)⟩
    · rw [hval, add_le_iff_nonpos_right, ← hle]
      exact ⟨fun h' => nonpos_of_mul_nonpos_right h' hε, mul_nonpos_of_nonneg_of_nonpos hε.le⟩
    · rw [hval, le_add_iff_nonneg_right, ← hge]
      exact ⟨fun h' => nonneg_of_mul_nonneg_right h' hε, mul_nonneg hε.le⟩
  exact ⟨fun p hp => (key p hp).1, fun p hp => (key p hp).2⟩

end Canon.CassonHeegaard

end
