/-
An arc with ends on one boundary line of a simply connected surface cuts off a disc.
-/
import Canon.Lemmas.Topology.LineOrCircle
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover

/-!
# Half discs

In a simply connected surface with boundary let an arc meet the boundary in its two ends only, and
let these lie in one component of the boundary. With the arc of the boundary between them it is a
simple closed curve, which bounds a disc in the surface extended by a collar; the disc lies in the
surface and is open in it off the arc.

## Main results

* `Canon.HasArcs.exists_arc`
* `Canon.IsTopologicalManifoldWithBoundary.exists_halfDisc`
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- Two points of a component of a space with arcs are the ends of an arc. -/
theorem HasArcs.exists_arc {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] (hX : HasArcs X) {a b : X} (hb : b ∈ connectedComponent a)
    (hne : a ≠ b) : ∃ β : C(ℝ, X), InjOn β (Icc 0 1) ∧ β 0 = a ∧ β 1 = b := by
  have := hX.locallyConnectedSpace
  set C := connectedComponent a
  have hC : IsOpenEmbedding (Subtype.val : C → X) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have harc : ∀ p : C, ∃ g : ℝ → C, IsOpenEmbedding g ∧ p ∈ range g := fun p => by
    obtain ⟨k, hk, t, ht⟩ := hX p.1
    have hkC : ∀ s, k s ∈ C := fun s => by
      show k s ∈ connectedComponent a
      rw [connectedComponent_eq p.2]
      exact (isPreconnected_range hk.continuous).subset_connectedComponent ⟨t, ht⟩ ⟨s, rfl⟩
    exact ⟨fun s => ⟨k s, hkC s⟩,
      IsOpenEmbedding.of_comp (f := fun s => (⟨k s, hkC s⟩ : C)) (g := (Subtype.val : C → X)) hC hk,
      t, Subtype.ext ht⟩
  set a' : C := ⟨a, mem_connectedComponent⟩
  set b' : C := ⟨b, hb⟩
  have hne' : a' ≠ b' := fun e => hne (congrArg Subtype.val e)
  rcases OpenArc.nonempty_homeomorph_real_or_circle harc with he | he <;> obtain ⟨e⟩ := he
  · refine ⟨⟨fun t => (e.symm (e a' + t * (e b' - e a')) : C).1, by fun_prop⟩,
      fun s _ t _ hst => ?_, ?_, ?_⟩
    · have hd : e b' - e a' ≠ 0 := sub_ne_zero.2 fun h => hne' (e.injective h).symm
      exact mul_right_cancel₀ hd (add_left_cancel (e.symm.injective (Subtype.ext hst)))
    · show (e.symm _ : C).1 = a
      rw [zero_mul, add_zero, e.symm_apply_apply]
    · show (e.symm _ : C).1 = b
      rw [one_mul, add_sub_cancel, e.symm_apply_apply]
  · set θ := Complex.arg (e a')
    set θ' := Complex.arg (e b')
    have hd : θ' - θ ≠ 0 := sub_ne_zero.2 fun h => hne' (e.injective
      (((Circle.exp_arg (e a')).symm.trans (congrArg Circle.exp h.symm)).trans
        (Circle.exp_arg (e b'))))
    have hlt : |θ' - θ| < 2 * Real.pi := by
      have h1 := Complex.arg_mem_Ioc (e a' : ℂ)
      have h2 := Complex.arg_mem_Ioc (e b' : ℂ)
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    refine ⟨⟨fun t => (e.symm (Circle.exp (θ + t * (θ' - θ))) : C).1, by fun_prop⟩,
      fun s hs t ht hst => ?_, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (e.symm.injective (Subtype.ext hst))
      have h1 : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
      have h2 : (s - t) * (θ' - θ) = m * (2 * Real.pi) := by linarith
      have h3 : |(m : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by
        calc |(m : ℝ)| * (2 * Real.pi) = |(s - t) * (θ' - θ)| := by
              rw [h2, abs_mul, abs_of_pos Real.two_pi_pos]
          _ ≤ |θ' - θ| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h1
          _ < 1 * (2 * Real.pi) := by rwa [one_mul]
      obtain rfl : m = 0 := by
        have h4 : |m| < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h3 Real.two_pi_pos.le
        exact Int.abs_lt_one_iff.1 h4
      rw [Int.cast_zero, zero_mul] at h2
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hd)
    · show (e.symm _ : C).1 = a
      rw [zero_mul, add_zero, Circle.exp_arg, e.symm_apply_apply]
    · show (e.symm _ : C).1 = b
      rw [one_mul, add_sub_cancel, Circle.exp_arg, e.symm_apply_apply]

variable {V : Type*} [TopologicalSpace V]

/-- A boundary point of a surface has small neighbourhoods with connected interior. -/
theorem IsTopologicalManifoldWithBoundary.exists_nhds_isPreconnected_interior
    (h : IsTopologicalManifoldWithBoundary 2 V) (x : V) {O : Set V} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ IsPreconnected (W ∩ manifoldInterior 2 V) := by
  obtain ⟨e, he⟩ := h.exists_chart x
  set T := e.target ∩ e.symm ⁻¹' O
  have hT : IsOpen T := e.continuousOn_symm.isOpen_inter_preimage e.open_target hO
  have hxT : e x ∈ T := ⟨e.map_source he, show e.symm (e x) ∈ O by rwa [e.left_inv he]⟩
  obtain ⟨T', hT', hTe⟩ := isOpen_induced_iff.1 hT
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hT' (e x).val (hTe.ge hxT)
  set B : Set (EuclideanHalfSpace 2) := Subtype.val ⁻¹' ball (e x).val δ
  have hBT : B ⊆ T := fun v hv => hTe.le (hball hv)
  refine ⟨e.symm '' B, e.isOpen_image_symm_of_subset_target
    (isOpen_ball.preimage continuous_subtype_val) (hBT.trans inter_subset_left),
    ⟨e x, mem_ball_self hδ, e.left_inv he⟩, image_subset_iff.2 fun v hv => (hBT hv).2, ?_⟩
  have heq : e.symm '' B ∩ manifoldInterior 2 V = e.symm '' (B ∩ {v | v.val 0 ≠ 0}) := by
    ext w
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hi⟩
      refine ⟨v, ⟨hv, fun h0 => ?_⟩, rfl⟩
      refine h.mem_manifoldBoundary_iff.2 ⟨e, e.map_target (hBT hv).1, ?_⟩ hi
      rw [e.right_inv (hBT hv).1, h0]
    · rintro ⟨v, ⟨hv, h0⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hv, by_contra fun hb => h0 ?_⟩
      have := mem_manifoldBoundary_halfSpace_iff.1
        ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e (e.map_target (hBT hv).1)).1 hb)
      rwa [e.right_inv (hBT hv).1] at this
  rw [heq]
  refine IsPreconnected.image ?_ _
    (e.continuousOn_symm.mono fun v hv => (hBT hv.1).1)
  have hC : Convex ℝ (ball (e x).val δ ∩ {v | 0 < v 0}) :=
    (convex_ball _ _).inter (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) 0).isLinear 0)
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  convert hC.isPreconnected using 1
  ext v
  constructor
  · rintro ⟨w, ⟨hw, hw0⟩, rfl⟩
    exact ⟨hw, lt_of_le_of_ne w.2 (Ne.symm hw0)⟩
  · rintro ⟨hv, hv0⟩
    have hpos : (0 : ℝ) < v 0 := hv0
    exact ⟨⟨v, hpos.le⟩, ⟨hv, hpos.ne'⟩, rfl⟩

open OpenCollarExtension in
/-- **An arc with ends on one boundary line cuts off a disc.** -/
theorem IsTopologicalManifoldWithBoundary.exists_halfDisc [SimplyConnectedSpace V]
    (h : IsTopologicalManifoldWithBoundary 2 V) {c : ℝ → V} (hc : ContinuousOn c (Icc 0 1))
    (hi : InjOn c (Icc 0 1)) (hint : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ manifoldInterior 2 V)
    (h0 : c 0 ∈ manifoldBoundary 2 V)
    (hsame : c 1 ∈ connectedComponentIn (manifoldBoundary 2 V) (c 0)) :
    ∃ D : Set V, IsCompact D ∧ Nonempty (closedBall (0 : ℂ) 1 ≃ₜ D) ∧
      c '' Icc 0 1 ⊆ closure (D \ c '' Icc 0 1) ∧ IsOpen (D \ c '' Icc 0 1) ∧
      IsPreconnected (D \ c '' Icc 0 1) ∧
      D ∩ manifoldBoundary 2 V ⊆ connectedComponentIn (manifoldBoundary 2 V) (c 0) := by
  classical
  have := h.t2Space
  have := h.secondCountable
  let := OpenCollarExtension.chartedSpace h
  have hE : HasPlaneCharts (OpenCollarExtension 2 V) :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  have := hE.locallyPathConnectedSpace
  have := OpenCollarExtension.simplyConnectedSpace (n := 2) (M := V)
  have h1 : c 1 ∈ manifoldBoundary 2 V := connectedComponentIn_subset _ _ hsame
  have h01 : c 0 ≠ c 1 := fun e => zero_ne_one (hi (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) e)
  have hsame' : (⟨c 1, h1⟩ : manifoldBoundary 2 V) ∈ connectedComponent ⟨c 0, h0⟩ := by
    rw [connectedComponentIn_eq_image h0] at hsame
    obtain ⟨w, hw, hwe⟩ := hsame
    exact (Subtype.ext hwe : w = ⟨c 1, h1⟩) ▸ hw
  obtain ⟨β, hβi, hβ0, hβ1⟩ :=
    h.hasArcs_manifoldBoundary.exists_arc hsame' fun e => h01 (congrArg Subtype.val e)
  set A := c '' Icc 0 1
  set B := (fun t => (β t).1) '' Icc 0 1
  have hBc : B ⊆ connectedComponentIn (manifoldBoundary 2 V) (c 0) :=
    ((isPreconnected_Icc.image _ (continuous_subtype_val.comp β.continuous).continuousOn)
      |>.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, congrArg Subtype.val hβ0⟩
        (image_subset_iff.2 fun t _ => (β t).2))
  -- the closed curve
  let T : ℂ → ℝ := fun z => (1 - z.re) / 2
  let γ : ℂ → OpenCollarExtension 2 V := fun z =>
    if 0 ≤ z.im then incl 2 V (c (T z)) else incl 2 V (β (T z)).1
  have hT : ∀ z ∈ sphere (0 : ℂ) 1, T z ∈ Icc (0 : ℝ) 1 := fun z hz => by
    have := Complex.abs_re_le_norm z
    rw [mem_sphere_zero_iff_norm.1 hz, abs_le] at this
    exact ⟨by simp only [T]; linarith, by simp only [T]; linarith⟩
  have hT01 : ∀ z ∈ sphere (0 : ℂ) 1, z.im = 0 → T z = 0 ∨ T z = 1 := fun z hz him => by
    have hn := mem_sphere_zero_iff_norm.1 hz
    rw [Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
      Real.sqrt_mul_self_eq_abs, abs_eq zero_le_one] at hn
    rcases hn with e | e <;> simp [T, e]
  have hcβ : ∀ z ∈ sphere (0 : ℂ) 1, z.im = 0 → c (T z) = (β (T z)).1 := fun z hz him => by
    rcases hT01 z hz him with e | e <;> simp [e, hβ0, hβ1]
  have hγc : ContinuousOn γ (sphere 0 1) := by
    refine ContinuousOn.if (fun z hz => ?_)
      ((incl 2 V).continuous.comp_continuousOn
        ((hc.comp (by fun_prop) fun z hz => hT z hz).mono inter_subset_left))
      (((incl 2 V).continuous.comp
        (continuous_subtype_val.comp (β.continuous.comp (by fun_prop : Continuous T))))
          |>.continuousOn)
    have him : z.im = 0 := by
      have := frontier_le_subset_eq continuous_const Complex.continuous_im hz.2
      exact this.symm
    rw [hcβ z hz.1 him]
  have hγi : InjOn γ (sphere 0 1) := by
    have key : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, T z = T w →
        (0 ≤ z.im ↔ 0 ≤ w.im) → z = w := fun z hz w hw he hiff => by
      have hre : z.re = w.re := by simp only [T] at he; linarith
      have hn := mem_sphere_zero_iff_norm.1 hz
      have hn' := mem_sphere_zero_iff_norm.1 hw
      have h2 : z.im ^ 2 = w.im ^ 2 := by
        have a := Complex.sq_norm z
        have b := Complex.sq_norm w
        rw [hn, Complex.normSq_apply] at a
        rw [hn', Complex.normSq_apply, ← hre] at b
        nlinarith
      refine Complex.ext hre ?_
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
      · exact e
      · rcases le_or_gt 0 z.im with h' | h'
        · have := hiff.1 h'
          linarith
        · have : ¬ 0 ≤ w.im := fun h'' => (not_le.2 h') (hiff.2 h'')
          linarith
    intro z hz w hw he
    have hcross : ∀ z ∈ sphere (0 : ℂ) 1, ∀ w ∈ sphere (0 : ℂ) 1, 0 ≤ z.im → ¬ 0 ≤ w.im →
        c (T z) ≠ (β (T w)).1 := fun z hz w hw hz' hw' e => by
      have hb : c (T z) ∈ manifoldBoundary 2 V := e ▸ (β (T w)).2
      have h01' : T z = 0 ∨ T z = 1 := by
        by_contra! hne
        exact hb (hint _ ⟨(hT z hz).1.lt_of_ne hne.1.symm, (hT z hz).2.lt_of_ne hne.2⟩)
      have hTw : T w = T z := by
        refine hβi (hT w hw) (hT z hz) (Subtype.ext (e.symm.trans ?_))
        rcases h01' with e' | e' <;> simp [e', hβ0, hβ1]
      have him : w.im = 0 := by
        have hn' := Complex.sq_norm w
        rw [mem_sphere_zero_iff_norm.1 hw, Complex.normSq_apply] at hn'
        have : w.re ^ 2 = 1 := by
          rcases h01' with e' | e' <;> (simp only [T] at hTw e'; nlinarith)
        nlinarith
      exact hw' him.ge
    simp only [γ] at he
    have hinj := (isClosedEmbedding_incl (n := 2) (M := V)).injective
    split_ifs at he with hz' hw' hw'
    · exact key z hz w hw (hi (hT z hz) (hT w hw) (hinj he)) (iff_of_true hz' hw')
    · exact absurd (hinj he) (hcross z hz w hw hz' hw')
    · exact absurd (hinj he).symm (hcross w hw z hz hw' hz')
    · exact key z hz w hw (hβi (hT z hz) (hT w hw) (Subtype.ext (hinj he)))
        (iff_of_false hz' hw')
  obtain ⟨F, hF, hFγ⟩ := exists_continuousOn_closedBall_eqOn_sphere hγc
  obtain ⟨q, hq, hqs⟩ := exists_isDiscMap_of_liftableMaps hE .of_simplyConnected hF
    fun z hz w hw e => hγi hz hw (by rwa [← hFγ hz, ← hFγ hw])
  have hrim : q '' sphere 0 1 = incl 2 V '' (A ∪ B) := by
    rw [hqs, image_congr (fun z hz => hFγ hz)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      simp only [γ]
      split_ifs
      · exact mem_image_of_mem _ (Or.inl (mem_image_of_mem c (hT z hz)))
      · exact mem_image_of_mem _ (Or.inr (mem_image_of_mem _ (hT z hz)))
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        (⟨1 - 2 * t, σ * √(1 - (1 - 2 * t) ^ 2)⟩ : ℂ) ∈ sphere (0 : ℂ) 1 ∧
          T ⟨1 - 2 * t, σ * √(1 - (1 - 2 * t) ^ 2)⟩ = t := fun t ht σ hσ => by
      refine ⟨mem_sphere_zero_iff_norm.2 ?_, by simp only [T]; ring⟩
      have hsq : 0 ≤ 1 - (1 - 2 * t) ^ 2 := by nlinarith [ht.1, ht.2]
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only
      rw [show σ * √(1 - (1 - 2 * t) ^ 2) * (σ * √(1 - (1 - 2 * t) ^ 2)) =
        (σ * σ) * (√(1 - (1 - 2 * t) ^ 2) * √(1 - (1 - 2 * t) ^ 2)) by ring,
        Real.mul_self_sqrt hsq]
      rcases hσ with rfl | rfl <;> norm_num [Real.sqrt_eq_one] <;> ring
    rintro _ ⟨y, hy | hy, rfl⟩ <;> obtain ⟨t, ht, rfl⟩ := hy
    · obtain ⟨hz, hzt⟩ := hpt t ht 1 (Or.inl rfl)
      refine ⟨_, hz, ?_⟩
      simp only [γ]
      rw [if_pos (by simp [Real.sqrt_nonneg]), hzt]
    · obtain ⟨hz, hzt⟩ := hpt t ht (-1) (Or.inr rfl)
      refine ⟨_, hz, ?_⟩
      simp only [γ]
      split_ifs with him
      · rw [hcβ _ hz (le_antisymm (by simp [Real.sqrt_nonneg]) him), hzt]
      · rw [hzt]
  -- the disc lies in the surface
  set U := q '' ball 0 1
  set K := q '' closedBall 0 1
  have hU : IsOpen U := hq.isOpen_image_ball hE
  have hKc : IsCompact K := hq.isCompact_image
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hKU : ∀ p ∈ K, p ∉ U → p ∈ incl 2 V '' (A ∪ B) := by
    rintro _ ⟨z, hz, rfl⟩ hn
    rw [← hrim]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with e | e
    · exact absurd (mem_image_of_mem q (mem_ball_zero_iff.2 e)) hn
    · exact mem_image_of_mem q (mem_sphere_zero_iff_norm.2 e)
  have hrimU : ∀ p ∈ U, p ∉ incl 2 V '' (A ∪ B) := by
    rintro _ ⟨z, hz, rfl⟩ hp
    rw [← hrim] at hp
    obtain ⟨w, hw, e⟩ := hp
    have := hq.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) e
    exact (mem_ball_zero_iff.1 hz).ne (this ▸ mem_sphere_zero_iff_norm.1 hw)
  have hclos : K ⊆ closure U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hq.mem_closure_image_ball (mem_closedBall_zero_iff.1 hz)
  have hgrow : ∀ S : Set (OpenCollarExtension 2 V), IsPreconnected S →
      Disjoint S (incl 2 V '' (A ∪ B)) → (S ∩ U).Nonempty → S ⊆ U := fun S hS hd hne =>
    hS.subset_left_of_subset_union hU hKc.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left hUK) (fun p hp => (em (p ∈ K)).imp
        (fun hpK => by_contra fun hn => disjoint_left.1 hd hp (hKU p hpK hn)) id) hne
  have hUr : U ⊆ range (incl 2 V) := fun p hp => by
    rcases p.2 with e | ⟨hb, hp2⟩
    · exact ⟨p.1.1, Subtype.ext (Prod.ext rfl e.symm)⟩
    rcases hp2.eq_or_lt with e | hpos
    · exact ⟨p.1.1, Subtype.ext (Prod.ext rfl e)⟩
    exfalso
    let ρ : ℝ → OpenCollarExtension 2 V := fun s => ⟨(p.1.1, max s 0), .inr ⟨hb, le_max_right _ _⟩⟩
    have hρ : Continuous ρ := by fun_prop
    have hsub := hgrow (ρ '' Ioi 0) (isPreconnected_Ioi.image _ hρ.continuousOn)
      (disjoint_left.2 fun _ ⟨s, hs, hse⟩ ⟨w, _, hwe⟩ => by
        have := congrArg (fun r : OpenCollarExtension 2 V => r.1.2) (hwe.trans hse.symm)
        simp [incl, ρ, max_eq_left (le_of_lt hs.out)] at this
        exact hs.out.ne this)
      ⟨p, ⟨p.1.2, hpos, Subtype.ext (Prod.ext rfl (max_eq_left hpos.le))⟩, hp⟩
    obtain ⟨M, hM⟩ := (hKc.image
      (continuous_snd.comp continuous_subtype_val :
        Continuous fun r : OpenCollarExtension 2 V => r.1.2)).bddAbove
    have hs : (0 : ℝ) < max M 0 + 1 := by positivity
    have := hM ⟨_, hUK (hsub (mem_image_of_mem ρ hs)), rfl⟩
    change max (max M 0 + 1) 0 ≤ M at this
    rw [max_eq_left hs.le] at this
    linarith [le_max_left M 0]
  have hUi : U ⊆ incl 2 V '' manifoldInterior 2 V :=
    interior_range_incl (n := 2) (M := V) ▸ interior_maximal hUr hU
  have hKr : K ⊆ range (incl 2 V) :=
    hclos.trans (closure_minimal hUr isClosedEmbedding_incl.isClosed_range)
  have hemb := (isClosedEmbedding_incl (n := 2) (M := V))
  set D : Set V := incl 2 V ⁻¹' K
  set D₀ : Set V := incl 2 V ⁻¹' U
  have hABD : A ∪ B ⊆ D := fun y hy => by
    have : incl 2 V y ∈ q '' sphere 0 1 := hrim ▸ mem_image_of_mem _ hy
    exact image_mono sphere_subset_closedBall this
  have hD₀ : D₀ ⊆ D \ A := fun y hy =>
    ⟨hUK hy, fun hA => hrimU _ hy (mem_image_of_mem _ (Or.inl hA))⟩
  have hDcl : D ⊆ closure D₀ := by
    rw [hemb.isEmbedding.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
      inter_eq_left.2 hUr]
    exact preimage_mono hclos
  have hDint : ∀ y ∈ D, y ∉ B → y ∉ A → y ∈ D₀ := fun y hy hB hA => by_contra fun hn => by
    obtain ⟨w, hw, he⟩ := hKU _ hy hn
    rw [hemb.injective he] at hw
    exact hw.elim hA hB
  refine ⟨D, hemb.isCompact_preimage hKc, ?_, (subset_union_left.trans hABD).trans
    (hDcl.trans (closure_mono hD₀)), ?_, ?_, fun y ⟨hy, hyb⟩ => ?_⟩
  · have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hback : ∀ z ∈ closedBall (0 : ℂ) 1, incl 2 V (q z).1.1 = q z := fun z hz => by
      obtain ⟨w, hw⟩ := hKr (mem_image_of_mem q hz)
      rw [← hw]
      rfl
    let j : closedBall (0 : ℂ) 1 ≃ D := Equiv.ofBijective
      (fun z => ⟨(q z.1).1.1, by
        show incl 2 V _ ∈ K
        rw [hback z z.2]
        exact mem_image_of_mem q z.2⟩)
      ⟨fun z w e => Subtype.ext (hq.injOn z.2 w.2 (by
        rw [← hback z z.2, ← hback w w.2, show (q z.1).1.1 = (q w.1).1.1 from
          congrArg Subtype.val e])), fun y => by
        obtain ⟨z, hz, he⟩ := y.2
        exact ⟨⟨z, hz⟩, Subtype.ext (congrArg (fun r : OpenCollarExtension 2 V => r.1.1) he)⟩⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := j)
      (((continuous_fst.comp continuous_subtype_val).comp
        (hq.continuousOn.comp_continuous continuous_subtype_val fun z => z.2)).subtype_mk _)⟩
  · -- open at the boundary arc as well
    refine isOpen_iff_forall_mem_open.2 fun y ⟨hy, hyA⟩ => ?_
    by_cases hy0 : y ∈ D₀
    · exact ⟨D₀, hD₀, hU.preimage (incl 2 V).continuous, hy0⟩
    obtain ⟨s, hs, rfl⟩ : y ∈ B := by_contra fun hB => hy0 (hDint y hy hB hyA)
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨hs.1.lt_of_ne fun e => hyA ?_, hs.2.lt_of_ne fun e => hyA ?_⟩
      · exact ⟨0, left_mem_Icc.2 zero_le_one, by simp [← e, hβ0]⟩
      · exact ⟨1, right_mem_Icc.2 zero_le_one, by simp [e, hβ1]⟩
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (h.hasArcs_manifoldBoundary.isOpen_image
      isOpen_Ioo β.continuous.continuousOn (hβi.mono Ioo_subset_Icc_self))
    have hAc : IsClosed A := (isCompact_Icc.image_of_continuousOn hc).isClosed
    obtain ⟨W, hW, hyW, hWO, hWp⟩ := h.exists_nhds_isPreconnected_interior (β s).1
      (hO.sdiff hAc) ⟨hOe.ge (mem_image_of_mem _ hs'), hyA⟩
    have hWU : incl 2 V '' (W ∩ manifoldInterior 2 V) ⊆ U := by
      refine hgrow _ (hWp.image _ (incl 2 V).continuous.continuousOn) ?_ ?_
      · rw [disjoint_image_iff hemb.injective, disjoint_left]
        rintro w ⟨hw, hwi⟩ (hA | ⟨t, -, rfl⟩)
        · exact (hWO hw).2 hA
        · exact (β t).2 hwi
      · obtain ⟨w, hw, hw0⟩ := mem_closure_iff.1 (hDcl hy) W hW hyW
        obtain ⟨w', hw', he⟩ := hUi hw0
        exact ⟨_, ⟨w, ⟨hw, hemb.injective he ▸ hw'⟩, rfl⟩, hw0⟩
    refine ⟨W, fun w hw => ?_, hW, hyW⟩
    by_cases hwi : w ∈ manifoldInterior 2 V
    · exact hD₀ (hWU ⟨w, ⟨hw, hwi⟩, rfl⟩)
    · obtain ⟨t, ht, he⟩ := hOe.le (show (⟨w, hwi⟩ : manifoldBoundary 2 V) ∈ _ from (hWO hw).1)
      exact ⟨hABD (Or.inr ⟨t, Ioo_subset_Icc_self ht, congrArg Subtype.val he⟩), (hWO hw).2⟩
  · have hp : IsPreconnected D₀ := by
      refine hemb.isEmbedding.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_inter_range, inter_eq_left.2 hUr]
      exact (convex_ball _ _).isPreconnected.image _
        (hq.continuousOn.mono ball_subset_closedBall)
    exact hp.subset_closure hD₀ (sdiff_subset.trans hDcl)
  · have hy0 : y ∉ D₀ := fun hy0 => by
      obtain ⟨w, hw, he⟩ := hUi hy0
      exact hyb (hemb.injective he ▸ hw)
    obtain ⟨w, hw | hw, he⟩ := hKU _ hy hy0 <;> obtain rfl := hemb.injective he
    · obtain ⟨t, ht, rfl⟩ := hw
      by_cases ht0 : t = 0
      · rw [ht0]
        exact mem_connectedComponentIn h0
      by_cases ht1 : t = 1
      · rw [ht1]
        exact hsame
      exact absurd (hint t ⟨ht.1.lt_of_ne (Ne.symm ht0), ht.2.lt_of_ne ht1⟩) hyb
    · exact hBc hw

end Canon
