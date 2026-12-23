import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet

/-!
# The complement of a connected sheet whose class is not zero

Near each point of the sheet each of its two sides is connected, and so is the open piece near each
point off the sheet. So, the sheet being connected, either the open piece less the sheet is
connected or each side of the sheet lies in its own part, and then the class of the sheet is zero.

## Main results

* `Canon.Sutured.Piece.IsSheet.isPreconnected_interior_sdiff_sheet`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

/-- Near a point a chart shows the points over a convex set of its first coordinates as a
connected set, not empty when the coordinates of the point adhere to it. -/
theorem _root_.OpenPartialHomeomorph.exists_nhds_isPreconnected_fst {X V K : Type*}
    [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup K]
    [NormedSpace ℝ K] (e : OpenPartialHomeomorph X (V × K)) {x : X} (hx : x ∈ e.source)
    {G : X → V} (hG : ∀ y ∈ e.source, (e y).1 = G y) {W : Set X} (hW : W ∈ 𝓝 x) {D : Set V}
    (hD : Convex ℝ D) (hxD : G x ∈ closure D) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W ∧ {y | y ∈ U ∧ G y ∈ D}.Nonempty ∧
      IsPreconnected {y | y ∈ U ∧ G y ∈ D} := by
  obtain ⟨W', hW', hW'o, hxW'⟩ := _root_.mem_nhds_iff.1 hW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hW'o) (e x)
    ⟨e.map_source hx, by rwa [mem_preimage, e.left_inv hx]⟩
  set S := ball (e x) r ∩ Prod.fst ⁻¹' D
  have heq : {y | y ∈ e.symm '' ball (e x) r ∧ G y ∈ D} = e.symm '' S := by
    ext y
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hy⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      rwa [← hG _ (e.map_target (hball hq).1), e.right_inv (hball hq).1] at hy
    · rintro ⟨q, ⟨hq, hqD⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by rwa [← hG _ (e.map_target (hball hq).1), e.right_inv (hball hq).1]⟩
  refine ⟨e.symm '' ball (e x) r, e.symm.isOpen_image_of_subset_source isOpen_ball
    fun q hq => (hball hq).1, ⟨e x, mem_ball_self hr, e.left_inv hx⟩,
    image_subset_iff.2 fun q hq => hW' (hball hq).2, ?_⟩
  rw [heq]
  refine ⟨Nonempty.image _ ?_, ((convex_ball _ r).inter
    (hD.linear_preimage (LinearMap.fst ℝ V K))).isPreconnected.image _
      (e.continuousOn_symm.mono fun q hq => (hball hq.1).1)⟩
  obtain ⟨d, hdD, hd⟩ := Metric.mem_closure_iff.1 hxD r hr
  refine ⟨(d, (e x).2), ?_, hdD⟩
  rw [mem_ball, Prod.dist_eq, dist_self, hG x hx, max_eq_left dist_nonneg, dist_comm]
  exact hd

namespace Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- Near a point of the sheet each side of it in the open piece is connected and not empty. -/
private theorem IsSheet.exists_sides (hφ : P.IsSheet φ) {s : N} (hs : s ∈ P.sheet φ) {σ : ℝ}
    (hσ : σ ≠ 0) {W : Set N} (hW : W ∈ 𝓝 s) :
    ∃ U, IsOpen U ∧ s ∈ U ∧ U ⊆ W ∧
      {y | y ∈ U ∧ 0 < P.height y ∧ 0 < σ * (φ y).im}.Nonempty ∧
      IsPreconnected {y | y ∈ U ∧ 0 < P.height y ∧ 0 < σ * (φ y).im} := by
  have hconv : Convex ℝ {t : ℝ | 0 < σ * t} := convex_halfSpace_gt (LinearMap.mul ℝ ℝ σ).isLinear 0
  have hcl : (0 : ℝ) ∈ closure {t : ℝ | 0 < σ * t} := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨σ * (ε / (2 * |σ|)), ?_, ?_⟩
    · show 0 < σ * (σ * (ε / (2 * |σ|)))
      rw [← mul_assoc]
      exact mul_pos (mul_self_pos.2 hσ) (by positivity)
    · have hσ' := abs_pos.2 hσ
      rw [Real.dist_eq, zero_sub, abs_neg, abs_mul,
        abs_of_pos (show 0 < ε / (2 * |σ|) by positivity)]
      field_simp
      linarith
  rcases lt_or_eq_of_le hs.1 with hpos | h0
  · have hi : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) s ≠ 0 := hφ.regular s hs.1 hs.2
    obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) s v ≠ (0 : ℝ) := by
      by_contra! hall
      exact hi (ContinuousLinearMap.ext hall)
    obtain ⟨ψ, hsψ, -, hψG, -, -⟩ := Chartwise.exists_levelCoordinates
      isOpen_univ hφ.contMDiff_im.contMDiffOn (mem_univ s) hv
    obtain ⟨U, hU, hsU, hUW, hne, hc⟩ := (ψ.transHomeomorph
      (Homeomorph.prodComm ℂ ℝ)).exists_nhds_isPreconnected_fst (by simpa using hsψ)
      (G := fun y => (φ y).im) (fun y hy => by simpa using hψG y (by simpa using hy))
      (inter_mem hW ((isOpen_lt continuous_const P.continuous_height).mem_nhds hpos)) hconv
      (by simpa [hs.2] using hcl)
    have he : {y | y ∈ U ∧ 0 < P.height y ∧ 0 < σ * (φ y).im} =
        {y | y ∈ U ∧ (φ y).im ∈ {t : ℝ | 0 < σ * t}} :=
      Set.ext fun y => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hUW h.1).2, h.2⟩⟩
    exact ⟨U, hU, hsU, hUW.trans inter_subset_left, he ▸ hne, he ▸ hc⟩
  · obtain ⟨e, hse, heG⟩ := exists_regularPairChart P.isCompactSide.contMDiff hφ.contMDiff_im
      (hφ.transverse s h0.symm hs.2)
    obtain ⟨U, hU, hsU, hUW, hne, hc⟩ := e.exists_nhds_isPreconnected_fst hse
      (G := fun y => (P.height y, (φ y).im)) heG hW ((convex_Ioi (0 : ℝ)).prod hconv)
      (by
        rw [← h0, hs.2, closure_prod_eq, closure_Ioi]
        exact ⟨self_mem_Ici, by simpa using hcl⟩)
    exact ⟨U, hU, hsU, hUW, hne, hc⟩

/-- A point of the piece off the sheet is near one connected part of the open piece off it. -/
private theorem exists_nhds_off_sheet (hφ : P.IsSheet φ) {x : N} (hx : 0 ≤ P.height x)
    (h1 : φ x ≠ 1) {W₀ : Set N} (hW₀ : W₀ ∈ 𝓝 x) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ W₀ ∧ (U ∩ ({y | 0 < P.height y} \ P.sheet φ)).Nonempty ∧
      IsPreconnected (U ∩ ({y | 0 < P.height y} \ P.sheet φ)) := by
  have hW : {y | φ y ≠ 1} ∩ W₀ ∈ 𝓝 x :=
    inter_mem ((isOpen_ne.preimage hφ.contMDiff.continuous).mem_nhds h1) hW₀
  rcases lt_or_eq_of_le hx with hpos | h0
  · set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
    obtain ⟨U, ⟨hU, hxU, hUc⟩, hUW⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1
      (inter_mem hW ((isOpen_lt continuous_const P.continuous_height).mem_nhds hpos))
    have he : U ∩ ({y | 0 < P.height y} \ P.sheet φ) = U :=
      inter_eq_left.2 fun y hy => ⟨(hUW hy).2, fun hyS => (hUW hy).1.1 hyS.2⟩
    exact ⟨U, hU, hxU, fun y hy => (hUW hy).1.2, he.symm ▸ ⟨x, hxU⟩,
      he.symm ▸ hUc.isPreconnected⟩
  · obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v ≠ (0 : ℝ) := by
      by_contra! hall
      exact P.isCompactSide.regular x h0.symm (ContinuousLinearMap.ext hall)
    obtain ⟨ψ, hxψ, -, hψG, -, -⟩ := Chartwise.exists_levelCoordinates
      isOpen_univ P.isCompactSide.contMDiff.contMDiffOn (mem_univ x) hv
    obtain ⟨U, hU, hxU, hUW, hne, hc⟩ := (ψ.transHomeomorph
      (Homeomorph.prodComm ℂ ℝ)).exists_nhds_isPreconnected_fst (by simpa using hxψ)
      (G := P.height) (fun y hy => by simpa using hψG y (by simpa using hy)) hW
      (convex_Ioi (0 : ℝ)) (by rw [← h0, closure_Ioi]; exact self_mem_Ici)
    have he : U ∩ ({y | 0 < P.height y} \ P.sheet φ) = {y | y ∈ U ∧ P.height y ∈ Ioi 0} :=
      Set.ext fun y => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hS => (hUW h.1).1 hS.2⟩⟩
    exact ⟨U, hU, hxU, fun y hy => (hUW hy).2, he ▸ hne, he ▸ hc⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- Where the two sides of the sheet lie in different parts the class is zero. -/
private theorem isNullSheet_of_sides (hφ : P.IsSheet φ) {A B : Set N}
    (hside : ∀ x ∈ P.side \ P.sheet φ, x ∈ closure A ↔ x ∉ closure B)
    (hloc : ∀ s ∈ P.sheet φ, ∀ᶠ y in 𝓝[P.side] s,
      (0 < (φ y).im → y ∈ closure A) ∧ ((φ y).im < 0 → y ∉ closure A)) :
    IsNullSheet P φ := by
  classical
  set θ : N → ℝ := fun x => if x ∈ P.sheet φ then 0 else
    Complex.arg (-φ x) + if x ∈ closure A then π else -π
  have hz : ∀ x, ‖φ x‖ = 1 → ∀ a : ℝ, a = π ∨ a = -π →
      Complex.exp ((Complex.arg (-φ x) + a : ℝ) * Complex.I) = φ x := fun x hx a ha => by
    have h1 := Complex.norm_mul_exp_arg_mul_I (-φ x)
    rw [norm_neg, hx, Complex.ofReal_one, one_mul] at h1
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1]
    rcases ha with rfl | rfl
    · rw [Complex.exp_pi_mul_I]; ring
    · rw [show ((-π : ℝ) : ℂ) * Complex.I = -((π : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      ring
  refine ⟨θ, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxS : x ∈ P.sheet φ
    · -- near the sheet it is the argument
      have hc : ContinuousWithinAt (fun y => Complex.arg (φ y)) P.side x := by
        refine (ContinuousAt.comp' (g := Complex.arg) (Complex.continuousAt_arg ?_)
          hφ.contMDiff.continuous.continuousAt).continuousWithinAt
        simp [hxS.2, Complex.mem_slitPlane_iff]
      refine hc.congr_of_eventuallyEq ?_ (by simp [θ, hxS, hxS.2])
      have hre : ∀ᶠ y in 𝓝[P.side] x, 0 < (φ y).re := mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
          (show 0 < (φ x).re by simp [hxS.2]))
      filter_upwards [hloc x hxS, hre, self_mem_nhdsWithin] with y hy hyre hyP
      rcases lt_trichotomy (φ y).im 0 with h | h | h
      · have hyS : y ∉ P.sheet φ := fun hS => by simp [hS.2] at h
        simp only [θ, if_neg hyS, if_neg (hy.2 h), Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
        ring
      · have hyS : y ∈ P.sheet φ := ⟨hyP, hφ.eq_one_of_im_eq_zero hyP h hyre.le⟩
        simp [θ, hyS, hyS.2]
      · have hyS : y ∉ P.sheet φ := fun hS => by simp [hS.2] at h
        simp only [θ, if_neg hyS, if_pos (hy.1 h), Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
        ring
    · -- off the sheet the part is constant
      have hx1 : φ x ≠ 1 := fun h => hxS ⟨hx, h⟩
      have hc : ContinuousWithinAt (fun y => Complex.arg (-φ y)) P.side x := by
        refine (ContinuousAt.comp' (g := Complex.arg) (Complex.continuousAt_arg ?_)
          hφ.contMDiff.continuous.neg.continuousAt).continuousWithinAt
        rw [Complex.mem_slitPlane_iff]
        by_contra! h
        simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at h
        exact hx1 (hφ.eq_one_of_im_eq_zero hx h.2 h.1)
      have hS : ∀ᶠ y in 𝓝 x, φ y ≠ 1 :=
        (isOpen_ne.preimage hφ.contMDiff.continuous).mem_nhds hx1
      by_cases hA : x ∈ closure A
      · refine (hc.add continuousWithinAt_const).congr_of_eventuallyEq ?_
          (show θ x = Complex.arg (-φ x) + π by simp [θ, hxS, hA])
        filter_upwards [hS.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
          nhdsWithin_le_nhds ((isClosed_closure (s := B)).isOpen_compl.mem_nhds
            ((hside x ⟨hx, hxS⟩).1 hA))] with y hy hyP hyB
        simp [θ, show y ∉ P.sheet φ from fun h => hy h.2,
          (hside y ⟨hyP, fun h => hy h.2⟩).2 hyB]
      · refine (hc.add continuousWithinAt_const).congr_of_eventuallyEq ?_
          (show θ x = Complex.arg (-φ x) + -π by simp [θ, hxS, hA])
        filter_upwards [hS.filter_mono nhdsWithin_le_nhds,
          nhdsWithin_le_nhds ((isClosed_closure (s := A)).isOpen_compl.mem_nhds hA)] with y hy hyA
        simp [θ, show y ∉ P.sheet φ from fun h => hy h.2, show y ∉ closure A from hyA]
  · by_cases hxS : x ∈ P.sheet φ
    · simp [θ, hxS, hxS.2]
    · simp only [θ, if_neg hxS]
      exact hz x (hφ.norm_eq_one x hx) _ (ite_eq_or_eq _ _ _)

/-- The open piece less a connected sheet whose class is not zero is connected. -/
theorem IsSheet.isPreconnected_interior_sdiff_sheet (hφ : P.IsSheet φ)
    (hS : IsPreconnected (P.sheet φ)) (hnull : ¬ IsNullSheet P φ) :
    IsPreconnected ({x | 0 < P.height x} \ P.sheet φ) := by
  set O := {x | 0 < P.height x} \ P.sheet φ
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov huv
  by_contra hcon
  rw [not_or] at hcon
  set A := O ∩ u
  set B := O ∩ v
  have hdis : Disjoint A B := disjoint_left.2 fun y h h' =>
    (eq_empty_iff_forall_notMem.1 huv) y ⟨h.1, h.2, h'.2⟩
  have hAne : A ≠ ∅ := fun h => hcon.2 fun y hy =>
    (hcov hy).resolve_left fun hu' => (eq_empty_iff_forall_notMem.1 h) y ⟨hy, hu'⟩
  have hBne : B ≠ ∅ := fun h => hcon.1 fun y hy =>
    (hcov hy).resolve_right fun hv' => (eq_empty_iff_forall_notMem.1 h) y ⟨hy, hv'⟩
  have hne' : (P.sheet φ).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    refine hnull ⟨fun x => Complex.arg (-φ x) + π, ?_, fun x hx => ?_⟩
    · intro x hx
      refine ((ContinuousAt.comp' (g := Complex.arg) (Complex.continuousAt_arg ?_)
        hφ.contMDiff.continuous.neg.continuousAt).continuousWithinAt).add continuousWithinAt_const
      rw [Complex.mem_slitPlane_iff]
      by_contra! h
      simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im, neg_nonpos, neg_eq_zero] at h
      exact (eq_empty_iff_forall_notMem.1 h0) x ⟨hx, hφ.eq_one_of_im_eq_zero hx h.2 h.1⟩
    · have h1 := Complex.norm_mul_exp_arg_mul_I (-φ x)
      rw [norm_neg, hφ.norm_eq_one x hx, Complex.ofReal_one, one_mul] at h1
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, h1, Complex.exp_pi_mul_I]
      ring
  have hone : ∀ {T : Set N}, IsPreconnected T → T ⊆ O → T ⊆ A ∨ T ⊆ B := fun {T} hT hTO =>
    ((isPreconnected_iff_subset_of_disjoint.1 hT) u v hu hv (hTO.trans hcov)
      (subset_empty_iff.1 (huv ▸ inter_subset_inter_left _ hTO))).imp
      (subset_inter hTO) (subset_inter hTO)
  -- off the sheet each point adheres to one part
  have hside : ∀ x ∈ P.side \ P.sheet φ, x ∈ closure A ↔ x ∉ closure B := by
    rintro x ⟨hx, hxS⟩
    have h1 : φ x ≠ 1 := fun h => hxS ⟨hx, h⟩
    obtain ⟨U, hU, hxU, -, -, hc⟩ := exists_nhds_off_sheet hφ hx h1 univ_mem
    have hcl : ∀ C : Set N, U ∩ O ⊆ C → x ∈ closure C := fun C hC => by
      refine mem_closure_iff.2 fun V hV hxV => ?_
      obtain ⟨U', -, -, hU', ⟨z, hzU, hzO⟩, -⟩ :=
        exists_nhds_off_sheet hφ hx h1 ((hV.inter hU).mem_nhds ⟨hxV, hxU⟩)
      exact ⟨z, (hU' hzU).1, hC ⟨(hU' hzU).2, hzO⟩⟩
    have hnot : ∀ C D : Set N, U ∩ O ⊆ C → D ⊆ O → Disjoint C D → x ∉ closure D :=
      fun C D hC hD hCD hxD => by
        obtain ⟨z, hzU, hzD⟩ := mem_closure_iff.1 hxD _ hU hxU
        exact disjoint_left.1 hCD (hC ⟨hzU, hD hzD⟩) hzD
    rcases hone hc inter_subset_right with h | h
    · exact iff_of_true (hcl A h) (hnot A B h inter_subset_left hdis)
    · exact iff_of_false (hnot B A h inter_subset_left hdis.symm) (not_not.2 (hcl B h))
  -- a side of the sheet lies near the whole of it in one part
  set T : ℝ → Set N := fun σ => {y | 0 < P.height y ∧ 0 < σ * (φ y).im}
  have hTO : ∀ σ, T σ ⊆ O := fun σ y hy => ⟨hy.1, fun hyS => by simpa [hyS.2] using hy.2⟩
  have hchoice : ∀ σ : ℝ, σ ≠ 0 → ∃ C, (C = A ∨ C = B) ∧ ∀ s ∈ P.sheet φ,
      ∃ U, IsOpen U ∧ s ∈ U ∧ U ∩ T σ ⊆ C ∧ s ∈ closure (U ∩ T σ) := by
    intro σ hσ
    have hloc : ∀ s ∈ P.sheet φ, ∃ U, IsOpen U ∧ s ∈ U ∧ (U ∩ T σ ⊆ A ∨ U ∩ T σ ⊆ B) ∧
        ∀ t ∈ U ∩ P.sheet φ, t ∈ closure (U ∩ T σ) := fun s hs => by
      obtain ⟨U, hU, hsU, -, -, hc⟩ := hφ.exists_sides hs hσ univ_mem
      refine ⟨U, hU, hsU, hone hc fun y hy => hTO σ hy.2, fun t ht =>
        mem_closure_iff.2 fun V hV htV => ?_⟩
      obtain ⟨U', -, -, hU', ⟨z, hz⟩, -⟩ :=
        hφ.exists_sides ht.2 hσ ((hV.inter hU).mem_nhds ⟨htV, ht.1⟩)
      exact ⟨z, (hU' hz.1).1, (hU' hz.1).2, hz.2⟩
    set F : Set N → Set N := fun C => closure (C ∩ T σ)
    have hex : ∀ s ∈ P.sheet φ, ∀ C D : Set N, Disjoint C D → ∀ U, IsOpen U → s ∈ U →
        U ∩ T σ ⊆ C → s ∈ closure (U ∩ T σ) → s ∈ F C ∧ s ∉ F D :=
      fun s _ C D hCD U hU hsU hUC hsc =>
      ⟨closure_mono (subset_inter hUC inter_subset_right) hsc, fun hD => by
        obtain ⟨z, hzU, hzD, hzT⟩ := mem_closure_iff.1 hD _ hU hsU
        exact disjoint_left.1 hCD (hUC ⟨hzU, hzT⟩) hzD⟩
    have hFs : ∀ s ∈ P.sheet φ, (s ∈ F A ↔ s ∉ F B) := fun s hs => by
      obtain ⟨U, hU, hsU, h | h, hsc⟩ := hloc s hs
      · have := hex s hs A B hdis U hU hsU h (hsc s ⟨hsU, hs⟩)
        exact iff_of_true this.1 this.2
      · have := hex s hs B A hdis.symm U hU hsU h (hsc s ⟨hsU, hs⟩)
        exact iff_of_false this.2 (not_not.2 this.1)
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hS) _ _ isClosed_closure isClosed_closure
      (fun s hs => (em (s ∈ F A)).imp id fun h => not_not.1 fun h' => h ((hFs s hs).2 h'))
      (eq_empty_iff_forall_notMem.2 fun s hs => (hFs s hs.1).1 hs.2.1 hs.2.2) with h | h
    · refine ⟨A, .inl rfl, fun s hs => ?_⟩
      obtain ⟨U, hU, hsU, hU' | hU', hsc⟩ := hloc s hs
      · exact ⟨U, hU, hsU, hU', hsc s ⟨hsU, hs⟩⟩
      · exact absurd (h hs) (hex s hs B A hdis.symm U hU hsU hU' (hsc s ⟨hsU, hs⟩)).2
    · refine ⟨B, .inr rfl, fun s hs => ?_⟩
      obtain ⟨U, hU, hsU, hU' | hU', hsc⟩ := hloc s hs
      · exact absurd (h hs) (hex s hs A B hdis U hU hsU hU' (hsc s ⟨hsU, hs⟩)).2
      · exact ⟨U, hU, hsU, hU', hsc s ⟨hsU, hs⟩⟩
  obtain ⟨Cp, hCp, hp⟩ := hchoice 1 one_ne_zero
  obtain ⟨Cm, hCm, hm⟩ := hchoice (-1) (by norm_num)
  have hre : IsOpen {y | 0 < (φ y).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
  -- both sides in one part: then the other part is empty
  have hsame : ∀ C D : Set N, C ⊆ O → D ⊆ O → Disjoint C D →
      (∀ x ∈ P.side \ P.sheet φ, x ∈ closure C ↔ x ∉ closure D) → Cp = C → Cm = C → D = ∅ := by
    rintro C D hC hD hCD hCDside rfl rfl
    have hs' : ∀ s ∈ P.sheet φ, s ∈ closure Cm ∧ s ∉ closure D := fun s hs => by
      obtain ⟨U, hU, hsU, hUC, hsc⟩ := hp s hs
      obtain ⟨U', hU', hsU', hUC', -⟩ := hm s hs
      refine ⟨closure_mono hUC hsc, fun hsD => ?_⟩
      obtain ⟨z, ⟨⟨hzU, hzU'⟩, hzre⟩, hzD⟩ := mem_closure_iff.1 hsD _ ((hU.inter hU').inter hre)
        ⟨⟨hsU, hsU'⟩, show 0 < (φ s).re by simp [hs.2]⟩
      have hzO := hD hzD
      rcases lt_trichotomy (φ z).im 0 with h | h | h
      · exact disjoint_left.1 hCD (hUC' ⟨hzU', hzO.1, by linarith⟩) hzD
      · exact hzO.2 ⟨hzO.1.le, hφ.eq_one_of_im_eq_zero hzO.1.le h hzre.le⟩
      · exact disjoint_left.1 hCD (hUC ⟨hzU, hzO.1, by linarith⟩) hzD
    have hcl : ∀ x ∈ P.side, x ∈ closure Cm ↔ x ∉ closure D := fun x hx => by
      by_cases hxS : x ∈ P.sheet φ
      · exact iff_of_true (hs' x hxS).1 (hs' x hxS).2
      · exact hCDside x ⟨hx, hxS⟩
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 P.isConnected.isPreconnected) _ _
      isClosed_closure isClosed_closure
      (fun x hx => (em (x ∈ closure Cm)).imp id fun h => not_not.1 fun h' => h ((hcl x hx).2 h'))
      (eq_empty_iff_forall_notMem.2 fun x hx => (hcl x hx.1).1 hx.2.1 hx.2.2) with h | h
    · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      have hzP : 0 ≤ P.height z := (hD hz).1.le
      exact (hcl z hzP).1 (h hzP) (subset_closure hz)
    · refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
      obtain ⟨w, hw⟩ := hne'
      exact (hs' w hw).2 (h hw.1)
  have hdiff : ∀ C D : Set N, C ⊆ O → D ⊆ O → Disjoint C D →
      (∀ x ∈ P.side \ P.sheet φ, x ∈ closure C ↔ x ∉ closure D) → Cp = C → Cm = D →
      IsNullSheet P φ := by
    rintro C D hC hD hCD hCDside rfl rfl
    refine isNullSheet_of_sides hφ hCDside fun s hs => ?_
    obtain ⟨U, hU, hsU, hUC, -⟩ := hp s hs
    obtain ⟨U', hU', hsU', hUD, -⟩ := hm s hs
    filter_upwards [nhdsWithin_le_nhds ((hU.inter hU').mem_nhds ⟨hsU, hsU'⟩), self_mem_nhdsWithin]
      with y hy hyP
    have hyS : (φ y).im ≠ 0 → y ∈ P.side \ P.sheet φ := fun h =>
      ⟨hyP, fun hyS => h (by simp [hyS.2])⟩
    have him : Continuous fun y => (φ y).im := hφ.contMDiff_im.continuous
    refine ⟨fun h => (hCDside y (hyS h.ne')).2 fun hyD => ?_, fun h hyC => ?_⟩
    · obtain ⟨z, ⟨hzU, hzi⟩, hzD⟩ := mem_closure_iff.1 hyD _
        (hU.inter (isOpen_lt continuous_const him)) ⟨hy.1, h⟩
      exact disjoint_left.1 hCD (hUC ⟨hzU, (hD hzD).1, by linarith [show 0 < (φ z).im from hzi]⟩)
        hzD
    · obtain ⟨z, ⟨hzU, hzi⟩, hzC⟩ := mem_closure_iff.1 hyC _
        (hU'.inter (isOpen_lt him continuous_const)) ⟨hy.2, h⟩
      exact disjoint_left.1 hCD hzC
        (hUD ⟨hzU, (hC hzC).1, by linarith [show (φ z).im < 0 from hzi]⟩)
  have hside' : ∀ x ∈ P.side \ P.sheet φ, x ∈ closure B ↔ x ∉ closure A := fun x hx =>
    ⟨fun h h' => (hside x hx).1 h' h, fun h => not_not.1 fun h' => h ((hside x hx).2 h')⟩
  rcases hCp with hCp | hCp <;> rcases hCm with hCm | hCm
  · exact hBne (hsame A B inter_subset_left inter_subset_left hdis hside hCp hCm)
  · exact hnull (hdiff A B inter_subset_left inter_subset_left hdis hside hCp hCm)
  · exact hnull (hdiff B A inter_subset_left inter_subset_left hdis.symm hside' hCp hCm)
  · exact hAne (hsame B A inter_subset_left inter_subset_left hdis.symm hside' hCp hCm)

end Sutured.Piece

end Canon

end
