import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet
import Canon.Other.Proofs.Lemmas.Topology.CircleLiftAcross

/-!
# Classes of discs

A map to the circle with a lift on the piece off some discs of a frame that reach no core becomes,
after multiplication by powers of the classes of sheets at these discs, a map with a lift on the
piece: across one disc the lift of a map jumps by a constant, that of the class of its sheet by one
turn.

## Main definitions

* `Canon.Sutured.sheetClass`

## Main results

* `Canon.Sutured.Piece.IsSheet.hasLiftOn_sheetClass`
* `Canon.Sutured.Frame.exists_hasLiftOn_mul_zpow`
* `Canon.Sutured.Frame.exists_hasLiftOn_mul_prod`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured

section Lifts

variable {N : Type*} [TopologicalSpace N] {g g' : N → Circle} {S T : Set N}

theorem HasLiftOn.mono (h : HasLiftOn g T) (hST : S ⊆ T) : HasLiftOn g S :=
  let ⟨θ, hθ, hθg⟩ := h
  ⟨θ, hθ.mono hST, fun x hx => hθg x (hST hx)⟩

theorem HasLiftOn.mul (h : HasLiftOn g S) (h' : HasLiftOn g' S) :
    HasLiftOn (fun x => g x * g' x) S :=
  let ⟨θ, hθ, hθg⟩ := h
  let ⟨θ', hθ', hθg'⟩ := h'
  ⟨fun x => θ x + θ' x, hθ.add hθ', fun x hx => by rw [Circle.exp_add, hθg x hx, hθg' x hx]⟩

theorem HasLiftOn.zpow (h : HasLiftOn g S) (k : ℤ) : HasLiftOn (fun x => g x ^ k) S :=
  let ⟨θ, hθ, hθg⟩ := h
  ⟨fun x => k * θ x, continuousOn_const.mul hθ, fun x hx => by
    show Circle.exp ((k : ℝ) * θ x) = g x ^ k
    rw [← zsmul_eq_mul, Circle.exp_zsmul, hθg x hx]⟩

theorem HasLiftOn.comp_mapsTo {M : Type*} [TopologicalSpace M] {e : M → N} {A : Set M}
    (h : HasLiftOn g S) (he : ContinuousOn e A) (hA : MapsTo e A S) :
    HasLiftOn (fun x => g (e x)) A :=
  let ⟨θ, hθ, hθg⟩ := h
  ⟨θ ∘ e, hθ.comp he hA, fun x hx => hθg (e x) (hA hx)⟩

theorem HasLiftOn.congr (h : HasLiftOn g S) (he : EqOn g g' S) : HasLiftOn g' S :=
  let ⟨θ, hθ, hθg⟩ := h
  ⟨θ, hθ, fun x hx => (hθg x hx).trans (he hx)⟩

/-- The map to the circle that a map to the plane gives; only its values on the unit circle
matter. -/
def sheetClass (φ : N → ℂ) (x : N) : Circle := Circle.exp (Complex.arg (φ x))

omit [TopologicalSpace N] in
theorem coe_sheetClass {φ : N → ℂ} {x : N} (h : ‖φ x‖ = 1) : (sheetClass φ x : ℂ) = φ x := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (φ x)
  rw [h, Complex.ofReal_one, one_mul] at h1
  rw [sheetClass, Circle.coe_exp, h1]

theorem continuousOn_sheetClass {φ : N → ℂ} (hφ : ContinuousOn φ S)
    (h : ∀ x ∈ S, ‖φ x‖ = 1) : ContinuousOn (sheetClass φ) S :=
  IsInducing.subtypeVal.continuousOn_iff.2 (hφ.congr fun x hx => coe_sheetClass (h x hx))

omit [TopologicalSpace N] in
private theorem exp_arg_neg_add_pi {φ : N → ℂ} {x : N} (h : ‖φ x‖ = 1) :
    Circle.exp (Complex.arg (-φ x) + π) = sheetClass φ x := by
  have h1 := Complex.norm_mul_exp_arg_mul_I (-φ x)
  rw [norm_neg, h, Complex.ofReal_one, one_mul] at h1
  rw [Circle.ext_iff, coe_sheetClass h, Circle.coe_exp, Complex.ofReal_add, add_mul,
    Complex.exp_add, h1, Complex.exp_pi_mul_I]
  ring

end Lifts

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N} {φ : N → ℂ}

theorem Piece.IsSheet.continuousOn_sheetClass (hφ : P.IsSheet φ) :
    ContinuousOn (sheetClass φ) P.side :=
  Sutured.continuousOn_sheetClass hφ.contMDiff.continuous.continuousOn fun x hx =>
    hφ.norm_eq_one x hx

/-- Off the sheet `arg (-φ) + π` is continuous; it is a lift of the class of the sheet. -/
theorem Piece.IsSheet.continuousOn_arg_neg (hφ : P.IsSheet φ) :
    ContinuousOn (fun y => Complex.arg (-φ y) + π) (P.side \ P.sheet φ) := by
  refine fun y hy => (ContinuousAt.add ?_ continuousAt_const).continuousWithinAt
  refine (Complex.continuousAt_arg ?_).comp hφ.contMDiff.continuous.neg.continuousAt
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  have hre : 0 ≤ (φ y).re := by simpa using hc.1
  have him : (φ y).im = 0 := by simpa using hc.2
  have h1 : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one y hy.1, one_pow]
  refine hy.2 ⟨hy.1, Complex.ext ?_ (by simpa using him)⟩
  rw [him] at h1
  rw [Complex.one_re]
  nlinarith

/-- The class of a sheet has a lift off the sheet. -/
theorem Piece.IsSheet.hasLiftOn_sheetClass (hφ : P.IsSheet φ) :
    HasLiftOn (sheetClass φ) (P.side \ P.sheet φ) :=
  ⟨_, hφ.continuousOn_arg_neg, fun y hy => exp_arg_neg_add_pi (hφ.norm_eq_one y hy.1)⟩

/-- The class of a sheet is zero exactly when its map to the circle has a lift on the piece. -/
theorem Piece.IsSheet.isNullSheet_iff (hφ : P.IsSheet φ) :
    IsNullSheet P φ ↔ HasLiftOn (sheetClass φ) P.side := by
  refine exists_congr fun θ => and_congr_right fun _ => forall₂_congr fun x hx => ?_
  rw [Circle.ext_iff, coe_sheetClass (hφ.norm_eq_one x hx), Circle.coe_exp]

variable [IsManifold (𝓡 3) ∞ N]

/-- Near a point of a sheet there are points of the piece on both sides of it. -/
theorem Piece.IsSheet.exists_im_pos_near (hφ : P.IsSheet φ) {z : N} (hz : z ∈ P.sheet φ) {s : ℝ}
    (hs : s ≠ 0) {U : Set N} (hU : U ∈ 𝓝 z) :
    ∃ y ∈ U, 0 ≤ P.height y ∧ 0 < s * (φ y).im := by
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have him : (φ z).im = 0 := by simp [hz.2]
  have hC : Convex ℝ {t : ℝ | 0 < s * t} :=
    (convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s)
  have hcl : (0 : ℝ) ∈ closure {t : ℝ | 0 < s * t} := by
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun r => r / s) ?_ ?_
    · have : Continuous fun r : ℝ => r / s := by fun_prop
      have h0 := this.tendsto 0
      rw [zero_div] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      show 0 < s * (r / s)
      rwa [mul_div_cancel₀ _ hs]
  rcases (show 0 ≤ P.height z from hz.1).eq_or_lt with h0 | h0
  · obtain ⟨W, -, hzW, hWU, -, -, hbox⟩ := exists_submersion_box
      (P.isCompactSide.contMDiff.prodMk_space ht) (hφ.transverse z h0.symm hz.2) hU
    obtain ⟨y, hy, hyC⟩ := closure_nonempty_iff.1 ⟨z,
      (hbox _ ((convex_Ioi (0 : ℝ)).prod hC)).2 z hzW (by
        rw [closure_prod_eq, closure_Ioi]
        exact ⟨h0.le, by rw [him]; exact hcl⟩)⟩
    exact ⟨y, hWU hy, hyC.1.le, hyC.2⟩
  · have hsurj : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z) := fun t => by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! h
        exact hφ.regular z hz.1 hz.2 (ContinuousLinearMap.ext h)
      let t' : ℝ := t
      exact ⟨(t' / D v) • v, show D _ = t' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    obtain ⟨W, -, hzW, hWU, -, -, hbox⟩ := exists_submersion_box ht hsurj
      (inter_mem hU ((isOpen_lt continuous_const P.isCompactSide.contMDiff.continuous).mem_nhds h0))
    obtain ⟨y, hy, hyC⟩ := closure_nonempty_iff.1 ⟨z, (hbox _ hC).2 z hzW (by
      show (φ z).im ∈ _
      rw [him]; exact hcl)⟩
    exact ⟨y, (hWU hy).1, (hWU hy).2.le, hyC⟩

variable [T2Space N]

/-- A lift off some discs that reach no core extends over one of them after multiplication by a
power of the class of a sheet at it. -/
theorem Frame.exists_hasLiftOn_mul_zpow (F : Frame O P) {B : Set (Set N)}
    (hB : B ⊆ F.freeDiscs) {D : Set N} (hD : D ∈ F.freeDiscs) (hDB : D ∉ B) {Q : Piece N}
    (hh : Q.height = P.height) (hφ : Q.IsSheet φ) (hsheet : Q.sheet φ = D) {g : N → Circle}
    (hg : ContinuousOn g P.side) (hl : HasLiftOn g (P.side \ (⋃₀ B ∪ D))) :
    ∃ k : ℤ, HasLiftOn (fun x => g x * sheetClass φ x ^ k) (P.side \ ⋃₀ B) := by
  classical
  obtain ⟨θ, hθ, hθg⟩ := hl
  set Y : Set N := P.side \ ⋃₀ B
  have hn : ∀ y ∈ P.side, ‖φ y‖ = 1 := fun y hy => hφ.norm_eq_one y (hh ▸ hy)
  have hD' : D ∈ F.discs := hD.1
  have hDY : D ⊆ Y := fun y hy => by
    refine ⟨(F.subset_discSet hD' hy).1.1, fun ⟨E, hE, hyE⟩ => hDB ?_⟩
    rwa [(F.eq_of_mem_discs hD' hy).symm.trans (F.eq_of_mem_discs (hB hE).1 hyE)]
  -- the lift of the class of the sheet off it
  let α : N → ℝ := fun y => Complex.arg (-φ y) + π
  have hα : ContinuousOn α (P.side \ D) := by
    rw [show P.side = Q.side by simp only [Piece.side, hh], ← hsheet]
    exact hφ.continuousOn_arg_neg
  -- the neighbourhoods in which only this disc is seen
  have hV : ∀ z ∈ D, {y | 0 < (F.disc y).re} ∩ {y | 0 < (φ y).re} ∩
      (⋂ i, {y | F.core i y < 0}) ∩ (⋃₀ (F.discs \ {D}))ᶜ ∈ 𝓝 z := by
    intro z hz
    have hzd := F.subset_discSet hD' hz
    have hz1 : φ z = 1 := (show z ∈ Q.sheet φ from hsheet ▸ hz).2
    refine inter_mem (inter_mem (inter_mem ?_ ?_) (iInter_mem.2 fun i => ?_)) ?_
    · exact (isOpen_lt continuous_const (Complex.continuous_re.comp
        F.contMDiff.continuous)).mem_nhds (by simp [show F.disc z = 1 from hzd.2])
    · exact (isOpen_lt continuous_const (Complex.continuous_re.comp
        hφ.contMDiff.continuous)).mem_nhds (by simp [hz1])
    · refine (isOpen_lt (F.continuous_core i) continuous_const).mem_nhds
        (lt_of_le_of_ne (hzd.1.2 i) fun h => hD.2 ⟨hD', i, z, hz, h⟩)
    · refine (isOpen_compl_iff.2 ?_).mem_nhds fun ⟨E, hE, hzE⟩ =>
        hE.2 ((F.eq_of_mem_discs hE.1 hzE).symm.trans (F.eq_of_mem_discs hD' hz))
      rw [sUnion_eq_biUnion]
      exact (F.finite_discs.subset sdiff_subset).isClosed_biUnion fun E hE =>
        (F.isCompact_of_mem_discs hE.1).isClosed
  have hBsub : ⋃₀ B ⊆ ⋃₀ (F.discs \ {D}) :=
    sUnion_subset_sUnion fun E hE => ⟨(hB hE).1, fun h => hDB (h ▸ hE)⟩
  let gY : Y → Circle := fun y => g y
  have hgY : Continuous gY :=
    continuousOn_iff_continuous_domRestrict.1 (hg.mono sdiff_subset)
  let cY : Y → Circle := fun y => sheetClass φ y
  have hcY : Continuous cY := continuousOn_iff_continuous_domRestrict.1
    (continuousOn_sheetClass hφ.contMDiff.continuous.continuousOn fun y hy => hn y hy.1)
  -- about a point of the disc: two sides, on which both lifts differ from local ones by constants
  have hloc : ∀ z : Y, (z : N) ∈ D → ∀ U ∈ 𝓝 z, ∃ (W A B' : Set Y), W ⊆ U ∧ IsOpen W ∧ z ∈ W ∧
      IsPreconnected A ∧ IsPreconnected B' ∧ W \ Subtype.val ⁻¹' D = A ∪ B' ∧
      (∀ z' ∈ W ∩ Subtype.val ⁻¹' D, z' ∈ closure A ∧ z' ∈ closure B') ∧
      ∀ y ∈ W, 0 < (φ (y : N)).re := by
    intro z hz U hU
    obtain ⟨U', hU', hUU⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨W, hW, hzW, hWU, -, hside⟩ :=
      F.exists_disc_box (F.subset_discSet hD' hz) (inter_mem hU' (hV z hz))
    obtain ⟨A, R, hA, -, -, hRA, hAeq, hAD, hclA⟩ := hside 1 one_ne_zero
    obtain ⟨B', R', hB', -, -, hRB, hBeq, hBD, hclB⟩ := hside (-1) (by norm_num)
    have hWY : ∀ y ∈ W, y ∈ P.side → y ∈ Y := fun y hy hy' =>
      ⟨hy', fun h => (hWU hy).2.2 (hBsub h)⟩
    have hsub : ∀ {S : Set N}, S ⊆ W ∩ P.side →
        Subtype.val '' (Subtype.val ⁻¹' S : Set Y) = S := fun {S} hS => by
      rw [Subtype.image_preimage_coe, inter_eq_right]
      exact fun y hy => hWY y (hS hy).1 (hS hy).2
    have hAs : A ⊆ W ∩ P.side := hAeq ▸ inter_subset_left
    have hBs : B' ⊆ W ∩ P.side := hBeq ▸ inter_subset_left
    have hdisc : ∀ y ∈ W, y ∈ discSet P F.core F.disc → y ∈ D := fun y hy hyd => by
      by_contra hyD
      exact (hWU hy).2.2 ⟨_, ⟨mem_image_of_mem _ hyd, fun h =>
        hyD (h ▸ mem_connectedComponentIn hyd)⟩, mem_connectedComponentIn hyd⟩
    refine ⟨Subtype.val ⁻¹' W, Subtype.val ⁻¹' A, Subtype.val ⁻¹' B',
      fun y hy => hUU (hWU hy).1, hW.preimage continuous_subtype_val, hzW,
      IsInducing.subtypeVal.isPreconnected_image.1 ((hsub hAs).symm ▸ hA),
      IsInducing.subtypeVal.isPreconnected_image.1 ((hsub hBs).symm ▸ hB'), ?_, fun z' hz' => ?_,
      fun y hy => (hWU hy).2.1.1.2⟩
    · ext y
      refine ⟨fun ⟨hy, hyD⟩ => ?_, ?_⟩
      · rcases lt_trichotomy 0 (F.disc (y : N)).im with h | h | h
        · exact .inl (by rw [mem_preimage, hAeq]; exact ⟨⟨hy, y.2.1⟩, .inl (by linarith)⟩)
        · refine absurd (hdisc _ hy ?_) hyD
          have hoff : (y : N) ∈ offCores P F.core :=
            ⟨y.2.1, fun i => (mem_iInter.1 (hWU hy).2.1.2 i).le⟩
          have h1 : (F.disc (y : N)).re * (F.disc (y : N)).re +
              (F.disc (y : N)).im * (F.disc (y : N)).im = 1 := by
            rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, F.norm_eq_one _ hoff, one_pow]
          refine ⟨hoff, Complex.ext ?_ (by simpa using h.symm)⟩
          have hre : 0 < (F.disc (y : N)).re := (hWU hy).2.1.1.1
          rw [← h] at h1
          rw [Complex.one_re]
          nlinarith
        · exact .inr (by rw [mem_preimage, hBeq]; exact ⟨⟨hy, y.2.1⟩, .inl (by linarith)⟩)
      · rintro (hy | hy)
        exacts [⟨(hAs hy).1, fun h => hAD _ hy (F.subset_discSet hD' h)⟩,
          ⟨(hBs hy).1, fun h => hBD _ hy (F.subset_discSet hD' h)⟩]
    · have hd : (z' : N) ∈ W ∩ discSet P F.core F.disc := ⟨hz'.1, F.subset_discSet hD' hz'.2⟩
      rw [closure_subtype, closure_subtype, hsub hAs, hsub hBs]
      exact ⟨closure_mono hRA (hclA _ hd), closure_mono hRB (hclB _ hd)⟩
  -- the jump at one point
  obtain ⟨z₀, hz₀⟩ : D.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := hD'
    exact ⟨x, mem_connectedComponentIn hx⟩
  let z : Y := ⟨z₀, hDY hz₀⟩
  obtain ⟨U, l, hUo, hzU, hlc, hlg⟩ := exists_local_circleLift hgY z
  obtain ⟨W, A, B', hWU, hW, hzW, hA, hB', hAB, hcl, hWre⟩ := hloc z hz₀ U (hUo.mem_nhds hzU)
  have hsA : A ⊆ W \ Subtype.val ⁻¹' D := hAB ▸ subset_union_left
  have hsB : B' ⊆ W \ Subtype.val ⁻¹' D := hAB ▸ subset_union_right
  let μ : Y → ℝ := fun y => Complex.arg (φ (y : N))
  have hμ : ContinuousOn μ W := fun y hy =>
    ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (.inl (hWre y hy)))).comp
      (f := fun y : Y => φ (y : N))
      (hφ.contMDiff.continuous.comp continuous_subtype_val).continuousAt).continuousWithinAt
  have hμc : ∀ y : Y, Circle.exp (μ y) = cY y := fun y => rfl
  have hαc : ∀ y : Y, Circle.exp (α (y : N)) = cY y := fun y => exp_arg_neg_add_pi (hn _ y.2.1)
  have hθY : ContinuousOn (θ ∘ Subtype.val) (Subtype.val ⁻¹' D : Set Y)ᶜ :=
    hθ.comp continuous_subtype_val.continuousOn fun y hy =>
      ⟨y.2.1, fun h => h.elim y.2.2 hy⟩
  have hαY : ContinuousOn (α ∘ Subtype.val) (Subtype.val ⁻¹' D : Set Y)ᶜ :=
    hα.comp continuous_subtype_val.continuousOn fun y hy => ⟨y.2.1, hy⟩
  have hθc : ∀ y : Y, (y : N) ∉ D → Circle.exp (θ y) = gY y := fun y hy =>
    hθg y ⟨y.2.1, fun h => h.elim y.2.2 hy⟩
  have hshift : ∀ {S : Set Y}, IsPreconnected S → S ⊆ W \ Subtype.val ⁻¹' D → z ∈ closure S →
      ∃ (p : ℤ) (q : ℤ), (∀ y ∈ S, θ y = l y + p * (2 * π)) ∧
        ∀ y ∈ S, α y = μ y + q * (2 * π) := by
    intro S hS hsub hzS
    obtain ⟨a, ha⟩ := exists_sub_eq_const_of_circleLift hS
      (hθY.mono fun y hy => (hsub hy).2) (hlc.mono fun y hy => hWU (hsub hy).1)
      (fun y hy => hθc y (hsub hy).2) fun y hy => hlg y (hWU (hsub hy).1)
    obtain ⟨a', ha'⟩ := exists_sub_eq_const_of_circleLift hS
      (hαY.mono fun y hy => (hsub hy).2) (hμ.mono fun y hy => (hsub hy).1)
      (fun y _ => hαc y) fun y _ => hμc y
    obtain ⟨y₀, hy₀⟩ := closure_nonempty_iff.1 ⟨z, hzS⟩
    obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1
      ((hθc y₀ (hsub hy₀).2).trans (hlg y₀ (hWU (hsub hy₀).1)).symm)
    obtain ⟨q, hq⟩ := Circle.exp_eq_exp.1 ((hαc y₀).trans (hμc y₀).symm)
    refine ⟨p, q, fun y hy => ?_, fun y hy => ?_⟩
    · have h1 := ha y hy
      have h2 := ha y₀ hy₀
      simp only [Function.comp_apply] at h1 h2
      linarith
    · have h1 := ha' y hy
      have h2 := ha' y₀ hy₀
      simp only [Function.comp_apply] at h1 h2
      linarith
  obtain ⟨p, q, hp, hq⟩ := hshift hA hsA (hcl z ⟨hzW, hz₀⟩).1
  obtain ⟨p', q', hp', hq'⟩ := hshift hB' hsB (hcl z ⟨hzW, hz₀⟩).2
  -- the class of the sheet jumps by one turn
  have hqq : q' - q = 1 ∨ q' - q = -1 := by
    obtain ⟨T, hT, hTW⟩ := (mem_nhds_subtype _ _ _).1 (hW.mem_nhds hzW)
    have hval : ∀ s : ℝ, s ≠ 0 → ∃ y ∈ W \ Subtype.val ⁻¹' D, 0 < s * (φ (y : N)).im := by
      intro s hs
      obtain ⟨y, hy, hy0, hys⟩ := hφ.exists_im_pos_near (hsheet ▸ hz₀ : z₀ ∈ Q.sheet φ) hs
        (inter_mem hT (hV z₀ hz₀))
      rw [hh] at hy0
      refine ⟨⟨y, hy0, fun h => hy.2.2 (hBsub h)⟩, ⟨hTW hy.1, fun h => ?_⟩, hys⟩
      have : φ y = 1 := (show y ∈ Q.sheet φ from hsheet ▸ h).2
      simp [this] at hys
    obtain ⟨y, hy, hys⟩ := hval 1 one_ne_zero
    obtain ⟨y', hy', hys'⟩ := hval (-1) (by norm_num)
    have e : α (y : N) = μ y := by
      simp only [α, μ, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by linarith : 0 < (φ (y : N)).im),
        sub_add_cancel]
    have e' : α (y' : N) = μ y' + ((1 : ℤ) : ℝ) * (2 * π) := by
      simp only [α, μ, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by linarith : (φ (y' : N)).im < 0)]
      push_cast
      ring
    have h2π : (2 * π : ℝ) ≠ 0 := by positivity
    have hmem : ∀ {y : Y} {n : ℤ}, y ∈ W \ Subtype.val ⁻¹' D →
        α (y : N) = μ y + n * (2 * π) → n = q ∨ n = q' := fun {y n} hy h => by
      rw [hAB] at hy
      rcases hy with hy | hy
      · exact .inl (Int.cast_injective (mul_right_cancel₀ h2π
          (by linarith [hq y hy] : (n : ℝ) * (2 * π) = q * (2 * π))))
      · exact .inr (Int.cast_injective (mul_right_cancel₀ h2π
          (by linarith [hq' y hy] : (n : ℝ) * (2 * π) = q' * (2 * π))))
    rcases hmem hy (n := 0) (by simpa using e) with h | h <;>
      rcases hmem hy' (n := 1) e' with h' | h' <;> omega
  refine ⟨(q' - q) * (p - p'), ?_⟩
  set k : ℤ := (q' - q) * (p - p')
  have hk : p + k * q = p' + k * q' := by
    rcases hqq with h | h
    · simp only [k, show q' = q + 1 by omega]; ring
    · simp only [k, show q' = q - 1 by omega]; ring
  obtain ⟨θ', hθ', hθ'e, -⟩ := exists_circleLift_across
    (g := fun y => gY y * cY y ^ k) (Z := Subtype.val ⁻¹' D)
    (θ := fun y : Y => θ y + k * α y)
    (hgY.mul (hcY.zpow k)) ((F.isCompact_of_mem_discs hD').isClosed.preimage continuous_subtype_val)
    (hθY.add (continuousOn_const.mul hαY))
    (fun y hy => by
      rw [Circle.exp_add, hθc y hy, ← zsmul_eq_mul, Circle.exp_zsmul, hαc])
    (fun z' hz' U' hU' => let ⟨W, A, B', h1, h2, h3, h4, h5, h6, h7, _⟩ := hloc z' hz' U' hU'
      ⟨W, A, B', h1, h2, h3, h4, h5, h6, h7⟩)
    (fun z' hz' => by
      refine ⟨z, ?_, W, fun y => l y + k * μ y + (p + k * q : ℤ) * (2 * π), hW.mem_nhds hzW,
        ((hlc.mono hWU).add (continuousOn_const.mul hμ)).add continuousOn_const, fun y hy => ?_,
        fun y hy => ?_⟩
      · refine (IsInducing.subtypeVal.isPreconnected_image.1 ?_ :
          IsPreconnected (Subtype.val ⁻¹' D : Set Y)).subset_connectedComponentIn hz' subset_rfl hz₀
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hDY]
        exact F.isPreconnected_of_mem_discs hD'
      · rw [Circle.exp_add, Circle.exp_add, hlg y (hWU hy), ← zsmul_eq_mul, Circle.exp_zsmul, hμc,
          Circle.exp_int_mul_two_pi, mul_one]
      · rw [hAB] at hy
        rcases hy with hy | hy
        · simp only [hp y hy, hq y hy]
          push_cast
          ring
        · simp only [hp' y hy, hq' y hy, hk]
          push_cast
          ring)
  refine ⟨fun y => if hy : y ∈ Y then θ' ⟨y, hy⟩ else 0, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hθ'.congr fun y => by simp
  · simp only [dif_pos hy]
    exact hθ'e ⟨y, hy⟩

/-- A lift off some discs that reach no core extends over all of them after multiplication by
powers of the classes of sheets at them. -/
theorem Frame.exists_hasLiftOn_mul_prod (F : Frame O P) (B : Finset (Set N))
    (hB : (B : Set (Set N)) ⊆ F.freeDiscs) (ψ : Set N → N → ℂ)
    (hψ : ∀ D ∈ B, ∃ Q : Piece N, Q.height = P.height ∧ Q.IsSheet (ψ D) ∧ Q.sheet (ψ D) = D)
    {g : N → Circle} (hg : ContinuousOn g P.side)
    (hl : HasLiftOn g (P.side \ ⋃₀ (B : Set (Set N)))) :
    ∃ m : Set N → ℤ, HasLiftOn (fun x => g x * ∏ D ∈ B, sheetClass (ψ D) x ^ m D) P.side := by
  classical
  induction B using Finset.induction generalizing g with
  | empty =>
    refine ⟨0, ?_⟩
    simpa using hl
  | insert D B hD ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hB
    rw [Finset.coe_insert, sUnion_insert, union_comm] at hl
    obtain ⟨Q, hh, hs, he⟩ := hψ D (Finset.mem_insert_self D B)
    obtain ⟨k, hk⟩ := F.exists_hasLiftOn_mul_zpow hB.2 hB.1 (by simpa using hD) hh hs he hg hl
    have hside : Q.side = P.side := by simp only [Piece.side, hh]
    obtain ⟨m, hm⟩ := ih hB.2 (fun E hE => hψ E (Finset.mem_insert_of_mem hE))
      (hg.mul ((hside ▸ hs.continuousOn_sheetClass).zpow k)) hk
    refine ⟨update m D k, ?_⟩
    convert hm using 2 with x
    rw [Finset.prod_insert hD, update_self, ← mul_assoc]
    congr 1
    exact Finset.prod_congr rfl fun E hE => by rw [update_of_ne (ne_of_mem_of_not_mem hE hD)]

end Canon.Sutured

end
