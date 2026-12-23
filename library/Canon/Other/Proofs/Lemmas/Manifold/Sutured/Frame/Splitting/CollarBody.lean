import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.LocalSide
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Body
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.InjectiveEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Cores.Rounding
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.CoreEdge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.ProductChild

/-!
# A part between discs less a thin collar is a body

Let a part of the open piece be cut out by a function whose zeros lie in the discs of a system. For
small `δ` what is left of it where the product of the height and the gauge of the discs is at least
`δ` is a body, as soon as the edge of the closed part is connected and discs of the piece retreat
into it, and then each of its classes comes from the piece.

Route: a flow that raises the height and the function carries this edge through the collar, and
along a band of regular levels the collar retracts onto the level `δ`. A class of the body pulled
back to the closed part has a lift on the discs in its edge, so it can be made one there and
extended by one.

## Main results

* `Canon.Sutured.Piece.CutsOffPart.eventually_exists_body`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {P : Piece SphereThree} {ψ : SphereThree → ℂ} {g : SphereThree → ℝ}

/-- A band of regular levels retracts onto each of its levels. -/
private theorem exists_levelRetraction {q : SphereThree → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {l d u : ℝ} (hld : l ≤ d) (hdu : d ≤ u)
    {B : Set SphereThree} (hBc : IsCompact B) (hB : ∀ y, q y ∈ Icc l u → y ∈ B)
    (hreg : ∀ y ∈ B, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q y ≠ 0) :
    ∃ r : SphereThree → SphereThree, Continuous r ∧ ∀ y, q y ∈ Icc l u → q (r y) = d ∧
      (q y = d → r y = y) ∧ ∃ S : Set SphereThree, IsPreconnected S ∧ y ∈ S ∧ r y ∈ S ∧
        ∀ z ∈ S, q z ∈ Icc l u := by
  obtain ⟨Φ, X, W, hΦ, hW, hBW, hX⟩ := exists_flow_mem_of_local hBc
    (fun y => {v | mvfderiv (𝓡 3) q y v = 1})
    (fun y v hv w hw s t _ _ hst => by
      simp only [mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hv hw ⊢
      rw [hv, hw, mul_one, mul_one, hst])
    fun x hx => by
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ :=
        exists_local_field_mfderiv_eq_one isOpen_univ hq.contMDiffOn (mem_univ x) (hreg x hx)
      exact ⟨U, Y, hU, hxU, hY, fun y hy => hYv y hy⟩
  have hlin : ∀ y, q y ∈ Icc l u → ∀ t ∈ Icc (l - q y) (u - q y), q (Φ t y) = q y + t :=
    fun y hy t ht => by
      have h := map_curve_eq_add_smul (v := (1 : ℝ)) (hΦ.isIntegralCurve y) hq.continuous hW
        (fun z hz => ⟨(hq z).mdifferentiableAt (by simp), hX z hz⟩) (t₀ := 0)
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
        (fun s hs e => hBW (hB _ (by
          rw [e, hΦ.map_zero, sub_zero, smul_eq_mul, mul_one]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩))) t ht
      simpa [hΦ.map_zero] using h
  refine ⟨fun y => Φ (d - q y) y, hΦ.contMDiff.continuous.comp
    ((continuous_const.sub hq.continuous).prodMk continuous_id), fun y hy => ⟨?_, ?_,
      (fun t => Φ t y) '' uIcc 0 (d - q y), isPreconnected_uIcc.image _
        (hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
      ⟨0, left_mem_uIcc, hΦ.map_zero y⟩, ⟨_, right_mem_uIcc, rfl⟩, ?_⟩⟩
  · rw [hlin y hy _ ⟨by linarith, by linarith⟩]
    ring
  · intro h
    simp [h, hΦ.map_zero]
  · rintro _ ⟨t, ht, rfl⟩
    rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · rw [hlin y hy t ⟨by linarith [hy.1, hy.2], by linarith [hy.1, hy.2]⟩]
      constructor <;> linarith [hy.1, hy.2]

namespace Piece.IsDiscSystem

/-- A map to the circle has a lift on any union of the discs of a system. -/
private theorem hasLiftOn_of_components (hψ : P.IsDiscSystem ψ) {S : Set SphereThree}
    (hS : S ⊆ P.sheet ψ) (hcomp : ∀ x ∈ S, connectedComponentIn (P.sheet ψ) x ⊆ S)
    {g : SphereThree → Circle} (hg : ContinuousOn g S) : HasLiftOn g S := by
  classical
  have : LocallyPathConnectedSpace (P.sheet ψ) := by
    have hsheet : P.sheet ψ = discSet P (fun i : Fin 0 => i.elim0) ψ := by
      ext x
      simp [Piece.sheet, discSet, offCores]
    obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_ones_inter
      (k := fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hψ.contMDiff
      (fun x hx => hψ.norm_eq_one x hx.1) (fun x hx => hψ.regular x (hsheet.superset hx))
      (fun i => i.elim0) P.isCompactSide.contMDiff (fun _ h => h)
      (fun x hx h0 => hψ.transverse_edge x (hsheet.superset hx) h0) fun i => i.elim0
    rw [show discSet P (fun i : Fin 0 => i.elim0) ψ ∩ {y | 0 ≤ P.height y} = P.sheet ψ from
      hsheet ▸ inter_eq_left.2 fun y hy => hy.1] at hM
    exact hM.locallyPathConnectedSpace
  let θ : Set SphereThree → SphereThree → ℝ := fun D =>
    if h : HasLiftOn g D then h.choose else 0
  have hθ : ∀ x ∈ S, ContinuousOn (θ (connectedComponentIn (P.sheet ψ) x))
      (connectedComponentIn (P.sheet ψ) x) ∧ ∀ y ∈ connectedComponentIn (P.sheet ψ) x,
        Circle.exp (θ (connectedComponentIn (P.sheet ψ) x) y) = g y := fun x hx => by
    have h := hasLiftOn_of_homeomorph_closedBall (hψ.isDisc x (hS hx)) (hg.mono (hcomp x hx))
    simp only [θ, dif_pos h]
    exact h.choose_spec
  refine ⟨fun x => θ (connectedComponentIn (P.sheet ψ) x) x, fun x hx => ?_,
    fun x hx => (hθ x hx).2 x (mem_connectedComponentIn (hS hx))⟩
  set D := connectedComponentIn (P.sheet ψ) x
  have hxD : x ∈ D := mem_connectedComponentIn (hS hx)
  have hD : D ∈ 𝓝[S] x := by
    refine nhdsWithin_mono x hS ?_
    rw [nhdsWithin_eq_map_subtype_coe (hS hx), mem_map,
      show Subtype.val ⁻¹' D = connectedComponent (⟨x, hS hx⟩ : P.sheet ψ) by
        rw [show D = _ from connectedComponentIn_eq_image (hS hx),
          preimage_image_eq _ Subtype.val_injective]]
    exact isOpen_connectedComponent.mem_nhds mem_connectedComponent
  refine (((hθ x hx).1 x hxD).mono_of_mem_nhdsWithin hD).congr_of_eventuallyEq ?_ rfl
  exact mem_of_superset hD fun y hy =>
    show θ (connectedComponentIn (P.sheet ψ) y) y = θ D y by rw [← connectedComponentIn_eq hy]

/-- **A part between discs less a thin collar is a body.** Each class of it comes from the piece. -/
theorem _root_.Canon.Sutured.Piece.CutsOffPart.eventually_exists_body
    (h₀ : P.CutsOffPart ψ g) (hψ : P.IsDiscSystem ψ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ k : SphereThree → ℝ, P.IsBody k ∧
      {x | 0 ≤ k x} =
        {x | 0 < P.height x ∧ 0 < g x ∧ δ ≤ Piece.cutGauge ψ x * P.height x} ∧
      ∀ c : SphereThree → Circle, ContinuousOn c {x | 0 ≤ k x} →
        ∃ G : SphereThree → Circle, ContinuousOn G P.side ∧
          HasLiftOn (fun x => G x / c x) {x | 0 ≤ k x} := by
  obtain ⟨hg, hreg, htr, hzero, hoff, hcomp, hconn, hret⟩ := h₀
  set f := P.height
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := P.isCompactSide.contMDiff
  set q : SphereThree → ℝ := fun x => Piece.cutGauge ψ x * f x
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q :=
    (Piece.contMDiff_cutGauge hψ.contMDiff).mul hf
  have hgauge : ∀ x, 0 ≤ Piece.cutGauge ψ x := fun x => Complex.normSq_nonneg _
  have hqpos : ∀ x, 0 < q x → 0 < f x ∧ ψ x ≠ 1 := fun x hx =>
    ⟨pos_of_mul_pos_right hx (hgauge x), fun h => by simp [q, Piece.cutGauge, h] at hx⟩
  set m : SphereThree → ℝ := fun x => min (f x) (g x)
  have hm : Continuous m := hf.continuous.min hg.continuous
  set A : Set SphereThree := {x | 0 ≤ m x}
  have hA : IsCompact A := (isClosed_le continuous_const hm).isCompact
  -- the product is positive just inside
  have hVq : ∀ x, 0 < m x → 0 < q x := fun x hx => by
    obtain ⟨h1, h2⟩ := lt_min_iff.1 hx
    exact mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 (hoff x h1 h2))) h1
  have hEq : ∀ x, m x = 0 → q x = 0 := fun x hx => by
    have hfx : 0 ≤ f x := hx.ge.trans (min_le_left _ _)
    rcases hfx.eq_or_lt with h | h
    · simp [q, ← h]
    · have hgx : g x = 0 := ((min_choice (f x) (g x)).resolve_left fun h' =>
        h.ne' (h'.symm.trans hx)).symm.trans hx
      simp [q, Piece.cutGauge, hzero x hfx hgx]
  -- regular levels
  have hpair : ∀ {u : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∀ x,
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x) →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × (Fin 0 → ℝ)) (fun y => (u y, (0 : Fin 0 → ℝ))) x) :=
    fun {u} hu x hs p => by
      obtain ⟨w, hw⟩ := hs p.1
      exact ⟨w, (mfderiv_pair_apply ((hu x).mdifferentiableAt (by simp)) mdifferentiableAt_const
        w).trans (Prod.ext hw (Subsingleton.elim _ _))⟩
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hψ.contMDiff
  obtain ⟨δ₀, hδ₀, hregq⟩ : ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ x, q x = δ →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x ≠ 0 := by
    have hev := eventually_surjective_cutGauge_mul (F := fun _ : SphereThree => (0 : Fin 0 → ℝ))
      hψ.contMDiff hψ.norm_eq_one contMDiff_const P.isCompact_side (fun _ h => h)
      (fun x _ h0 _ => hpair hf x fun p => exists_mfderiv_single
        (P.isCompactSide.regular x h0) p)
      (fun x hx _ h1 => hpair him x fun p => exists_mfderiv_single (hψ.regular x ⟨hx, h1⟩) p)
      fun x hx h0 h1 p => by
        obtain ⟨w, hw⟩ := hψ.transverse_edge x ⟨hx, h1⟩ h0 (p.1, p.2.1)
        have hd := (him x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have hfd := (hf x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
        have e := (mfderiv_pair_apply hfd hd w).symm.trans hw
        refine ⟨w, (mfderiv_pair_apply hfd (hd.prodMk_space mdifferentiableAt_const) w).trans
          (Prod.ext (congrArg Prod.fst e :) ?_)⟩
        exact (mfderiv_pair_apply hd mdifferentiableAt_const w).trans
          (Prod.ext (congrArg Prod.snd e :) (Subsingleton.elim _ _))
    obtain ⟨δ₀, hδ₀, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
    refine ⟨δ₀, hδ₀, fun δ hδ' x hx h0 => ?_⟩
    have hxs : x ∈ P.side := (hqpos x (hx ▸ hδ'.1)).1.le
    obtain ⟨w, hw⟩ := hδ hδ' x hxs hx ((1 : ℝ), (0 : Fin 0 → ℝ))
    have e := congrArg Prod.fst ((mfderiv_pair_apply ((hq x).mdifferentiableAt (by simp))
      mdifferentiableAt_const w).symm.trans hw)
    exact one_ne_zero (α := ℝ) (e.symm.trans (DFunLike.congr_fun h0 w))
  -- the collar
  obtain ⟨Φ, X, τ, -, h, -, -, -⟩ := exists_isRaisingFlow hf hg (contMDiff_const (c := (0 : ℝ)))
    P.isCompactSide.regular hreg htr isCompact_empty (by simp) (by simp)
  have hτ := h.pos
  have hΦc := h.isFlow.contMDiff.continuous
  have hmove : ∀ x t, 0 ≤ m x → |t| < τ / 8 → m x + t < τ / 4 → m (Φ t x) = m x + t :=
    fun x t hx ht hlt => h.min_apply (by linarith [hx.trans (min_le_left (f x) (g x))])
      (by linarith [hx.trans (min_le_right (f x) (g x))]) ht hlt
  obtain ⟨a, ⟨ha, haq⟩, haτ⟩ : ∃ a, (0 < a ∧ ∀ x, m x ∈ Icc 0 a → q x < δ₀) ∧ a < τ / 8 := by
    obtain ⟨μ, hμ, hμle⟩ := (hA.inter_right (isClosed_le continuous_const hq.continuous :
      IsClosed {x | δ₀ ≤ q x})).exists_forall_le' (a := (0 : ℝ)) hm.continuousOn fun x hx =>
        (show 0 ≤ m x from hx.1).lt_of_ne fun he =>
          hδ₀.not_ge ((show δ₀ ≤ q x from hx.2).trans_eq (hEq x he.symm))
    refine ⟨min (μ / 2) (τ / 16), ⟨lt_min (by linarith) (by linarith), fun x hx => ?_⟩,
      (min_le_right _ _).trans_lt (by linarith)⟩
    exact not_le.1 fun hq' => by linarith [hμle x ⟨hx.1, hq'⟩, hx.2, min_le_left (μ / 2) (τ / 16)]
  obtain ⟨δ₁, hδ₁, hfar⟩ := (hA.inter_right (isClosed_le continuous_const hm :
      IsClosed {x | a ≤ m x})).exists_forall_le' (a := (0 : ℝ)) hq.continuous.continuousOn
    fun x hx =>
    hVq x (ha.trans_le hx.2)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀ hδ₁)] with δ ⟨hδ, hlt⟩
  set S : Set SphereThree := {x | 0 < f x ∧ 0 < g x ∧ δ ≤ q x}
  set L : Set SphereThree := {x | 0 < m x ∧ q x = δ}
  have hLa : ∀ x ∈ L, m x ≤ a := fun x hx => le_of_not_ge fun h' => by
    linarith [hfar x ⟨hx.1.le, h'⟩, hx.2, hlt.trans_le (min_le_right _ _)]
  -- the body
  have hSA : S = A ∩ {x | δ ≤ q x} := by
    ext x
    refine ⟨fun hx => ⟨le_min hx.1.le hx.2.1.le, hx.2.2⟩, fun hx => ?_⟩
    have hm0 : 0 < m x := (show 0 ≤ m x from hx.1).lt_of_ne fun h0 => by
      linarith [hEq x h0.symm, (show δ ≤ q x from hx.2)]
    exact ⟨(lt_min_iff.1 hm0).1, (lt_min_iff.1 hm0).2, hx.2⟩
  obtain ⟨k, hk, hkS⟩ := Chartwise.exists_isCompactSide_of_locally (S := S)
    (hSA ▸ hA.inter_right (isClosed_le continuous_const hq.continuous)) fun y hy =>
      ⟨{x | 0 < m x}, fun x => q x - δ, isOpen_lt continuous_const hm, lt_min hy.1 hy.2.1,
        (hq.sub contMDiff_const).contMDiffOn, fun z hz => by
          rw [sub_nonneg]
          exact ⟨fun h' => ⟨(lt_min_iff.1 hz).1, (lt_min_iff.1 hz).2, h'⟩, fun h' => h'.2.2⟩,
        fun z _ h0 => by
          rw [show (fun x => q x - δ) = q - fun _ => δ from rfl,
            ((hq z).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.sub
              (hasMFDerivAt_const δ z) |>.mfderiv]
          intro h'
          exact hregq δ ⟨hδ, hlt.le.trans (min_le_left _ _)⟩ z (sub_eq_zero.1 h0)
            (sub_eq_zero.1 h')⟩
  have hk0 : {x | k x = 0} = L := by
    ext x
    constructor
    · intro hx
      have hxS : x ∈ S := hkS ▸ (show 0 ≤ k x from ge_of_eq hx)
      refine ⟨lt_min hxS.1 hxS.2.1, le_antisymm (not_lt.1 fun hlt' => ?_) hxS.2.2⟩
      have : x ∈ interior {y | 0 ≤ k y} := mem_interior.2 ⟨{y | 0 < m y ∧ δ < q y},
        fun y hy => hkS.ge ⟨(lt_min_iff.1 hy.1).1, (lt_min_iff.1 hy.1).2, hy.2.le⟩,
        (isOpen_lt continuous_const hm).inter (isOpen_lt continuous_const hq.continuous),
        lt_min hxS.1 hxS.2.1, hlt'⟩
      rw [hk.interior_eq] at this
      exact this.ne' hx
    · rintro ⟨hx0, hxq⟩
      have hxS : 0 ≤ k x := hkS.ge ⟨(lt_min_iff.1 hx0).1, (lt_min_iff.1 hx0).2, hxq.ge⟩
      refine le_antisymm (not_lt.1 fun hpos => ?_) hxS
      have hx' : x ∈ closure (q ⁻¹' Iio δ) := mem_closure_preimage_of_surjective hq
        (fun p => exists_mfderiv_single (hregq δ ⟨hδ, hlt.le.trans (min_le_left _ _)⟩ x hxq) p)
        (convex_Iio δ) (by rw [closure_Iio, hxq]; exact mem_Iic.2 le_rfl)
      obtain ⟨y, hy, hyq⟩ := mem_closure_iff.1 hx' {y | 0 < k y}
        (isOpen_lt continuous_const hk.contMDiff.continuous) hpos
      exact (hkS ▸ (show 0 ≤ k y from le_of_lt hy) : y ∈ S).2.2.not_gt hyq
  -- the collar retracts onto the level
  have hLc : IsCompact L := by
    rw [show L = A ∩ {x | q x = δ} from ext fun x =>
      ⟨fun hx => ⟨hx.1.le, hx.2⟩, fun hx => ⟨(show 0 ≤ m x from hx.1).lt_of_ne fun h0 => by
        linarith [hEq x h0.symm, (show q x = δ from hx.2)], hx.2⟩⟩]
    exact hA.inter_right (isClosed_eq hq.continuous continuous_const)
  obtain ⟨b, ⟨hb, hba⟩, hbL⟩ : ∃ b, (0 < b ∧ b ≤ a) ∧ ∀ x ∈ L, b ≤ m x := by
    obtain ⟨b, hb, hble⟩ := hLc.exists_forall_le' (a := (0 : ℝ)) hm.continuousOn fun x hx => hx.1
    exact ⟨min b a, ⟨lt_min hb ha, min_le_right _ _⟩, fun x hx =>
      (min_le_left _ _).trans (hble x hx)⟩
  set C : Set SphereThree := {x | m x ∈ Icc b a}
  obtain ⟨l, ⟨hl, hlδ⟩, hlC⟩ : ∃ l, (0 < l ∧ l ≤ δ) ∧ ∀ x ∈ C, l ≤ q x := by
    obtain ⟨l, hl, hle⟩ := ((isClosed_Icc.preimage hm).isCompact : IsCompact C).exists_forall_le'
      (a := (0 : ℝ)) hq.continuous.continuousOn fun x hx => hVq x (hb.trans_le hx.1)
    exact ⟨min l δ, ⟨lt_min hl hδ, min_le_right _ _⟩, fun x hx =>
      (min_le_left _ _).trans (hle x hx)⟩
  obtain ⟨r, hr, hrq⟩ := exists_levelRetraction hq hlδ (hlt.le.trans (min_le_left _ _))
    ((isClosed_Icc.preimage hq.continuous).isCompact : IsCompact (q ⁻¹' Icc l δ₀))
    (fun y hy => hy) fun y hy => hregq (q y) ⟨hl.trans_le hy.1, hy.2⟩ y rfl
  have hband : ∀ x ∈ C, q x ∈ Icc l δ₀ := fun x hx =>
    ⟨hlC x hx, (haq x ⟨hb.le.trans hx.1, hx.2⟩).le⟩
  have hrL : ∀ x ∈ C, r x ∈ L ∧ (x ∈ L → r x = x) := fun x hx => by
    obtain ⟨h1, h2, T, hT, hxT, hrT, hTq⟩ := hrq x (hband x hx)
    obtain ⟨hxf, hxg⟩ := lt_min_iff.1 (hb.trans_le hx.1)
    refine ⟨⟨lt_min (hqpos _ (h1.symm ▸ hδ)).1 (not_le.1 fun hrg => ?_), h1⟩,
      fun hxL => h2 hxL.2⟩
    obtain ⟨z, hz, hz0⟩ := hT.intermediate_value hrT hxT hg.continuous.continuousOn ⟨hrg, hxg.le⟩
    obtain ⟨hzf, hzψ⟩ := hqpos z (hl.trans_le (hTq z hz).1)
    exact hzψ (hzero z hzf.le hz0)
  -- the collar in coordinates
  set E : Set SphereThree := {x | m x = 0}
  have hpush : ∀ x ∈ E, ∀ t ∈ Icc (0 : ℝ) a, m (Φ t x) = t := fun x hx t ht => by
    rw [hmove x t (show m x = 0 from hx).ge (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
      (by rw [show m x = 0 from hx]; linarith [ht.2]), show m x = 0 from hx, zero_add]
  have hπ : ∀ x : L, m (Φ (-m x) x) = 0 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f (Φ (-(t * m x)) x) := by
    intro x
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, m (Φ (-(t * m x)) x) = m x - t * m x := fun t ht => by
      have h0 : 0 ≤ t * m x := mul_nonneg ht.1 x.2.1.le
      have h2 : t * m x ≤ a := (mul_le_of_le_one_left x.2.1.le ht.2).trans (hLa x x.2)
      rw [hmove x _ x.2.1.le (by rw [abs_neg, abs_of_nonneg h0]; linarith)
        (by linarith [hLa x x.2]), ← sub_eq_add_neg]
    refine ⟨by simpa using h1 1 ⟨zero_le_one, le_rfl⟩, fun t ht => ?_⟩
    have := (h1 t ht).symm.le.trans (min_le_left _ _)
    nlinarith [mul_le_of_le_one_left x.2.1.le ht.2]
  let π : C(L, E) := ⟨fun x => ⟨Φ (-m x) x, (hπ x).1⟩, (hΦc.comp
    ((hm.comp continuous_subtype_val).neg.prodMk continuous_subtype_val)).subtype_mk _⟩
  let T : C(E × Icc b a, L) := ⟨fun p => ⟨r (Φ p.2 p.1), (hrL _ (by
      rw [show Φ p.2 p.1 ∈ C ↔ m (Φ p.2 p.1) ∈ Icc b a from Iff.rfl,
        hpush _ p.1.2 _ ⟨hb.le.trans p.2.2.1, p.2.2.2⟩]
      exact p.2.2)).1⟩,
    (hr.comp (hΦc.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)))).subtype_mk _⟩
  let lev : C(L, Icc b a) := ⟨fun x => ⟨m x, hbL x x.2, hLa x x.2⟩,
    (hm.comp continuous_subtype_val).subtype_mk _⟩
  let top : Icc b a := ⟨a, hba, le_rfl⟩
  let σ : C(E, L) := T.comp ((ContinuousMap.id E).prodMk (ContinuousMap.const E top))
  have hT : ∀ x, T (π x, lev x) = x := fun x => Subtype.ext (by
    show r (Φ (m x) (Φ (-m x) x)) = (x : SphereThree)
    rw [← h.isFlow.map_add, add_neg_cancel, h.isFlow.map_zero]
    exact (hrL x ⟨hbL x x.2, hLa x x.2⟩).2 x.2)
  let seg : C(unitInterval × L, Icc b a) := ⟨fun p => ⟨(1 - (p.1 : ℝ)) * m p.2 + p.1 * a,
    by nlinarith [hbL p.2 p.2.2, p.1.2.1, p.1.2.2],
    by nlinarith [hLa p.2 p.2.2, p.1.2.1, p.1.2.2]⟩,
    ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (hm.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).subtype_mk _⟩
  have hhom : (ContinuousMap.id L).Homotopic (σ.comp π) := ⟨{
    toFun := fun p => T (π p.2, seg p)
    continuous_toFun := T.continuous.comp
      ((π.continuous.comp continuous_snd).prodMk seg.continuous)
    map_zero_left := fun x => by
      rw [show seg (0, x) = lev x from Subtype.ext (by simp [seg, lev])]
      exact hT x
    map_one_left := fun x => by
      show T (π x, seg (1, x)) = T (π x, top)
      rw [show seg (1, x) = top from Subtype.ext (by simp [seg, top])] }⟩
  have hLconn : IsConnected L := by
    obtain ⟨F⟩ := hhom
    have : ConnectedSpace E := isConnected_iff_connectedSpace.1 hconn
    have : Nonempty L := ⟨σ (Classical.arbitrary E)⟩
    refine isConnected_iff_connectedSpace.2 { toPreconnectedSpace := ⟨?_⟩, toNonempty := this }
    refine isPreconnected_of_forall (σ (Classical.arbitrary E)) fun x _ => ?_
    refine ⟨range (fun t => F (t, x)) ∪ range σ, subset_univ _,
      .inr (mem_range_self _), .inl ⟨0, F.map_zero_left x⟩, ?_⟩
    exact IsPreconnected.union (σ (π x)) ⟨1, F.map_one_left x⟩ (mem_range_self _)
      (isPreconnected_range (by fun_prop)) (isPreconnected_range σ.continuous)
  have hretreat : Chartwise.DiscsRetreat P.side {x | k x = 0} := by
    rw [hk0]
    refine .of_nullhomotopic fun γ γ' he hnull => ?_
    let γE : C(Circle, E) := π.comp γ
    let γS : C(Circle, P.side) :=
      ⟨fun z => ⟨γE z, (show m (γE z) = 0 from (γE z).2).ge.trans (min_le_left _ _)⟩,
        (continuous_subtype_val.comp γE.continuous).subtype_mk _⟩
    have hom : γ'.Homotopic γS := ⟨{
      toFun := fun p => ⟨Φ (-(p.1 * m (γ p.2))) (γ p.2), (hπ (γ p.2)).2 _ p.1.2⟩
      continuous_toFun := (hΦc.comp ((((continuous_subtype_val.comp continuous_fst).mul
        (hm.comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).neg).prodMk
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun z => Subtype.ext (by simp [h.isFlow.map_zero, he z])
      map_one_left := fun z => Subtype.ext (by simp [γS, γE, π]) }⟩
    obtain ⟨c, hc⟩ := hnull
    have hE : γE.Nullhomotopic :=
      hret.nullhomotopic γE γS (fun _ => rfl) ⟨c, hom.symm.trans hc⟩
    obtain ⟨y, hy⟩ := hE.comp_right σ
    exact ⟨y, ((hhom.comp (ContinuousMap.Homotopic.refl γ)).trans hy)⟩
  -- the closed part retracts on the body
  have hclass : ∀ c : SphereThree → Circle, ContinuousOn c {x | 0 ≤ k x} →
      ∃ G : SphereThree → Circle, ContinuousOn G P.side ∧
        HasLiftOn (fun x => G x / c x) {x | 0 ≤ k x} := fun c hc => by
    classical
    let push : SphereThree → SphereThree := fun x => Φ (max 0 (b - m x)) x
    have hpushc : Continuous push := hΦc.comp
      ((continuous_const.max (continuous_const.sub hm)).prodMk continuous_id)
    have hpm : ∀ x ∈ A, b ≤ m (push x) ∧ (b ≤ m x → push x = x) := fun x hx => by
      refine ⟨?_, fun h' => by simp [push, max_eq_left (sub_nonpos.2 h'), h.isFlow.map_zero]⟩
      rcases le_total b (m x) with h' | h'
      · simpa [push, max_eq_left (sub_nonpos.2 h'), h.isFlow.map_zero] using h'
      · have h0 : (0 : ℝ) ≤ m x := hx
        simp only [push, max_eq_right (sub_nonneg.2 h')]
        rw [hmove x _ h0 (by rw [abs_of_nonneg (sub_nonneg.2 h')]; linarith) (by linarith)]
        linarith
    let ρ : SphereThree → SphereThree := fun x =>
      if δ ≤ q (push x) then push x else r (push x)
    have hρ : Continuous ρ := by
      refine Continuous.if (fun x hx => ?_) hpushc (hr.comp hpushc)
      have he : q (push x) = δ :=
        (frontier_le_subset_eq continuous_const (hq.continuous.comp hpushc) hx).symm
      exact ((hrq _ ⟨he.symm ▸ hlδ, he.symm ▸ hlt.le.trans (min_le_left _ _)⟩).2.1 he).symm
    have hmS : ∀ x ∈ A, b ≤ m x → δ ≤ q x → x ∈ S := fun x _ hb' hq' =>
      ⟨(lt_min_iff.1 (hb.trans_le hb')).1, (lt_min_iff.1 (hb.trans_le hb')).2, hq'⟩
    have hρS : MapsTo ρ A {x | 0 ≤ k x} := fun x hx => by
      rw [show {x | 0 ≤ k x} = S from hkS]
      have h1 := (hpm x hx).1
      by_cases h' : δ ≤ q (push x)
      · simp only [ρ, if_pos h']
        exact hmS _ (hb.le.trans h1) h1 h'
      · simp only [ρ, if_neg h']
        have hC : push x ∈ C := ⟨h1, le_of_not_ge fun ha' => by
          linarith [hfar _ ⟨show 0 ≤ m (push x) from hb.le.trans h1, ha'⟩,
            hlt.trans_le (min_le_right δ₀ δ₁), not_le.1 h']⟩
        exact hSA ▸ ⟨show 0 ≤ m (r (push x)) from (hrL _ hC).1.1.le, (hrL _ hC).1.2.ge⟩
    have hρid : ∀ x, 0 ≤ k x → ρ x = x := fun x hx => by
      have hxS : x ∈ S := hkS ▸ hx
      have hx0 : 0 < m x := lt_min hxS.1 hxS.2.1
      have hbx : b ≤ m x := le_of_not_gt fun hlt' => by
        have h1 : ∀ t ∈ Icc (-m x) 0, m (Φ t x) = m x + t := fun t ht =>
          hmove x t hx0.le (by rw [abs_of_nonpos ht.2]; linarith [ht.1]) (by linarith [ht.2])
        have hq0 : q (Φ (-m x) x) = 0 := hEq _ (by
          rw [h1 _ ⟨le_rfl, by linarith⟩, add_neg_cancel])
        obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ :=
          ((isPreconnected_Icc (a := -m x) (b := (0 : ℝ))).image (fun t => Φ t x)
            (hΦc.comp (continuous_id.prodMk continuous_const)).continuousOn).intermediate_value
            (mem_image_of_mem _ (left_mem_Icc.2 (by linarith)))
            ⟨0, right_mem_Icc.2 (by linarith), h.isFlow.map_zero x⟩ hq.continuous.continuousOn
            ⟨hq0.le.trans hδ.le, hxS.2.2⟩
        have hmt : 0 < m (Φ t x) := by
          rw [h1 t ht]
          refine lt_of_le_of_ne (by linarith [ht.1]) fun he => ?_
          have : t = -m x := by linarith
          rw [this, hq0] at hz
          exact hδ.ne hz
        linarith [hbL _ ⟨hmt, hz⟩, h1 t ht, ht.2]
      simp only [ρ, (hpm x hx0.le).2 hbx, if_pos hxS.2.2]
    set A₀ : Set SphereThree := {x | x ∈ P.side ∧ g x = 0}
    have hA₀A : A₀ ⊆ A := fun x hx => le_min hx.1 hx.2.ge
    have hcρ : ContinuousOn (fun x => c (ρ x)) A := hc.comp hρ.continuousOn hρS
    obtain ⟨θ, hθ, hθc⟩ := hψ.hasLiftOn_of_components (S := A₀)
      (fun x hx => ⟨hx.1, hzero x hx.1 hx.2⟩)
      (fun x hx y hy => ⟨(connectedComponentIn_subset _ _ hy).1, hcomp x hx.1 hx.2 y hy⟩)
      (hcρ.mono hA₀A)
    have hA₀c : IsClosed A₀ := P.isCompact_side.isClosed.inter
      (isClosed_eq hg.continuous continuous_const)
    obtain ⟨T, hT⟩ :=
      (⟨A₀.domRestrict θ, hθ.domRestrict⟩ : C(A₀, ℝ)).exists_restrict_eq hA₀c
    let G : SphereThree → Circle := fun x =>
      if 0 ≤ g x then c (ρ x) / Circle.exp (T x) else 1
    refine ⟨G, ?_, ⟨fun x => -T x, T.continuous.neg.continuousOn, fun x hx => ?_⟩⟩
    · have h1 : ContinuousOn G (P.side ∩ {x | 0 ≤ g x}) :=
        ((hcρ.mono fun x hx => show 0 ≤ m x from le_min hx.1 hx.2).div'
          (Circle.exp.continuous.comp T.continuous).continuousOn).congr fun x hx => if_pos hx.2
      have h2 : ContinuousOn G (P.side ∩ {x | g x ≤ 0}) :=
        (continuousOn_const (c := (1 : Circle))).congr fun x hx => by
          rcases (show g x ≤ 0 from hx.2).lt_or_eq with h' | h'
          · exact if_neg h'.not_ge
          · have hT' : T x = θ x := DFunLike.congr_fun hT ⟨x, hx.1, h'⟩
            simp only [G, if_pos h'.ge, hT', hθc x ⟨hx.1, h'⟩, div_self']
      exact (h1.union_of_isClosed h2
        (P.isCompact_side.isClosed.inter (isClosed_le continuous_const hg.continuous))
        (P.isCompact_side.isClosed.inter (isClosed_le hg.continuous continuous_const))).mono
        fun x hx => (le_total 0 (g x)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩
    · simp only [G, if_pos (hkS.le hx).2.1.le, hρid x hx, Circle.exp_neg]
      rw [div_div, mul_comm, ← div_div, div_self', one_div]
  -- the side and what is outside
  have hkc := hk.contMDiff.continuous
  have hedge : IsConnected {x | k x = 0} := hk0.symm ▸ hLconn
  have hparts : IsPreconnected {x | 0 ≤ k x} ∧ IsPreconnected {x | k x ≤ 0} := by
    have hu : {x | 0 ≤ k x} ∪ {x | k x ≤ 0} = univ := eq_univ_of_forall fun x => le_total 0 (k x)
    have hi : {x | 0 ≤ k x} ∩ {x | k x ≤ 0} = {x | k x = 0} :=
      Set.ext fun x => ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
    have h1 : IsClosed {x | 0 ≤ k x} := isClosed_le continuous_const hkc
    have h2 : IsClosed {x | k x ≤ 0} := isClosed_le hkc continuous_const
    have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    exact ⟨isPreconnected_of_union_of_inter h1 h2 (hu ▸ isPreconnected_univ)
        (hi ▸ hedge.isPreconnected),
      isPreconnected_of_union_of_inter h2 h1 (union_comm _ _ ▸ hu ▸ isPreconnected_univ)
        (inter_comm _ _ ▸ hi ▸ hedge.isPreconnected)⟩
  have hpos : {x | 0 ≤ k x} ⊆ {x | 0 < P.height x} := fun x hx => (hkS.le hx).1
  refine ⟨k, ⟨hk, hpos, ⟨hedge.nonempty.mono fun x hx => ge_of_eq hx, hparts.1⟩, hedge, ?_,
    hasInjectiveEdge_of_discsRetreat hretreat fun x hx =>
      show 0 ≤ P.height x from le_of_lt (hpos hx),
    hretreat⟩, hkS, hclass⟩
  refine Chartwise.spheresBoundBalls_sphereThree ?_
  rw [show {x | 0 < k x}ᶜ = {x | k x ≤ 0} from
    Set.ext fun x => show ¬ 0 < k x ↔ k x ≤ 0 from not_lt]
  exact ⟨hedge.nonempty.mono fun x hx => le_of_eq hx, hparts.2⟩

end Piece.IsDiscSystem

end Canon.Sutured

end
