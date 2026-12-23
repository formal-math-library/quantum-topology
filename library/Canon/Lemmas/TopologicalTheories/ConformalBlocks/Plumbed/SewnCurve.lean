/-
The sewn curve: two discs are removed and their circles are joined.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueBand
import Canon.Lemmas.RiemannSurface.InverseHolomorphic

/-!
# The sewn curve

Conformal sewing removes from a curve the discs `|ξ| < √t` and `|η| < √t` about two of its points
and joins the two circles that are left by `ξ η = t`.  Every plumbed curve is this sewn curve.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.cut`: the curve without the two discs.
* `FarTopology.ConformalBlocks.PointedCurve.Sewn`: the sewn curve.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed.exists_homeomorph_sewn`: plumbed curves are
  sewn curves.
-/

open BordismB BordismB.MarkedSurface Metric Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S' : MarkedSurface} {m : ℕ}

/-- The curve without the open discs `|ξ| < √t` at `p` and `|η| < √t` at `q`. -/
def cut (c : PointedCurve S m) (p q : S.points) (t : ℝ) : Set S.surface.carrier :=
  (c.coordPreimage (Sum.inl p) (ball 0 √t) ∪ c.coordPreimage (Sum.inl q) (ball 0 √t))ᶜ

/-- The points `x` and `y` of the two circles correspond by `ξ η = t`. -/
def AreJoined (c : PointedCurve S m) (p q : S.points) (t : ℝ) (x y : c.cut p q t) : Prop :=
  x.1 ∈ c.coordDomain (Sum.inl p) ∧ y.1 ∈ c.coordDomain (Sum.inl q) ∧
    c.coord (Sum.inl p) x * c.coord (Sum.inl q) y = t

/-- The **sewn curve**: the discs `|ξ| < √t` at `p` and `|η| < √t` at `q` are removed, and the
points of the two circles with `ξ η = t` are joined. -/
def Sewn (c : PointedCurve S m) (p q : S.points) (t : ℝ) : Type :=
  Quot (c.AreJoined p q t)

instance (c : PointedCurve S m) (p q : S.points) (t : ℝ) : TopologicalSpace (c.Sewn p q t) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q g S'} {c : PointedCurve S m} {t : ℝ} {c' : PointedCurve S' m}

/-- **A plumbed curve is the sewn curve.**  A homeomorphism from the sewn curve to it comes from a
map `f` that is holomorphic at every point of the curve without the open discs.  On both sides of
the circles `f` takes points `x` and `y` with `ξ(x) η(y) = t` to one point.  Outside larger discs it
is the inverse of the collapse, and it carries the other points and the coordinates there to those
of the plumbed curve. -/
theorem IsPlumbed.exists_homeomorph_sewn (h : c.IsPlumbed G t c') :
    ∃ (e : c.Sewn p q t ≃ₜ S'.surface.carrier)
      (f : c.complexStructure.Curve → c'.complexStructure.Curve) (δ : ℝ),
      (∀ x, e (Quot.mk _ x) = f x.1) ∧
      (∀ x ∈ c.cut p q t, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
      √t < δ ∧
      (∀ x ∈ c.coordPreimage (Sum.inl p) (ball 0 δ), ∀ y ∈ c.coordPreimage (Sum.inl q) (ball 0 δ),
        c.coord (Sum.inl p) x * c.coord (Sum.inl q) y = t → f x = f y) ∧
      (∀ x ∉ c.coordPreimage (Sum.inl p) (ball 0 δ) ∪ c.coordPreimage (Sum.inl q) (ball 0 δ),
        G.collapse (f x) = x) ∧
      (∀ (y : S'.points) (x : S.points), G.collapse y = x →
        f x.1 = y.1 ∧
          c'.coord (Sum.inl y) ∘ f =ᶠ[𝓝 (x : S.surface.carrier)] c.coord (Sum.inl x)) ∧
      ∀ k, f (c.point (Sum.inr k)) = c'.point (Sum.inr k) ∧
        c'.coord (Sum.inr k) ∘ f =ᶠ[𝓝 (c.point (Sum.inr k))] c.coord (Sum.inr k) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hpts, hk⟩ := id h
  obtain ⟨ht, δ, ρ, hrad, hρ, hρδ, h4, hext⟩ := h.exists_data
  obtain ⟨w, hhol, ⟨hbij, hw⟩, hcp, hcq, -, -⟩ := hext δ ρ le_rfl le_rfl hρδ hrad
  have hδ : 0 < δ := hrad.1
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht
  have hss : √t * √t = t := Real.mul_self_sqrt ht.le
  have hs : √t ≤ ρ := Real.sqrt_le_iff.2 ⟨hρ.le, h4⟩
  have hsδ : √t < δ := hs.trans_lt hρδ
  have htδ : t / δ < √t := by
    rw [div_lt_iff₀ hδ]; nlinarith
  set Dp := c.coordPreimage (Sum.inl p) (ball 0 δ) with hDp
  set Dq := c.coordPreimage (Sum.inl q) (ball 0 δ) with hDq
  set A := G.collapse ⁻¹' (Dp ∪ Dq) with hA
  have hAo : IsOpen A := PointedCurve.isOpen_band G c hδ
  have hbc : ball (0 : ℂ) δ ⊆ closedBall 0 δ := ball_subset_closedBall
  have hdis : ∀ x ∈ Dp, x ∉ Dq := fun x hx => hrad.notMem_right hbc hbc hx
  have hDpo : IsOpen Dp := (c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball
  have hDqo : IsOpen Dq := (c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball
  have : Nonempty S'.surface.carrier := by
    obtain ⟨y, -⟩ := hrad.exists_collapse_left G (z := (δ : ℂ)) (by exact_mod_cast hδ.ne')
      (by rw [Complex.norm_real, Real.norm_of_nonneg hδ.le])
    exact ⟨y⟩
  obtain ⟨e, hes, het, hew, -, -, hesymm⟩ := exists_bandChart c'.complexStructure hAo hbij hw
  have hann : IsOpen {z : ℂ | t / δ < ‖z‖ ∧ ‖z‖ < δ} := het ▸ e.open_target
  -- the inverse of the collapse away from the closed discs
  let K := c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
    c.coordPreimage (Sum.inl q) (closedBall 0 ρ)
  have hK : IsClosed K := by
    have hsub : closedBall (0 : ℂ) ρ ⊆ closedBall 0 δ := closedBall_subset_closedBall hρδ.le
    have hcl : ∀ i : PointIndex S m, closedBall 0 ρ ⊆ (c.insertion.coord i).target →
        IsClosed (c.coordPreimage i (closedBall 0 ρ)) := fun i hi => by
      have e : c.coordPreimage i (closedBall 0 ρ) = (c.insertion.coord i).symm '' closedBall 0 ρ :=
        ((c.insertion.coord i).symm_image_eq_source_inter_preimage hi).symm
      rw [e]
      exact ((isCompact_closedBall _ _).image_of_continuousOn
        ((c.insertion.coord i).continuousOn_symm.mono hi)).isClosed
    exact (hcl _ (hsub.trans hrad.2.1)).union (hcl _ (hsub.trans hrad.2.2.1))
  have hKp : (p : S.surface.carrier) ∈ K :=
    Or.inl (c.marked_mem_coordPreimage p (mem_closedBall_self hρ.le))
  have hKq : (q : S.surface.carrier) ∈ K :=
    Or.inr (c.marked_mem_coordPreimage q (mem_closedBall_self hρ.le))
  let κ : S.surface.carrier → S'.surface.carrier := Function.invFunOn G.collapse (range G.seam)ᶜ
  have hκ : ∀ x ∉ K, κ x ∉ range G.seam ∧ G.collapse (κ x) = x := fun x hx => by
    have hx' : x ∈ G.collapse '' (range G.seam)ᶜ := by
      rw [G.bijOn_collapse.image_eq]
      rintro (rfl | rfl)
      · exact hx hKp
      · exact hx hKq
    exact ⟨Function.invFunOn_mem hx', Function.invFunOn_eq hx'⟩
  have hκy : ∀ y ∉ range G.seam, κ (G.collapse y) = y := fun y hy =>
    G.bijOn_collapse.injOn.leftInvOn_invFunOn hy
  have hκhol : ∀ x ∉ K, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
      (M' := c'.complexStructure.Curve) κ x := by
    let U : Set S'.surface.carrier := G.collapse ⁻¹' Kᶜ
    have hU : IsOpen U := (isOpen_preimage_collapse G (T := Prod.snd ⁻¹' Kᶜ)
      (hK.isOpen_compl.preimage continuous_snd) fun _ => iff_of_false (fun h => h hKp)
        fun h => h hKq).preimage (f := fun y => ((0 : ℝ), y)) (by fun_prop)
    have hUs : ∀ y ∈ U, y ∉ range G.seam := fun y hy hs => hy (by
      rw [(G.mem_range_seam_iff y).1 hs]; exact hKp)
    have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (M := c'.complexStructure.Curve)
        (M' := c.complexStructure.Curve) G.collapse U := fun y hy =>
      (hhol y hy).mdifferentiableWithinAt
    have hinj : InjOn G.collapse U := G.bijOn_collapse.injOn.mono hUs
    have hinv : InvOn κ G.collapse U Kᶜ :=
      ⟨fun y hy => hκy y (hUs y hy), fun x hx => (hκ x hx).2⟩
    have hb : BijOn G.collapse U Kᶜ := ⟨fun y hy => hy, hinj, fun x hx =>
      ⟨κ x, show G.collapse (κ x) ∈ Kᶜ from (hκ x hx).2.symm ▸ hx, (hκ x hx).2⟩⟩
    have hc : ContinuousOn κ Kᶜ := by
      refine continuousOn_iff'.2 fun V hV => ⟨G.collapse '' (U ∩ V),
        RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
          (M := c'.complexStructure.Curve) (N := c.complexStructure.Curve) (hU.inter hV)
          (hd.mono inter_subset_left) (hinj.mono inter_subset_left), ?_⟩
      ext x
      constructor
      · exact fun ⟨hx, hxK⟩ => ⟨⟨κ x, ⟨show G.collapse (κ x) ∈ Kᶜ from (hκ x hxK).2.symm ▸ hxK,
          hx⟩, (hκ x hxK).2⟩, hxK⟩
      · rintro ⟨⟨y, ⟨hy, hyV⟩, rfl⟩, hxK⟩
        exact ⟨show κ (G.collapse y) ∈ V from (hκy y (hUs y hy)).symm ▸ hyV, hxK⟩
    have hm : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
        (M' := c'.complexStructure.Curve) κ Kᶜ := by
      refine RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn
        (M := c'.complexStructure.Curve) (N := c.complexStructure.Curve) (U := U) (V := Kᶜ)
        (Φ := G.collapse) (Ψ := κ) ?_ ?_ hd hb hinv ?_
      exacts [hU, hK.isOpen_compl, hc]
    exact fun x hx => (hm x hx).mdifferentiableAt (hK.isOpen_compl.mem_nhds hx)
  -- the map
  let f : S.surface.carrier → S'.surface.carrier := fun x =>
    if x ∈ Dp then e.symm (c.coord (Sum.inl p) x)
    else if x ∈ Dq then e.symm (t / c.coord (Sum.inl q) x) else κ x
  have hfp : ∀ x ∈ Dp, f x = e.symm (c.coord (Sum.inl p) x) := fun x hx => if_pos hx
  have hfq : ∀ x ∈ Dq, f x = e.symm (t / c.coord (Sum.inl q) x) := fun x hx =>
    (if_neg fun h => hdis x h hx).trans (if_pos hx)
  have hfo : ∀ x ∉ K, f x = κ x := fun x hx => by
    obtain ⟨-, h2⟩ := hκ x hx
    by_cases h1 : x ∈ Dp
    · have h3 := hcp (κ x) (h2.symm ▸ ⟨h1.1, h1.2, fun h => hx (Or.inl ⟨h1.1, h⟩)⟩)
      have h4 : κ x ∈ A := Or.inl (h2.symm ▸ h1)
      rw [hfp x h1, show c.coord (Sum.inl p) x = e (κ x) by rw [hew _ h4, h3, h2]]
      exact e.left_inv (hes.symm ▸ h4)
    by_cases h1' : x ∈ Dq
    · have h3 := hcq (κ x) (h2.symm ▸ ⟨h1'.1, h1'.2, fun h => hx (Or.inr ⟨h1'.1, h⟩)⟩)
      have h4 : κ x ∈ A := Or.inr (h2.symm ▸ h1')
      rw [hfq x h1', show t / c.coord (Sum.inl q) x = e (κ x) by rw [hew _ h4, h3, h2]]
      exact e.left_inv (hes.symm ▸ h4)
    · exact (if_neg h1).trans (if_neg h1')
  -- the values of the two coordinates in the annulus
  have hξ : ∀ x ∈ Dp, t / δ < ‖c.coord (Sum.inl p) x‖ → c.coord (Sum.inl p) x ∈ e.target :=
    fun x hx h1 => het.symm ▸ ⟨h1, mem_ball_zero_iff.1 hx.2⟩
  have hη : ∀ x ∈ Dq, t / δ < ‖c.coord (Sum.inl q) x‖ → t / c.coord (Sum.inl q) x ∈ e.target :=
    fun x hx h1 => by
      have h0 : 0 < ‖c.coord (Sum.inl q) x‖ := (div_pos ht hδ).trans h1
      rw [het, mem_ofPred_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact ⟨div_lt_div_of_pos_left ht h0 (mem_ball_zero_iff.1 hx.2), (div_lt_comm₀ hδ h0).1 h1⟩
  have hcutp : ∀ x ∈ c.cut p q t, x ∈ c.coordDomain (Sum.inl p) → √t ≤ ‖c.coord (Sum.inl p) x‖ :=
    fun x hx hxp => not_lt.1 fun h => hx (Or.inl ⟨hxp, mem_ball_zero_iff.2 h⟩)
  have hcutq : ∀ x ∈ c.cut p q t, x ∈ c.coordDomain (Sum.inl q) → √t ≤ ‖c.coord (Sum.inl q) x‖ :=
    fun x hx hxq => not_lt.1 fun h => hx (Or.inr ⟨hxq, mem_ball_zero_iff.2 h⟩)
  have hKD : ∀ x, x ∉ Dp ∪ Dq → x ∉ K := fun x hx h => hx (h.imp
    (fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩) fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
  -- it is holomorphic
  have hcoord : ∀ i : PointIndex S m, ∀ x ∈ c.coordDomain i,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) (c.coord i) x := fun i x hx =>
    ((contMDiffOn_of_mem_maximalAtlas (c.insertion.2 i).1).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hesymm' : ∀ z ∈ e.target, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := ℂ)
      (M' := c'.complexStructure.Curve) e.symm z := fun z hz =>
    (hesymm z (het ▸ hz)).mdifferentiableAt (hann.mem_nhds (het ▸ hz))
  have hfhol : ∀ x ∈ c.cut p q t, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve)
      (M' := c'.complexStructure.Curve) f x := fun x hx => by
    by_cases h1 : x ∈ Dp
    · have h2 := hesymm' _ (hξ x h1 (htδ.trans_le (hcutp x hx h1.1)))
      refine (MDifferentiableAt.comp (M := c.complexStructure.Curve) (M' := ℂ)
        (M'' := c'.complexStructure.Curve) x h2 (hcoord _ x h1.1)).congr_of_eventuallyEq ?_
      filter_upwards [hDpo.mem_nhds h1] with x' hx' using hfp x' hx'
    by_cases h1' : x ∈ Dq
    · have h3 := hcutq x hx h1'.1
      have h2 := hesymm' _ (hη x h1' (htδ.trans_le h3))
      have h4 : DifferentiableAt ℂ (fun z : ℂ => t / z) (c.coord (Sum.inl q) x) := by
        fun_prop (disch := exact norm_pos_iff.1 (hs0.trans_le h3))
      refine (MDifferentiableAt.comp (M := c.complexStructure.Curve) (M' := ℂ)
        (M'' := c'.complexStructure.Curve) (f := fun x => t / c.coord (Sum.inl q) x) x h2
          (MDifferentiableAt.comp (M := c.complexStructure.Curve) (M' := ℂ) x h4.mdifferentiableAt
            (hcoord _ x h1'.1))).congr_of_eventuallyEq ?_
      filter_upwards [hDqo.mem_nhds h1'] with x' hx' using hfq x' hx'
    · have h2 := hKD x fun h => h.elim h1 h1'
      refine (hκhol x h2).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds h2] with x' hx' using hfo x' hx'
  -- it joins the points with `ξ η = t`
  have hrel : ∀ x ∈ Dp, ∀ y ∈ Dq, c.coord (Sum.inl p) x * c.coord (Sum.inl q) y = t → f x = f y :=
    fun x hx y hy hxy => by
      have h0 : c.coord (Sum.inl q) y ≠ 0 := fun h => by
        rw [h, mul_zero] at hxy
        exact ht.ne' (by exact_mod_cast hxy.symm)
      rw [hfp x hx, hfq y hy, eq_div_of_mul_eq h0 hxy]
  have hjoin : ∀ x y, c.AreJoined p q t x y → x.1 ∈ Dp ∧ y.1 ∈ Dq := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := h
    have h4 := hcutp x x.2 h1
    have h5 := hcutq y y.2 h2
    have h6 := congrArg norm h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le] at h6
    exact ⟨⟨h1, mem_ball_zero_iff.2 (by nlinarith)⟩, h2, mem_ball_zero_iff.2 (by nlinarith)⟩
  -- the homeomorphism
  let F : c.Sewn p q t → S'.surface.carrier := Quot.lift (fun x : c.cut p q t => f x) fun x y h =>
    hrel x (hjoin x y h).1 y (hjoin x y h).2 h.2.2
  have hfA : ∀ x ∈ c.cut p q t, f x ∈ A ↔ x ∈ Dp ∪ Dq := fun x hx => by
    by_cases h1 : x ∈ Dp
    · refine iff_of_true (hes ▸ ?_) (Or.inl h1)
      exact hfp x h1 ▸ e.map_target (hξ x h1 (htδ.trans_le (hcutp x hx h1.1)))
    by_cases h1' : x ∈ Dq
    · refine iff_of_true (hes ▸ ?_) (Or.inr h1')
      exact hfq x h1' ▸ e.map_target (hη x h1' (htδ.trans_le (hcutq x hx h1'.1)))
    · have h2 := hKD x fun h => h.elim h1 h1'
      rw [hfo x h2, hA, mem_preimage, (hκ x h2).2]
  have hinj : Function.Injective F := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (hxy : f x = f y)
    have hsymm : ∀ z ∈ e.target, ∀ z' ∈ e.target, e.symm z = e.symm z' → z = z' :=
      fun z hz z' hz' => e.symm.injOn hz hz'
    have hc : ∀ i : PointIndex S m, x ∈ c.coordDomain i → y ∈ c.coordDomain i →
        c.coord i x = c.coord i y → x = y := fun i hx hy => (c.insertion.coord i).injOn hx hy
    have hx1 := fun h : x ∈ Dp => hξ x h (htδ.trans_le (hcutp x hx h.1))
    have hx2 := fun h : x ∈ Dq => hη x h (htδ.trans_le (hcutq x hx h.1))
    have hy1 := fun h : y ∈ Dp => hξ y h (htδ.trans_le (hcutp y hy h.1))
    have hy2 := fun h : y ∈ Dq => hη y h (htδ.trans_le (hcutq y hy h.1))
    have h0 : ∀ z ∈ c.cut p q t, z ∈ Dq → c.coord (Sum.inl q) z ≠ 0 := fun z hz hzq =>
      norm_pos_iff.1 (hs0.trans_le (hcutq z hz hzq.1))
    by_cases h : x ∈ Dp ∪ Dq
    · have h' : y ∈ Dp ∪ Dq := (hfA y hy).1 (hxy ▸ (hfA x hx).2 h)
      rcases h with h | h <;> rcases h' with h' | h'
      · rw [hfp x h, hfp y h'] at hxy
        exact congrArg (Quot.mk _) (Subtype.ext (hc _ h.1 h'.1 (hsymm _ (hx1 h) _ (hy1 h') hxy)))
      · rw [hfp x h, hfq y h'] at hxy
        exact Quot.sound ⟨h.1, h'.1, by
          rw [hsymm _ (hx1 h) _ (hy2 h') hxy, div_mul_cancel₀ _ (h0 y hy h')]⟩
      · rw [hfq x h, hfp y h'] at hxy
        exact (Quot.sound ⟨h'.1, h.1, by
          rw [← hsymm _ (hx2 h) _ (hy1 h') hxy, div_mul_cancel₀ _ (h0 x hx h)]⟩).symm
      · rw [hfq x h, hfq y h'] at hxy
        have h3 := hsymm _ (hx2 h) _ (hy2 h') hxy
        rw [div_eq_div_iff (h0 x hx h) (h0 y hy h')] at h3
        exact congrArg (Quot.mk _) (Subtype.ext (hc _ h.1 h'.1
          (mul_left_cancel₀ (by exact_mod_cast ht.ne') h3).symm))
    · have h' : y ∉ Dp ∪ Dq := fun h' => h ((hfA x hx).1 (hxy ▸ (hfA y hy).2 h'))
      rw [hfo x (hKD x h), hfo y (hKD y h')] at hxy
      refine congrArg (Quot.mk _) (Subtype.ext ?_)
      exact (hκ x (hKD x h)).2.symm.trans ((congrArg _ hxy).trans (hκ y (hKD y h')).2)
  have hsub : ball (0 : ℂ) √t ⊆ ball 0 δ := ball_subset_ball hsδ.le
  have hsubK : ball (0 : ℂ) √t ⊆ closedBall 0 ρ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hs)
  have hcutK : ∀ x ∉ K, x ∈ c.cut p q t := fun x hx h =>
    hx (h.imp (fun h => ⟨h.1, hsubK h.2⟩) fun h => ⟨h.1, hsubK h.2⟩)
  have hsurj : Function.Surjective F := fun y => by
    suffices h : ∃ x ∈ c.cut p q t, f x = y from h.elim fun x h => ⟨Quot.mk _ ⟨x, h.1⟩, h.2⟩
    by_cases hy : y ∈ A
    · have hz : e y ∈ {z : ℂ | t / δ < ‖z‖ ∧ ‖z‖ < δ} := het ▸ e.map_source (hes.symm ▸ hy)
      have hyz : e.symm (e y) = y := e.left_inv (hes.symm ▸ hy)
      have hz0 : 0 < ‖e y‖ := (div_pos ht hδ).trans hz.1
      rcases le_or_gt √t ‖e y‖ with h1 | h1
      · have hT := hrad.2.1 (hbc (mem_ball_zero_iff.2 hz.2))
        have h2 : c.coord (Sum.inl p) (c.coordInv (Sum.inl p) (e y)) = e y :=
          (c.insertion.coord (Sum.inl p)).right_inv hT
        have h3 : c.coordInv (Sum.inl p) (e y) ∈ Dp :=
          ⟨(c.insertion.coord (Sum.inl p)).map_target hT,
            mem_ball_zero_iff.2 ((congrArg norm h2).trans_lt hz.2)⟩
        refine ⟨_, ?_, (hfp _ h3).trans (h2.symm ▸ hyz)⟩
        rintro (h | h)
        · exact (mem_ball_zero_iff.1 h.2).not_ge (h2.symm ▸ h1)
        · exact hdis _ h3 ⟨h.1, hsub h.2⟩
      · have hn : ‖(t : ℂ) / e y‖ = t / ‖e y‖ := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have h4 : ‖(t : ℂ) / e y‖ < δ := hn ▸ (div_lt_comm₀ hδ hz0).1 hz.1
        have hT := hrad.2.2.1 (hbc (mem_ball_zero_iff.2 h4))
        have h2 : c.coord (Sum.inl q) (c.coordInv (Sum.inl q) (t / e y)) = t / e y :=
          (c.insertion.coord (Sum.inl q)).right_inv hT
        have h3 : c.coordInv (Sum.inl q) (t / e y) ∈ Dq :=
          ⟨(c.insertion.coord (Sum.inl q)).map_target hT,
            mem_ball_zero_iff.2 ((congrArg norm h2).trans_lt h4)⟩
        refine ⟨_, ?_, (hfq _ h3).trans ?_⟩
        · rintro (h | h)
          · exact hdis _ ⟨h.1, hsub h.2⟩ h3
          · have h5 : ‖c.coord (Sum.inl q) (c.coordInv (Sum.inl q) (t / e y))‖ < √t :=
              mem_ball_zero_iff.1 h.2
            rw [h2, hn, div_lt_iff₀ hz0] at h5
            nlinarith
        · rw [h2, div_div_cancel₀ (by exact_mod_cast ht.ne'), hyz]
    · have hys : y ∉ range G.seam := fun h => hy (Or.inl (by
        rw [(G.mem_range_seam_iff y).1 h]
        exact c.marked_mem_coordPreimage p (mem_ball_self hδ)))
      exact ⟨G.collapse y, hcutK _ (hKD _ hy), (hfo _ (hKD _ hy)).trans (hκy y hys)⟩
  have hcut : IsClosed (c.cut p q t) :=
    (((c.insertion.coord (Sum.inl p)).isOpen_inter_preimage isOpen_ball).union
      ((c.insertion.coord (Sum.inl q)).isOpen_inter_preimage isOpen_ball)).isClosed_compl
  have hfc : ContinuousOn f (c.cut p q t) := fun x hx =>
    (hfhol x hx).continuousAt.continuousWithinAt
  have hF : Continuous F := continuous_quot_lift _ (continuousOn_iff_continuous_domRestrict.1 hfc)
  have : CompactSpace (c.cut p q t) := isCompact_iff_compactSpace.1 hcut.isCompact
  have : CompactSpace (c.Sewn p q t) := inferInstanceAs (CompactSpace (Quot _))
  -- the points
  have hpt : ∀ (i : PointIndex S m) (j : PointIndex S' m), i ≠ Sum.inl p → i ≠ Sum.inl q →
      c'.point j ∉ range G.seam → G.collapse (c'.point j) = c.point i →
      c'.coord j =ᶠ[𝓝 (c'.point j)] c.coord i ∘ G.collapse →
      f (c.point i) = c'.point j ∧ c'.coord j ∘ f =ᶠ[𝓝 (c.point i)] c.coord i := by
    intro i j hip hiq hs hj hcoord
    have h1 : c.point i ∉ K := fun h => hrad.2.2.2.2 i hip hiq (h.imp
      (fun h => ⟨h.1, closedBall_subset_closedBall hρδ.le h.2⟩)
        fun h => ⟨h.1, closedBall_subset_closedBall hρδ.le h.2⟩)
    have h2 : f (c.point i) = c'.point j := by rw [hfo _ h1, ← hj, hκy _ hs]
    have h3 : ContinuousAt f (c.point i) := (hfhol _ (hcutK _ h1)).continuousAt
    refine ⟨h2, ?_⟩
    rw [ContinuousAt, h2] at h3
    filter_upwards [h3.eventually hcoord, hK.isOpen_compl.mem_nhds h1] with x h4 h5
    refine h4.trans ?_
    rw [Function.comp_apply, hfo x h5, (hκ x h5).2]
  refine ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩), f, δ, fun _ => rfl,
    hfhol, hsδ, hrel, fun x hx => (congrArg _ (hfo x (hKD x hx))).trans (hκ x (hKD x hx)).2, ?_, ?_⟩
  · intro y x h
    have hx : c.point (Sum.inl x) = x := c.point_inl x
    have hy : c'.point (Sum.inl y) = y := c'.point_inl y
    have hs := ((G.mem_points_iff y).1 y.2).1
    have hpq := G.bijOn_collapse.mapsTo hs
    rw [h] at hpq
    have h' := hpt (Sum.inl x) (Sum.inl y) (fun e => hpq (Or.inl (congrArg _ (Sum.inl.inj e))))
      (fun e => hpq (Or.inr (congrArg _ (Sum.inl.inj e)))) (hy.symm ▸ hs) (by rw [hx, hy, h])
      (by rw [hy]; exact hpts y x h)
    rwa [hx, hy] at h'
  · exact fun k => hpt _ _ Sum.inr_ne_inl Sum.inr_ne_inl (hk k).1 (hk k).2.1 (hk k).2.2

end FarTopology.ConformalBlocks.PointedCurve

end
