/-
Triples of the proofs glued along a row of ends.
-/
import Canon.Lemmas.Links5.Proofs.SphereSum.Cone
import Canon.Lemmas.Links5.Proofs.SphereSum.Rescale

/-!
# Triples glued along a row

In the proofs the ribbons cross the spheres in a row, at places in one plane. When they are straight
in the two balls as well, the two kinds of sums of the proofs are gluings along balls with straight
ribbons.

## Main definitions

* `Links5.SphereSum.IsStraightInBall Y φ t x σ`: the ribbons in the ball of the chart `φ` are
  straight.
* `Links5.SphereSum.IsRowGluing X Y e k φ t x`: the two kinds of sums of the proofs in one.

## Main results

* `Links5.SphereSum.IsRowGluing.isStraightGluing`: **a gluing along a row with straight ribbons** is
  a gluing along balls with straight ribbons.
-/

open Set Function Metric EuclideanGeometry RibbonSkein.OtherBridge
open Canon (CouponColour IsPositiveFrame ColouredTriple UnrolledWeightModule TangleEnd collarShell
  sphereTurn)
open Canon.ModifiedStrand (mirror_apply_o)
open Canon.Skein (RibbonPoint RibbonPicture SpacePicture IsFramedLeft coord)
open Canon.Skein.RibbonTangle (IsEnd)
open scoped Manifold

noncomputable section

namespace Links5.SphereSum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

/-- In the closed ball of radius four of the chart `φ` the ribbons are straight and untwisted: they
run on the rays through the points `(x j, σ, 0)`, with the ends `t`, and are framed to the left in
the plane of the diagrams. -/
def IsStraightInBall (Y : ColouredTriple r) (φ : E3 → Y.manifold.carrier)
    (t : List (TangleEnd (UnrolledWeightModule r))) (x : Fin t.length → ℝ) (σ : ℝ) : Prop :=
  ∃ P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)),
    (RibbonPicture.ofGraph Y.graph).restrict (φ '' closedBall 0 4) = P.map φ ∧
    ∀ d ∈ P.ribbons, IsFramedLeft d ∧ (d.framed.proj ≠ 0 → ∃ j, ∃ s > (0 : ℝ), ∃ c : ℝ,
      d.framed.proj = s • !₂[x j, σ, 0] ∧ IsEnd d (t.get j) ∧
        (d.direction.2 : E3) = c • !₂[x j, σ, 0])

/-- The place on the unit sphere of the ray through `(x, 1, 0)`. -/
def place (x : ℝ) : sphere (0 : E3) 1 :=
  ⟨‖(!₂[x, 1, 0] : E3)‖⁻¹ • !₂[x, 1, 0], by
    have h : ‖(!₂[x, 1, 0] : E3)‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg (fun v : E3 => v 1) h
      simp at this
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]⟩

theorem norm_row_pos (x : ℝ) : 0 < ‖(!₂[x, 1, 0] : E3)‖ := norm_pos_iff.2 fun h => by
  have := congrArg (fun v : E3 => v 1) h
  simp at this

theorem place_injective : Injective place := fun x y h => by
  have h1 : ‖(!₂[x, 1, 0] : E3)‖⁻¹ • (!₂[x, 1, 0] : E3) =
    ‖(!₂[y, 1, 0] : E3)‖⁻¹ • !₂[y, 1, 0] := congrArg Subtype.val h
  have h2 : ‖(!₂[x, 1, 0] : E3)‖⁻¹ = ‖(!₂[y, 1, 0] : E3)‖⁻¹ := by
    have := congrArg (fun v : E3 => v 1) h1
    simpa using this
  have h3 := congrArg (fun v : E3 => v 0) h1
  rw [h2] at h3
  have h4 : ‖(!₂[y, 1, 0] : E3)‖⁻¹ ≠ 0 := (inv_pos.2 (norm_row_pos y)).ne'
  simpa [h4, (norm_row_pos y).ne'] using h3

/-- The height of the row in the charts of the two balls: it crosses the first sphere below the
centre and the second one above it. -/
def side (b : Bool) : ℝ := if b then 1 else -1

theorem rescale_row (b : Bool) (x : ℝ) : rescale b !₂[x, 1, 0] = (2 : ℝ) • !₂[x, side b, 0] := by
  cases b
  · rw [rescale_false, mirror_apply_o]
    simp [side]
  · rw [rescale_true]
    simp [side]

theorem rescale_place (b : Bool) (l x : ℝ) : rescale b (l • (place x : E3)) =
    (2 * l / ‖(!₂[x, 1, 0] : E3)‖) • !₂[x, side b, 0] := by
  rw [place, map_smul, map_smul, rescale_row, smul_smul, smul_smul]
  congr 1
  ring

/-- The rays of the row in the collars. -/
theorem rescale_place_mem_collarShell (b : Bool) (x : ℝ) {l : ℝ} (h1 : 1 / 2 < l) (h2 : l < 2) :
    rescale b (l • (place x : E3)) ∈ collarShell := by
  have hn : ‖l • (place x : E3)‖ = l := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
  refine ⟨?_, ?_⟩ <;> rw [norm_rescale, hn] <;> linarith

theorem rescale_viewVec (b : Bool) : rescale b viewVec = (2 : ℝ) • viewVec := by
  cases b
  · rw [rescale_false, mirror_apply_o]
    congr 1
    ext i
    fin_cases i <;> simp [viewVec]
  · rfl

omit [r.AtLeastTwo] in
/-- Two vectors of which the second lies to the left of the first, and the vector that points to the
viewer, are a positive frame. -/
theorem isPositiveFrame_viewVec {a b : E3} (h : 0 < a 0 * b 1 - a 1 * b 0) (u : E3) {c : ℝ}
    (hc : 0 < c) : IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun u)
      (frame3 (M := E3) (x := u) a b (c • viewVec)) := by
  have ho : (Manifold.Orientation.euclidean 3).toFun u = Canon.euclideanOrientation 3 :=
    congrArg (fun O : Canon.ManifoldOrientation (𝓡 3) E3 => O.orient u)
      (Manifold.Orientation.toOther_euclidean 3)
  rw [ho]
  refine (Canon.isPositiveFrame_euclidean_det _).2 ?_
  have h1 : 0 < (Matrix.of fun i j : Fin 3 => (![a, b, c • viewVec] j : E3) i).det := by
    rw [Matrix.det_fin_three]
    have := mul_pos hc h
    simp [viewVec]
    linarith
  refine lt_of_lt_of_eq h1 (congrArg Matrix.det ?_)
  ext i j
  fin_cases j <;> rfl

variable {ι : Type} {X : ColouredTriple r} {Y : ι → ColouredTriple r}
  {e : ∀ i, (Y i).manifold.carrier → X.manifold.carrier} {k : Bool → ι}
  {φ : ∀ b, E3 → (Y (k b)).manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

theorem inBalls_rescale (c : ℝ) (i : ι) :
    inBalls k (fun b => φ b ∘ rescale b) (Iic c) i = inBalls k φ (Iic (2 * c)) i := by
  ext q
  constructor
  · rintro ⟨b, v, hv, hq⟩
    refine ⟨b, rescale b v, ?_, hq⟩
    rw [norm_rescale]
    exact mem_Iic.2 (by linarith [mem_Iic.1 hv])
  · rintro ⟨b, v, hv, hq⟩
    obtain ⟨v, rfl⟩ := (rescale b).surjective v
    rw [norm_rescale] at hv
    exact ⟨b, v, mem_Iic.2 (by linarith [mem_Iic.1 hv]), hq⟩

theorem inBalls_half (i : ι) :
    inBalls k (fun b => φ b ∘ rescale b) (Iic (1 / 2)) i = inBalls k φ (Iic 1) i := by
  rw [inBalls_rescale]
  norm_num

variable (X Y e k φ t x) in
/-- The triple `X` is glued from the triples `Y i` along two capped balls with straight ribbons, in
the notions of the proofs: the two kinds of sums in one. -/
structure IsRowGluing : Prop where
  surjective : Surjective k
  chart : ∀ b, (Y (k b)).IsBallChart (φ b)
  eq_of_eq : ∀ {b b' v v'}, ‖v‖ ≤ 4 → ‖v'‖ ≤ 4 →
    (⟨k b, φ b v⟩ : Σ i, (Y i).manifold.carrier) = ⟨k b', φ b' v'⟩ → b = b' ∧ v = v'
  isExteriorMap : ∀ i, X.IsExteriorMap (Y i) (inBalls k φ (Iic 1) i) (e i)
  cover : ⋃ i, e i '' (inBalls k φ (Iic 1) i)ᶜ = univ
  turn : ∀ v ∈ collarShell, e (k false) (φ false v) = e (k true) (φ true (sphereTurn v))
  eq_or : ∀ i, ∀ q ∉ inBalls k φ (Iic 1) i, ∀ i', ∀ q' ∉ inBalls k φ (Iic 1) i', e i q = e i' q' →
    (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨i', q'⟩ ∨ ∃ v ∈ collarShell,
      ((⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k false, φ false v⟩ ∧
        (⟨i', q'⟩ : Σ i, (Y i).manifold.carrier) = ⟨k true, φ true (sphereTurn v)⟩) ∨
      ((⟨i', q'⟩ : Σ i, (Y i).manifold.carrier) = ⟨k false, φ false v⟩ ∧
        (⟨i, q⟩ : Σ i, (Y i).manifold.carrier) = ⟨k true, φ true (sphereTurn v)⟩)
  coupon : ∀ b c, Disjoint ((Y (k b)).graph.coupon c '' Icc 0 1) (φ b '' collarShell)
  row : (Y (k false)).ShowsRowInCollar (φ false) t x
  straight : ∀ b, IsStraightInBall (Y (k b)) (φ b) t x (side b)

namespace IsRowGluing

variable (h : IsRowGluing X Y e k φ t x)
include h

theorem injective_places : Function.Injective x :=
  let ⟨_, hP, _⟩ := h.row
  hP.strictMono.injective

/-- The places of the row on the unit sphere. -/
def places : Fin t.length ↪ sphere (0 : E3) 1 :=
  ⟨fun j => place (x j), place_injective.comp h.injective_places⟩

/-- The ribbons in the first collar. -/
theorem covered_false (j : Fin t.length) {l : ℝ} (h1 : 1 / 2 < l) (h2 : l < 2) :
    φ false (rescale false (l • (place (x j) : E3))) ∈
      strandSet (graphOfTriple (Y (k false))) := by
  obtain ⟨P, hP, hPY⟩ := h.row
  have hc := rescale_place_mem_collarShell false (x j) h1 h2
  have hpos : 0 < 2 * l / ‖(!₂[x j, 1, 0] : E3)‖ := div_pos (by linarith) (norm_row_pos _)
  rw [rescale_place] at hc ⊢
  obtain ⟨d, hd, hdv⟩ := hP.covered j _ hpos (by simpa [side] using hc)
  have hd' : (tangentMap (𝓡 3) (𝓡 3) (φ false) d.framed,
      tangentMap (𝓡 3) (𝓡 3) (φ false) d.direction, d.colour) ∈
      ((RibbonPicture.ofGraph (Y (k false)).graph).restrict (φ false '' collarShell)).ribbons := by
    rw [hPY]
    exact mem_image_of_mem _ hd
  refine mem_strandSet_iff.2 ⟨_, hd'.1, ?_⟩
  show φ false d.framed.proj = _
  rw [show d.framed.proj = _ from hdv]
  simp [side]

/-- A point of a collar is off the smaller balls. -/
theorem notMem_inBalls {b : Bool} {v : E3} (hv : v ∈ collarShell) :
    φ b v ∉ inBalls k φ (Iic 1) (k b) := by
  rintro ⟨b', v', hv', hq⟩
  have hv' := mem_Iic.1 hv'
  obtain ⟨rfl, rfl⟩ := h.eq_of_eq hv.2.le (by linarith) hq
  exact absurd hv.1 hv'.not_gt

/-- The ribbons in the two collars. -/
theorem covered (b : Bool) (j : Fin t.length) {l : ℝ} (h1 : 1 / 2 < l) (h2 : l < 2) :
    φ b (rescale b (l • (place (x j) : E3))) ∈ strandSet (graphOfTriple (Y (k b))) := by
  cases b
  · exact h.covered_false j h1 h2
  have hl : 0 < l := by linarith
  have h1' : 1 / 2 < l⁻¹ := by
    rw [one_div]
    exact (inv_lt_inv₀ two_pos hl).2 h2
  have h2' : l⁻¹ < 2 := by
    rw [inv_lt_comm₀ hl two_pos, ← one_div]
    exact h1
  have hc := rescale_place_mem_collarShell false (x j) h1' h2'
  have ht := h.turn _ hc
  rw [sphereTurn_rescale_false, inversion_smul_sphere _ (inv_pos.2 hl), inv_inv] at ht
  have hm : e (k false) (φ false (rescale false (l⁻¹ • (place (x j) : E3)))) ∈ X.graph.image :=
    ((h.isExteriorMap _).mem_image_iff (h.notMem_inBalls hc)).2 (Or.inl (h.covered_false j h1' h2'))
  have hc' := rescale_place_mem_collarShell true (x j) h1 h2
  rw [ht] at hm
  refine (((h.isExteriorMap _).mem_image_iff (h.notMem_inBalls hc')).1 hm).resolve_right
    fun hc => ?_
  obtain ⟨c, hc⟩ := mem_iUnion.1 hc
  exact disjoint_left.1 (h.coupon true c) hc (mem_image_of_mem _ hc')

/-- A ribbon in a ball, read in its chart. -/
theorem straight_apply {b : Bool}
    {d : RibbonPoint (UnrolledWeightModule r) (𝓡 3) (Y (k b)).manifold.carrier}
    (hd : d ∈ (RibbonPicture.ofGraph (Y (k b)).graph).ribbons) {v : E3} (hv : ‖v‖ < 2)
    (hdv : d.framed.proj = φ b (rescale b v)) :
    IsPositiveFrame ((orientationOf (Y (k b))).toFun (φ b (rescale b v)))
      (frame3 (x := φ b (rescale b v)) (directionVec d) (bandVec d)
        (dmap (φ b ∘ rescale b) v viewVec)) ∧
    (v ≠ 0 → ∃ j, ∃ l > (0 : ℝ), v = l • (h.places j : E3) ∧ d.colour = (t.get j).1 ∧
      ∃ c > (0 : ℝ), directionVec d = dmap (φ b ∘ rescale b) v
        ((if xor b (!(t.get j).2) then c else -c) • (h.places j : E3))) := by
  obtain ⟨P, hP, hPd⟩ := h.straight b
  have hu : ‖rescale b v‖ < 4 := by
    rw [norm_rescale]
    linarith
  obtain ⟨⟨⟨u₁, a⟩, ⟨u₂, c⟩, col⟩, hd₀, rfl⟩ := (congrArg RibbonPicture.ribbons hP).subset
    ⟨hd, hdv ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 hu.le)⟩
  have h2 : φ b u₂ = φ b u₁ := RibbonPicture.direction_proj _ _ hd
  obtain rfl : u₂ = u₁ := (h.chart b).injective h2
  obtain rfl : u₂ = rescale b v := (h.chart b).injective hdv
  obtain ⟨hleft, hray⟩ := hPd _ hd₀
  have hφ := (h.chart b).isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)
  have hdm : ∀ w : E3, dmap (φ b ∘ rescale b) v w = dmap (φ b) (rescale b v) (rescale b w) :=
    fun w => by
      have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (rescale b) v :=
        mdifferentiableAt_iff_differentiableAt.2 (rescale b).differentiableAt
      have h2 : dmap (rescale b) v = fderiv ℝ (rescale b) v := mfderiv_eq_fderiv
      rw [dmap_comp (hφ _) h1, h2, (rescale b).fderiv]
      rfl
  have hpos : (Manifold.Orientation.euclidean 3).PreservesAt (orientationOf (Y (k b))) (φ b)
      (rescale b v) := by
    have := (h.chart b).positive (rescale b v)
    rw [← Manifold.Orientation.toOther_euclidean] at this
    exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 this
  refine ⟨?_, fun hv0 => ?_⟩
  · rw [hdm, rescale_viewVec]
    exact isPositiveFrame_dmap hpos (isPositiveFrame_viewVec (a := c) (b := a) hleft.2 _ two_pos)
  · obtain ⟨j, s, hs, c', hu', ⟨hcol, hend⟩, hdir⟩ := hray ((rescale b).map_eq_zero_iff.not.2 hv0)
    have hw := norm_row_pos (x j)
    have hc1 : coord 1 (⟨rescale b v, c⟩ : TangentBundle (𝓡 3) E3) = c' * side b := by
      refine (congrArg (fun v : E3 => v 1) hdir).trans ?_
      simp
    change bif (t.get j).2 then 0 < coord 1 (⟨rescale b v, c⟩ : TangentBundle (𝓡 3) E3) else
      coord 1 (⟨rescale b v, c⟩ : TangentBundle (𝓡 3) E3) < 0 at hend
    rw [hc1] at hend
    have hc' : c' = if xor b (!(t.get j).2) then |c'| else -|c'| := by
      generalize (t.get j).2 = τ at hend
      cases b <;> cases τ <;> simp [side] at hend ⊢
      · exact (abs_of_pos hend).symm
      · rw [abs_of_neg hend, neg_neg]
      · rw [abs_of_neg hend, neg_neg]
      · exact (abs_of_pos hend).symm
    have hc0 : c' ≠ 0 := by
      rintro rfl
      generalize (t.get j).2 = τ at hend
      cases τ <;> simp at hend
    refine ⟨j, s * ‖(!₂[x j, 1, 0] : E3)‖ / 2, by positivity, (rescale b).injective ?_, hcol,
      |c'| * ‖(!₂[x j, 1, 0] : E3)‖ / 2, by positivity, ?_⟩
    · show rescale b v = rescale b (_ • (place (x j) : E3))
      rw [rescale_place]
      refine hu'.trans ?_
      congr 1
      field_simp
    · rw [hdm]
      show dmap (φ b) (rescale b v) c =
        dmap (φ b) (rescale b v) (rescale b (_ • (place (x j) : E3)))
      rw [rescale_place]
      refine congrArg _ (hdir.trans ?_)
      congr 1
      refine hc'.trans ?_
      split_ifs <;> field_simp

theorem isStraightGluing : IsStraightGluing X Y e k (fun b => φ b ∘ rescale b)
    (fun j => ((t.get j).1, !(t.get j).2)) h.places where
  surjective := h.surjective
  isLocalDiffeomorph b v := IsLocalDiffeomorphAt.comp _ _
    ((rescale b).toDiffeomorph.isLocalDiffeomorph v) ((h.chart b).isLocalDiffeomorph _)
  eq_of_eq {b b' v v'} hv hv' hq := by
    obtain ⟨rfl, hvv⟩ := h.eq_of_eq (by rw [norm_rescale]; linarith)
      (by rw [norm_rescale]; linarith) hq
    exact ⟨rfl, (rescale b).injective hvv⟩
  isExteriorMap i := by
    rw [inBalls_half]
    exact h.isExteriorMap i
  cover := by
    simp only [inBalls_half]
    exact h.cover
  turn b v h1 h2 := by
    have hc : ∀ w : E3, 1 / 2 < ‖w‖ → ‖w‖ < 2 → rescale false w ∈ collarShell := fun w h1 h2 =>
      ⟨by rw [norm_rescale]; linarith, by rw [norm_rescale]; linarith⟩
    cases b
    · have := h.turn _ (hc v h1 h2)
      rw [sphereTurn_rescale_false] at this
      exact this
    · obtain ⟨h1', h2'⟩ := norm_inversion_mem h1 h2
      have := h.turn _ (hc _ h1' h2')
      rw [sphereTurn_rescale_false, inversion_inversion _ one_ne_zero] at this
      exact this.symm
  eq_or i q hq i' q' hq' he := by
    rw [inBalls_half] at hq hq'
    refine (h.eq_or i q hq i' q' hq' he).imp_right ?_
    rintro ⟨v, hv, hvq⟩
    obtain ⟨v, rfl⟩ := (rescale false).surjective v
    rw [sphereTurn_rescale_false] at hvq
    have h1 := hv.1
    have h2 := hv.2
    rw [norm_rescale] at h1 h2
    have h1 : 1 / 2 < ‖v‖ := by linarith
    have h2 : ‖v‖ < 2 := by linarith
    rcases hvq with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨false, v, h1, h2, e1, e2⟩
    · obtain ⟨h1', h2'⟩ := norm_inversion_mem h1 h2
      refine ⟨true, inversion 0 1 v, h1', h2', e2, ?_⟩
      rw [inversion_inversion _ one_ne_zero]
      exact e1
  coupon i c := by
    rw [inBalls_half]
    refine or_iff_not_imp_right.2 fun hc => ?_
    push Not at hc
    obtain ⟨q, hq, b, v, hv, hqv⟩ := hc
    have hv := mem_Iio.1 hv
    obtain rfl : i = k b := congrArg Sigma.fst hqv
    have hqv' : (Y (k b)).graph.coupon c q = φ b (rescale b v) := eq_of_heq (Sigma.mk.inj hqv).2
    have h4 : ‖rescale b v‖ < 4 := by
      rw [norm_rescale]
      linarith
    have h1 : ‖rescale b v‖ ≤ 1 := not_lt.1 fun h1 =>
      disjoint_left.1 (h.coupon b c) (mem_image_of_mem _ hq) ⟨_, ⟨h1, h4⟩, hqv'.symm⟩
    intro q' hq'
    obtain ⟨w, hw, hwq⟩ := (h.chart b).coupon_mem (h.coupon b) hq hq'
      ⟨_, mem_closedBall_zero_iff.2 h1, hqv'.symm⟩
    exact ⟨b, w, mem_closedBall_zero_iff.1 hw, congrArg (Sigma.mk (k b)) hwq.symm⟩
  star b v hv hm s hs := by
    have := (h.chart b).star (rescale b v)
      (mem_closedBall_zero_iff.2 (by rw [norm_rescale]; linarith)) hm s hs
    rwa [← map_smul] at this
  straight b d hd v hv hdv := h.straight_apply hd hv hdv
  plane j := by simp [places, place]
  covered b j l h1 h2 := h.covered b j h1 h2

end IsRowGluing

end Links5.SphereSum
