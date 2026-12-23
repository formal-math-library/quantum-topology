import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceTorsion
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.SectorHandle
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# A face along a solid torus between two crossings of a wall

Over an interval of the core of a solid torus that runs from a wall back to it, read in a chart
whose meridian discs turn at a constant rate, an open face with a product neighbourhood runs along
finitely many rays, and beside the wall it joins the end of each ray to the beginning of another
one. Straightened, this is a Scharlemann face.

## Main definitions

* `Canon.PropertyR.twistedChart`
* `Canon.PropertyR.HandleCycle`

## Main results

* `Canon.PropertyR.HandleCycle.nonempty_scharlemannFace`
-/

noncomputable section

open Set Metric Topology Filter Function

namespace Canon.PropertyR

variable {X : Type*} [TopologicalSpace X]

/-- A solid torus read in an angle along the core and a meridian disc which turns with it at the
rate `k`. -/
def twistedChart (σ : Circle × ℂ → X) (k : ℝ) (v : ℝ × ℂ) : X :=
  σ (Circle.exp v.1, v.2 * Circle.exp (k * v.1))

/-- The point of the circle under a point of the plane varies continuously off the origin. -/
theorem continuousAt_expArg {θ : ℝ} {g : ℂ} (hg : g ≠ 0) :
    ContinuousAt (fun v : ℝ × ℂ => Circle.exp v.2.arg) (θ, g) := by
  have hg' : ContinuousAt (fun v : ℝ × ℂ => v.2) (θ, g) := continuousAt_snd
  have hu : ContinuousAt (fun v : ℝ × ℂ => (v.2 / ‖v.2‖ : ℂ)) (θ, g) :=
    hg'.div (Complex.continuous_ofReal.continuousAt.comp hg'.norm) (mod_cast by simpa using hg)
  refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
  refine hu.congr ((hg'.eventually (isOpen_ne.mem_nhds hg)).mono fun v hv => ?_)
  show _ = ((Circle.exp v.2.arg : Circle) : ℂ)
  rw [Circle.coe_exp, div_eq_iff (mod_cast norm_ne_zero_iff.2 hv), mul_comm,
    Complex.norm_mul_exp_arg_mul_I]

/-- The angle between two points of the plane is that between their points of the circle. -/
theorem arg_div_exp_arg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((Circle.exp a.arg : ℂ) / (Circle.exp b.arg : ℂ)).arg = (a / b).arg := by
  have hval : ∀ {u : ℂ}, u ≠ 0 →
      ((Circle.exp u.arg : Circle) : ℂ) = ((‖u‖⁻¹ : ℝ) : ℂ) * u := fun {u} hu => by
    calc ((Circle.exp u.arg : Circle) : ℂ)
        = ((‖u‖⁻¹ : ℝ) : ℂ) * ((‖u‖ : ℂ) * Complex.exp (u.arg * Complex.I)) := by
          rw [Circle.coe_exp, ← mul_assoc, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (norm_ne_zero_iff.2 hu), Complex.ofReal_one, one_mul]
      _ = _ := by rw [Complex.norm_mul_exp_arg_mul_I]
  rw [hval ha, hval hb, mul_div_mul_comm, ← Complex.ofReal_div,
    Complex.arg_real_mul _ (div_pos (inv_pos.2 (norm_pos_iff.2 ha))
      (inv_pos.2 (norm_pos_iff.2 hb)))]

/-- A face running along the rays `corners` of a twisted chart over an interval whose ends are on
a wall, and returning beside the wall from each ray to another one. -/
structure HandleCycle (σ : Circle × ℂ → X) (k lo hi : ℝ) (corners : Finset Circle) (Y : Type*)
    [TopologicalSpace Y] where
  isOpenEmbedding_tube : IsOpenEmbedding σ
  lo_lt_hi : lo < hi
  hi_lt : hi < lo + 2 * Real.pi
  one_lt_card : 1 < corners.card
  /-- The wall, with its product neighbourhood. -/
  wall : Y × ℝ → X
  isOpenEmbedding_wall : IsOpenEmbedding wall
  isClosed_wall : IsClosed (wall '' (univ ×ˢ {0}))
  lo_mem : ∀ w : ℂ, ‖w‖ ≤ 1 → σ (Circle.exp lo, w) ∈ wall '' (univ ×ˢ {0})
  hi_mem : ∀ w : ℂ, ‖w‖ ≤ 1 → σ (Circle.exp hi, w) ∈ wall '' (univ ×ˢ {0})
  gap : ∀ θ ∈ Ioo lo hi, ∀ w : ℂ, ‖w‖ ≤ 1 → σ (Circle.exp θ, w) ∉ wall '' (univ ×ˢ {0})
  /-- The product neighbourhood of the face, which is its level zero. -/
  face : ℂ × ℝ → X
  isOpenEmbedding_face : IsOpenEmbedding face
  disjoint_core : Disjoint (range face) (coreCircle σ)
  face_gap : ∀ x u w, ‖w‖ < 1 → face (x, 0) = σ (u, w) → ∃ θ ∈ Ioo lo hi, Circle.exp θ = u
  face_ray : ∀ x θ g, θ ∈ Ioo lo hi → ‖g‖ < 1 → face (x, 0) = twistedChart σ k (θ, g) →
    Circle.exp g.arg ∈ corners
  ray_face : ∀ c ∈ corners, ∀ θ ∈ Ioo lo hi, ∀ r ∈ Ioo (0 : ℝ) 1,
    twistedChart σ k (θ, (r : ℂ) * (c : ℂ)) ∈ face '' (univ ×ˢ {0})
  face_side : ∀ x θ g, θ ∈ Ioo lo hi → ‖g‖ < 1 → face (x, 0) = twistedChart σ k (θ, g) →
    ∀ᶠ v in 𝓝 (θ, g), ∀ q, face q = twistedChart σ k v → (0 ≤ q.2 ↔ 0 ≤ (v.2 / g).arg)
  closure_face : closure (face '' (univ ×ˢ {0})) ⊆
    face '' (univ ×ˢ {0}) ∪ coreCircle σ ∪ wall '' (univ ×ˢ {0})
  /-- The ray on which the face goes on after the edge at the end of a ray. -/
  next : Circle → Circle
  next_mem : ∀ c ∈ corners, next c ∈ corners
  next_ne : ∀ c ∈ corners, next c ≠ c
  edge : ∀ c ∈ corners, ∀ ε > 0, ∃ θ ∈ Ioo (hi - ε) hi, ∃ θ' ∈ Ioo lo (lo + ε),
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ r' ∈ Ioo (0 : ℝ) 1,
      JoinedIn (face '' (univ ×ˢ {0}) ∩ wall '' (univ ×ˢ {0}ᶜ))
        (twistedChart σ k (θ, (r : ℂ) * (c : ℂ)))
        (twistedChart σ k (θ', (r' : ℂ) * (next c : ℂ)))

namespace HandleCycle

variable {σ : Circle × ℂ → X} {k lo hi : ℝ} {corners : Finset Circle} {Y : Type*}
  [TopologicalSpace Y]

/-- A piece of the solid torus over an interval of angles. -/
private def piece (σ : Circle × ℂ → X) (k : ℝ) (J : Set ℝ) : Set X :=
  twistedChart σ k '' J ×ˢ closedBall (0 : ℂ) 1

/-- The chart keeps the radius. -/
private lemma norm_twist (k : ℝ) (v : ℝ × ℂ) : ‖v.2 * (Circle.exp (k * v.1) : ℂ)‖ = ‖v.2‖ := by
  rw [norm_mul, Circle.norm_coe, mul_one]

variable (H : HandleCycle σ k lo hi corners Y)

include H in
/-- The chart is continuous. -/
private lemma continuous_chart : Continuous (twistedChart σ k) :=
  H.isOpenEmbedding_tube.continuous.comp
    ((Circle.exp.continuous.comp continuous_fst).prodMk (continuous_snd.mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_fst)))))

include H in
/-- A piece over an interval is connected. -/
private lemma isPreconnected_piece (a b : ℝ) : IsPreconnected (piece σ k (Ioo a b)) :=
  ((convex_Ioo a b).prod (convex_closedBall _ _)).isPreconnected.image _
    H.continuous_chart.continuousOn

/-- Beside an end of the interval the solid torus lies in the neighbourhood of the wall. -/
private lemma exists_beside_end {a : ℝ}
    (ha : ∀ w : ℂ, ‖w‖ ≤ 1 → σ (Circle.exp a, w) ∈ H.wall '' (univ ×ˢ {0})) :
    ∃ ε > 0, ∀ θ ∈ Ioo (a - ε) (a + ε), ∀ g ∈ closedBall (0 : ℂ) 1,
      twistedChart σ k (θ, g) ∈ range H.wall := by
  obtain ⟨u, v, hu, -, hau, hv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_closedBall (0 : ℂ) 1)
    (H.isOpenEmbedding_wall.isOpen_range.preimage H.continuous_chart) (by
      rintro ⟨θ, g⟩ ⟨rfl : θ = a, hg⟩
      obtain ⟨q, -, hq⟩ := ha _ ((norm_twist k (θ, g)).trans_le (mem_closedBall_zero_iff.1 hg))
      exact ⟨q, hq⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu a (hau rfl)
  refine ⟨ε, hε, fun θ hθ w hw => huv (mk_mem_prod (hball ?_) (hv hw))⟩
  rw [mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- A piece just inside the interval misses the wall. -/
private lemma piece_subset {a b : ℝ} (hsub : Ioo a b ⊆ Ioo lo hi)
    (hε : ∀ θ ∈ Ioo a b, ∀ g ∈ closedBall (0 : ℂ) 1, twistedChart σ k (θ, g) ∈ range H.wall) :
    piece σ k (Ioo a b) ⊆ H.wall '' (univ ×ˢ {0}ᶜ) := by
  rintro _ ⟨⟨θ, g⟩, ⟨hθ, hg⟩, rfl⟩
  obtain ⟨⟨y, t⟩, hy⟩ := hε θ hθ g hg
  refine ⟨(y, t), ⟨mem_univ _, fun ht : t = 0 => ?_⟩, hy⟩
  subst ht
  exact H.gap θ (hsub hθ) _ ((norm_twist k (θ, g)).trans_le (mem_closedBall_zero_iff.1 hg))
    ⟨(y, 0), ⟨mem_univ _, rfl⟩, hy⟩

/-- A connected set near the wall and off it lies on one side. -/
private lemma subset_side {F : Set X} (hF : IsPreconnected F)
    (h : F ⊆ H.wall '' (univ ×ˢ {0}ᶜ)) :
    F ⊆ H.wall '' (univ ×ˢ Ioi 0) ∨ F ⊆ H.wall '' (univ ×ˢ Iio 0) := by
  refine hF.subset_or_subset
    (H.isOpenEmbedding_wall.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
    (H.isOpenEmbedding_wall.isOpenMap _ (isOpen_univ.prod isOpen_Iio))
    ((disjoint_image_iff H.isOpenEmbedding_wall.injective).2 ?_) (h.trans ?_)
  · exact disjoint_prod.2 (Or.inr (disjoint_left.2 fun t ht ht' => lt_asymm (α := ℝ) ht ht'))
  · rw [← image_union]
    exact image_mono fun q hq => (lt_or_gt_of_ne hq.2).elim (fun h => Or.inr ⟨hq.1, h⟩)
      fun h => Or.inl ⟨hq.1, h⟩

/-- A point of the open interval of angles is the only such angle of its point of the circle. -/
private lemma eq_of_exp_eq {θ θ' : ℝ} (hw : hi < lo + 2 * Real.pi) (h : θ ∈ Ioo lo hi)
    (h' : θ' ∈ Icc lo (lo + 2 * Real.pi)) (he : Circle.exp θ = Circle.exp θ') : θ' = θ := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
  have h1 : (m : ℝ) < 1 := by nlinarith [h.1, h.2, h'.1, h'.2, Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [h.1, h.2, h'.1, h'.2, Real.pi_pos]
  have : m < 1 := by exact_mod_cast h1
  have : -1 < m := by exact_mod_cast h2
  obtain rfl : m = 0 := by omega
  simpa using hm.symm

/-- An increasing reparametrisation of the interval by the line, near the ends outside `[0, 1]`. -/
private lemma exists_axis (hlh : lo < hi) (hw : hi < lo + 2 * Real.pi) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ → ℝ, Continuous α ∧ (∀ t, α t ∈ Ioo lo hi) ∧ Ioo lo hi ⊆ range α ∧
      (∀ t < 0, α t < lo + ε) ∧ (∀ t, 1 < t → hi - ε < α t) ∧
        IsOpenEmbedding fun t => Circle.exp (α t) := by
  have hw0 : 0 < hi - lo := sub_pos.2 hlh
  obtain ⟨M, hM0, hM⟩ : ∃ M > 0, (hi - lo) * Real.sigmoid (-M) < ε := by
    have h : Tendsto (fun M => (hi - lo) * Real.sigmoid (-M)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_sigmoid_atBot.comp tendsto_neg_atTop_atBot).const_mul (hi - lo))
    exact ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hε))).exists
  let α : ℝ → ℝ := fun t => lo + (hi - lo) * Real.sigmoid (M * (2 * t - 1))
  have hαmem : ∀ t, α t ∈ Ioo lo hi := fun t => by
    obtain ⟨h₁, h₂⟩ : Real.sigmoid (M * (2 * t - 1)) ∈ Ioo (0 : ℝ) 1 :=
      Real.range_sigmoid ▸ mem_range_self _
    exact ⟨lt_add_of_pos_right _ (mul_pos hw0 h₁), by
      have := mul_lt_of_lt_one_right hw0 h₂
      simp only [α]; linarith⟩
  have hαmono : StrictMono α := fun s t hst =>
    add_lt_add_right (mul_lt_mul_of_pos_left (Real.sigmoid_strictMono
      (mul_lt_mul_of_pos_left (by linarith) hM0)) hw0) _
  have hαc : Continuous α := by
    simp only [α, Real.sigmoid_def]; fun_prop (disch := intro x; positivity)
  have hαr : Ioo lo hi ⊆ range α := fun y hy => by
    obtain ⟨x, hx⟩ : (y - lo) / (hi - lo) ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨div_pos (by linarith [hy.1]) hw0, (div_lt_one hw0).2 (by linarith [hy.2])⟩
    refine ⟨(x / M + 1) / 2, ?_⟩
    simp only [α]
    rw [show M * (2 * ((x / M + 1) / 2) - 1) = x by field_simp; ring, hx]
    field_simp
    ring
  refine ⟨α, hαc, hαmem, hαr, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have : Real.sigmoid (M * (2 * t - 1)) ≤ Real.sigmoid (-M) :=
      Real.sigmoid_monotone (by nlinarith)
    have := mul_le_mul_of_nonneg_left this hw0.le
    simp only [α]; linarith
  · have : 1 - Real.sigmoid (-M) ≤ Real.sigmoid (M * (2 * t - 1)) := by
      rw [Real.sigmoid_neg, sub_sub_cancel]
      exact Real.sigmoid_monotone (by nlinarith)
    have := mul_le_mul_of_nonneg_left this hw0.le
    simp only [α]; linarith
  · refine .of_continuous_injective_isOpenMap (Circle.exp.continuous.comp hαc) (fun s t h => ?_)
      (fun V hV => ?_)
    · exact hαmono.injective (eq_of_exp_eq hw (hαmem t)
        ⟨(hαmem s).1.le, by linarith [(hαmem s).2]⟩ h.symm)
    · have hrange : range α = Ioo lo hi := subset_antisymm (range_subset_iff.2 hαmem) hαr
      have hop : IsOpen (α '' V) :=
        (⟨hαmono.isEmbedding_of_ordConnected (hrange ▸ ordConnected_Ioo),
          hrange ▸ isOpen_Ioo⟩ : IsOpenEmbedding α).isOpenMap _ hV
      rw [← image_image Circle.exp α]
      exact isLocalHomeomorph_circleExp.isOpenMap _ hop

/-- The face off the core is met only off the centres of the meridian discs. -/
private lemma ne_zero_of_eq {q : ℂ × ℝ} {v : ℝ × ℂ} (h : H.face q = twistedChart σ k v) :
    v.2 ≠ 0 := fun h0 => disjoint_left.1 H.disjoint_core ⟨q, rfl⟩
  ⟨Circle.exp v.1, by rw [h, twistedChart, h0, zero_mul]⟩

/-- **A handle cycle is a Scharlemann face.** -/
theorem nonempty_scharlemannFace [T2Space X] (H : HandleCycle σ k lo hi corners Y) :
    Nonempty (ScharlemannFace corners.card Y X) := by
  classical
  have hσ := H.isOpenEmbedding_tube
  -- the wall beside the ends
  obtain ⟨ε₁, hε₁, h₁⟩ := H.exists_beside_end H.lo_mem
  obtain ⟨ε₂, hε₂, h₂⟩ := H.exists_beside_end H.hi_mem
  set ε := min (min ε₁ ε₂) (hi - lo) with hεdef
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (sub_pos.2 H.lo_lt_hi)
  have hεw : ε ≤ hi - lo := min_le_right _ _
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  set A := piece σ k (Ioo lo (lo + ε))
  set B := piece σ k (Ioo (hi - ε) hi)
  have hA : A ⊆ H.wall '' (univ ×ˢ {0}ᶜ) := H.piece_subset
    (Ioo_subset_Ioo le_rfl (by linarith)) fun θ hθ =>
      h₁ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hB : B ⊆ H.wall '' (univ ×ˢ {0}ᶜ) := H.piece_subset
    (Ioo_subset_Ioo (by linarith) le_rfl) fun θ hθ =>
      h₂ θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hball : ∀ {r : ℝ} (c : Circle), r ∈ Ioo (0 : ℝ) 1 →
      (r : ℂ) * (c : ℂ) ∈ closedBall (0 : ℂ) 1 := fun {r} c hr => by
    simpa [abs_of_pos hr.1, Circle.norm_coe] using hr.2.le
  -- the side of the handle
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.1 (one_pos.trans H.one_lt_card)
  obtain ⟨side, hside, hAB, hsgn⟩ : ∃ side : ℝ ≃ₜ ℝ, side 0 = 0 ∧
      (A ∪ B ⊆ (fun q => H.wall (q.1, side q.2)) '' (univ ×ˢ Ioi 0)) ∧
      ∀ t, side t ≠ 0 ↔ t ≠ 0 := by
    obtain ⟨θ, hθ, θ', hθ', r, hr, r', hr', γ, hγ⟩ := H.edge z₀ hz₀ ε hε
    have hmA : twistedChart σ k (θ', (r' : ℂ) * (H.next z₀ : ℂ)) ∈ A :=
      mem_image_of_mem _ (mk_mem_prod hθ' (hball _ hr'))
    have hmB : twistedChart σ k (θ, (r : ℂ) * (z₀ : ℂ)) ∈ B :=
      mem_image_of_mem _ (mk_mem_prod hθ (hball _ hr))
    have hC : IsPreconnected (A ∪ range γ ∪ B) :=
      (((H.isPreconnected_piece _ _).union (t := range γ) _ hmA ⟨1, γ.target⟩
        (isPreconnected_range γ.continuous)).union _
        (Or.inr ⟨0, γ.source⟩) hmB (H.isPreconnected_piece _ _))
    have hsub : A ∪ B ⊆ A ∪ range γ ∪ B :=
      union_subset (subset_union_left.trans subset_union_left) subset_union_right
    rcases H.subset_side hC (union_subset (union_subset hA
      (range_subset_iff.2 fun t => (hγ t).2)) hB) with h | h
    · exact ⟨Homeomorph.refl ℝ, rfl, hsub.trans h, fun t => Iff.rfl⟩
    · refine ⟨Homeomorph.neg ℝ, neg_zero, fun x hx => ?_, fun t => neg_ne_zero⟩
      obtain ⟨⟨y, t⟩, ⟨-, ht : t < 0⟩, e⟩ := h (hsub hx)
      exact ⟨(y, -t), ⟨mem_univ _, show 0 < -t by linarith⟩, by simpa using e⟩
  set wall : Y × ℝ → X := fun q => H.wall (q.1, side q.2)
  have hwall : IsOpenEmbedding wall := H.isOpenEmbedding_wall.comp
    (IsOpenEmbedding.id.prodMap side.isOpenEmbedding)
  have hwall0 : wall '' (univ ×ˢ {0}) = H.wall '' (univ ×ˢ {0}) :=
    image_congr fun q hq => by
      obtain ⟨x, t⟩ := q
      obtain rfl : t = 0 := hq.2
      show H.wall (x, side 0) = _
      rw [hside]
  obtain ⟨α, hαc, hαmem, hαr, hαlo, hαhi, haxis⟩ := exists_axis H.lo_lt_hi H.hi_lt hε
  -- the rays
  obtain ⟨p, hp⟩ : ∃ p, corners.card = p := ⟨_, rfl⟩
  have : NeZero p := ⟨by have := H.one_lt_card; omega⟩
  rw [hp]
  obtain ⟨g, e, hg, hgr, hg0, he, her, hge, hgiff, hgside⟩ := exists_sectorChart corners hp
  have hgn : ∀ w, ‖g w‖ < 1 := fun w => mem_ball_zero_iff.1 (hgr ▸ mem_range_self w)
  have hecorner : ∀ j, e j ∈ corners := fun j => by
    have : e j ∈ range e := mem_range_self j
    rwa [her] at this
  have hnext : ∀ j, ∃ i, e i = H.next (e j) := fun j => by
    have := H.next_mem _ (hecorner j)
    rw [← Finset.mem_coe, ← her] at this
    exact this
  choose next hnext using hnext
  set handle : ℝ × ℂ → X := fun v => twistedChart σ k (α v.1, g v.2)
  have hhandle : IsOpenEmbedding handle := by
    let turn : ℝ × ℂ ≃ₜ ℝ × ℂ :=
      { toFun := fun v => (v.1, v.2 * (Circle.exp (k * α v.1) : ℂ))
        invFun := fun v => (v.1, v.2 * (Circle.exp (-(k * α v.1)) : ℂ))
        left_inv := fun v => Prod.ext rfl (by simp [mul_assoc, Circle.exp_neg])
        right_inv := fun v => Prod.ext rfl (by simp [mul_assoc, Circle.exp_neg])
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact hσ.comp ((haxis.prodMap IsOpenEmbedding.id).comp
      (turn.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap hg)))
  have hgne : ∀ w, g w ≠ 0 → w ≠ 0 := fun w h h' => h (h' ▸ hg0)
  -- the rays lie in the face
  have hray : ∀ t w, w ≠ 0 → (w ^ p).im = 0 → 0 < (w ^ p).re → handle (t, w) ∈
      H.face '' (univ ×ˢ {0}) := fun t w hw him hre => by
    have hne : g w ≠ 0 := fun h => hw (hg.injective (h.trans hg0.symm))
    have := H.ray_face _ ((hgiff w hw).2 ⟨him, hre⟩) (α t) (hαmem t) ‖g w‖
      ⟨norm_pos_iff.2 hne, hgn w⟩
    rwa [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at this
  refine ⟨{ wall := wall
            handle := handle
            face := H.face
            isOpenEmbedding_wall := hwall
            isOpenEmbedding_handle := hhandle
            isOpenEmbedding_face := H.isOpenEmbedding_face
            isClosed_wall := hwall0 ▸ H.isClosed_wall
            disjoint_handle := ?_
            handle_end := ?_
            face_iff := ?_
            face_side := ?_
            closure_cut := ?_
            arc_mem := ?_
            next := next
            next_ne := ?_
            edge := ?_ }⟩
  · rw [hwall0]
    refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩
    exact H.gap _ (hαmem v.1) _ ((norm_twist k (α v.1, g v.2)).trans_le (hgn _).le)
  · intro t w ht
    refine hAB ?_
    rcases ht with ht | ht
    · exact Or.inl (mem_image_of_mem _ (mk_mem_prod ⟨(hαmem t).1, hαlo t ht⟩
        (mem_closedBall_zero_iff.2 (hgn w).le)))
    · exact Or.inr (mem_image_of_mem _ (mk_mem_prod ⟨hαhi t ht, (hαmem t).2⟩
        (mem_closedBall_zero_iff.2 (hgn w).le)))
  · intro q v h
    have hne : g v.2 ≠ 0 := H.ne_zero_of_eq h
    refine ⟨hgne _ hne, fun hq => ?_, fun hv => ?_⟩
    · obtain ⟨x, t⟩ := q
      obtain rfl : t = 0 := hq
      exact (hgiff _ (hgne _ hne)).1 (H.face_ray x _ _ (hαmem v.1) (hgn _) h)
    · obtain ⟨⟨x, t⟩, ⟨-, rfl : t = 0⟩, hx⟩ := hray v.1 v.2 (hgne _ hne) hv.1 hv.2
      exact congrArg Prod.snd (H.isOpenEmbedding_face.injective (h.trans hx.symm))
  · intro q v h hq
    obtain ⟨x, t⟩ := q
    obtain rfl : t = 0 := hq
    have hne : g v.2 ≠ 0 := H.ne_zero_of_eq h
    have hz := H.face_ray x _ _ (hαmem v.1) (hgn _) h
    have hlim : Tendsto (fun v' : ℝ × ℂ => (α v'.1, g v'.2)) (𝓝 v) (𝓝 (α v.1, g v.2)) :=
      ((hαc.comp continuous_fst).prodMk (hg.continuous.comp continuous_snd)).continuousAt
    filter_upwards [hlim.eventually (H.face_side x _ _ (hαmem v.1) (hgn _) h),
      continuous_snd.continuousAt.eventually (hgside v.2 (hgne _ hne) hz)] with v' hv' hs' q' hq'
    rw [hv' _ hq', hs']
  · intro x hx
    by_cases hcore : x ∈ coreCircle σ
    · obtain ⟨u, rfl⟩ := hcore
      obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ico lo (lo + 2 * Real.pi), Circle.exp θ = u :=
        ⟨toIcoMod Real.two_pi_pos lo (u : ℂ).arg, toIcoMod_mem_Ico _ _ _, by
          rw [toIcoMod, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one,
            Circle.exp_arg]⟩
      rcases hθ.1.eq_or_lt with h | h
      · exact Or.inr (hwall0 ▸ h ▸ H.lo_mem 0 (by simp))
      rcases lt_trichotomy θ hi with h' | h' | h'
      · obtain ⟨t, ht⟩ := hαr ⟨h, h'⟩
        refine Or.inl (Or.inr ⟨(t, 0), ?_⟩)
        show twistedChart σ k (α t, g 0) = _
        rw [ht, hg0, twistedChart, zero_mul]
      · exact Or.inr (hwall0 ▸ h' ▸ H.hi_mem 0 (by simp))
      -- beyond the interval the cut stays away
      exfalso
      have hnhds : σ '' ((Circle.exp '' Ioo hi (lo + 2 * Real.pi)) ×ˢ ball (0 : ℂ) 1) ∈
            𝓝 (σ (Circle.exp θ, 0)) :=
        (hσ.isOpenMap _ ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).prod
          isOpen_ball)).mem_nhds
            ⟨(_, 0), mk_mem_prod (mem_image_of_mem _ ⟨h', hθ.2⟩) (mem_ball_self one_pos), rfl⟩
      obtain ⟨y, ⟨⟨u, w⟩, ⟨⟨φ, hφ, hφu : Circle.exp φ = u⟩, hw : w ∈ ball (0 : ℂ) 1⟩, rfl⟩, hy⟩ :=
        mem_closure_iff_nhds.1 hx _ hnhds
      obtain ⟨ψ, hψ, hψu⟩ : ∃ ψ ∈ Ioo lo hi, Circle.exp ψ = u := by
        rcases hy with ⟨⟨a, t⟩, ⟨-, rfl : t = 0⟩, ha⟩ | ⟨v, -, hv⟩
        · exact H.face_gap a u w (mem_ball_zero_iff.1 hw) ha
        · exact ⟨α v.1, hαmem _, congrArg Prod.fst (hσ.injective hv)⟩
      have := eq_of_exp_eq H.hi_lt hψ ⟨by linarith [hψ.1, hψ.2, hφ.1], hφ.2.le⟩
        (hψu.trans hφu.symm)
      linarith [hψ.2, hφ.1]
    · have hx' : x ∈ closure (H.face '' (univ ×ˢ {0})) := by
        have hc : IsClosed (coreCircle σ) := (isCompact_range
          (hσ.continuous.comp (Continuous.prodMk_left (0 : ℂ)))).isClosed
        refine mem_closure_iff_nhds.2 fun V hV => ?_
        obtain ⟨y, ⟨hyV, hyc⟩, hy⟩ := mem_closure_iff_nhds.1 hx _
          (inter_mem hV (hc.isOpen_compl.mem_nhds hcore))
        rcases hy with hy | ⟨v, ⟨-, him, hre⟩, hv⟩
        · exact ⟨y, hyV, hy⟩
        have hv0 : v.2 ≠ 0 := fun h0 => hyc ⟨_, by
          rw [← hv]; show _ = twistedChart σ k (_, g v.2); rw [h0, hg0, twistedChart, zero_mul]⟩
        exact ⟨y, hyV, hv ▸ hray v.1 v.2 hv0 him (lt_of_le_of_ne hre fun h =>
          pow_ne_zero p hv0 (Complex.ext h.symm him))⟩
      rcases H.closure_face hx' with (h | h) | h
      · exact Or.inl (Or.inl (image_subset_range _ _ h))
      · exact absurd h hcore
      · exact Or.inr (hwall0.symm ▸ h)
  · intro j t ht
    obtain ⟨q, -, hq⟩ := hray t (rayRoot p j) (Complex.exp_ne_zero _)
      (by simp [rayRoot_pow_eq_one]) (by simp [rayRoot_pow_eq_one])
    exact ⟨q, hq⟩
  · exact fun j h => H.next_ne _ (hecorner j) (by rw [← hnext j, h])
  · intro j
    -- points of one ray near one end are joined
    have hjoin : ∀ (z : Circle), z ∈ corners → ∀ a b : ℝ,
        Ioo a b ⊆ Ioo lo hi → piece σ k (Ioo a b) ⊆ A ∪ B →
        ∀ θ ∈ Ioo a b, ∀ θ' ∈ Ioo a b, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ r' ∈ Ioo (0 : ℝ) 1,
          JoinedIn (range H.face ∩ wall '' (univ ×ˢ Ioi 0))
            (twistedChart σ k (θ, (r : ℂ) * z)) (twistedChart σ k (θ', (r' : ℂ) * z)) := by
      intro z hz a b hsub hAB' θ hθ θ' hθ' r hr r' hr'
      have hc : Continuous fun q : ℝ × ℝ => twistedChart σ k (q.1, (q.2 : ℂ) * z) :=
        H.continuous_chart.comp (by fun_prop)
      refine ((((convex_Ioo a b).prod (convex_Ioo (0 : ℝ) 1)).isPathConnected
        ⟨(θ, r), mk_mem_prod hθ hr⟩).image hc).joinedIn _
          ⟨(θ, r), mk_mem_prod hθ hr, rfl⟩ _ ⟨(θ', r'), mk_mem_prod hθ' hr', rfl⟩ |>.mono ?_
      rintro _ ⟨⟨φ, s⟩, ⟨hφ, hs⟩, rfl⟩
      exact ⟨image_subset_range _ _ (H.ray_face z hz φ (hsub hφ) s hs),
        hAB (hAB' (mem_image_of_mem _ (mk_mem_prod hφ (hball _ hs))))⟩
    have hpos : ∀ i, 0 < ‖g (rayRoot p i)‖ := fun i =>
      norm_pos_iff.2 fun h => Complex.exp_ne_zero _ (hg.injective (h.trans hg0.symm))
    have hroot : ∀ t i, handle (t, rayRoot p i) =
        twistedChart σ k (α t, (‖g (rayRoot p i)‖ : ℂ) * (e i : ℂ)) := fun t i =>
      congrArg (fun w => twistedChart σ k (α t, w)) (hge i)
    obtain ⟨θ, hθ, θ', hθ', r, hr, r', hr', γ, hγ⟩ := H.edge (e j) (hecorner j) ε hε
    rw [hroot, hroot, hnext j]
    refine (hjoin _ (hecorner j) _ _ (Ioo_subset_Ioo (by linarith) le_rfl) subset_union_right
      _ ⟨hαhi 2 (by norm_num), (hαmem 2).2⟩ θ hθ _ ⟨hpos j, hgn _⟩ r hr).trans (JoinedIn.trans
        ⟨γ, fun t => ⟨image_subset_range _ _ (hγ t).1, ?_⟩⟩ (hjoin _ (H.next_mem _ (hecorner j))
          _ _ (Ioo_subset_Ioo le_rfl (by linarith)) subset_union_left θ' hθ' _
          ⟨(hαmem (-1)).1, hαlo (-1) (by norm_num)⟩ r' hr' _
          ⟨hpos (next j), hgn _⟩))
    -- the path starts on the positive side and stays off the wall
    have hcl : range γ ⊆ H.wall '' (univ ×ˢ {0}ᶜ) := range_subset_iff.2 fun t => (hγ t).2
    have h0 : γ 0 ∈ wall '' (univ ×ˢ Ioi 0) := by
      rw [γ.source]
      exact hAB (Or.inr (mem_image_of_mem _ (mk_mem_prod hθ (hball _ hr))))
    have hsub : range γ ⊆ wall '' (univ ×ˢ Ioi 0) ∪ wall '' (univ ×ˢ Iio 0) := fun x hx => by
      obtain ⟨⟨y, s⟩, ⟨-, hs : s ≠ 0⟩, rfl⟩ := hcl hx
      have hs' : side.symm s ≠ 0 := (hsgn _).1 (by rwa [side.apply_symm_apply])
      rcases lt_or_gt_of_ne hs' with h | h
      · exact Or.inr ⟨(y, side.symm s), ⟨mem_univ _, h⟩, by simp [wall]⟩
      · exact Or.inl ⟨(y, side.symm s), ⟨mem_univ _, h⟩, by simp [wall]⟩
    have hd : Disjoint (wall '' (univ ×ˢ Ioi 0)) (wall '' (univ ×ˢ Iio 0)) :=
      (disjoint_image_iff hwall.injective).2 (disjoint_prod.2
        (Or.inr (disjoint_left.2 fun s hs hs' => lt_asymm (α := ℝ) hs hs')))
    exact (isPreconnected_range γ.continuous).subset_left_of_subset_union
      (hwall.isOpenMap _ (isOpen_univ.prod isOpen_Ioi))
      (hwall.isOpenMap _ (isOpen_univ.prod isOpen_Iio)) hd hsub ⟨γ 0, mem_range_self 0, h0⟩
      (mem_range_self t)

end HandleCycle

end Canon.PropertyR
