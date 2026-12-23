/-
Descending arcs in the complement of finitely many disjoint upward squares in the cube, for the
existence of tails of the coupons of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Descent
import Canon.Lemmas.RibbonGraph.TailExists.SheetTube

/-!
# Descending off finitely many upward squares

Points of space are triples `(x, y, t)` with the height `t` last. Let `κ j`, for `j` in a finite
type, be smooth maps of the plane into space whose restrictions to the unit square are immersed,
have a height that grows along the second coordinate, have pairwise disjoint injective images, and
lie in the open cube above a level `z₀ > 0` (`RibbonGraphB.TailExists.IsSquares`).

* `RibbonGraphB.TailExists.IsSquares.exists_tubeBox`: near every square its tube meets the
  squares only in the square itself.
* `RibbonGraphB.TailExists.IsSquares.exists_descends`: from every point of the open cube that
  lies on no square and not below the level `z₀`, a smooth arc descends to the level `z₀` inside
  the cube without meeting a square.

The arc falls vertically until it is about to meet a square; there it follows the square down, at
a small horizontal distance from it, until it has passed the lower side of the square, and falls
again (`exists_descends_bounce`). Every such bounce loses a definite amount of height
(`exists_drop`), so finitely many bounces suffice.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.TailExists

variable {κ : ℝ × ℝ → ℝ × ℝ × ℝ}

theorem mem_tubeBox_of_mem_unitSquare {a : ℝ} (ha : 0 ≤ a) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((q, 0) : (ℝ × ℝ) × ℝ) ∈ tubeBox a :=
  ⟨⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩,
    ⟨by linarith, ha⟩⟩

/-- The height of the surface grows along the columns of a box on which its derivative along
the second coordinate is positive. -/
theorem strictMonoOn_colHeight_of_tubeBox (hκ : ContDiff ℝ ∞ κ) {a : ℝ} (ha : 0 ≤ a)
    (hup : ∀ x ∈ tubeBox a, 0 < (fderiv ℝ κ x.1 (0, 1)).2.2) {u : ℝ}
    (hu : u ∈ Icc (-a) (1 + a)) : StrictMonoOn (colHeight κ u) (Icc (-a) (1 + a)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_colHeight hκ).continuous.continuousOn
    fun t ht => ?_
  rw [deriv_colHeight (hκ.differentiable (by simp) _)]
  exact hup ((u, t), 0) ⟨⟨hu, interior_subset ht⟩, ⟨by linarith, ha⟩⟩

/-- **The bounce.** Let the tube of the surface `κ` meet the closed set `K` only at points of
the surface, on a box on which the height of the surface grows along the second coordinate. From
every point of the tube over the smaller box that is off `K`, an arc descends off `K` to a point
of the tube past the lower side of the square. -/
theorem exists_descends_bounce {K : Set (ℝ × ℝ × ℝ)} (hK : IsClosed K) (hκ : ContDiff ℝ ∞ κ)
    {a : ℝ} (ha : 0 < a) (hoff : ∀ x ∈ tubeBox a, sheetTube κ x ∈ K → x.2 = 0)
    (hup : ∀ x ∈ tubeBox a, 0 < (fderiv ℝ κ x.1 (0, 1)).2.2) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ tubeBox (a / 2)) (hxK : sheetTube κ x ∉ K) :
    ∃ σ, ((x.1.1, -a), σ) ∈ tubeBox a ∧
      Descends K (sheetTube κ x) (sheetTube κ ((x.1.1, -a), σ)) := by
  obtain ⟨⟨u, v⟩, σ'⟩ := x
  obtain ⟨⟨hu, hv⟩, hσ'⟩ := hx
  have hu' : u ∈ Icc (-a) (1 + a) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmono := strictMonoOn_colHeight_of_tubeBox hκ ha.le hup hu'
  -- the arc moves down the column while its distance to the surface changes at the rate `c`
  have key : ∀ c : ℝ, (∀ s ∈ Icc (0 : ℝ) 1, σ' + s * c ∈ Icc (-a) a) →
      (∀ s ∈ Ioc (0 : ℝ) 1, σ' + s * c ≠ 0) →
      ∃ σ, ((u, -a), σ) ∈ tubeBox a ∧
        Descends K (sheetTube κ ((u, v), σ')) (sheetTube κ ((u, -a), σ)) := by
    intro c hc hc0
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, ((u, v - s * (v + a)), σ' + s * c) ∈ tubeBox a := by
      intro s hs
      refine ⟨⟨hu', ⟨?_, ?_⟩⟩, hc s hs⟩
      · nlinarith [hs.2, hv.1]
      · nlinarith [hs.1, hv.1, hv.2]
    have hγ : ContinuousOn (fun s : ℝ => sheetTube κ ((u, v - s * (v + a)), σ' + s * c))
        (Icc 0 1) :=
      ((contDiff_sheetTube hκ).continuous.comp (by fun_prop)).continuousOn
    have hoff' : ∀ s ∈ Icc (0 : ℝ) 1, sheetTube κ ((u, v - s * (v + a)), σ' + s * c) ∉ K := by
      intro s hs hsK
      rcases hs.1.eq_or_lt with h0 | h0
      · subst h0
        simp only [zero_mul, sub_zero, add_zero] at hsK
        exact hxK hsK
      · exact hc0 s ⟨h0, hs.2⟩ (hoff _ (hmem s hs) hsK)
    have hanti : StrictAntiOn
        (fun s : ℝ => (sheetTube κ ((u, v - s * (v + a)), σ' + s * c)).2.2) (Icc 0 1) := by
      intro s hs s' hs' hlt
      simp only [sheetTube_height]
      exact hmono (hmem s' hs').1.2 (hmem s hs).1.2 (by nlinarith [hv.1])
    have h := Descends.of_continuousOn hK hγ hoff' hanti
    have e : v - 1 * (v + a) = -a := by ring
    simp only [zero_mul, sub_zero, add_zero, one_mul] at h
    have h1 := hmem 1 ⟨zero_le_one, le_rfl⟩
    rw [e] at h1
    rw [one_mul] at h1
    refine ⟨σ' + c, h1, ?_⟩
    have e' : v - (v + a) = -a := by ring
    rw [e'] at h
    exact h
  rcases le_or_gt 0 σ' with h0 | h0
  · refine key (a / 2) (fun s hs => ⟨?_, ?_⟩) fun s hs => ?_
    · nlinarith [hs.1, hσ'.1]
    · nlinarith [hs.2, hσ'.2]
    · have : 0 < s * (a / 2) := mul_pos hs.1 (half_pos ha)
      linarith
  · refine key (-(a / 2)) (fun s hs => ⟨?_, ?_⟩) fun s hs => ?_
    · nlinarith [hs.2, hσ'.1]
    · nlinarith [hs.1, hσ'.2]
    · have : 0 < s * (a / 2) := mul_pos hs.1 (half_pos ha)
      linarith

/-- **The drop of a bounce.** Along every column of the smaller box, the surface at the lower
side of the larger box is lower by a definite amount. -/
theorem exists_drop (hκ : ContDiff ℝ ∞ κ) {a : ℝ} (ha : 0 < a)
    (hup : ∀ x ∈ tubeBox a, 0 < (fderiv ℝ κ x.1 (0, 1)).2.2) :
    ∃ η > 0, ∀ x ∈ tubeBox (a / 2), (κ (x.1.1, -a)).2.2 + η ≤ (κ x.1).2.2 := by
  have hcont : ContinuousOn (fun u : ℝ => (κ (u, -(a / 2))).2.2 - (κ (u, -a)).2.2)
      (Icc (-(a / 2)) (1 + a / 2)) := by
    have h1 : ∀ t : ℝ, Continuous fun u : ℝ => (κ (u, t)).2.2 := fun t =>
      continuous_snd.comp (continuous_snd.comp (hκ.continuous.comp (by fun_prop)))
    exact ((h1 _).sub (h1 _)).continuousOn
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith)) hcont
  have hsub : ∀ u ∈ Icc (-(a / 2)) (1 + a / 2), u ∈ Icc (-a) (1 + a) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨(κ (u₀, -(a / 2))).2.2 - (κ (u₀, -a)).2.2, ?_, ?_⟩
  · have := strictMonoOn_colHeight_of_tubeBox hκ ha.le hup (hsub u₀ hu₀)
      (show -a ∈ Icc (-a) (1 + a) from ⟨le_rfl, by linarith⟩)
      (show -(a / 2) ∈ Icc (-a) (1 + a) from ⟨by linarith, by linarith⟩) (by linarith)
    simp only [colHeight] at this
    linarith
  · rintro ⟨⟨u, v⟩, σ⟩ ⟨⟨hu, hv⟩, -⟩
    have h1 := isMinOn_iff.1 hmin u hu
    have h2 := (strictMonoOn_colHeight_of_tubeBox hκ ha.le hup (hsub u hu)).monotoneOn
      (show -(a / 2) ∈ Icc (-a) (1 + a) from ⟨by linarith, by linarith⟩) (hsub v hv) hv.1
    simp only [colHeight] at h2
    simp only at h1 ⊢
    linarith

/-! ### Squares in the cube -/

section Squares

variable {ι : Type*} {κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ} {z₀ : ℝ}

/-- The squares `κ j` together with the complement of the open cube: what a descent in the cube
past the squares has to miss. -/
def squaresObstacle (κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  (⋃ j, κ j '' unitSquare) ∪ openCubeᶜ

/-- The maps `κ j` are disjoint upward squares in the open cube above the level `z₀`: each of
them is smooth and, on the unit square, an immersion along which the height grows in the second
coordinate; distinct points of the squares have distinct images; and the images lie in the open
cube, above the level `z₀ > 0`. -/
structure IsSquares (κ : ι → ℝ × ℝ → ℝ × ℝ × ℝ) (z₀ : ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (κ j)
  immersion : ∀ j, ∀ q ∈ unitSquare, Function.Injective (fderiv ℝ (κ j) q)
  upward : ∀ j, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (κ j) q (0, 1)).2.2
  injective : ∀ j j' q q', q ∈ unitSquare → q' ∈ unitSquare → κ j q = κ j' q' → j = j' ∧ q = q'
  mem_openCube : ∀ j, ∀ q ∈ unitSquare, κ j q ∈ openCube
  pos : 0 < z₀
  lt_height : ∀ j, ∀ q ∈ unitSquare, z₀ < (κ j q).2.2

theorem isOpen_openCube' : IsOpen (openCube : Set (ℝ × ℝ × ℝ)) :=
  ((isOpen_Ioo.prod isOpen_Ioo).preimage
    (continuous_fst.prodMk continuous_snd.fst)).inter (isOpen_Ioo.preimage continuous_snd.snd)

theorem isCompact_unitSquare : IsCompact unitSquare :=
  isCompact_Icc.prod isCompact_Icc

namespace IsSquares

theorem isClosed_image (h : IsSquares κ z₀) (j : ι) : IsClosed (κ j '' unitSquare) :=
  (isCompact_unitSquare.image (h.contDiff j).continuous).isClosed

variable [Finite ι]

theorem isClosed_squaresObstacle (h : IsSquares κ z₀) : IsClosed (squaresObstacle κ) :=
  (isClosed_iUnion_of_finite h.isClosed_image).union isOpen_openCube'.isClosed_compl

/-- **Tubes around finitely many upward squares.** On a small box around the unit square, the
tube of every square meets the squares and the complement of the open cube only at the points of
its own square; there the height of the square grows along the second coordinate and is greater
than `z₀`. In particular the part of the surface `κ j` over the box outside the unit square
misses the obstacle. -/
theorem exists_tubeBox (h : IsSquares κ z₀) :
    ∃ a > 0, ∀ j,
      (∀ x ∈ tubeBox a, sheetTube (κ j) x ∈ squaresObstacle κ → x.1 ∈ unitSquare ∧ x.2 = 0) ∧
      (∀ x ∈ tubeBox a, 0 < (fderiv ℝ (κ j) x.1 (0, 1)).2.2) ∧
      ∀ x ∈ tubeBox a, z₀ < (κ j x.1).2.2 := by
  have htube : ∀ j, ∃ a > 0,
      (∀ x ∈ tubeBox a, sheetTube (κ j) x ∈ squaresObstacle κ → x.1 ∈ unitSquare ∧ x.2 = 0) ∧
      (∀ x ∈ tubeBox a, 0 < (fderiv ℝ (κ j) x.1 (0, 1)).2.2) ∧
      ∀ x ∈ tubeBox a, z₀ < (κ j x.1).2.2 := by
    intro j
    have hU : IsOpen ((openCube ∩ {p : ℝ × ℝ × ℝ | z₀ < p.2.2}) ∩
        (⋃ j', ⋃ (_ : j' ≠ j), κ j' '' unitSquare)ᶜ) :=
      (isOpen_openCube'.inter (isOpen_lt continuous_const continuous_snd.snd)).inter
        (isClosed_iUnion_of_finite fun j' => isClosed_iUnion_of_finite fun _ =>
          h.isClosed_image j').isOpen_compl
    obtain ⟨a, ha, hinjT, hTU, hup'⟩ := TailExists.exists_tubeBox (h.contDiff j) (h.immersion j)
      (h.upward j) (fun q hq q' hq' he => (h.injective j j q q' hq hq' he).2) hU (fun q hq => by
        refine ⟨⟨h.mem_openCube j q hq, h.lt_height j q hq⟩, fun hmem => ?_⟩
        obtain ⟨j', hj'⟩ := mem_iUnion.1 hmem
        obtain ⟨hne, q', hq', hqe⟩ := mem_iUnion.1 hj'
        exact hne (h.injective j' j q' q hq' hq hqe).1)
    refine ⟨a, ha, ?_, hup', fun x hx => ?_⟩
    · rintro x hx (hxK | hxK)
      · obtain ⟨j', hj'⟩ := mem_iUnion.1 hxK
        by_cases hjj : j' = j
        · subst hjj
          obtain ⟨q, hq, hqe⟩ := hj'
          have : ((q, 0) : (ℝ × ℝ) × ℝ) = x :=
            hinjT (mem_tubeBox_of_mem_unitSquare ha.le hq) hx (by rw [sheetTube_zero, hqe])
          rw [← this]
          exact ⟨hq, rfl⟩
        · exact absurd (mem_iUnion.2 ⟨j', mem_iUnion.2 ⟨hjj, hj'⟩⟩) (hTU x hx).2
      · exact absurd (hTU x hx).1.1 hxK
    · have : z₀ < (sheetTube (κ j) x).2.2 := (hTU x hx).1.2
      rwa [sheetTube_height] at this
  choose a ha h1 h2 h3 using htube
  obtain ⟨a₀, ha₀, hale⟩ := NormalBand.exists_pos_forall_le a ha
  exact ⟨a₀, ha₀, fun j => ⟨fun x hx => h1 j x (tubeBox_mono (hale j) hx),
    fun x hx => h2 j x (tubeBox_mono (hale j) hx), fun x hx => h3 j x (tubeBox_mono (hale j) hx)⟩⟩

/-- **Descending off finitely many upward squares.** From every point `p` of the open cube that
lies on no square and not below the level `z₀`, a smooth arc descends to a point of the level
`z₀`; the arc stays in the open cube and meets no square. -/
theorem exists_descends (h : IsSquares κ z₀) {p : ℝ × ℝ × ℝ} (hp : p ∉ squaresObstacle κ)
    (hpz : z₀ ≤ p.2.2) :
    ∃ a ∈ openSquare, Descends (squaresObstacle κ) p (a.1, a.2, z₀) := by
  have hKclosed := h.isClosed_squaresObstacle
  have hz₀ := h.pos
  -- the tubes of the squares
  obtain ⟨a₀, ha₀, htube⟩ := h.exists_tubeBox
  have h1' : ∀ j, ∀ x ∈ tubeBox a₀, sheetTube (κ j) x ∈ squaresObstacle κ → x.2 = 0 :=
    fun j x hx hxK => ((htube j).1 x hx hxK).2
  have h2' : ∀ j, ∀ x ∈ tubeBox a₀, 0 < (fderiv ℝ (κ j) x.1 (0, 1)).2.2 := fun j =>
    (htube j).2.1
  have h3' : ∀ j, ∀ x ∈ tubeBox a₀, z₀ < (κ j x.1).2.2 := fun j => (htube j).2.2
  -- the drop of a bounce
  have hdrop : ∀ j, ∃ η > 0, ∀ x ∈ tubeBox (a₀ / 2),
      (κ j (x.1.1, -a₀)).2.2 + η ≤ (κ j x.1).2.2 := fun j =>
    exists_drop (h.contDiff j) ha₀ (h2' j)
  choose η hη hdrop using hdrop
  obtain ⟨η₀, hη₀, hηle⟩ := NormalBand.exists_pos_forall_le η hη
  -- induction on the number of bounces
  have hind : ∀ n : ℕ, ∀ p : ℝ × ℝ × ℝ, p ∉ squaresObstacle κ → z₀ ≤ p.2.2 →
      p.2.2 ≤ z₀ + n * η₀ → ∃ p', p'.2.2 = z₀ ∧ Descends (squaresObstacle κ) p p' := by
    intro n
    induction n with
    | zero =>
      intro p hpK hpz hpn
      rw [Nat.cast_zero, zero_mul, add_zero] at hpn
      exact ⟨p, le_antisymm hpn hpz, Descends.refl hpK⟩
    | succ n ih =>
      intro p hpK hpz hpn
      by_cases hfree : ∀ t ∈ Icc z₀ p.2.2, (p.1, p.2.1, t) ∉ squaresObstacle κ
      · exact ⟨(p.1, p.2.1, z₀), rfl, Descends.of_vertical hpz hfree⟩
      -- the highest point of the obstacle below `p`
      have hSne : {t : ℝ | t ∈ Icc z₀ p.2.2 ∧ (p.1, p.2.1, t) ∈ squaresObstacle κ}.Nonempty := by
        by_contra hcon
        refine hfree fun t ht htK => hcon ⟨t, ht, htK⟩
      have hSclosed : IsClosed {t : ℝ | t ∈ Icc z₀ p.2.2 ∧ (p.1, p.2.1, t) ∈ squaresObstacle κ} :=
        isClosed_Icc.and (hKclosed.preimage (by fun_prop))
      have hSbdd : BddAbove {t : ℝ | t ∈ Icc z₀ p.2.2 ∧ (p.1, p.2.1, t) ∈ squaresObstacle κ} :=
        ⟨p.2.2, fun t ht => ht.1.2⟩
      have hmem := hSclosed.csSup_mem hSne hSbdd
      set t₀ : ℝ := sSup {t : ℝ | t ∈ Icc z₀ p.2.2 ∧ (p.1, p.2.1, t) ∈ squaresObstacle κ}
      have hlt : t₀ < p.2.2 := by
        refine lt_of_le_of_ne hmem.1.2 fun he => hpK ?_
        have := hmem.2
        rwa [he] at this
      have habove : ∀ t, t₀ < t → t ≤ p.2.2 → (p.1, p.2.1, t) ∉ squaresObstacle κ :=
        fun t ht1 ht2 htK =>
          not_le.2 ht1 (le_csSup hSbdd ⟨⟨hmem.1.1.trans ht1.le, ht2⟩, htK⟩)
      have hpcube : p ∈ openCube := by
        by_contra hcon
        exact hpK (Or.inr hcon)
      have hcube' : (p.1, p.2.1, t₀) ∈ openCube :=
        ⟨hpcube.1, lt_of_lt_of_le hz₀ hmem.1.1, lt_trans hlt hpcube.2.2⟩
      obtain ⟨j, q, hq, hqe⟩ : ∃ j, ∃ q ∈ unitSquare, κ j q = (p.1, p.2.1, t₀) := by
        rcases hmem.2 with hs | hs
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hs
          exact ⟨j, hj⟩
        · exact absurd hcube' hs
      -- a point of the vertical segment just above it lies in the tube of the square
      have hnhds : sheetTube (κ j) '' tubeBox (a₀ / 2) ∈ 𝓝 (p.1, p.2.1, t₀) := by
        rw [← hqe]
        exact sheetTube_image_mem_nhds (h.contDiff j) hq (h.immersion j q hq)
          (h.upward j q hq).ne' (half_pos ha₀)
      have hcont : Continuous fun t : ℝ => ((p.1, p.2.1, t) : ℝ × ℝ × ℝ) := by fun_prop
      have hev : ∀ᶠ t in 𝓝[>] t₀, (p.1, p.2.1, t) ∈ sheetTube (κ j) '' tubeBox (a₀ / 2) :=
        (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hnhds
      obtain ⟨t₁, ⟨x, hx, hxe⟩, ht₁⟩ := (hev.and (Ioc_mem_nhdsGT hlt)).exists
      -- the bounce
      have hxK : sheetTube (κ j) x ∉ squaresObstacle κ := by
        rw [hxe]
        exact habove t₁ ht₁.1 ht₁.2
      obtain ⟨σ, hσ, hdesc⟩ := exists_descends_bounce hKclosed (h.contDiff j) ha₀ (h1' j)
        (h2' j) hx hxK
      have hheight : (sheetTube (κ j) ((x.1.1, -a₀), σ)).2.2 ≤ z₀ + n * η₀ := by
        rw [sheetTube_height]
        have e1 := hdrop j x hx
        have e2 : (κ j x.1).2.2 = t₁ := by rw [← sheetTube_height, hxe]
        have e3 := hηle j
        have e4 := ht₁.2
        push_cast at hpn
        linarith
      obtain ⟨p', hp', hdesc'⟩ := ih _ hdesc.right_notMem
        (by rw [sheetTube_height]; exact (h3' j _ hσ).le) hheight
      have hvert : Descends (squaresObstacle κ) p (p.1, p.2.1, t₁) :=
        Descends.of_vertical ht₁.2 fun t ht => habove t (lt_of_lt_of_le ht₁.1 ht.1) ht.2
      rw [← hxe] at hvert
      exact ⟨p', hp', (hvert.trans hdesc).trans hdesc'⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((p.2.2 - z₀) / η₀)
  obtain ⟨p', hp', hdesc⟩ := hind n p hp hpz (by
    rw [div_le_iff₀ hη₀] at hn
    linarith)
  have hcube : p' ∈ openCube := by
    by_contra hcon
    exact hdesc.right_notMem (Or.inr hcon)
  refine ⟨(p'.1, p'.2.1), hcube.1, ?_⟩
  rw [← hp']
  exact hdesc

end IsSquares

end Squares

end RibbonGraphB.TailExists

end
