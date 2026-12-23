/-
The charts of a block model.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.BlockModel
import Canon.Lemmas.Hyperbolic.DoublingChart
import Canon.Lemmas.Hyperbolic.LinkConeAngle

/-!
# The charts of a block model

Near a point the glued pieces are the layers of a ball, or of a half or a wedge of a ball, of
hyperbolic space.

## Main results

* `FundamentalShadowLink.BlockModel.exists_param`: the parametrisation near a point.
* `FundamentalShadowLink.BlockModel.exists_chart`: the chart, hyperbolic or conical.
-/

noncomputable section

open Matrix Set Topology Filter
open UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron

namespace FundamentalShadowLink

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}

/-- Changing sides twice returns. -/
theorem flipLayer_flipLayer_same (e : Fin g × Fin 4) (b : Bool) :
    D.flipLayer e (D.flipLayer e b) = b := by
  simp only [flipLayer]
  split_ifs <;> simp

namespace BlockModel

variable (Y : D.BlockModel a) (v : Fin g)

/-- The face coordinates of a point as a point of the simplex. -/
theorem normalise_mem_stdSimplex {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ (Y.tet v).body) :
    (∑ k, (Y.tet v).faceCoord X k)⁻¹ • (Y.tet v).faceCoord X ∈ stdSimplex ℝ (Fin 4) := by
  have hs := (Y.tet v).sum_faceCoord_pos hX
  refine ⟨fun k => mul_nonneg (inv_nonneg.2 hs.le) (hX k).1, ?_⟩
  simp [← Finset.mul_sum, inv_mul_cancel₀ hs.ne']

/-- A point of a truncation triangle is off the opposite face. -/
theorem faceCoord_pos_of_trunc {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ (Y.tet v).body)
    {i : Fin 4} (hw : ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i = 0) :
    0 < (Y.tet v).faceCoord X i := by
  refine (hX i).1.lt_of_ne fun h => ?_
  have := (Y.nearRegular v).mulVec_pos_of_eq_zero (Y.normalise_mem_stdSimplex v hX) (i := i)
    (by simp [← h])
  simp [mulVec_smul, hw] at this

/-- At most one truncation passes through a point. -/
theorem eq_of_trunc {X : Hyperbolic.UpperHalfSpace} (hX : X ∈ (Y.tet v).body) {i j : Fin 4}
    (hi : ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) i = 0)
    (hj : ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord X) j = 0) : i = j :=
  eq_of_eq_two_thirds _ ((Y.block_eq_two_thirds v ⟨X, hX⟩ i).2 hi)
    ((Y.block_eq_two_thirds v ⟨X, hX⟩ j).2 hj)

/-- The point of the space of a point of a piece, or a default. -/
def glueAt (x : D.Punctured a) (b : Bool) (Z : Hyperbolic.UpperHalfSpace) : D.Punctured a :=
  open Classical in if h : Z ∈ (Y.tet v).body then Y.glue (v, b) ⟨Z, h⟩ else x

/-- A point of a piece lies on the link when two face coordinates vanish. -/
theorem glue_mem_link_iff (b : Bool) (X : (Y.tet v).body) :
    (Y.glue (v, b) X).1 ∈ D.link ↔
      ∃ j k, j ≠ k ∧ (Y.tet v).faceCoord X.1 j = 0 ∧ (Y.tet v).faceCoord X.1 k = 0 := by
  refine (D.mk_mem_link_iff _).trans ?_
  simp only [Y.block_eq_zero]

/-- **The parametrisation near a point**: for a double of the wedge of the faces through it, the
point has a chart to the double. -/
theorem exists_param (b₀ : Bool) (X : (Y.tet v).body) (L : Set Bool) (hb₀ : b₀ ∈ L)
    (hL : L = univ ∧ (∃ j, (Y.tet v).faceCoord X.1 j = 0) ∨
      L = {b₀} ∧ ∀ j, (Y.tet v).faceCoord X.1 j ≠ 0)
    {C : Type*} [MetricSpace C] {F : Hyperbolic.UpperHalfSpace → Bool → C}
    {side face : Set Hyperbolic.UpperHalfSpace}
    (hside : ∀ Z, Z ∈ side ↔
      ∀ j, (Y.tet v).faceCoord X.1 j = 0 → 0 ≤ (Y.tet v).faceCoord Z j)
    (hface : ∀ Z, Z ∈ face ↔
      ∃ j, (Y.tet v).faceCoord X.1 j = 0 ∧ (Y.tet v).faceCoord Z j = 0)
    (hF : Hyperbolic.IsDoubling side face L F) :
    ∃ c : Metric.Glued.Chart Y.glue (Y.glue (v, b₀) X) C,
      ∀ y ∈ Metric.Glued.near Y.glue (Y.glue (v, b₀) X) c.radius, ∃ Z b, Z ∈ side ∧ b ∈ L ∧
        c.toFun y = F Z b ∧
        (y.1 ∈ D.link ↔ ∃ j k, j ≠ k ∧ (Y.tet v).faceCoord X.1 j = 0 ∧
          (Y.tet v).faceCoord X.1 k = 0 ∧ (Y.tet v).faceCoord Z j = 0 ∧
          (Y.tet v).faceCoord Z k = 0) := by
  classical
  set u := (Y.tet v).faceCoord
  set w := fun Z => (Y.tet v).vertexGram *ᵥ u Z with hwdef
  set x := Y.glue (v, b₀) X
  set w' := fun i => (D.partner (v, i)).1 with hw'def
  set G := Y.across v
  set γ := fun i => D.gluing (v, i) with hγdef
  -- layers over the point
  have hlayer : ∀ b ∈ L, Y.glue (v, b) X = x := fun b hb => by
    rcases hL with ⟨-, j, hj⟩ | ⟨rfl, -⟩
    · exact Y.glue_layer X hj b b₀
    · rw [mem_singleton_iff.1 hb]
  have hmemL : ∀ b b', b ∈ L → (b = b' ∨ ∃ j, u X.1 j = 0) → b' ∈ L := by
    rintro b b' hb (rfl | ⟨j, hj⟩)
    · exact hb
    · rcases hL with ⟨rfl, -⟩ | ⟨-, h⟩
      exacts [trivial, absurd hj (h j)]
  -- the image across a triangle
  have hG : ∀ i, w X.1 i = 0 → G i X.1 ∈ (Y.tet (w' i)).body := fun i hi =>
    Y.across_mem v i X.1 X.2 hi
  have htr : ∀ i Z, (0 < ((Y.tet (w' i)).vertexGram *ᵥ (Y.tet (w' i)).faceCoord (G i Z)) (γ i i) ↔
      w Z i < 0) ∧ (((Y.tet (w' i)).vertexGram *ᵥ (Y.tet (w' i)).faceCoord (G i Z)) (γ i i) = 0 ↔
      w Z i = 0) := by
    intro i Z
    have h := Y.across_trunc v i Z
    have h1 : 0 < √(-(Y.tet (w' i)).vertexGram (γ i i) (γ i i)) :=
      Real.sqrt_pos.2 (neg_pos.2 ((Y.tet _).minkowskiPairing_dualVertex_self_neg _))
    have h2 : 0 < √(-(Y.tet v).vertexGram i i) :=
      Real.sqrt_pos.2 (neg_pos.2 ((Y.tet _).minkowskiPairing_dualVertex_self_neg _))
    rw [div_eq_iff h1.ne'] at h
    change _ = -(w Z i / _) * _ at h
    simp only [hw'def, hγdef, G] at h h1 ⊢
    rw [h, neg_mul, Left.neg_pos_iff, neg_eq_zero]
    refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, by simp [h1.ne', h2.ne']⟩
    · by_contra hc
      exact absurd hh (not_lt.2 (mul_nonneg (div_nonneg (not_lt.1 hc) h2.le) h1.le))
    · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hh h2) h1
  -- the radius
  have hev : ∀ᶠ Z in 𝓝 X.1, (∀ j, 0 < u X.1 j → 0 < u Z j) ∧ (∀ j, 0 < w X.1 j → 0 < w Z j) ∧
      ∀ i, w X.1 i = 0 →
        (∀ k, 0 < (Y.tet (w' i)).faceCoord (G i X.1) k →
          0 < (Y.tet (w' i)).faceCoord (G i Z) k) ∧
        (∀ k, 0 < ((Y.tet (w' i)).vertexGram *ᵥ (Y.tet (w' i)).faceCoord (G i X.1)) k →
          0 < ((Y.tet (w' i)).vertexGram *ᵥ (Y.tet (w' i)).faceCoord (G i Z)) k) ∧
        (w' i = v → dist Z X.1 < dist X.1 (G i X.1) / 2) := by
    have pos : ∀ (f : Hyperbolic.UpperHalfSpace → ℝ), Continuous f →
        ∀ᶠ Z in 𝓝 X.1, 0 < f X.1 → 0 < f Z := fun f hf => by
      by_cases h : 0 < f X.1
      · exact (hf.continuousAt.eventually (eventually_gt_nhds h)).mono fun Z hZ _ => hZ
      · exact Eventually.of_forall fun Z hZ => absurd hZ h
    have hu : ∀ (T : TruncatedTetrahedron) (j : Fin 4),
        Continuous fun Z => T.faceCoord Z j :=
      fun T j => (continuous_apply j).comp T.continuous_faceCoord
    have hwc : ∀ (T : TruncatedTetrahedron) (j : Fin 4),
        Continuous fun Z => (T.vertexGram *ᵥ T.faceCoord Z) j := fun T j => by
      simp only [mulVec, dotProduct]
      exact continuous_finsetSum _ fun k _ => continuous_const.mul (hu T k)
    refine (eventually_all.2 fun j => pos _ (hu _ j)).and
      ((eventually_all.2 fun j => pos _ (hwc _ j)).and (eventually_all.2 fun i => ?_))
    by_cases hi : w X.1 i = 0
    swap
    · exact Eventually.of_forall fun Z h => absurd h hi
    refine ((eventually_all.2 fun k => pos _ ((hu _ k).comp (G i).continuous)).and
      ((eventually_all.2 fun k => pos _ ((hwc _ k).comp (G i).continuous)).and ?_)).mono
      fun Z h _ => h
    by_cases hv : w' i = v
    swap
    · exact Eventually.of_forall fun Z h => absurd h hv
    refine (Metric.eventually_nhds_iff.2 ⟨dist X.1 (G i X.1) / 2,
      half_pos (dist_pos.2 fun he => ?_), fun Z hZ => hZ⟩).mono fun Z h _ => h
    have h0 := (htr i X.1).2.2 hi
    rw [← he] at h0
    have hne : γ i i ≠ i := fun e => D.partner_ne (v, i)
      (Prod.ext hv ((D.gluing_apply (v, i)).symm.trans e))
    rw [hv] at h0
    exact hne (Y.eq_of_trunc v X.2 h0 hi)
  obtain ⟨r, hr, hrr⟩ := Metric.eventually_nhds_iff.1 hev
  -- consequences of nearness
  have hzero : ∀ Z, dist Z X.1 < r → ∀ j, u Z j = 0 → u X.1 j = 0 := fun Z hZ j hj =>
    ((X.2 j).1.eq_or_lt).elim Eq.symm fun h => absurd hj ((hrr hZ).1 j h).ne'
  have hzero' : ∀ Z, dist Z X.1 < r → ∀ j, w Z j ≤ 0 → w X.1 j = 0 := fun Z hZ j hj =>
    ((X.2 j).2.eq_or_lt).elim Eq.symm fun h => absurd hj (not_le.2 ((hrr hZ).2.1 j h))
  have hne : ∀ i, w X.1 i = 0 → ∀ j, u X.1 j = 0 → j ≠ i := fun i hi j hj e =>
    (Y.faceCoord_pos_of_trunc v X.2 hi).ne' (e ▸ hj)
  have hupper : ∀ Z ∈ side, dist Z X.1 < r → (∀ i, w X.1 i = 0 → 0 ≤ w Z i) →
      Z ∈ (Y.tet v).body := by
    intro Z hZs hZ hZw j
    refine ⟨?_, ?_⟩
    · rcases (X.2 j).1.eq_or_lt with h | h
      exacts [(hside Z).1 hZs j h.symm, ((hrr hZ).1 j h).le]
    · rcases (X.2 j).2.eq_or_lt with h | h
      exacts [hZw j h.symm, ((hrr hZ).2.1 j h).le]
  have hlowk : ∀ i, w X.1 i = 0 → ∀ Z, dist Z X.1 < r → ∀ k, k ≠ γ i i →
      0 < ((Y.tet (w' i)).vertexGram *ᵥ (Y.tet (w' i)).faceCoord (G i Z)) k := by
    intro i hi Z hZ k hk
    refine ((hrr hZ).2.2 i hi).2.1 k ((((hG i hi) k).2).lt_of_ne fun h => ?_)
    exact hk (Y.eq_of_trunc _ (hG i hi) h.symm ((htr i X.1).2.2 hi))
  have hlowu : ∀ i, w X.1 i = 0 → ∀ Z, dist Z X.1 < r →
      0 < (Y.tet (w' i)).faceCoord (G i Z) (γ i i) := fun i hi Z hZ =>
    ((hrr hZ).2.2 i hi).1 _ (Y.faceCoord_pos_of_trunc _ (hG i hi) ((htr i X.1).2.2 hi))
  have hlower : ∀ Z ∈ side, dist Z X.1 < r → ∀ i, w X.1 i = 0 → w Z i ≤ 0 →
      G i Z ∈ (Y.tet (w' i)).body := by
    intro Z hZs hZ i hi hZi k
    rcases eq_or_ne k (γ i i) with rfl | hk
    · refine ⟨(hlowu i hi Z hZ).le, ?_⟩
      rcases hZi.eq_or_lt with h | h
      exacts [((htr i Z).2.2 h).ge, ((htr i Z).1.2 h).le]
    · refine ⟨?_, (hlowk i hi Z hZ k hk).le⟩
      obtain ⟨j, rfl⟩ := (γ i).surjective k
      have hj : j ≠ i := fun e => hk (e ▸ rfl)
      rw [Y.across_coord v i Z j hj]
      rcases (X.2 j).1.eq_or_lt with h | h
      exacts [(hside Z).1 hZs j h.symm, ((hrr hZ).1 j h).le]
  -- the parametrisation
  set Φ : Hyperbolic.UpperHalfSpace → Bool → D.Punctured a := fun Z b =>
    if h : ∃ i, w X.1 i = 0 ∧ w Z i < 0 then
      Y.glueAt (w' h.choose) x (D.flipLayer (v, h.choose) b) (G h.choose Z)
    else Y.glueAt v x b Z with hΦdef
  have hup : ∀ Z, ∀ hb : Z ∈ (Y.tet v).body, ∀ b, Φ Z b = Y.glue (v, b) ⟨Z, hb⟩ := by
    intro Z hb b
    have h : ¬∃ i, w X.1 i = 0 ∧ w Z i < 0 := fun ⟨i, _, hi⟩ => absurd (hb i).2 (not_le.2 hi)
    simp only [hΦdef, dif_neg h, glueAt, dif_pos hb]
  have hlow : ∀ Z i, w X.1 i = 0 → w Z i < 0 → ∀ hb : G i Z ∈ (Y.tet (w' i)).body, ∀ b,
      Φ Z b = Y.glue (w' i, D.flipLayer (v, i) b) ⟨G i Z, hb⟩ := by
    intro Z i hi hZi hb b
    have h : ∃ j, w X.1 j = 0 ∧ w Z j < 0 := ⟨i, hi, hZi⟩
    obtain rfl : h.choose = i := Y.eq_of_trunc v X.2 h.choose_spec.1 hi
    simp only [hΦdef, dif_pos h, glueAt, dif_pos hb]
  have hcases : ∀ Z ∈ side, dist Z X.1 < r → Z ∈ (Y.tet v).body ∨
      ∃ i, w X.1 i = 0 ∧ w Z i < 0 ∧ G i Z ∈ (Y.tet (w' i)).body := by
    intro Z hZs hZ
    by_cases h : ∃ i, w X.1 i = 0 ∧ w Z i < 0
    · obtain ⟨i, hi, hi'⟩ := h
      exact Or.inr ⟨i, hi, hi', hlower Z hZs hZ i hi hi'.le⟩
    · push Not at h
      exact Or.inl (hupper Z hZs hZ h)
  -- the other representatives of the point
  have hfib : ∀ b ∈ L, ∀ i, ∀ hi : w X.1 i = 0,
      Y.glue (w' i, D.flipLayer (v, i) b) ⟨G i X.1, hG i hi⟩ = x := fun b hb i hi => by
    rw [← Y.glue_across X ⟨G i X.1, hG i hi⟩ hi rfl b, hlayer b hb]
  -- the fibres of a point below
  have hsingle : ∀ i, w X.1 i = 0 → ∀ Z, dist Z X.1 < r → w Z i < 0 →
      ∀ hb : G i Z ∈ (Y.tet (w' i)).body, ∀ b v' b' (p : (Y.tet v').body),
      Y.glue (w' i, b) ⟨G i Z, hb⟩ = Y.glue (v', b') p →
      v' = w' i ∧ p.1 = G i Z ∧ (b = b' ∨ ∃ j, u X.1 j = 0 ∧ u Z j = 0) := by
    intro i hi Z hZ hZi hb b v' b' p he
    rcases Y.glue_eq_iff.1 he with ⟨h1, h2, h3⟩ | ⟨k, hk, -⟩
    · refine ⟨h1.symm, h2.symm, h3.imp id fun ⟨k, hk⟩ => ?_⟩
      obtain ⟨j, rfl⟩ := (γ i).surjective k
      rcases eq_or_ne j i with rfl | hj
      · exact absurd hk (hlowu j hi Z hZ).ne'
      · rw [Y.across_coord v i Z j hj] at hk
        exact ⟨j, hzero Z hZ j hk, hk⟩
    · rcases eq_or_ne k (γ i i) with rfl | hkk
      · exact absurd hk ((htr i Z).1.2 hZi).ne'
      · exact absurd hk (hlowk i hi Z hZ k hkk).ne'
  refine Exists.elim (hF.exists_chart (κ := Y.glue) (x := x) Φ X.1 b₀ hb₀ hr
    ((hside _).2 fun j hj => hj.ge) (fun b hb => by rw [hup X.1 X.2 b]; exact hlayer b hb)
    ?_ ?_ ?_) fun c hc => ?_
  · rintro ⟨v', b'⟩ p₀ hp₀
    rcases Y.glue_eq_iff.1 (hp₀.symm : Y.glue (v, b₀) X = _) with
      ⟨rfl, h2, h3⟩ | ⟨i, hi, rfl, h2, h3⟩
    · refine ⟨Subtype.val, b', hmemL b₀ b' hb₀ h3, h2.symm, fun _ _ => rfl, fun p _ => ?_⟩
      exact ⟨(hside _).2 fun j _ => (p.2 j).1, hup p.1 p.2 b'⟩
    · set b := D.flipLayer (v, i) b' with hbdef
      have hb : b ∈ L := by
        refine hmemL b₀ b hb₀ (h3.imp (fun e => ?_) id)
        rw [hbdef, ← e, flipLayer_flipLayer_same]
      refine ⟨fun p => (G i).symm p.1, b, hb,
        (congrArg (G i).symm h2).trans ((G i).symm_apply_apply _),
        fun p q => ((G i).symm.dist_eq _ _).trans rfl, fun p hp => ?_⟩
      set Z := (G i).symm p.1 with hZdef
      have hpG : p.1 = G i Z := ((G i).apply_symm_apply _).symm
      have hZ : dist Z X.1 < r := by
        have : dist Z X.1 = dist p p₀ := by
          rw [← (G i).symm_apply_apply X.1, (G i).symm.dist_eq, ← h2]
          rfl
        rwa [this]
      have hside' : Z ∈ side := (hside Z).2 fun j hj => by
        have := (p.2 (γ i j)).1
        rwa [hpG, Y.across_coord v i Z j (hne i hi j hj)] at this
      have hpbody : G i Z ∈ (Y.tet (w' i)).body := hpG ▸ p.2
      have hp' : (⟨G i Z, hpbody⟩ : (Y.tet (w' i)).body) = p := Subtype.ext hpG.symm
      have hwle : w Z i ≤ 0 := by
        by_contra hc
        have h1 := ((hpbody (γ i i)).2)
        rcases h1.eq_or_lt with h | h
        · exact (not_le.1 hc).ne' ((htr i Z).2.1 h.symm)
        · exact absurd ((htr i Z).1.1 h) (not_lt.2 (not_le.1 hc).le)
      refine ⟨hside', ?_⟩
      have hbb : D.flipLayer (v, i) b = b' := D.flipLayer_flipLayer_same _ _
      rcases hwle.eq_or_lt with h0 | h0
      · have hbody : Z ∈ (Y.tet v).body := hupper Z hside' hZ fun k hk =>
          (Y.eq_of_trunc v X.2 hk hi).symm ▸ h0.ge
        refine (hup Z hbody b).trans ?_
        rw [Y.glue_across ⟨Z, hbody⟩ ⟨G i Z, hpbody⟩ h0 rfl b, hbb, hp']
      · refine (hlow Z i hi h0 hpbody b).trans ?_
        rw [hbb, hp']
  · intro Z hZs hZ b hb
    rcases hcases Z hZs hZ with hbody | ⟨i, hi, hi', hbody⟩
    · rw [hup Z hbody b]
      refine ⟨⟨(v, b), X, ⟨Z, hbody⟩, hlayer b hb, hZ, rfl⟩, ?_⟩
      rintro ⟨v', b'⟩ p he
      rcases Y.glue_eq_iff.1 he.symm with ⟨rfl, h2, h3⟩ | ⟨i, hi, rfl, h2, h3⟩
      · refine ⟨X, hlayer b' (hmemL b b' hb (h3.imp id fun ⟨j, hj⟩ => ⟨j, hzero Z hZ j hj⟩)), ?_⟩
        exact (congrArg (dist · X.1) h2).symm.trans_lt hZ
      · have hiX := hzero' Z hZ i hi.le
        have hb' : D.flipLayer (v, i) b' ∈ L :=
          hmemL b _ hb (h3.imp (fun e => by rw [← e, flipLayer_flipLayer_same])
            fun ⟨j, hj⟩ => ⟨j, hzero Z hZ j hj⟩)
        refine ⟨⟨G i X.1, hG i hiX⟩, ?_, ?_⟩
        · have := hfib _ hb' i hiX
          rwa [flipLayer_flipLayer_same] at this
        · show dist p.1 (G i X.1) < r
          rw [h2, (G i).dist_eq]
          exact hZ
    · rw [hlow Z i hi hi' hbody b]
      refine ⟨⟨(w' i, D.flipLayer (v, i) b), ⟨G i X.1, hG i hi⟩, ⟨G i Z, hbody⟩, hfib b hb i hi,
        ((G i).dist_eq _ _).trans_lt hZ, rfl⟩, ?_⟩
      rintro ⟨v', b'⟩ p he
      obtain ⟨rfl, h2, h3⟩ := hsingle i hi Z hZ hi' hbody _ v' b' p he.symm
      have hb' : D.flipLayer (v, i) b' ∈ L :=
        hmemL b _ hb (h3.imp (fun e => by rw [← e, flipLayer_flipLayer_same])
          fun ⟨j, hj, _⟩ => ⟨j, hj⟩)
      refine ⟨⟨G i X.1, hG i hi⟩, ?_, ?_⟩
      · have := hfib _ hb' i hi
        rwa [flipLayer_flipLayer_same] at this
      · show dist p.1 (G i X.1) < r
        rw [h2, (G i).dist_eq]
        exact hZ
  · intro Z hZs hZ Z' hZs' hZ' b hb b' hb'
    constructor
    · intro he
      rcases hcases Z hZs hZ with hbody | ⟨i, hi, hi', hbody⟩ <;>
        rcases hcases Z' hZs' hZ' with hbody' | ⟨k, hk, hk', hbody'⟩
      · rw [hup Z hbody, hup Z' hbody'] at he
        rcases Y.glue_eq_iff.1 he with ⟨-, h2, h3⟩ | ⟨i, hi, hv, h2, -⟩
        · exact ⟨h2, h3.imp id fun ⟨j, hj⟩ => (hface Z).2 ⟨j, hzero Z hZ j hj, hj⟩⟩
        · exfalso
          have hiX := hzero' Z hZ i hi.le
          have h0 := (htr i Z).2.2 hi
          simp only [hw'def] at h0
          rw [← hv] at h0
          change ((Y.tet v).vertexGram *ᵥ (Y.tet v).faceCoord (G i Z)) (γ i i) = 0 at h0
          rw [← show Z' = G i Z from h2] at h0
          exact D.partner_ne (v, i) (Prod.ext hv.symm ((D.gluing_apply (v, i)).symm.trans
            (Y.eq_of_trunc v X.2 (hzero' Z' hZ' _ h0.le) hiX)))
      · rw [hup Z hbody, hlow Z' k hk hk' hbody'] at he
        obtain ⟨h1, h2, -⟩ := hsingle k hk Z' hZ' hk' hbody' _ v b ⟨Z, hbody⟩ he.symm
        exfalso
        have hlt := ((hrr hZ).2.2 k hk).2.2 h1.symm
        have hlt' := ((hrr hZ').2.2 k hk).2.2 h1.symm
        rw [show Z = G k Z' from h2] at hlt
        rw [← (G k).dist_eq] at hlt'
        linarith [dist_triangle_left X.1 (G k X.1) (G k Z')]
      · rw [hlow Z i hi hi' hbody, hup Z' hbody'] at he
        obtain ⟨h1, h2, -⟩ := hsingle i hi Z hZ hi' hbody _ v b' ⟨Z', hbody'⟩ he
        exfalso
        have hlt := ((hrr hZ).2.2 i hi).2.2 h1.symm
        have hlt' := ((hrr hZ').2.2 i hi).2.2 h1.symm
        rw [show Z' = G i Z from h2] at hlt'
        rw [← (G i).dist_eq] at hlt
        linarith [dist_triangle_left X.1 (G i X.1) (G i Z)]
      · obtain rfl := Y.eq_of_trunc v X.2 hi hk
        rw [hlow Z i hi hi' hbody, hlow Z' i hk hk' hbody'] at he
        obtain ⟨-, h2, h3⟩ := hsingle i hi Z hZ hi' hbody _ _ _ _ he
        refine ⟨(G i).injective h2.symm, h3.imp (fun e => ?_) fun h => (hface Z).2 h⟩
        rw [← D.flipLayer_flipLayer_same (v, i) b, e, flipLayer_flipLayer_same]
    · rintro ⟨rfl, rfl | hf⟩
      · rfl
      obtain ⟨j, hj0, hj⟩ := (hface Z).1 hf
      rcases hcases Z hZs hZ with hbody | ⟨i, hi, hi', hbody⟩
      · rw [hup Z hbody, hup Z hbody]
        exact Y.glue_layer ⟨Z, hbody⟩ hj b b'
      · rw [hlow Z i hi hi' hbody, hlow Z i hi hi' hbody]
        exact Y.glue_layer ⟨G i Z, hbody⟩
          ((Y.across_coord v i Z j (hne i hi j hj0)).trans hj) _ _
  · obtain ⟨hcr, hrep, hcF⟩ := hc
    subst hcr
    refine ⟨c, fun y hy => ?_⟩
    obtain ⟨Z, hZs, hZ, b, hb, rfl⟩ := hrep y hy
    refine ⟨Z, b, hZs, hb, hcF Z hZs hZ b hb, ?_⟩
    rcases hcases Z hZs hZ with hbody | ⟨i, hi, hi', hbody⟩
    · rw [hup Z hbody b, Y.glue_mem_link_iff]
      exact ⟨fun ⟨j, k, hjk, hj, hk⟩ => ⟨j, k, hjk, hzero Z hZ j hj, hzero Z hZ k hk, hj, hk⟩,
        fun ⟨j, k, hjk, _, _, hj, hk⟩ => ⟨j, k, hjk, hj, hk⟩⟩
    · rw [hlow Z i hi hi' hbody b, Y.glue_mem_link_iff]
      constructor
      · rintro ⟨j', k', hjk, hj, hk⟩
        obtain ⟨j, rfl⟩ := (γ i).surjective j'
        obtain ⟨k, rfl⟩ := (γ i).surjective k'
        have hji : j ≠ i := fun e => (hlowu i hi Z hZ).ne' (e ▸ hj)
        have hki : k ≠ i := fun e => (hlowu i hi Z hZ).ne' (e ▸ hk)
        rw [Y.across_coord v i Z _ hji] at hj
        rw [Y.across_coord v i Z _ hki] at hk
        exact ⟨j, k, fun e => hjk (e ▸ rfl), hzero Z hZ j hj, hzero Z hZ k hk, hj, hk⟩
      · rintro ⟨j, k, hjk, hj0, hk0, hj, hk⟩
        exact ⟨γ i j, γ i k, (γ i).injective.ne hjk,
          (Y.across_coord v i Z j (hne i hi j hj0)).trans hj,
          (Y.across_coord v i Z k (hne i hi k hk0)).trans hk⟩

/-- The two planes of an edge of positive angle meet under the angle of its component. -/
theorem pairing_unitNormal_eq (e : Equiv.Perm (Fin 4)) :
    minkowskiPairing ((Y.tet v).unitNormal (e 0)) ((Y.tet v).unitNormal (e 1)) =
      Real.cos (Real.pi * |a (D.strand v (strandBetween (e 2) (e 3)))|) := by
  rw [(Y.tet v).minkowskiPairing_unitNormal, Y.angles_eq v, gramMatrix, of_apply,
    if_neg (e.injective.ne (by decide)), neg_neg, D.edgeAngle_edgeIndex a v e]

/-- **The chart at a point**: to hyperbolic space off the link, to the cone of the angle of the
component on it. -/
theorem exists_chart (x : D.Punctured a) :
    (x.1 ∉ D.link ∧ ∃ c : Metric.Glued.Chart Y.glue x Hyperbolic.UpperHalfSpace,
        ∀ y ∈ Metric.Glued.near Y.glue x c.radius, y.1 ∉ D.link) ∨
      ∃ (θ : ℝ) (_ : Fact (0 < 2 * θ)), 0 < θ ∧ x.1 ∈ D.link ∧
        Hyperbolic.deformedLinkVolume.angle D.link a x = 2 * θ ∧
        ∃ c : Metric.Glued.Chart Y.glue x (Hyperbolic.ConeSpace (2 * θ)),
          ∀ y ∈ Metric.Glued.near Y.glue x c.radius,
            ((c.toFun y).coords.1 = 0 ↔ y.1 ∈ D.link) := by
  classical
  obtain ⟨⟨v, b₀⟩, X, rfl⟩ := Y.exists_glue_eq x
  set u := (Y.tet v).faceCoord
  by_cases h2 : ∃ j k, j ≠ k ∧ u X.1 j = 0 ∧ u X.1 k = 0
  · obtain ⟨j, k, hjk, hj, hk⟩ := h2
    obtain ⟨p, q, hpq, hjp, hjq, hkp, hkq⟩ :
        ∃ p q : Fin 4, p ≠ q ∧ j ≠ p ∧ j ≠ q ∧ k ≠ p ∧ k ≠ q := by
      clear hj hk
      revert j k
      decide
    obtain ⟨e, rfl, rfl, rfl, rfl⟩ : ∃ e : Equiv.Perm (Fin 4),
        e 0 = j ∧ e 1 = k ∧ e 2 = p ∧ e 3 = q := by
      have hinj : Function.Injective ![j, k, p, q] := by
        intro m n hmn
        fin_cases m <;> fin_cases n <;> simp_all
      exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj), rfl, rfl, rfl, rfl⟩
    have honly : ∀ l, u X.1 l = 0 → l = e 0 ∨ l = e 1 := by
      intro l hl
      by_contra hne
      push Not at hne
      have hall : ∃ m, ∀ i, i ≠ m → u X.1 i = 0 := by
        obtain ⟨i, rfl⟩ := e.surjective l
        fin_cases i
        · exact absurd rfl hne.1
        · exact absurd rfl hne.2
        · refine ⟨e 3, fun i hi => ?_⟩
          obtain ⟨i, rfl⟩ := e.surjective i
          fin_cases i
          exacts [hj, hk, hl, absurd rfl hi]
        · refine ⟨e 2, fun i hi => ?_⟩
          obtain ⟨i, rfl⟩ := e.surjective i
          fin_cases i
          exacts [hj, hk, absurd rfl hi, hl]
      obtain ⟨m, hm⟩ := hall
      have hq := (Y.tet v).faceCoord_quadratic X.1
      have hsingle : ∀ f : Fin 4 → ℝ, ∑ i, u X.1 i * f i = u X.1 m * f m := fun f =>
        Finset.sum_eq_single m (fun i _ hi => by rw [hm i hi, zero_mul]) (by simp)
      change ∑ i, u X.1 i * _ = 1 at hq
      rw [hsingle, mulVec, dotProduct] at hq
      simp_rw [mul_comm ((Y.tet v).vertexGram m _)] at hq
      rw [hsingle] at hq
      nlinarith [(Y.nearRegular v).diag m, sq_nonneg (u X.1 m)]
    have hzeros : ∀ l, l ≠ e 2 → l ≠ e 3 → ((Y.block v X).1.1 l = 0) := by
      intro l h1 h2
      obtain ⟨i, rfl⟩ := e.surjective l
      fin_cases i
      exacts [(Y.block_eq_zero v X _).2 hj, (Y.block_eq_zero v X _).2 hk, absurd rfl h1,
        absurd rfl h2]
    set θ := Real.pi * |a (D.strand v (strandBetween (e 2) (e 3)))| with hθdef
    have hθ0 : 0 < θ := by
      refine mul_pos Real.pi_pos (abs_pos.2 fun h0 => ?_)
      exact (Y.glue (v, b₀) X).2 ((D.mk_mem_cusps_iff a v _ b₀).2
        ⟨e 2, e 3, e.injective.ne (by decide), hzeros, h0⟩)
    have hθ1 : θ < Real.pi := (Y.small v _).trans (by linarith [Real.pi_pos])
    have hf : Fact (0 < 2 * θ) := ⟨by linarith⟩
    have hmem : (Y.glue (v, b₀) X).1 ∈ D.link :=
      (Y.glue_mem_link_iff v b₀ X).2 ⟨_, _, hjk, hj, hk⟩
    obtain ⟨F, hF, haxis⟩ := Hyperbolic.exists_isDoubling_wedge (X := X.1) hθ0 hθ1
      (n := (Y.tet v).unitNormal (e 0)) (m := (Y.tet v).unitNormal (e 1))
      (by simp [(Y.tet v).minkowskiPairing_unitNormal, gramMatrix])
      (by simp [(Y.tet v).minkowskiPairing_unitNormal, gramMatrix])
      (Y.pairing_unitNormal_eq v e) hj hk
    have hS : ∀ Z, Z ∈ {Z | 0 ≤ u Z (e 0) ∧ 0 ≤ u Z (e 1)} ↔
        ∀ l, u X.1 l = 0 → 0 ≤ u Z l := fun Z =>
      ⟨fun h l hl => (honly l hl).elim (fun e' => e' ▸ h.1) (fun e' => e' ▸ h.2),
        fun h => ⟨h _ hj, h _ hk⟩⟩
    have hB : ∀ Z, Z ∈ {Z | u Z (e 0) = 0 ∨ u Z (e 1) = 0} ↔
        ∃ l, u X.1 l = 0 ∧ u Z l = 0 := fun Z =>
      ⟨fun h => h.elim (fun h' => ⟨e 0, hj, h'⟩) (fun h' => ⟨e 1, hk, h'⟩), by
        rintro ⟨l, hl, hZ⟩
        rcases honly l hl with rfl | rfl
        exacts [Or.inl hZ, Or.inr hZ]⟩
    obtain ⟨c, hc⟩ := Y.exists_param v b₀ X univ trivial (Or.inl ⟨rfl, e 0, hj⟩) hS hB hF
    refine Or.inr ⟨θ, hf, hθ0, hmem, ?_, c, fun y hy => ?_⟩
    · rw [Hyperbolic.deformedLinkVolume.angle, dif_pos hmem, hθdef]
      have hcomp : ConnectedComponents.mk (⟨(Y.glue (v, b₀) X).1, hmem⟩ : D.link) =
          D.strand v (strandBetween (e 2) (e 3)) :=
        D.component_of_eq_zero v _ b₀ (e.injective.ne (by decide : (2 : Fin 4) ≠ 3)) hzeros hmem
      rw [hcomp]
      ring
    · obtain ⟨Z, b, -, -, hfy, hlink⟩ := hc y hy
      rw [hfy, haxis, hlink]
      refine ⟨fun h => ⟨_, _, hjk, hj, hk, h.1, h.2⟩, fun ⟨j', k', hne, hj', hk', hjZ, hkZ⟩ => ?_⟩
      rcases honly j' hj' with rfl | rfl <;> rcases honly k' hk' with rfl | rfl
      exacts [absurd rfl hne, ⟨hjZ, hkZ⟩, ⟨hkZ, hjZ⟩, absurd rfl hne]
  · push Not at h2
    have hsub : ∀ j k, u X.1 j = 0 → u X.1 k = 0 → j = k := fun j k hj hk => by
      by_contra hne
      exact h2 j k hne hj hk
    refine Or.inl ⟨fun h => ?_, ?_⟩
    · obtain ⟨j, k, hjk, hj, hk⟩ := (Y.glue_mem_link_iff v b₀ X).1 h
      exact hjk (hsub j k hj hk)
    suffices h : ∃ c : Metric.Glued.Chart Y.glue (Y.glue (v, b₀) X) Hyperbolic.UpperHalfSpace,
        ∀ y ∈ Metric.Glued.near Y.glue (Y.glue (v, b₀) X) c.radius,
          y.1 ∈ D.link → ∃ j k, j ≠ k ∧ u X.1 j = 0 ∧ u X.1 k = 0 by
      obtain ⟨c, hc⟩ := h
      refine ⟨c, fun y hy hl => ?_⟩
      obtain ⟨j, k, hjk, hj, hk⟩ := hc y hy hl
      exact hjk (hsub j k hj hk)
    by_cases h1 : ∃ j, u X.1 j = 0
    · obtain ⟨j, hj⟩ := h1
      obtain ⟨F, hF⟩ := Hyperbolic.exists_isDoubling_halfSpace (n := (Y.tet v).unitNormal j)
        (by simp [(Y.tet v).minkowskiPairing_unitNormal, gramMatrix])
      obtain ⟨c, hc⟩ := Y.exists_param v b₀ X univ trivial (Or.inl ⟨rfl, j, hj⟩)
        (fun Z => ⟨fun h l hl => hsub j l hj hl ▸ h, fun h => h j hj⟩)
        (fun Z => ⟨fun h => ⟨j, hj, h⟩, fun ⟨l, hl, h⟩ => (hsub l j hl hj) ▸ h⟩) hF
      refine ⟨c, fun y hy hl => ?_⟩
      obtain ⟨Z, b, -, -, -, hlink⟩ := hc y hy
      obtain ⟨j', k', hne, hj', hk', -⟩ := hlink.1 hl
      exact ⟨j', k', hne, hj', hk'⟩
    · push Not at h1
      obtain ⟨c, hc⟩ := Y.exists_param v b₀ X {b₀} rfl (Or.inr ⟨rfl, h1⟩)
        (fun Z => ⟨fun _ l hl => absurd hl (h1 l), fun _ => trivial⟩)
        (fun Z => ⟨fun h => h.elim, fun ⟨l, hl, _⟩ => absurd hl (h1 l)⟩)
        (Hyperbolic.isDoubling_univ b₀)
      refine ⟨c, fun y hy hl => ?_⟩
      obtain ⟨Z, b, -, -, -, hlink⟩ := hc y hy
      obtain ⟨j', k', hne, hj', hk', -⟩ := hlink.1 hl
      exact ⟨j', k', hne, hj', hk'⟩

end BlockModel

end FundamentalShadowLink
