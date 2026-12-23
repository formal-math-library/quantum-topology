import Canon.Models.TangleStacking.FlagReparam
import Canon.Models.TangleStacking.AssocSqueeze

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A labelled path is covered by any set containing it. -/
theorem covers_self {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} (h : q ∈ G) :
    Covers G q 0 1 := by
  have hp : ∀ v : I, pieceParam 0 1 v = v := fun v => Subtype.ext (by rw [pieceParam_val]; simp)
  have e : partOf q 0 1 = q := by
    unfold partOf
    simp only [hp]
  refine .piece zero_le_one ?_
  rw [e]
  exact h

/-- Covers are carried by maps of flags. -/
theorem Covers.map {G : Set ((I → ℝ × ℝ × ℝ) × Lab)} {q : (I → ℝ × ℝ × ℝ) × Lab} {a b : I}
    (h : Covers G q a b) (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    Covers (flagMap f '' G) (flagMap f q) a b := by
  induction h with
  | piece hab hp => exact .piece hab (mem_image_of_mem _ hp)
  | split ham hmb _ _ ih₁ ih₂ => exact .split ham hmb ih₁ ih₂

/-- A flag of a tangle assembled from `F` is covered by `F`. -/
theorem covers_of_isAssembledFrom {T : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) {q : (I → ℝ × ℝ × ℝ) × Lab} (hq : q ∈ ⋃ c, T.flagsOf c) :
    Covers F q 0 1 := by
  obtain ⟨n, u, hu, h0, h1, hp⟩ := h.2 q hq
  exact covers_of_subdivision hu h0 h1 hp

/-- The labelled points of the moved tangle are those of the tangle, moved. -/
theorem labelledPoints_assocMove (T : RibbonTangle Lab) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 64) :
    labelledPointsU (assocMove T hη hη') =
      movePoint (vertMap (assocSqueeze η)) '' labelledPointsU T := by
  ext p
  constructor
  · rintro ⟨x, hx, hl⟩
    exact ⟨(T.toFun x, T.label (compOf x)), ⟨x, rfl, rfl⟩, Prod.ext hx hl⟩
  · rintro ⟨q, ⟨x, hx, hl⟩, rfl⟩
    refine ⟨x, ?_, hl⟩
    show vertMap (assocSqueeze η) (T.toFun x) = _
    rw [hx]
    rfl

/-- Every value of the reparametrisation between its values at `a ≤ b` is taken on `[a, b]`. -/
theorem exists_assocSqueeze_eq {η a b v : ℝ} (hab : a ≤ b)
    (hv : v ∈ Icc (assocSqueeze η a) (assocSqueeze η b)) :
    ∃ h ∈ Icc a b, assocSqueeze η h = v :=
  intermediate_value_Icc hab (contDiff_assocSqueeze η).continuous.continuousOn hv

section Assoc

variable {T₁ T₂ T₃ T₁₂ T₂₃ L R : RibbonTangle Lab} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 64)
  (hT₁ : StraightAt T₁ (32 * η)) (hT₂ : StraightAt T₂ (32 * η)) (hT₃ : StraightAt T₃ (32 * η))
  (h₁₂ : T₁.IsStacking T₂ T₁₂) (hL : T₁₂.IsStacking T₃ L) (h₂₃ : T₂.IsStacking T₃ T₂₃)
  (hR : T₁.IsStacking T₂₃ R)

include hη hη'

/-- The values of the reparametrisation at the seams and bends. -/
theorem assocSqueeze_values :
    assocSqueeze η 0 = 0 ∧ assocSqueeze η 1 = 1 ∧ assocSqueeze η (4 * η) = 8 * η ∧
      assocSqueeze η (1 / 4) = 1 / 2 ∧ assocSqueeze η (1 / 4 + 2 * η) = 1 / 2 + 2 * η ∧
      assocSqueeze η (1 / 2) = 3 / 4 ∧ assocSqueeze η (1 / 2 + 2 * η) = 3 / 4 + η ∧
      assocSqueeze η (1 - 4 * η) = 1 - 2 * η := by
  refine ⟨assocSqueeze_of_le hη hη' hη.le, assocSqueeze_of_ge hη hη' (by linarith), ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [assocSqueeze_of_mem_first hη hη' le_rfl (by linarith)]; ring
  · rw [assocSqueeze_of_mem_first hη hη' (by linarith) le_rfl]; ring
  · rw [assocSqueeze_of_mem_second hη hη' le_rfl (by linarith)]; ring
  · rw [assocSqueeze_of_mem_second hη hη' (by linarith) le_rfl]; ring
  · rw [assocSqueeze_of_mem_third hη hη' le_rfl (by linarith)]; ring
  · rw [assocSqueeze_of_mem_third hη hη' (by linarith) le_rfl]; ring

include hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR

/-- The moved `L` has only labelled points of `R`. -/
theorem assocMove_subset :
    labelledPointsU (assocMove L hη hη') ⊆ labelledPointsU R := by
  obtain ⟨r0, r1, r4, rq, rq', rh, rh', r4'⟩ := assocSqueeze_values hη hη'
  have mono := strictMono_assocSqueeze hη hη'
  rw [labelledPoints_assocMove, labelledPoints_of_isStacking hL, labelledPoints_of_isStacking h₁₂,
    labelledPoints_of_isStacking hR, labelledPoints_of_isStacking h₂₃]
  rintro _ ⟨_, ⟨_, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩
  ·
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (16 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT₁ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, lowerHalf_stripPoint, lowerHalf_stripPoint, movePoint_stripPoint]
      have e0 : 0 ≤ assocSqueeze η (v / 2 / 2) := r0 ▸ mono.monotone (by linarith [hh.1])
      have e1 : assocSqueeze η (v / 2 / 2) < 8 * η := r4 ▸ mono (by linarith)
      left
      refine ⟨stripPoint T₁.source k hk (2 * assocSqueeze η (v / 2 / 2)) s,
        bottomStrip_mem hT₁ k hk (by linarith) (by linarith) (by linarith) s, ?_⟩
      rw [lowerHalf_stripPoint]
      exact stripPoint_height_congr _ _ _ (by ring) _
    · left
      refine ⟨((x, y, v), a), hq, ?_⟩
      show ((x, y, v / 2), a) = ((x, y, assocSqueeze η (v / 2 / 2)), a)
      rw [assocSqueeze_of_mem_first hη hη' (by linarith) (by linarith [hh.2])]
      ring_nf
  ·
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (8 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT₂ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint, lowerHalf_stripPoint, movePoint_stripPoint]
      have e0 : 1 / 2 ≤ assocSqueeze η ((1 + v) / 2 / 2) := rq ▸ mono.monotone (by linarith [hh.1])
      have e1 : assocSqueeze η ((1 + v) / 2 / 2) < 1 / 2 + 2 * η := rq' ▸ mono (by linarith)
      right
      refine ⟨lowerHalf (stripPoint T₂.source k hk (4 * assocSqueeze η ((1 + v) / 2 / 2) - 2) s),
        Or.inl ⟨_, bottomStrip_mem hT₂ k hk (by linarith) (by linarith) (by linarith) s, rfl⟩, ?_⟩
      rw [lowerHalf_stripPoint, upperHalf_stripPoint]
      exact stripPoint_height_congr _ _ _ (by ring) _
    · right
      refine ⟨lowerHalf ((x, y, v), a), Or.inl ⟨_, hq, rfl⟩, ?_⟩
      show ((x, y, (1 + v / 2) / 2), a) = ((x, y, assocSqueeze η ((1 + v) / 2 / 2)), a)
      rw [assocSqueeze_of_mem_second hη hη' (by linarith) (by linarith [hh.2])]
      ring_nf
  ·
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (4 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT₃ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint, movePoint_stripPoint]
      have e0 : 3 / 4 ≤ assocSqueeze η ((1 + v) / 2) := rh ▸ mono.monotone (by linarith [hh.1])
      have e1 : assocSqueeze η ((1 + v) / 2) < 3 / 4 + η := rh' ▸ mono (by linarith)
      right
      refine ⟨upperHalf (stripPoint T₃.source k hk (4 * assocSqueeze η ((1 + v) / 2) - 3) s),
        Or.inr ⟨_, bottomStrip_mem hT₃ k hk (by linarith) (by linarith) (by linarith) s, rfl⟩, ?_⟩
      rw [upperHalf_stripPoint, upperHalf_stripPoint]
      exact stripPoint_height_congr _ _ _ (by ring) _
    rcases le_or_gt v (1 - 8 * η) with hC | hC
    · right
      refine ⟨upperHalf ((x, y, v), a), Or.inr ⟨_, hq, rfl⟩, ?_⟩
      show ((x, y, (1 + (1 + v) / 2) / 2), a) = ((x, y, assocSqueeze η ((1 + v) / 2)), a)
      rw [assocSqueeze_of_mem_third hη hη' (by linarith) (by linarith)]
    · obtain ⟨k, hk, s, hqe⟩ := mem_topStrip hT₃ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint, movePoint_stripPoint]
      have e0 : 1 - 2 * η < assocSqueeze η ((1 + v) / 2) := r4' ▸ mono (by linarith)
      have e1 : assocSqueeze η ((1 + v) / 2) ≤ 1 := r1 ▸ mono.monotone (by linarith [hh.2])
      right
      refine ⟨upperHalf (stripPoint T₃.target k hk (4 * assocSqueeze η ((1 + v) / 2) - 3) s),
        Or.inr ⟨_, topStrip_mem hT₃ k hk (by linarith) (by linarith) (by linarith) s, rfl⟩, ?_⟩
      rw [upperHalf_stripPoint, upperHalf_stripPoint]
      exact stripPoint_height_congr _ _ _ (by ring) _

/-- Every labelled point of `R` is a labelled point of the moved `L`. -/
theorem subset_assocMove :
    labelledPointsU R ⊆ labelledPointsU (assocMove L hη hη') := by
  obtain ⟨r0, r1, r4, rq, rq', rh, rh', r4'⟩ := assocSqueeze_values hη hη'
  rw [labelledPoints_assocMove, labelledPoints_of_isStacking hL, labelledPoints_of_isStacking h₁₂,
    labelledPoints_of_isStacking hR, labelledPoints_of_isStacking h₂₃]
  rintro _ (⟨q, hq, rfl⟩ | ⟨_, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩)
  ·
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (16 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT₁ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, lowerHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_assocSqueeze_eq (show (0 : ℝ) ≤ 4 * η by linarith)
        (show v / 2 ∈ Icc _ _ by rw [r0, r4]; constructor <;> linarith [hh.1])
      refine ⟨lowerHalf (lowerHalf (stripPoint T₁.source k hk (4 * h') s)),
        Or.inl ⟨_, Or.inl ⟨_, bottomStrip_mem hT₁ k hk (by linarith [hh'.1])
          (by linarith [hh'.2]) (by linarith [hh'.2]) s, rfl⟩, rfl⟩, ?_⟩
      rw [lowerHalf_stripPoint, lowerHalf_stripPoint, movePoint_stripPoint,
        show 4 * h' / 2 / 2 = h' by ring, hr]
    · refine ⟨lowerHalf (lowerHalf ((x, y, v), a)), Or.inl ⟨_, Or.inl ⟨_, hq, rfl⟩, rfl⟩, ?_⟩
      show ((x, y, assocSqueeze η (v / 2 / 2)), a) = ((x, y, v / 2), a)
      rw [assocSqueeze_of_mem_first hη hη' (by linarith) (by linarith [hh.2])]
      ring_nf
  ·
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (8 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT₂ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, lowerHalf_stripPoint, upperHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_assocSqueeze_eq (show (1 / 4 : ℝ) ≤ 1 / 4 + 2 * η by linarith)
        (show (1 + v / 2) / 2 ∈ Icc _ _ by rw [rq, rq']; constructor <;> linarith [hh.1])
      refine ⟨lowerHalf (upperHalf (stripPoint T₂.source k hk (4 * h' - 1) s)),
        Or.inl ⟨_, Or.inr ⟨_, bottomStrip_mem hT₂ k hk (by linarith [hh'.1])
          (by linarith [hh'.2]) (by linarith [hh'.2]) s, rfl⟩, rfl⟩, ?_⟩
      rw [upperHalf_stripPoint, lowerHalf_stripPoint, movePoint_stripPoint,
        show (1 + (4 * h' - 1)) / 2 / 2 = h' by ring, hr]
    · refine ⟨lowerHalf (upperHalf ((x, y, v), a)), Or.inl ⟨_, Or.inr ⟨_, hq, rfl⟩, rfl⟩, ?_⟩
      show ((x, y, assocSqueeze η ((1 + v) / 2 / 2)), a) = ((x, y, (1 + v / 2) / 2), a)
      rw [assocSqueeze_of_mem_second hη hη' (by linarith) (by linarith [hh.2])]
      ring_nf
  ·
    have hh := height_mem_Icc_of_mem hq
    obtain ⟨⟨x, y, v⟩, a⟩ := q
    dsimp only at hh
    rcases lt_or_ge v (4 * η) with hA | hA
    · obtain ⟨k, hk, s, hqe⟩ := mem_bottomStrip hT₃ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint, upperHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_assocSqueeze_eq (show (1 / 2 : ℝ) ≤ 1 / 2 + 2 * η by linarith)
        (show (1 + (1 + v) / 2) / 2 ∈ Icc _ _ by rw [rh, rh']; constructor <;> linarith [hh.1])
      refine ⟨upperHalf (stripPoint T₃.source k hk (2 * h' - 1) s),
        Or.inr ⟨_, bottomStrip_mem hT₃ k hk (by linarith [hh'.1])
          (by linarith [hh'.2]) (by linarith [hh'.2]) s, rfl⟩, ?_⟩
      rw [upperHalf_stripPoint, movePoint_stripPoint, show (1 + (2 * h' - 1)) / 2 = h' by ring, hr]
    rcases le_or_gt v (1 - 8 * η) with hC | hC
    · refine ⟨upperHalf ((x, y, v), a), Or.inr ⟨_, hq, rfl⟩, ?_⟩
      show ((x, y, assocSqueeze η ((1 + v) / 2)), a) = ((x, y, (1 + (1 + v) / 2) / 2), a)
      rw [assocSqueeze_of_mem_third hη hη' (by linarith) (by linarith)]
    · obtain ⟨k, hk, s, hqe⟩ := mem_topStrip hT₃ (by linarith) hq (by dsimp only; linarith)
      dsimp only at hqe
      rw [hqe, upperHalf_stripPoint, upperHalf_stripPoint]
      obtain ⟨h', hh', hr⟩ := exists_assocSqueeze_eq (show 1 - 4 * η ≤ 1 by linarith)
        (show (1 + (1 + v) / 2) / 2 ∈ Icc _ _ by
          rw [r4', r1]; constructor <;> linarith [hh.2])
      refine ⟨upperHalf (stripPoint T₃.target k hk (2 * h' - 1) s),
        Or.inr ⟨_, topStrip_mem hT₃ k hk (by linarith [hh'.1]) (by linarith [hh'.2])
          (by linarith [hh'.1]) s, rfl⟩, ?_⟩
      rw [upperHalf_stripPoint, movePoint_stripPoint, show (1 + (2 * h' - 1)) / 2 = h' by ring, hr]

/-- A flag of an annulus of the moved `L` is covered by flags of `R`: it is cut into the moved
squeezed flags of `T₁`, `T₂`, `T₃`, and each of these is a squeezed flag of `R` after a height map
that is the identity away from the planes. -/
theorem annuliCover_assocMove : AnnuliCover (assocMove L hη hη') R := by
  obtain ⟨r0, r1, r4, rq, rq', rh, rh', r4'⟩ := assocSqueeze_values hη hη'
  have mono := strictMono_assocSqueeze hη hη'
  have rc : Continuous (assocSqueeze η) := (contDiff_assocSqueeze η).continuous
  set r := assocSqueeze η with hrdef
  have hδ : 16 * η ≤ 1 / 2 := by linarith
  have hδε : 16 * η < 32 * η := by linarith
  have hε : 32 * η ≤ 1 / 2 := by linarith
  have g1m : Monotone fun h : ℝ => 2 * r (h / 2 / 2) := fun a b hab => by
    have := mono.monotone (show a / 2 / 2 ≤ b / 2 / 2 by linarith)
    linarith
  have g1c : Continuous fun h : ℝ => 2 * r (h / 2 / 2) :=
    continuous_const.mul (rc.comp ((continuous_id.div_const 2).div_const 2))
  have g10 : (fun h : ℝ => 2 * r (h / 2 / 2)) 0 = 0 := by
    show 2 * r (0 / 2 / 2) = 0
    rw [show (0 : ℝ) / 2 / 2 = 0 by norm_num, r0]
    ring
  have g11 : (fun h : ℝ => 2 * r (h / 2 / 2)) 1 = 1 := by
    show 2 * r (1 / 2 / 2) = 1
    rw [show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, rq]
    ring
  have g1i : ∀ h ∈ Icc (16 * η) (1 - 16 * η), (fun h : ℝ => 2 * r (h / 2 / 2)) h = h :=
    fun h hh => by
      show 2 * r (h / 2 / 2) = h
      rw [hrdef, assocSqueeze_of_mem_first hη hη' (by linarith [hh.1]) (by linarith [hh.2])]
      ring
  have g2m : Monotone fun h : ℝ => 4 * r ((1 + h) / 2 / 2) - 2 := fun a b hab => by
    have := mono.monotone (show (1 + a) / 2 / 2 ≤ (1 + b) / 2 / 2 by linarith)
    linarith
  have g2c : Continuous fun h : ℝ => 4 * r ((1 + h) / 2 / 2) - 2 :=
    (continuous_const.mul (rc.comp (((continuous_const.add continuous_id).div_const 2).div_const
      2))).sub continuous_const
  have g20 : (fun h : ℝ => 4 * r ((1 + h) / 2 / 2) - 2) 0 = 0 := by
    show 4 * r ((1 + 0) / 2 / 2) - 2 = 0
    rw [show ((1 : ℝ) + 0) / 2 / 2 = 1 / 4 by norm_num, rq]
    ring
  have g21 : (fun h : ℝ => 4 * r ((1 + h) / 2 / 2) - 2) 1 = 1 := by
    show 4 * r ((1 + 1) / 2 / 2) - 2 = 1
    rw [show ((1 : ℝ) + 1) / 2 / 2 = 1 / 2 by norm_num, rh]
    ring
  have g2i : ∀ h ∈ Icc (16 * η) (1 - 16 * η),
      (fun h : ℝ => 4 * r ((1 + h) / 2 / 2) - 2) h = h := fun h hh => by
    show 4 * r ((1 + h) / 2 / 2) - 2 = h
    rw [hrdef, assocSqueeze_of_mem_second hη hη' (by linarith [hh.1]) (by linarith [hh.2])]
    ring
  have g3m : Monotone fun h : ℝ => 4 * r ((1 + h) / 2) - 3 := fun a b hab => by
    have := mono.monotone (show (1 + a) / 2 ≤ (1 + b) / 2 by linarith)
    linarith
  have g3c : Continuous fun h : ℝ => 4 * r ((1 + h) / 2) - 3 :=
    (continuous_const.mul (rc.comp ((continuous_const.add continuous_id).div_const 2))).sub
      continuous_const
  have g30 : (fun h : ℝ => 4 * r ((1 + h) / 2) - 3) 0 = 0 := by
    show 4 * r ((1 + 0) / 2) - 3 = 0
    rw [show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num, rh]
    ring
  have g31 : (fun h : ℝ => 4 * r ((1 + h) / 2) - 3) 1 = 1 := by
    show 4 * r ((1 + 1) / 2) - 3 = 1
    rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, r1]
    ring
  have g3i : ∀ h ∈ Icc (16 * η) (1 - 16 * η),
      (fun h : ℝ => 4 * r ((1 + h) / 2) - 3) h = h := fun h hh => by
    show 4 * r ((1 + h) / 2) - 3 = h
    rw [hrdef, assocSqueeze_of_mem_third hη hη' (by linarith [hh.1]) (by linarith [hh.2])]
    ring
  intro j q hq
  obtain ⟨γ, hγ, rfl⟩ := hq
  have hLq : (L.toFun ∘ γ, L.label (.inr j)) ∈ ⋃ c, L.flagsOf c :=
    mem_iUnion.2 ⟨.inr j, γ, hγ, rfl⟩
  have c1 := (covers_of_isAssembledFrom hL hLq).map (vertMap r)
  refine c1.trans ?_
  rintro _ ⟨p', hp', rfl⟩
  rcases hp' with ⟨q₁₂, hq₁₂, rfl⟩ | ⟨q₃, hq₃, rfl⟩
  · have c2 := (covers_of_isAssembledFrom h₁₂ hq₁₂).map
      (fun p => vertMap r (p.1, p.2.1, p.2.2 / 2))
    refine c2.trans ?_
    rintro _ ⟨p'', hp'', rfl⟩
    rcases hp'' with ⟨q₁, hq₁, rfl⟩ | ⟨q₂, hq₂, rfl⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hq₁
      have hm := flagMap_vertMap_mem T₁ hδ g1m g1c g10 g11 g1i hT₁ hε hδε c hc
      have hR1 := hR.1 (Or.inl (mem_image_of_mem
        (flagMap fun p => (p.1, p.2.1, p.2.2 / 2)) (mem_iUnion.2 ⟨c, hm⟩)))
      apply covers_self
      convert hR1 using 1
      refine Prod.ext (funext fun u => ?_) rfl
      simp only [flagMap, Function.comp_apply, vertMap]
      ring_nf
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hq₂
      have hm := flagMap_vertMap_mem T₂ hδ g2m g2c g20 g21 g2i hT₂ hε hδε c hc
      have h23 := h₂₃.1 (Or.inl (mem_image_of_mem
        (flagMap fun p => (p.1, p.2.1, p.2.2 / 2)) (mem_iUnion.2 ⟨c, hm⟩)))
      have hR1 := hR.1 (Or.inr (mem_image_of_mem
        (flagMap fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) h23))
      apply covers_self
      convert hR1 using 1
      refine Prod.ext (funext fun u => ?_) rfl
      simp only [flagMap, Function.comp_apply, vertMap]
      ring_nf
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hq₃
    have hm := flagMap_vertMap_mem T₃ hδ g3m g3c g30 g31 g3i hT₃ hε hδε c hc
    have h23 := h₂₃.1 (Or.inr (mem_image_of_mem
      (flagMap fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) (mem_iUnion.2 ⟨c, hm⟩)))
    have hR1 := hR.1 (Or.inr (mem_image_of_mem
      (flagMap fun p => (p.1, p.2.1, (1 + p.2.2) / 2)) h23))
    apply covers_self
    convert hR1 using 1
    refine Prod.ext (funext fun u => ?_) rfl
    simp only [flagMap, Function.comp_apply, vertMap]
    ring_nf

end Assoc

/-- **Associativity of stacking up to isotopy.** If `T₁₂` stacks `T₁` and `T₂`, `L` stacks `T₁₂`
and `T₃`, `T₂₃` stacks `T₂` and `T₃`, and `R` stacks `T₁` and `T₂₃`, all with the ends of the
outer factors, then `L` and `R` are isotopic. -/
theorem IsStacking.assoc {T₁ T₂ T₃ T₁₂ T₂₃ L R : RibbonTangle Lab}
    (_hs₁₂ : T₁₂.source = T₁.source) (_ht₁₂ : T₁₂.target = T₂.target)
    (_hs₂₃ : T₂₃.source = T₂.source) (_ht₂₃ : T₂₃.target = T₃.target)
    (hsL : L.source = T₁.source) (htL : L.target = T₃.target)
    (hsR : R.source = T₁.source) (htR : R.target = T₃.target)
    (h₁₂ : T₁.IsStacking T₂ T₁₂) (hL : T₁₂.IsStacking T₃ L) (h₂₃ : T₂.IsStacking T₃ T₂₃)
    (hR : T₁.IsStacking T₂₃ R) : L.Isotopic R := by
  obtain ⟨ε₁, h1⟩ := exists_straightAt T₁
  obtain ⟨ε₂, h2⟩ := exists_straightAt T₂
  obtain ⟨ε₃, h3⟩ := exists_straightAt T₃
  have e1 := h1.1
  have e2 := h2.1
  have e3 := h3.1
  set ε := min (min ε₁ ε₂) (min ε₃ (1 / 2)) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hη : 0 < ε / 32 := by positivity
  have hη' : ε / 32 ≤ 1 / 64 := by linarith
  have hT₁ : StraightAt T₁ (32 * (ε / 32)) := h1.mono (by positivity) (by linarith)
  have hT₂ : StraightAt T₂ (32 * (ε / 32)) := h2.mono (by positivity) (by linarith)
  have hT₃ : StraightAt T₃ (32 * (ε / 32)) := h3.mono (by positivity) (by linarith)
  have hXR : (assocMove L hη hη').Isotopic R :=
    isotopic_of_labelledPoints_eq_cov
      (assocMove_subset hη hη' hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR)
      (subset_assocMove hη hη' hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR)
      (annuliCover_assocMove hη hη' hT₁ hT₂ hT₃ h₁₂ hL h₂₃ hR)
      (hsL.trans hsR.symm) (htL.trans htR.symm)
  exact isotopic_trans (isotopic_assocMove L hη hη') hXR

end TangleStacking
