import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Band
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Chords
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.LevelDisc
import Canon.Other.Proofs.Lemmas.Topology.Plane.InterleavedPhases

/-!
# Chords of a pocket do not cross

Where the closure of a pocket comes to the edge or the sheet, each chord gives a phase, which is
`-1` on the chord and crosses at its ends on the rim of the piece. The phases extend over the discs
at small levels of the pocket. So the ends of two chords do not interleave on the rim of the piece,
and no connected part of the band comes to the piece on both sides of a chord.

## Main results

* `Canon.Sutured.Frame.IsPocket.not_interleaved_chords`
* `Canon.Sutured.Frame.IsPocket.not_connected_across_chord`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame.IsPocket

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]
  {O : Set N} {P : Piece N} {φ : N → ℂ} {F : Frame O P} {z : N} {s σ : ℝ} {R : Set N}

/-- A height that is negative on the band, zero on the chords and positive on the patches. -/
private def level (P : Piece N) (φ : N → ℂ) (y : N) : ℝ :=
  P.height y - (|(φ y).im| + max (-(φ y).re) 0)

/-- The phase of an indicator of chords. -/
private def phase (P : Piece N) (φ : N → ℂ) (χ : N → ℝ) (y : N) : ℂ :=
  ⟨1 - 2 * χ y, level P φ y⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
private theorem continuous_level (hφc : Continuous φ) : Continuous (level P φ) :=
  P.continuous_height.sub ((Complex.continuous_im.comp hφc).abs.add
    ((Complex.continuous_re.comp hφc).neg.max continuous_const))

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
private theorem continuous_phase (hφc : Continuous φ) {χ : N → ℝ} (hχ : Continuous χ) :
    Continuous (phase P φ χ) := by
  have : phase P φ χ = fun y =>
      ((1 - 2 * χ y : ℝ) : ℂ) + (level P φ y : ℂ) * Complex.I := funext fun y => by
    apply Complex.ext <;> simp [phase]
  rw [this]
  exact (Complex.continuous_ofReal.comp (continuous_const.sub (hχ.const_mul 2))).add
    ((Complex.continuous_ofReal.comp (continuous_level hφc)).mul continuous_const)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
private theorem level_eq_zero_iff (hφ : P.IsSheet φ) {y : N}
    (hy : y ∈ P.edge ∪ φ ⁻¹' {1}) : level P φ y = 0 ↔ y ∈ P.edge ∧ φ y = 1 := by
  constructor
  · intro h
    rcases hy with hy | hy
    · rw [level, show P.height y = 0 from hy, zero_sub, neg_eq_zero] at h
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_right _ _)).1 h
      refine ⟨hy, hφ.eq_one_of_im_eq_zero (le_of_eq (Eq.symm hy)) (abs_eq_zero.1 h1) ?_⟩
      linarith [le_max_left (-(φ y).re) 0]
    · refine ⟨?_, hy⟩
      show P.height y = 0
      simpa [level, show φ y = 1 from hy] using h
  · rintro ⟨h0, h1⟩
    simp [level, h1, show P.height y = 0 from h0]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
private theorem level_neg_of_edge (hφ : P.IsSheet φ) {y : N} (h0 : y ∈ P.edge) (h1 : φ y ≠ 1) :
    level P φ y < 0 := by
  refine lt_of_le_of_ne ?_ fun h => h1 ((level_eq_zero_iff hφ (.inl h0)).1 h).2
  rw [level, show P.height y = 0 from h0, zero_sub, neg_nonpos]
  positivity

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
private theorem level_eq_height {y : N} (h1 : φ y = 1) : level P φ y = P.height y := by
  simp [level, h1]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
private theorem exp_arg_eq_pi_iff {χ : N → ℝ} {y : N} :
    Circle.exp (phase P φ χ y).arg = Circle.exp π ↔ 1 / 2 < χ y ∧ level P φ y = 0 := by
  have h : Circle.exp (phase P φ χ y).arg = Circle.exp π ↔ (phase P φ χ y).arg = π :=
    ⟨fun h => Circle.exp_eq_exp.1 h |>.elim fun k hk => by
      have := Complex.neg_pi_lt_arg (phase P φ χ y)
      have := Complex.arg_le_pi (phase P φ χ y)
      have hπ := Real.pi_pos
      rcases lt_trichotomy k 0 with hk0 | rfl | hk0
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
        nlinarith
      · simpa using hk
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith, fun h => by rw [h]⟩
  rw [h, Complex.arg_eq_pi_iff]
  constructor
  · rintro ⟨hre, him⟩
    exact ⟨by simp only [phase] at hre; linarith, him⟩
  · rintro ⟨hre, him⟩
    exact ⟨by simp only [phase]; linarith, him⟩

variable (h : F.IsPocket φ z s σ R) (hφ : P.IsSheet φ)
include h hφ

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A component of the chords is cut off from finitely many other points by an indicator. -/
private theorem exists_indicator [TopologicalSpace.MetrizableSpace N] {x : N}
    (hx : x ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1}) {V : Set N} (hV : V.Finite)
    (hVT : V ⊆ closure R ∩ P.edge ∩ φ ⁻¹' {1})
    (hxV : Disjoint (connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1}) x) V) :
    ∃ χ : N → ℝ, Continuous χ ∧ (∀ y ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1}, χ y = 0 ∨ χ y = 1) ∧
      (∀ y ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1}) x, χ y = 1) ∧
      ∀ y ∈ V, χ y = 0 := by
  set T := closure R ∩ P.edge ∩ φ ⁻¹' {1}
  have hTc : IsCompact T := (h.isCompact_closure.inter_right
    (isClosed_eq P.continuous_height continuous_const)).inter_right
    (isClosed_singleton.preimage hφ.contMDiff.continuous)
  have := isCompact_iff_compactSpace.1 hTc
  set x' : T := ⟨x, hx⟩
  have hsep : ∀ v ∈ V, ∃ Z : Set T, IsClopen Z ∧ x' ∈ Z ∧ ∀ hv : v ∈ T, ⟨v, hv⟩ ∉ Z := by
    intro v hv
    have hn : (⟨v, hVT hv⟩ : T) ∉ connectedComponent x' := fun hm =>
      disjoint_left.1 hxV ((connectedComponentIn_eq_image hx).ge ⟨_, hm, rfl⟩) hv
    rw [connectedComponent_eq_iInter_isClopen] at hn
    simp only [mem_iInter, not_forall] at hn
    obtain ⟨⟨Z, hZ, hxZ⟩, hvZ⟩ := hn
    exact ⟨Z, hZ, hxZ, fun _ => hvZ⟩
  choose! Z hZ hxZ hvZ using hsep
  set T₁ : Set T := ⋂ v ∈ V, Z v
  have h1 : IsClopen T₁ := hV.isClopen_biInter hZ
  have hsub : connectedComponent x' ⊆ T₁ :=
    h1.connectedComponent_subset (mem_iInter₂.2 hxZ)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
    (hTc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1.compl.isClosed)
    (hTc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ h1.isClosed)
    ((disjoint_image_iff Subtype.val_injective).2 disjoint_compl_left)
  refine ⟨f, f.continuous, fun y hy => ?_, fun y hy => ?_, fun v hv => ?_⟩
  · by_cases hyT : (⟨y, hy⟩ : T) ∈ T₁
    · exact .inr (hf1 ⟨_, hyT, rfl⟩)
    · exact .inl (hf0 ⟨_, hyT, rfl⟩)
  · obtain ⟨y', hy', rfl⟩ := (connectedComponentIn_eq_image hx).le hy
    exact hf1 ⟨y', hsub hy', rfl⟩
  · exact hf0 ⟨⟨v, hVT hv⟩, fun hm => hvZ v hv _ (mem_iInter₂.1 hm v hv), rfl⟩

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] h in
/-- The phase of an indicator does not vanish where the pocket comes to the edge or the sheet. -/
private theorem phase_ne_zero {χ : N → ℝ}
    (hχ : ∀ y ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1}, χ y = 0 ∨ χ y = 1) {y : N}
    (hy : y ∈ closure R ∩ (P.edge ∪ φ ⁻¹' {1})) : phase P φ χ y ≠ 0 := fun e => by
  obtain ⟨h0, h1⟩ := (level_eq_zero_iff hφ hy.2).1 (congrArg Complex.im e)
  have := congrArg Complex.re e
  rcases hχ y ⟨⟨hy.1, h0⟩, h1⟩ with hc | hc <;> norm_num [phase, hc] at this

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- Near the rim the piece reads the rims of the discs at small levels with no continuous angle. -/
private theorem eventually_rim_param [SimplyConnectedSpace N] {q : ℂ → N} (hq : IsDiscMap q)
    (hqc : q '' closedBall 0 1 = closure (F.openPiece φ z))
    (hqb : q '' ball 0 1 = F.openPiece φ z) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {U : Set N}
    (hU : IsOpen U) (hSU : closure R ∩ (P.edge ∪ φ ⁻¹' {1}) ⊆ U) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), closure R ∩ {y | P.cutHeight φ δ y = 0} ⊆ U ∧
      ∀ g D : ℂ → N, IsDiscMap g →
        g '' closedBall 0 1 = F.openPiece φ z ∩ {y | 0 ≤ P.cutHeight φ δ y} →
        g '' sphere 0 1 = F.openPiece φ z ∩ {y | P.cutHeight φ δ y = 0} →
        IsDiscMap D → D '' sphere 0 1 = g '' sphere 0 1 →
        ∃ ρ : ℂ → ℂ, ContinuousOn ρ (sphere 0 1) ∧
          (∀ w ∈ sphere (0 : ℂ) 1, ‖ρ w‖ ∈ Icc r 1) ∧
          (¬ ∃ L : ℂ → ℝ, ContinuousOn L (sphere 0 1) ∧
            ∀ w ∈ sphere (0 : ℂ) 1, Circle.exp (L w) = Circle.exp (ρ w).arg) ∧
          ∀ w ∈ sphere (0 : ℂ) 1, q (ρ w) = D w := by
  have hφc := hφ.contMDiff.continuous
  set u : N → ℝ := fun y => Piece.cutGauge φ y * P.height y
  have hu : Continuous u :=
    (Complex.continuous_normSq.comp (hφc.sub continuous_const)).mul P.continuous_height
  have hsmall : ∀ C : Set N, IsCompact C → (∀ y ∈ C, 0 < u y) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ C, δ < u y := fun C hC hCp => by
    obtain ⟨c, hc, hle⟩ := hC.exists_forall_le' hu.continuousOn hCp
    filter_upwards [Ioo_mem_nhdsGT hc] with δ hδ y hy
    exact hδ.2.trans_le (hle y hy)
  have hrb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  have hpos' : ∀ y ∈ q '' closedBall 0 r, 0 < u y := fun y hy =>
    (F.openPiece_subset φ z (hqb.subset (image_mono hrb hy))).2
  have hRs : closure R ⊆ P.side := closure_minimal
    (fun v hv => (Piece.pos_of_mem_openCut (h.subset hv).1).le)
    (isClosed_le continuous_const P.continuous_height)
  filter_upwards [hsmall _ ((isCompact_closedBall _ _).image_of_continuousOn
      (hq.continuousOn.mono (closedBall_subset_closedBall hr.2.le))) hpos',
    hsmall _ (h.isCompact_closure.diff hU) fun y hy => (mul_pos_iff_of_pos_left
      (Complex.normSq_pos.2 (sub_ne_zero.2 fun h1 => hy.2 (hSU ⟨hy.1, .inr h1⟩)))).2
      ((hRs hy.1).lt_of_ne fun h0 => hy.2 (hSU ⟨hy.1, .inl h0.symm⟩))] with δ hδr hδU
  refine ⟨fun y hy => by_contra fun hyU => (hδU y ⟨hy.1, hyU⟩).ne (sub_eq_zero.1 hy.2).symm,
    fun g D hg hgi hgs hD hDs => ?_⟩
  set Q := invFunOn q (closedBall (0 : ℂ) 1)
  have hKq : F.openPiece φ z ⊆ q '' closedBall 0 1 := hqc.symm ▸ subset_closure
  have hQc : ContinuousOn Q (q '' closedBall 0 1) :=
    continuousOn_invFunOn (isCompact_closedBall _ _) hq.continuousOn hq.injOn
  have hDK : ∀ w ∈ sphere (0 : ℂ) 1, D w ∈ F.openPiece φ z ∧ P.cutHeight φ δ (D w) = 0 :=
    fun w hw => hgs.subset (hDs.subset (mem_image_of_mem D hw))
  have hgK : MapsTo g (closedBall 0 1) (q '' closedBall 0 1) := fun w hw =>
    hKq (hgi.subset (mem_image_of_mem g hw)).1
  have hqQ : ∀ y ∈ q '' closedBall 0 1, q (Q y) = y := fun y hy => invFunOn_eq hy
  refine ⟨Q ∘ D, hQc.comp (hD.continuousOn.mono sphere_subset_closedBall)
    fun w hw => hKq (hDK w hw).1, fun w hw => ?_, ?_, fun w hw => hqQ _ (hKq (hDK w hw).1)⟩
  · obtain ⟨hDw, hD0⟩ := hDK w hw
    refine ⟨not_lt.1 fun hlt => ?_, mem_closedBall_zero_iff.1 (invFunOn_mem (hKq hDw))⟩
    exact (hδr (D w) ⟨Q (D w), mem_closedBall_zero_iff.2 hlt.le, hqQ _ (hKq hDw)⟩).ne
      (sub_eq_zero.1 hD0).symm
  -- the rim of the piece at the level goes round the origin, and so does that of the disc
  rintro ⟨L, hL, hLe⟩
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) r := mem_closedBall_self hr.1.le
  have hq0 : q 0 ∈ g '' ball 0 1 := by
    have hδ0 := hδr _ (mem_image_of_mem q h0)
    have hK0 : q 0 ∈ F.openPiece φ z := hqb.subset (mem_image_of_mem q (hrb h0))
    have hgm : q 0 ∈ g '' closedBall 0 1 := hgi.ge ⟨hK0, sub_nonneg.2 hδ0.le⟩
    rw [← ball_union_sphere, image_union] at hgm
    exact hgm.resolve_right fun hs => hδ0.ne (sub_eq_zero.1 (hgs.subset hs).2).symm
  obtain ⟨w₀, hw₀, hw₀e⟩ := hq0
  have hp : IsDiscMap (Q ∘ g) := ⟨hQc.comp hg.continuousOn hgK, fun v hv w hw hvw =>
    hg.injOn hv hw (by rw [← hqQ _ (hgK hv), ← hqQ _ (hgK hw)]; exact congrArg q hvw)⟩
  refine not_exists_angle_of_isDiscMap hp ⟨w₀, hw₀, ?_⟩ ⟨L ∘ invFunOn D (closedBall 0 1) ∘ g,
    hL.comp ?_ fun v hv => ?_, fun v hv => ?_⟩
  · show Q (g w₀) = 0
    rw [hw₀e]
    exact hq.injOn.leftInvOn_invFunOn (mem_closedBall_self zero_le_one)
  · exact (continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn hD.injOn).comp
      (hg.continuousOn.mono sphere_subset_closedBall)
      fun v hv => image_mono sphere_subset_closedBall (hDs.ge (mem_image_of_mem g hv))
  all_goals
    obtain ⟨w, hw, hwe⟩ := hDs.ge (mem_image_of_mem g hv)
    have he : invFunOn D (closedBall 0 1) (g v) = w :=
      hwe ▸ hD.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hw)
  · exact (congrArg (· ∈ sphere (0 : ℂ) 1) he).mpr hw
  · simp only [comp_apply, he, hLe w hw]
    rw [hwe]

omit h hφ [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] [IsManifold (𝓡 3) ∞ N]
  [SigmaCompactSpace N] in
/-- Near the rim of a disc an open set round points of it holds the radii. -/
private theorem eventually_radius {q : ℂ → N} (hq : IsDiscMap q) {U : Set N} (hU : IsOpen U)
    {S : Set ℂ} (hS : IsClosed S) (hSU : q '' (S ∩ sphere 0 1) ⊆ U) :
    ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ w ∈ S, ‖w‖ ≤ 1 → r ≤ ‖w‖ → q w ∈ U := by
  set C := (closedBall (0 : ℂ) 1 ∩ S) ∩ q ⁻¹' Uᶜ
  have hC : IsCompact C := ((isCompact_closedBall _ _).inter_right hS).of_isClosed_subset
    ((hq.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed
      (isClosed_closedBall.inter hS) hU.isClosed_compl) inter_subset_left
  obtain ⟨c, hc, hle⟩ := hC.exists_forall_le' (f := fun w => 1 - ‖w‖) (a := 0) (by fun_prop)
    fun w hw => sub_pos.2 <| (mem_closedBall_zero_iff.1 hw.1.1).lt_of_ne fun h1 =>
      hw.2 (hSU (mem_image_of_mem q ⟨hw.1.2, mem_sphere_zero_iff_norm.2 h1⟩))
  filter_upwards [Ioo_mem_nhdsLT (show 1 - c < 1 by linarith)] with r hr w hwS hw1 hwr
  by_contra hwU
  linarith [hle w ⟨⟨mem_closedBall_zero_iff.2 hw1, hwS⟩, hwU⟩, hr.1]

omit hφ [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] h in
private theorem exp_arg_im (χ : N → ℝ) {y : N} :
    (Circle.exp (phase P φ χ y).arg : ℂ).im = level P φ y / ‖phase P φ χ y‖ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Complex.sin_arg]
  rfl

variable (hpos : F.IsTransversal φ) {n : ℕ} {arc part : Fin n → Set N}
  (A : F.HasOuterParts φ z arc part) {q : ℂ → N} {α β : Fin n → ℝ}
  (hC : CircleArcsData (fun t => q (anglePoint t)) α β)
  (hq : IsDiscMap q) (hqc : q '' closedBall 0 1 = closure (F.openPiece φ z))
  (hqb : q '' ball 0 1 = F.openPiece φ z)
  (hqs : q '' sphere 0 1 = closure (F.openPiece φ z) ∩ (P.edge ∪ φ ⁻¹' {1}))
  (hk : ∀ k, (fun t => q (anglePoint t)) '' Icc (α k) (β k) = arc k ∧
    ({q (anglePoint (α k)), q (anglePoint (β k))} : Set N) = arc k ∩ P.edge)
include A hC hqs hk

omit [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] h in
/-- At an end of an arc the height that vanishes on the chords changes sign. -/
private theorem exists_crossing {t₀ : ℝ}
    (ht₀ : q (anglePoint t₀) ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1})) :
    ∃ ε : ℝ, ∀ᶠ t in 𝓝 t₀, t ≠ t₀ → 0 < ε * (t - t₀) * level P φ (q (anglePoint t)) := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (A.iUnion_arc.subset ⟨ht₀.1, ht₀.2.2⟩)
  have hje : q (anglePoint t₀) ∈ arc j ∩ P.edge := ⟨hj, ht₀.2.1⟩
  rw [← (hk j).2] at hje
  obtain ⟨e, he, hte⟩ : ∃ e, (e = α j ∨ e = β j) ∧ q (anglePoint t₀) = q (anglePoint e) := by
    rcases hje with hje | hje
    exacts [⟨_, .inl rfl, hje⟩, ⟨_, .inr rfl, hje⟩]
  obtain ⟨m, hm⟩ := hC.eq_iff t₀ e hte
  have hlt := hC.lt j
  -- inside the arc it is positive
  have hin : ∀ t ∈ Ioo (α j) (β j), 0 < level P φ (q (anglePoint t)) := fun t ht => by
    have hmem : q (anglePoint t) ∈ arc j :=
      (hk j).1.subset (mem_image_of_mem _ (Ioo_subset_Icc_self ht))
    rw [level_eq_height (A.eq_one_of_mem_arc hmem)]
    refine ((A.part_subset_discSet j (A.arc_subset_part j hmem)).1.1).lt_of_ne fun h0 => ?_
    have hp : q (anglePoint t) ∈ arc j ∩ P.edge := ⟨hmem, h0.symm⟩
    rw [← (hk j).2] at hp
    have hex : q (anglePoint t) ∈ (fun t => q (anglePoint t)) '' Ioo (α j) (β j) :=
      mem_image_of_mem _ ht
    rcases hp with hp | hp
    · exact hC.notMem_open_of_end (j := j) (.inl rfl) j (hp ▸ hex)
    · exact hC.notMem_open_of_end (j := j) (.inr rfl) j (hp ▸ hex)
  -- near it off the arc it is negative
  have hout : ∀ᶠ t in 𝓝 e, t ∈ Ioo (β j - 2 * π) (α j) ∨ t ∈ Ioo (β j) (α j + 2 * π) →
      level P φ (q (anglePoint t)) < 0 := by
    have hother : ∀ᶠ t in 𝓝 e, ∀ k, k ≠ j → q (anglePoint t) ∉ arc k := eventually_all.2 fun k => by
      by_cases hkj : k = j
      · exact Eventually.of_forall fun t h' => absurd hkj h'
      have hcl : IsClosed (arc k) := (hk k).1 ▸ (isCompact_Icc.image hC.continuous).isClosed
      have he' : q (anglePoint e) ∉ arc k := fun hm' => disjoint_left.1
        ((A.disjoint hkj).mono (A.arc_subset_part k) (A.arc_subset_part j)) hm' (hte ▸ hj)
      filter_upwards [hC.continuous.continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds he')] with t ht _
      exact ht
    filter_upwards [hother] with t ht hwin
    have hnj : q (anglePoint t) ∉ arc j := fun hm' => by
      obtain ⟨r, hr, hre⟩ := (hk j).1.ge hm'
      rcases hwin with hw | hw
      · linarith [hC.injective_window (w := t) (s := r) (t := t)
          ⟨by linarith [hr.1, hw.2], by linarith [hr.2, hw.1]⟩
          ⟨le_rfl, by linarith [Real.two_pi_pos]⟩ hre, hr.1, hw.2]
      · linarith [hC.injective_window (w := α j) (s := r) (t := t)
          ⟨hr.1, by linarith [hr.2]⟩ ⟨by linarith [hw.1], hw.2⟩ hre, hr.2, hw.1]
    have hmem := hqs.subset
      (mem_image_of_mem q (mem_sphere_zero_iff_norm.2 (norm_anglePoint t)))
    have h1 : φ (q (anglePoint t)) ≠ 1 := fun h1 => by
      obtain ⟨k, hk'⟩ := mem_iUnion.1 (A.iUnion_arc.subset ⟨hmem.1, h1⟩)
      exact (em (k = j)).elim (fun e' => hnj (e' ▸ hk')) fun hne => ht k hne hk'
    exact level_neg_of_edge hφ (hmem.2.resolve_right h1) h1
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∀ᶠ t in 𝓝 e, t ≠ e →
      0 < ε * (t - e) * level P φ (q (anglePoint t)) := by
    rcases he with rfl | rfl
    · refine ⟨1, ?_⟩
      filter_upwards [hout, Ioo_mem_nhds (show β j - 2 * π < α j by linarith) hlt.1]
        with t ht hw hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · nlinarith [ht (.inl ⟨hw.1, hl⟩)]
      · nlinarith [hin t ⟨hl, hw.2⟩]
    · refine ⟨-1, ?_⟩
      filter_upwards [hout, Ioo_mem_nhds hlt.1 hlt.2] with t ht hw hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · nlinarith [hin t ⟨hw.1, hl⟩]
      · nlinarith [ht (.inr ⟨hl, hw.2⟩)]
  refine ⟨ε, (((continuous_sub_right (m * (2 * π))).tendsto' t₀ e (by linarith)).eventually hε).mono
    fun t ht hne => ?_⟩
  have := ht fun e' => hne (by linarith)
  rw [show q (anglePoint (t - m * (2 * π))) = q (anglePoint t) from by
    rw [← hC.shift (t - m * (2 * π)) m, sub_add_cancel],
    show t - m * (2 * π) - e = t - t₀ by linarith] at this
  exact this

variable [SimplyConnectedSpace N]
  (hN : IsOrientableManifold 3 N) (hE : IsConnected P.edge) (hm : P.MeetsEdge φ)
  (hinc : ∀ a : {y | 0 < P.height y ∧ φ y = 1}, Injective (FundamentalGroup.map
    (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
      C({y | 0 < P.height y ∧ φ y = 1}, {y | 0 < P.height y})) a))
  (hchild : ∀ P', P.IsChild φ P' → P'.IsTaut ∧ P'.sutures.Nonempty)
include hpos hq hqc hm hinc

omit hC hq hqc in
/-- The ends of a chord on the rim are the only ends with a `-1` phase there. -/
private theorem exists_chord_indicator {a c : ℝ}
    (hac : q (anglePoint a) ≠ q (anglePoint c))
    (ha : q (anglePoint a) ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}))
    (hc : q (anglePoint c) ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1})
      (q (anglePoint a))) :
    ∃ χ : N → ℝ, Continuous χ ∧ (∀ y ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1}, χ y = 0 ∨ χ y = 1) ∧
      (∀ y ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1}) (q (anglePoint a)), χ y = 1) ∧
      ∀ t, (1 / 2 < χ (q (anglePoint t)) ∧ level P φ (q (anglePoint t)) = 0) ↔
        q (anglePoint t) = q (anglePoint a) ∨ q (anglePoint t) = q (anglePoint c) := by
  have := Manifold.metrizableSpace (𝓡 3) N
  have hs : ∀ t, q (anglePoint t) ∈ closure (F.openPiece φ z) ∩ (P.edge ∪ φ ⁻¹' {1}) := fun t =>
    hqs.subset (mem_image_of_mem q (mem_sphere_zero_iff_norm.2 (norm_anglePoint t)))
  obtain ⟨y, hy, hyne, hcomp, -, -⟩ := h.exists_chord hφ hpos A hm hinc ha
  have hcy : q (anglePoint c) = y := ((hcomp.subset ⟨hc, (hs c).1⟩).resolve_left hac.symm)
  set T := closure R ∩ P.edge ∩ φ ⁻¹' {1}
  set V := (closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1})) \ {q (anglePoint a), y}
  have hV : V.Finite := by
    refine ((finite_iUnion fun k => ((finite_singleton (q (anglePoint (β k)))).insert
      (q (anglePoint (α k))))).subset fun v hv => ?_)
    obtain ⟨k, hk'⟩ := mem_iUnion.1 (A.iUnion_arc.subset ⟨hv.1.1, hv.1.2.2⟩)
    exact mem_iUnion_of_mem k ((hk k).2.ge ⟨hk', hv.1.2.1⟩)
  have hKT : ∀ v ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}), v ∈ T := fun v hv =>
    ⟨⟨h.closure_piece_subset hφ hv.1, hv.2.1⟩, hv.2.2⟩
  obtain ⟨χ, hχ, hχT, hχ1, hχ0⟩ := h.exists_indicator hφ (hKT _ ha) hV (fun v hv => hKT v hv.1)
    (disjoint_left.2 fun v hv hvV => hvV.2 (hcomp.subset ⟨hv, hvV.1.1⟩))
  refine ⟨χ, hχ, hχT, hχ1, fun t => ⟨fun ⟨hχt, ht0⟩ => ?_, fun ht => ?_⟩⟩
  · obtain ⟨he, h1⟩ := (level_eq_zero_iff hφ (hs t).2).1 ht0
    by_contra! hne
    rw [hχ0 _ ⟨⟨(hs t).1, he, h1⟩, fun hm' => hm'.elim hne.1 fun e => hne.2 (e.trans hcy.symm)⟩]
      at hχt
    norm_num at hχt
  · have hmem : q (anglePoint t) ∈ connectedComponentIn T (q (anglePoint a)) := by
      rcases ht with ht | ht <;> rw [ht]
      exacts [mem_connectedComponentIn (hKT _ ha), hc]
    have hT := connectedComponentIn_subset _ _ hmem
    exact ⟨by rw [hχ1 _ hmem]; norm_num, (level_eq_zero_iff hφ (.inl hT.1.2)).2 ⟨hT.1.2, hT.2⟩⟩

omit hm hinc hqc hpos hq [SimplyConnectedSpace N] [SigmaCompactSpace N] in
/-- On the rim the phase of a chord is `-1` at two angles, where it crosses. -/
private theorem phase_rim {χ : N → ℝ}
    (hχT : ∀ y ∈ closure R ∩ P.edge ∩ φ ⁻¹' {1}, χ y = 0 ∨ χ y = 1) {a c : ℝ} (hac : a < c)
    (hca : c < a + 2 * π)
    (ha : q (anglePoint a) ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}))
    (hχ : ∀ t, (1 / 2 < χ (q (anglePoint t)) ∧ level P φ (q (anglePoint t)) = 0) ↔
      q (anglePoint t) = q (anglePoint a) ∨ q (anglePoint t) = q (anglePoint c)) :
    let g := fun w => Circle.exp (phase P φ χ (q w)).arg
    g (Circle.exp a) = Circle.exp π ∧ g (Circle.exp c) = Circle.exp π ∧
      (∀ t ∈ Ioo a c ∪ Ioo c (a + 2 * π), g (Circle.exp t) ≠ Circle.exp π) ∧
      ∃ ε : ℝ, ∀ᶠ t in 𝓝 a, t ≠ a → 0 < ε * (t - a) * (g (Circle.exp t) : ℂ).im := by
  have hap : ∀ t : ℝ, (Circle.exp t : ℂ) = anglePoint t := fun t => Circle.coe_exp t
  simp only [exp_arg_eq_pi_iff, exp_arg_im, ne_eq]
  simp only [hap, hχ]
  refine ⟨by simp, by simp, fun t ht ht' => ?_, ?_⟩
  · rcases ht with ht | ht <;> rcases ht' with e | e
    · exact ht.1.ne' (hC.injective_window (w := a) ⟨ht.1.le, by linarith [ht.2]⟩
        ⟨le_rfl, by linarith⟩ e)
    · exact ht.2.ne (hC.injective_window (w := a) ⟨ht.1.le, by linarith [ht.2]⟩
        ⟨hac.le, hca⟩ e)
    · linarith [ht.1, hC.injective_window (w := a) ⟨by linarith [ht.1], ht.2⟩
        ⟨le_rfl, by linarith⟩ e]
    · exact ht.1.ne' (hC.injective_window (w := a) ⟨by linarith [ht.1], ht.2⟩
        ⟨hac.le, hca⟩ e)
  obtain ⟨ε, hε⟩ := exists_crossing hφ A hC hqs hk ha
  refine ⟨ε, hε.mono fun t ht hne => ?_⟩
  have hmem := hqs.subset (mem_image_of_mem q (mem_sphere_zero_iff_norm.2 (norm_anglePoint t)))
  rw [← mul_div_assoc]
  exact div_pos (ht hne) (norm_pos_iff.2
    (phase_ne_zero hφ hχT ⟨h.closure_piece_subset hφ hmem.1, hmem.2⟩))

include hN hE hchild hqb

/-- The ends of two chords do not interleave on the rim of the piece. -/
theorem not_interleaved_chords {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hda : d < a + 2 * π)
    (ha : q (anglePoint a) ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}))
    (hb : q (anglePoint b) ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}))
    (hc : q (anglePoint c) ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1})
      (q (anglePoint a)))
    (hd' : q (anglePoint d) ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1})
      (q (anglePoint b))) :
    False := by
  have hφc := hφ.contMDiff.continuous
  have hw : ∀ {x y}, x ∈ Ico a (a + 2 * π) → y ∈ Ico a (a + 2 * π) → x ≠ y →
      q (anglePoint x) ≠ q (anglePoint y) := fun hx hy hne e => hne (hC.injective_window hx hy e)
  obtain ⟨χ₁, hχ₁, hT₁, hone₁, hrim₁⟩ := h.exists_chord_indicator hφ hpos A hqs hk hm
    hinc (hw ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)) ha hc
  obtain ⟨χ, hχ, hT, hone, hrim⟩ := h.exists_chord_indicator hφ hpos A hqs hk hm
    hinc (hw ⟨hab.le, by linarith⟩ ⟨by linarith, hda⟩ (by linarith)) hb hd'
  set T := closure R ∩ P.edge ∩ φ ⁻¹' {1}
  have hbT : q (anglePoint b) ∈ T := connectedComponentIn_nonempty_iff.1 ⟨_, hd'⟩
  -- the second chord is off the first
  have h10 : ∀ y ∈ connectedComponentIn T (q (anglePoint b)), χ₁ y = 0 := fun y hy =>
    (hT₁ y (connectedComponentIn_subset _ _ hy)).resolve_right fun h1 => by
      have hconst : ∀ v ∈ connectedComponentIn T (q (anglePoint b)), χ₁ v ≠ 1 / 2 := fun v hv => by
        rcases hT₁ v (connectedComponentIn_subset _ _ hv) with e | e <;> rw [e] <;> norm_num
      have hb0 : χ₁ (q (anglePoint b)) = 0 := (hT₁ _ hbT).resolve_right fun hb1 => by
        rcases (hrim₁ b).1 ⟨by rw [hb1]; norm_num,
          (level_eq_zero_iff hφ (.inl hbT.1.2)).2 ⟨hbT.1.2, hbT.2⟩⟩ with e | e
        · exact hw ⟨hab.le, by linarith⟩ ⟨le_rfl, by linarith⟩ (by linarith) e
        · exact hw ⟨hab.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) e
      obtain ⟨v, hv, hve⟩ := isPreconnected_connectedComponentIn.intermediate_value
        (mem_connectedComponentIn hbT) hy hχ₁.continuousOn
        (show (1 / 2 : ℝ) ∈ Icc (χ₁ (q (anglePoint b))) (χ₁ y) by
          rw [hb0, h1]; constructor <;> norm_num)
      exact hconst v hv hve
  set χ₂ : N → ℝ := fun y => min (χ y) (1 - χ₁ y)
  have hT₂ : ∀ y ∈ T, χ₂ y = 0 ∨ χ₂ y = 1 := fun y hy => by
    rcases hT₁ y hy with e | e <;> rcases hT y hy with e' | e' <;> simp [χ₂, e, e']
  have hrim₂ : ∀ t, (1 / 2 < χ₂ (q (anglePoint t)) ∧ level P φ (q (anglePoint t)) = 0) ↔
      q (anglePoint t) = q (anglePoint b) ∨ q (anglePoint t) = q (anglePoint d) := fun t => by
    refine ⟨fun ⟨h1, h2⟩ => (hrim t).1 ⟨h1.trans_le (min_le_left _ _), h2⟩, fun ht => ?_⟩
    have hmem : q (anglePoint t) ∈ connectedComponentIn T (q (anglePoint b)) := by
      rcases ht with ht | ht <;> rw [ht]
      exacts [mem_connectedComponentIn hbT, hd']
    exact ⟨by simp only [χ₂, hone _ hmem, h10 _ hmem]; norm_num, ((hrim t).2 ht).2⟩
  set f₁ := phase P φ χ₁
  set f₂ := phase P φ χ₂
  have hf₁ : Continuous f₁ := continuous_phase hφc hχ₁
  have hf₂ : Continuous f₂ := continuous_phase hφc (hχ.min (continuous_const.sub hχ₁))
  set U : Set N := {y | f₁ y ≠ 0} ∩ {y | f₂ y ≠ 0}
  have hU : IsOpen U := (isOpen_ne.preimage hf₁).inter (isOpen_ne.preimage hf₂)
  have hSU : closure R ∩ (P.edge ∪ φ ⁻¹' {1}) ⊆ U := fun y hy =>
    ⟨phase_ne_zero hφ hT₁ hy, phase_ne_zero hφ hT₂ hy⟩
  obtain ⟨r, hann, hr⟩ := ((eventually_radius hq hU isClosed_univ fun y hy => hSU <| by
      rw [univ_inter, hqs] at hy
      exact ⟨h.closure_piece_subset hφ hy.1, hy.2⟩).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨δ, ⟨g, D, hg, hgi, hgs, hD, hDs, hDR, -⟩, hδU, hρex⟩ :=
    ((h.frequently_exists_levelDisc hφ hpos hN hm hE hchild).and_eventually
      (h.eventually_rim_param hφ hq hqc hqb hr hU hSU)).exists
  obtain ⟨ρ, hρc, hρr, hlog, hρD⟩ := hρex g D hg hgi hgs hD hDs
  have hq' : MapsTo q (closedBall 0 1 \ ball 0 r) U := fun w hw' => hann w (mem_univ w)
    (mem_closedBall_zero_iff.1 hw'.1) (not_lt.1 fun hlt => hw'.2 (mem_ball_zero_iff.2 hlt))
  have hDU : MapsTo D (closedBall 0 1) U := fun w hw' => hδU (hDR (mem_image_of_mem D hw'))
  have hne : ∀ y, Circle.exp (f₁ y).arg = Circle.exp π → Circle.exp (f₂ y).arg ≠ Circle.exp π :=
    fun y h1 h2 => by
      have h1' := (exp_arg_eq_pi_iff.1 h1).1
      have h2' := (exp_arg_eq_pi_iff.1 h2).1.trans_le (min_le_right _ _)
      linarith
  obtain ⟨e1, e2, e3, e4⟩ :=
    h.phase_rim hφ A hC hqs hk hT₁ (hab.trans hbc) (by linarith) ha hrim₁
  obtain ⟨e5, e6, e7, e8⟩ :=
    h.phase_rim hφ A hC hqs hk hT₂ (hbc.trans hcd) (by linarith) hb hrim₂
  exact not_interleaved_of_extend hr.1 hr.2.le hρc hρr hlog
    (g₁ := fun w => Circle.exp (f₁ (q w)).arg) (g₂ := fun w => Circle.exp (f₂ (q w)).arg)
    (continuousOn_circleExp_arg
      (hf₁.comp_continuousOn (hq.continuousOn.mono sdiff_subset)) fun w hw' => (hq' hw').1)
    (continuousOn_circleExp_arg
      (hf₂.comp_continuousOn (hq.continuousOn.mono sdiff_subset)) fun w hw' => (hq' hw').2)
    (fun w _ => hne (q w))
    (G₁ := fun w => Circle.exp (f₁ (D w)).arg) (G₂ := fun w => Circle.exp (f₂ (D w)).arg)
    (continuousOn_circleExp_arg (hf₁.comp_continuousOn hD.continuousOn) fun w hw' => (hDU hw').1)
    (continuousOn_circleExp_arg (hf₂.comp_continuousOn hD.continuousOn) fun w hw' => (hDU hw').2)
    (fun w _ => hne (D w)) (fun w hw' => by rw [hρD w hw']) (fun w hw' => by rw [hρD w hw'])
    hab hbc hcd hda e1 e2 e3 e4 e5 e6 e7 e8

/-- No connected part of the band comes to the piece on both sides of a chord. -/
theorem not_connected_across_chord {a t c t' : ℝ} (hat : a < t) (htc : t < c) (hct : c < t')
    (hta : t' < a + 2 * π)
    (ha : q (anglePoint a) ∈ closure (F.openPiece φ z) ∩ (P.edge ∩ φ ⁻¹' {1}))
    (hc : q (anglePoint c) ∈ connectedComponentIn (closure R ∩ P.edge ∩ φ ⁻¹' {1})
      (q (anglePoint a)))
    {B : Set N} (hB : IsPreconnected B) (hBb : B ⊆ (closure R ∩ P.edge) \ φ ⁻¹' {1})
    (htB : q (anglePoint t) ∈ B) (ht'B : q (anglePoint t') ∈ B) : False := by
  have hφc := hφ.contMDiff.continuous
  obtain ⟨χ, hχ, hT, -, hrim⟩ := h.exists_chord_indicator hφ hpos A hqs hk hm hinc
    (fun e => (hat.trans htc).ne (hC.injective_window (w := a) ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ e)) ha hc
  set f := phase P φ χ
  have hf : Continuous f := continuous_phase hφc hχ
  set U : Set N := {y | f y ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage hf
  have hSU : closure R ∩ (P.edge ∪ φ ⁻¹' {1}) ⊆ U := fun y hy => phase_ne_zero hφ hT hy
  set N₀ : Set N := {y | level P φ y < 0}
  have hN₀ : ∀ p ∈ B, N₀ ∈ 𝓝 p := fun p hp =>
    (isOpen_lt (continuous_level hφc) continuous_const).mem_nhds
      (level_neg_of_edge hφ (hBb hp).1.2 (hBb hp).2)
  set L : ℝ → Set N := fun δ => {y | P.cutHeight φ δ y = 0}
  let Y : ℝ → Set N → Set N := fun δ W => W ∩ (R ∩ L δ)
  let Y' : ℝ → Set N → Set N := fun δ W => Y δ W ∪ W ∩ (F.openPiece φ z ∩ L δ)
  -- a disc at a level
  let Good : ℝ → (ℂ → N) → Prop := fun δ D => IsDiscMap D ∧
    D '' sphere 0 1 = F.openPiece φ z ∩ L δ ∧
    D '' closedBall 0 1 ⊆ closure R ∩ L δ ∧
    ∀ S, IsPreconnected S → S ⊆ R ∩ L δ → (closure S ∩ D '' closedBall 0 1).Nonempty →
      S ⊆ D '' closedBall 0 1
  let Box : Set N → Prop := fun W => W ⊆ N₀ ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    IsPreconnected (Y δ W) ∧ (Y δ W).Nonempty ∧
      ∀ v ∈ W, v ∈ F.openPiece φ z → P.cutHeight φ δ v = 0 → v ∈ closure (Y δ W)
  have hbox : ∀ p ∈ B, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ Box W := fun p hp V hV => by
    obtain ⟨W, hW, hWV, hev⟩ := h.exists_level_box hφ hpos (hBb hp) (inter_mem hV (hN₀ p hp))
    exact ⟨W, hW, fun v hv => (hWV hv).1, fun v hv => (hWV hv).2, hev⟩
  -- the parts in a box come to the disc together
  have hadd : ∀ {δ D W}, Good δ D → W ⊆ N₀ → IsPreconnected (Y δ W) →
      (∀ v ∈ W, v ∈ F.openPiece φ z → P.cutHeight φ δ v = 0 → v ∈ closure (Y δ W)) →
      (closure (Y δ W) ∩ D '' closedBall 0 1).Nonempty →
      IsPreconnected (Y' δ W) ∧ Y' δ W ⊆ D '' closedBall 0 1 ∩ N₀ := by
    intro δ D W hG hW hp hK hn
    have hcl : Y' δ W ⊆ closure (Y δ W) :=
      union_subset subset_closure fun v hv => hK v hv.1 hv.2.1 hv.2.2
    have hYD := hG.2.2.2 _ hp inter_subset_right hn
    refine ⟨hp.subset_closure subset_union_left hcl, subset_inter (hcl.trans
      (closure_minimal hYD hG.1.isCompact_image.isClosed)) ?_⟩
    exact union_subset (fun v hv => hW hv.1) fun v hv => hW hv.1
  obtain ⟨W₀, hW₀, -, hW₀b⟩ := hbox _ htB univ univ_mem
  let Q : Set N → Prop := fun W => Box W ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ D, Good δ D →
    ∃ C, IsPreconnected C ∧ C ⊆ D '' closedBall 0 1 ∩ N₀ ∧ Y' δ W₀ ⊆ C ∧ Y' δ W ⊆ C
  -- at small levels the piece is in the first box
  have hray : ∀ {u : ℝ} {W : Set N}, W ∈ 𝓝 (q (anglePoint u)) → ∀ᶠ r in 𝓝[<] (1 : ℝ),
      ∀ x : ℝ, r ≤ x → x ≤ 1 → 0 ≤ x → q ((x : ℂ) * anglePoint u) ∈ interior W := by
    intro u W hW
    set S : Set ℂ := (fun x : ℝ => (x : ℂ) * anglePoint u) '' Icc 0 1
    have hS : IsClosed S := (isCompact_Icc.image (by fun_prop)).isClosed
    have hsub : q '' (S ∩ sphere 0 1) ⊆ interior W := by
      rintro _ ⟨_, ⟨⟨x, hx, rfl⟩, hxs⟩, rfl⟩
      have : x = 1 := by
        simpa [abs_of_nonneg hx.1] using mem_sphere_zero_iff_norm.1 hxs
      simpa [this] using mem_interior_iff_mem_nhds.2 hW
    filter_upwards [eventually_radius hq isOpen_interior hS hsub] with r hr x hx hx1 hx0
    have hn : ‖(x : ℂ) * anglePoint u‖ = x := by simp [abs_of_nonneg hx0]
    exact hr _ (mem_image_of_mem _ ⟨hx0, hx1⟩) (hn.le.trans hx1) (hx.trans hn.ge)
  have hQ₀ : Q W₀ := by
    obtain ⟨r, hr₀, hr⟩ := ((hray hW₀).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    set u : ℝ → ℝ := fun x => Piece.cutGauge φ (q ((x : ℂ) * anglePoint t)) *
      P.height (q ((x : ℂ) * anglePoint t))
    have hmaps : MapsTo (fun x : ℝ => (x : ℂ) * anglePoint t) (Icc r 1) (closedBall 0 1) :=
      fun x hx =>
        mem_closedBall_zero_iff.2 (by simpa [abs_of_nonneg (hr.1.le.trans hx.1)] using hx.2)
    have hu : ContinuousOn u (Icc r 1) :=
      ((Complex.continuous_normSq.comp (hφc.sub continuous_const)).mul P.continuous_height
        ).comp_continuousOn (hq.continuousOn.comp (by fun_prop) hmaps)
    have hur : 0 < u r := (F.openPiece_subset φ z (hqb.subset (mem_image_of_mem q
      (mem_ball_zero_iff.2 (by simpa [abs_of_pos hr.1] using hr.2))))).2
    have hu1 : u 1 = 0 := by
      simp [u, show P.height (q (anglePoint t)) = 0 from (hBb htB).1.2]
    refine ⟨hW₀b, ?_⟩
    filter_upwards [hW₀b.2, Ioo_mem_nhdsGT hur] with δ ⟨hp, _, hcl⟩ hδ D hG
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc' hr.2.le hu
      (show δ ∈ Icc (u 1) (u r) from ⟨hu1 ▸ hδ.1.le, hδ.2.le⟩)
    have hx1 : x < 1 := hx.2.lt_of_ne fun e => hδ.1.ne' (by rw [← hxe, e, hu1])
    have hxK : q ((x : ℂ) * anglePoint t) ∈ F.openPiece φ z := hqb.subset (mem_image_of_mem q
      (mem_ball_zero_iff.2 (by simpa [abs_of_nonneg (hr.1.le.trans hx.1)] using hx1)))
    have hxW := interior_subset (hr₀ x hx.1 hx.2 (hr.1.le.trans hx.1))
    obtain ⟨hpre, hsub⟩ := hadd hG hW₀b.1 hp hcl ⟨_, hcl _ hxW hxK (sub_eq_zero.2 hxe),
      image_mono sphere_subset_closedBall (hG.2.1.ge ⟨hxK, sub_eq_zero.2 hxe⟩)⟩
    exact ⟨_, hpre, hsub, Subset.rfl, Subset.rfl⟩
  -- a box that meets a good one at a point of the band is good
  have hjoin : ∀ {W W' p}, Q W → Box W' → p ∈ B → W ∈ 𝓝 p → W' ∈ 𝓝 p → Q W' := by
    intro W W' p hQ hW' hp hWp hW'p
    obtain ⟨W'', hW'', hsub, hb''⟩ := hbox p hp _ (inter_mem hWp hW'p)
    refine ⟨hW', ?_⟩
    filter_upwards [hQ.2, hW'.2, hb''.2] with δ hδ ⟨hp', _, hcl'⟩ ⟨_, ⟨v, hv⟩, _⟩ D hG
    obtain ⟨C, hCp, hCD, h₀, hWC⟩ := hδ D hG
    have hvC : v ∈ C := hWC (.inl ⟨(hsub hv.1).1, hv.2⟩)
    have hvY : v ∈ Y δ W' := ⟨(hsub hv.1).2, hv.2⟩
    obtain ⟨hpre, hsub'⟩ := hadd hG hW'.1 hp' hcl' ⟨v, subset_closure hvY, (hCD hvC).1⟩
    exact ⟨C ∪ Y' δ W', hCp.union v hvC (.inl hvY) hpre, union_subset hCD hsub',
      h₀.trans subset_union_left, subset_union_right⟩
  choose! W hW _ hWb using fun p (hp : p ∈ B) => hbox p hp univ univ_mem
  have hQB : Q (W (q (anglePoint t'))) := by
    have hgood : Q (W (q (anglePoint t))) := hjoin hQ₀ (hWb _ htB) htB hW₀ (hW _ htB)
    by_contra hno
    obtain ⟨v, hvB, ⟨p, hp, hpQ, hvp⟩, p', hp', hp'Q, hvp'⟩ := hB
      {v | ∃ p ∈ B, Q (W p) ∧ v ∈ interior (W p)} {v | ∃ p ∈ B, ¬ Q (W p) ∧ v ∈ interior (W p)}
      (isOpen_iff_mem_nhds.2 fun v ⟨p, hp, hQp, hv⟩ => mem_of_superset
        (isOpen_interior.mem_nhds hv) fun w hw => ⟨p, hp, hQp, hw⟩)
      (isOpen_iff_mem_nhds.2 fun v ⟨p, hp, hQp, hv⟩ => mem_of_superset
        (isOpen_interior.mem_nhds hv) fun w hw => ⟨p, hp, hQp, hw⟩)
      (fun v hv => (em (Q (W v))).imp
        (fun hQv => ⟨v, hv, hQv, mem_interior_iff_mem_nhds.2 (hW v hv)⟩)
        fun hQv => ⟨v, hv, hQv, mem_interior_iff_mem_nhds.2 (hW v hv)⟩)
      ⟨_, htB, _, htB, hgood, mem_interior_iff_mem_nhds.2 (hW _ htB)⟩
      ⟨_, ht'B, _, ht'B, hno, mem_interior_iff_mem_nhds.2 (hW _ ht'B)⟩
    exact hp'Q (hjoin hpQ (hWb p' hp') hvB (mem_interior_iff_mem_nhds.1 hvp)
      (mem_interior_iff_mem_nhds.1 hvp'))
  set W₁ := W (q (anglePoint t'))
  obtain ⟨r, ⟨hann, ht₀, ht₁⟩, hr⟩ :=
    (((eventually_radius hq hU isClosed_univ fun y hy => hSU <| by
      rw [univ_inter, hqs] at hy
      exact ⟨h.closure_piece_subset hφ hy.1, hy.2⟩).and
    ((hray hW₀).and (hray (hW _ ht'B)))).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨δ, ⟨g, D, hg, hgi, hgs, hD, hDs, hDR, hDY⟩, ⟨hδU, hρex⟩, hδQ⟩ :=
    ((h.frequently_exists_levelDisc hφ hpos hN hm hE hchild).and_eventually
      ((h.eventually_rim_param hφ hq hqc hqb hr hU hSU).and hQB.2)).exists
  obtain ⟨ρ, hρc, hρr, hlog, hρD⟩ := hρex g D hg hgi hgs hD hDs
  obtain ⟨C, hCp, hCD, hC₀, hC₁⟩ := hδQ D ⟨hD, hDs.trans hgs, hDR, hDY⟩
  obtain ⟨e1, e2, e3, e4⟩ :=
    h.phase_rim hφ A hC hqs hk hT (hat.trans htc) (by linarith) ha hrim
  have hap : ∀ t : ℝ, (Circle.exp t : ℂ) = anglePoint t := fun t => Circle.coe_exp t
  have hneg : ∀ y ∈ N₀, Circle.exp (f y).arg ≠ Circle.exp π := fun y hy he =>
    (show level P φ y < 0 from hy).ne (exp_arg_eq_pi_iff.1 he).2
  set Dinv := invFunOn D (closedBall (0 : ℂ) 1)
  refine not_connected_across_of_extend hr.1 hr.2.le hρc hρr hlog
    (g := fun w => Circle.exp (f (q w)).arg)
    (continuousOn_circleExp_arg (hf.comp_continuousOn (hq.continuousOn.mono sdiff_subset))
      fun w hw => hann w (mem_univ w) (mem_closedBall_zero_iff.1 hw.1)
        (not_lt.1 fun hlt => hw.2 (mem_ball_zero_iff.2 hlt)))
    (G := fun w => Circle.exp (f (D w)).arg)
    (continuousOn_circleExp_arg (hf.comp_continuousOn hD.continuousOn)
      fun w hw => hδU (hDR (mem_image_of_mem D hw)))
    (fun w hw => by rw [hρD w hw]) hat htc hct hta e1 e2 e3 e4 ?_ (C := Dinv '' C) ?_ ?_ ?_ ?_
  · rintro u hu x hx
    rw [hap]
    refine hneg _ ?_
    rcases hu with rfl | rfl
    exacts [hW₀b.1 (interior_subset (ht₀ x hx.1 hx.2 (hr.1.le.trans hx.1))),
      (hWb _ ht'B).1 (interior_subset (ht₁ x hx.1 hx.2 (hr.1.le.trans hx.1)))]
  · exact hCp.image _ ((continuousOn_invFunOn (isCompact_closedBall _ _) hD.continuousOn
      hD.injOn).mono fun v hv => (hCD hv).1)
  · rintro _ ⟨v, hv, rfl⟩
    exact invFunOn_mem (hCD hv).1
  · rintro _ ⟨v, hv, rfl⟩
    show Circle.exp (f (D (Dinv v))).arg ≠ _
    rw [show D (Dinv v) = v from invFunOn_eq (hCD hv).1]
    exact hneg v (hCD hv).2
  · intro u hu w hw he
    refine ⟨D w, ?_, hD.injOn.leftInvOn_invFunOn (sphere_subset_closedBall hw)⟩
    have hρu : ρ w = (‖ρ w‖ : ℂ) * anglePoint u := by
      rw [← hap, ← he, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
    have hmem := (hDs.trans hgs).subset (mem_image_of_mem D hw)
    rcases hu with rfl | rfl
    · refine hC₀ (.inr ⟨?_, hmem⟩)
      rw [← hρD w hw, hρu]
      exact interior_subset (ht₀ _ (hρr w hw).1 (hρr w hw).2 (norm_nonneg _))
    · refine hC₁ (.inr ⟨?_, hmem⟩)
      rw [← hρD w hw, hρu]
      exact interior_subset (ht₁ _ (hρr w hw).1 (hρr w hw).2 (norm_nonneg _))

end Canon.Sutured.Frame.IsPocket

end
