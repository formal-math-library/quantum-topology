/-
Gluing two collared ends of a manifold with each other.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.OpenGluing

/-!
# Gluing two ends of a manifold

Let `c false` and `c true` be collars `[0, ∞) × N → W` with disjoint images.  The band `(0, 2) × N`
is glued to what is left of `W` without the two ends: its part above height one along the collar
`c true`, and its part below height one, turned over, along the collar `c false`.  The result is `W`
with the two ends identified, and the core of the band, at height one, is the seam.

## Main definitions

* `Manifold.SelfGluing.band N`: the band.
* `Manifold.SelfGluing.offEnds`: the manifold without its two ends.
* `Manifold.SelfGluing.side c`: the gluing map.

## Main result

* `Manifold.SelfGluing.exists_gluing`: the gluing data; the glued manifold is compact and Hausdorff.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.SelfGluing

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {N : Type} [TopologicalSpace N]
  {W : Type} [TopologicalSpace W] {c : Bool → EuclideanHalfSpace 1 × N → W}

variable (N) in
/-- The open band `(0, 2) × N`, whose core is the part at height one. -/
def band : TopologicalSpace.Opens (EuclideanHalfSpace 1 × N) :=
  ⟨{p | 0 < halfLineCoord p.1 ∧ halfLineCoord p.1 < 2},
    (isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst)).inter
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)⟩

/-- The part of a collar up to a height is compact. -/
theorem isCompact_collar_le [CompactSpace N] (hc : ∀ b, Continuous (c b)) (r : ℝ) :
    IsCompact (⋃ b, c b '' {p | halfLineCoord p.1 ≤ r}) := by
  refine isCompact_iUnion fun b => IsCompact.image ?_ (hc b)
  have h : IsCompact ((halfLineMk '' Icc 0 (max r 0)) ×ˢ (univ : Set N)) :=
    (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
  refine h.of_isClosed_subset
    (isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const) ?_
  rintro ⟨t, y⟩ (ht : halfLineCoord t ≤ r)
  exact ⟨⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, ht.trans (le_max_left _ _)⟩,
    halfLineMk_coord t⟩, mem_univ _⟩

/-- The manifold without its two ends. -/
def offEnds [T2Space W] [CompactSpace N] (hc : ∀ b, Continuous (c b)) : TopologicalSpace.Opens W :=
  ⟨(⋃ b, c b '' {p | halfLineCoord p.1 ≤ 0})ᶜ, (isCompact_collar_le hc 0).isClosed.isOpen_compl⟩

variable (c) in
/-- The gluing map: a point of the band above the core is a point of the collar `c true`, and a
point below the core one of the collar `c false`, at its distance from the core. -/
def side (p : EuclideanHalfSpace 1 × N) : W :=
  c (decide (1 < halfLineCoord p.1)) (halfLineMk |halfLineCoord p.1 - 1|, p.2)

variable [ChartedSpace G N] [ChartedSpace (ModelProd (EuclideanHalfSpace 1) G) W]

/-- Off the core the distance from the core is a coordinate. -/
theorem isLocalDiffeomorphAt_abs_sub {p : EuclideanHalfSpace 1 × N} (h0 : 0 < halfLineCoord p.1)
    (h1 : halfLineCoord p.1 ≠ 1) : IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞
      (fun q : EuclideanHalfSpace 1 × N => (halfLineMk |halfLineCoord q.1 - 1|, q.2)) p := by
  rcases h1.lt_or_gt with h | h
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
        (U := Ioo 0 1) (V := Ioo 0 1) isOpen_Ioo isOpen_Ioo (φ := fun s => 1 - s)
        (ψ := fun t => 1 - t) (contDiff_const.sub contDiff_id).contDiffOn
        (contDiff_const.sub contDiff_id).contDiffOn
        (fun t ht _ => ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by
          show (0 : ℝ) ≤ 1 - t; linarith [ht.2]⟩)
        (fun t ht _ => ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by
          show (0 : ℝ) ≤ 1 - t; linarith [ht.2]⟩)
        (fun t _ _ => by ring) (fun s _ _ => by ring) (p := p) ⟨h0, h⟩) ?_
    filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds h] with q hq
    have hq' : halfLineCoord q.1 < 1 := hq
    rw [abs_of_neg (by linarith), neg_sub]
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := J) (N := N) isRealCoord_halfLine
        (U := Ioi 1) (V := Ioi 0) isOpen_Ioi isOpen_Ioi (φ := fun s => s - 1)
        (ψ := fun t => t + 1) (contDiff_id.sub contDiff_const).contDiffOn
        (contDiff_id.add contDiff_const).contDiffOn
        (fun t ht _ => ⟨by show (0 : ℝ) < t - 1; linarith [mem_Ioi.1 ht], by
          show (0 : ℝ) ≤ t - 1; linarith [mem_Ioi.1 ht]⟩)
        (fun t ht _ => ⟨by show (1 : ℝ) < t + 1; linarith [mem_Ioi.1 ht], by
          show (0 : ℝ) ≤ t + 1; linarith [mem_Ioi.1 ht]⟩)
        (fun t _ _ => by ring) (fun s _ _ => by ring) (p := p) h) ?_
    filter_upwards [(isOpen_lt continuous_const
      (continuous_halfLineCoord.comp continuous_fst)).mem_nhds h] with q hq
    have hq' : 1 < halfLineCoord q.1 := hq
    rw [abs_of_pos (by linarith)]

/-- Off the core a band point stays on its side. -/
theorem eventually_decide_eq {p : EuclideanHalfSpace 1 × N} (h1 : halfLineCoord p.1 ≠ 1) :
    ∀ᶠ q in 𝓝 p, decide (1 < halfLineCoord q.1) = decide (1 < halfLineCoord p.1) := by
  rcases h1.lt_or_gt with h | h
  · filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds h] with q hq
    exact decide_eq_decide.2 (iff_of_false (lt_asymm hq) (lt_asymm h))
  · filter_upwards [(isOpen_lt continuous_const
      (continuous_halfLineCoord.comp continuous_fst)).mem_nhds h] with q hq
    exact decide_eq_decide.2 (iff_of_true hq h)

/-- The gluing map is a local diffeomorphism off the core. -/
theorem isLocalDiffeomorphAt_side
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (c b))
    {p : EuclideanHalfSpace 1 × N} (h0 : 0 < halfLineCoord p.1) (h1 : halfLineCoord p.1 ≠ 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (side c) p := by
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((isLocalDiffeomorphAt_abs_sub h0 h1).comp _ _ (hc (decide (1 < halfLineCoord p.1)) _)) ?_
  filter_upwards [eventually_decide_eq h1] with q hq
  rw [side, hq]
  rfl

/-- **Gluing two ends.**  The band is glued to what is left of the manifold without its two ends, by
the gluing map off the core; the glued manifold is compact and Hausdorff. -/
theorem exists_gluing [T2Space W] [CompactSpace W] [CompactSpace N] [T2Space N] [Nonempty N]
    (hc : ∀ b, IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ (c b))
    (hi : ∀ b, Injective (c b)) (hdis : Disjoint (range (c false)) (range (c true))) :
    ∃ D : OpenGluing (band N) (offEnds fun b => (hc b).contMDiff.continuous),
      (∀ p, p ∈ D.U ↔ halfLineCoord p.1.1 ≠ 1) ∧
      (∀ p : band N, halfLineCoord p.1.1 ≠ 1 → (D.σ p : W) = side c p) ∧
      D.IsSmooth ((𝓡∂ 1).prod J) ∞ ∧ T2Space D.Space ∧ CompactSpace D.Space := by
  classical
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hcc : ∀ b, Continuous (c b) := fun b => (hc b).contMDiff.continuous
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hcoord : Continuous fun p : band N => halfLineCoord p.1.1 :=
    continuous_halfLineCoord.comp (continuous_fst.comp continuous_subtype_val)
  -- two collar points are equal only if they are the same
  have hci : ∀ {b b' : Bool} {p q : EuclideanHalfSpace 1 × N}, c b p = c b' q → b = b' ∧ p = q := by
    intro b b' p q h
    cases b <;> cases b'
    · exact ⟨rfl, hi _ h⟩
    · exact (Set.disjoint_left.1 hdis ⟨p, rfl⟩ ⟨q, h.symm⟩).elim
    · exact (Set.disjoint_left.1 hdis ⟨q, rfl⟩ ⟨p, h⟩).elim
    · exact ⟨rfl, hi _ h⟩
  have hmem : ∀ b (p : EuclideanHalfSpace 1 × N) r,
      c b p ∈ (⋃ b, c b '' {p | halfLineCoord p.1 ≤ r}) ↔ halfLineCoord p.1 ≤ r := by
    intro b p r
    constructor
    · intro h
      obtain ⟨b', q, hq, h⟩ := mem_iUnion.1 h
      obtain ⟨-, rfl⟩ := hci h
      exact hq
    · exact fun h => mem_iUnion.2 ⟨b, p, h, rfl⟩
  have habs : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord
      (halfLineMk |halfLineCoord p.1 - 1|) = |halfLineCoord p.1 - 1| := fun p =>
    halfLineCoord_mk_of_nonneg (abs_nonneg _)
  let V := offEnds hcc
  have hV : ∀ p : EuclideanHalfSpace 1 × N, halfLineCoord p.1 ≠ 1 → side c p ∈ V := by
    intro p hp h
    have h1 := (hmem _ _ 0).1 h
    rw [habs] at h1
    exact (abs_pos.2 (sub_ne_zero.2 hp)).not_ge h1
  let p₀ : band N := ⟨(halfLineMk 2⁻¹, y₀), by
    show 0 < halfLineCoord _ ∧ halfLineCoord _ < 2
    rw [halfLineCoord_mk_of_nonneg (by norm_num)]
    norm_num⟩
  have hp₀ : halfLineCoord p₀.1.1 ≠ 1 := by
    show halfLineCoord (halfLineMk 2⁻¹) ≠ 1
    rw [halfLineCoord_mk_of_nonneg (by norm_num)]
    norm_num
  let σ : band N → V := fun p =>
    if h : halfLineCoord p.1.1 ≠ 1 then ⟨side c p, hV _ h⟩ else ⟨side c p₀, hV _ hp₀⟩
  have hσ : ∀ p : band N, halfLineCoord p.1.1 ≠ 1 → (σ p : W) = side c p := fun p hp => by
    simp only [σ, dif_pos hp]
  let U : TopologicalSpace.Opens (band N) :=
    ⟨{p | halfLineCoord p.1.1 ≠ 1}, isOpen_ne_fun hcoord continuous_const⟩
  have hinj : InjOn σ U := by
    intro p hp q hq h
    have h1 := (hσ p hp).symm.trans ((congrArg Subtype.val h).trans (hσ q hq))
    obtain ⟨h2, h3⟩ := hci h1
    have h4 := congrArg (halfLineCoord ∘ Prod.fst) h3
    simp only [comp_apply, habs] at h4
    replace h2 : 1 < halfLineCoord p.1.1 ↔ 1 < halfLineCoord q.1.1 := decide_eq_decide.1 h2
    refine Subtype.ext (Prod.ext (halfLine_ext ?_) (Prod.mk.inj h3).2)
    by_cases h5 : 1 < halfLineCoord p.1.1
    · rw [abs_of_pos (sub_pos.2 h5), abs_of_pos (sub_pos.2 (h2.1 h5))] at h4
      linarith
    · have h6 := lt_of_le_of_ne (not_lt.1 h5) hp
      have h7 := lt_of_le_of_ne (not_lt.1 fun h => h5 (h2.2 h)) hq
      rw [abs_of_neg (sub_neg.2 h6), abs_of_neg (sub_neg.2 h7)] at h4
      linarith
  have hloc : ∀ p ∈ U, IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ σ p := by
    intro p hp
    refine isLocalDiffeomorphAt_of_comp_left Subtype.val_injective
      (isLocalDiffeomorph_subtype_val V _) (isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((isLocalDiffeomorph_subtype_val (band N) p).comp _ _
          (isLocalDiffeomorphAt_side hc p.2.1 hp)) ?_)
    filter_upwards [U.isOpen.mem_nhds hp] with q hq
    exact (hσ q hq).symm
  have : Nonempty (band N) := ⟨p₀⟩
  obtain ⟨D, hU, hDV, hDσ, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt U σ hinj hloc
  have hUm : ∀ p, p ∈ D.U ↔ halfLineCoord p.1.1 ≠ 1 := fun p => by
    rw [hU]
    rfl
  -- every collar point below height one is glued
  have hex : ∀ b (q : EuclideanHalfSpace 1 × N), 0 < halfLineCoord q.1 → halfLineCoord q.1 < 1 →
      ∃ p ∈ U, (σ p : W) = c b q ∧ |halfLineCoord p.1.1 - 1| = halfLineCoord q.1 := by
    rintro b ⟨t, y⟩ h0 h1
    replace h0 : 0 < halfLineCoord t := h0
    replace h1 : halfLineCoord t < 1 := h1
    cases b
    · have hs : halfLineCoord (halfLineMk (1 - halfLineCoord t)) = 1 - halfLineCoord t :=
        halfLineCoord_mk_of_nonneg (by linarith)
      let p : band N := ⟨(halfLineMk (1 - halfLineCoord t), y), by
        show 0 < halfLineCoord _ ∧ halfLineCoord _ < 2
        rw [hs]
        constructor <;> linarith⟩
      have hpc : halfLineCoord p.1.1 = 1 - halfLineCoord t := hs
      have hp : halfLineCoord p.1.1 ≠ 1 := by rw [hpc]; linarith
      have ha : |halfLineCoord p.1.1 - 1| = halfLineCoord t := by
        rw [hpc, abs_of_neg (by linarith)]
        ring
      refine ⟨p, hp, (hσ p hp).trans ?_, ha⟩
      rw [side, ha, halfLineMk_coord, decide_eq_false (by rw [hpc]; linarith)]
    · have hs : halfLineCoord (halfLineMk (1 + halfLineCoord t)) = 1 + halfLineCoord t :=
        halfLineCoord_mk_of_nonneg (by linarith)
      let p : band N := ⟨(halfLineMk (1 + halfLineCoord t), y), by
        show 0 < halfLineCoord _ ∧ halfLineCoord _ < 2
        rw [hs]
        constructor <;> linarith⟩
      have hpc : halfLineCoord p.1.1 = 1 + halfLineCoord t := hs
      have hp : halfLineCoord p.1.1 ≠ 1 := by rw [hpc]; linarith
      have ha : |halfLineCoord p.1.1 - 1| = halfLineCoord t := by
        rw [hpc, abs_of_pos (by linarith)]
        ring
      refine ⟨p, hp, (hσ p hp).trans ?_, ha⟩
      rw [side, ha, halfLineMk_coord, decide_eq_true (by rw [hpc]; linarith)]
  refine ⟨D, hUm, fun p hp => by rw [hDσ, hσ p hp], hD, ?_, ?_⟩
  · refine D.t2Space fun p w hp hw => ⟨{p | |halfLineCoord p.1.1 - 1| < 2⁻¹},
      Subtype.val ⁻¹' (⋃ b, c b '' {p | halfLineCoord p.1 ≤ 2⁻¹})ᶜ,
      isOpen_lt (hcoord.sub continuous_const).abs continuous_const,
      (isCompact_collar_le hcc _).isClosed.isOpen_compl.preimage continuous_subtype_val, ?_, ?_, ?_⟩
    · have h1 : halfLineCoord p.1.1 = 1 := by
        rw [hUm] at hp
        exact not_not.1 hp
      show |halfLineCoord p.1.1 - 1| < 2⁻¹
      rw [h1]
      norm_num
    · intro h
      obtain ⟨b, q, hq, hqw⟩ := mem_iUnion.1 h
      have h0 : 0 < halfLineCoord q.1 := not_le.1 fun h => w.2 (mem_iUnion.2 ⟨b, q, h, hqw⟩)
      obtain ⟨p', hp', hpq, -⟩ := hex b q h0 (lt_of_le_of_lt hq (by norm_num))
      refine hw (show w ∈ (D.V : Set V) from ?_)
      rw [hDV]
      exact ⟨p', hp', Subtype.ext (hpq.trans hqw)⟩
    · intro p' h1 hp' h
      rw [hUm] at hp'
      refine h ?_
      rw [hDσ, hσ p' hp', side, hmem, habs]
      exact le_of_lt h1
  · refine D.compactSpace (K₁ := {p | |halfLineCoord p.1.1 - 1| ≤ 2⁻¹})
      (K₂ := Subtype.val ⁻¹' (⋃ b, c b '' {p | halfLineCoord p.1 < 4⁻¹})ᶜ) ?_ ?_ ?_ ?_
    · refine (IsInducing.subtypeVal.isCompact_preimage_iff
        (K := {p : EuclideanHalfSpace 1 × N | |halfLineCoord p.1 - 1| ≤ 2⁻¹}) ?_).2 ?_
      · rintro p hp
        have h := abs_le.1 (show |halfLineCoord p.1 - 1| ≤ 2⁻¹ from hp)
        exact ⟨⟨p, by linarith, by linarith⟩, rfl⟩
      · have h : IsCompact ((halfLineMk '' Icc 0 2) ×ˢ (univ : Set N)) :=
          (isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ
        refine h.of_isClosed_subset (isClosed_le ((continuous_halfLineCoord.comp
          continuous_fst).sub continuous_const).abs continuous_const) ?_
        rintro ⟨t, y⟩ ht
        have h := abs_le.1 (show |halfLineCoord t - 1| ≤ 2⁻¹ from ht)
        exact ⟨⟨halfLineCoord t, ⟨halfLineCoord_nonneg t, by linarith⟩,
          halfLineMk_coord t⟩, mem_univ _⟩
    · have ho : IsOpen (⋃ b, c b '' {p | halfLineCoord p.1 < 4⁻¹}) := isOpen_iUnion fun b =>
        (hc b).isLocalHomeomorph.isOpenMap _
          (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
      refine (IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 ho.isClosed_compl.isCompact
      intro w hw
      refine ⟨⟨w, fun h => hw ?_⟩, rfl⟩
      obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨b, q, lt_of_le_of_lt (show halfLineCoord q.1 ≤ 0 from hq) (by norm_num),
        rfl⟩
    · intro p
      by_cases hp : |halfLineCoord p.1.1 - 1| ≤ 2⁻¹
      · exact .inl hp
      · have h1 : halfLineCoord p.1.1 ≠ 1 := fun h => hp (by rw [h]; norm_num)
        refine .inr ⟨(hUm p).2 h1, fun h => hp ?_⟩
        obtain ⟨b, q, hq, hqp⟩ := mem_iUnion.1 h
        rw [hDσ, hσ p h1, side] at hqp
        obtain ⟨-, rfl⟩ := hci hqp
        replace hq : halfLineCoord (halfLineMk |halfLineCoord p.1.1 - 1|) < 4⁻¹ := hq
        rw [habs p.1] at hq
        exact hq.le.trans (by norm_num)
    · intro w
      by_cases hw : (w : W) ∈ ⋃ b, c b '' {p | halfLineCoord p.1 < 4⁻¹}
      · obtain ⟨b, q, hq, hqw⟩ := mem_iUnion.1 hw
        replace hq : halfLineCoord q.1 < 4⁻¹ := hq
        have h0 : 0 < halfLineCoord q.1 := not_le.1 fun h => w.2 (mem_iUnion.2 ⟨b, q, h, hqw⟩)
        obtain ⟨p, hp, hpq, ha⟩ := hex b q h0 (hq.trans (by norm_num))
        obtain rfl : D.σ p = w := Subtype.ext ((congrArg _ (congrFun hDσ p)).trans (hpq.trans hqw))
        have hp' : p ∈ D.U := (hUm p).2 hp
        refine .inr ⟨D.σ_mem p hp', ?_⟩
        rw [D.τ_σ p hp', mem_ofPred_eq, ha]
        exact hq.le.trans (by norm_num)
      · exact .inl hw

end Manifold.SelfGluing
