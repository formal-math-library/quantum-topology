/-
A cobordism with corners pushed off a collar of its source.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Coordinates
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.PushProfile

/-!
# Pushing a cobordism with corners off its source

A cobordism with corners `W` from `S` to `S'` is the union of the image of a cylinder over `S`
and of its own image under a push that moves the source into the interior and every point of the
outgoing side to the end of the side over the target.  The two parts meet in the pushed source
only, so they divide `W` as the collapsed cylinder and the collapsed `W` divide a whiskering of
`W` with its side collapsed.

## Main definitions

* `IsPushData W e a δ`: the parameters are small enough for the coordinates at the corner.
* `sourcePush`, `sourceSink`: the push of `W` and the map of the cylinder over the source.

## Main results

* `exists_isPushData`: parameters exist.
* `IsPushData.sourcePush_eq_sourcePush`, `IsPushData.sourceSink_injective`,
  `IsPushData.sourcePush_eq_sourceSink_iff`: the two maps are injective up to the segments of the
  side and meet in the source.
* `IsPushData.range_sourceSink_union_range_sourcePush`: their images cover.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open BordismB

variable {M N : ClosedOrientedManifold 1} {S S' : BordismB M N}

variable (S) in
/-- The point of `S` at distance `z.1` from the outgoing end over `z.2`. -/
def endCoord (z : ℝ × N.carrier) : S.carrier :=
  S.outCollar (halfLineMk z.1, z.2)

variable (W : BordismB.TwoBordism S S') (e a δ : ℝ)

/-- The parameters are small enough: near the corner the coordinates at the side and at the
source agree and meet nowhere else. -/
structure IsPushData : Prop where
  pos : 0 < a
  lt : a < e
  delta_pos : 0 < δ
  delta_le : 4 * δ ≤ 1 / 4
  corner : ∀ (t u : ℝ) (y : N.carrier), 0 ≤ t → t ≤ e → 0 ≤ u → u ≤ 4 * δ →
    sideCoord W (t, u, y) = faceCoord W (u, endCoord S (t, y))
  meet : ∀ (t u u' : ℝ) (y : N.carrier) (p : S.carrier), t ∈ Icc 0 e → u ∈ Icc (0 : ℝ) 1 →
    u' ∈ Icc 0 (4 * δ) → sideCoord W (t, u, y) = faceCoord W (u', p) →
      u = u' ∧ p = endCoord S (t, y)

theorem exists_isPushData : ∃ e a δ, IsPushData W e a δ := by
  obtain ⟨e, c, he, hc, hc4, h₁, h₂⟩ := exists_sideCoord_eq_faceCoord_imp W
  exact ⟨e, e / 2, c / 4, half_pos he, half_lt_self he, by linarith, by linarith,
    fun t u y h₃ h₄ h₅ h₆ => h₁ t u y h₃ h₄ h₅ (by linarith),
    fun t u u' y p h₃ h₄ h₅ h₆ => h₂ t u u' y p h₃ h₄ ⟨h₅.1, by linarith [h₅.2]⟩ h₆⟩

open Classical in
/-- The push of `W` off its source: along the side by `bendProfile`, along the source by
`pushProfile`. -/
def sourcePush (x : W.carrier) : W.carrier :=
  if h : ∃ q : ℝ × ℝ × N.carrier, q.1 ∈ Icc 0 e ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ sideCoord W q = x then
    sideCoord W (h.choose.1, bendProfile a δ h.choose.1 h.choose.2.1, h.choose.2.2)
  else if h : ∃ q : ℝ × S.carrier, q.1 ∈ Icc 0 (4 * δ) ∧ faceCoord W q = x then
    faceCoord W (pushProfile δ h.choose.1, h.choose.2)
  else x

open Classical in
/-- The cylinder over the source, mapped below the pushed source. -/
def sourceSink (q : Icc (0 : ℝ) 1 × S.carrier) : W.carrier :=
  if h : ∃ z : ℝ × N.carrier, z.1 ∈ Icc 0 e ∧ endCoord S z = q.2 then
    sideCoord W (h.choose.1, q.1 * bendDepth a δ h.choose.1, h.choose.2)
  else faceCoord W (q.1 * δ, q.2)

/-- A map is continuous on the image of a compact set when the composite is. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {f : X → Y} {g : Y → Z} {K : Set X} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hgf : ContinuousOn (g ∘ f) K) : ContinuousOn g (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hgf t ht
  refine ⟨f '' (K ∩ u), ((hK.inter_right hu).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, (hu'.le ⟨hy, hx⟩).1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxu⟩, rfl⟩, -⟩
    exact ⟨(hu'.ge ⟨hxu, hx⟩).1, x, hx, rfl⟩

theorem endCoord_inj {z z' : ℝ × N.carrier} (hz : 0 ≤ z.1) (hz' : 0 ≤ z'.1)
    (h : endCoord S z = endCoord S z') : z = z' := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (S.injective_outCollar h)
  refine Prod.ext ?_ h₂
  simpa [halfLineCoord_mk_of_nonneg hz, halfLineCoord_mk_of_nonneg hz'] using
    congrArg halfLineCoord h₁

variable (S) in
omit W in
theorem continuous_endCoord : Continuous (endCoord S) :=
  S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)

variable {W e a δ}

namespace IsPushData

variable (h : IsPushData W e a δ)
include h

theorem zero_le_e : 0 ≤ e := (h.pos.trans h.lt).le

theorem delta_le_one : δ ≤ 1 := by linarith [h.delta_pos, h.delta_le]

theorem three_mul_le_one : 3 * δ ≤ 1 := by linarith [h.delta_pos, h.delta_le]

theorem pushProfile_mem {u : ℝ} (hu : u ∈ Icc 0 (4 * δ)) :
    pushProfile δ u ∈ Icc δ (4 * δ) :=
  ⟨(pushProfile_zero h.delta_pos).ge.trans ((pushProfile_strictMono h.delta_pos).monotone hu.1),
    ((pushProfile_strictMono h.delta_pos).monotone hu.2).trans
      (pushProfile_of_le h.delta_pos (by linarith [h.delta_pos])).le⟩

theorem bend_mem {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : bendProfile a δ t u ∈ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (h.delta_pos.le.trans (le_bendDepth h.delta_le_one)) le_rfl
    (bendProfile_mem h.delta_pos h.three_mul_le_one hu)

theorem mul_depth_mem {t : ℝ} (v : Icc (0 : ℝ) 1) :
    v * bendDepth a δ t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg v.2.1 (h.delta_pos.le.trans (le_bendDepth h.delta_le_one)),
    mul_le_one₀ v.2.2 (h.delta_pos.le.trans (le_bendDepth h.delta_le_one))
      (bendDepth_le_one h.delta_le_one)⟩

theorem mul_delta_mem (v : Icc (0 : ℝ) 1) : v * δ ∈ Icc 0 (4 * δ) :=
  ⟨mul_nonneg v.2.1 h.delta_pos.le, by nlinarith [v.2.2, h.delta_pos]⟩

omit h in
theorem sourcePush_side {t u : ℝ} (y : N.carrier) (ht : t ∈ Icc 0 e) (hu : u ∈ Icc (0 : ℝ) 1) :
    sourcePush W e a δ (sideCoord W (t, u, y)) = sideCoord W (t, bendProfile a δ t u, y) := by
  have hex : ∃ q : ℝ × ℝ × N.carrier, q.1 ∈ Icc 0 e ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧
      sideCoord W q = sideCoord W (t, u, y) := ⟨(t, u, y), ht, hu, rfl⟩
  rw [sourcePush, dif_pos hex]
  have hspec := hex.choose_spec
  generalize hex.choose = q at hspec ⊢
  obtain ⟨t', u', y'⟩ := q
  obtain ⟨rfl, rfl, rfl⟩ := sideCoord_inj W hspec.1.1 ht.1 hspec.2.1 hu hspec.2.2
  rfl

theorem sourcePush_face_of_ne {u : ℝ} {p : S.carrier} (hu : u ∈ Icc 0 (4 * δ))
    (hp : ∀ t y, t ∈ Icc 0 e → p ≠ endCoord S (t, y)) :
    sourcePush W e a δ (faceCoord W (u, p)) = faceCoord W (pushProfile δ u, p) := by
  have hex : ∃ q : ℝ × S.carrier, q.1 ∈ Icc 0 (4 * δ) ∧ faceCoord W q = faceCoord W (u, p) :=
    ⟨(u, p), hu, rfl⟩
  rw [sourcePush, dif_neg ?_, dif_pos hex]
  · have hspec := hex.choose_spec
    generalize hex.choose = q at hspec ⊢
    obtain ⟨u', p'⟩ := q
    obtain ⟨rfl, rfl⟩ := faceCoord_inj W
      ⟨hspec.1.1, show u' < 1 / 2 by linarith [show u' ≤ 4 * δ from hspec.1.2, h.delta_le]⟩
      ⟨hu.1, by linarith [hu.2, h.delta_le]⟩ hspec.2
    rfl
  · rintro ⟨⟨t, v, y⟩, ht, hv, hq⟩
    exact hp t y ht (h.meet t v u y p ht hv hu hq).2

/-- Along the source, away from the side, the push is by `pushProfile`. -/
theorem sourcePush_face {u : ℝ} {p : S.carrier} (hu : u ∈ Icc 0 (4 * δ))
    (hp : ∀ t y, t ∈ Ico 0 a → p ≠ endCoord S (t, y)) :
    sourcePush W e a δ (faceCoord W (u, p)) = faceCoord W (pushProfile δ u, p) := by
  by_cases hq : ∃ t y, t ∈ Icc 0 e ∧ p = endCoord S (t, y)
  · obtain ⟨t, y, ht, rfl⟩ := hq
    have hta : a ≤ t := not_lt.1 fun hlt => hp t y ⟨ht.1, hlt⟩ rfl
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2, h.delta_le]⟩
    have hg := h.pushProfile_mem hu
    rw [← h.corner t u y ht.1 ht.2 hu.1 hu.2, sourcePush_side y ht hu1,
      bendProfile_of_le h.pos hta,
      h.corner t _ y ht.1 ht.2 (h.delta_pos.le.trans hg.1) hg.2]
  · exact h.sourcePush_face_of_ne hu fun t y ht e' => hq ⟨t, y, ht, e'⟩

/-- Every point is at the side, at the source away from the side, or left in place. -/
theorem cases_point (x : W.carrier) :
    (∃ t u y, t ∈ Icc 0 e ∧ u ∈ Icc (0 : ℝ) 1 ∧ x = sideCoord W (t, u, y)) ∨
      (∃ u p, u ∈ Icc 0 (4 * δ) ∧ (∀ t y, t ∈ Icc 0 e → p ≠ endCoord S (t, y)) ∧
        x = faceCoord W (u, p)) ∨
      ((∀ t u y, t ∈ Icc 0 e → u ∈ Icc (0 : ℝ) 1 → x ≠ sideCoord W (t, u, y)) ∧
        (∀ u p, u ∈ Icc 0 (4 * δ) → x ≠ faceCoord W (u, p)) ∧ sourcePush W e a δ x = x) := by
  by_cases hA : ∃ q : ℝ × ℝ × N.carrier, q.1 ∈ Icc 0 e ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧
      sideCoord W q = x
  · obtain ⟨⟨t, u, y⟩, ht, hu, rfl⟩ := hA
    exact Or.inl ⟨t, u, y, ht, hu, rfl⟩
  by_cases hB : ∃ q : ℝ × S.carrier, q.1 ∈ Icc 0 (4 * δ) ∧ faceCoord W q = x
  · obtain ⟨⟨u, p⟩, hu, rfl⟩ := hB
    refine Or.inr (Or.inl ⟨u, p, hu, fun t y ht hp => hA ⟨(t, u, y), ht,
      ⟨hu.1, by linarith [hu.2, h.delta_le]⟩, ?_⟩, rfl⟩)
    rw [hp, h.corner t u y ht.1 ht.2 hu.1 hu.2]
  refine Or.inr (Or.inr ⟨fun t u y ht hu hx => hA ⟨_, ht, hu, hx.symm⟩,
    fun u p hu hx => hB ⟨_, hu, hx.symm⟩, ?_⟩)
  rw [sourcePush, dif_neg hA, dif_neg hB]

omit h in
theorem sourceSink_side {t : ℝ} (v : Icc (0 : ℝ) 1) (y : N.carrier) (ht : t ∈ Icc 0 e) :
    sourceSink W e a δ (v, endCoord S (t, y)) =
      sideCoord W (t, v * bendDepth a δ t, y) := by
  have hex : ∃ z : ℝ × N.carrier, z.1 ∈ Icc 0 e ∧ endCoord S z = endCoord S (t, y) :=
    ⟨(t, y), ht, rfl⟩
  rw [sourceSink, dif_pos hex, endCoord_inj hex.choose_spec.1.1 ht.1 hex.choose_spec.2]

omit h in
theorem sourceSink_face_of_ne {p : S.carrier} (v : Icc (0 : ℝ) 1)
    (hp : ∀ t y, t ∈ Icc 0 e → p ≠ endCoord S (t, y)) :
    sourceSink W e a δ (v, p) = faceCoord W (v * δ, p) := by
  rw [sourceSink, dif_neg ?_]
  rintro ⟨⟨t, y⟩, ht, hq⟩
  exact hp t y ht hq.symm

/-- Away from the side the cylinder is mapped into the collar of the source. -/
theorem sourceSink_face {p : S.carrier} (v : Icc (0 : ℝ) 1)
    (hp : ∀ t y, t ∈ Ico 0 a → p ≠ endCoord S (t, y)) :
    sourceSink W e a δ (v, p) = faceCoord W (v * δ, p) := by
  by_cases hq : ∃ t y, t ∈ Icc 0 e ∧ p = endCoord S (t, y)
  · obtain ⟨t, y, ht, rfl⟩ := hq
    have hta : a ≤ t := not_lt.1 fun hlt => hp t y ⟨ht.1, hlt⟩ rfl
    rw [sourceSink_side v y ht, bendDepth_of_le h.pos hta,
      h.corner t _ y ht.1 ht.2 (h.mul_delta_mem v).1 (h.mul_delta_mem v).2]
  · exact sourceSink_face_of_ne v fun t y ht e' => hq ⟨t, y, ht, e'⟩

omit h in
theorem isOpen_endRegion (c : ℝ) :
    IsOpen (S.outCollar '' {p : EuclideanHalfSpace 1 × N.carrier | halfLineCoord p.1 < c}) :=
  S.isLocalDiffeomorph_outCollar.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)

omit h in
theorem setOf_forall_ne_endCoord (c : ℝ) :
    {p : S.carrier | ∀ t y, t ∈ Ico 0 c → p ≠ endCoord S (t, y)} =
      (S.outCollar '' {p : EuclideanHalfSpace 1 × N.carrier | halfLineCoord p.1 < c})ᶜ := by
  ext p
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image]
  constructor
  · rintro hp ⟨⟨s, y⟩, hs, rfl⟩
    exact hp (halfLineCoord s) y ⟨halfLineCoord_nonneg s, hs⟩
      (congrArg (fun s => S.outCollar (s, y)) (halfLineMk_coord s).symm)
  · rintro hp t y ht rfl
    exact hp ⟨(halfLineMk t, y), by simpa [halfLineCoord_mk_of_nonneg ht.1] using ht.2, rfl⟩

/-- The push is continuous. -/
theorem continuous_sourcePush : Continuous (sourcePush W e a δ) := by
  let P : Set S.carrier := {p | ∀ t y, t ∈ Ico 0 a → p ≠ endCoord S (t, y)}
  have hP : IsCompact P := by
    rw [show P = _ from setOf_forall_ne_endCoord a]
    exact (isOpen_endRegion a).isClosed_compl.isCompact
  let A : Set W.carrier := sideCoord W '' (Icc 0 e ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))
  let B : Set W.carrier := faceCoord W '' (Icc 0 (4 * δ) ×ˢ P)
  let O₁ : Set W.carrier :=
    W.outCollar '' {q : EuclideanHalfSpace 1 × (cylinder N).carrier | halfLineCoord q.1 < a}
  let O₂ : Set W.carrier := W.sourceCollar ''
    {q : EuclideanHalfSpace 1 × S.carrier | collarProfile (halfLineCoord q.1) < 3 * δ}
  have hB0 : IsCompact (Icc 0 (4 * δ) ×ˢ P) := isCompact_Icc.prod hP
  have hA0 : IsCompact (Icc 0 e ×ˢ (Icc (0 : ℝ) 1 ×ˢ (univ : Set N.carrier))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  have hBsub : Icc 0 (4 * δ) ×ˢ P ⊆ {q : ℝ × S.carrier | q.1 < 1 / 2} := fun q hq => by
    show q.1 < 1 / 2
    linarith [hq.1.2, h.delta_le]
  have hprof : ∀ t : EuclideanHalfSpace 1, -(1 / 2) < halfLineCoord t := fun t => by
    linarith [halfLineCoord_nonneg t]
  have hC : IsClosed (O₁ ∪ O₂)ᶜ := ((W.isLocalDiffeomorph_outCollar.isOpenMap _
    (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)).union
    (W.isLocalDiffeomorph_sourceCollar.isOpenMap _ (isOpen_lt
      (contDiffOn_collarProfile.continuousOn.comp_continuous
        (continuous_halfLineCoord.comp continuous_fst) fun q => hprof q.1)
      continuous_const))).isClosed_compl
  have hcover : A ∪ B ∪ (O₁ ∪ O₂)ᶜ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ O₁ ∪ O₂
    swap
    · exact Or.inr hx
    refine Or.inl ?_
    rcases hx with ⟨⟨s, c⟩, hs, rfl⟩ | ⟨⟨s, p⟩, hs, rfl⟩
    · refine Or.inl ⟨(halfLineCoord s, (cylinderDiffeomorph N c).1, (cylinderDiffeomorph N c).2),
        ⟨⟨halfLineCoord_nonneg s, (show _ < a from hs).le.trans h.lt.le⟩,
          (cylinderDiffeomorph N c).1.2, mem_univ _⟩, ?_⟩
      show W.outCollar _ = _
      rw [halfLineMk_coord, projIcc_val]
      exact congrArg (fun z => W.outCollar (s, z)) ((cylinderDiffeomorph N).symm_apply_apply c)
    · have hu0 : 0 ≤ collarProfile (halfLineCoord s) :=
        collarProfile_nonneg (halfLineCoord_nonneg s)
      have hu : collarProfile (halfLineCoord s) ∈ Icc 0 (4 * δ) :=
        ⟨hu0, by linarith [show collarProfile (halfLineCoord s) < 3 * δ from hs, h.delta_pos]⟩
      have hx : faceCoord W (collarProfile (halfLineCoord s), p) = W.sourceCollar (s, p) := by
        rw [faceCoord, collarProfileInv_collarProfile (hprof s), halfLineMk_coord]
      by_cases hp : ∃ t y, t ∈ Ico 0 a ∧ p = endCoord S (t, y)
      · obtain ⟨t, y, ht, rfl⟩ := hp
        exact Or.inl ⟨(t, _, y), ⟨⟨ht.1, ht.2.le.trans h.lt.le⟩,
          ⟨hu.1, show collarProfile (halfLineCoord s) ≤ 1 by linarith [hu.2, h.delta_le]⟩,
            mem_univ _⟩,
          (h.corner t _ y ht.1 (ht.2.le.trans h.lt.le) hu.1 hu.2).trans hx⟩
      · exact Or.inr ⟨_, ⟨hu, fun t y ht hpe => hp ⟨t, y, ht, hpe⟩⟩, hx⟩
  rw [← continuousOn_univ, ← hcover]
  refine ((ContinuousOn.union_of_isClosed ?_ ?_
    (hA0.image (continuous_sideCoord W)).isClosed
    (hB0.image_of_continuousOn ((continuousOn_faceCoord W).mono hBsub)).isClosed)).union_of_isClosed
    ?_ ((hA0.image (continuous_sideCoord W)).isClosed.union
      (hB0.image_of_continuousOn ((continuousOn_faceCoord W).mono hBsub)).isClosed) hC
  · refine continuousOn_image_of_comp hA0 (continuous_sideCoord W).continuousOn
      (ContinuousOn.congr ?_ fun q hq => sourcePush_side q.2.2 hq.1 hq.2.1)
    exact (continuous_sideCoord W).comp_continuousOn (continuous_fst.continuousOn.prodMk
      (((contDiff_bendProfile a δ).continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn.prodMk
        (continuous_snd.comp continuous_snd).continuousOn))
  · refine continuousOn_image_of_comp hB0 ((continuousOn_faceCoord W).mono hBsub)
      (ContinuousOn.congr ?_ fun q hq => h.sourcePush_face hq.1 hq.2)
    exact (continuousOn_faceCoord W).comp
      (((contDiff_pushProfile δ).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => show pushProfile δ q.1 < 1 / 2 by
        linarith [(h.pushProfile_mem hq.1).2, h.delta_le]
  · refine continuousOn_id.congr fun x hx => ?_
    rcases h.cases_point x with ⟨t, u, y, ht, hu, rfl⟩ | ⟨u, p, hu, hp, rfl⟩ | ⟨-, -, hfix⟩
    · have hta : a ≤ t := not_lt.1 fun hlt => hx (Or.inl ⟨(halfLineMk t, _), by
        simpa [halfLineCoord_mk_of_nonneg ht.1] using hlt, rfl⟩)
      rw [sourcePush_side y ht hu, bendProfile_of_le h.pos hta,
        pushProfile_of_le h.delta_pos ?_, id]
      by_contra hlt
      refine hx (Or.inr ⟨(halfLineMk (collarProfileInv u), endCoord S (t, y)), ?_,
        (h.corner t u y ht.1 ht.2 hu.1 (by linarith [not_le.1 hlt, h.delta_pos])).symm⟩)
      show collarProfile (halfLineCoord (halfLineMk _)) < 3 * δ
      have hu2 : u < 1 / 2 := by linarith [not_le.1 hlt, h.delta_le, h.delta_pos]
      rw [halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hu.1 hu2),
        collarProfile_collarProfileInv hu2]
      exact not_le.1 hlt
    · rw [h.sourcePush_face_of_ne hu hp, pushProfile_of_le h.delta_pos ?_, id]
      by_contra hlt
      refine hx (Or.inr ⟨(halfLineMk (collarProfileInv u), p), ?_, rfl⟩)
      show collarProfile (halfLineCoord (halfLineMk _)) < 3 * δ
      have hu2 : u < 1 / 2 := by linarith [hu.2, h.delta_le]
      rw [halfLineCoord_mk_of_nonneg (collarProfileInv_nonneg hu.1 hu2),
        collarProfile_collarProfileInv hu2]
      exact not_le.1 hlt
    · exact hfix

/-- The map of the cylinder over the source is continuous. -/
theorem continuous_sourceSink : Continuous (sourceSink W e a δ) := by
  let P : Set S.carrier := {p | ∀ t y, t ∈ Ico 0 a → p ≠ endCoord S (t, y)}
  have hP : IsCompact P := by
    rw [show P = _ from setOf_forall_ne_endCoord a]
    exact (isOpen_endRegion a).isClosed_compl.isCompact
  let f : Icc (0 : ℝ) 1 × ℝ × N.carrier → Icc (0 : ℝ) 1 × S.carrier :=
    fun q => (q.1, endCoord S q.2)
  let K : Set (Icc (0 : ℝ) 1 × ℝ × N.carrier) := univ ×ˢ (Icc 0 e ×ˢ univ)
  have hK : IsCompact K := isCompact_univ.prod (isCompact_Icc.prod isCompact_univ)
  have hf : Continuous f := continuous_fst.prodMk ((continuous_endCoord S).comp continuous_snd)
  have hcover : f '' K ∪ univ ×ˢ P = univ := by
    refine eq_univ_of_forall fun q => ?_
    by_cases hq : q.2 ∈ P
    · exact Or.inr ⟨mem_univ _, hq⟩
    obtain ⟨t, y, ht, hty⟩ : ∃ t y, t ∈ Ico 0 a ∧ q.2 = endCoord S (t, y) := by
      by_contra hc
      exact hq fun t y ht hpe => hc ⟨t, y, ht, hpe⟩
    exact Or.inl ⟨(q.1, t, y), ⟨mem_univ _, ⟨ht.1, ht.2.le.trans h.lt.le⟩, mem_univ _⟩,
      Prod.ext rfl hty.symm⟩
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.image hf).isClosed
    (isClosed_univ.prod hP.isClosed)
  · refine continuousOn_image_of_comp hK hf.continuousOn
      (ContinuousOn.congr ?_ fun q hq => sourceSink_side q.1 q.2.2 hq.2.1)
    exact ((continuous_sideCoord W).comp ((continuous_fst.comp continuous_snd).prodMk
      (((continuous_subtype_val.comp continuous_fst).mul ((contDiff_bendDepth a δ).continuous.comp
        (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))).continuousOn
  · refine ContinuousOn.congr ?_ fun q hq => h.sourceSink_face q.1 hq.2
    exact (continuousOn_faceCoord W).comp
      (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
        continuous_snd).continuousOn fun q _ => show (q.1 : ℝ) * δ < 1 / 2 by
          linarith [(h.mul_delta_mem q.1).2, h.delta_le]

/-- The push takes every point of the side to the end of its segment over the target. -/
theorem sourcePush_sidePoint (u : Icc (0 : ℝ) 1) (y : N.carrier) :
    sourcePush W e a δ (sidePoint W u y) = sidePoint W 1 y := by
  have hu : sidePoint W u y = sideCoord W (0, (u : ℝ), y) := by
    rw [sideCoord_zero_left, projIcc_val]
  rw [hu, sourcePush_side y ⟨le_rfl, h.zero_le_e⟩ u.2, bendProfile_of_nonpos h.pos le_rfl,
    sideCoord_zero_left, projIcc_right]
  rfl

/-- The push fixes the target. -/
theorem sourcePush_targetCollar (p : S'.carrier) :
    sourcePush W e a δ (W.targetCollar (halfLineMk 0, p)) = W.targetCollar (halfLineMk 0, p) := by
  rcases h.cases_point (W.targetCollar (halfLineMk 0, p)) with
    ⟨t, u, y, ht, hu, hx⟩ | ⟨u, q, -, -, hx⟩ | ⟨-, -, hfix⟩
  · rw [hx, sourcePush_side y ht hu]
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [sideCoord_zero_left] at hx ⊢
      rw [sideCoord_zero_left, bendProfile_of_nonpos h.pos le_rfl,
        (exists_of_targetCollar_eq_sidePoint W hx).2, projIcc_right]
      rfl
    have hu1 : u = 1 := by
      rcases hu.1.eq_or_lt with rfl | hu0
      · refine absurd hx (Ne.symm ?_)
        rw [h.corner t 0 y ht.1 ht.2 le_rfl (by linarith [h.delta_pos])]
        exact fun he => disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨_, he⟩
          ⟨_, rfl⟩
      refine hu.2.eq_or_lt.resolve_right fun hlt => ?_
      have hb : W.targetCollar (halfLineMk 0, p) ∈
          ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary W.carrier := by
        rw [W.boundary_eq]
        exact Or.inl (Or.inr ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩)
      rw [hx] at hb
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
        (isInteriorPoint_sideCoord W ht0 ⟨hu0, hlt⟩ y)
    subst hu1
    rw [bendProfile_one h.delta_pos h.three_mul_le_one]
  · exact absurd ⟨_, rfl⟩ (disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨_, hx.symm⟩)
  · exact hfix

/-- The cylinder starts on the source. -/
theorem sourceSink_zero (p : S.carrier) :
    sourceSink W e a δ (0, p) = W.sourceCollar (halfLineMk 0, p) := by
  by_cases hq : ∃ t y, t ∈ Icc 0 e ∧ p = endCoord S (t, y)
  · obtain ⟨t, y, ht, rfl⟩ := hq
    rw [sourceSink_side 0 y ht, Icc.coe_zero, zero_mul,
      h.corner t 0 y ht.1 ht.2 le_rfl (by linarith [h.delta_pos]), faceCoord_zero_left]
  · rw [sourceSink_face_of_ne 0 fun t y ht hp => hq ⟨t, y, ht, hp⟩, Icc.coe_zero, zero_mul,
      faceCoord_zero_left]

/-- The cylinder ends on the pushed source. -/
theorem sourceSink_one (p : S.carrier) :
    sourceSink W e a δ (1, p) = sourcePush W e a δ (W.sourceCollar (halfLineMk 0, p)) := by
  have h40 : (0 : ℝ) ∈ Icc 0 (4 * δ) := ⟨le_rfl, by linarith [h.delta_pos]⟩
  rw [← faceCoord_zero_left]
  by_cases hq : ∃ t y, t ∈ Icc 0 e ∧ p = endCoord S (t, y)
  · obtain ⟨t, y, ht, rfl⟩ := hq
    rw [sourceSink_side 1 y ht, ← h.corner t 0 y ht.1 ht.2 le_rfl h40.2,
      sourcePush_side y ht ⟨le_rfl, zero_le_one⟩, Icc.coe_one, one_mul,
      bendProfile_zero_right h.delta_pos]
  · have hp : ∀ t y, t ∈ Icc 0 e → p ≠ endCoord S (t, y) := fun t y ht hp => hq ⟨t, y, ht, hp⟩
    rw [sourceSink_face_of_ne 1 hp, h.sourcePush_face_of_ne h40 hp, Icc.coe_one, one_mul,
      pushProfile_zero h.delta_pos]

/-- On the end the cylinder runs along the segment of the side. -/
theorem sourceSink_end (v : Icc (0 : ℝ) 1) (y : N.carrier) :
    sourceSink W e a δ (v, S.outCollar (halfLineMk 0, y)) = sidePoint W v y := by
  show sourceSink W e a δ (v, endCoord S (0, y)) = _
  rw [sourceSink_side v y ⟨le_rfl, h.zero_le_e⟩, bendDepth_of_nonpos h.pos le_rfl, mul_one,
    sideCoord_zero_left, projIcc_val]

/-- The push identifies the points of one segment of the side and no others. -/
theorem sourcePush_eq_sourcePush {x x' : W.carrier}
    (he : sourcePush W e a δ x = sourcePush W e a δ x') :
    x = x' ∨ ∃ y u u', x = sidePoint W u y ∧ x' = sidePoint W u' y := by
  rcases h.cases_point x with ⟨t, u, y, ht, hu, rfl⟩ | ⟨u, p, hu, hp, rfl⟩ | ⟨hA, hB, hfix⟩ <;>
    rcases h.cases_point x' with
      ⟨t', u', y', ht', hu', rfl⟩ | ⟨u', p', hu', hp', rfl⟩ | ⟨hA', hB', hfix'⟩
  · rw [sourcePush_side y ht hu, sourcePush_side y' ht' hu'] at he
    obtain ⟨rfl, hb, rfl⟩ := sideCoord_inj W ht.1 ht'.1 (h.bend_mem hu) (h.bend_mem hu') he
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact Or.inr ⟨y, _, _, sideCoord_zero_left W u y, sideCoord_zero_left W u' y⟩
    · exact Or.inl (by rw [(bendProfile_strictMono h.pos h.delta_pos ht0).injective hb])
  · rw [sourcePush_side y ht hu, h.sourcePush_face_of_ne hu' hp'] at he
    exact absurd (h.meet _ _ _ _ _ ht (h.bend_mem hu)
      ⟨h.delta_pos.le.trans (h.pushProfile_mem hu').1, (h.pushProfile_mem hu').2⟩ he).2
      (hp' t y ht)
  · rw [sourcePush_side y ht hu, hfix'] at he
    exact absurd he.symm (hA' _ _ _ ht (h.bend_mem hu))
  · rw [h.sourcePush_face_of_ne hu hp, sourcePush_side y' ht' hu'] at he
    exact absurd (h.meet _ _ _ _ _ ht' (h.bend_mem hu')
      ⟨h.delta_pos.le.trans (h.pushProfile_mem hu).1, (h.pushProfile_mem hu).2⟩ he.symm).2
      (hp t' y' ht')
  · rw [h.sourcePush_face_of_ne hu hp, h.sourcePush_face_of_ne hu' hp'] at he
    have hg := h.pushProfile_mem hu
    have hg' := h.pushProfile_mem hu'
    obtain ⟨hb, rfl⟩ := faceCoord_inj W
      ⟨h.delta_pos.le.trans hg.1, by linarith [hg.2, h.delta_le]⟩
      ⟨h.delta_pos.le.trans hg'.1, by linarith [hg'.2, h.delta_le]⟩ he
    exact Or.inl (by rw [(pushProfile_strictMono h.delta_pos).injective hb])
  · rw [h.sourcePush_face_of_ne hu hp, hfix'] at he
    exact absurd he.symm
      (hB' _ _ ⟨h.delta_pos.le.trans (h.pushProfile_mem hu).1, (h.pushProfile_mem hu).2⟩)
  · rw [hfix, sourcePush_side y' ht' hu'] at he
    exact absurd he (hA _ _ _ ht' (h.bend_mem hu'))
  · rw [hfix, h.sourcePush_face_of_ne hu' hp'] at he
    exact absurd he
      (hB _ _ ⟨h.delta_pos.le.trans (h.pushProfile_mem hu').1, (h.pushProfile_mem hu').2⟩)
  · exact Or.inl (hfix.symm.trans (he.trans hfix'))

/-- The map of the cylinder is injective. -/
theorem sourceSink_injective : Injective (sourceSink W e a δ) := by
  rintro ⟨v, p⟩ ⟨v', p'⟩ he
  have hδ0 := h.delta_pos
  have hψ : ∀ t, 0 < bendDepth a δ t := fun t => hδ0.trans_le (le_bendDepth h.delta_le_one)
  by_cases hp : ∃ t y, t ∈ Icc 0 e ∧ p = endCoord S (t, y) <;>
    by_cases hp' : ∃ t y, t ∈ Icc 0 e ∧ p' = endCoord S (t, y)
  · obtain ⟨t, y, ht, rfl⟩ := hp
    obtain ⟨t', y', ht', rfl⟩ := hp'
    rw [sourceSink_side v y ht, sourceSink_side v' y' ht'] at he
    obtain ⟨rfl, hb, rfl⟩ := sideCoord_inj W ht.1 ht'.1 (h.mul_depth_mem v) (h.mul_depth_mem v') he
    rw [Subtype.ext (mul_right_cancel₀ (hψ t).ne' hb)]
  · obtain ⟨t, y, ht, rfl⟩ := hp
    rw [sourceSink_side v y ht,
      sourceSink_face_of_ne v' fun t y ht hq => hp' ⟨t, y, ht, hq⟩] at he
    exact absurd ⟨t, y, ht, (h.meet _ _ _ _ _ ht (h.mul_depth_mem v) (h.mul_delta_mem v') he).2⟩
      hp'
  · obtain ⟨t', y', ht', rfl⟩ := hp'
    rw [sourceSink_side v' y' ht',
      sourceSink_face_of_ne v fun t y ht hq => hp ⟨t, y, ht, hq⟩] at he
    exact absurd ⟨t', y', ht', (h.meet _ _ _ _ _ ht' (h.mul_depth_mem v') (h.mul_delta_mem v)
      he.symm).2⟩ hp
  · rw [sourceSink_face_of_ne v fun t y ht hq => hp ⟨t, y, ht, hq⟩,
      sourceSink_face_of_ne v' fun t y ht hq => hp' ⟨t, y, ht, hq⟩] at he
    obtain ⟨hb, rfl⟩ := faceCoord_inj W
      ⟨(h.mul_delta_mem v).1, by linarith [(h.mul_delta_mem v).2, h.delta_le]⟩
      ⟨(h.mul_delta_mem v').1, by linarith [(h.mul_delta_mem v').2, h.delta_le]⟩ he
    rw [Subtype.ext (mul_right_cancel₀ hδ0.ne' hb)]

/-- The two maps meet in the source alone. -/
theorem sourcePush_eq_sourceSink_iff {x : W.carrier} {v : Icc (0 : ℝ) 1} {p : S.carrier} :
    sourcePush W e a δ x = sourceSink W e a δ (v, p) ↔
      v = 1 ∧ Quot.mk W.SameSegment x = Quot.mk _ (W.sourceCollar (halfLineMk 0, p)) := by
  constructor
  · intro he
    have hv : ∀ {c d : ℝ}, 0 < c → d = (v : ℝ) * c → c ≤ d → v = 1 := fun {c d} hc hd hle =>
      Subtype.ext (le_antisymm v.2.2
        (le_of_mul_le_mul_right (by rwa [Icc.coe_one, one_mul, ← hd]) hc))
    by_cases hp : ∃ t y, t ∈ Icc 0 e ∧ p = endCoord S (t, y)
    · obtain ⟨t, y, ht, rfl⟩ := hp
      rw [sourceSink_side v y ht] at he
      rcases h.cases_point x with ⟨t', u, y', ht', hu, rfl⟩ | ⟨u, q, hu, hq, rfl⟩ | ⟨hA, -, hfix⟩
      · rw [sourcePush_side y' ht' hu] at he
        obtain ⟨rfl, hb, rfl⟩ := sideCoord_inj W ht'.1 ht.1 (h.bend_mem hu) (h.mul_depth_mem v) he
        obtain rfl := hv (h.delta_pos.trans_le (le_bendDepth h.delta_le_one)) hb
          (bendProfile_mem h.delta_pos h.three_mul_le_one hu).1
        refine ⟨rfl, ?_⟩
        rw [Icc.coe_one, one_mul, ← bendProfile_zero_right h.delta_pos] at hb
        rw [← faceCoord_zero_left, ← h.corner t' 0 y' ht'.1 ht'.2 le_rfl
          (by linarith [h.delta_pos])]
        rcases ht'.1.eq_or_lt with rfl | ht0
        · rw [sideCoord_zero_left, sideCoord_zero_left]
          exact mk_sidePoint W _ _ _
        · rw [(bendProfile_strictMono h.pos h.delta_pos ht0).injective hb]
      · rw [h.sourcePush_face_of_ne hu hq] at he
        exact absurd (h.meet _ _ _ _ _ ht (h.mul_depth_mem v)
          ⟨h.delta_pos.le.trans (h.pushProfile_mem hu).1, (h.pushProfile_mem hu).2⟩ he.symm).2
          (hq t y ht)
      · rw [hfix] at he
        exact absurd he (hA _ _ _ ht (h.mul_depth_mem v))
    · rw [sourceSink_face_of_ne v fun t y ht hq => hp ⟨t, y, ht, hq⟩] at he
      rcases h.cases_point x with ⟨t', u, y', ht', hu, rfl⟩ | ⟨u, q, hu, hq, rfl⟩ | ⟨-, hB, hfix⟩
      · rw [sourcePush_side y' ht' hu] at he
        exact absurd ⟨t', y', ht', (h.meet _ _ _ _ _ ht' (h.bend_mem hu) (h.mul_delta_mem v) he).2⟩
          hp
      · rw [h.sourcePush_face_of_ne hu hq] at he
        obtain ⟨hb, rfl⟩ := faceCoord_inj W
          ⟨h.delta_pos.le.trans (h.pushProfile_mem hu).1,
            by linarith [(h.pushProfile_mem hu).2, h.delta_le]⟩
          ⟨(h.mul_delta_mem v).1, by linarith [(h.mul_delta_mem v).2, h.delta_le]⟩ he
        obtain rfl := hv h.delta_pos hb (h.pushProfile_mem hu).1
        rw [Icc.coe_one, one_mul] at hb
        obtain rfl := (pushProfile_strictMono h.delta_pos).injective
          (hb.trans (pushProfile_zero h.delta_pos).symm)
        exact ⟨rfl, by rw [faceCoord_zero_left]⟩
      · rw [hfix] at he
        exact absurd he (hB _ _ (h.mul_delta_mem v))
  · rintro ⟨rfl, he⟩
    rw [h.sourceSink_one]
    rcases (collapsed_mk_eq_iff W).1 he with rfl | ⟨y, u, u', rfl, hx⟩
    · rfl
    · rw [hx, h.sourcePush_sidePoint, h.sourcePush_sidePoint]

/-- The two maps cover the cobordism. -/
theorem range_sourceSink_union_range_sourcePush :
    range (sourceSink W e a δ) ∪ range (sourcePush W e a δ) = univ := by
  refine eq_univ_of_forall fun x => ?_
  rcases h.cases_point x with ⟨t, u, y, ht, hu, rfl⟩ | ⟨u, p, hu, hp, rfl⟩ | ⟨-, -, hfix⟩
  · have hψ : 0 < bendDepth a δ t := h.delta_pos.trans_le (le_bendDepth h.delta_le_one)
    rcases le_total u (bendDepth a δ t) with hle | hle
    · refine Or.inl ⟨(⟨u / bendDepth a δ t, div_nonneg hu.1 hψ.le, (div_le_one hψ).2 hle⟩,
        endCoord S (t, y)), ?_⟩
      rw [sourceSink_side _ y ht]
      simp [hψ.ne']
    · obtain ⟨v, hv, hvu⟩ := exists_bendProfile_eq h.delta_pos h.three_mul_le_one
        (show u ∈ Icc (bendDepth a δ t) 1 from ⟨hle, hu.2⟩)
      exact Or.inr ⟨sideCoord W (t, v, y), by rw [sourcePush_side y ht hv, hvu]⟩
  · rcases le_total u δ with hle | hle
    · refine Or.inl ⟨(⟨u / δ, div_nonneg hu.1 h.delta_pos.le, (div_le_one h.delta_pos).2 hle⟩,
        p), ?_⟩
      rw [sourceSink_face_of_ne _ hp]
      simp [h.delta_pos.ne']
    · obtain ⟨v, hv, hvu⟩ := exists_pushProfile_eq h.delta_pos
        (show 3 * δ ≤ 4 * δ by linarith [h.delta_pos]) (show u ∈ Icc δ (4 * δ) from ⟨hle, hu.2⟩)
      exact Or.inr ⟨faceCoord W (v, p), by rw [h.sourcePush_face_of_ne hv hp, hvu]⟩
  · exact Or.inr ⟨x, hfix⟩

end IsPushData

end ShortProofs.TuraevViroExtended
