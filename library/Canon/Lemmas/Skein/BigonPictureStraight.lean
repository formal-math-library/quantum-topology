/-
Straightening a framed tangle of the box near a regular level, by one rule for all the framed
tangles which agree with it near the level.
-/
import Canon.Lemmas.Skein.BigonPictureColumn
import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.CarrierJets

/-!
# Straightening near a regular level by one rule

A framed tangle of the box is straightened near a regular level by moving the strands of a band
of regular levels to vertical lines in the plane `y = 0` and then turning the framing vectors
to `(0, -1, 0)` (`Canon.Lemmas.Tangle.LevelStraighten`).  Here this is done by a *rule*: one map
`J` of points with vectors, which depends only on the given framed tangle `B₀` and moves every
framed tangle which has the points and the framing vectors of `B₀` at the heights of the band
(`Skein.Bigon.IsMoveOf`).  So several framed tangles which agree near the level are straightened
together and stay the same framed set where they were the same.

The displacement of the points is `TangleB.levelShift`.  A framing vector at a point of `B₀`
follows the velocity of `B₀` there; this velocity is a function of the point
(`TangleB.velocityAt`), and a framed tangle with the same points near a point has a parallel
velocity there (`TangleB.exists_mem_jets_of_carrier_inter_subset`), so the rule
`TangleB.straightenRule` straightens it as well.  The flattening rule
`Skein.Bigon.flattenRule` only turns the vectors.

## Main definitions

* `TangleB.velocityAt`: the velocity of a tangle at a point.
* `TangleB.straightenRule`: the rule which straightens a band of regular levels of a tangle.
* `Skein.Bigon.flattenRule`: the rule which turns the vectors near a level to `(0, -1, 0)`.

## Main statements

* `TangleB.IsLevelWord.exists_isLevelBand_lt`: a thin band of regular levels around a regular
  level, whose function moves the points of the band by little.
* `TangleB.IsLevelBand.of_carrier`: a band of regular levels of a tangle is one of every tangle
  with the same points at the heights of the band.
* `FramedTangleB.framing_levelStraighten`: the framing of a straightened framed tangle is the
  image of its framing under the straightening rule.
* `Skein.Bigon.exists_isMoveOf_straightenRule`, `Skein.Bigon.exists_isMoveOf_flattenRule`: the
  two rules move the framed tangles.
* `Skein.Bigon.exists_move_isVerticalAt`: one rule moves a framed tangle, and every framed
  tangle which agrees with it near a regular level, to framed tangles which are vertical and
  flat near the level, with the same number of points on it.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace TangleB

variable {a c a' c' : ℕ}

/-- A regular level inside the box of a tangle lies in a band of regular levels of half width
less than `ε`, with the same sign word, over which the tangle is a bundle of strands, and the
function of the band moves the first coordinates of the points of the band by less than `ε`. -/
theorem IsLevelWord.exists_isLevelBand_lt {S : TangleB a c} {ζ : ℝ} {l : List Bool}
    (hl : S.IsLevelWord 0 S.width ζ l) (hζ : 0 < ζ ∧ ζ < S.height) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (ξ : ℝ → ℝ), δ < ε ∧ S.IsLevelBand ζ δ ξ ∧
      (∀ z, |z - ζ| < δ → S.IsLevelWord 0 S.width z l) ∧
      ∀ p ∈ S.carrier, |p.2.2 - ζ| < δ → |ξ p.1 - p.1| < ε := by
  -- the levels near `ζ` are regular
  have hW := IsLevelWord.eventually (isSmoothFamily_const S) (e := 0) hl
  rw [nhds_prod_eq] at hW
  obtain ⟨δ₁, hδ₁, hW'⟩ := Metric.eventually_nhds_iff.1 hW.curry.self_of_nhds
  replace hW' : ∀ z, |z - ζ| < δ₁ → z ∈ Icc 0 S.height → S.IsLevelWord 0 S.width z l :=
    fun z hz hzI => hW' (by rwa [Real.dist_eq]) hzI
  obtain ⟨-, js, hmem, hpw, hne, -⟩ := hl
  have hlev : ∀ j ∈ S.jets, j.1.2.2 = ζ → j ∈ js := fun j hj hz =>
    (hmem j).2 ⟨hj, hz, S.fst_mem_Ioo_of_mem_jets hj⟩
  have hdist : ∀ j ∈ js, ∀ k ∈ js, j.1.1 = k.1.1 → j = k := fun j hj k hk e =>
    List.inj_on_of_nodup_map ((List.pairwise_map.2 hpw).imp fun h => h.ne) hj hk e
  -- the points of the level are separated, by a distance which is also smaller than `ε`
  obtain ⟨r₀, hr₀, hsep₀⟩ := exists_pos_forall_three_mul_le (js.map fun j => j.1.1)
  obtain ⟨r, hr, hrr₀, hrε⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ ε :=
    ⟨min r₀ ε, lt_min hr₀ hε, min_le_left _ _, min_le_right _ _⟩
  have hsep : ∀ x ∈ js.map (fun j => j.1.1), ∀ y ∈ js.map (fun j => j.1.1), x ≠ y →
      3 * r ≤ |x - y| := fun x hx y hy hxy => by linarith [hsep₀ x hx y hy hxy]
  have hsep' : ∀ j ∈ js, ∀ k ∈ js, j ≠ k → 3 * r ≤ |j.1.1 - k.1.1| := fun j hj k hk hjk =>
    hsep _ (List.mem_map_of_mem hj) _ (List.mem_map_of_mem hk) fun e => hjk (hdist j hj k hk e)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_contDiff_eq_near _ hr hsep id
  have hξeq' : ∀ j ∈ js, ∀ x, |x - j.1.1| < r → ξ x = j.1.1 := fun j hj x hx =>
    hξeq _ (List.mem_map_of_mem hj) x hx
  have hopen : ∀ x₀ : ℝ, IsOpen {p : ℝ × ℝ × ℝ | |p.1 - x₀| < r} := fun x₀ =>
    isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const
  -- neighbourhoods of the points of the level
  have hU : ∀ j ∈ js, ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ j.1 ∈ U ∧
      (∀ p ∈ U, |p.1 - j.1.1| < r) ∧
      ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p ∈ U → q ∈ U → p.2.2 = q.2.2 → p = q := by
    intro j hj
    obtain ⟨V, hV, hVinj⟩ := S.exists_nhds_forall_height_eq ((hmem j).1 hj).1 (hne j hj)
    obtain ⟨W, hWV, hWo, hjW⟩ := mem_nhds_iff.1 hV
    exact ⟨W ∩ {p | |p.1 - j.1.1| < r}, hWo.inter (hopen _),
      ⟨hjW, by simpa using hr⟩, fun p hp => hp.2,
      fun p hp q hq hpU hqU => hVinj p hp q hq (hWV hpU.1) (hWV hqU.1)⟩
  choose! U hUo hUmem hUx hUinj using hU
  -- the other points of the tangle stay away from the level
  have hK : IsCompact (S.carrier \ ⋃ j ∈ js, U j) :=
    S.isCompact_carrier.diff (isOpen_biUnion fun j hj => hUo j hj)
  obtain ⟨δ₂, hδ₂, hfar⟩ := exists_pos_forall_le_abs_sub hK
    (f := fun q : ℝ × ℝ × ℝ => q.2.2) continuous_snd.snd.continuousOn (ζ := ζ) (by
      rintro q ⟨hq, hnot⟩ hz
      rw [carrier_eq_image_jets] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have hjs := hlev j hj hz
      exact hnot (mem_biUnion hjs (hUmem j hjs)))
  obtain ⟨δ, hδ, hδ1, hδ2, hδζ, hδh', hδε⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < δ₂ ∧ δ < ζ ∧
      δ < S.height - ζ ∧ δ < ε := by
    have h0 : 0 < min (min (min δ₁ δ₂) (min ζ (S.height - ζ))) ε :=
      lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hζ.1 (sub_pos.2 hζ.2))) hε
    have e1 := min_le_left (min (min δ₁ δ₂) (min ζ (S.height - ζ))) ε
    have e2 := min_le_right (min (min δ₁ δ₂) (min ζ (S.height - ζ))) ε
    have e3 := min_le_left (min δ₁ δ₂) (min ζ (S.height - ζ))
    have e4 := min_le_right (min δ₁ δ₂) (min ζ (S.height - ζ))
    have e5 := min_le_left δ₁ δ₂
    have e6 := min_le_right δ₁ δ₂
    have e7 := min_le_left ζ (S.height - ζ)
    have e8 := min_le_right ζ (S.height - ζ)
    exact ⟨min (min (min δ₁ δ₂) (min ζ (S.height - ζ))) ε / 2, by positivity, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  have hδh : ζ + δ < S.height := by linarith
  have hN : ∀ q ∈ S.carrier, |q.2.2 - ζ| < δ → ∃ j ∈ js, q ∈ U j := by
    intro q hq hz
    by_contra hcon
    have : q ∈ S.carrier \ ⋃ j ∈ js, U j := by
      refine ⟨hq, fun h => hcon ?_⟩
      obtain ⟨j, hj, hqU⟩ := mem_iUnion₂.1 h
      exact ⟨j, hj, hqU⟩
    linarith [hfar q this]
  have hIcc : ∀ z, |z - ζ| < δ → z ∈ Icc 0 S.height := fun z hz => by
    rw [abs_lt] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- two points of one level of the band belong to different points of the level `ζ`
  have hpair : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, |p.2.2 - ζ| < δ → q.2.2 = p.2.2 → p ≠ q →
      ∃ j ∈ js, ∃ k ∈ js, |p.1 - j.1.1| < r ∧ |q.1 - k.1.1| < r ∧ 3 * r ≤ |j.1.1 - k.1.1| := by
    intro p hp q hq hz hqz hpq
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    obtain ⟨k, hk, hqU⟩ := hN q hq (by rwa [hqz])
    refine ⟨j, hj, k, hk, hUx j hj p hpU, hUx k hk q hqU, hsep' j hj k hk ?_⟩
    rintro rfl
    exact hpq (hUinj j hj p hp q hq hpU hqU hqz.symm)
  refine ⟨δ, ξ, hδε, ⟨hδ, hδζ, hδh, hξ, ?_, ?_, ?_, ?_, ?_⟩, fun z hz =>
    hW' z (by linarith) (hIcc z hz), ?_⟩
  · intro j hj hz
    obtain ⟨-, js', hmem', -, hne', -⟩ := hW' _ (by linarith) (hIcc _ hz)
    exact hne' j ((hmem' j).2 ⟨hj, rfl, S.fst_mem_Ioo_of_mem_jets hj⟩)
  · intro p hp hz
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    have h : ξ =ᶠ[𝓝 p.1] fun _ => j.1.1 := by
      have hx : {x : ℝ | |x - j.1.1| < r} ∈ 𝓝 p.1 :=
        (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
          (hUx j hj p hpU)
      filter_upwards [hx] with x hx' using hξeq' j hj x hx'
    rw [h.deriv_eq, deriv_const]
  · intro p hp hz
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    rw [hξeq' j hj _ (hUx j hj p hpU)]
    exact S.fst_mem_Ioo_of_mem_jets ((hmem j).1 hj).1
  · intro p hp q hq hz hqz hpq e
    obtain ⟨j, hj, k, hk, h1, h2, h3⟩ := hpair p hp q hq hz hqz hpq
    rw [e] at h1
    rw [abs_lt] at h1 h2
    rcases le_abs'.1 h3 with h | h <;> linarith
  · intro p hp q hq hz hqz hlt
    obtain ⟨j, hj, k, hk, h1, h2, h3⟩ := hpair p hp q hq hz hqz (fun e => by
      rw [e] at hlt
      exact lt_irrefl _ hlt)
    rw [hξeq' j hj _ h1, hξeq' k hk _ h2]
    rw [abs_lt] at h1 h2
    rcases le_abs'.1 h3 with h | h <;> linarith
  · intro p hp hz
    obtain ⟨j, hj, hpU⟩ := hN p hp hz
    have h1 := hUx j hj p hpU
    rw [hξeq' j hj _ h1, abs_sub_comm]
    linarith

/-- A band of regular levels of a tangle is one of every tangle in a box of the same size which
has the same points at the heights of the band. -/
theorem IsLevelBand.of_carrier {S : TangleB a c} {S' : TangleB a' c'} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : S.IsLevelBand ζ δ ξ) (hw : S'.width = S.width) (hh : S'.height = S.height)
    (hc : ∀ p : ℝ × ℝ × ℝ, |p.2.2 - ζ| < δ → (p ∈ S'.carrier ↔ p ∈ S.carrier)) :
    S'.IsLevelBand ζ δ ξ where
  pos := hB.pos
  lt_level := hB.lt_level
  level_add_lt := by
    rw [hh]
    exact hB.level_add_lt
  contDiff := hB.contDiff
  vert_ne_zero := by
    intro j' hj' hz
    have hz' := abs_lt.1 hz
    obtain ⟨r, hr, v, hv, e⟩ := exists_mem_jets_of_carrier_inter_subset (T := S)
      (isOpen_lt (continuous_snd.snd.sub continuous_const).abs continuous_const)
      (fun p hp => (hc p hp.2).1 hp.1) hj' hz (by linarith [hB.lt_level])
      (by rw [hh]; linarith [hB.level_add_lt])
    rw [e]
    exact mul_ne_zero hr (hB.vert_ne_zero _ hv hz)
  deriv_eq_zero := fun p hp hz => hB.deriv_eq_zero p ((hc p hz).1 hp) hz
  apply_mem := fun p hp hz => by
    rw [hw]
    exact hB.apply_mem p ((hc p hz).1 hp) hz
  fst_ne := fun p hp q hq hz hqz hpq =>
    hB.fst_ne p ((hc p hz).1 hp) q ((hc q (by rw [hqz]; exact hz)).1 hq) hz hqz hpq
  apply_lt := fun p hp q hq hz hqz hlt =>
    hB.apply_lt p ((hc p hz).1 hp) q ((hc q (by rw [hqz]; exact hz)).1 hq) hz hqz hlt

open Classical in
/-- The velocity of a tangle at one of its points, and zero at the other points of space. -/
def velocityAt (S : TangleB a c) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if h : ∃ v, (p, v) ∈ S.jets then h.choose else 0

/-- The velocity at the point of a point with velocity of a tangle is that velocity. -/
theorem velocityAt_eq {S : TangleB a c} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ S.jets) :
    S.velocityAt j.1 = j.2 := by
  have h : ∃ v, (j.1, v) ∈ S.jets := ⟨j.2, hj⟩
  rw [velocityAt, dif_pos h]
  exact snd_eq_of_mem_jets h.choose_spec hj rfl

/-- A point of a tangle with the velocity there is a point with velocity of the tangle. -/
theorem velocityAt_mem_jets {S : TangleB a c} {p : ℝ × ℝ × ℝ} (hp : p ∈ S.carrier) :
    (p, S.velocityAt p) ∈ S.jets := by
  rw [carrier_eq_image_jets] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [velocityAt_eq hj]
  exact hj

/-- The change of a framing vector under the straightening of a band depends on the velocity
only through its direction. -/
theorem levelFrameShift_smul (ζ δ : ℝ) (ξ : ℝ → ℝ) (k : ℝ) (p : ℝ × ℝ × ℝ) {r : ℝ} (hr : r ≠ 0)
    (v ν : ℝ × ℝ × ℝ) :
    levelFrameShift ζ δ ξ k p (r • v) ν = levelFrameShift ζ δ ξ k p v ν := by
  have hlin : levelShiftVec ζ δ ξ p (r • v) = r • levelShiftVec ζ δ ξ p v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [levelShiftVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · simp only [levelShiftVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · simp only [levelShiftVec, Prod.smul_snd, smul_eq_mul, mul_zero]
  unfold levelFrameShift
  rw [hlin, smul_comm k r, smul_smul]
  congr 1
  show ν.2.2 / (r * v.2.2) * r = ν.2.2 / v.2.2
  by_cases hv : v.2.2 = 0
  · simp [hv]
  · field_simp

/-- The rule for points with vectors which straightens a band of regular levels of the tangle
`S`: the points are displaced, and a vector at a point of `S` follows the velocity of `S` there,
its horizontal component across the velocity being kept. -/
def straightenRule (S : TangleB a c) (ζ δ : ℝ) (ξ : ℝ → ℝ)
    (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (x.1 + levelShift ζ δ ξ x.1, x.2 + levelFrameShift ζ δ ξ 1 x.1 (S.velocityAt x.1) x.2)

/-- The straightening rule keeps the heights. -/
theorem straightenRule_fst_snd_snd (S : TangleB a c) (ζ δ : ℝ) (ξ : ℝ → ℝ)
    (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (straightenRule S ζ δ ξ x).1.2.2 = x.1.2.2 := by
  simp [straightenRule, levelShift]

/-- The straightening rule does not move the points with vectors at the heights outside the
band. -/
theorem straightenRule_of_le (S : TangleB a c) {ζ δ : ℝ} (ξ : ℝ → ℝ) (hδ : 0 < δ)
    {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hx : 2 * δ / 3 ≤ |x.1.2.2 - ζ|) :
    straightenRule S ζ δ ξ x = x := by
  have h0 : levelBump ζ δ x.1.2.2 = 0 := levelBump_eq_zero hδ hx
  simp [straightenRule, levelShift_of_levelBump_eq_zero h0,
    levelFrameShift_of_levelBump_eq_zero h0]

/-- In a band of regular levels of two tangles with the same points at the heights of the band,
the change of a framing vector at a point of the second tangle is computed with the velocity of
the first. -/
theorem IsLevelBand.levelFrameShift_velocityAt {S : TangleB a c} {S' : TangleB a' c'} {ζ δ : ℝ}
    {ξ : ℝ → ℝ} (hB : S.IsLevelBand ζ δ ξ) (hB' : S'.IsLevelBand ζ δ ξ)
    (hc : ∀ p : ℝ × ℝ × ℝ, |p.2.2 - ζ| < δ → (p ∈ S'.carrier ↔ p ∈ S.carrier))
    {j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj' : j' ∈ S'.jets) (ν : ℝ × ℝ × ℝ) :
    levelFrameShift ζ δ ξ 1 j'.1 j'.2 ν = levelFrameShift ζ δ ξ 1 j'.1 (S.velocityAt j'.1) ν := by
  by_cases hz : |j'.1.2.2 - ζ| < δ
  · have hz' := abs_lt.1 hz
    obtain ⟨r, hr, v, hv, e⟩ := exists_mem_jets_of_carrier_inter_subset (T := S)
      (isOpen_lt (continuous_snd.snd.sub continuous_const).abs continuous_const)
      (fun p hp => (hc p hp.2).1 hp.1) hj' hz (by linarith [hB.lt_level])
      (by linarith [hB'.level_add_lt])
    rw [velocityAt_eq hv, e]
    exact levelFrameShift_smul ζ δ ξ 1 j'.1 hr v ν
  · have h0 : levelBump ζ δ j'.1.2.2 = 0 :=
      levelBump_eq_zero hB.pos (by linarith [hB.pos, not_lt.1 hz])
    rw [levelFrameShift_of_levelBump_eq_zero h0, levelFrameShift_of_levelBump_eq_zero h0]

end TangleB

namespace FramedTangleB

variable {a c a' c' : ℕ}

/-- Two framed tangles with the same points with vectors at the heights of a set have the same
points at these heights. -/
theorem mem_carrier_iff_of_framing {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    {s : Set ℝ} (h : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.2.2 ∈ s →
      (x ∈ T'.framing ↔ x ∈ T.framing)) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ s) :
    p ∈ T'.carrier ↔ p ∈ T.carrier := by
  rw [T'.mem_carrier_iff_exists_mem_framing, T.mem_carrier_iff_exists_mem_framing]
  exact exists_congr fun ν => h (p, ν) hp

/-- **The framing of a straightened framed tangle.**  If the framed tangle `T` has, at the
heights of a band of regular levels of the tangle `S`, the points of `S`, then the points with
framing vectors of the full straightening of `T` over the band are the images of those of `T`
under the straightening rule of `S`. -/
theorem framing_levelStraighten {S : TangleB a c} {T : FramedTangleB a' c'} {ζ δ : ℝ}
    {ξ : ℝ → ℝ} (hB : S.IsLevelBand ζ δ ξ) (hB' : T.toTangleB.IsLevelBand ζ δ ξ)
    (hc : ∀ p : ℝ × ℝ × ℝ, |p.2.2 - ζ| < δ → (p ∈ T.carrier ↔ p ∈ S.carrier)) :
    (T.levelStraighten hB' 1 ⟨zero_le_one, le_refl 1⟩).framing =
      TangleB.straightenRule S ζ δ ξ '' T.framing := by
  have key : ∀ p v ν : ℝ × ℝ × ℝ, (p, v) ∈ T.toTangleB.jets →
      (p + (1 : ℝ) • TangleB.levelShift ζ δ ξ p,
        ν + (1 : ℝ) • TangleB.levelFrameShift ζ δ ξ 1 p v ν) =
      TangleB.straightenRule S ζ δ ξ (p, ν) := by
    intro p v ν hj
    rw [one_smul, one_smul, hB.levelFrameShift_velocityAt hB' hc hj ν]
    rfl
  have harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      ((T.levelStraighten hB' 1 ⟨zero_le_one, le_refl 1⟩).arc i t,
        (T.levelStraighten hB' 1 ⟨zero_le_one, le_refl 1⟩).arcFrame i t) =
      TangleB.straightenRule S ζ δ ξ (T.arc i t, T.arcFrame i t) := by
    intro i t ht
    rw [← key _ (deriv (T.arc i) t) _ (Or.inl ⟨i, t, ht, rfl⟩)]
    show (T.arc i t + (1 : ℝ) • TangleB.levelShift ζ δ ξ (T.arc i t),
      T.arcFrame i t + (1 : ℝ) • TangleB.levelFrameShift ζ δ ξ
        (TangleB.arcCutoff (hB'.endRadius i) t) (T.arc i t) (deriv (T.arc i) t)
        (T.arcFrame i t)) = _
    rw [TangleB.arcCutoff_eq_one (hB'.endRadius_pos i) ht]
  have hcirc : ∀ j t,
      ((T.levelStraighten hB' 1 ⟨zero_le_one, le_refl 1⟩).circle j t,
        (T.levelStraighten hB' 1 ⟨zero_le_one, le_refl 1⟩).circleFrame j t) =
      TangleB.straightenRule S ζ δ ξ (T.circle j t, T.circleFrame j t) := by
    intro j t
    rw [← key _ (deriv (T.circle j) t) _ (Or.inr ⟨j, t, rfl⟩)]
    rfl
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, T.mem_framing_arc i ht, (harc i t ht).symm⟩
    · exact ⟨_, T.mem_framing_circle j t, (hcirc j t).symm⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, (harc i t ht).symm⟩
    · exact Or.inr ⟨j, t, (hcirc j t).symm⟩

end FramedTangleB

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-! ### The straightening rule moves the framed tangles which agree in the band -/

/-- **The straightening rule of a band moves every framed tangle which agrees in the band.**
Let the heights within `δ` of `ζ` be a band of regular levels of `B₀`.  Every framed tangle
`B` in a box of the same size which has, at the heights of the band, the points and the framing
vectors of `B₀` is moved by the straightening rule of `B₀`; the points with velocities of the
result are the images of those of `B`, and the band is a band of regular levels of `B`. -/
theorem exists_isMoveOf_straightenRule {B₀ : FramedTangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : B₀.toTangleB.IsLevelBand ζ δ ξ) (B : FramedTangleB a' c') (hw : B.width = B₀.width)
    (hh : B.height = B₀.height)
    (hfr : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - ζ| < δ → (x ∈ B.framing ↔ x ∈ B₀.framing)) :
    ∃ B' : FramedTangleB a' c', IsMoveOf (TangleB.straightenRule B₀.toTangleB ζ δ ξ) B B' ∧
      B'.toTangleB.jets = TangleB.levelJet ζ δ ξ 1 '' B.toTangleB.jets ∧
      B.toTangleB.IsLevelBand ζ δ ξ := by
  have hc : ∀ p : ℝ × ℝ × ℝ, |p.2.2 - ζ| < δ → (p ∈ B.carrier ↔ p ∈ B₀.carrier) := fun p hp =>
    FramedTangleB.mem_carrier_iff_of_framing (s := {z | |z - ζ| < δ}) hfr hp
  have hB' : B.toTangleB.IsLevelBand ζ δ ξ := hB.of_carrier hw hh hc
  refine ⟨B.levelStraighten hB' 1 ⟨zero_le_one, le_refl 1⟩,
    ⟨B.fixedEndIsotopic_levelStraighten hB', FramedTangleB.framing_levelStraighten hB hB' hc⟩,
    ?_, hB'⟩
  ext j
  exact TangleB.mem_jets_levelStraighten hB' ⟨zero_le_one, le_refl 1⟩

/-! ### The flattening rule -/

/-- The rule for points with vectors which, at the heights near `ζ`, turns the vectors first
towards `(1, k, 0)` and then to `(0, -1, 0)`; the points are not moved. -/
def flattenRule (ζ η : ℝ) (k : ℕ) (x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (x.1, (1 - TangleB.levelBump ζ (η / 3) x.1.2.2) •
      ((1 - TangleB.levelBump ζ η x.1.2.2) • x.2 +
        TangleB.levelBump ζ η x.1.2.2 • ((1 : ℝ), (k : ℝ), (0 : ℝ))) +
    TangleB.levelBump ζ (η / 3) x.1.2.2 • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))

/-- The flattening rule does not change the points with vectors at the heights away from
`ζ`. -/
theorem flattenRule_of_le {ζ η : ℝ} (hη : 0 < η) (k : ℕ) {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hx : 2 * η / 3 ≤ |x.1.2.2 - ζ|) : flattenRule ζ η k x = x := by
  have h1 : TangleB.levelBump ζ η x.1.2.2 = 0 := TangleB.levelBump_eq_zero hη hx
  have h2 : TangleB.levelBump ζ (η / 3) x.1.2.2 = 0 :=
    TangleB.levelBump_eq_zero (by positivity) (by linarith)
  simp [flattenRule, h1, h2]

/-- The flattening rule gives the vector `(0, -1, 0)` at the heights close to `ζ`. -/
theorem flattenRule_snd_of_le {ζ η : ℝ} (hη : 0 < η) (k : ℕ) {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hx : |x.1.2.2 - ζ| ≤ η / 9) : (flattenRule ζ η k x).2 = (0, -1, 0) := by
  have h2 : TangleB.levelBump ζ (η / 3) x.1.2.2 = 1 :=
    TangleB.levelBump_eq_one (by positivity) (by linarith)
  simp [flattenRule, h2]

/-- **The flattening rule moves the framed tangles which are vertical near the level.**  Let
the velocities of `T` be vertical at the heights within `η` of `ζ`, and let no framing vector of
`T` at these heights lie in the vertical plane of the direction `(1, k, 0)`.  Then the
flattening rule moves `T`, and does not change its underlying tangle. -/
theorem exists_isMoveOf_flattenRule {T : FramedTangleB a c} {ζ η : ℝ} {k : ℕ} (hη : 0 < η)
    (h1 : η < ζ) (h2 : ζ + η < T.height)
    (hkey : ∀ q ∈ T.framing, ∀ j ∈ T.toTangleB.jets, j.1 = q.1 → |q.1.2.2 - ζ| < η →
      j.2.1 = 0 ∧ j.2.2.1 = 0 ∧ q.2.1 * k - q.2.2.1 ≠ 0) :
    ∃ T' : FramedTangleB a c, T'.toTangleB = T.toTangleB ∧ IsMoveOf (flattenRule ζ η k) T T' := by
  have hend : ∀ η', 0 < η' → η' ≤ η → ∀ p ∈ TangleB.endLines T.width T.height,
      TangleB.levelBump ζ η' p.2.2 = 0 := fun η' hη' hle p hp =>
    TangleB.levelBump_eq_zero_of_mem_endLines hη' (by linarith) (by linarith) hp
  -- first the framing is moved to the direction `(1, k, 0)`
  have step1 : ∀ q ∈ T.framing, ∀ j ∈ T.toTangleB.jets, j.1 = q.1 →
      TangleB.levelBump ζ η q.1.2.2 ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - u) • q.2 + u • ((1 : ℝ), (k : ℝ), (0 : ℝ)) ≠ r • j.2 := by
    intro q hq j hj e hne u hu r heq
    obtain ⟨v1, v2, hQ⟩ := hkey q hq j hj e (TangleB.abs_sub_lt_of_levelBump_ne_zero hη hne)
    have e1 : (1 - u) * q.2.1 + u * 1 = r * j.2.1 := congrArg (fun w : ℝ × ℝ × ℝ => w.1) heq
    have e2 : (1 - u) * q.2.2.1 + u * k = r * j.2.2.1 :=
      congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) heq
    rw [v1, mul_zero] at e1
    rw [v2, mul_zero] at e2
    have hu1 : 1 - u ≠ 0 := by
      intro h0
      rw [h0] at e1
      linarith
    have e3 : (1 - u) * (q.2.1 * k - q.2.2.1) = 0 := by linear_combination (k : ℝ) * e1 - e2
    exact hQ ((mul_eq_zero.1 e3).resolve_left hu1)
  obtain ⟨T₂, hT₂, harc₂, hcirc₂, hiso₂⟩ := T.exists_reframe
    (B := fun p => TangleB.levelBump ζ η p.2.2) (C := fun _ => ((1 : ℝ), (k : ℝ), (0 : ℝ)))
    ((TangleB.contDiff_levelBump ζ η).comp contDiff_snd.snd) contDiff_const
    (fun p => ⟨TangleB.levelBump_nonneg _ _ _, TangleB.levelBump_le_one _ _ _⟩)
    (hend η hη le_rfl)
    (fun i t ht hne u hu r => step1 (T.arc i t, T.arcFrame i t) (T.mem_framing_arc i ht)
      (T.arc i t, deriv (T.arc i) t) (Or.inl ⟨i, t, ht, rfl⟩) rfl hne u hu r)
    (fun j t hne u hu r => step1 (T.circle j t, T.circleFrame j t) (T.mem_framing_circle j t)
      (T.circle j t, deriv (T.circle j) t) (Or.inr ⟨j, t, rfl⟩) rfl hne u hu r)
  have ea : ∀ i t, T₂.arc i t = T.arc i t := fun i t => congrArg (fun S => S.arc i t) hT₂
  have ec : ∀ j t, T₂.circle j t = T.circle j t := fun j t =>
    congrArg (fun S => S.circle j t) hT₂
  have eda : ∀ i t, deriv (T₂.arc i) t = deriv (T.arc i) t := fun i t =>
    congrArg (fun S : TangleB a c => deriv (S.arc i) t) hT₂
  have edc : ∀ j t, deriv (T₂.circle j) t = deriv (T.circle j) t := fun j t =>
    congrArg (fun S : TangleB a c => deriv (S.circle j) t) hT₂
  -- then to the vector `(0, -1, 0)`
  have step2 : ∀ q ∈ T.framing, ∀ j ∈ T.toTangleB.jets, j.1 = q.1 →
      TangleB.levelBump ζ (η / 3) q.1.2.2 ≠ 0 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      (1 - u) • ((1 - TangleB.levelBump ζ η q.1.2.2) • q.2 +
        TangleB.levelBump ζ η q.1.2.2 • ((1 : ℝ), (k : ℝ), (0 : ℝ))) +
        u • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) ≠ r • j.2 := by
    intro q hq j hj e hne u hu r heq
    have hz : |q.1.2.2 - ζ| < η / 3 :=
      TangleB.abs_sub_lt_of_levelBump_ne_zero (by positivity) hne
    obtain ⟨v1, v2, -⟩ := hkey q hq j hj e (by linarith)
    rw [TangleB.levelBump_eq_one hη hz.le, sub_self, zero_smul, zero_add, one_smul] at heq
    have c1 : (1 - u) * 1 + u * 0 = r * j.2.1 := congrArg (fun w : ℝ × ℝ × ℝ => w.1) heq
    have c2 : (1 - u) * k + u * (-1) = r * j.2.2.1 :=
      congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) heq
    rw [v1, mul_zero] at c1
    rw [v2, mul_zero] at c2
    have hu1 : u = 1 := by linarith
    rw [hu1] at c2
    norm_num at c2
  obtain ⟨T₃, hT₃, harc₃, hcirc₃, hiso₃⟩ := T₂.exists_reframe
    (B := fun p => TangleB.levelBump ζ (η / 3) p.2.2)
    (C := fun _ => ((0 : ℝ), (-1 : ℝ), (0 : ℝ)))
    ((TangleB.contDiff_levelBump ζ (η / 3)).comp contDiff_snd.snd) contDiff_const
    (fun p => ⟨TangleB.levelBump_nonneg _ _ _, TangleB.levelBump_le_one _ _ _⟩)
    (by
      rw [hT₂]
      exact hend (η / 3) (by positivity) (by linarith))
    (fun i t ht hne u hu r => by
      have hne' : TangleB.levelBump ζ (η / 3) (T.arc i t).2.2 ≠ 0 := by
        rw [← ea]
        exact hne
      rw [harc₂, eda]
      exact step2 (T.arc i t, T.arcFrame i t) (T.mem_framing_arc i ht)
        (T.arc i t, deriv (T.arc i) t) (Or.inl ⟨i, t, ht, rfl⟩) rfl hne' u hu r)
    (fun j t hne u hu r => by
      have hne' : TangleB.levelBump ζ (η / 3) (T.circle j t).2.2 ≠ 0 := by
        rw [← ec]
        exact hne
      rw [hcirc₂, edc]
      exact step2 (T.circle j t, T.circleFrame j t) (T.mem_framing_circle j t)
        (T.circle j t, deriv (T.circle j) t) (Or.inr ⟨j, t, rfl⟩) rfl hne' u hu r)
  have ea₃ : ∀ i t, T₃.arc i t = T.arc i t := fun i t =>
    (congrArg (fun S => S.arc i t) hT₃).trans (ea i t)
  have ec₃ : ∀ j t, T₃.circle j t = T.circle j t := fun j t =>
    (congrArg (fun S => S.circle j t) hT₃).trans (ec j t)
  have harc : ∀ i t, (T₃.arc i t, T₃.arcFrame i t) =
      flattenRule ζ η k (T.arc i t, T.arcFrame i t) := by
    intro i t
    rw [ea₃, harc₃, harc₂, ea]
    rfl
  have hcirc : ∀ j t, (T₃.circle j t, T₃.circleFrame j t) =
      flattenRule ζ η k (T.circle j t, T.circleFrame j t) := by
    intro j t
    rw [ec₃, hcirc₃, hcirc₂, ec]
    rfl
  refine ⟨T₃, hT₃.trans hT₂, hiso₂.trans hiso₃, ?_⟩
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, T.mem_framing_arc i ht, (harc i t).symm⟩
    · exact ⟨_, T.mem_framing_circle j t, (hcirc j t).symm⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, (harc i t).symm⟩
    · exact Or.inr ⟨j, t, (hcirc j t).symm⟩

/-! ### Straightening near a regular level -/

/-- Among the directions `(1, k)` of the plane, `k` a natural number, one is parallel to none of
finitely many nonzero vectors. -/
theorem exists_nat_forall_mul_sub_ne_zero {L : Set (ℝ × ℝ)} (hL : L.Finite)
    (h0 : ∀ h ∈ L, h ≠ 0) : ∃ k : ℕ, ∀ h ∈ L, h.1 * k - h.2 ≠ 0 := by
  obtain ⟨M, hM⟩ := (hL.image fun h : ℝ × ℝ => |h.2 / h.1|).bddAbove
  refine ⟨⌈M⌉₊ + 1, fun h hh e => ?_⟩
  have hle : |h.2 / h.1| ≤ M := hM ⟨h, hh, rfl⟩
  have hk : M < ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil M]
  by_cases h1 : h.1 = 0
  · rw [h1, zero_mul, zero_sub, neg_eq_zero] at e
    exact h0 h hh (Prod.ext h1 e)
  · have e' : h.2 / h.1 = ((⌈M⌉₊ + 1 : ℕ) : ℝ) := by
      rw [div_eq_iff h1]
      linarith
    rw [e', abs_of_nonneg (Nat.cast_nonneg _)] at hle
    linarith

/-- Near a regular level `ζ` of the framed tangle `B₀`, one rule `J`
for points with vectors, which keeps the heights, is the identity outside a band of half width
`δ < ε` and moves the points of `B₀` sideways by less than `ε`, moves every framed tangle `B`
which is `B₀` in the band, and makes it vertical and flat near `ζ`: every framed tangle to which
`J` moves `B` runs near the level on vertical lines in the plane `y = 0`, with the framing
`(0, -1, 0)`, and the level is a regular level of it with as many points as that of `B₀`.  (The
directions of the closed components of a framed tangle are not determined by its points and
framing vectors, so the sign word of the level is not determined by `B₀` and `J`; only its
length is.) -/
theorem exists_move_isVerticalAt {B₀ : FramedTangleB a c} {ζ : ℝ} {l : List Bool}
    (hζ : 0 < ζ ∧ ζ < B₀.height) (hl : B₀.toTangleB.IsLevelWord 0 B₀.width ζ l) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ δ < ε ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), δ ≤ |x.1.2.2 - ζ| → J x = x) ∧
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (J x).1.2.2 = x.1.2.2) ∧
      (∀ x ∈ B₀.framing, |(J x).1.1 - x.1.1| < ε) ∧
      ∀ (a' c' : ℕ) (B : FramedTangleB a' c'), B.width = B₀.width → B.height = B₀.height →
        (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - ζ| < δ → (x ∈ B.framing ↔ x ∈ B₀.framing)) →
        (∃ B', IsMoveOf J B B') ∧
        ∀ B', IsMoveOf J B B' → B'.toTangleB.IsVerticalAt ζ ∧ B'.IsFlatAt ζ ∧
          ∃ l' : List Bool, l'.length = l.length ∧
            B'.toTangleB.IsLevelWord 0 B₀.width ζ l' := by
  obtain ⟨δ, ξ, hδε, hB, -, hclose⟩ := hl.exists_isLevelBand_lt hζ hε
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hδ := hB.pos
  -- the straightening of `B₀`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : FramedTangleB a c, T₀ = B₀.levelStraighten hB 1 hI := ⟨_, rfl⟩
  have hT₀w : T₀.width = B₀.width := by
    rw [hT₀]
    rfl
  have hT₀fr : T₀.framing = TangleB.straightenRule B₀.toTangleB ζ δ ξ '' B₀.framing := by
    rw [hT₀]
    exact FramedTangleB.framing_levelStraighten hB hB fun _ _ => Iff.rfl
  have hT₀jets : ∀ j ∈ T₀.toTangleB.jets, |j.1.2.2 - ζ| ≤ δ / 3 →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 ∧ j.2.2.2 ≠ 0 := by
    intro j hj hz
    rw [hT₀] at hj
    obtain ⟨j₀, hj₀, rfl⟩ := (TangleB.mem_jets_levelStraighten hB hI).1 hj
    rw [(TangleB.levelJet_snd_snd ζ δ ξ 1 j₀).1] at hz
    rw [hB.levelJet_one hj₀ hz]
    exact ⟨rfl, rfl, rfl, hB.vert_ne_zero j₀ hj₀ (by linarith)⟩
  have hl₁ : T₀.toTangleB.IsLevelWord 0 B₀.width ζ l := by
    rw [hT₀]
    exact TangleB.IsLevelWord.of_band (S := B₀.toTangleB)
      (S' := (B₀.levelStraighten hB 1 hI).toTangleB) (Ψ := TangleB.levelJet ζ δ ξ 1)
      (fun κ t => TangleB.levelStraighten_jet hB hI κ t) (TangleB.levelJet_snd_snd ζ δ ξ 1)
      (fun j hj j' hj' hz hzz hlt => hB.levelJet_fst_lt hI hj hj' hz hzz hlt)
      (by rw [sub_self, abs_zero]; exact hδ) hl
  obtain ⟨-, js, hmem, hpw, hne, hjs⟩ := id hl₁
  -- a horizontal direction across the framing vectors at the points of the level
  have hfin : {q | q ∈ T₀.framing ∧ q.1.2.2 = ζ}.Finite := by
    refine Set.Finite.of_finite_image (f := Prod.fst)
      (((List.finite_toSet js).image Prod.fst).subset ?_) fun q hq q' hq' e =>
        T₀.eq_of_mem_framing_of_fst_eq hq.1 hq'.1 e
    rintro p ⟨q, ⟨hq, hz⟩, rfl⟩
    obtain ⟨j, hj, e, -, -⟩ := T₀.exists_mem_jets_of_mem_framing hq
    have hx := T₀.toTangleB.fst_mem_Ioo_of_mem_jets hj
    rw [hT₀w] at hx
    exact ⟨j, (hmem j).2 ⟨hj, by rw [e]; exact hz, hx⟩, e⟩
  obtain ⟨k, hk⟩ := exists_nat_forall_mul_sub_ne_zero
    (hfin.image fun q => (q.2.1, q.2.2.1)) (by
      rintro h ⟨q, ⟨hq, hz⟩, rfl⟩ e0
      obtain ⟨j, hj, e, -, hnt⟩ := T₀.exists_mem_jets_of_mem_framing hq
      obtain ⟨-, hj1, hj2, hjz⟩ := hT₀jets j hj (by
        rw [e, hz, sub_self, abs_zero]
        positivity)
      refine hnt (q.2.2.2 / j.2.2.2) (Prod.ext ?_ (Prod.ext ?_ ?_))
      · show q.2.1 = q.2.2.2 / j.2.2.2 * j.2.1
        rw [hj1, mul_zero]
        exact (Prod.ext_iff.1 e0).1
      · show q.2.2.1 = q.2.2.2 / j.2.2.2 * j.2.2.1
        rw [hj2, mul_zero]
        exact (Prod.ext_iff.1 e0).2
      · show q.2.2.2 = q.2.2.2 / j.2.2.2 * j.2.2.2
        rw [div_mul_cancel₀ _ hjz])
  have hK : IsCompact (T₀.framing ∩ {q | q.2.1 * k - q.2.2.1 = 0}) :=
    T₀.isCompact_framing.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨δ₂, hδ₂, hfar⟩ := TangleB.exists_pos_forall_le_abs_sub hK
    (f := fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => q.1.2.2) continuous_fst.snd.snd.continuousOn
    (ζ := ζ) (by
      rintro q ⟨hq, hbad⟩ hz
      exact hk _ ⟨q, ⟨hq, hz⟩, rfl⟩ hbad)
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, η ≤ δ / 3 ∧ η < δ₂ := by
    have h0 : 0 < min (δ / 3) δ₂ := lt_min (by positivity) hδ₂
    exact ⟨min (δ / 3) δ₂ / 2, half_pos h0, by linarith [min_le_left (δ / 3) δ₂],
      by linarith [min_le_right (δ / 3) δ₂]⟩
  -- the rule
  obtain ⟨J, hJ⟩ : ∃ J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      J = fun x => flattenRule ζ η k (TangleB.straightenRule B₀.toTangleB ζ δ ξ x) := ⟨_, rfl⟩
  have hmove : ∀ (a' c' : ℕ) (B : FramedTangleB a' c'), B.width = B₀.width →
      B.height = B₀.height →
      (∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - ζ| < δ → (x ∈ B.framing ↔ x ∈ B₀.framing)) →
      ∃ B' : FramedTangleB a' c', IsMoveOf J B B' ∧
        B'.toTangleB.jets = TangleB.levelJet ζ δ ξ 1 '' B.toTangleB.jets := by
    intro a' c' B hw hh hfr
    obtain ⟨B₁, ⟨hiso₁, hfr₁⟩, hjets₁, hB'⟩ := exists_isMoveOf_straightenRule hB B hw hh hfr
    have hB₁h : B₁.height = B₀.height := by
      rw [← hh]
      exact hiso₁.toTangleB.height_eq.symm
    have hkey : ∀ q ∈ B₁.framing, ∀ j ∈ B₁.toTangleB.jets, j.1 = q.1 → |q.1.2.2 - ζ| < η →
        j.2.1 = 0 ∧ j.2.2.1 = 0 ∧ q.2.1 * k - q.2.2.1 ≠ 0 := by
      intro q hq j hj e hz
      rw [hjets₁] at hj
      obtain ⟨j₀, hj₀, rfl⟩ := hj
      have hz₀ : |j₀.1.2.2 - ζ| ≤ δ / 3 := by
        rw [← (TangleB.levelJet_snd_snd ζ δ ξ 1 j₀).1, e]
        linarith
      rw [hB'.levelJet_one hj₀ hz₀]
      refine ⟨rfl, rfl, fun hbad => ?_⟩
      rw [hfr₁] at hq
      obtain ⟨x, hx, rfl⟩ := hq
      have hxz : |x.1.2.2 - ζ| < δ := by
        rw [← TangleB.straightenRule_fst_snd_snd B₀.toTangleB ζ δ ξ x]
        linarith
      have hq₀ : TangleB.straightenRule B₀.toTangleB ζ δ ξ x ∈ T₀.framing := by
        rw [hT₀fr]
        exact ⟨x, (hfr x hxz).1 hx, rfl⟩
      have := hfar _ ⟨hq₀, hbad⟩
      linarith
    obtain ⟨B₃, hB₃, hiso₃, hfr₃⟩ := exists_isMoveOf_flattenRule hη
      (by linarith [hB.lt_level]) (by rw [hB₁h]; linarith [hB.level_add_lt]) hkey
    refine ⟨B₃, ⟨hiso₁.trans hiso₃, ?_⟩, ?_⟩
    · rw [hfr₃, hfr₁, image_image, hJ]
    · rw [hB₃, hjets₁]
  have hJfix : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), δ ≤ |x.1.2.2 - ζ| → J x = x := by
    intro x hx
    have e1 : TangleB.straightenRule B₀.toTangleB ζ δ ξ x = x :=
      TangleB.straightenRule_of_le _ ξ hδ (by linarith)
    rw [hJ]
    show flattenRule ζ η k (TangleB.straightenRule B₀.toTangleB ζ δ ξ x) = x
    rw [e1]
    exact flattenRule_of_le hη k (by linarith)
  have hJz : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), (J x).1.2.2 = x.1.2.2 := by
    intro x
    rw [hJ]
    exact TangleB.straightenRule_fst_snd_snd B₀.toTangleB ζ δ ξ x
  have hJx : ∀ x ∈ B₀.framing, |(J x).1.1 - x.1.1| < ε := by
    intro x hx
    have e : (J x).1.1 - x.1.1 = TangleB.levelBump ζ δ x.1.2.2 * (ξ x.1.1 - x.1.1) := by
      rw [hJ]
      show (x.1 + TangleB.levelShift ζ δ ξ x.1).1 - x.1.1 = _
      simp [TangleB.levelShift]
    rw [e]
    by_cases h0 : TangleB.levelBump ζ δ x.1.2.2 = 0
    · rw [h0, zero_mul, abs_zero]
      exact hε
    · have hz := TangleB.abs_sub_lt_of_levelBump_ne_zero hδ h0
      have hc := hclose x.1 (B₀.fst_mem_carrier_of_mem_framing hx) hz
      rw [abs_mul, abs_of_nonneg (TangleB.levelBump_nonneg _ _ _)]
      calc TangleB.levelBump ζ δ x.1.2.2 * |ξ x.1.1 - x.1.1|
          ≤ 1 * |ξ x.1.1 - x.1.1| :=
            mul_le_mul_of_nonneg_right (TangleB.levelBump_le_one _ _ _) (abs_nonneg _)
        _ < ε := by
            rw [one_mul]
            exact hc
  -- the image of `B₀` itself
  obtain ⟨T₃, ⟨-, hfrT₃⟩, hjT₃⟩ := hmove a c B₀ rfl rfl fun _ _ => Iff.rfl
  have hjT₃' : T₃.toTangleB.jets = T₀.toTangleB.jets := by
    rw [hjT₃, hT₀]
    ext j
    exact (TangleB.mem_jets_levelStraighten hB hI).symm
  refine ⟨J, δ, hδ, hδε, hJfix, hJz, hJx, fun a' c' B hw hh hfr =>
    ⟨(hmove a' c' B hw hh hfr).imp fun _ h => h.1, ?_⟩⟩
  rintro B' ⟨hiso', hfr'⟩
  have hw' : B'.width = B₀.width := by
    rw [← hw]
    exact hiso'.toTangleB.width_eq.symm
  have hh' : B'.height = B₀.height := by
    rw [← hh]
    exact hiso'.toTangleB.height_eq.symm
  -- in the band `B'` is the image of `B₀`
  have hfrb : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.2.2 ∈ {z | |z - ζ| < δ} →
      (x ∈ B'.framing ↔ x ∈ T₃.framing) := by
    intro x hx
    rw [hfr', hfrT₃]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (hfr y (by rw [← hJz y]; exact hx)).1 hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, (hfr y (by rw [← hJz y]; exact hx)).2 hy, rfl⟩
  have hcar : ∀ p : ℝ × ℝ × ℝ, |p.2.2 - ζ| < δ → (p ∈ B'.carrier ↔ p ∈ T₀.carrier) := by
    intro p hp
    rw [FramedTangleB.mem_carrier_iff_of_framing hfrb hp, TangleB.carrier_eq_image_jets,
      TangleB.carrier_eq_image_jets, hjT₃']
  have hz0 : |ζ - ζ| < δ := by
    rw [sub_self, abs_zero]
    exact hδ
  -- the velocities of `B'` near the level are vertical
  have hpar : ∀ j' ∈ B'.toTangleB.jets, |j'.1.2.2 - ζ| ≤ δ / 3 →
      ∃ r : ℝ, r ≠ 0 ∧ ∃ w : ℝ, w ≠ 0 ∧ j'.1.2.1 = 0 ∧ j'.2 = r • ((0 : ℝ), (0 : ℝ), w) := by
    intro j' hj' hz
    have hz' := abs_le.1 hz
    obtain ⟨r, hr, v, hv, e⟩ := TangleB.exists_mem_jets_of_carrier_inter_subset
      (T := T₀.toTangleB) (U := {p | |p.2.2 - ζ| < δ})
      (isOpen_lt (by fun_prop) continuous_const) (fun p hp => (hcar p hp.2).1 hp.1) hj'
      (show |j'.1.2.2 - ζ| < δ by linarith)
      (by linarith [hB.lt_level]) (by rw [hh']; linarith [hB.level_add_lt])
    obtain ⟨y0, v1, v2, vz⟩ := hT₀jets _ hv hz
    refine ⟨r, hr, v.2.2, vz, y0, ?_⟩
    rw [e]
    congr 1
    exact Prod.ext v1 (Prod.ext v2 rfl)
  refine ⟨⟨δ / 3, by positivity, fun j hj hz => ?_⟩, ⟨η / 9, by positivity, fun q hq hz => ?_⟩,
    ?_⟩
  · obtain ⟨r, -, w, -, y0, e⟩ := hpar j hj hz.le
    refine ⟨y0, ?_, ?_⟩
    · rw [e]
      simp
    · rw [e]
      simp
  · rw [hfr'] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    rw [hJ]
    rw [hJ] at hz
    exact flattenRule_snd_of_le hη k hz.le
  · classical
    refine ⟨TangleB.jetSigns (js.map fun j => (j.1, B'.toTangleB.velocityAt j.1)), ?_, ?_,
      js.map fun j => (j.1, B'.toTangleB.velocityAt j.1), fun j' => ?_, ?_, ?_, rfl⟩
    · rw [hjs]
      simp [TangleB.jetSigns]
    · have := B'.toTangleB.isClearLevel_zero_width ζ
      rwa [hw'] at this
    · rw [List.mem_map]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨hjT, hjz, hjx⟩ := (hmem j).1 hj
        have hp : j.1 ∈ B'.carrier := by
          rw [hcar _ (by rw [hjz]; exact hz0), TangleB.carrier_eq_image_jets]
          exact ⟨j, hjT, rfl⟩
        exact ⟨TangleB.velocityAt_mem_jets hp, hjz, hjx⟩
      · rintro ⟨hj', hz, hx⟩
        have hp : j'.1 ∈ T₀.carrier := by
          rw [← hcar _ (by rw [hz]; exact hz0), TangleB.carrier_eq_image_jets]
          exact ⟨j', hj', rfl⟩
        refine ⟨(j'.1, T₀.toTangleB.velocityAt j'.1),
          (hmem _).2 ⟨TangleB.velocityAt_mem_jets hp, hz, hx⟩, ?_⟩
        rw [TangleB.velocityAt_eq hj']
    · rw [List.pairwise_map]
      exact hpw
    · intro j' hj'
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      obtain ⟨hjT, hjz, hjx⟩ := (hmem j).1 hj
      have hp : j.1 ∈ B'.carrier := by
        rw [hcar _ (by rw [hjz]; exact hz0), TangleB.carrier_eq_image_jets]
        exact ⟨j, hjT, rfl⟩
      obtain ⟨r, hr, w, hw0, -, e⟩ := hpar _ (TangleB.velocityAt_mem_jets hp) (by
        show |j.1.2.2 - ζ| ≤ δ / 3
        rw [hjz, sub_self, abs_zero]
        positivity)
      show (B'.toTangleB.velocityAt j.1).2.2 ≠ 0
      have e' : B'.toTangleB.velocityAt j.1 = r • ((0 : ℝ), (0 : ℝ), w) := e
      rw [e']
      exact mul_ne_zero hr hw0

end Skein.Bigon
