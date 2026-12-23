/-
Inversion in the unit sphere, and the ball obtained by inverting the exterior of a ball.
-/
import Canon.Lemmas.Schoenflies.Radial
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Inversion and the ball inside a sphere

The inversion `unitInversion p` in the unit sphere about a point `p` of a real normed space
exchanges the punctured neighbourhoods of `p` with the neighbourhoods of infinity.  It turns a
closed embedding of the exterior `{z | 1 ≤ ‖z‖}` of the unit ball which misses `p` into an
embedding of the closed unit ball sending the centre to `p`.

## Main results

* `Schoenflies.unitInversion`: the inversion, as the radial map with profile `s ↦ s⁻¹`.
* `Schoenflies.unitInversion_eq_inversion`: in an inner product space it is Mathlib's
  `EuclideanGeometry.inversion p 1`.
* `Schoenflies.isOpen_preimage_unitInversion`, `Schoenflies.isOpen_insert_preimage_unitInversion`:
  preimages of open sets missing `p`, and of open neighbourhoods of infinity with `p` added,
  are open.
* `Schoenflies.exists_ball_of_exterior`: the ball obtained from an embedded exterior.
-/

open Set Metric Topology Filter

namespace Schoenflies

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inversion in the unit sphere about `p`: the radial map with centre `p` and profile
`s ↦ s⁻¹`.  The centre is fixed. -/
noncomputable def unitInversion (p : E) : E → E := radialFun p fun s => s⁻¹

/-- The inversion fixes its centre. -/
theorem unitInversion_center (p : E) : unitInversion p p = p := radialFun_center p _

/-- The inversion inverts the distance to the centre. -/
theorem norm_unitInversion_sub (p y : E) : ‖unitInversion p y - p‖ = ‖y - p‖⁻¹ :=
  norm_radialFun_sub inv_zero (fun _ hs => inv_nonneg.mpr hs) y

/-- The inversion is an involution. -/
theorem unitInversion_involutive (p : E) : Function.Involutive (unitInversion p) := by
  intro y
  unfold unitInversion
  rw [radialFun_radialFun inv_zero inv_zero (fun _ hs => inv_nonneg.mpr hs)]
  exact radialFun_eq_self (inv_inv _)

/-- The inversion fixes the points of the unit sphere about the centre. -/
theorem unitInversion_of_norm_eq_one {p y : E} (hy : ‖y - p‖ = 1) : unitInversion p y = y :=
  radialFun_eq_self (by rw [hy, inv_one])

/-- Only the centre is sent to the centre. -/
theorem unitInversion_eq_center_iff {p y : E} : unitInversion p y = p ↔ y = p := by
  constructor
  · intro h
    have := unitInversion_involutive p y
    rw [h, unitInversion_center] at this
    exact this.symm
  · rintro rfl
    exact unitInversion_center y

/-- The inversion is continuous away from its centre. -/
theorem continuousOn_unitInversion (p : E) : ContinuousOn (unitInversion p) {p}ᶜ := by
  unfold unitInversion radialFun
  refine continuousOn_const.add (ContinuousOn.smul ?_ (by fun_prop))
  have hn : ContinuousOn (fun y : E => ‖y - p‖) {p}ᶜ := by fun_prop
  have hne : ∀ y ∈ ({p}ᶜ : Set E), ‖y - p‖ ≠ 0 := fun y hy => by
    rw [norm_ne_zero_iff, sub_ne_zero]
    exact hy
  exact (hn.inv₀ hne).div hn hne

/-- In an inner product space the inversion is the inversion of Euclidean geometry in the
sphere of radius one. -/
theorem unitInversion_eq_inversion {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p y : V) : unitInversion p y = EuclideanGeometry.inversion p 1 y := by
  unfold unitInversion radialFun EuclideanGeometry.inversion
  rw [vsub_eq_sub, vadd_eq_add, add_comm, dist_eq_norm, div_eq_mul_inv, one_div, sq]

/-- The preimage under the inversion of an open set not containing the centre is open. -/
theorem isOpen_preimage_unitInversion {p : E} {V : Set E} (hV : IsOpen V) (hp : p ∉ V) :
    IsOpen (unitInversion p ⁻¹' V) := by
  have : unitInversion p ⁻¹' V = {p}ᶜ ∩ unitInversion p ⁻¹' V := by
    ext y
    refine ⟨fun hy => ⟨fun hyp => hp ?_, hy⟩, fun hy => hy.2⟩
    rw [mem_singleton_iff] at hyp
    rw [hyp] at hy
    rwa [mem_preimage, unitInversion_center] at hy
  rw [this]
  exact (continuousOn_unitInversion p).isOpen_inter_preimage isOpen_compl_singleton hV

/-- The preimage under the inversion of an open set with bounded complement, together with the
centre, is open. -/
theorem isOpen_insert_preimage_unitInversion {p : E} {V : Set E} (hV : IsOpen V)
    (hb : Bornology.IsBounded Vᶜ) : IsOpen (insert p (unitInversion p ⁻¹' V)) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall p
  have hR' : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hball : ball p (max R 1)⁻¹ ⊆ insert p (unitInversion p ⁻¹' V) := by
    intro y hy
    rcases eq_or_ne y p with rfl | hyp
    · exact mem_insert _ _
    · refine mem_insert_of_mem _ ?_
      by_contra hyV
      have h1 := hR hyV
      rw [mem_closedBall, dist_eq_norm, norm_unitInversion_sub] at h1
      rw [mem_ball, dist_eq_norm] at hy
      have hpos : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyp)
      have h2 : max R 1 < ‖y - p‖⁻¹ := by
        rw [lt_inv_comm₀ hR' hpos]
        exact hy
      exact absurd (h1.trans (le_max_left R 1)) (not_le.mpr h2)
  have hEq : insert p (unitInversion p ⁻¹' V) =
      ball p (max R 1)⁻¹ ∪ ({p}ᶜ ∩ unitInversion p ⁻¹' V) := by
    ext y
    constructor
    · rintro (rfl | hy)
      · exact Or.inl (mem_ball_self (inv_pos.mpr hR'))
      · by_cases hyp : y = p
        · rw [hyp]
          exact Or.inl (mem_ball_self (inv_pos.mpr hR'))
        · exact Or.inr ⟨hyp, hy⟩
    · rintro (hy | hy)
      · exact hball hy
      · exact mem_insert_of_mem _ hy.2
  rw [hEq]
  exact isOpen_ball.union
    ((continuousOn_unitInversion p).isOpen_inter_preimage isOpen_compl_singleton hV)

omit [NormedSpace ℝ E] in
/-- A closed embedding of the exterior of the unit ball into a space with compact closed balls
sends far points far: the points whose image is within a given distance of `p` are bounded. -/
theorem exists_norm_le_of_isClosedEmbedding [ProperSpace E] {e : {z : E // 1 ≤ ‖z‖} → E}
    (he : IsClosedEmbedding e) (p : E) (R : ℝ) :
    ∃ R' : ℝ, ∀ z : {z : E // 1 ≤ ‖z‖}, ‖e z - p‖ ≤ R → ‖(z : E)‖ ≤ R' := by
  have hK : IsCompact (e ⁻¹' closedBall p R) := he.isCompact_preimage (isCompact_closedBall p R)
  obtain ⟨R', hR'⟩ := (hK.image continuous_subtype_val).isBounded.subset_closedBall (0 : E)
  refine ⟨R', fun z hz => ?_⟩
  have : (z : E) ∈ closedBall (0 : E) R' :=
    hR' ⟨z, by rwa [mem_preimage, mem_closedBall, dist_eq_norm], rfl⟩
  rwa [mem_closedBall_zero_iff] at this

open Classical in
/-- The ball obtained by inverting an embedded exterior.  Let `e` be a closed embedding of the
exterior `{z | 1 ≤ ‖z‖}` of the unit ball which misses the point `p` and maps the open exterior
`{z | 1 < ‖z‖}` onto an open set with bounded complement.  Then there is an embedding `f` of
the closed unit ball, mapping the open ball onto an open set, which on the unit sphere is `e`
followed by the inversion about `p`. -/
theorem exists_ball_of_exterior [ProperSpace E] {e : {z : E // 1 ≤ ‖z‖} → E}
    (he : IsClosedEmbedding e) {p : E} (hp : p ∉ range e)
    (hopen : IsOpen (e '' {z | 1 < ‖(z : E)‖}))
    (hbdd : Bornology.IsBounded (e '' {z | 1 < ‖(z : E)‖})ᶜ) :
    ∃ f : closedBall (0 : E) 1 → E, IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : E)‖ < 1}) ∧
      ∀ (z : E) (hz : ‖z‖ = 1),
        f ⟨z, mem_closedBall_zero_iff.2 hz.le⟩ = unitInversion p (e ⟨z, hz.ge⟩) := by
  -- the extension of `e` by the constant `p`, and the candidate map on the whole space
  let e' : E → E := fun z => if h : 1 ≤ ‖z‖ then e ⟨z, h⟩ else p
  let F : E → E := fun y => if 1 ≤ ‖unitInversion 0 y‖ then
    unitInversion p (e' (unitInversion 0 y)) else p
  have he' : ∀ (z : E) (h : 1 ≤ ‖z‖), e' z = e ⟨z, h⟩ := fun z h => dif_pos h
  have he'c : ContinuousOn e' {z | 1 ≤ ‖z‖} := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    have : ({z : E | 1 ≤ ‖z‖}).domRestrict e' = e :=
      funext fun z : {z : E // 1 ≤ ‖z‖} => he' z.1 z.2
    rw [this]
    exact he.continuous
  have hnorm : ∀ y : E, ‖unitInversion 0 y‖ = ‖y‖⁻¹ := fun y => by
    simpa using norm_unitInversion_sub 0 y
  have hge : ∀ y : E, y ≠ 0 → ‖y‖ ≤ 1 → 1 ≤ ‖unitInversion 0 y‖ := fun y hy hy1 => by
    rw [hnorm]
    exact (one_le_inv₀ (norm_pos_iff.mpr hy)).mpr hy1
  have hF0 : F 0 = p := by
    have : ¬ (1 : ℝ) ≤ ‖unitInversion (0 : E) 0‖ := by
      rw [unitInversion_center, norm_zero]
      exact not_le.mpr zero_lt_one
    exact if_neg this
  have hF : ∀ (y : E) (h : 1 ≤ ‖unitInversion 0 y‖),
      F y = unitInversion p (e ⟨unitInversion 0 y, h⟩) := fun y h => by
    change (if 1 ≤ ‖unitInversion 0 y‖ then unitInversion p (e' (unitInversion 0 y)) else p) = _
    rw [if_pos h, he' _ h]
  have hep : ∀ z, e z ≠ p := fun z hz => hp ⟨z, hz⟩
  have hFp : ∀ y : E, y ≠ 0 → ‖y‖ ≤ 1 → F y ≠ p := fun y hy hy1 => by
    rw [hF y (hge y hy hy1), Ne, unitInversion_eq_center_iff]
    exact hep _
  -- continuity away from the centre
  have hcont1 : ContinuousOn F (closedBall 0 1 \ {0}) := by
    have h1 : ContinuousOn (unitInversion (0 : E)) (closedBall 0 1 \ {0}) :=
      (continuousOn_unitInversion 0).mono fun y hy => hy.2
    have h2 : MapsTo (unitInversion (0 : E)) (closedBall 0 1 \ {0}) {z | 1 ≤ ‖z‖} :=
      fun y hy => hge y hy.2 (mem_closedBall_zero_iff.mp hy.1)
    have h3 : MapsTo e' {z | 1 ≤ ‖z‖} ({p}ᶜ : Set E) := fun z hz => by
      rw [he' z hz]
      exact hep _
    have h4 := ((continuousOn_unitInversion p).comp he'c h3).comp h1 h2
    refine h4.congr fun y hy => ?_
    exact if_pos (h2 hy)
  -- continuity at the centre
  have hcont0 : ContinuousAt F 0 := by
    rw [ContinuousAt, hF0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R', hR'⟩ := exists_norm_le_of_isClosedEmbedding he p ε⁻¹
    have hpos : 0 < max R' 1 := lt_of_lt_of_le zero_lt_one (le_max_right R' 1)
    filter_upwards [ball_mem_nhds (0 : E) (inv_pos.mpr hpos)] with y hy
    rw [mem_ball_zero_iff] at hy
    rcases eq_or_ne y 0 with rfl | hy0
    · rw [hF0, dist_self]
      exact hε
    · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      have hbig : max R' 1 < ‖unitInversion 0 y‖ := by
        rw [hnorm, lt_inv_comm₀ hpos hypos]
        exact hy
      have h1 : 1 ≤ ‖unitInversion 0 y‖ := ((le_max_right R' 1).trans_lt hbig).le
      rw [hF y h1, dist_eq_norm, norm_unitInversion_sub]
      have hfar : ε⁻¹ < ‖e ⟨unitInversion 0 y, h1⟩ - p‖ := by
        by_contra hle
        exact absurd ((hR' _ (not_lt.mp hle)).trans (le_max_left R' 1)) (not_le.mpr hbig)
      exact inv_lt_of_inv_lt₀ hε hfar
  have hcont : ContinuousOn F (closedBall 0 1) := by
    intro y hy
    rcases eq_or_ne y 0 with rfl | hy0
    · exact hcont0.continuousWithinAt
    · refine (hcont1 y ⟨hy, hy0⟩).mono_of_mem_nhdsWithin ?_
      exact inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hy0)
  -- injectivity
  have hinj : InjOn F (closedBall 0 1) := by
    intro y₁ hy₁ y₂ hy₂ h12
    rw [mem_closedBall_zero_iff] at hy₁ hy₂
    rcases eq_or_ne y₁ 0 with rfl | h1
    · by_contra h2
      exact hFp y₂ (Ne.symm h2) hy₂ (by rw [← h12, hF0])
    · rcases eq_or_ne y₂ 0 with rfl | h2
      · exact absurd (h12.trans hF0) (hFp y₁ h1 hy₁)
      · rw [hF y₁ (hge y₁ h1 hy₁), hF y₂ (hge y₂ h2 hy₂)] at h12
        have := he.injective ((unitInversion_involutive p).injective h12)
        exact (unitInversion_involutive 0).injective (congrArg Subtype.val this)
  refine ⟨fun y => F y, ?_, ?_, ?_⟩
  · have : CompactSpace (closedBall (0 : E) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    exact (Continuous.isClosedEmbedding (continuousOn_iff_continuous_domRestrict.mp hcont)
      (fun y₁ y₂ h => Subtype.ext (hinj y₁.2 y₂.2 h))).isEmbedding
  · have himage : (fun y : closedBall (0 : E) 1 => F y) '' {x | ‖(x : E)‖ < 1} =
        insert p (unitInversion p ⁻¹' (e '' {z | 1 < ‖(z : E)‖})) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change F (y : E) ∈ _
        rcases eq_or_ne (y : E) 0 with h0 | h0
        · rw [h0, hF0]
          exact mem_insert _ _
        · refine mem_insert_of_mem _ ?_
          have hy1 : ‖(y : E)‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
          rw [mem_preimage, hF _ (hge _ h0 hy1), unitInversion_involutive p]
          refine ⟨_, ?_, rfl⟩
          change 1 < ‖unitInversion 0 (y : E)‖
          rw [hnorm]
          exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hy
      · rintro (rfl | ⟨z, hz, hzx⟩)
        · exact ⟨⟨0, mem_closedBall_self zero_le_one⟩, by simp, hF0⟩
        · have hz1 : 1 < ‖(z : E)‖ := hz
          have hzpos : 0 < ‖(z : E)‖ := zero_lt_one.trans hz1
          have hylt : ‖unitInversion 0 (z : E)‖ < 1 := by
            rw [hnorm]
            exact inv_lt_one_of_one_lt₀ hz1
          have hyy : unitInversion 0 (unitInversion 0 (z : E)) = z := unitInversion_involutive 0 _
          have h1 : 1 ≤ ‖unitInversion 0 (unitInversion 0 (z : E))‖ := by
            rw [hyy]
            exact hz1.le
          refine ⟨⟨unitInversion 0 (z : E), mem_closedBall_zero_iff.mpr hylt.le⟩, hylt, ?_⟩
          change F (unitInversion 0 (z : E)) = x
          rw [hF _ h1]
          have : (⟨unitInversion 0 (unitInversion 0 (z : E)), h1⟩ : {z : E // 1 ≤ ‖z‖}) = z :=
            Subtype.ext hyy
          rw [this, hzx, unitInversion_involutive p]
    rw [himage]
    exact isOpen_insert_preimage_unitInversion hopen hbdd
  · intro z hz
    have hzz : unitInversion 0 z = z := unitInversion_of_norm_eq_one (by simpa using hz)
    have h1 : 1 ≤ ‖unitInversion 0 z‖ := by
      rw [hzz]
      exact hz.ge
    change F z = _
    rw [hF z h1]
    congr 2
    exact Subtype.ext hzz

end Schoenflies
