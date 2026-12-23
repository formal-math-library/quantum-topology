/-
The twisted thickening of the open Möbius strip: an orientable bundle of intervals over a
non-orientable surface.
-/
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.MobiusBand
import Canon.Lemmas.Manifold.MoebiusStrip
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.TorusCover
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.SphereBall

/-!
# The twisted thickening of the open Möbius strip

The open Möbius strip `F` is the quotient of the plane by the glide reflection
`(x, y) ↦ (x + 1, -y)`.  Its twisted thickening is the quotient of the thickened plane
`ℝ² × [0, 1]` by the glide reflection `(x, y, z) ↦ (x + 1, -y, 1 - z)`: a bundle of intervals
over `F` whose total space is orientable although `F` is not.  This file presents it by
coordinate changes over the two charts of `F`.

## Main definitions

* `Manifold.MoebiusStrip.thickeningCore`: the bundle, given by two trivialisations which differ by
  the reflection of the interval across the seam of the strip; `Manifold.MoebiusStrip.Thickening`
  is its total space, a smooth three-manifold with boundary, and
  `Manifold.MoebiusStrip.Thickening.zero` its zero section.
* `Manifold.MoebiusStrip.cover`: the covering of the thickening by the thickened plane.
* `Manifold.MoebiusStrip.coreStrip`, `Manifold.MoebiusStrip.coreLoop`: a band around the core
  circle of the strip and the core circle, parametrised with period `2π`.
* `Manifold.MoebiusStrip.Thickening.band`: the part of the zero section over the band, a Möbius
  band in the thickening.

## Main results

* `Manifold.MoebiusStrip.isLocalDiffeomorph_proj`, `Manifold.MoebiusStrip.isLocalDiffeomorph_cover`:
  the projections of the plane onto the strip and of the thickened plane onto the thickening are
  local diffeomorphisms.
* `Manifold.MoebiusStrip.Thickening.isOrientable`: the thickening is orientable.
* `Manifold.MoebiusStrip.Thickening.band_add_two_pi`,
  `Manifold.MoebiusStrip.Thickening.injOn_band`,
  `Manifold.MoebiusStrip.Thickening.injective_mfderiv_band`: the band is an embedded Möbius band.
* `Manifold.MoebiusStrip.Thickening.exists_eq_of_lifts_coreLoop`: any two closed curves of the
  thickening over the core circle meet.  Hence the bundle is twisted
  (`Manifold.MoebiusStrip.Thickening.not_exists_trivialization_univ`).
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

namespace MoebiusStrip

/-- The part `0 < x < 1 / 2` of the strip is open. -/
theorem isOpen_setOf_pos_lt_half : IsOpen {p : MoebiusStrip | 0 < p.1.1 ∧ p.1.1 < 1 / 2} := by
  have h : {p : MoebiusStrip | 0 < p.1.1 ∧ p.1.1 < 1 / 2} =
      chartA.source ∩ chartA ⁻¹' {q : ℝ × ℝ | q.1 < 1 / 2} := by
    ext p; rfl
  rw [h]
  exact chartA.isOpen_inter_preimage (isOpen_lt continuous_fst continuous_const)

/-- The part `1 / 2 < x` of the strip is open. -/
theorem isOpen_setOf_half_lt : IsOpen {p : MoebiusStrip | 1 / 2 < p.1.1} := by
  have h : {p : MoebiusStrip | 1 / 2 < p.1.1} =
      chartA.source ∩ chartA ⁻¹' {q : ℝ × ℝ | 1 / 2 < q.1} := by
    ext p
    constructor
    · intro hp
      have hp' : 1 / 2 < p.1.1 := hp
      exact ⟨show 0 < p.1.1 by linarith, hp'⟩
    · intro hp
      exact hp.2
  rw [h]
  exact chartA.isOpen_inter_preimage (isOpen_lt continuous_const continuous_fst)

/-- The coordinate change of the twisted thickening of the strip between the trivialisations `i`
and `j` over the point `p`: the identity of the interval if `i = j` or `p` lies in the part
`x < 1 / 2` of the strip, the reflection `t ↦ 1 - t` otherwise. -/
def twistChange (i j : Bool) (p : MoebiusStrip) (t : unitInterval) : unitInterval :=
  if i = j ∨ p.1.1 < 1 / 2 then t else unitInterval.symm t

/-- The coordinate changes of the twisted thickening are smooth where they are used: for
`i = j`, and off the seam and the line `x = 1 / 2`. -/
theorem contMDiffOn_twistChange (i j : Bool) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (fun q : MoebiusStrip × unitInterval => (q.1, twistChange i j q.1 q.2))
      {q | i = j ∨ (0 < q.1.1.1 ∧ q.1.1.1 ≠ 1 / 2)} := by
  by_cases hij : i = j
  · refine contMDiffOn_id.congr ?_
    intro q _
    simp [twistChange, hij]
  have hA : IsOpen {q : MoebiusStrip × unitInterval | 0 < q.1.1.1 ∧ q.1.1.1 < 1 / 2} :=
    isOpen_setOf_pos_lt_half.preimage continuous_fst
  have hB : IsOpen {q : MoebiusStrip × unitInterval | 1 / 2 < q.1.1.1} :=
    isOpen_setOf_half_lt.preimage continuous_fst
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (fun q : MoebiusStrip × unitInterval => (q.1, twistChange i j q.1 q.2))
      {q | 0 < q.1.1.1 ∧ q.1.1.1 < 1 / 2} := by
    refine contMDiffOn_id.congr ?_
    intro q hq
    have hq' : q.1.1.1 < 1 / 2 := hq.2
    show (q.1, twistChange i j q.1 q.2) = q
    rw [twistChange, if_pos (Or.inr hq')]
  have h2 : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (fun q : MoebiusStrip × unitInterval => (q.1, twistChange i j q.1 q.2))
      {q | 1 / 2 < q.1.1.1} := by
    have h3 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
        (Prod.map (id : MoebiusStrip → MoebiusStrip) unitInterval.symm) :=
      contMDiff_id.prodMap unitInterval.contMDiff_symm
    refine h3.contMDiffOn.congr ?_
    intro q hq
    have hq' : ¬ q.1.1.1 < 1 / 2 := not_lt.2 (le_of_lt hq)
    show (q.1, twistChange i j q.1 q.2) = (q.1, unitInterval.symm q.2)
    rw [twistChange, if_neg (not_or.2 ⟨hij, hq'⟩)]
  refine (h1.union_of_isOpen h2 hA hB).mono ?_
  rintro q (h | h)
  · exact absurd h hij
  · rcases lt_or_gt_of_ne h.2 with h' | h'
    · exact Or.inl ⟨h.1, h'⟩
    · exact Or.inr h'

/-- The twisted thickening of the open Möbius strip, given by coordinate changes: two
trivialisations with fibre `[0, 1]`, over the complement of the seam and over the complement of
the line `x = 1 / 2`, which agree over the part `0 < x < 1 / 2` and differ by the reflection of
the interval over the part `1 / 2 < x`. -/
def thickeningCore : FiberBundleCore Bool MoebiusStrip unitInterval where
  baseSet i := {p | bif i then 0 < p.1.1 else p.1.1 ≠ 1 / 2}
  isOpen_baseSet i := by
    cases i
    · exact isOpen_sourceB
    · exact isOpen_sourceA
  indexAt p := decide (0 < p.1.1)
  mem_baseSet_at p := by
    by_cases h : 0 < p.1.1
    · simp [h]
    · have h' : p.1.1 ≠ 1 / 2 := by linarith
      simpa [h] using h'
  coordChange := twistChange
  coordChange_self i p _ t := by simp [twistChange]
  continuousOn_coordChange i j := by
    refine (continuous_snd.comp_continuousOn (contMDiffOn_twistChange i j).continuousOn).mono ?_
    rintro q ⟨⟨hi, hj⟩, -⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · refine Or.inr ?_
      cases i <;> cases j
      · exact absurd rfl hij
      · exact ⟨hj, hi⟩
      · exact ⟨hi, hj⟩
      · exact absurd rfl hij
  coordChange_comp i j k p _ t := by
    unfold twistChange
    by_cases h : p.1.1 < 1 / 2
    · rw [if_pos (Or.inr h), if_pos (Or.inr h), if_pos (Or.inr h)]
    · have hc : ∀ a b : Bool, (a = b ∨ p.1.1 < 1 / 2) ↔ a = b := fun a b => or_iff_left h
      simp only [hc]
      cases i <;> cases j <;> cases k <;> simp

/-- The twisted thickening of the open Möbius strip: the total space of the twisted bundle with
fibre `[0, 1]` over the strip whose fibre is reflected when the seam is crossed. -/
abbrev Thickening : Type := thickeningCore.TotalSpace

/-- The twisted thickening is charted by its two trivialisations followed by the charts of
the product of the strip with `[0, 1]`. -/
instance : ChartedSpace (ModelProd (ℝ × ℝ) (EuclideanHalfSpace 1)) Thickening :=
  thickeningCore.totalSpaceChartedSpace

/-- The twisted thickening is a Hausdorff space. -/
instance : T2Space Thickening := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : thickeningCore.proj x = thickeningCore.proj y
  · have hx : x ∈ (thickeningCore.localTriv (thickeningCore.indexAt x.proj)).source :=
      thickeningCore.mem_localTriv_source _ _ |>.2 (thickeningCore.mem_baseSet_at x.proj)
    have hy : y ∈ (thickeningCore.localTriv (thickeningCore.indexAt x.proj)).source := by
      refine thickeningCore.mem_localTriv_source _ _ |>.2 ?_
      rw [← show thickeningCore.proj y = y.proj from rfl, ← h]
      exact thickeningCore.mem_baseSet_at x.proj
    exact exists_disjoint_open_of_mem_source
      (thickeningCore.localTriv (thickeningCore.indexAt x.proj)).toOpenPartialHomeomorph hx hy hxy
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation h
    exact ⟨thickeningCore.proj ⁻¹' u, thickeningCore.proj ⁻¹' v,
      hu.preimage thickeningCore.continuous_proj, hv.preimage thickeningCore.continuous_proj,
      hxu, hyv, huv.preimage _⟩

namespace Thickening

/-- The zero section of the twisted thickening: the middle point of every fibre. -/
def zero (p : MoebiusStrip) : Thickening := ⟨p, ⟨1 / 2, by norm_num, by norm_num⟩⟩

/-- The trivialisation changes of the twisted thickening are smooth. -/
theorem contMDiffOn_trivChange (i j : Bool) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (thickeningCore.trivChange i j) (thickeningCore.trivChange i j).source := by
  refine (contMDiffOn_twistChange i j).mono ?_
  rintro q ⟨⟨hi, hj⟩, -⟩
  by_cases hij : i = j
  · exact Or.inl hij
  · refine Or.inr ?_
    cases i <;> cases j
    · exact absurd rfl hij
    · exact ⟨hj, hi⟩
    · exact ⟨hi, hj⟩
    · exact absurd rfl hij

/-- The twisted thickening is a smooth manifold with boundary. -/
instance : IsManifold (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ Thickening :=
  thickeningCore.isManifold_totalSpace 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) contMDiffOn_trivChange

/-- The two trivialisations of the twisted thickening are smooth. -/
theorem contMDiffOn_localTriv (i : Bool) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ (thickeningCore.localTriv i)
      (thickeningCore.localTriv i).source :=
  thickeningCore.contMDiffOn_localTriv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) contMDiffOn_trivChange i

/-- The inverses of the two trivialisations of the twisted thickening are smooth. -/
theorem contMDiffOn_localTriv_symm (i : Bool) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (thickeningCore.localTriv i).toOpenPartialHomeomorph.symm
      (thickeningCore.localTriv i).target :=
  thickeningCore.contMDiffOn_localTriv_symm 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 1) contMDiffOn_trivChange i

/-- In both trivialisations of the twisted thickening the zero section is the level `1/2`. -/
theorem localTriv_zero (i : Bool) (p : MoebiusStrip) :
    ((thickeningCore.localTriv i (zero p)).2 : ℝ) = 1 / 2 := by
  change ((twistChange (thickeningCore.indexAt p) i p ⟨1 / 2, _⟩ : unitInterval) : ℝ) = 1 / 2
  unfold twistChange
  split_ifs
  · rfl
  · rw [unitInterval.coe_symm_eq]
    norm_num


/-- The bundle projection of the twisted thickening is smooth. -/
theorem contMDiff_proj :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ∞ thickeningCore.proj := by
  intro x
  have hx : x ∈ (thickeningCore.localTriv (thickeningCore.indexAt x.proj)).source :=
    thickeningCore.mk_mem_localTrivAt_source x.proj x.2
  have h1 := ((contMDiffOn_localTriv (thickeningCore.indexAt x.proj)) x hx).contMDiffAt
    ((thickeningCore.localTriv _).open_source.mem_nhds hx)
  exact contMDiffAt_fst.comp x h1

/-- The point of the twisted thickening over `p` at the level `1 / 2` is the zero section, in
whichever trivialisation the level is read. -/
theorem twistChange_half (i j : Bool) (p : MoebiusStrip) :
    twistChange i j p ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  unfold twistChange
  split_ifs
  · rfl
  · apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    norm_num

/-- The zero section of the twisted thickening is smooth. -/
theorem contMDiff_zero :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ zero := by
  intro p
  have hp : p ∈ thickeningCore.baseSet (thickeningCore.indexAt p) :=
    thickeningCore.mem_baseSet_at p
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (fun q : MoebiusStrip => (q, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))) p :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hmem : (p, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ∈
      (thickeningCore.localTriv (thickeningCore.indexAt p)).target := by
    rw [thickeningCore.mem_localTriv_target]
    exact hp
  have h2 := ((contMDiffOn_localTriv_symm (thickeningCore.indexAt p)) _ hmem).contMDiffAt
    ((thickeningCore.localTriv _).open_target.mem_nhds hmem)
  refine (h2.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [(thickeningCore.isOpen_baseSet _).mem_nhds hp] with q _
  show zero q = ⟨q, twistChange _ _ q ⟨1 / 2, _⟩⟩
  rw [twistChange_half]
  rfl

end Thickening

/-- The `n`-th power of the reflection `t ↦ 1 - t` of the interval. -/
def flipPow (n : ℤ) (t : unitInterval) : unitInterval :=
  if Even n then t else unitInterval.symm t

/-- The powers of the reflection of the interval compose by adding the exponents. -/
theorem flipPow_flipPow (m n : ℤ) (t : unitInterval) :
    flipPow m (flipPow n t) = flipPow (m + n) t := by
  unfold flipPow
  by_cases hm : Even m <;> by_cases hn : Even n <;>
    simp [hm, hn, Int.even_add, unitInterval.symm_symm]

/-- The reflection of the interval is its first power. -/
theorem flipPow_one (t : unitInterval) : flipPow 1 t = unitInterval.symm t := by
  simp [flipPow]

/-- The `n`-th power of the glide reflection `(x, y, z) ↦ (x + 1, -y, 1 - z)` of the thickened
plane `ℝ² × [0, 1]`. -/
def deck (n : ℤ) (a : (ℝ × ℝ) × unitInterval) : (ℝ × ℝ) × unitInterval :=
  ((a.1.1 + n, (-1 : ℝ) ^ n * a.1.2), flipPow n a.2)

/-- The covering of the twisted thickening of the strip by the thickened plane: the point
`(x, y, z)` goes to the point over the image of `(x, y)` in the strip whose level is `z` or
`1 - z`, according to the parity of the integer part of `x`. -/
def cover (a : (ℝ × ℝ) × unitInterval) : Thickening := ⟨proj a.1, flipPow ⌊a.1.1⌋ a.2⟩

/-- The covering is invariant under the glide reflection. -/
theorem cover_deck (n : ℤ) (a : (ℝ × ℝ) × unitInterval) : cover (deck n a) = cover a := by
  have h1 : proj (deck n a).1 = proj a.1 := (proj_eq_proj_iff.2 ⟨n, rfl⟩).symm
  have h2 : ⌊(deck n a).1.1⌋ = ⌊a.1.1⌋ + n := Int.floor_add_intCast _ _
  have h3 : flipPow ⌊(deck n a).1.1⌋ (deck n a).2 = flipPow ⌊a.1.1⌋ a.2 := by
    show flipPow ⌊(deck n a).1.1⌋ (flipPow n a.2) = flipPow ⌊a.1.1⌋ a.2
    rw [h2, flipPow_flipPow]
    unfold flipPow
    have : Even (⌊a.1.1⌋ + n + n) ↔ Even ⌊a.1.1⌋ := by
      rw [add_assoc, Int.even_add]
      simp
    rw [if_congr this rfl rfl]
  show (⟨proj (deck n a).1, flipPow ⌊(deck n a).1.1⌋ (deck n a).2⟩ : Thickening) =
    ⟨proj a.1, flipPow ⌊a.1.1⌋ a.2⟩
  rw [h1, h3]

/-- Two points of the thickened plane with the same image in the twisted thickening differ by a
power of the glide reflection. -/
theorem exists_deck_of_cover_eq {a a' : (ℝ × ℝ) × unitInterval} (h : cover a = cover a') :
    ∃ n : ℤ, a' = deck n a := by
  have h1 : proj a.1 = proj a'.1 := congrArg Bundle.TotalSpace.proj h
  have h2 : flipPow ⌊a.1.1⌋ a.2 = flipPow ⌊a'.1.1⌋ a'.2 := congrArg Bundle.TotalSpace.snd h
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 h1
  refine ⟨n, Prod.ext hn ?_⟩
  have h3 : ⌊a'.1.1⌋ = ⌊a.1.1⌋ + n := by
    rw [hn]
    exact Int.floor_add_intCast _ _
  rw [h3] at h2
  have h4 := congrArg (flipPow (⌊a.1.1⌋ + n)) h2
  rw [flipPow_flipPow, flipPow_flipPow] at h4
  show a'.2 = flipPow n a.2
  have e1 : flipPow (⌊a.1.1⌋ + n + (⌊a.1.1⌋ + n)) a'.2 = a'.2 := by
    unfold flipPow
    rw [if_pos (by simp)]
  have e2 : flipPow (⌊a.1.1⌋ + n + ⌊a.1.1⌋) a.2 = flipPow n a.2 := by
    unfold flipPow
    have : Even (⌊a.1.1⌋ + n + ⌊a.1.1⌋) ↔ Even n := by
      rw [add_comm, ← add_assoc, Int.even_add]
      simp
    rw [if_congr this rfl rfl]
  rw [← e1, ← h4, e2]

/-- The covering of the twisted thickening by the thickened plane is onto. -/
theorem surjective_cover : Function.Surjective cover := by
  intro x
  refine ⟨(x.proj.1, x.2), ?_⟩
  have h1 : ⌊x.proj.1.1⌋ = 0 :=
    Int.floor_eq_iff.2 ⟨by simpa using x.proj.2.1, by simpa using x.proj.2.2⟩
  show (⟨proj x.proj.1, flipPow ⌊x.proj.1.1⌋ x.2⟩ : Thickening) = x
  rw [h1, proj_val]
  simp [flipPow]

/-- A point of the thickened plane whose image in the twisted thickening lies on the zero section
has level `1 / 2`. -/
theorem coe_snd_of_cover_eq_zero {a : (ℝ × ℝ) × unitInterval} {p : MoebiusStrip}
    (h : cover a = Thickening.zero p) : (a.2 : ℝ) = 1 / 2 := by
  have h2 : flipPow ⌊a.1.1⌋ a.2 = ⟨1 / 2, by norm_num, by norm_num⟩ :=
    congrArg Bundle.TotalSpace.snd h
  have h3 : ((flipPow ⌊a.1.1⌋ a.2 : unitInterval) : ℝ) = 1 / 2 := by rw [h2]
  unfold flipPow at h3
  split_ifs at h3
  · exact h3
  · rw [unitInterval.coe_symm_eq] at h3
    linarith

/-- Read in a suitable trivialisation of the twisted thickening, the covering is locally the
product of the projection of the plane onto the strip and a power of the reflection of the
interval. -/
theorem exists_localTriv_cover (a₀ : (ℝ × ℝ) × unitInterval) :
    ∃ (i : Bool) (n : ℤ), ∀ᶠ a in 𝓝 a₀, proj a.1 ∈ thickeningCore.baseSet i ∧
      thickeningCore.localTriv i (cover a) = (proj a.1, flipPow n a.2) := by
  by_cases h : ∃ m : ℤ, a₀.1.1 = m
  · obtain ⟨m, hm⟩ := h
    refine ⟨false, m, ?_⟩
    have hmem : a₀.1.1 ∈ Ioo (m - 1 / 2 : ℝ) (m + 1 / 2) := by
      rw [hm]
      constructor <;> linarith
    filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).mem_nhds hmem]
      with a ha
    have ha' : a.1.1 ∈ Ioo (m - 1 / 2 : ℝ) (m + 1 / 2) := ha
    obtain ⟨hne, -⟩ := coordB_proj ha'
    refine ⟨hne, ?_⟩
    show ((proj a.1, twistChange (decide (0 < (proj a.1).1.1)) false (proj a.1)
      (flipPow ⌊a.1.1⌋ a.2)) : MoebiusStrip × unitInterval) = (proj a.1, flipPow m a.2)
    congr 1
    rcases lt_or_ge a.1.1 m with hlt | hge
    · have hfl : ⌊a.1.1⌋ = m - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [ha'.1], by push_cast; linarith⟩
      have hx : (proj a.1).1.1 = a.1.1 - ((m - 1 : ℤ) : ℝ) := by rw [proj_fst, hfl]
      have hgt : 1 / 2 < (proj a.1).1.1 := by
        rw [hx]
        push_cast
        linarith [ha'.1]
      have hpos : 0 < (proj a.1).1.1 := by linarith
      rw [twistChange, if_neg (not_or.2 ⟨by simp [hpos], not_lt.2 hgt.le⟩), hfl, ← flipPow_one,
        flipPow_flipPow]
      congr 1
      ring
    · have hfl : ⌊a.1.1⌋ = m := Int.floor_eq_iff.2 ⟨hge, by linarith [ha'.2]⟩
      have hx : (proj a.1).1.1 = a.1.1 - (m : ℝ) := by rw [proj_fst, hfl]
      have hlt : (proj a.1).1.1 < 1 / 2 := by
        rw [hx]
        linarith [ha'.2]
      rw [twistChange, if_pos (Or.inr hlt), hfl]
  · have hmem : a₀.1.1 ∈ Ioo (⌊a₀.1.1⌋ : ℝ) (⌊a₀.1.1⌋ + 1) :=
      ⟨lt_of_le_of_ne (Int.floor_le _) fun h' => h ⟨_, h'.symm⟩, Int.lt_floor_add_one _⟩
    refine ⟨true, ⌊a₀.1.1⌋, ?_⟩
    filter_upwards [(isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).mem_nhds hmem]
      with a ha
    have ha' : a.1.1 ∈ Ioo (⌊a₀.1.1⌋ : ℝ) (⌊a₀.1.1⌋ + 1) := ha
    have hfl : ⌊a.1.1⌋ = ⌊a₀.1.1⌋ := Int.floor_eq_iff.2 ⟨ha'.1.le, ha'.2⟩
    have hpos : 0 < (proj a.1).1.1 := (proj_fst_pos_iff a.1).2 ⟨_, ha'⟩
    refine ⟨hpos, ?_⟩
    show ((proj a.1, twistChange (decide (0 < (proj a.1).1.1)) true (proj a.1)
      (flipPow ⌊a.1.1⌋ a.2)) : MoebiusStrip × unitInterval) = (proj a.1, flipPow ⌊a₀.1.1⌋ a.2)
    rw [twistChange, if_pos (Or.inl (by simp [hpos])), hfl]


/-- Every glide of the plane is a diffeomorphism. -/
def glideDiffeomorph (n : ℤ) : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := glide n
  invFun := glide (-n)
  left_inv q := by
    have h : (-1 : ℝ) ^ (-n) * (-1 : ℝ) ^ n = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
    refine Prod.ext (by simp [glide]) ?_
    show (-1 : ℝ) ^ (-n) * ((-1 : ℝ) ^ n * q.2) = q.2
    rw [← mul_assoc, h, one_mul]
  right_inv q := by
    have h : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (-n) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      simp
    refine Prod.ext (by simp [glide]) ?_
    show (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (-n) * q.2) = q.2
    rw [← mul_assoc, h, one_mul]
  contMDiff_toFun := (contDiff_glide n).contMDiff
  contMDiff_invFun := (contDiff_glide (-n)).contMDiff

/-- The projection of the plane onto the open Möbius strip is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ proj := by
  intro q₀
  have he : chartAt (ℝ × ℝ) (proj q₀) ∈ atlas (ℝ × ℝ) MoebiusStrip := chart_mem_atlas _ _
  have hs : proj q₀ ∈ (chartAt (ℝ × ℝ) (proj q₀)).source := mem_chart_source _ _
  obtain ⟨n, hn⟩ := eventuallyEq_chart_proj he hs
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (glide n) q₀ :=
    (glideDiffeomorph n).isLocalDiffeomorph q₀
  have hmem : glide n q₀ ∈ (chartAt (ℝ × ℝ) (proj q₀)).target := by
    rw [← hn.self_of_nhds]
    exact (chartAt (ℝ × ℝ) (proj q₀)).map_source hs
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (chartAt (ℝ × ℝ) (proj q₀)).symm (glide n q₀) :=
    isLocalDiffeomorphAt_chart_symm (IsManifold.subset_maximalAtlas he) hmem
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h1.comp _ _ h2) ?_
  filter_upwards [hn, continuous_proj.continuousAt.preimage_mem_nhds
    ((chartAt (ℝ × ℝ) (proj q₀)).open_source.mem_nhds hs)] with q hq hqs
  show (chartAt (ℝ × ℝ) (proj q₀)).symm (glide n q) = proj q
  rw [← hq]
  exact (chartAt (ℝ × ℝ) (proj q₀)).left_inv hqs

/-- Every power of the reflection of the interval is a local diffeomorphism. -/
theorem isLocalDiffeomorph_flipPow (n : ℤ) : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (flipPow n) := by
  by_cases hn : Even n
  · have : flipPow n = id := funext fun t => if_pos hn
    rw [this]
    exact (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph
  · have : flipPow n = BordismB.intervalFlip := funext fun t => if_neg hn
    rw [this]
    exact BordismB.intervalFlip.isLocalDiffeomorph

namespace Thickening

/-- The inverse of a trivialisation of the twisted thickening, as a partial diffeomorphism. -/
def localTrivSymm (i : Bool) :
    PartialDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1))
      (MoebiusStrip × unitInterval) Thickening ∞ where
  toPartialEquiv := (thickeningCore.localTriv i).toPartialEquiv.symm
  open_source := (thickeningCore.localTriv i).open_target
  open_target := (thickeningCore.localTriv i).open_source
  contMDiffOn_toFun := contMDiffOn_localTriv_symm i
  contMDiffOn_invFun := contMDiffOn_localTriv i

end Thickening

/-- The covering of the twisted thickening by the thickened plane is a local diffeomorphism. -/
theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ cover := by
  intro a₀
  obtain ⟨i, n, h⟩ := exists_localTriv_cover a₀
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (Prod.map proj (flipPow n)) a₀ :=
    (isLocalDiffeomorph_proj a₀.1).prodMap (isLocalDiffeomorph_flipPow n a₀.2)
  have hmem : Prod.map proj (flipPow n) a₀ ∈ (thickeningCore.localTriv i).target := by
    rw [thickeningCore.mem_localTriv_target]
    exact h.self_of_nhds.1
  have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞
      (Thickening.localTrivSymm i) (Prod.map proj (flipPow n) a₀) :=
    (Thickening.localTrivSymm i).isLocalDiffeomorphAt _ _ _ hmem
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq (h1.comp _ _ h2) ?_
  filter_upwards [h] with a ha
  show (thickeningCore.localTriv i).toOpenPartialHomeomorph.symm (proj a.1, flipPow n a.2) = cover a
  rw [← ha.2]
  refine (thickeningCore.localTriv i).toOpenPartialHomeomorph.left_inv ?_
  show cover a ∈ (thickeningCore.localTriv i).source
  rw [thickeningCore.mem_localTriv_source]
  exact ha.1


/-- The orientation of the thickened plane `ℝ² × [0, 1]`: the product of a constant orientation
of the plane and the standard orientation of the interval. -/
def coverOrientation :
    Orientation (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ((ℝ × ℝ) × unitInterval) :=
  (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (Module.finBasis ℝ (ℝ × ℝ)).orientation).prod
    (Orientation.icc 0 1)

/-- The map `(x, y) ↦ (x + c, ε y)` of the plane has derivative `(u, v) ↦ (u, ε v)`. -/
theorem hasFDerivAt_planeShift (c ε : ℝ) (v : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1 + c, ε * q.2))
      (((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + ε • ContinuousLinearMap.snd ℝ ℝ ℝ)) v := by
  have h := (hasFDerivAt_plane_linear 1 0 0 ε v).add_const ((c, 0) : ℝ × ℝ)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  show (q.1 + c, ε * q.2) = (1 * q.1 + 0 * q.2, 0 * q.1 + ε * q.2) + (c, 0)
  ext <;> simp

/-- Every power of the glide reflection of the thickened plane is differentiable. -/
theorem mdifferentiable_deck (n : ℤ) :
    MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) (deck n) := by
  have hd1 : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1 + (n : ℝ), (-1 : ℝ) ^ n * q.2)) := fun v =>
    (hasFDerivAt_planeShift n ((-1 : ℝ) ^ n) v).differentiableAt.mdifferentiableAt
  have hd2 : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (flipPow n) :=
    (isLocalDiffeomorph_flipPow n).mdifferentiable (by simp)
  exact fun a => (hd1 a.1).prodMap (hd2 a.2)

/-- Every power of the glide reflection of the thickened plane preserves its orientation. -/
theorem preserves_deck (n : ℤ) : coverOrientation.Preserves coverOrientation (deck n) := by
  have hd1 : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1 + (n : ℝ), (-1 : ℝ) ^ n * q.2)) := fun v =>
    (hasFDerivAt_planeShift n ((-1 : ℝ) ^ n) v).differentiableAt.mdifferentiableAt
  have hd2 : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (flipPow n) :=
    (isLocalDiffeomorph_flipPow n).mdifferentiable (by simp)
  have hdeck : deck n = Prod.map (fun q : ℝ × ℝ => (q.1 + (n : ℝ), (-1 : ℝ) ^ n * q.2))
      (flipPow n) := rfl
  rw [hdeck]
  rcases Int.even_or_odd n with hn | hn
  · have hε : (-1 : ℝ) ^ n = 1 := hn.neg_one_zpow
    have hp1 : (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (Module.finBasis ℝ (ℝ × ℝ)).orientation).Preserves
        (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (Module.finBasis ℝ (ℝ × ℝ)).orientation)
        (fun q : ℝ × ℝ => (q.1 + (n : ℝ), (-1 : ℝ) ^ n * q.2)) := fun v =>
      Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
        ((hasFDerivAt_planeShift n ((-1 : ℝ) ^ n) v).hasMFDerivAt.mfderiv)
        (by rw [det_plane_linear, hε]; norm_num)
    have hp2 : (Orientation.icc (0 : ℝ) 1).Preserves (Orientation.icc 0 1) (flipPow n) := by
      have : flipPow n = id := funext fun t => if_pos hn
      rw [this]
      exact Orientation.Preserves.id _
    exact Orientation.Preserves.prodMap hp1 hp2 hd1 hd2
  · have hε : (-1 : ℝ) ^ n = -1 := hn.neg_one_zpow
    have hp1 : (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (Module.finBasis ℝ (ℝ × ℝ)).orientation).Preserves
        (-Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (Module.finBasis ℝ (ℝ × ℝ)).orientation)
        (fun q : ℝ × ℝ => (q.1 + (n : ℝ), (-1 : ℝ) ^ n * q.2)) := fun v =>
      Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
        ((hasFDerivAt_planeShift n ((-1 : ℝ) ^ n) v).hasMFDerivAt.mfderiv)
        (by rw [det_plane_linear, hε]; norm_num)
    have hp2 : (Orientation.icc (0 : ℝ) 1).Preserves (-Orientation.icc 0 1) (flipPow n) := by
      have : flipPow n = BordismB.intervalFlip := funext fun t => if_neg (Int.not_even_iff_odd.2 hn)
      rw [this]
      exact BordismB.reverses_intervalFlip
    have h := Orientation.Preserves.prodMap hp1 hp2 hd1 hd2
    rwa [Orientation.neg_prod_neg] at h

/-- The twisted thickening of the open Möbius strip is orientable: the orientation of the
thickened plane, which the glide reflection `(x, y, z) ↦ (x + 1, -y, 1 - z)` preserves, descends
along the covering. -/
theorem Thickening.isOrientable :
    IsOrientableB (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) Thickening := by
  obtain ⟨o, -, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph (n := ∞)
    (by simp) coverOrientation isLocalDiffeomorph_cover surjective_cover (fun x y hxy => by
      obtain ⟨n, rfl⟩ := exists_deck_of_cover_eq hxy
      exact ⟨deck n, rfl, Filter.Eventually.of_forall (cover_deck n),
        mdifferentiable_deck n x, preserves_deck n x⟩)
  exact ⟨o⟩


/-- The rescaling `(s, u) ↦ (s / 2π, u / 2)` of the plane, as a diffeomorphism. -/
def stripScale : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun x := (x.1 / (2 * Real.pi), x.2 / 2)
  invFun x := (x.1 * (2 * Real.pi), x.2 * 2)
  left_inv x := by
    have h : (2 * Real.pi) ≠ 0 := by positivity
    refine Prod.ext ?_ ?_
    · show x.1 / (2 * Real.pi) * (2 * Real.pi) = x.1
      field_simp
    · show x.2 / 2 * 2 = x.2
      ring
  right_inv x := by
    have h : (2 * Real.pi) ≠ 0 := by positivity
    refine Prod.ext ?_ ?_
    · show x.1 * (2 * Real.pi) / (2 * Real.pi) = x.1
      field_simp
    · show x.2 * 2 / 2 = x.2
      ring
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (x.1 / (2 * Real.pi), x.2 / 2)) := by fun_prop
    exact h.contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ (fun x : ℝ × ℝ => (x.1 * (2 * Real.pi), x.2 * 2)) := by fun_prop
    exact h.contMDiff

/-- A band around the core circle of the strip, as a map of the plane: the point `(s, u)` goes
to the image of `(s / 2π, u / 2)`.  The first variable has period `2π` up to the sign of the
second variable. -/
def coreStrip (x : ℝ × ℝ) : MoebiusStrip := proj (x.1 / (2 * Real.pi), x.2 / 2)

/-- The core circle of the strip, as a curve of period `2π`. -/
def coreLoop (s : ℝ) : MoebiusStrip := coreStrip (s, 0)

/-- The band around the core circle is a local diffeomorphism of the plane onto the strip. -/
theorem isLocalDiffeomorph_coreStrip :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ coreStrip := fun x =>
  (stripScale.isLocalDiffeomorph x).comp _ _ (isLocalDiffeomorph_proj (stripScale x))

/-- Going once around the core circle reverses the band around it. -/
theorem coreStrip_add_two_pi (s u : ℝ) : coreStrip (s + 2 * Real.pi, u) = coreStrip (s, -u) := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  have h1 := proj_glideReflection (s / (2 * Real.pi), -u / 2)
  show proj ((s + 2 * Real.pi) / (2 * Real.pi), u / 2) = proj (s / (2 * Real.pi), -u / 2)
  rw [← h1]
  congr 1
  refine Prod.ext ?_ ?_
  · show (s + 2 * Real.pi) / (2 * Real.pi) = s / (2 * Real.pi) + 1
    field_simp
  · show u / 2 = -(-u / 2)
    ring

/-- The band around the core circle is injective on the part `[0, 2π) × ℝ` of the plane. -/
theorem injOn_coreStrip : InjOn coreStrip {x | x.1 ∈ Ico 0 (2 * Real.pi)} := by
  have h : (0 : ℝ) < 2 * Real.pi := by positivity
  have key : ∀ x : ℝ × ℝ, x.1 ∈ Ico 0 (2 * Real.pi) →
      (coreStrip x).1 = (x.1 / (2 * Real.pi), x.2 / 2) := by
    intro x hx
    have hm : (x.1 / (2 * Real.pi), x.2 / 2).1 ∈ Ico ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by
      constructor
      · simpa using div_nonneg hx.1 h.le
      · simpa using (div_lt_one h).2 hx.2
    show (proj (x.1 / (2 * Real.pi), x.2 / 2)).1 = _
    rw [proj_eq_of_mem_Ico hm, glide_zero]
  intro x hx y hy hxy
  have h1 : (x.1 / (2 * Real.pi), x.2 / 2) = (y.1 / (2 * Real.pi), y.2 / 2) := by
    rw [← key x hx, ← key y hy, hxy]
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  simp only at h2 h3
  refine Prod.ext ?_ ?_
  · field_simp at h2
    linarith
  · linarith

/-- The projection of the plane onto the strip preserves the distance to the axis `y = 0`. -/
theorem abs_proj_snd (q : ℝ × ℝ) : |(proj q).1.2| = |q.2| := by
  show |(-1 : ℝ) ^ ⌊q.1⌋ * q.2| = |q.2|
  rcases Int.even_or_odd ⌊q.1⌋ with h | h
  · rw [h.neg_one_zpow, one_mul]
  · rw [h.neg_one_zpow, neg_one_mul, abs_neg]

/-- The image of the strip `ℝ × [-1, 1]` of the plane under the band around the core circle is
the closed band `|y| ≤ 1 / 2` of the Möbius strip. -/
theorem coreStrip_image :
    coreStrip '' {x | |x.2| ≤ 1} = {p : MoebiusStrip | |p.1.2| ≤ 1 / 2} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : |x.2| ≤ 1 := hx
    show |(proj (x.1 / (2 * Real.pi), x.2 / 2)).1.2| ≤ 1 / 2
    rw [abs_proj_snd, abs_div, abs_two]
    linarith
  · intro hp
    have hp' : |p.1.2| ≤ 1 / 2 := hp
    have h : (2 * Real.pi) ≠ 0 := by positivity
    refine ⟨(p.1.1 * (2 * Real.pi), p.1.2 * 2), ?_, ?_⟩
    · show |p.1.2 * 2| ≤ 1
      rw [abs_mul, abs_two]
      linarith
    · show proj (p.1.1 * (2 * Real.pi) / (2 * Real.pi), p.1.2 * 2 / 2) = p
      rw [mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ (two_ne_zero' ℝ)]
      exact proj_val p

/-- The core circle has period `2π`. -/
theorem coreLoop_periodic : Function.Periodic coreLoop (2 * Real.pi) := by
  intro s
  show coreStrip (s + 2 * Real.pi, 0) = coreStrip (s, 0)
  rw [coreStrip_add_two_pi, neg_zero]

/-- The core circle passes once through each of its points: two parameters with the same image
differ by a multiple of `2π`. -/
theorem exists_int_of_coreLoop_eq {s t : ℝ} (hst : coreLoop s = coreLoop t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have h : (2 * Real.pi) ≠ 0 := by positivity
  obtain ⟨n, hn⟩ := proj_eq_proj_iff.1
    (show proj (s / (2 * Real.pi), 0 / 2) = proj (t / (2 * Real.pi), 0 / 2) from hst)
  have h1 : t / (2 * Real.pi) = s / (2 * Real.pi) + n := congrArg Prod.fst hn
  refine ⟨-n, ?_⟩
  field_simp at h1
  push_cast
  linarith

/-- The core circle is a smooth curve. -/
theorem contMDiff_coreLoop : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ coreLoop := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => ((s, 0) : ℝ × ℝ)) := by
    refine ContDiff.contMDiff ?_
    fun_prop
  exact isLocalDiffeomorph_coreStrip.contMDiff.comp h

/-- The velocity of the core circle vanishes nowhere. -/
theorem mfderiv_coreLoop_ne_zero (s : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) coreLoop s ≠ 0 := by
  have hd : HasFDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s (0 : ℝ)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s :=
    hd.differentiableAt.mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) coreStrip (s, 0) :=
    (isLocalDiffeomorph_coreStrip (s, 0)).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) coreLoop s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) coreStrip (s, 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s) :=
    mfderiv_comp s h2 h1
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s =
      ContinuousLinearMap.inl ℝ ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact hd.fderiv
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) coreStrip (s, 0)) :=
    ((isLocalDiffeomorph_coreStrip (s, 0)).bijective_mfderiv (by simp)).1
  intro h0
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) coreLoop s (1 : ℝ) = 0 := by
    rw [h0]
    rfl
  rw [h3, h4] at h5
  have h6 : (ContinuousLinearMap.inl ℝ ℝ ℝ) (1 : ℝ) = (0 : ℝ × ℝ) :=
    hinj (h5.trans (map_zero _).symm)
  have h7 := congrArg Prod.fst h6
  simp at h7

/-- The point of the core circle at the parameter `s`, for `0 ≤ s < 2π`. -/
theorem coreLoop_val {s : ℝ} (hs : s ∈ Ico 0 (2 * Real.pi)) :
    (coreLoop s).1 = (s / (2 * Real.pi), 0) := by
  have h : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm : ((s / (2 * Real.pi), (0 : ℝ) / 2) : ℝ × ℝ).1 ∈ Ico ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by
    constructor
    · simpa using div_nonneg hs.1 h.le
    · simpa using (div_lt_one h).2 hs.2
  show (proj (s / (2 * Real.pi), 0 / 2)).1 = _
  rw [proj_eq_of_mem_Ico hm, glide_zero, zero_div]

namespace Thickening

/-- The Möbius band around the core circle in the twisted thickening: the part of the zero
section over the band `coreStrip`. -/
def band (x : ℝ × ℝ) : Thickening := zero (coreStrip x)

/-- The Möbius band in the twisted thickening lies over the band around the core circle. -/
theorem proj_band (x : ℝ × ℝ) : thickeningCore.proj (band x) = coreStrip x := rfl

/-- The image of the strip `ℝ × [-1, 1]` under the Möbius band is the part of the zero section
over the closed band `|y| ≤ 1 / 2` of the strip. -/
theorem band_image :
    band '' {x | |x.2| ≤ 1} = zero '' {p : MoebiusStrip | |p.1.2| ≤ 1 / 2} := by
  rw [← coreStrip_image, Set.image_image]
  rfl

/-- The Möbius band in the twisted thickening is a smooth map of the plane. -/
theorem contMDiff_band : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) ∞ band :=
  contMDiff_zero.comp isLocalDiffeomorph_coreStrip.contMDiff

/-- Going once around reverses the Möbius band. -/
theorem band_add_two_pi (s u : ℝ) : band (s + 2 * Real.pi, u) = band (s, -u) :=
  congrArg zero (coreStrip_add_two_pi s u)

/-- The Möbius band is injective on the part `[0, 2π) × ℝ` of the plane. -/
theorem injOn_band : InjOn band {x | x.1 ∈ Ico 0 (2 * Real.pi)} := fun _ hx _ hy hxy =>
  injOn_coreStrip hx hy (congrArg thickeningCore.proj hxy)

/-- The differential of the Möbius band is injective at every point. -/
theorem injective_mfderiv_band (x : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) band x) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) band x :=
    (contMDiff_band x).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) thickeningCore.proj
      (band x) := (contMDiff_proj (band x)).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) coreStrip x =
      (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) thickeningCore.proj (band x)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) band x) :=
    mfderiv_comp x h2 h1
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) coreStrip x) :=
    ((isLocalDiffeomorph_coreStrip x).bijective_mfderiv (by simp)).1
  intro v w hvw
  refine hinj ?_
  rw [h3]
  exact congrArg
    (mfderiv (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) thickeningCore.proj (band x)) hvw

/-- The zero section of the twisted thickening consists of interior points. -/
theorem isInteriorPoint_zero (p : MoebiusStrip) :
    (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)).IsInteriorPoint (zero p) := by
  have h := ModelWithCorners.interior_prod (I := 𝓘(ℝ, ℝ × ℝ)) (J := 𝓡∂ 1) (M := MoebiusStrip)
    (N := unitInterval)
  have h2 : ((p, ⟨1 / 2, by norm_num, by norm_num⟩) : MoebiusStrip × unitInterval) ∈
      (𝓘(ℝ, ℝ × ℝ).prod (𝓡∂ 1)).interior (MoebiusStrip × unitInterval) := by
    rw [h]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior ⟨by norm_num, by norm_num⟩⟩
  have h3 : thickeningCore.localTrivAt p (zero p) = (p, ⟨1 / 2, by norm_num, by norm_num⟩) := by
    show ((p, twistChange _ _ p ⟨1 / 2, _⟩) : MoebiusStrip × unitInterval) = _
    rw [twistChange_half]
  rw [← h3] at h2
  exact h2

/-- Any two closed curves in the twisted thickening which lie over the core circle of the strip,
parameter by parameter, meet: followed once around the core circle, the difference of their
levels changes sign. -/
theorem exists_eq_of_lifts_coreLoop {a b : ℝ → Thickening} (ha : Continuous a)
    (hb : Continuous b) (hpa : ∀ s, thickeningCore.proj (a s) = coreLoop s)
    (hpb : ∀ s, thickeningCore.proj (b s) = coreLoop s)
    (hperA : ∀ s, a (s + 2 * Real.pi) = a s) (hperB : ∀ s, b (s + 2 * Real.pi) = b s) :
    ∃ s, a s = b s := by
  by_contra hab'
  have hab : ∀ s, a s ≠ b s := fun s h => hab' ⟨s, h⟩
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set d : Bool → ℝ → ℝ := fun i s =>
    ((thickeningCore.localTriv i (a s)).2 : ℝ) - ((thickeningCore.localTriv i (b s)).2 : ℝ)
    with hd
  have hsrc : ∀ (f : ℝ → Thickening), (∀ s, thickeningCore.proj (f s) = coreLoop s) → ∀ i s,
      coreLoop s ∈ thickeningCore.baseSet i → f s ∈ (thickeningCore.localTriv i).source :=
    fun f hf i s h => by
      rw [(thickeningCore.localTriv i).mem_source, hf s]
      exact h
  have hdc : ∀ i (S : Set ℝ), (∀ s ∈ S, coreLoop s ∈ thickeningCore.baseSet i) →
      ContinuousOn (d i) S := by
    intro i S hS
    have h : ∀ f : ℝ → Thickening, Continuous f →
        (∀ s, thickeningCore.proj (f s) = coreLoop s) →
        ContinuousOn (fun s => thickeningCore.localTriv i (f s)) S := fun f hf hpf =>
      (thickeningCore.localTriv i).continuousOn.comp hf.continuousOn
        fun s hs => hsrc f hpf i _ (hS s hs)
    exact ((continuous_subtype_val.comp continuous_snd).comp_continuousOn (h a ha hpa)).sub
      ((continuous_subtype_val.comp continuous_snd).comp_continuousOn (h b hb hpb))
  have hd0 : ∀ i s, coreLoop s ∈ thickeningCore.baseSet i → d i s ≠ 0 := by
    intro i s hs h
    have h2 : thickeningCore.localTriv i (a s) = thickeningCore.localTriv i (b s) := by
      refine Prod.ext ?_ (Subtype.ext (sub_eq_zero.1 h))
      rw [(thickeningCore.localTriv i).coe_fst (hsrc a hpa i _ hs),
        (thickeningCore.localTriv i).coe_fst (hsrc b hpb i _ hs)]
      exact (hpa _).trans (hpb _).symm
    exact hab _ ((thickeningCore.localTriv i).injOn (hsrc a hpa i _ hs) (hsrc b hpb i _ hs) h2)
  -- the two base sets along the core circle
  have hb0 : ∀ s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2),
      coreLoop s ∈ thickeningCore.baseSet false := by
    intro s hs
    refine (proj_fst_ne_half_iff (s / (2 * Real.pi), 0 / 2)).2 ⟨0, ?_, ?_⟩
    · show ((0 : ℤ) : ℝ) - 1 / 2 < s / (2 * Real.pi)
      rw [lt_div_iff₀ h2pi]
      push_cast
      nlinarith [hs.1]
    · show s / (2 * Real.pi) < ((0 : ℤ) : ℝ) + 1 / 2
      rw [div_lt_iff₀ h2pi]
      push_cast
      nlinarith [hs.2]
  have hb1 : ∀ s ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      coreLoop s ∈ thickeningCore.baseSet true := by
    intro s hs
    refine (proj_fst_pos_iff (s / (2 * Real.pi), 0 / 2)).2 ⟨0, ?_, ?_⟩
    · show ((0 : ℤ) : ℝ) < s / (2 * Real.pi)
      rw [lt_div_iff₀ h2pi]
      push_cast
      nlinarith [hs.1]
    · show s / (2 * Real.pi) < ((0 : ℤ) : ℝ) + 1
      rw [div_lt_iff₀ h2pi]
      push_cast
      nlinarith [hs.2]
  have hchange : ∀ f : ℝ → Thickening, (∀ s, thickeningCore.proj (f s) = coreLoop s) → ∀ s,
      coreLoop s ∈ thickeningCore.baseSet false → coreLoop s ∈ thickeningCore.baseSet true →
      (thickeningCore.localTriv true (f s)).2 =
        twistChange false true (coreLoop s) (thickeningCore.localTriv false (f s)).2 := by
    intro f hf s h0 h1
    have hp : (f s).proj = coreLoop s := hf _
    have h := thickeningCore.localTriv_snd_eq false true (x := f s) (hp.symm ▸ h0) (hp.symm ▸ h1)
    rw [hp] at h
    exact h
  have hm1 : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, le_refl _⟩
  have hm2 : Real.pi / 2 ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := ⟨le_refl _, by linarith⟩
  have hm3 : 3 * Real.pi / 2 ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := ⟨by linarith, le_refl _⟩
  have hm4 : -(Real.pi / 2) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨le_refl _, by linarith⟩
  have hper : ∀ f : ℝ → Thickening, (∀ s, f (s + 2 * Real.pi) = f s) →
      f (3 * Real.pi / 2) = f (-(Real.pi / 2)) := by
    intro f hf
    rw [← hf (-(Real.pi / 2))]
    congr 1
    ring
  have hm5 : coreLoop (3 * Real.pi / 2) ∈ thickeningCore.baseSet false := by
    have h := hpa (3 * Real.pi / 2)
    rw [hper a hperA, hpa] at h
    rw [← h]
    exact hb0 _ hm4
  have hup : d true (Real.pi / 2) = d false (Real.pi / 2) := by
    have hlt : (coreLoop (Real.pi / 2)).1.1 < 1 / 2 := by
      rw [coreLoop_val ⟨by linarith, by linarith⟩]
      show Real.pi / 2 / (2 * Real.pi) < 1 / 2
      rw [div_lt_iff₀ h2pi]
      linarith
    simp only [hd]
    rw [hchange a hpa _ (hb0 _ hm1) (hb1 _ hm2), hchange b hpb _ (hb0 _ hm1) (hb1 _ hm2)]
    rw [twistChange, if_pos (Or.inr hlt), twistChange, if_pos (Or.inr hlt)]
  have hdown : d true (3 * Real.pi / 2) = -d false (-(Real.pi / 2)) := by
    have hgt : ¬ (coreLoop (3 * Real.pi / 2)).1.1 < 1 / 2 := by
      rw [coreLoop_val ⟨by linarith, by linarith⟩, not_lt]
      show 1 / 2 ≤ 3 * Real.pi / 2 / (2 * Real.pi)
      rw [le_div_iff₀ h2pi]
      linarith
    simp only [hd]
    rw [hchange a hpa _ hm5 (hb1 _ hm3), hchange b hpb _ hm5 (hb1 _ hm3)]
    rw [twistChange, if_neg (not_or.2 ⟨by simp, hgt⟩), twistChange,
      if_neg (not_or.2 ⟨by simp, hgt⟩), unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
      hper a hperA, hper b hperB]
    ring
  have h1 : 0 < d false (-(Real.pi / 2)) * d false (Real.pi / 2) :=
    ContinuousOn.mul_pos_of_forall_ne_zero (by linarith) (hdc false _ hb0)
      fun s hs => hd0 false s (hb0 s hs)
  have h2 : 0 < d true (Real.pi / 2) * d true (3 * Real.pi / 2) :=
    ContinuousOn.mul_pos_of_forall_ne_zero (by linarith) (hdc true _ hb1)
      fun s hs => hd0 true s (hb1 s hs)
  rw [hup, hdown] at h2
  nlinarith

/-- The twisted thickening is twisted: no trivialisation of it, not even a merely continuous
one, is defined over the whole strip.  Over the core circle its two boundary sections would not
meet. -/
theorem not_exists_trivialization_univ :
    ¬ ∃ e : Trivialization unitInterval thickeningCore.proj, e.baseSet = univ := by
  rintro ⟨e, he⟩
  have htarget : e.target = univ := by rw [e.target_eq, he, univ_prod_univ]
  have hmem : ∀ q : MoebiusStrip × unitInterval, q ∈ e.target := fun q => htarget ▸ mem_univ q
  have hsymm : Continuous e.toOpenPartialHomeomorph.symm := by
    have h := e.toOpenPartialHomeomorph.continuousOn_symm
    rw [show e.toOpenPartialHomeomorph.target = univ from htarget] at h
    exact continuousOn_univ.1 h
  have hc : Continuous coreLoop := contMDiff_coreLoop.continuous
  obtain ⟨s, hs⟩ := exists_eq_of_lifts_coreLoop
    (a := fun s => e.toOpenPartialHomeomorph.symm (coreLoop s, 0))
    (b := fun s => e.toOpenPartialHomeomorph.symm (coreLoop s, 1))
    (hsymm.comp (hc.prodMk continuous_const)) (hsymm.comp (hc.prodMk continuous_const))
    (fun s => e.proj_symm_apply (hmem _)) (fun s => e.proj_symm_apply (hmem _))
    (fun s => by simp only [coreLoop_periodic s]) (fun s => by simp only [coreLoop_periodic s])
  have h4 := congrArg e hs
  simp only [e.apply_symm_apply (hmem _)] at h4
  exact zero_ne_one (α := unitInterval) (congrArg Prod.snd h4)

end Thickening

end MoebiusStrip

end Manifold
