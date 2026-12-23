/-
Charts at the corners' images in a union of polygons.
-/
import Canon.Lemmas.NormalSurfaces.Surface.TurnDisc
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Charts at vertices

When the ends at every vertex of a union of polygons are joined by corners and inner sides, the
sectors at a vertex follow each other in one cycle, or in one chain between two free sides.  The
union of these sectors is the image of a disc, and of a half disc in the second case: so a vertex
has a chart or is a boundary point.

## Main definitions

* `NormalSurfaces.sectorTurn`: the sectors at a vertex, turned through one after the other.

## Main result

* `NormalSurfaces.exists_vertexChart_or_mem_boundary`.
-/

open Set Metric Topology Surface Complex
open scoped Real ComplexConjugate

namespace NormalSurfaces

section Orbit

variable {α : Type*} (a b : Equiv.Perm α) (x₀ : α)

/-- The orbit of a point under two involutions applied in turn. -/
def dihedralSeq (m : ℤ) : α :=
  ((b * a) ^ m) x₀

/-- The next term. -/
theorem dihedralSeq_succ (m : ℤ) : dihedralSeq a b x₀ (m + 1) = b (a (dihedralSeq a b x₀ m)) := by
  rw [dihedralSeq, add_comm, zpow_one_add, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, dihedralSeq]

/-- Equal terms. -/
theorem dihedralSeq_eq_iff (m l : ℤ) :
    dihedralSeq a b x₀ m = dihedralSeq a b x₀ l ↔
      (MulAction.period (b * a) x₀ : ℤ) ∣ m - l := by
  rw [← MulAction.zpow_smul_eq_iff_period_dvd, Equiv.Perm.smul_def, dihedralSeq, dihedralSeq]
  constructor <;> intro h
  · rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← zpow_add,
      neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  · calc ((b * a) ^ m) x₀ = ((b * a) ^ l) (((b * a) ^ (m - l)) x₀) := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add, add_sub_cancel]
      _ = ((b * a) ^ l) x₀ := by rw [h]

variable {a b} (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)

include ha hb in
/-- The first involution runs the orbit backwards. -/
theorem apply_dihedralSeq (m : ℤ) :
    a (dihedralSeq a b x₀ m) = dihedralSeq a b (a x₀) (-m) := by
  have hconj : a * (b * a) * a⁻¹ = (b * a)⁻¹ := by
    rw [mul_inv_rev, mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
      show a⁻¹ = a from Equiv.ext fun x => a.injective (by simp [ha]),
      show b⁻¹ = b from Equiv.ext fun x => b.injective (by simp [hb])]
  have h : a * (b * a) ^ m = (b * a) ^ (-m) * a := by
    have h' := conj_zpow (i := m) (a := a) (b := b * a)
    rw [hconj, inv_zpow'] at h'
    rw [h', mul_assoc, inv_mul_cancel, mul_one]
  rw [dihedralSeq, dihedralSeq, ← Equiv.Perm.mul_apply, h, Equiv.Perm.mul_apply]

include ha hb in
/-- A joined set is run through by the orbit and its image. -/
theorem exists_dihedralSeq_eq
    (hjoin : ∀ y, Relation.ReflTransGen (fun c d => d = a c ∨ d = b c) x₀ y) (y : α) :
    ∃ m, y = dihedralSeq a b x₀ m ∨ y = a (dihedralSeq a b x₀ m) := by
  induction hjoin y with
  | refl => exact ⟨0, Or.inl (by simp [dihedralSeq])⟩
  | @tail c d _ hcd ih =>
    obtain ⟨m, rfl | rfl⟩ := ih <;> rcases hcd with rfl | rfl
    · exact ⟨m, Or.inr rfl⟩
    · refine ⟨m - 1, Or.inr ?_⟩
      have h := dihedralSeq_succ a b x₀ (m - 1)
      rw [sub_add_cancel] at h
      rw [h, hb]
    · exact ⟨m, Or.inl (ha _)⟩
    · exact ⟨m + 1, Or.inl (dihedralSeq_succ a b x₀ m).symm⟩

include ha hb in
/-- If the second involution fixes the first point, the orbit is symmetric. -/
theorem apply_dihedralSeq_of_fixed (h0 : b x₀ = x₀) (m : ℤ) :
    a (dihedralSeq a b x₀ m) = dihedralSeq a b x₀ (-m - 1) := by
  rw [apply_dihedralSeq x₀ ha hb, dihedralSeq, dihedralSeq,
    sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply]
  congr 1
  rw [zpow_neg_one, Equiv.Perm.inv_def, eq_comm, Equiv.symm_apply_eq, Equiv.Perm.mul_apply, ha, h0]

include ha hb in
/-- Without fixed points the orbit does not meet its image. -/
theorem apply_dihedralSeq_ne (ha0 : ∀ x, a x ≠ x) (hb0 : ∀ x, b x ≠ x) (m l : ℤ) :
    a (dihedralSeq a b x₀ m) ≠ dihedralSeq a b x₀ l := by
  intro h
  have h0 : a x₀ = dihedralSeq a b x₀ (m + l) := by
    rw [apply_dihedralSeq x₀ ha hb] at h
    have h' := congrArg ((b * a) ^ m) h
    rwa [dihedralSeq, dihedralSeq, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero,
      Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← zpow_add] at h'
  rcases Int.even_or_odd' (m + l) with ⟨j, hj | hj⟩
  · refine ha0 (dihedralSeq a b x₀ j) ?_
    rw [apply_dihedralSeq x₀ ha hb, h0, hj, dihedralSeq, dihedralSeq, dihedralSeq,
      ← Equiv.Perm.mul_apply, ← zpow_add, two_mul, neg_add_cancel_left]
  · refine hb0 (dihedralSeq a b x₀ (j + 1)) ?_
    calc b (dihedralSeq a b x₀ (j + 1)) = a (dihedralSeq a b x₀ j) := by rw [dihedralSeq_succ, hb]
      _ = dihedralSeq a b (dihedralSeq a b x₀ (2 * j + 1)) (-j) := by
          rw [apply_dihedralSeq x₀ ha hb, h0, hj]
      _ = dihedralSeq a b x₀ (j + 1) := by
          rw [dihedralSeq, dihedralSeq, dihedralSeq, ← Equiv.Perm.mul_apply, ← zpow_add]
          congr 2
          ring

end Orbit

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] {P : PolygonPresentation X ι}
  {κ : Set ι}

/-- A radius below which the caps at different corners are disjoint. -/
theorem exists_capRadius (P : PolygonPresentation X ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (∀ e : P.Side × Bool, |endSpeed P e| * ρ < π / 2) ∧
      ∀ e e' : P.Side × Bool, e'.1.1 = e.1.1 → endCentre P e' ≠ endCentre P e →
        |endSpeed P e| * ρ + |endSpeed P e'| * ρ < ‖endCentre P e - endCentre P e'‖ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ e : P.Side × Bool, |endSpeed P e| * ρ < π / 2 :=
    Filter.eventually_all.2 fun e => nhdsWithin_le_nhds <|
      (continuous_const.mul continuous_id).tendsto' 0 0 (by simp) |>.eventually
        (Iio_mem_nhds (by positivity))
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ e e' : P.Side × Bool, e'.1.1 = e.1.1 →
      endCentre P e' ≠ endCentre P e →
        |endSpeed P e| * ρ + |endSpeed P e'| * ρ < ‖endCentre P e - endCentre P e'‖ := by
    refine Filter.eventually_all.2 fun e => Filter.eventually_all.2 fun e' => ?_
    by_cases hne : endCentre P e' ≠ endCentre P e
    · have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
          |endSpeed P e| * ρ + |endSpeed P e'| * ρ < ‖endCentre P e - endCentre P e'‖ :=
        nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) <|
        ((continuous_const.mul continuous_id).add (continuous_const.mul continuous_id)).tendsto'
          (f := fun ρ : ℝ => |endSpeed P e| * ρ + |endSpeed P e'| * ρ) 0 0 (by simp) |>.eventually
          (Iio_mem_nhds (norm_sub_pos_iff.2 hne.symm))
      exact this.mono fun ρ hρ _ _ => hρ
    · exact Filter.Eventually.of_forall fun _ _ h => absurd h hne
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3⟩ :=
    (eventually_mem_nhdsWithin.and (h1.and (h2.and h3))).exists
  exact ⟨ρ, hρ, hρ1, hρ2, hρ3⟩

omit [Fintype ι] in
/-- The image of a point of a sector, except the vertex, has the same preimages as on its chord. -/
theorem exists_end_of_map_eq {e : P.Side × Bool} {r θ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hr' : |endSpeed P e| * r < π / 2) (hθ : θ ∈ Ico (0 : ℝ) 1) {i : ι} (hi : i ∈ κ) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : P.map i w = P.map e.1.1 (capPoint P e r θ)) :
    ∃ ε, (ε = e ∨ (θ = 0 ∧ ε = glueEnd P κ e)) ∧ ε.1.1 = i ∧ w = capPoint P ε r θ := by
  rcases hθ.1.eq_or_lt with rfl | hθ0
  · rw [capPoint_zero] at h
    rcases P.side_inj e.1 _ (turnParam_mem_Ioo.2 hr) i w hw h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e, Or.inl rfl, h1.symm, by rw [capPoint_zero, h2]⟩
    · have hg : glueEnd P κ e = (P.partner e.1, xor e.2 (P.flipped e.1)) :=
        glueEnd_of_mem (h1 ▸ hi)
      refine ⟨glueEnd P κ e, Or.inr ⟨rfl, rfl⟩, by rw [hg, h1], ?_⟩
      rw [hg, capPoint_zero, h2, turnParam_turnParam, Bool.xor_comm]
  · have hb := capPoint_mem_ball e ⟨hθ0, hθ.2⟩
      (mul_pos (abs_pos.2 (endSpeed_ne_zero e)) hr.1) hr'
    obtain ⟨h1, h2⟩ := P.interior_inj _ _ hb i w hw h
    exact ⟨e, Or.inl rfl, h1.symm, h2⟩

/-- Chords of small caps of one polygon meet only at one corner and at one time. -/
theorem eq_end_of_capPoint_eq {ρ : ℝ}
    (hρ : ∀ e : P.Side × Bool, |endSpeed P e| * ρ < π / 2)
    (hsep : ∀ e e' : P.Side × Bool, e'.1.1 = e.1.1 → endCentre P e' ≠ endCentre P e →
      |endSpeed P e| * ρ + |endSpeed P e'| * ρ < ‖endCentre P e - endCentre P e'‖)
    {e e' : P.Side × Bool} (hi : e'.1.1 = e.1.1) {r r' θ θ' : ℝ} (hr : r ∈ Icc 0 ρ)
    (hr' : r' ∈ Icc 0 ρ) (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1)
    (h : capPoint P e' r' θ' = capPoint P e r θ) :
    r' = r ∧ ((e' = e ∧ (0 < r → θ' = θ)) ∨ (e' = cornerSwap P e ∧ (0 < r → θ' = 1 - θ))) := by
  have hle : ∀ {e : P.Side × Bool} {r : ℝ}, r ∈ Icc 0 ρ → |endSpeed P e| * r ≤ |endSpeed P e| * ρ :=
    fun hr => mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
  have hc : endCentre P e' = endCentre P e := by
    by_contra hne
    have h1 := norm_capPoint_sub_le e hr.1 hθ
    have h2 := norm_capPoint_sub_le e' hr'.1 hθ'
    rw [h] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (endCentre P e) (capPoint P e r θ) (endCentre P e')
    rw [norm_sub_rev (endCentre P e) (capPoint P e r θ)] at h3
    linarith [hsep e e' hi hne, hle (e := e) hr, hle (e := e') hr']
  have hb : ∀ {r : ℝ}, r ∈ Icc 0 ρ → |endSpeed P e| * r ≤ π / 2 := fun hr =>
    (hle hr).trans (hρ e).le
  rcases eq_or_eq_cornerSwap hi hc with rfl | rfl
  · obtain ⟨h1, h2⟩ := capPoint_inj e' hr'.1 hr.1 (hb hr') (hb hr) h
    exact ⟨h1, Or.inl ⟨rfl, fun h0 => h2 (h1 ▸ h0)⟩⟩
  · rw [capPoint_cornerSwap] at h
    obtain ⟨h1, h2⟩ := capPoint_inj e hr'.1 hr.1 (hb hr') (hb hr) h
    exact ⟨h1, Or.inr ⟨rfl, fun h0 => by linarith [h2 (h1 ▸ h0)]⟩⟩

section Sectors

variable {p : X}

variable (P κ p) in
/-- The ends in `κ` at a point. -/
abbrev EndsAt : Type :=
  {e : P.Side × Bool // e.1.1 ∈ κ ∧ endPoint P e 0 = p}

/-- Turning across a corner. -/
noncomputable def endCornerPerm : Equiv.Perm (EndsAt P κ p) :=
  Function.Involutive.toPerm
    (fun e => ⟨cornerSwap P e.1, by rw [fst_cornerSwap]; exact e.2.1,
      by rw [endPoint_cornerSwap]; exact e.2.2⟩)
    fun e => Subtype.ext (cornerSwap_cornerSwap e.1)

/-- Turning across a side. -/
noncomputable def endSidePerm : Equiv.Perm (EndsAt P κ p) :=
  Function.Involutive.toPerm
    (fun e => ⟨glueEnd P κ e.1, fst_glueEnd_mem e.2.1,
      by rw [endPoint_glueEnd κ e.1 (left_mem_Icc.2 zero_le_one)]; exact e.2.2⟩)
    fun e => Subtype.ext (glueEnd_glueEnd e.2.1)

/-- Turning across a corner twice. -/
theorem endCornerPerm_endCornerPerm (x : EndsAt P κ p) : endCornerPerm (endCornerPerm x) = x :=
  Subtype.ext (cornerSwap_cornerSwap x.1)

omit [Fintype ι] in
/-- Turning across a side twice. -/
theorem endSidePerm_endSidePerm (x : EndsAt P κ p) : endSidePerm (endSidePerm x) = x :=
  Subtype.ext (glueEnd_glueEnd x.2.1)

/-- The ends at a point are joined by the two turnings. -/
theorem reflTransGen_turn (hJ : JoinedCorners P κ) (x y : EndsAt P κ p) :
    Relation.ReflTransGen (fun c d => d = endCornerPerm c ∨ d = endSidePerm c) x y := by
  suffices H : ∀ e, Relation.ReflTransGen
      (fun c d => d = cornerSwap P c ∨ d = glueEnd P κ c) x.1 e →
      ∃ z : EndsAt P κ p, z.1 = e ∧
        Relation.ReflTransGen (fun c d => d = endCornerPerm c ∨ d = endSidePerm c) x z by
    obtain ⟨z, hz, h⟩ := H y.1 (hJ x.1 y.1 x.2.1 y.2.1 (x.2.2.trans y.2.2.symm))
    rwa [← Subtype.ext hz]
  intro e he
  induction he with
  | refl => exact ⟨x, rfl, .refl⟩
  | tail _ hcd ih =>
    obtain ⟨z, rfl, hz⟩ := ih
    rcases hcd with rfl | rfl
    · exact ⟨endCornerPerm z, rfl, hz.tail (Or.inl rfl)⟩
    · exact ⟨endSidePerm z, rfl, hz.tail (Or.inr rfl)⟩

/-- The point at a time and a fraction in the sector at an end. -/
noncomputable def sector (x : EndsAt P κ p) (r θ : ℝ) : carrier P κ :=
  carrierPolygon P κ ⟨x.1.1.1, x.2.1⟩ (capPoint P x.1 r θ)

omit [Fintype ι] in
/-- The point in the ambient space. -/
theorem coe_sector (x : EndsAt P κ p) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (sector x r θ : X) = P.map x.1.1.1 (capPoint P x.1 r θ) :=
  coe_carrierPolygon _ (capPoint_mem_closedBall _ _ hθ)

omit [Fintype ι] in
/-- Across a side the sectors meet in their first chords. -/
theorem sector_endSidePerm (x : EndsAt P κ p) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    sector (endSidePerm x) r 0 = sector x r 0 := Subtype.ext <| by
  rw [coe_sector _ _ (left_mem_Icc.2 zero_le_one), coe_sector _ _ (left_mem_Icc.2 zero_le_one),
    map_capPoint_zero, map_capPoint_zero]
  exact endPoint_glueEnd κ x.1 hr

/-- Across a corner the sector is run backwards. -/
theorem sector_endCornerPerm (x : EndsAt P κ p) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    sector (endCornerPerm x) r θ = sector x r (1 - θ) := Subtype.ext <| by
  rw [coe_sector _ _ hθ, coe_sector _ _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩]
  change P.map (cornerSwap P x.1).1.1 (capPoint P (cornerSwap P x.1) r θ) = _
  rw [fst_cornerSwap, capPoint_cornerSwap]

omit [Fintype ι] in
/-- At time zero a sector is at the point. -/
theorem coe_sector_zero (x : EndsAt P κ p) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (sector x 0 θ : X) = p := by
  rw [coe_sector _ _ hθ, capPoint_time_zero, ← endPoint_zero]
  exact x.2.2

/-- The sectors from an end, turned through one after the other. -/
noncomputable def sectorTurn (x₀ : EndsAt P κ p) (r φ : ℝ) : carrier P κ :=
  sector (dihedralSeq endCornerPerm endSidePerm x₀ ⌊φ⌋) r (Int.fract φ)

variable (x₀ : EndsAt P κ p) {k : ℕ} {ρ : ℝ}

/-- The turning in the sector with a given number. -/
theorem sectorTurn_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (m : ℤ) {φ : ℝ}
    (hφ : φ ∈ Icc (m : ℝ) (m + 1)) :
    sectorTurn x₀ r φ = sector (dihedralSeq endCornerPerm endSidePerm x₀ m) r (φ - m) := by
  rcases hφ.2.eq_or_lt with rfl | h
  · have h1 : ⌊(m : ℝ) + 1⌋ = m + 1 := by simp
    simp only [sectorTurn, Int.fract, h1]
    push_cast
    simp only [sub_self, add_sub_cancel_left]
    rw [dihedralSeq_succ, sector_endSidePerm _ hr,
      sector_endCornerPerm _ r (left_mem_Icc.2 zero_le_one), sub_zero]
  · have h1 : ⌊φ⌋ = m := Int.floor_eq_iff.2 ⟨hφ.1, h⟩
    simp only [sectorTurn, Int.fract, h1]

/-- The turning has the period of the orbit. -/
theorem sectorTurn_add (hk : ∀ m l, dihedralSeq endCornerPerm endSidePerm x₀ m =
    dihedralSeq endCornerPerm endSidePerm x₀ l ↔ (k : ℤ) ∣ m - l) (r φ : ℝ) (m : ℤ) :
    sectorTurn x₀ r (φ + m * k) = sectorTurn x₀ r φ := by
  have h1 : φ + (m : ℝ) * k = φ + ((m * k : ℤ) : ℝ) := by push_cast; rfl
  simp only [sectorTurn]
  rw [h1, Int.floor_add_intCast, Int.fract_add_intCast,
    (hk _ _).2 (show (k : ℤ) ∣ ⌊φ⌋ + m * k - ⌊φ⌋ from ⟨m, by ring⟩)]

/-- The turning is continuous. -/
theorem continuousOn_sectorTurn [T2Space X] (hρ1 : ρ ≤ 1) (n : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => sectorTurn x₀ q.1 q.2) (Icc 0 ρ ×ˢ Icc (0 : ℝ) n) := by
  induction n with
  | zero =>
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ =>
      sector (dihedralSeq endCornerPerm endSidePerm x₀ 0) p.1 0) ?_ fun p hp => ?_
    · exact (continuousOn_carrierPolygon _).comp
        ((continuous_capPoint _).comp (continuous_fst.prodMk continuous_const)).continuousOn
        fun p _ => capPoint_mem_closedBall _ _ (left_mem_Icc.2 zero_le_one)
    · have h := le_antisymm (by simpa using hp.2.2) hp.2.1
      simp [sectorTurn, h]
  | succ n ih =>
    rw [Nat.cast_succ,
      ← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one),
      prod_union]
    refine ih.union_of_isClosed ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    refine ContinuousOn.congr (f := fun p : ℝ × ℝ =>
      sector (dihedralSeq endCornerPerm endSidePerm x₀ n) p.1 (p.2 - n)) ?_ fun p hp => ?_
    · exact (continuousOn_carrierPolygon _).comp
        ((continuous_capPoint _).comp (continuous_fst.prodMk
          (continuous_snd.sub continuous_const))).continuousOn fun p hp =>
            capPoint_mem_closedBall _ _ ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    · exact sectorTurn_eq x₀ ⟨hp.1.1, hp.1.2.trans hρ1⟩ n (by exact_mod_cast hp.2)

/-- From a free end the turning is symmetric. -/
theorem sectorTurn_neg (hb0 : endSidePerm x₀ = x₀) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (φ : ℝ) :
    sectorTurn x₀ r (-φ) = sectorTurn x₀ r φ := by
  have h1 : -φ ∈ Icc ((-⌊φ⌋ - 1 : ℤ) : ℝ) ((-⌊φ⌋ - 1 : ℤ) + 1) := by
    push_cast
    constructor <;> linarith [Int.floor_le φ, Int.lt_floor_add_one φ]
  rw [sectorTurn_eq x₀ hr _ h1, ← apply_dihedralSeq_of_fixed x₀ endCornerPerm_endCornerPerm
    endSidePerm_endSidePerm hb0]
  have h2 : Int.fract φ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg φ, (Int.fract_lt_one φ).le⟩
  rw [← Int.self_sub_floor] at h2
  rw [sector_endCornerPerm _ _ ⟨by push_cast; linarith [h2.2], by push_cast; linarith [h2.1]⟩]
  simp only [sectorTurn, Int.fract]
  push_cast
  ring_nf

/-- A preimage of a point of a sector is a point of the same chord. -/
theorem exists_end_of_sectorTurn_eq (hρ1 : ρ < 1)
    (hρs : ∀ e : P.Side × Bool, |endSpeed P e| * ρ < π / 2) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) ρ)
    (φ : ℝ) {i : κ} {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1)
    (h : carrierPolygon P κ i w = sectorTurn x₀ r φ) :
    ∃ ε : EndsAt P κ p, (ε = dihedralSeq endCornerPerm endSidePerm x₀ ⌊φ⌋ ∨
        (Int.fract φ = 0 ∧ ε = endSidePerm (dihedralSeq endCornerPerm endSidePerm x₀ ⌊φ⌋))) ∧
      ε.1.1.1 = i.1 ∧ w = capPoint P ε.1 r (Int.fract φ) := by
  have h' := congrArg Subtype.val h
  rw [coe_carrierPolygon _ hw, sectorTurn,
    coe_sector _ _ ⟨Int.fract_nonneg φ, (Int.fract_lt_one φ).le⟩] at h'
  obtain ⟨ε, hε, hεi, hεw⟩ := exists_end_of_map_eq ⟨hr.1, hr.2.trans_lt hρ1⟩
    ((mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)).trans_lt (hρs _))
    ⟨Int.fract_nonneg φ, Int.fract_lt_one φ⟩ i.2 hw h'
  rcases hε with rfl | ⟨h0, rfl⟩
  · exact ⟨_, Or.inl rfl, hεi, hεw⟩
  · exact ⟨endSidePerm _, Or.inr ⟨h0, rfl⟩, hεi, hεw⟩

/-- **Equal points of small sectors** are at one time, in equal or, from a free end, opposite
turnings. -/
theorem sectorTurn_inj (hk : ∀ m l, dihedralSeq endCornerPerm endSidePerm x₀ m =
      dihedralSeq endCornerPerm endSidePerm x₀ l ↔ (k : ℤ) ∣ m - l)
    (hx₀ : (∃ x : EndsAt P κ p, endSidePerm x = x) → endSidePerm x₀ = x₀) (hρ1 : ρ < 1)
    (hρs : ∀ e : P.Side × Bool, |endSpeed P e| * ρ < π / 2)
    (hsep : ∀ e e' : P.Side × Bool, e'.1.1 = e.1.1 → endCentre P e' ≠ endCentre P e →
      |endSpeed P e| * ρ + |endSpeed P e'| * ρ < ‖endCentre P e - endCentre P e'‖)
    {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) ρ) {r' : ℝ} (hr' : r' ∈ Icc (0 : ℝ) ρ) (φ φ' : ℝ)
    (h : sectorTurn x₀ r' φ' = sectorTurn x₀ r φ) :
    r' = r ∧ ∃ m : ℤ, φ' = φ + m * k ∨ (endSidePerm x₀ = x₀ ∧ φ' = -φ + m * k) := by
  have hfr : ∀ φ : ℝ, Int.fract φ ∈ Icc (0 : ℝ) 1 := fun φ =>
    ⟨Int.fract_nonneg φ, (Int.fract_lt_one φ).le⟩
  have ha0 : ∀ x : EndsAt P κ p, endCornerPerm x ≠ x := fun x h =>
    cornerSwap_ne x.1 (congrArg Subtype.val h)
  have haI := endCornerPerm_endCornerPerm (P := P) (κ := κ) (p := p)
  have hbI := endSidePerm_endSidePerm (P := P) (κ := κ) (p := p)
  set a : Equiv.Perm (EndsAt P κ p) := endCornerPerm
  set b : Equiv.Perm (EndsAt P κ p) := endSidePerm
  set e : ℤ → EndsAt P κ p := dihedralSeq a b x₀
  obtain ⟨ε, hε, hεi, hεw⟩ := exists_end_of_sectorTurn_eq x₀ hρ1 hρs hr φ
    (i := ⟨(e ⌊φ'⌋).1.1.1, (e ⌊φ'⌋).2.1⟩)
    (w := capPoint P (e ⌊φ'⌋).1 r' (Int.fract φ')) (capPoint_mem_closedBall _ _ (hfr φ')) h
  obtain ⟨rfl, hcase⟩ := eq_end_of_capPoint_eq hρs hsep (e := ε.1) (e' := (e ⌊φ'⌋).1) hεi.symm
    ⟨hr.1.le, hr.2⟩ hr' (hfr φ) (hfr φ') hεw
  refine ⟨rfl, ?_⟩
  have hφ := Int.floor_add_fract φ
  have hφ' := Int.floor_add_fract φ'
  have hpath : ∀ m l : ℤ, a (e m) = e l → b x₀ = x₀ := fun m l h =>
    hx₀ (by_contra fun hno => apply_dihedralSeq_ne x₀ haI hbI ha0
      (fun x hx => hno ⟨x, hx⟩) m l h)
  have hsub : b (e ⌊φ⌋) = a (e (⌊φ⌋ - 1)) := by
    have h1 := dihedralSeq_succ a b x₀ (⌊φ⌋ - 1)
    rw [sub_add_cancel] at h1
    rw [show e ⌊φ⌋ = b (a (e (⌊φ⌋ - 1))) from h1, hbI]
  rcases hε with rfl | ⟨h0, rfl⟩
  · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨m, hm⟩ := (hk _ _).1 (Subtype.ext h1)
      refine ⟨m, Or.inl ?_⟩
      have hm' : ((⌊φ'⌋ : ℤ) : ℝ) - ⌊φ⌋ = m * k := by rw [mul_comm]; exact_mod_cast hm
      linarith [h2 hr.1]
    · have h1' : a (e ⌊φ⌋) = e ⌊φ'⌋ := Subtype.ext h1.symm
      have hb0 := hpath _ _ h1'
      obtain ⟨m, hm⟩ := (hk _ _).1
        (h1'.symm.trans (apply_dihedralSeq_of_fixed x₀ haI hbI hb0 _))
      refine ⟨m, Or.inr ⟨hb0, ?_⟩⟩
      have hm' : ((⌊φ'⌋ : ℤ) : ℝ) - (-⌊φ⌋ - 1) = m * k := by rw [mul_comm]; exact_mod_cast hm
      linarith [h2 hr.1]
  · rcases hcase with ⟨h1, h2⟩ | ⟨-, h2⟩
    · have h1' : a (e (⌊φ⌋ - 1)) = e ⌊φ'⌋ := hsub.symm.trans (Subtype.ext h1.symm)
      have hb0 := hpath _ _ h1'
      obtain ⟨m, hm⟩ := (hk _ _).1
        (h1'.symm.trans (apply_dihedralSeq_of_fixed x₀ haI hbI hb0 _))
      refine ⟨m, Or.inr ⟨hb0, ?_⟩⟩
      have hm' : ((⌊φ'⌋ : ℤ) : ℝ) - (-⌊φ⌋) = m * k := by
        rw [mul_comm]
        have hm2 : ⌊φ'⌋ - -⌊φ⌋ = (k : ℤ) * m := by rw [← hm]; ring
        exact_mod_cast hm2
      linarith [h2 hr.1]
    · exact absurd (h2 hr.1) (by rw [h0, sub_zero]; exact (Int.fract_lt_one φ').ne)

variable [T2Space X]

/-- **The small sectors are a neighbourhood** of the point. -/
theorem isOpen_image_sectorTurn (hJ : JoinedCorners P κ)
    (hk : ∀ m l, dihedralSeq endCornerPerm endSidePerm x₀ m =
      dihedralSeq endCornerPerm endSidePerm x₀ l ↔ (k : ℤ) ∣ m - l) (hk0 : 0 < k) (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (hρs : ∀ e : P.Side × Bool, |endSpeed P e| * ρ < π / 2) :
    IsOpen (turnDisc k (sectorTurn x₀) '' ball 0 ρ) := by
  have hfr : ∀ φ : ℝ, Int.fract φ ∈ Icc (0 : ℝ) 1 := fun φ =>
    ⟨Int.fract_nonneg φ, (Int.fract_lt_one φ).le⟩
  refine isOpen_of_preimages fun i => ⟨⋃ x : EndsAt P κ p, ⋃ _ : x.1.1.1 = i.1,
    {w | Real.cos (|endSpeed P x.1| * ρ) < (w * conj (endCentre P x.1)).re},
    isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_lt continuous_const (by fun_prop),
    fun w hw => ⟨?_, ?_⟩⟩
  · rintro ⟨z, hz, hzw⟩
    have hzρ := mem_ball_zero_iff.1 hz
    simp only [mem_iUnion, mem_ofPred_eq]
    by_cases h0 : z = 0
    · subst h0
      have hz0 := congrArg Subtype.val hzw
      rw [turnDisc, norm_zero, sectorTurn, coe_sector_zero _ (hfr _)] at hz0
      obtain ⟨ε, hεi, hεw⟩ : ∃ ε : EndsAt P κ p, ε.1.1.1 = i.1 ∧ w = endCentre P ε.1 := by
        have h := hz0
        rw [coe_carrierPolygon _ hw, ← x₀.2.2] at h
        obtain ⟨T, hT, rfl⟩ : ∃ T ∈ Ico (0 : ℝ) (P.sides i.1), rim (P.sides i.1) T = w := by
          refine exists_rim_eq (sides_ne_zero P _) ((mem_closedBall_zero_iff.1 hw).eq_of_not_lt
            fun hlt => ?_)
          exact map_ne_point (mem_ball_zero_iff.2 hlt) x₀.1.1 _ h.symm
        obtain ⟨l, hl, u, hu, hu1, rfl⟩ :
            ∃ l : ℕ, l < P.sides i.1 ∧ ∃ u, (0 : ℝ) ≤ u ∧ u < 1 ∧ (l : ℝ) + u = T :=
          ⟨⌊T⌋₊, (Nat.floor_lt hT.1).2 hT.2, T - ⌊T⌋₊, by linarith [Nat.floor_le hT.1],
            by linarith [Nat.lt_floor_add_one T], by ring⟩
        rcases hu.eq_or_lt with rfl | hu0
        · refine ⟨⟨(⟨i.1, ⟨l, hl⟩⟩, false), i.2, ?_⟩, rfl, ?_⟩
          · rw [← x₀.2.2, h, endPoint_zero]
            simp [endCentre, turnParam]
          · simp [endCentre, turnParam]
        · refine absurd ?_ (P.point_notMem_vertexSet ⟨i.1, ⟨l, hl⟩⟩ ⟨hu0, hu1⟩)
          rw [show P.point ⟨i.1, ⟨l, hl⟩⟩ u = endPoint P x₀.1 0 from h.symm]
          cases hb0 : x₀.1.2 <;> simp [endPoint, turnParam, hb0, P.point_zero_mem, P.point_one_mem]
      refine ⟨ε, hεi, ?_⟩
      rw [hεw, mul_conj, ← Complex.sq_norm, norm_endCentre, one_pow, ofReal_one, one_re]
      calc Real.cos (|endSpeed P ε.1| * ρ) < Real.cos 0 :=
            Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl (hρs _).le
              (mul_pos (abs_pos.2 (endSpeed_ne_zero _)) hρ)
        _ = 1 := Real.cos_zero
    · obtain ⟨ε, -, hεi, hεw⟩ := exists_end_of_sectorTurn_eq x₀ hρ1 hρs
        ⟨norm_pos_iff.2 h0, hzρ.le⟩ _ hw hzw.symm
      refine ⟨ε, hεi, ?_⟩
      rw [hεw, re_capPoint]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (hρs _).le
        (mul_lt_mul_of_pos_left hzρ (abs_pos.2 (endSpeed_ne_zero _)))
  · simp only [mem_iUnion, mem_ofPred_eq]
    rintro ⟨x, hxi, hx⟩
    obtain ⟨r, hr, θ, hθ, hw'⟩ := exists_capPoint_eq x.1 hw hρ (hρs _).le hx
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le.trans hρ1.le⟩
    have hwS : carrierPolygon P κ i w = sector x r θ := by
      rw [← hw']
      exact congrArg (carrierPolygon P κ · _) (Subtype.ext hxi.symm)
    obtain ⟨φ, hφ⟩ : ∃ φ, sectorTurn x₀ r φ = sector x r θ := by
      obtain ⟨m, rfl | rfl⟩ := exists_dihedralSeq_eq x₀ endCornerPerm_endCornerPerm
        endSidePerm_endSidePerm (reflTransGen_turn hJ x₀) x
      · exact ⟨m + θ, by rw [sectorTurn_eq x₀ hr1 m ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
          add_sub_cancel_left]⟩
      · exact ⟨m + (1 - θ), by rw [sectorTurn_eq x₀ hr1 m ⟨by linarith [hθ.2], by linarith [hθ.1]⟩,
          add_sub_cancel_left, sector_endCornerPerm _ _ hθ]⟩
    refine ⟨r • rim k φ, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_rim, mul_one, Real.norm_of_nonneg hr.1]
      exact hr.2
    · rw [turnDisc_smul_rim hk0 (sectorTurn_add x₀ hk) (fun φ φ' => Subtype.ext
        ((coe_sector_zero _ (hfr φ)).trans (coe_sector_zero _ (hfr φ')).symm)) hr.1, hφ, hwS]

end Sectors

variable [T2Space X]

/-- **A vertex has a chart or is a boundary point**, the second only if some side is free. -/
theorem exists_vertexChart_or_mem_boundary (hJ : JoinedCorners P κ) (e₀ : P.Side × Bool)
    (he₀ : e₀.1.1 ∈ κ) :
    ((∃ e : P.Side × Bool, e.1.1 ∈ κ ∧ glueEnd P κ e = e) ∧
      carrierPolygon P κ ⟨e₀.1.1, he₀⟩ (endCentre P e₀) ∈ TopManifold.boundary 2 (carrier P κ)) ∨
      ∃ ρ > 0, ∃ Φ : OpenPartialHomeomorph ℂ (carrier P κ),
        Φ.source = ball 0 ρ ∧ Φ 0 = carrierPolygon P κ ⟨e₀.1.1, he₀⟩ (endCentre P e₀) := by
  classical
  set v := carrierPolygon P κ ⟨e₀.1.1, he₀⟩ (endCentre P e₀) with hv
  have hvX : (v : X) = endPoint P e₀ 0 := by
    rw [hv, coe_carrierPolygon _ (by simp [norm_endCentre]), endPoint_zero]
  -- start at a free end if there is one
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : EndsAt P κ (v : X),
      (∃ x : EndsAt P κ (v : X), endSidePerm x = x) → endSidePerm x₀ = x₀ := by
    by_cases h : ∃ x : EndsAt P κ (v : X), endSidePerm x = x
    · obtain ⟨x, hx⟩ := h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨e₀, he₀, hvX.symm⟩, fun h' => absurd h' h⟩
  set k : ℕ := MulAction.period
    (endSidePerm * endCornerPerm : Equiv.Perm (EndsAt P κ (v : X))) x₀
  have hk0 : 0 < k := MulAction.period_pos_of_orderOf_pos (orderOf_pos _) x₀
  have hk := dihedralSeq_eq_iff endCornerPerm endSidePerm x₀
  obtain ⟨ρ, hρ, hρ1, hρs, hsep⟩ := exists_capRadius P
  set F := turnDisc k (sectorTurn x₀)
  have hper := sectorTurn_add x₀ hk
  have hzero : ∀ φ, sectorTurn x₀ 0 φ = v := fun φ => Subtype.ext
    (coe_sector_zero _ ⟨Int.fract_nonneg φ, (Int.fract_lt_one φ).le⟩)
  have hF0 : F 0 = v := by
    simp only [F, turnDisc, norm_zero]
    exact hzero _
  have hFc : ContinuousOn F (closedBall 0 ρ) :=
    continuousOn_turnDisc hk0 hper (fun φ φ' => (hzero φ).trans (hzero φ').symm)
      (continuousOn_sectorTurn x₀ hρ1.le k)
  have hN := isOpen_image_sectorTurn x₀ hJ hk hk0 hρ hρ1 hρs
  have hinj : ∀ z ∈ closedBall (0 : ℂ) ρ, ∀ z' ∈ closedBall (0 : ℂ) ρ, F z' = F z →
      z' = z ∨ (endSidePerm x₀ = x₀ ∧ z' = conj z) := by
    intro z hz z' hz' h
    rw [mem_closedBall_zero_iff] at hz hz'
    by_cases h0 : z = 0
    · subst h0
      refine Or.inl (norm_eq_zero.1 (by_contra fun hne => hne ?_))
      exact (sectorTurn_inj x₀ hk hx₀ hρ1 hρs hsep (r := ‖z'‖)
        ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne), hz'⟩ (r' := 0) ⟨le_rfl, hρ.le⟩ _ 0
        ((hzero _).trans ((h.trans hF0).symm.trans rfl))).1.symm
    · obtain ⟨hr, m, hm⟩ := sectorTurn_inj x₀ hk hx₀ hρ1 hρs hsep
        ⟨norm_pos_iff.2 h0, hz⟩ ⟨norm_nonneg _, hz'⟩ _ _ h
      exact eq_or_eq_conj_of_turn_eq hk0 hr hm
  rw [← hF0]
  by_cases hb0 : endSidePerm x₀ = x₀
  · -- a chain: the upper half disc
    refine Or.inl ⟨⟨x₀.1, x₀.2.1, congrArg Subtype.val hb0⟩, ?_⟩
    exact (mem_boundary_of_foldedDisc hρ hFc
      (fun z hz z' hz' h => (hinj z hz z' hz' h).imp_right And.right)
      (fun z hz => turnDisc_conj hper fun φ => sectorTurn_neg x₀ hb0
        ⟨norm_nonneg z, (mem_closedBall_zero_iff.1 hz).trans hρ1.le⟩ φ) hN)
  · -- a cycle
    refine Or.inr ⟨ρ, hρ, exists_chart_of_injOn_closedBall hFc (fun z hz z' hz' h => ?_) hN⟩
    exact (hinj z' hz' z hz h).elim id fun e => absurd e.1 hb0

end NormalSurfaces
