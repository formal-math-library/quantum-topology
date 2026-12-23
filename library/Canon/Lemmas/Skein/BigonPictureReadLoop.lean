/-
The slab of a trivial loop: a framed tangle with a free column, and the same tangle with a
circle in the column, have clean slabs which read nothing, and a cup below a cap.
-/
import Canon.Lemmas.Skein.Biangle.Rules
import Canon.Lemmas.Skein.BigonPictureClean
import Canon.Lemmas.Skein.BigonPictureReframe
import Canon.Lemmas.Skein.BigonPictureRing
import Canon.Lemmas.Tangle.BandEvent
import Canon.Lemmas.Tangle.GraphVelocity
import Canon.Lemmas.Tangle.VerticalWindow

/-!
# The slab of a trivial loop

Let a framed tangle be clean in a slab of the box round the centre of a picture chart and miss
the small column of the chart, and let a second framed tangle be the first with a circle of
radius `u` in the small column.  Then the first tangle, and the second after a change of its
framing round the circle, have clean slabs between the same two levels: the slab of the first
reads nothing and the slab of the second reads a cup below a cap, with the same number of strands
on their left (`Skein.Bigon.exists_isCleanSlab_loop`).

The strands outside the column are vertical in both tangles, so the windows on the two sides of
the column read one word at all levels (`TangleB.exists_isLevelWord_of_vertical`); the window of
the column reads the circle (`Skein.Bigon.IsPictureOn.exists_isWordIn_ring`).
-/

open scoped ContDiff Topology
open Set Filter Autonomous.WordCat

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ} {f g : ℝ → ℝ} {κ : ℝ}

/-- **The slab of a trivial loop.**  A framed tangle which is clean in the slab
`|z - Z₁| ≤ κ r` and does not meet the small column, and the same with a circle of radius
`u ≤ r / 4` in the small column: clean slabs which read nothing, and a cup below a cap at the
place `k`. -/
theorem exists_isCleanSlab_loop {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    {Z₁ r u : ℝ} (hc : IsPictureChart T.width T.height f g Z₁ κ) (hu : 0 < u)
    (hur : 4 * u ≤ r) (hr : r ≤ 1 / 16) (ho : IsCleanOutside f Z₁ κ r T)
    (hfree : ∀ x ∈ T.framing, x.1 ∉ pictureColumn f Z₁ κ (1 / 8))
    (hring : IsPictureOn f g Z₁ κ (1 / 8) (ringCore u) T')
    (e : EqOff T T' (pictureColumn f Z₁ κ (2 * u))) :
    ∃ (T₁ : FramedTangleB a c) (T₁' : FramedTangleB a' c') (p q p' q' : ℝ)
      (W W' : List (Slab TangleB.RibbonCat.sig)) (k : ℕ) (l : List Bool),
      T.FixedEndIsotopic T₁ ∧ T'.FixedEndIsotopic T₁' ∧ p < p' ∧ p' < q' ∧ q' < q ∧
      IsCleanSlab T₁ p q W ∧ IsCleanSlab T₁' p q W' ∧
      EqOff T₁ T₁' {x | p' ≤ x.2.2 ∧ x.2.2 ≤ q'} ∧
      T₁.toTangleB.IsLevelWord 0 T₁.width p l ∧ k ≤ l.length ∧
      Biangle.ofSlabs false W = [] ∧
      Biangle.ofSlabs false W' = [⟨k, .returnRight⟩, ⟨k, .returnLeft⟩] := by
  have hκ : 0 < κ := hc.2.2.2.2.1
  have hmono := hc.strictMono
  have hu8 : u < 1 / 8 := by linarith
  have hw : T'.width = T.width := e.1.symm
  have hh : T'.height = T.height := e.2.1.symm
  have hc' : IsPictureChart T'.width T'.height f g Z₁ κ := by
    rw [hw, hh]
    exact hc
  have hκu : 0 < κ * u := mul_pos hκ hu
  have hκr : 4 * (κ * u) ≤ κ * r := by nlinarith
  have hκr' : κ * r ≤ κ / 16 := by nlinarith
  -- the levels of the slab
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = Z₁ - 3 / 4 * (κ * r) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Z₁ + 3 / 4 * (κ * r) := ⟨_, rfl⟩
  have hpq : p < q := by linarith
  have hp0 : 0 < p := by
    have := (hc.height_mem_Ioo (ζ := -(3 / 4 * r)) (by rw [abs_neg, abs_le]; constructor <;>
      linarith)).1
    rw [hp]
    linarith
  have hqh : q < T.height := by
    have := (hc.height_mem_Ioo (ζ := 3 / 4 * r) (by rw [abs_le]; constructor <;> linarith)).2
    rw [hq]
    linarith
  have hpmem : p ∈ Icc p q := left_mem_Icc.2 hpq.le
  have hqmem : q ∈ Icc p q := right_mem_Icc.2 hpq.le
  have hslab : ∀ z ∈ Icc p q, |z - Z₁| ≤ κ * r := fun z hz =>
    abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hslab8 : ∀ z ∈ Icc p q, |z - Z₁| ≤ κ * (1 / 8) := fun z hz =>
    abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  -- the window of the column
  have hx₀ : 0 < f (-(1 / 8)) := (hc.apply_mem_Ioo (ξ := -(1 / 8)) (by norm_num)).1
  have hx₁ : f (1 / 8) < T.width := (hc.apply_mem_Ioo (ξ := 1 / 8) (by norm_num)).2
  have hx₀₁ : f (-(1 / 8)) < f (1 / 8) := hmono (by norm_num)
  -- the first tangle is vertical in the slab and does not meet the column
  have hTcol : ∀ j ∈ T.jets, j.1 ∉ pictureColumn f Z₁ κ (1 / 8) := fun j hj => by
    obtain ⟨x, hx, ex⟩ := T.exists_mem_framing_of_mem_jets hj
    exact ex ▸ hfree x hx
  have hT : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc p q → j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := by
    intro j hj hz
    obtain ⟨x, hx, ex⟩ := T.exists_mem_framing_of_mem_jets hj
    have h1 := ho.1 x hx (by rw [ex]; exact hslab _ hz) (hfree x hx)
    have h2 := ho.2 j hj (hslab _ hz) (hTcol j hj)
    exact ⟨by rw [← ex]; exact h1.1, h2.1, h2.2⟩
  have hTx₀ : ∀ j ∈ T.jets, j.1.2.2 ∈ Icc p q → j.1.1 ≠ f (-(1 / 8)) := fun j hj hz hx =>
    hTcol j hj (hc.mem_pictureColumn_of_mem_Icc (by norm_num)
      (by rw [hx]; exact ⟨le_rfl, hx₀₁.le⟩) (hslab8 _ hz))
  -- its words
  obtain ⟨l, hl⟩ := TangleB.exists_isLevelWord_of_vertical (T := T.toTangleB) (x₀ := 0)
    (x₁ := T.width) hp0.le hqh.le (fun z _ => T.toTangleB.isClearLevel_zero_width z)
    fun j hj hz _ _ => hT j hj hz
  obtain ⟨L, hL⟩ := TangleB.exists_isLevelWord_of_vertical (T := T.toTangleB) (x₀ := 0)
    (x₁ := f (-(1 / 8))) hp0.le hqh.le (fun z hz j hj hjz =>
      ⟨(T.toTangleB.fst_mem_Ioo_of_mem_jets hj).1.ne', hTx₀ j hj (hjz ▸ hz)⟩)
    fun j hj hz _ _ => hT j hj hz
  obtain ⟨R, hR⟩ := TangleB.exists_isLevelWord_of_vertical (T := T.toTangleB)
    (x₀ := f (-(1 / 8))) (x₁ := T.width) hp0.le hqh.le (fun z hz j hj hjz =>
      ⟨hTx₀ j hj (hjz ▸ hz), (T.toTangleB.fst_mem_Ioo_of_mem_jets hj).2.ne⟩)
    fun j hj hz _ _ => hT j hj hz
  have hlLR : l = L ++ R :=
    (hl p hpmem).unique ((hL p hpmem).append (hR p hpmem) hx₀ (hx₀₁.trans hx₁))
  -- the second tangle is vertical in the slab outside the column
  have ho' : IsCleanOutside f Z₁ κ r T' :=
    ho.of_eqOff hc (by linarith) (by linarith) (by linarith) e
  have hT' : ∀ j ∈ T'.jets, j.1.2.2 ∈ Icc p q → j.1 ∉ pictureColumn f Z₁ κ (1 / 8) →
      j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := by
    intro j hj hz hcol
    obtain ⟨x, hx, ex⟩ := T'.exists_mem_framing_of_mem_jets hj
    have h1 := ho'.1 x hx (by rw [ex]; exact hslab _ hz) (by rw [ex]; exact hcol)
    have h2 := ho'.2 j hj (hslab _ hz) hcol
    exact ⟨by rw [← ex]; exact h1.1, h2.1, h2.2⟩
  have hclear' : ∀ z ∈ Icc p q, T'.toTangleB.IsClearLevel (f (-(1 / 8))) (f (1 / 8)) z :=
    fun z hz => hring.isClearLevel_ring hc' hu hu8 (hslab8 z hz)
  obtain ⟨L', hL'⟩ := TangleB.exists_isLevelWord_of_vertical (T := T'.toTangleB) (x₀ := 0)
    (x₁ := f (-(1 / 8))) hp0.le (by rw [hh]; exact hqh.le) (fun z hz j hj hjz =>
      ⟨(T'.toTangleB.fst_mem_Ioo_of_mem_jets hj).1.ne', (hclear' z hz j hj hjz).1⟩)
    fun j hj hz _ hx => hT' j hj hz fun hcol =>
      absurd (hc.fst_mem_Icc_of_mem_pictureColumn hcol).1 (not_le.2 hx)
  obtain ⟨R', hR'⟩ := TangleB.exists_isLevelWord_of_vertical (T := T'.toTangleB)
    (x₀ := f (1 / 8)) (x₁ := T'.width) hp0.le (by rw [hh]; exact hqh.le) (fun z hz j hj hjz =>
      ⟨(hclear' z hz j hj hjz).2, (T'.toTangleB.fst_mem_Ioo_of_mem_jets hj).2.ne⟩)
    fun j hj hz hx _ => hT' j hj hz fun hcol =>
      absurd (hc.fst_mem_Icc_of_mem_pictureColumn hcol).2 (not_le.2 hx)
  -- the strands on the left of the column are those of the first tangle
  have hlen : L.length = L'.length :=
    TangleB.IsStrandWord.length_eq_of_carrier (hL p hpmem).2 (hL' p hpmem).2 fun P _ hP1 _ =>
      e.mem_carrier_iff fun hcol => absurd (hc.fst_mem_Icc_of_mem_pictureColumn
        (pictureColumn_subset (by linarith) hcol)).1 (not_le.2 hP1)
  -- the window of the circle
  obtain ⟨s, s', hW⟩ := hring.exists_isWordIn_ring hc' hu hu8 (p := p) (q := q) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hframe := hW.frame (M := []) hx₀ hx₀₁ (by rw [hw]; exact hx₁) hpq.le hp0.le
    (by rw [hh]; exact hqh.le) (fun z hz => ⟨hL' z hz, hR' z hz⟩) (by simp)
  -- the framing of the second tangle is pushed to the viewer round the circle
  obtain ⟨β, hβ, hβ01, hβ1, hβ0⟩ := exists_slabCutoff (lo := Z₁ - 2 * (κ * u))
    (p := Z₁ - κ * u) (q := Z₁ + κ * u) (hi := Z₁ + 2 * (κ * u)) (by linarith) (by linarith)
  have hfr' : ∀ x ∈ T'.framing, x.1.2.2 ∈ Icc p q →
      (x.1 ∈ pictureColumn f Z₁ κ (1 / 8) → β x.1.2.2 = 1 ∧
        ∃ m : ℝ, 0 < m ∧ x.2 = m • ((0, -1, 0) : ℝ × ℝ × ℝ)) ∧
      (x.1 ∉ pictureColumn f Z₁ κ (1 / 8) → x.2 = (0, -1, 0)) := by
    intro x hx hz
    constructor
    · intro hcol
      obtain ⟨y, hy, ey, m, hm, em⟩ := hring.2 x hx hcol
      refine ⟨hβ1 _ ?_, m, hm, em⟩
      obtain ⟨-, hζ⟩ := abs_le_of_sq_add_sq_eq hu.le hy.1
      rw [ey]
      show Z₁ + κ * y.2.2 ∈ Icc (Z₁ - κ * u) (Z₁ + κ * u)
      constructor <;> nlinarith [abs_le.1 hζ]
    · intro hcol
      exact (ho'.1 x hx (hslab _ hz) hcol).2
  obtain ⟨T₁', hT₁', hiso, hfr⟩ := exists_isMoveOf_slabReframe T' hβ hβ01 hβ0
    (by linarith) (by rw [hh]; linarith) (fun x hx hz => by
      have hzI : x.1.2.2 ∈ Icc p q := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      by_cases hcol : x.1 ∈ pictureColumn f Z₁ κ (1 / 8)
      · exact ((hfr' x hx hzI).1 hcol).2
      · exact ⟨1, one_pos, by rw [(hfr' x hx hzI).2 hcol, one_smul]⟩)
  have hW' : T₁'.toTangleB.IsWordIn 0 T₁'.width p q []
      ([⟨[], .cup s, []⟩, ⟨[], .cap s', []⟩].map (Slab.addLeft L' ∘ Slab.addRight R')) := by
    rw [hT₁']
    exact hframe
  refine ⟨T, T₁', p, q, Z₁ - 2 * (κ * u), Z₁ + 2 * (κ * u), [], _, L'.length, l,
    FramedTangleB.FixedEndIsotopic.refl T, hiso, by linarith, by linarith, by linarith,
    ⟨hp0, hpq, hqh, ⟨l, hl p hpmem⟩, ⟨l, hl q hqmem⟩,
      fun x hx hz => (ho.1 x hx (hslab _ hz) (hfree x hx)).2,
      ⟨[], [], List.Pairwise.nil, by simp, List.Forall₂.nil, rfl,
        fun z hz _ => ⟨⟨l, hl z hz⟩, by simp⟩⟩⟩,
    ⟨hp0, hpq, ?_, ?_, ?_, ?_, hW'⟩, ⟨?_, ?_, ?_⟩, hl p hpmem, ?_, rfl, ?_⟩
  · show q < T₁'.toTangleB.height
    rw [hT₁', hh]
    exact hqh
  · obtain ⟨zs, ws, -, hzr, -, -, hreg⟩ := hW'
    exact (hreg p hpmem fun hmem => lt_irrefl _ (hzr p hmem).1).1
  · obtain ⟨zs, ws, -, hzr, -, -, hreg⟩ := hW'
    exact (hreg q hqmem fun hmem => lt_irrefl _ (hzr q hmem).2).1
  · intro x hx hz
    rw [hfr] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hzy : y.1.2.2 ∈ Icc p q := hz
    show (1 - β y.1.2.2) • y.2 + β y.1.2.2 • ((0, -1, 0) : ℝ × ℝ × ℝ) = (0, -1, 0)
    by_cases hcol : y.1 ∈ pictureColumn f Z₁ κ (1 / 8)
    · rw [((hfr' y hy hzy).1 hcol).1, sub_self, zero_smul, zero_add, one_smul]
    · rw [(hfr' y hy hzy).2 hcol, ← add_smul, sub_add_cancel, one_smul]
  · show T.width = T₁'.toTangleB.width
    rw [hT₁', hw]
  · show T.height = T₁'.toTangleB.height
    rw [hT₁', hh]
  · intro x hx
    have hβx : β x.1.2.2 = 0 := hβ0 _ fun hz => hx ⟨hz.1.le, hz.2.le⟩
    have hcol : x.1 ∉ pictureColumn f Z₁ κ (2 * u) := fun hcol => by
      have := ((mem_pictureColumn_iff hκ).1 hcol).2
      rw [abs_le] at this
      exact hx ⟨by linarith [this.1], by linarith [this.2]⟩
    rw [e.2.2 x hcol, hfr]
    constructor
    · intro hxT
      refine ⟨x, hxT, ?_⟩
      rw [slabReframe, hβx, sub_zero, one_smul, zero_smul, add_zero]
    · rintro ⟨y, hy, rfl⟩
      have hβy : β y.1.2.2 = 0 := hβx
      rw [slabReframe, hβy, sub_zero, one_smul, zero_smul, add_zero]
      exact hy
  · rw [hlLR, ← hlen, List.length_append]
    exact Nat.le_add_right _ _
  · simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, Slab.addLeft, Slab.addRight]

end Skein.Bigon
