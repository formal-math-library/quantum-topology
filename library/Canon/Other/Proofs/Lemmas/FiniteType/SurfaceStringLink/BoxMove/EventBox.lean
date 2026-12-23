import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LevelDiffeomorph
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Squeeze
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.StageMotion
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.CalculusWords
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventExtend
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.EventTracks
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionFamily
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Stack

/-!
# A move in a bent band seen in a box with one more slot

A move in a thin band bent to one side of a further slot is, in the box about all the slots, an
insertion of the carried braid, in which the further strand passes on the other side.

## Main definitions

* `Canon.SlabTangle.bandMap`: the box onto a thin bent band in the box with one more slot.

## Main results

* `Canon.SlabTangle.IsInserted.exists_carried`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

open PlaneMotion (point shadow slotPoint layerTracks)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n l N : ℕ}

/-- The box onto a band of width `ε` bent by `h`, the slots placed by `f`. -/
def bandMap (f h : ℝ → ℝ) (ε : ℝ) (x : V) : V :=
  !₂[f (x 0), ε * x 1 + h (f (x 0)), 1 / 2 + ε * (x 2 - 1 / 2)]

theorem contDiff_bandMap {f h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (ε : ℝ) :
    ContDiff ℝ ∞ (bandMap f h ε) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hc : ∀ i, ContDiff ℝ ∞ fun r : V => r i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases i <;> simp [bandMap]
  · exact hf.comp (hc 0)
  · exact (contDiff_const.mul (hc 1)).add (hh.comp (hf.comp (hc 0)))
  · exact contDiff_const.add (contDiff_const.mul ((hc 2).sub contDiff_const))

/-- The band as a change of space. -/
private def bandDiffeomorph {f g h : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) (hfg : RightInverse g f) (hh : ContDiff ℝ ∞ h) {ε : ℝ} (hε : ε ≠ 0) :
    V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V where
  toFun := bandMap f h ε
  invFun y := !₂[g (y 0), (y 1 - h (y 0)) / ε, (y 2 - 1 / 2) / ε + 1 / 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp [bandMap, hgf (x 0)] <;> field_simp <;> ring
  right_inv x := by
    ext i
    fin_cases i <;> simp [bandMap, hfg (x 0)] <;> field_simp <;> ring
  contMDiff_toFun := (contDiff_bandMap hf hh ε).contMDiff
  contMDiff_invFun := by
    have hc : ∀ i, ContDiff ℝ ∞ fun r : V => r i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    refine (contDiff_euclidean.2 fun i => ?_).contMDiff
    fin_cases i <;> simp
    · exact hg.comp (hc 0)
    · exact ((hc 1).sub (hh.comp (hc 0))).div_const ε
    · exact (((hc 2).sub contDiff_const).div_const ε).add contDiff_const

variable {d : MoveData n l N} {k : Fin (N + 3)} {c : Fin n ⊕ Fin l} {f g h : ℝ → ℝ} {ε : ℝ}

private theorem mem_extend_obstacles (p : Fin (N + 2)) :
    k.succAbove p ∈ (d.extend k c).obstacles ↔ p ∈ d.obstacles := by
  have e : (d.extend k c).colour (k.succAbove p) = d.colour p :=
    Fin.insertNth_apply_succAbove (α := fun _ => Fin n ⊕ Fin l) k c d.colour p
  simp [MoveData.obstacles, e]

/-- A move in a thin band bent to one side of the further slot is, in the box about all the
slots, an insertion of the braid carried past that slot on the other side. -/
theorem IsInserted.exists_carried {s : Bool} {γ x : SlabTangle n l} {e : V → V}
    {X : Fin (N + 2) → Set V}
    (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X)
    (hc : Crosses e (d.extend k c).obstacles γ)
    (hI : IsInserted (e ∘ bandMap f h ε) d.obstacles X γ x)
    (hf : StrictMono f) (hfs : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g)
    (hgf : LeftInverse g f) (hfg : RightInverse g f) (hf₀ : f 0 = 0) (hfN : f (N + 3) = N + 4)
    (hfp : ∀ p : Fin (N + 2), f ((p : ℕ) + 1) = (k.succAbove p : ℕ) + 1)
    (hh : ContDiff ℝ ∞ h) (hhp : ∀ p : Fin (N + 2), h ((k.succAbove p : ℕ) + 1) = 0)
    (hhb : ∀ y, |h y| ≤ 1 / 4) (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    (hside : PlaneMotion.crossingSign s * h ((k : ℕ) + 1) < -ε) :
    ∃ X', IsInsertion (d.extend k c).obstacles
        (BraidGroup.ofWord (PlaneMotion.carriedWord k s d.word)) X' ∧
      IsInserted e (d.extend k c).obstacles X' γ x := by
  classical
  obtain ⟨w', Φ₀, hw', hΦ₀, hX₀, hXo⟩ := hX
  obtain ⟨D, hD, hDs⟩ := carries_of_ofWord_eq hw'.symm
  set w := d.word
  set Φ := D.trans Φ₀ with hΦdef
  have hΦ : ∀ y ∉ slotBox (N + 2), Φ y = y := fun y hy =>
    trans_eq_self (fun u hu => hD u fun hb => hu (box_subset_slotBox hb)) hΦ₀ hy
  have hXs : ∀ p, X p = Φ '' (BraidWord.strand w p '' Icc (-1) 2) := fun p => by
    rw [hX₀, image_image, image_image]
    exact image_congr fun z _ => by simp [Φ, hDs]
  have hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1 := by
    rcases d.isTreeWord with h' | h'
    · exact h'.isPure
    · simpa [BraidWord.braid_invWord] using h'.isPure
  have hne : w ≠ [] := by
    rcases d.isTreeWord with h' | h'
    · exact h'.ne_nil
    · exact fun e => h'.ne_nil (by simp [w] at e; simp [e, BraidWord.invWord])
  set obst' := (d.extend k c).obstacles
  set ν := bandDiffeomorph hfs hgs hgf hfg hh hε.1.ne'
  have hν : ∀ y, ν y = bandMap f h ε y := fun _ => rfl
  have hNN : ((N + 2 : ℕ) : ℝ) = N + 2 := by push_cast; ring
  -- the band lies in the big box
  have hνbox : MapsTo ν (slotBox (N + 2)) (slotBox (N + 3)) := fun y ⟨h0, h1, h2⟩ => by
    have a := hf.monotone h0.1
    have b := hf.monotone (show y 0 ≤ (N : ℝ) + 3 by rw [hNN] at h0; linarith [h0.2])
    rw [hf₀] at a
    rw [hfN] at b
    have hy := abs_le.1 (hhb (f (y 0)))
    refine ⟨?_, ?_, ?_⟩ <;> simp [hν, bandMap]
    · exact ⟨a, by linarith⟩
    · constructor <;> nlinarith [hε.1, hε.2, h1.1, h1.2]
    · constructor <;> nlinarith [hε.1, hε.2, h2.1, h2.2]
  -- and off the further slot
  have hνk : ∀ y ∈ slotBox (N + 2), ν y ∉ slot k := fun y hy ⟨z, _, hz⟩ => by
    rw [BraidWord.strand_nil] at hz
    have e0 := congrArg (fun v : V => v 0) hz
    have e1 := congrArg (fun v : V => v 1) hz
    simp [hν, bandMap] at e0 e1
    rw [← e0] at e1
    obtain ⟨-, hy1, -⟩ := hy
    have hs := PlaneMotion.crossingSign_mul_self s
    cases s <;> simp [PlaneMotion.crossingSign] at hside <;>
      nlinarith [hε.1, hy1.1, hy1.2]
  set Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := ν.symm.trans (Φ.trans ν) with hΨdef
  have hΨν : ∀ y, Ψ (ν y) = ν (Φ y) := fun y => by simp [Ψ]
  have hΨout : ∀ y ∉ ν '' slotBox (N + 2), Ψ y = y := fun y hy => by
    have hy' : ν.symm y ∉ slotBox (N + 2) := fun hm => hy ⟨_, hm, by simp⟩
    simp [Ψ, hΦ _ hy']
  -- the tracks of the carried word go to those of the band
  set cw := PlaneMotion.carriedWord k s w
  set ζ : ℝ → ℝ := fun z => (z - 1 / 2) / ε + 1 / 2 with hζ
  have hhom := PlaneMotion.homotopic_carriedWord (f := f) (h := h) (ε := ε) k s hw hne hf hfs hh
    hfp hhp ⟨hε.1, by linarith [hε.2]⟩ (fun y => (hhb y).trans (by norm_num))
    (by linarith [hε.1])
  have hhom' := hhom.trans ((hhom.right.homotopic_retime_id (φ := ζ) (by fun_prop)
    (fun z hz => by
      have : (z - 1 / 2) / ε ≤ -1 / 2 := by
        rw [div_le_iff₀ hε.1]
        linarith [hε.2]
      simp only [ζ]
      linarith)
    fun z hz => by
      have : 1 / 2 ≤ (z - 1 / 2) / ε := by
        rw [le_div_iff₀ hε.1]
        linarith [hε.2]
      simp only [ζ]
      linarith).symm)
  have hcr : IsCompact (PlaneMotion.rect (N + 3)) := by
    rw [show PlaneMotion.rect (N + 3) = Icc (0 : ℝ) ((N + 3 : ℕ) + 1) ×ℂ Icc (-1 : ℝ) 1 by
      ext u; simp [PlaneMotion.rect, Complex.mem_reProdIm]]
    exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Z, hZ, hZfix⟩ := PlaneMotion.exists_squeeze hcr (N + 3)
  have hZwin : ∀ u : ℂ, u.re ∈ Icc (1 : ℝ) (N + 3 : ℕ) → |u.im| ≤ 1 / 2 → Z.toFun 1 u = u :=
    fun u hu hv => hZfix 1 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      ⟨by linarith [(abs_le.1 hv).1], by linarith [(abs_le.1 hv).2]⟩
  have hZslot : ∀ q ∈ PlaneMotion.slots (N + 3), Z.toFun 1 q = q := by
    rintro _ ⟨p, rfl⟩
    have hp : (p : ℝ) + 1 ≤ (N + 3 : ℕ) := by exact_mod_cast p.isLt
    exact hZwin _ ⟨by simp [slotPoint], by simpa [slotPoint] using hp⟩ (by simp [slotPoint])
  have hmap := hhom'.mapTracks Z
  rw [(image_congr hZslot).trans (image_id' _)] at hmap
  obtain ⟨Λ, -, hΛ, hΛe⟩ := PlaneMotion.exists_diffeomorph_of_homotopic (finite_range _)
    (hcr.image Z.endHomeomorph.continuous) isOpen_interior hZ hmap
  have hΛout : ∀ y ∉ slotBox (N + 3), Λ y = y := fun y hy => hΛ y <| by
    by_contra hm
    simp only [not_or, not_not] at hm
    obtain ⟨h₀, h₁⟩ := interior_subset hm.1
    exact hy ⟨by simpa [shadow] using h₀, by simpa [shadow] using h₁,
      by linarith [hm.2.1], by linarith [hm.2.2]⟩
  have hstrand : ∀ {M : ℕ} (v : BraidWord M) (p : Fin M) (z : ℝ),
      point (layerTracks (BraidWord.Layer.ofWord v) (slotPoint p) z) z =
        BraidWord.strand v p z := fun v p z => by
    rw [PlaneMotion.point_layerTracks, BraidWord.Layer.strand_eq_strands]
  have hZtr : ∀ (q : Fin (N + 3)) (τ : ℂ → ℝ → ℂ) z,
      (τ (slotPoint q) z).re ∈ Icc (1 : ℝ) (N + 3 : ℕ) → |(τ (slotPoint q) z).im| ≤ 1 / 2 →
      Z.mapTracks τ (slotPoint q) z = τ (slotPoint q) z := fun q τ z h1 h2 => by
    rw [PlaneMotion.mapTracks, PlaneMotion.invFun_one_eq_self (hZslot _ ⟨q, rfl⟩)]
    exact hZwin _ h1 h2
  have hcwb : ∀ q z, (layerTracks (BraidWord.Layer.ofWord cw) (slotPoint (q : Fin (N + 3))) z).re ∈
      Icc (1 : ℝ) (N + 3 : ℕ) ∧
      |(layerTracks (BraidWord.Layer.ofWord cw) (slotPoint (q : Fin (N + 3))) z).im| ≤ 1 / 2 :=
    fun q z => by
    rw [PlaneMotion.layerTracks_slot]
    exact BraidWord.Layer.bounds _
      (fun a ha => (BraidWord.Layer.isSigned_ofWord cw a ha).le) q _
  have hwb : ∀ (p : Fin (N + 2)) z, BraidWord.strand w p z 0 ∈ Icc (1 : ℝ) (N + 2) ∧
      |BraidWord.strand w p z 1| ≤ 1 / 2 := fun p z => by
    rw [← hstrand, PlaneMotion.layerTracks_slot]
    have hb := BraidWord.Layer.bounds (BraidWord.Layer.ofWord w)
      (fun a ha => (BraidWord.Layer.isSigned_ofWord w a ha).le) p
      ((BraidWord.Layer.ofWord w).length * (1 - z))
    obtain ⟨⟨hb₀, hb₁⟩, hb₂⟩ := hb
    rw [hNN] at hb₁
    exact ⟨⟨by simpa [point] using hb₀, by simpa [point] using hb₁⟩, by simpa [point] using hb₂⟩
  have hfb : ∀ u ∈ Icc (1 : ℝ) (N + 2), f u ∈ Icc (1 : ℝ) (N + 3 : ℕ) := fun u hu => by
    have a := hf.monotone hu.1
    have b := hf.monotone hu.2
    rw [show f 1 = f (((⟨0, by omega⟩ : Fin (N + 2)) : ℕ) + 1 : ℝ) by simp, hfp] at a
    rw [show f ((N : ℝ) + 2) = f (((⟨N + 1, by omega⟩ : Fin (N + 2)) : ℕ) + 1 : ℝ) by
      push_cast; ring_nf, hfp] at b
    exact ⟨le_trans (by simp) a, b.trans (by exact_mod_cast Fin.isLt _)⟩
  -- the carried strands go to the further slot and to the band
  have hbent : ∀ z, Λ (BraidWord.strand cw k z) = point (slotPoint (k : ℕ)) z ∧
      ∀ p : Fin (N + 2), Λ (BraidWord.strand cw (k.succAbove p) z) =
        ν (BraidWord.strand w p (ζ z)) := by
    intro z
    have he := fun q : Fin (N + 3) => hΛe (slotPoint q) ⟨q, rfl⟩ z
    constructor
    · have h' := he k
      rw [hZtr k _ z (hcwb k z).1 (hcwb k z).2, hstrand] at h'
      rw [h']
      congr 1
      rw [hZtr k]
      all_goals
        simp only [PlaneMotion.retime, PlaneMotion.bentTracks, PlaneMotion.slotTracks_slotPoint,
          Fin.insertNth_apply_same]
      · exact ⟨by simp [slotPoint], by simp only [slotPoint]; exact_mod_cast k.isLt⟩
      · simp [slotPoint]
    · intro p
      have h' := he (k.succAbove p)
      rw [hZtr _ _ z (hcwb _ z).1 (hcwb _ z).2, hstrand] at h'
      rw [h']
      have e : PlaneMotion.retime ζ (PlaneMotion.bentTracks k f h ε w) (slotPoint (k.succAbove p)) z
          = shadow (ν (BraidWord.strand w p (ζ z))) := by
        simp only [PlaneMotion.retime, PlaneMotion.bentTracks, PlaneMotion.slotTracks_slotPoint,
          Fin.insertNth_apply_succAbove]
        rw [← hstrand]
        simp [hν, bandMap, point, shadow]
      obtain ⟨hx, hy⟩ := hwb p (ζ z)
      rw [hZtr]
      · rw [e]
        ext i
        fin_cases i <;> simp [point, shadow, hν, bandMap, BraidWord.strand_two, ζ]
        rw [mul_div_cancel₀ _ hε.1.ne']
        ring
      · rw [e]
        simpa [shadow, hν, bandMap] using hfb _ hx
      · rw [e]
        simp [shadow, hν, bandMap]
        have hb := abs_le.1 (hhb (f (BraidWord.strand w p (ζ z) 0)))
        have hy' := abs_le.1 hy
        rw [abs_le]
        constructor <;> nlinarith [hε.1, hε.2]
  set X' : Fin (N + 3) → Set V := fun q =>
    Λ.trans Ψ '' (BraidWord.strand cw q '' Icc (-1) 2)
  have hslot : ∀ (q : Fin (N + 3)) y, y ∈ slot q ↔
      y 0 = (q : ℕ) + 1 ∧ y 1 = 0 ∧ y 2 ∈ Icc (-1 : ℝ) 2 := fun q y => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [BraidWord.strand_nil]
      simpa using hz
    · rintro ⟨h0, h1, h2⟩
      refine ⟨y 2, h2, ?_⟩
      rw [BraidWord.strand_nil]
      ext i
      fin_cases i <;> simp [h0, h1]
  have hk : X' k = slot k := by
    simp only [X', image_image, Diffeomorph.coe_trans, comp_apply, (hbent _).1]
    refine image_congr fun z hz => ?_
    rw [hΨout]
    · rw [BraidWord.strand_nil]
      simp [point, slotPoint]
    · rintro ⟨y, hy, hyz⟩
      refine hνk y hy ⟨z, hz, ?_⟩
      rw [hyz, BraidWord.strand_nil]
      simp [point, slotPoint]
  -- the other strands: the insertion in the band and the slot outside it
  have hp : ∀ p, X' (k.succAbove p) =
      ν '' X p ∪ (slot (k.succAbove p) \ ν '' slotBox (N + 2)) := fun p => by
    have hζinv : ∀ u, ζ (1 / 2 + ε * (u - 1 / 2)) = u := fun u => by
      simp [ζ, mul_div_cancel_left₀ _ hε.1.ne']
    have hζz : ∀ z, 1 / 2 + ε * (ζ z - 1 / 2) = z := fun z => by
      simp [ζ, mul_div_cancel₀ _ hε.1.ne']
    have hline : ∀ u ∉ Icc (-1 : ℝ) 2, ν (Φ (BraidWord.strand w p u)) =
        !₂[((k.succAbove p : ℕ) : ℝ) + 1, 0, 1 / 2 + ε * (u - 1 / 2)] := fun u hu => by
      rw [hΦ _ fun hm => hu (by simpa [BraidWord.strand_two] using hm.2.2),
        BraidWord.strand_eq_nil w hw p fun hm => hu ⟨by linarith [hm.1], by linarith [hm.2]⟩,
        BraidWord.strand_nil, hν]
      simp [bandMap, hfp, hhp]
    simp only [X', image_image, Diffeomorph.coe_trans, comp_apply, (hbent _).2, hΨν, hXs]
    ext y
    simp only [mem_union, mem_image, Set.mem_sdiff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases hu : ζ z ∈ Icc (-1 : ℝ) 2
      · exact Or.inl ⟨ζ z, hu, rfl⟩
      refine Or.inr ⟨?_, ?_⟩
      · rw [hslot, hline _ hu, hζz]
        simpa using hz
      · rintro ⟨y, hy, hye⟩
        rw [hline _ hu, hν] at hye
        have e2 : 1 / 2 + ε * (y 2 - 1 / 2) = 1 / 2 + ε * (ζ z - 1 / 2) :=
          congrArg (fun v : V => v 2) hye
        refine hu ?_
        rw [← hζinv (ζ z), ← e2, hζinv]
        exact hy.2.2
    · rintro (⟨u, hu, rfl⟩ | ⟨hy, hyb⟩)
      · refine ⟨1 / 2 + ε * (u - 1 / 2), ⟨?_, ?_⟩, by rw [hζinv]⟩ <;>
          nlinarith [hε.1, hε.2, hu.1, hu.2]
      · obtain ⟨h0, h1, h2⟩ := (hslot _ _).1 hy
        have ey : ∀ u, 1 / 2 + ε * (u - 1 / 2) = y 2 →
            (!₂[((k.succAbove p : ℕ) : ℝ) + 1, 0, 1 / 2 + ε * (u - 1 / 2)] : V) = y := fun u e => by
          rw [e]
          ext i
          fin_cases i <;> simp [h0, h1]
        refine ⟨y 2, h2, ?_⟩
        rw [hline _ fun hu => hyb ?_]
        · exact ey _ (hζz _)
        · refine ⟨BraidWord.strand ([] : BraidWord (N + 2)) p (ζ (y 2)),
            strand_mem_slotBox _ _ hu, ?_⟩
          rw [BraidWord.strand_nil, hν]
          conv_rhs => rw [← ey _ (hζz _)]
          simp [bandMap, hfp, hhp]
  have hins : IsInsertion obst' (BraidGroup.ofWord cw) X' := by
    refine ⟨cw, Λ.trans Ψ, rfl, fun y hy => trans_eq_self hΛout (fun y hy => hΨout y ?_) hy,
      fun _ => rfl, fun q hq => ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact hy (hνbox hu)
    rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩
    · exact hk
    rw [hp, hXo p ((mem_extend_obstacles p).1 hq)]
    refine Subset.antisymm (union_subset ?_ sdiff_subset) fun y hy => ?_
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hu
      rw [hslot, BraidWord.strand_nil]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hν, bandMap, hfp, hhp] <;>
        nlinarith [hε.1, hε.2, hz.1, hz.2]
    · by_cases hyb : y ∈ ν '' slotBox (N + 2)
      · obtain ⟨u, hu, rfl⟩ := hyb
        obtain ⟨h0, h1, -⟩ := (hslot _ _).1 hy
        simp [hν, bandMap] at h0 h1
        have hu0 : u 0 = (p : ℕ) + 1 := hf.injective (h0.trans (hfp p).symm)
        rw [h0, hhp, add_zero] at h1
        refine Or.inl ⟨u, ⟨u 2, hu.2.2, ?_⟩, rfl⟩
        rw [BraidWord.strand_nil]
        ext i
        fin_cases i <;> simp [hu0, (mul_eq_zero.1 h1).resolve_left hε.1.ne']
      · exact Or.inr ⟨hy, hyb⟩
  refine ⟨X', hins, hc.isPositiveEmbedding, hc.height, hc.fixed, hc.straight, ?_, ?_⟩
  · obtain ⟨-, -, -, -, hx, hout⟩ := hI
    have hB : (e ∘ bandMap f h ε) '' slotBox (N + 2) ⊆ e '' slotBox (N + 3) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, hνbox hu, rfl⟩
    have hγx : x.image \ (e ∘ bandMap f h ε) '' slotBox (N + 2) =
        γ.image \ (e ∘ bandMap f h ε) '' slotBox (N + 2) := by
      simp only [image, iUnion_sdiff]
      exact iUnion_congr fun i => (hout i).symm
    have hinj : Injective e := hc.isPositiveEmbedding.1.injective
    have hUX : (⋃ q ∉ obst', X' q) = ν '' (⋃ p ∉ d.obstacles, X p) ∪
        ((⋃ q ∉ obst', slot q) \ ν '' slotBox (N + 2)) := by
      ext y
      simp only [mem_iUnion, mem_union, Set.mem_sdiff, exists_prop, image_iUnion]
      constructor
      · rintro ⟨q, hq, hy⟩
        rcases Fin.eq_self_or_eq_succAbove k q with hqk | ⟨p, rfl⟩
        · subst hqk
          rw [hk] at hy
          refine Or.inr ⟨⟨q, hq, hy⟩, ?_⟩
          rintro ⟨u, hu, rfl⟩
          exact hνk u hu hy
        · rcases (hp p).subset hy with hy | ⟨hy, hyb⟩
          · exact Or.inl ⟨p, fun hm => hq ((mem_extend_obstacles p).2 hm), hy⟩
          · exact Or.inr ⟨⟨_, hq, hy⟩, hyb⟩
      · rintro (⟨p, hpo, hy⟩ | ⟨⟨q, hq, hy⟩, hyb⟩)
        · exact ⟨_, fun hm => hpo ((mem_extend_obstacles p).1 hm), (hp p).superset (Or.inl hy)⟩
        · rcases Fin.eq_self_or_eq_succAbove k q with rfl | ⟨p, rfl⟩
          · exact ⟨_, hq, hk.symm ▸ hy⟩
          · exact ⟨_, hq, (hp p).superset (Or.inr ⟨hy, hyb⟩)⟩
    have hbimg : (e ∘ bandMap f h ε) '' slotBox (N + 2) = e '' (ν '' slotBox (N + 2)) :=
      (image_image e ν _).symm
    rw [hUX, image_union, image_sdiff hinj, ← hc.straight, ← hbimg, inter_sdiff_right_comm, ← hγx,
      ← inter_sdiff_right_comm, show e '' (ν '' ⋃ p ∉ d.obstacles, X p) =
        (e ∘ bandMap f h ε) '' ⋃ p ∉ d.obstacles, X p from image_image e ν _, ← hx]
    ext y
    constructor
    · rintro ⟨h₁, h₂⟩
      by_cases h₃ : y ∈ (e ∘ bandMap f h ε) '' slotBox (N + 2)
      exacts [Or.inl ⟨h₁, h₃⟩, Or.inr ⟨⟨h₁, h₂⟩, h₃⟩]
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, -⟩)
      exacts [⟨h₁, hB h₂⟩, h₁]
  · intro i
    obtain ⟨-, -, -, -, -, hout⟩ := hI
    have hB : (e ∘ bandMap f h ε) '' slotBox (N + 2) ⊆ e '' slotBox (N + 3) := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨_, hνbox hu, rfl⟩
    have he := congrArg (· \ e '' slotBox (N + 3)) (hout i)
    simpa only [Set.sdiff_sdiff, union_eq_right.2 hB] using he

end Canon.SlabTangle
