/-
Helper lemmas for the infinite image of the quantum representations: the middle curves of the
picture with both pairs of turn-backs across the bridge, seen in the unwrapped chart round the
hole `0`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerCores
import Canon.Lemmas.Skein.TripleTwistFinger

/-!
# The cores of the picture with both pairs of turn-backs in the unwrapped chart

The link with the turn-backs both of `out`, `inn` and of `far`, `inn` across the bridge of the
standard handlebody is one strand `far` with a thin finger round the hole `0`.  The unwrapped
chart of the finger is the model chart of the bridge arm on the part of the box above the gap
of the zone `A`, and a tube chart round the hole `0` on the rest.  This file shows that a point
of the unwrapped region whose image is a point of a middle curve of the bands of that link lies
on the cores of the finger `Skein.Fibred.fingerCores`: in the box by
`Skein.TripleTwist.IsTripleSetting.cores_picAB_mem_fingerCores`, the part below the gap being
seen one period higher, and round the hole by `Surface.StandardModel.core_mem_tube_lines`.

## Main statement

* `Surface.StandardModel.mem_fingerCores_of_core`.
-/

open Set Function QuantumRep.InfiniteImage
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- **The cores of the picture in the unwrapped chart.**  In the setting of the full
twist of three strands across the bridge, with a tube chart `T` round the hole `0`, let `p` be a
point of the unwrapped region (heights between the two ends of the cut of the zone `A`), and
`x` its image: under the model chart of the bridge arm if `p 0 < a`, under the tube chart if
`p 1 < 2 s / 3`.  If `x` is a core point of the bands of the picture with both pairs of
turn-backs, then `p` lies on the cores of the finger. -/
theorem mem_fingerCores_of_core (hg : 2 ≤ g) {s a w δ : ℝ}
    (hs : s = 1 / (20 * (g : ℝ))) (ha : a = 1 / (12 * (g : ℝ)))
    (hws : 32 * w ≤ s) (hwa : 560 * w ≤ 3 * a) (hδ : a < δ) (hδ' : δ ≤ 1 / (10 * g))
    {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)} {O : Set U}
    {β : Fin 3 → ℝ × ℝ → U}
    (hS : IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β s w δ)
    (hc : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
      (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p)
    (hcore : ∀ (i : Fin 3) (x : ℝ), ∃ σ : ℝ, (β i (x, 0) : EuclideanSpace ℝ (Fin 3)) =
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)) (σ, 0),
          tripleLevel g i))))
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hTper : ∀ p, T (p + EuclideanSpace.single 0 (2 / (5 * (g : ℝ)))) = T p)
    (hTbox : ∀ p ∈ bridgeTube g, |p 0| ≤ 1 / (10 * g) → T p = bridgeModelChart g p)
    (hTinj : ∀ p ∈ bridgeTube g, ∀ q ∈ bridgeTube g, T p = T q →
      ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))))
    (hTglue : ∀ p ∈ bridgeTube g, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ 1 / (10 * g) →
      |q 1| ≤ 1 / (5 * g) → T p = bridgeModelChart g q →
      ∃ k : ℤ, p = q + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))))
    (hTside : ∀ p ∈ bridgeTube g, T p 0 < neckCentre g + 1 / (30 * g))
    (hTout : T '' {p | p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0} =
      range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 0) (bulge (tripleSide 0) (tripleInner g 0) (tripleNear g w 0))
          (bulge (tripleSide 0) (tripleOuter g 0) (tripleFar g w 0)) (σ, 0),
          tripleLevel g 0))))
    (hTinn : T '' {p | p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))} =
      range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 1) (bulge (tripleSide 1) (tripleInner g 1) (tripleNear g w 1))
          (bulge (tripleSide 1) (tripleOuter g 1) (tripleFar g w 1)) (σ, 0),
          tripleLevel g 1))))
    {n₄ : ℕ} {β₄ : Fin n₄ → ℝ × ℝ → U}
    (hcores : ∀ x : U, (∃ i t, β₄ i (t, 0) = x) ↔
        ((∃ i t, β i (t, 0) = x) ∧ x ∉ c '' (tubeA s a ∪ tubeB s a)) ∨
          x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) ∨
          x ∈ c '' (aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp0 : -(a / 2) + 8 * w < p 0)
    (hp0' : p 0 < 8 * s - a / 2 - 8 * w) (hp1 : -(10 * s / 3) < p 1) (hp1' : p 1 < 4 * s)
    (hp2 : -s < p 2) (hp2' : p 2 < 5 * s) {x : U}
    (hx : (p 0 < a ∧ (x : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p) ∨
      (p 1 < 2 * s / 3 ∧ (x : EuclideanSpace ℝ (Fin 3)) = T p))
    (h : ∃ i t, β₄ i (t, 0) = x) :
    p ∈ Fibred.fingerCores s (2 * w) a (8 * s) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hs0 : 0 < s := hS.s_pos
  have hw0 : 0 < w := hS.w_pos
  -- the constants in terms of `s`
  have ea : a = 5 * s / 3 := by rw [ha, hs]; field_simp; norm_num
  have e2 : 1 / (10 * (g : ℝ)) = 2 * s := by rw [hs]; field_simp; norm_num
  have e4 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hs]; field_simp; norm_num
  have e8 : 2 / (5 * (g : ℝ)) = 8 * s := by rw [hs]; field_simp; norm_num
  have e3 : 3 / (20 * (g : ℝ)) = 3 * s := by rw [hs]; field_simp
  have e6 : 1 / (6 * (g : ℝ)) = 10 * s / 3 := by rw [hs]; field_simp; norm_num
  have e30 : 1 / (30 * (g : ℝ)) = 2 * s / 3 := by rw [hs]; field_simp; norm_num
  have e100 : 1 / (100 * (g : ℝ)) = s / 5 := by rw [hs]; field_simp; norm_num
  rw [e2] at hδ' hTbox hTglue
  rw [e4] at hTglue
  rw [e8] at hTper hTglue
  have ha0 : 0 < a := by rw [ea]; positivity
  -- points of the cylinder
  have hcyl : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| ≤ δ → |q 1| ≤ 4 * s → |q 2| ≤ 5 * s →
      q ∈ cyl (Icc (-δ) δ) (16 * s) := fun q h0 h1 h2 => by
    refine ⟨abs_le.1 h0, ?_⟩
    have h3 := Complex.norm_le_abs_re_add_abs_im (cx q)
    have h4 : |(cx q).re| = |q 1| := rfl
    have h5 : |(cx q).im| = |q 2| := rfl
    linarith
  -- a point of the cylinder with the image `x` under the model chart
  have key : ∀ q ∈ cyl (Icc (-δ) δ) (16 * s),
      (x : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g q →
      (-(a / 2) + 8 * w < q 0 → q ∈ Fibred.fingerCores s (2 * w) a (8 * s)) ∧
        (q 0 < -(a / 2) - 8 * w →
          q + EuclideanSpace.single 0 (8 * s) ∈ Fibred.fingerCores s (2 * w) a (8 * s)) :=
    fun q hq hxq => by
      have hcq : c q = x := Subtype.ext ((hc q (hS.subset hq)).trans hxq.symm)
      exact hS.cores_picAB_mem_fingerCores ha0 hδ hws hwa (by linarith) hcores hq
        (by rw [hcq]; exact h)
  have hp1a : |p 1| ≤ 4 * s := abs_le.2 ⟨by linarith, hp1'.le⟩
  have hp2a : |p 2| ≤ 5 * s := abs_le.2 ⟨by linarith, hp2'.le⟩
  rcases hx with ⟨hpa, hxp⟩ | ⟨hp23, hxT⟩
  · -- the part of the box above the gap of the zone `A`
    exact (key p (hcyl p (abs_le.2 ⟨by linarith, by linarith⟩) hp1a hp2a) hxp).1 hp0
  have hpT : p ∈ bridgeTube g := by
    show -(1 / (6 * (g : ℝ))) < p 1 ∧ p 1 < 1 / (30 * (g : ℝ))
    rw [e6, e30]
    exact ⟨hp1, hp23⟩
  rcases le_or_gt (p 0) δ with hlo | hlo
  · -- the lower end of the tube chart, in the box
    have hp0a : |p 0| ≤ δ := abs_le.2 ⟨by linarith, hlo⟩
    have hxp : (x : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p :=
      hxT.trans (hTbox p hpT (hp0a.trans hδ'))
    exact (key p (hcyl p hp0a hp1a hp2a) hxp).1 hp0
  rcases le_or_gt (8 * s - δ) (p 0) with hhi | hhi
  · -- the upper end of the tube chart: the part of the box below the gap, one period higher
    set p' : EuclideanSpace ℝ (Fin 3) := p - EuclideanSpace.single 0 (8 * s) with hp'
    have hpp' : p' + EuclideanSpace.single 0 (8 * s) = p := sub_add_cancel _ _
    have e0 : p' 0 = p 0 - 8 * s := by simp [hp']
    have e1 : p' 1 = p 1 := by simp [hp']
    have e2' : p' 2 = p 2 := by simp [hp']
    have hp'T : p' ∈ bridgeTube g := by
      show -(1 / (6 * (g : ℝ))) < p' 1 ∧ p' 1 < 1 / (30 * (g : ℝ))
      rw [e1]
      exact hpT
    have hp0a : |p' 0| ≤ δ := by
      rw [e0]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hxp : (x : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p' := by
      rw [hxT, ← hpp', hTper p']
      exact hTbox p' hp'T (hp0a.trans hδ')
    have h1 := (key p' (hcyl p' hp0a (by rw [e1]; exact hp1a) (by rw [e2']; exact hp2a)) hxp).2
      (by rw [e0]; linarith)
    rwa [hpp'] at h1
  -- the way round the hole
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by rw [e100]; linarith
  -- the image of a point of the turn-backs is not seen at these heights
  have hcap : ∀ q : EuclideanSpace ℝ (Fin 3), q ∈ cyl (Icc (-δ) δ) (16 * s) →
      |q 0| ≤ 7 * a / 8 → |q 1| ≤ 3 * s → c q = x → False := fun q hq h0 h1 hqx => by
    have hTq : T p = bridgeModelChart g q := by
      rw [← hxT, ← hqx]
      exact hc q (hS.subset hq)
    obtain ⟨k, hk⟩ := hTglue p hpT q (by linarith) (by linarith) hTq
    have hk0 : p 0 = q 0 + k * (8 * s) := by
      rw [hk]
      simp
    have hq0 := abs_le.1 h0
    rcases le_or_gt k 0 with hk' | hk'
    · have h2 : (k : ℝ) ≤ 0 := by exact_mod_cast hk'
      have h3 : (k : ℝ) * (8 * s) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (by positivity)
      linarith
    · have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk'
      have h3 : 1 * (8 * s) ≤ (k : ℝ) * (8 * s) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      linarith
  have hμh : 8 * (2 * w) ≤ 5 * s / 2 := by linarith
  rcases (hcores x).1 h with ⟨⟨i, t, hb⟩, -⟩ | ⟨-, ⟨q, hq, rfl⟩, hqx⟩ | ⟨-, ⟨q, hq, rfl⟩, hqx⟩
  · -- a core point of the three bands: the lines `out` and `inn`
    have hβT : (β i (t, 0) : EuclideanSpace ℝ (Fin 3)) = T p :=
      (congrArg Subtype.val hb).trans hxT
    rcases core_mem_tube_lines hg0 hw0 hw100 hcore hTinj hTside hTout hTinn hpT hβT with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [e3] at h1
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2, by linarith, by linarith⟩)))
    · rw [e4] at h2
      refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2, ?_, by linarith, by linarith⟩))))
      rw [abs_of_pos (by linarith)]
      linarith
  · -- a point of the centre lines of the turn-backs of the zone `A`
    have hqA : aff (-(a / 2)) (midA s) (exp (tilt * I)) q ∈ tubeA s a :=
      capA_subset_tubeA hw0 hws
        (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) ⟨q, hq, rfl⟩)
    have hq1 := abs_le.1 (TwoStrand.abs_le_of_mem_turnBackCores (by linarith) hμh hq)
    have hq0 := abs_le.1 hq.2.2.1
    refine (hcap _ (tubeA_subset_cyl hs0.le ha0.le hδ.le hqA) ?_ ?_ hqx).elim
    · rw [aff_apply_zero]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [aff_midA_eq s a hq.1]
      show |-(3 * s / 2) + 3 / 5 * q 1| ≤ 3 * s
      exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- a point of the centre lines of the turn-backs of the zone `B`
    have hqB : aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) q ∈ tubeB s a :=
      capB_subset_tubeB hw0 hws
        (image_mono (TwoStrand.turnBackCores_subset (by linarith) le_rfl) ⟨q, hq, rfl⟩)
    have hq1 := abs_le.1 (TwoStrand.abs_le_of_mem_turnBackCores (by linarith) hμh hq)
    have hq0 := abs_le.1 hq.2.2.1
    refine (hcap _ (tubeB_subset_cyl hs0.le ha0.le hδ.le hqB) ?_ ?_ hqx).elim
    · rw [aff_apply_zero]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [aff_midB_eq s a hq.1]
      show |3 * s / 2 + 3 / 5 * q 1| ≤ 3 * s
      exact abs_le.2 ⟨by linarith, by linarith⟩

end Surface.StandardModel
