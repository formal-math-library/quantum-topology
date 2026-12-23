import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ResidueSplit

/-!
# The residue of a framed link with a small copy of another beside it

A framed link and a scaled copy of another one on the far side of a plane have the sum of the
residues.

## Main results

* `Canon.SpatialFramedLink.HasRokhlinResidue.join_moved`
* `Canon.SpatialFramedLink.IsFlat.join_moved`
-/

noncomputable section

open Function Set
open scoped ContDiff

namespace Canon.SpatialFramedLink

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {A B : SpatialFramedLink} {a : ℝ} {p : E3} {L : ℝ}

/-- A link and a scaled copy of another beyond a plane are isotopic to translates of the two on
the two sides of the plane through the origin. -/
theorem exists_isIsotopicVia_join_moved (ha : 0 < a) (h : A.IsApart (B.moved ha.ne' p))
    (hA : ∀ i t, A.curve i t 0 < L) (hB : ∀ j t, L < p 0 + a * B.curve j t 0) :
    ∃ (c d : E3) (h' : (A.moved one_ne_zero c).IsApart (B.moved one_ne_zero d)),
      (∀ i t, (A.moved one_ne_zero c).curve i t 0 < 0) ∧
      (∀ j t, 0 < (B.moved one_ne_zero d).curve j t 0) ∧
      ((A.moved one_ne_zero c).join (B.moved one_ne_zero d) h').IsIsotopicVia
        (A.join (B.moved ha.ne' p) h) (Equiv.refl _) := by
  obtain ⟨R, hR⟩ := B.exists_norm_curve_le
  set q : ℝ := |R| + 1 with hq
  have hqB : ∀ j t, 0 < q + B.curve j t 0 := fun j t => by
    have := (PiLp.norm_apply_le (p := 2) (B.curve j t) 0).trans (hR j t)
    rw [Real.norm_eq_abs] at this
    linarith [(abs_le.1 this).1, le_abs_self R]
  set σ := Real.smoothTransition
  let s : ℝ → ℝ := fun u => σ u
  let α : ℝ → ℝ := fun u => 1 - s u + s u * a
  have hs : ∀ u, 0 ≤ s u ∧ s u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hα : ∀ u, 0 < α u := fun u => by
    rcases eq_or_lt_of_le (hs u).1 with e | e
    · simp [α, ← e]
    · have := mul_pos e ha
      simp only [α]
      linarith [(hs u).2]
  let c : ℝ → E3 := fun u => EuclideanSpace.single 0 ((1 - s u) * -L)
  let d : ℝ → E3 := fun u => (1 - s u) • EuclideanSpace.single 0 q + s u • p
  let MA : ℝ → SpatialFramedLink := fun u => A.moved one_ne_zero (c u)
  let MB : ℝ → SpatialFramedLink := fun u => B.moved (hα u).ne' (d u)
  have hl : ∀ u i t, (MA u).curve i t 0 < s u * L := fun u i t => by
    simp [MA, moved, c]
    linarith [hA i t, mul_comm L (s u)]
  have hr : ∀ u j t, s u * L < (MB u).curve j t 0 := fun u j t => by
    simp [MB, moved, d, α]
    rcases eq_or_lt_of_le (hs u).1 with e | e
    · simpa [← e] using hqB j t
    · nlinarith [mul_lt_mul_of_pos_left (hB j t) e,
        mul_nonneg (sub_nonneg.2 (hs u).2) (hqB j t).le]
  have hap : ∀ u, (MA u).IsApart (MB u) := fun u i j t t' e =>
    lt_asymm (hl u i t) (e ▸ hr u j t')
  have h0 : s 0 = 0 := Real.smoothTransition.zero
  have h' : (A.moved one_ne_zero (c 0)).IsApart (B.moved one_ne_zero (d 0)) := fun i j t t' e =>
    by
    have h₁ := hl 0 i t
    have h₂ : s 0 * L < (B.moved one_ne_zero (d 0)).curve j t' 0 := by
      simpa [MB, moved, α, h0] using hr 0 j t'
    exact lt_asymm h₁ (e ▸ h₂)
  refine ⟨c 0, d 0, h', fun i t => by simpa [MA, h0] using hl 0 i t,
    fun j t => by simpa [MB, moved, α, h0] using hr 0 j t, ?_⟩
  let M : ℝ → SpatialFramedLink := fun u => (MA u).join (MB u) (hap u)
  refine isIsotopicVia_of_family (F := (A.moved one_ne_zero (c 0)).join _ h')
    (G := A.join (B.moved ha.ne' p) h) (Equiv.refl _)
    (H := fun i u => (M u).curve i) (W := fun i u => (M u).framing i)
    (fun i => ?_) (fun i => ?_) (fun i u => (M u).periodic i)
    (fun i u => (M u).deriv_ne_zero i) (fun u => (M u).eq_imp) (fun i u => (M u).isFraming i)
    (fun i => ?_) (fun i => ?_) (fun i => ?_) (fun i => ?_) <;>
    induction i using Fin.addCases with
    | left k => ?_
    | right k => ?_
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_left ..)).mpr ?_
    refine ContDiff.add ?_ (((A.smooth k).comp contDiff_snd).const_smul (1 : ℝ))
    rw [show (fun x : ℝ × ℝ => c x.1) = fun x => ((1 - σ x.1) * -L) •
      (EuclideanSpace.single 0 1 : E3) from funext fun x => by
        ext l; fin_cases l <;> simp [c, s]]
    exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_const).smul contDiff_const
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_right ..)).mpr ?_
    have hσ : ContDiff ℝ ∞ fun x : ℝ × ℝ => σ x.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (((contDiff_const.sub hσ).smul contDiff_const).add (hσ.smul contDiff_const)).add
      (((contDiff_const.sub hσ).add (hσ.mul contDiff_const)).smul
        ((B.smooth k).comp contDiff_snd))
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_left ..)).mpr ?_
    exact (A.isFraming k).smooth.comp contDiff_snd
  · refine (congrArg (fun f => ContDiff ℝ ∞ (uncurry f)) (funext fun u => Fin.append_right ..)).mpr ?_
    exact (B.isFraming k).smooth.comp contDiff_snd
  · exact (Fin.append_left ..).trans (Fin.append_left ..).symm
  · refine (Fin.append_right ..).trans (Eq.trans ?_ (Fin.append_right ..).symm)
    funext t
    simp [MB, moved, α, h0]
  · exact (Fin.append_left ..).trans (Fin.append_left ..).symm
  · exact (Fin.append_right ..).trans (Fin.append_right ..).symm
  · refine (Fin.append_left ..).trans (Eq.trans ?_ (Fin.append_left ..).symm)
    funext t
    simp [MA, moved, c, s, σ]
  · refine (Fin.append_right ..).trans (Eq.trans ?_ (Fin.append_right ..).symm)
    funext t
    simp [MB, moved, d, α, s, σ]
  · exact (Fin.append_left ..).trans (Fin.append_left ..).symm
  · exact (Fin.append_right ..).trans (Fin.append_right ..).symm

/-- A link and a scaled copy of another beyond a plane have the sum of the residues. -/
theorem HasRokhlinResidue.join_moved {CA : Finset (Fin A.numComponents)}
    {CB : Finset (Fin B.numComponents)} {mA mB : ZMod 16} (rA : A.HasRokhlinResidue CA mA)
    (rB : B.HasRokhlinResidue CB mB) (ha : 0 < a) (h : A.IsApart (B.moved ha.ne' p))
    (hA : ∀ i t, A.curve i t 0 < L) (hB : ∀ j t, L < p 0 + a * B.curve j t 0) :
    (A.join (B.moved ha.ne' p) h).HasRokhlinResidue
      ((CA.disjSum CB).map (joinEquiv h).toEmbedding) (mA + mB) := by
  obtain ⟨c, d, h', hl, hr, hiso⟩ := exists_isIsotopicVia_join_moved ha h hA hB
  have rA' : (A.moved one_ne_zero c).HasRokhlinResidue CA mA := by
    refine (congrArg (fun S => (A.moved one_ne_zero c).HasRokhlinResidue S mA) ?_).mp
      (rA.of_isIsotopicVia (A.isIsotopicVia_moved c))
    exact Finset.map_refl
  have rB' : (B.moved one_ne_zero d).HasRokhlinResidue CB mB := by
    refine (congrArg (fun S => (B.moved one_ne_zero d).HasRokhlinResidue S mB) ?_).mp
      (rB.of_isIsotopicVia (B.isIsotopicVia_moved d))
    exact Finset.map_refl
  refine (congrArg (fun S => (A.join (B.moved ha.ne' p) h).HasRokhlinResidue S (mA + mB)) ?_).mp
    ((rA'.join rB' h' hl hr).of_isIsotopicVia hiso)
  exact Finset.map_refl

/-- A flat link and a scaled copy of a flat one beyond a plane form a flat link. -/
theorem IsFlat.join_moved (hFA : A.IsFlat) (hFB : B.IsFlat) (ha : 0 < a)
    (h : A.IsApart (B.moved ha.ne' p)) (hA : ∀ i t, A.curve i t 0 < L)
    (hB : ∀ j t, L < p 0 + a * B.curve j t 0) : (A.join (B.moved ha.ne' p) h).IsFlat := by
  obtain ⟨c, d, h', hl, hr, hiso⟩ := exists_isIsotopicVia_join_moved ha h hA hB
  exact ((hFA.of_isIsotopic (A.isIsotopic_moved c)).join (hFB.of_isIsotopic (B.isIsotopic_moved d))
    h' hl hr).of_isIsotopic ⟨_, hiso⟩

end Canon.SpatialFramedLink

end
