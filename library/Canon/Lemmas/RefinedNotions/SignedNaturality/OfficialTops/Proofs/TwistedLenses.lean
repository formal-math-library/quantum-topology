/-
Signed counts of discs from the top of a band pair before and after a twist.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.DiagramSystems
import Canon.Lemmas.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.SignRule
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.LensTurns
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialTops.Proofs.OddLenses
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.LoopTwists

/-!
# Twisted counts in lenses

Let a map of the surface to the circle wind oddly round one of the lower circles of a band pair.
Then its character tells the two lenses of that band apart.  So some signed number of discs from the
top point is changed by the twist, even modulo four: the two counts of discs from the top point
cannot both vanish.

## Main results

* `RefinedNotions.SignedNaturality.not_four_dvd_sub_of_lenses`: the two lenses of a band.
* `RefinedNotions.SignedNaturality.disc_classTwist_eq_iff`: the characters of the two lenses.
* `RefinedNotions.SignedNaturality.holdsForGenericPath_not_four_dvd`: the counts before and after.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Isotopy Bruschlinsky
open FloerTheory.AbsoluteGrading FurtherProofs.FloerNaturality
open FloerAnalysis.Degeneration (Disc Cls)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Units before and after a twist have sums that differ modulo four, if the twist changes an odd
number of them. -/
theorem not_four_dvd_finsum_sub {T : Type*} [Finite T] {s : T → ℤ} (hs : ∀ t, IsUnit (s t))
    {χ : T → ℤˣ} (h : Odd (Nat.card {t // χ t = -1})) :
    ¬ (4 : ℤ) ∣ ∑ᶠ t, s t - ∑ᶠ t, χ t * s t := by
  classical
  have := Fintype.ofFinite T
  have e : ∀ t, s t - χ t * s t = 2 * if χ t = -1 then s t else 0 := fun t => by
    rcases Int.units_eq_one_or (χ t) with hχ | hχ <;> simp [hχ, two_mul]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun t _ => e t, ← Finset.mul_sum]
  intro h4
  have h2 : (2 : ℤ) ∣ ∑ t, if χ t = -1 then s t else 0 := by omega
  rw [← Nat.not_even_iff_odd, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  refine h ((ZMod.natCast_eq_zero_iff_even).1 ?_)
  rw [← (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2, Finset.natCast_card_filter, Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rcases Int.isUnit_iff.1 (hs t) with h1 | h1 <;> simp [h1]
  · simp

/-- **A twist that tells two lenses apart** changes the signed number of discs in them, even modulo
four, when each of the two has an odd number of discs. -/
theorem not_four_dvd_sub_of_lenses {D : PointedDiagram} {σ : SignRule D.Surface D.d}
    {χ : ClassCharacter D.Surface D.d} {m : Fin D.k}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {θ y : D.Generator} {f : Bool → D.Surface → ℤ}
    (hσ : ∀ t : Disc D.lower D.upper J θ y, IsUnit (σ.disc t))
    (hχ : ∀ {φ φ' : Cls D.lower D.upper θ y} {s s' : Bool},
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (f s) →
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' (f s') →
        (χ.disc φ = χ.disc φ' ↔ s = s'))
    (hy : ∀ t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0, ∃ s : Bool,
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1 (f s))
    (hodd : ∀ s, Odd (Nat.card {t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0 //
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1 (f s)})) :
    ¬ (4 : ℤ) ∣ σ.discCount (D.w m) J θ y - (σ.twist χ).discCount (D.w m) J θ y := by
  have hfin := fun s => Nat.finite_of_card_ne_zero (hodd s).pos.ne'
  obtain ⟨t₀, ht₀⟩ := (Nat.card_pos_iff.1 (hodd true).pos).1
  have hdom : ∀ (t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) s,
      χ.disc t.1.1.1 = (if s = true then (1 : ℤˣ) else -1) * χ.disc t₀.1.1.1 ↔
        FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1 (f s) := fun t s => by
    obtain ⟨r, hr⟩ := hy t
    have h1 := hχ hr ht₀
    rw [show FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1 (f s) ↔ r = s from
      ⟨fun hs => (hχ hr hs).1 rfl, fun hs => hs ▸ hr⟩]
    cases s
    · rw [if_neg Bool.false_ne_true, neg_one_mul, Int.units_ne_iff_eq_neg.symm, ne_eq, h1,
        Bool.not_eq_true]
    · rw [if_pos rfl, one_mul, h1]
  obtain ⟨s, hs⟩ : ∃ s : Bool, (if s = true then (1 : ℤˣ) else -1) * χ.disc t₀.1.1.1 = -1 := by
    rcases Int.units_eq_one_or (χ.disc t₀.1.1.1) with e | e
    · exact ⟨false, by simp [e]⟩
    · exact ⟨true, by simp [e]⟩
  have : Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0) :=
    .of_surjective (fun t : (s : Bool) × {t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y
      0 // FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1.1 (f s)} => t.2.1)
        fun t => (hy t).elim fun s hs => ⟨⟨s, t, hs⟩, rfl⟩
  have hodd' := hodd s
  simp_rw [← hdom, hs] at hodd'
  have key : ¬ (4 : ℤ) ∣ _ := not_four_dvd_finsum_sub
    (s := fun t : DiscLevels.LevelDisc D.lower D.upper (D.w m) J θ y 0 => σ.disc t.1)
    (fun t => hσ t.1) hodd'
  exact key

section Lenses

variable {D : PointedDiagram} {ι : Type*} {G : ι → ℝ × ℝ → D.Surface}
  (h : IsLensFamily (curveUnion (range ∘ D.lower)) (curveUnion (range ∘ D.upper)) G) {i : ι}
include h

/-- The values of the lenses of a band at two of its points. -/
theorem indicator_lens (s : Bool) :
    (bandLenses (G i) s).indicator (1 : D.Surface → ℤ) (G i (π / 2, -(1 / 8))) = 0 ∧
      (bandLenses (G i) s).indicator (1 : D.Surface → ℤ) (G i (π / 2, 1 / 8)) =
        if s = true then 1 else 0 := by
  have hπ := Real.pi_pos
  have key : ∀ t : ℝ, |t| < 1 → G i (π / 2, t) ∈ bandLenses (G i) s → s = true ∧ 0 < t := by
    intro t ht hx
    cases s with
    | true =>
      obtain ⟨p, hp, he⟩ := hx
      have hp1 := (abs_snd_lt_of_mem_lensModel hp).trans (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨rfl, hp.2.1.trans_eq ((h.isBand i).injective _ _ hp1 ht he).1⟩
    | false =>
      obtain ⟨p, hp, he⟩ := hx
      have hp1 := (abs_snd_lt_of_mem_lensModel hp).trans (by norm_num : (1 / 2 : ℝ) < 1)
      rw [← abs_neg] at hp1
      obtain ⟨-, n, hn⟩ := (h.isBand i).injective _ _ hp1 ht he
      have h1 := hp.1.1
      have h2 := hp.1.2
      exfalso
      simp only at hn
      have h3 : (0 : ℝ) < n := by nlinarith
      have h4 : (n : ℝ) < 1 := by nlinarith
      have h5 : 0 < n := by exact_mod_cast h3
      have h6 : n < 1 := by exact_mod_cast h4
      omega
  refine ⟨indicator_of_notMem (fun hx => ?_) _, ?_⟩
  · have := (key _ (by norm_num [abs_lt]) hx).2
    norm_num at this
  · split_ifs with hs
    · subst hs
      exact indicator_of_mem (mem_image_of_mem _ (show (π / 2, 1 / 8) ∈ lensModel from
        ⟨⟨by positivity, by linarith⟩, by norm_num, by norm_num [lensHeight]⟩)) _
    · exact indicator_of_notMem (fun hx => hs (key _ (by norm_num [abs_lt]) hx).1) _

variable {k : Fin D.d} (hi : range (D.lower k) = range fun u => G i (u, 0))
include hi

/-- The lenses of a band do not jump across other lower circles than its core. -/
theorem hasJump_lens {l : Fin D.d} (hl : l ≠ k) (s : Bool) (t : ℝ) :
    HasJump ((bandLenses (G i) s).indicator (1 : D.Surface → ℤ)) (D.lower l) t 0 := by
  have := D.isOfType.t2Space
  refine Surgery.hasJump_zero (C := closure (bandLenses (G i) s)) isClosed_closure
    (fun u hu v hv => ?_) fun hm => ?_
  · rw [indicator_of_notMem fun h => hu (subset_closure h), indicator_of_notMem fun h =>
      connectedComponentIn_subset _ _ hv (subset_closure h)]
  · obtain ⟨p, hp, e⟩ : ∃ p : ℝ × ℝ, |p.2| ≤ 1 / 2 ∧ G i p = D.lower l (Circle.exp t) := by
      cases s with
      | true =>
        obtain ⟨p, hp, e⟩ := (h.isBand i).closure_lens.le hm
        have := (closure_lensModel_subset hp).2
        exact ⟨p, abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩, e⟩
      | false =>
        obtain ⟨p, hp, e⟩ := (h.isBand i).flipBand.closure_lens.le hm
        have := (closure_lensModel_subset hp).2
        exact ⟨(p.1 + π, -p.2), abs_le.2 ⟨by linarith [this.2], by linarith [this.1]⟩, e⟩
    have h0 := (h.mem_lower_iff i p hp).1 (e ▸ mem_iUnion.2 ⟨l, mem_range_self _⟩)
    refine disjoint_left.1 (D.lower_disjoint hl) ⟨_, e.symm⟩ ?_
    rw [hi, ← h0]
    exact ⟨p.1, rfl⟩

variable (hk : D.k = 1)
  (hw : circleSum D.lower D.isCurveFamily_lower.continuous (Pi.single k 1) ∈
    windingSpan (range (range ∘ D.upper)))
  {W : C(D.Surface, Circle)} {B : Set (Fin D.d → Circle → D.Surface)} (hl : D.lower ∈ B)
  (hu : D.upper ∉ B) (hW : Odd (degree ⟨D.lower k, D.isCurveFamily_lower.continuous k⟩ (cls W)))
include hk hw hl hu hW

/-- **A map that winds oddly round a circle tells the two lenses apart.** -/
theorem disc_classTwist_eq_iff {x y : D.Generator} {φ φ' : Cls D.lower D.upper x y} {s s' : Bool}
    (hφ : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ
      ((bandLenses (G i) s).indicator 1))
    (hφ' : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ'
      ((bandLenses (G i) s').indicator 1)) :
    (classTwist W B).disc φ = (classTwist W B).disc φ' ↔ s = s' := by
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have hab := D.crosses
  obtain ⟨J, hJ⟩ := exists_turnFactor h hi
  have hodd : Odd J := by
    have hg : D.genus = D.d := by
      have := D.d_add_one
      omega
    let m : Fin D.k := ⟨0, by omega⟩
    obtain ⟨φ₀, f₀, hf₀, hp₀⟩ := exists_loop_hasTurns (hg ▸ D.isOfType)
      (isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_lower D) m)
      (isAttachingFamily_of_isDiagramFamily hk (isDiagramFamily_upper D) m) hab x hw
    have := hJ hf₀ hp₀
    rw [Pi.single_eq_same] at this
    exact (Int.odd_mul.1 (this ▸ odd_one)).2
  -- the loop of the two discs and its turns
  obtain ⟨ψ, hψ, -, hd, -⟩ := exists_inverse_class ha hb hab x.2 y.2 φ'
  have hg := isDomain_juxtapose x.2 y.2 x.2 hφ (hd _ hφ')
  obtain ⟨p, -, hp, -⟩ := exists_hasTurns ha hb hg
  have e := disc_classTwist_eq_of_hasTurns ha hb hab hg hp W hl hu
  rw [(classTwist W B).disc_juxtapose φ ψ,
    sign_eq_of_juxtapose (χ := fun {x y} => (classTwist W B).disc (x := x) (x' := y))
      (classTwist W B).disc_juxtapose hψ, circleSum_cls] at e
  have hv : p k = ((if s' = true then 1 else 0) - if s = true then 1 else 0) * J := by
    obtain ⟨h1, h2⟩ := indicator_lens h (i := i) s
    obtain ⟨h3, h4⟩ := indicator_lens h (i := i) s'
    rw [hJ hg hp]
    simp only [Pi.add_apply, Pi.neg_apply, h1, h2, h3, h4]
    ring
  have hv' : ∀ l, l ≠ k → p l = 0 := fun l hlk => by
    obtain ⟨t, ht⟩ := DomainDetermines.exists_angle_notMem ha hb hab l
    have := (hasJump_lens h hi hlk s t).sub (hasJump_lens h hi hlk s' t)
    rw [sub_self, sub_eq_add_neg] at this
    exact (hp l t ht).unique this
  rw [Finset.sum_eq_single k (fun l _ hlk => by rw [hv' l hlk, zero_mul])
    fun hi => (hi (Finset.mem_univ k)).elim, hv] at e
  rw [degree_cls] at hW
  constructor
  · intro he
    by_contra hs
    rw [he, Int.units_mul_self, eq_comm, Int.negOnePow_eq_one_iff, ← Int.not_odd_iff_even] at e
    refine e (.mul (.mul ?_ hodd) hW)
    cases s <;> cases s' <;> simp_all
  · rintro rfl
    rw [sub_self, zero_mul, zero_mul, Int.negOnePow_zero] at e
    exact (mul_eq_one_iff_eq_inv.1 e).trans (Int.units_inv_eq_self _)

end Lenses

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} (h : IsBandPair D G) (hk : D.k = 1)
  (hw : windingSpan (range (range ∘ D.lower)) ≤ windingSpan (range (range ∘ D.upper)))
  {W : C(D.Surface, Circle)} {B : Set (Fin D.d → Circle → D.Surface)} (hl : D.lower ∈ B)
  (hu : D.upper ∉ B) {i : Fin D.d}
  (hW : Odd (degree ⟨D.lower i, D.isCurveFamily_lower.continuous i⟩ (cls W)))
include h hk hw hl hu hW

/-- **The twist changes a number of discs from the top**, even modulo four. -/
theorem holdsForGenericPath_not_four_dvd (m : Fin D.k) (A : AnalyticData D) {θ : D.Generator}
    (hθ : θ.1 = SymmetricProductSpace.mk fun k => G k (0, 0)) (σ : SignRule D.Surface D.d) :
    A.HoldsForGenericPath fun J => A.IsPath J →
      (∀ {x y : D.Generator} (t : Disc D.lower D.upper J x y), IsUnit (σ.disc t)) →
        ∃ y : D.Generator, Nonempty (Cls D.lower D.upper θ y) ∧
          ¬ (4 : ℤ) ∣ σ.discCount (D.w m) J θ y -
            (σ.twist (classTwist W B)).discCount (D.w m) J θ y := by
  have hdisc := fun {y : D.Generator} {φ φ' : Cls D.lower D.upper θ y} {s s' : Bool} =>
    disc_classTwist_eq_iff h.isLensFamily (h.lower i) hk (hw (circleSum_mem_windingSpan
      (fun k => (D.lower_isSmoothEmbedding k).isEmbedding) _)) hl hu hW (φ := φ) (φ' := φ') (s := s)
        (s' := s')
  obtain ⟨U, hU, hd, key⟩ := holdsForGenericPath_odd_lenses h hk m A hθ i
  refine ⟨U, hU, hd, fun J hJ hp hσ => ?_⟩
  obtain ⟨y, hy, hlens⟩ := key J hJ hp
  exact ⟨y, (hlens true).1.nonempty, not_four_dvd_sub_of_lenses hσ hdisc hy fun s => (hlens s).2⟩

end RefinedNotions.SignedNaturality
