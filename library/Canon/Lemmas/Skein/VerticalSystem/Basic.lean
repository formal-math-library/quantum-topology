/-
Vertical bands over loops and arcs of a surface.
-/
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBandFamily
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Skein.HomotopicMulticurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Vertical bands over loops and arcs

Loops and arcs of a surface, the arcs running between points of a set `M` on its boundary, are given
heights.  When the heights of two strands through one point differ by more than `2 r`, the vertical
bands of half-width `r` over the curves are a tangle.  Its isotopy class does not change when the
curves and the heights move, and it depends on the heights only through the order of the strands at
the points where the curves meet.

## Main definitions

* `Skein.IsCurveSet I M loop x`: the curves.
* `Skein.IsVerticalSystem I M loop x η r`: the curves with their heights.
* `Skein.IsVerticalSystem.tangle`: the tangle.

## Main results

* `Skein.IsVerticalSystem.isotopicB_of_family`: isotopies from motions of curves and heights.
* `Skein.IsVerticalSystem.isotopicB_of_order`: the order of the strands determines the class.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open HomotopicMulticurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {n : ℕ} (M : Set S) (loop : Fin n → Bool) (x : Fin n → ℝ → S)

/-- The maps `x i` are immersed curves of the surface, loops of period `1` in its interior and arcs
over `[0, 1]` which end at points of `M` and are otherwise in the interior. -/
structure IsCurveSet : Prop where
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ) I ∞ (x i) (MarkedCurve.domain (loop i))
  immersed : ∀ i, ∀ t ∈ MarkedCurve.domain (loop i),
    mfderivWithin 𝓘(ℝ) I (x i) (MarkedCurve.domain (loop i)) t ≠ 0
  periodic : ∀ i, loop i = true → Function.Periodic (x i) 1
  interior : ∀ i t, (loop i = true ∨ t ∈ Ioo (0 : ℝ) 1) → I.IsInteriorPoint (x i t)
  ends_mem : ∀ i, loop i = false → x i 0 ∈ M ∧ x i 1 ∈ M

/-- The curves `x i` with the heights `η i`: two strands through one point have heights more than
`2 r` apart. -/
structure IsVerticalSystem (η : Fin n → ℝ → ℝ) (r : ℝ) : Prop extends IsCurveSet I M loop x where
  width_pos : 0 < r
  contDiffOn : ∀ i, ContDiffOn ℝ ∞ (η i) (MarkedCurve.domain (loop i))
  periodic_height : ∀ i, loop i = true → Function.Periodic (η i) 1
  gap : ∀ i j, ∀ s ∈ MarkedCurve.domain (loop i), ∀ t ∈ MarkedCurve.domain (loop j), x i s = x j t →
    (i = j ∧ (s = t ∨ loop i = true ∧ ∃ k : ℤ, t = s + k)) ∨ 2 * r < |η i s - η j t|

/-- The points of the vertical bands. -/
def verticalBands (η : Fin n → ℝ → ℝ) (r : ℝ) : Set (S × ℝ) :=
  ⋃ i, verticalBand (x i) (η i) r '' (MarkedCurve.domain (loop i) ×ˢ Icc (-1) 1)

variable {I M loop x} {η η' : Fin n → ℝ → ℝ} {r r' : ℝ}

omit [TopologicalSpace S] in
/-- The vertical bands, the loops and the arcs numbered separately. -/
theorem bandSystemSet_eq_verticalBands {a b : ℕ} (eA : Fin a ≃ {i // loop i = true})
    (eB : Fin b ≃ {i // loop i = false}) :
    bandSystemSet (fun j => verticalBand (x (eA j)) (η (eA j)) r)
      (fun j => verticalBand (x (eB j)) (η (eB j)) r) = verticalBands loop x η r := by
  ext p
  constructor
  · rintro (⟨j, s, t, ht, rfl⟩ | hp)
    · refine mem_iUnion.2 ⟨eA j, (s, t), ⟨?_, abs_le.1 ht⟩, rfl⟩
      rw [(eA j).2]
      exact mem_univ s
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
      refine mem_iUnion.2 ⟨eB j, q, ⟨?_, hq.2⟩, rfl⟩
      rw [(eB j).2]
      exact hq.1
  · intro hp
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hp
    cases hl : loop i
    · refine Or.inr (mem_iUnion.2 ⟨eB.symm ⟨i, hl⟩, q, ⟨?_, hq.2⟩, by simp⟩)
      have := hq.1
      rwa [hl] at this
    · exact Or.inl ⟨eA.symm ⟨i, hl⟩, q.1, q.2, abs_le.2 hq.2, by simp⟩

namespace IsVerticalSystem

/-- **The vertical bands are a tangle.** -/
theorem isTangleParam (h : IsVerticalSystem I M loop x η r) (hb : M ⊆ I.boundary S)
    (hM : IsTotallyDisconnected M) {a b : ℕ} (eA : Fin a ≃ {i // loop i = true})
    (eB : Fin b ≃ {i // loop i = false}) :
    IsTangleParam I M (fun j => verticalBand (x (eA j)) (η (eA j)) r)
      fun j => verticalBand (x (eB j)) (η (eB j)) r := by
  have hA : ∀ j, MarkedCurve.domain (loop (eA j)) = univ := fun j => by
    rw [(eA j).2]
    rfl
  have hB : ∀ j, MarkedCurve.domain (loop (eB j)) = Icc 0 1 := fun j => by
    rw [(eB j).2]
    rfl
  have hgap : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, x (eB j) t = x (eB j') t' →
      (j = j' ∧ t = t') ∨ r + r < |η (eB j) t - η (eB j') t'| := fun j j' t ht t' ht' e => by
    rcases h.gap (eB j) (eB j') t (by rwa [hB]) t' (by rwa [hB]) e with ⟨hj, ht | ⟨hl, -⟩⟩ | hg
    · exact Or.inl ⟨eB.injective (Subtype.ext hj), ht⟩
    · rw [(eB j).2] at hl
      exact absurd hl (by simp)
    · exact Or.inr (by linarith)
  refine isTangleParam_verticalArcs (r := fun _ => r)
    (isBandFamily_verticalBand (r := fun _ => r) (fun _ => h.width_pos) (fun j => ?_) (fun j => ?_)
      (fun j => h.periodic _ (eA j).2) (fun j => h.periodic_height _ (eA j).2) (fun j t => ?_)
      (fun i j t t' e => ?_) fun j t => h.interior _ t (Or.inl (eA j).2)) ?_ (fun j => ?_)
    (fun j t ht => ?_) (fun j => ?_) (fun _ => h.width_pos) hgap (fun j t ht => ?_)
    (fun j => h.ends_mem _ (eB j).2) fun j j' t ht t' ht' e => ?_
  · have := h.contMDiffOn (eA j)
    rwa [hA, contMDiffOn_univ] at this
  · have := h.contDiffOn (eA j)
    rwa [hA, contDiffOn_univ] at this
  · have := h.immersed (eA j) t (by rw [hA]; exact mem_univ t)
    rwa [hA, mfderivWithin_univ] at this
  · rcases h.gap (eA i) (eA j) t (by rw [hA]; exact mem_univ t) t' (by rw [hA]; exact mem_univ t') e
      with ⟨hij, hk⟩ | hg
    · refine Or.inl ⟨eA.injective (Subtype.ext hij), ?_⟩
      rcases hk with rfl | ⟨-, hk⟩
      exacts [⟨0, by simp⟩, hk]
    · exact Or.inr (by linarith)
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, s, u, hu, rfl⟩ := hp
    obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 hp'
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rcases h.gap (eB j) (eA i) q.1 (by rw [hB]; exact hq.1) s (by rw [hA]; exact mem_univ s) e1 with
      ⟨hij, -⟩ | hg
    · have := (eB j).2
      rw [hij, (eA i).2] at this
      exact absurd this (by simp)
    · have := abs_sub_le_of_verticalArc_eq h.width_pos.le h.width_pos.le hq.2 (abs_le.1 hu) e2
      linarith
  · have := h.contMDiffOn (eB j)
    rwa [hB] at this
  · have := h.immersed (eB j) t (by rwa [hB])
    rwa [hB] at this
  · have := h.contDiffOn (eB j)
    rwa [hB] at this
  · constructor
    · intro hbd
      by_contra hne
      push Not at hne
      exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.interior (eB j) t
        (Or.inr ⟨lt_of_le_of_ne ht.1 hne.1.symm, lt_of_le_of_ne ht.2 hne.2⟩)) hbd
    · rintro (rfl | rfl)
      exacts [hb (h.ends_mem _ (eB j).2).1, hb (h.ends_mem _ (eB j).2).2]
  · have hend : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
      rintro t (rfl | rfl) <;> simp
    have hmem : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), x (eB j) t ∈ M := by
      rintro j t (rfl | rfl)
      exacts [(h.ends_mem _ (eB j).2).1, (h.ends_mem _ (eB j).2).2]
    refine hgap j j' t (hend t ht) t' (hend t' ht') ?_
    refine hM _ (connectedComponentIn_subset M (x (eB j) t)) isPreconnected_connectedComponentIn
      (mem_connectedComponentIn (hmem j t ht)) ?_
    rw [e]
    exact mem_connectedComponentIn (hmem j' t' ht')

variable (hb : M ⊆ I.boundary S) (hM : IsTotallyDisconnected M)

/-- The tangle of the vertical bands. -/
def tangle (h : IsVerticalSystem I M loop x η r) : StatedTangle I M Unit :=
  .ofParam (h.isTangleParam hb hM (Fintype.equivFin _).symm (Fintype.equivFin _).symm)
    fun _ _ => ()

/-- The points of the tangle. -/
theorem tangle_bands (h : IsVerticalSystem I M loop x η r) :
    (h.tangle hb hM).1.1 = verticalBands loop x η r :=
  bandSystemSet_eq_verticalBands _ _

/-- **A motion of the curves and their heights is an isotopy.** -/
theorem isotopicB_of_family {X : ℝ → Fin n → ℝ → S} {Z : ℝ → Fin n → ℝ → ℝ} {R : ℝ → ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsVerticalSystem I M loop (X u) (Z u) (R u))
    (hX : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => X p.1 i p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain (loop i)))
    (hZ : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Z p.1 i p.2)
      (Icc 0 1 ×ˢ MarkedCurve.domain (loop i)))
    (hR : ContDiff ℝ ∞ R) :
    ((h 0 (left_mem_Icc.2 zero_le_one)).tangle hb hM).IsotopicB
      ((h 1 (right_mem_Icc.2 zero_le_one)).tangle hb hM) := by
  have hτ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let eA := (Fintype.equivFin {i // loop i = true}).symm
  let eB := (Fintype.equivFin {i // loop i = false}).symm
  have hsm : ∀ (i : Fin n) (s : Set ℝ), s ⊆ MarkedCurve.domain (loop i) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ × ℝ => verticalBand (X (Real.smoothTransition p.1) i)
          (Z (Real.smoothTransition p.1) i) (R (Real.smoothTransition p.1)) p.2)
        {p | p.2.1 ∈ s} := fun i s hs => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)
    have hm : MapsTo (fun p : ℝ × ℝ × ℝ => (Real.smoothTransition p.1, p.2.1)) {p | p.2.1 ∈ s}
        (Icc 0 1 ×ˢ MarkedCurve.domain (loop i)) := fun p hp => ⟨hτ p.1, hs hp⟩
    exact ((hX i).comp h1.contMDiff.contMDiffOn hm).prodMk
      (((hZ i).comp h1.contDiffOn hm).add ((hR.comp (Real.smoothTransition.contDiff.comp
        contDiff_fst)).mul (contDiff_snd.comp contDiff_snd)).contDiffOn).contMDiffOn
  refine ⟨_, _, fun u j => verticalBand (X (Real.smoothTransition u) (eA j))
      (Z (Real.smoothTransition u) (eA j)) (R (Real.smoothTransition u)),
    fun u j => verticalBand (X (Real.smoothTransition u) (eB j))
      (Z (Real.smoothTransition u) (eB j)) (R (Real.smoothTransition u)), fun _ _ => (),
    ⟨fun j => ?_, fun j => ?_⟩, fun u _ => (h _ (hτ u)).isTangleParam hb hM eA eB, ?_, ?_⟩
  · have := hsm (eA j) univ (by rw [(eA j).2]; exact subset_rfl)
    rwa [show {p : ℝ × ℝ × ℝ | p.2.1 ∈ univ} = univ from eq_univ_of_forall fun _ => mem_univ _,
      contMDiffOn_univ] at this
  · exact (hsm (eB j) (Icc 0 1) (by rw [(eB j).2]; exact subset_rfl)).mono fun p hp => hp.2.1
  · simp only [Real.smoothTransition.zero]
    rfl
  · simp only [Real.smoothTransition.one]
    rfl

/-- **The order of the strands determines the class**: two choices of heights over the same curves
for which the same strand is the upper one wherever two strands meet. -/
theorem isotopicB_of_order (h : IsVerticalSystem I M loop x η r)
    (h' : IsVerticalSystem I M loop x η' r')
    (hord : ∀ i j, ∀ s ∈ MarkedCurve.domain (loop i), ∀ t ∈ MarkedCurve.domain (loop j),
      x i s = x j t → η i s < η j t → η' i s < η' j t) :
    (h.tangle hb hM).IsotopicB (h'.tangle hb hM) := by
  have hconv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - u) * a + u * b := by
    intro u hu a b ha hb
    rcases hu.1.eq_or_lt with rfl | h0
    · simpa using ha
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hu.2]) ha.le) (mul_pos h0 hb)
  have key := isotopicB_of_family hb hM (X := fun _ => x)
    (Z := fun u i t => (1 - u) * η i t + u * η' i t) (R := fun u => (1 - u) * r + u * r')
    (fun u hu => ⟨h.toIsCurveSet, hconv u hu r r' h.width_pos h'.width_pos,
      fun i => (contDiffOn_const.mul (h.contDiffOn i)).add (contDiffOn_const.mul (h'.contDiffOn i)),
      fun i hi t => by simp only [h.periodic_height i hi t, h'.periodic_height i hi t],
      fun i j s hs t ht e => ?_⟩)
    (fun i => (h.contMDiffOn i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun i => ?_) (by fun_prop)
  · convert key using 3 <;> simp
  · by_cases hsame : i = j ∧ (s = t ∨ loop i = true ∧ ∃ k : ℤ, t = s + k)
    · exact Or.inl hsame
    refine Or.inr ?_
    have h1 := (h.gap i j s hs t ht e).resolve_left hsame
    have h2 := (h'.gap i j s hs t ht e).resolve_left hsame
    rcases lt_trichotomy (η i s) (η j t) with hlt | heq | hgt
    · have h3 := hord i j s hs t ht e hlt
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt)] at h1
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 h3)] at h2
      have := hconv u hu _ _ (sub_pos.2 h1) (sub_pos.2 h2)
      exact lt_abs.2 (Or.inr (by linarith))
    · rw [heq, sub_self, abs_zero] at h1
      linarith [h.width_pos]
    · have h3 := hord j i t ht s hs e.symm hgt
      rw [abs_of_pos (sub_pos.2 hgt)] at h1
      rw [abs_of_pos (sub_pos.2 h3)] at h2
      have := hconv u hu _ _ (sub_pos.2 h1) (sub_pos.2 h2)
      exact lt_abs.2 (Or.inl (by linarith))
  · have hs : MapsTo (fun p : ℝ × ℝ => p.2) (Icc (0 : ℝ) 1 ×ˢ MarkedCurve.domain (loop i))
        (MarkedCurve.domain (loop i)) := fun p hp => hp.2
    exact ((contDiff_const.sub contDiff_fst).contDiffOn.mul
      ((h.contDiffOn i).comp contDiff_snd.contDiffOn hs)).add
      (contDiff_fst.contDiffOn.mul ((h'.contDiffOn i).comp contDiff_snd.contDiffOn hs))

end IsVerticalSystem

end Skein
