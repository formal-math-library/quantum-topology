/-
A level off a curve, unrolled, as a covering by the cut plane.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.CutLine
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair
import Mathlib.Topology.Covering.Quotient

/-!
# The cut plane over an unrolled level

An unrolled position with the data of the cut torus is a covering of the level off the curve by
the plane less the centres of the unit squares, with the periods `(2, 0)` and `(0, 1)` as deck
group.

## Main definitions

* `Manifold3.SeifertIsotopy.UnrolledPosition.cover`: the covering map.

## Main results

* `Manifold3.SeifertIsotopy.mem_holes_cutData_iff`
* `Manifold3.SeifertIsotopy.UnrolledPosition.isCoveringMap_cover`
-/

open Set Function Topology Filter

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The holes of the cut data are the centres. -/
theorem mem_holes_cutData_iff {z : ℂ} : (z.re, z.im) ∈ cutData.holes ↔ IsCentre z := by
  constructor
  · have key : ∀ a : ℤ × ℤ, (z.re, z.im) = squareCentre a → IsCentre z := fun a e => by
      simp only [squareCentre, Prod.mk.injEq] at e
      refine ⟨Real.cos_eq_zero_iff.2 ⟨a.1, ?_⟩, a.2, e.2⟩
      rw [e.1]
      ring
    rintro ⟨v, -, h | h⟩ <;> exact key _ h
  · rintro ⟨hc, m, hm⟩
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hc
    have hre : z.re = k + 1 / 2 := by
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      rw [hk]
      ring
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨(l + l, m), ⟨⟨l, by simp; ring⟩, trivial⟩,
        Or.inl (by simp [squareCentre, cutData, hre, hm])⟩
    · exact ⟨(2 * l, m), ⟨⟨l, by simp [mul_comm]⟩, trivial⟩,
        Or.inr (by simp [squareCentre, cutData, hre, hm, add_comm])⟩

variable {M : Type*} [TopologicalSpace M] {L F c₂ : Set M} {Ψ : ℝ × ℝ → M}
  (hΨ : UnrolledPosition L F c₂ cutData Ψ)

/-- The unrolling on the cut plane. -/
def UnrolledPosition.cover (z : CutPlane) : F :=
  ⟨Ψ (z.1.re, z.1.im),
    hΨ.image_eq.subset (mem_image_of_mem Ψ fun h => z.2 (mem_holes_cutData_iff.1 h))⟩

theorem UnrolledPosition.cover_eq_iff {z w : CutPlane} :
    hΨ.cover z = hΨ.cover w ↔ ∃ u : ℤ × ℤ, (w : ℂ) = z + gridShift u := by
  have hz : ∀ y : CutPlane, (y.1.re, y.1.im) ∉ cutData.holes := fun y h =>
    y.2 (mem_holes_cutData_iff.1 h)
  rw [cover, cover, Subtype.mk.injEq, hΨ.apply_eq_iff _ _ (hz z) (hz w)]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨i, hi⟩, -⟩, e⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at e
    have hi' : a = 2 * i := by simpa [mul_comm] using hi.symm
    exact ⟨(i, b), Complex.ext (by simp [e.1, hi']) (by simp [e.2])⟩
  · rintro ⟨⟨i, b⟩, e⟩
    exact ⟨(2 * i, b), ⟨⟨i, by simp [mul_comm]⟩, trivial⟩, by
      simp [e]⟩

theorem UnrolledPosition.surjective_cover : Surjective hΨ.cover := fun x => by
  obtain ⟨p, hp, e⟩ := hΨ.image_eq.ge x.2
  exact ⟨⟨⟨p.1, p.2⟩, fun h => hp (by simpa using mem_holes_cutData_iff.2 h)⟩, Subtype.ext e⟩

theorem UnrolledPosition.continuous_cover : Continuous hΨ.cover :=
  (hΨ.continuousOn.comp_continuous (f := fun z : CutPlane => (z.1.re, z.1.im)) (by fun_prop)
    fun z h => z.2 (mem_holes_cutData_iff.1 h)).subtype_mk _

theorem UnrolledPosition.isOpenMap_cover (hFL : F ⊆ L) : IsOpenMap hΨ.cover := fun U hU => by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hopen : IsOpen ((fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) ⁻¹' (V \ {z | IsCentre z})) := by
    refine IsOpen.preimage (Complex.equivRealProdCLM.symm.continuous) (hV.sdiff ?_)
    have e : {z : ℂ | IsCentre z} = {z | Real.cos (Real.pi * z.re) = 0} ∩
        Complex.im ⁻¹' range fun k : ℤ => (k : ℝ) + 1 / 2 := by
      ext z
      simp [IsCentre, eq_comm]
    rw [e]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (IsClosed.preimage
      Complex.continuous_im (((Homeomorph.addRight (1 / 2 : ℝ)).isClosedMap.comp
        (Int.isClosedEmbedding_coe_real.isClosedMap)).isClosed_range))
  have hsub : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) ⁻¹' (V \ {z | IsCentre z}) ⊆
      cutData.holesᶜ := fun p hp h => hp.2 (mem_holes_cutData_iff.1 h)
  obtain ⟨O, hO, hOe⟩ := hΨ.isOpen_image _ hsub hopen
  refine isOpen_induced_iff.2 ⟨O, hO, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨p, hp, e⟩ := hOe.ge ⟨hx, hFL x.2⟩
    exact ⟨⟨⟨p.1, p.2⟩, hp.2⟩, hp.1, Subtype.ext e⟩
  · rintro ⟨z, hz, rfl⟩
    exact (hOe.le ⟨(z.1.re, z.1.im), ⟨hz, z.2⟩, rfl⟩).1

/-- **The covering.** -/
theorem UnrolledPosition.isCoveringMap_cover (hFL : F ⊆ L) : IsCoveringMap hΨ.cover := by
  let _ : AddAction (ℤ × ℤ) CutPlane :=
    { vadd := fun u z => ⟨z.1 + gridShift u, fun h => z.2 (isCentre_add_gridShift.1 h)⟩
      zero_vadd := fun z => Subtype.ext (by
        show z.1 + gridShift 0 = z.1
        rw [gridShift_zero, add_zero])
      add_vadd := fun u w z => Subtype.ext (by
        show z.1 + gridShift (u + w) = z.1 + gridShift w + gridShift u
        rw [gridShift_add]
        ring) }
  have h : IsAddQuotientCoveringMap hΨ.cover (ℤ × ℤ) :=
    { toIsQuotientMap := IsOpenQuotientMap.isQuotientMap
        ⟨hΨ.surjective_cover, hΨ.continuous_cover, hΨ.isOpenMap_cover hFL⟩
      continuous_const_vadd := fun u =>
        (continuous_subtype_val.add continuous_const).subtype_mk _
      apply_eq_iff_mem_orbit := fun {z w} => by
        rw [eq_comm, hΨ.cover_eq_iff]
        exact ⟨fun ⟨u, e⟩ => ⟨u, Subtype.ext e.symm⟩,
          fun ⟨u, e⟩ => ⟨u, (congrArg Subtype.val e).symm⟩⟩
      disjoint := fun z => by
        refine ⟨Subtype.val ⁻¹' Metric.ball z.1 (1 / 2),
          continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ (by norm_num)), ?_⟩
        rintro u ⟨-, ⟨y, hy, rfl⟩, hy'⟩
        change dist (y.1 + gridShift u) z.1 < 1 / 2 at hy'
        change dist y.1 z.1 < 1 / 2 at hy
        have hd : ‖gridShift u‖ < 1 := by
          have := dist_triangle_right (y.1 + gridShift u) y.1 z.1
          rw [dist_eq_norm, add_sub_cancel_left] at this
          linarith
        have a := (Complex.abs_re_le_norm _).trans_lt hd
        have b := (Complex.abs_im_le_norm _).trans_lt hd
        simp only [gridShift_re, gridShift_im, abs_mul, Nat.abs_ofNat] at a b
        rw [← Int.cast_abs] at a b
        have a' : |u.1| = 0 := by
          have : (|u.1| : ℤ) < 1 := by
            exact_mod_cast (show ((|u.1| : ℤ) : ℝ) < 1 by linarith [abs_nonneg (u.1 : ℝ)])
          have := abs_nonneg u.1
          omega
        have b' : |u.2| = 0 := by
          have : (|u.2| : ℤ) < 1 := by exact_mod_cast b
          have := abs_nonneg u.2
          omega
        exact Prod.ext (abs_eq_zero.1 a') (abs_eq_zero.1 b') }
  exact h.isCoveringMap

end Manifold3.SeifertIsotopy

end
