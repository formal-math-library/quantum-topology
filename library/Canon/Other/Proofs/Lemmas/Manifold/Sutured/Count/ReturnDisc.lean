import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.Blowup
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Level.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Count.Filling
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon

/-!
# A low disc of the blown-up sphere is a return on the edge

The map of the filled edge extends over the blown-up sphere, each boundary circle going to a
filled suture. It carries a disc with one half of its rim in the level and the other on the
frontier to a disc of the edge with one half in the level and the other on the filled sutures.

## Main results

* `Canon.Sutured.Piece.IsFilledBy.exists_return_of_isLowDisc`
-/

noncomputable section

open Set Metric Filter Function Topology Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured.Piece

open PropertyR

/-- A point of the upper half of the circle is on the upper half of the rim. -/
private theorem exists_upperRim_eq (D : ℂ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) (him : 0 ≤ w.im) :
    ∃ s ∈ Icc (0 : ℝ) 1, D w = upperRim D s ∧ (0 < w.im → s ∈ Ioo (0 : ℝ) 1) := by
  have he : (Circle.exp w.arg : ℂ) = w := by
    simpa [Circle.coe_exp, hw] using Complex.norm_mul_exp_arg_mul_I w
  have hs := Complex.arg_nonneg_iff.2 him
  refine ⟨w.arg / π, ⟨div_nonneg hs pi_pos.le, (div_le_one pi_pos).2 (Complex.arg_le_pi w)⟩,
    by rw [upperRim, mul_div_cancel₀ _ pi_ne_zero, he], fun h => ⟨?_, ?_⟩⟩
  · refine div_pos (hs.lt_of_ne fun h0 => h.ne' ?_) pi_pos
    rw [← he, ← h0]
    simp
  · refine (div_lt_one pi_pos).2 ((Complex.arg_le_pi w).lt_of_ne fun h0 => h.ne' ?_)
    rw [← he, h0]
    simp [Circle.coe_exp]

/-- A point of the lower half of the circle is on the lower half of the rim. -/
private theorem exists_lowerRim_eq (D : ℂ → ℂ) {w : ℂ} (hw : ‖w‖ = 1) (him : w.im ≤ 0) :
    ∃ s ∈ Icc (0 : ℝ) 1, D w = lowerRim D s ∧ (w.im < 0 → s ∈ Ioo (0 : ℝ) 1) := by
  have he : (Circle.exp (-w).arg : ℂ) = -w := by
    simpa [Circle.coe_exp, norm_neg, hw] using Complex.norm_mul_exp_arg_mul_I (-w)
  have hs := Complex.arg_nonneg_iff.2 (show 0 ≤ (-w).im by simpa using him)
  refine ⟨(-w).arg / π, ⟨div_nonneg hs pi_pos.le,
    (div_le_one pi_pos).2 (Complex.arg_le_pi _)⟩, ?_, fun h => ⟨?_, ?_⟩⟩
  · rw [lowerRim, mul_add, mul_one, mul_div_cancel₀ _ pi_ne_zero, Circle.exp_add, Circle.coe_mul,
      he]
    simp [Circle.coe_exp]
  · refine div_pos (hs.lt_of_ne fun h0 => h.ne ?_) pi_pos
    have : -w = 1 := by rw [← he, ← h0]; simp
    simpa using congrArg Complex.im this
  · refine (div_lt_one pi_pos).2 ((Complex.arg_le_pi _).lt_of_ne fun h0 => h.ne ?_)
    have : -w = -1 := by rw [← he, h0]; simp [Circle.coe_exp]
    simpa using congrArg Complex.im this

variable {K : Knot} {S : SurgerySphere K} {P : Piece SphereThree} {r : ℝ}
  {pull : SphereThree → SphereThree} {rim : Circle → Circle → SphereThree}
  {inner outer : Set SphereThree}

namespace IsFilledBy

variable (hfill : P.IsFilledBy S r pull rim inner outer) (B : S.Blowup)
include hfill

/-- A disc of the blown-up sphere with upper rim in the level and lower rim below it or above is
a return: its image in the edge has upper rim in the level and lower rim, and nothing else, on the
filled sutures. -/
theorem exists_return_of_isLowDisc {G : ℂ → ℝ} (hG : ∀ w, G w = 0 ↔ (B.toSphere w).1 3 = r)
    {D : ℂ → ℂ} (hD : IsLowDisc B.domain G D) :
    ∃ g : ℂ → SphereThree,
      IsBigon (P.edge ∩ (fun x : SphereThree => x.1 3) ⁻¹' {r}) P.filled g ∧
      MapsTo g (closedBall 0 1) P.edge ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, g w ∈ P.filled → ‖w‖ = 1 ∧ w.im ≤ 0) ∧
      ∀ w : ℂ, ‖w‖ = 1 → w.im < 0 → (g w).1 3 ≠ r := by
  classical
  obtain ⟨f, hf, hin, hrim⟩ := B.exists_extend hfill.continuousOn_pull hfill.continuousOn_collar
  -- where the disc runs
  have hball : ∀ w ∈ closedBall (0 : ℂ) 1, ¬ (‖w‖ = 1 ∧ w.im ≤ 0) → D w ∈ interior B.domain := by
    intro w hw hlow
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact hD.mapsTo (mem_ball_zero_iff.2 h)
    · have him : 0 < w.im := not_le.1 fun h' => hlow ⟨h, h'⟩
      obtain ⟨s, -, e, hs⟩ := exists_upperRim_eq D h him.le
      exact e ▸ hD.upper s (hs him)
  have hlow : ∀ w : ℂ, ‖w‖ = 1 → w.im ≤ 0 → D w ∈ frontier B.domain := fun w h h' => by
    obtain ⟨s, hs, e, -⟩ := exists_lowerRim_eq D h h'
    exact e ▸ hD.lower s hs
  have hdom : MapsTo D (closedBall 0 1) B.domain := fun w hw => by
    by_cases h : ‖w‖ = 1 ∧ w.im ≤ 0
    · exact B.isCompact_domain.isClosed.frontier_subset (hlow w h.1 h.2)
    · exact interior_subset (hball w hw h)
  -- where the parts of the domain go
  have hint : ∀ w ∈ interior B.domain, f w ∈ P.edge \ P.filled ∧
      ((f w).1 3 = r ↔ (B.toSphere w).1 3 = r) := fun w hw => by
    rw [hin w hw]
    exact ⟨hfill.bijOn_pull.mapsTo (B.mapsTo_planar hw),
      hfill.height_pull _ (B.mapsTo_planar hw)⟩
  have hfr : ∀ w ∈ frontier B.domain, f w ∈ P.filled ∧
      ((f w).1 3 = r ↔ (B.toSphere w).1 3 = r) := fun w hw => by
    rw [B.frontier_eq, mem_iUnion₂] at hw
    obtain ⟨u, hu, z, rfl⟩ := hw
    rw [hrim u hu, B.toSphere_rim u hu z 0 (by norm_num), Complex.ofReal_zero, zero_mul]
    refine ⟨(hfill.filled_eq (S.markSign u : ℤ) ?_).superset ⟨(u, z), ⟨⟨hu, rfl⟩, mem_univ z⟩, rfl⟩,
      hfill.height_rim u hu z⟩
    rcases Int.units_eq_one_or (S.markSign u) with h | h <;> simp [h]
  have hedge : ∀ w ∈ B.domain, f w ∈ P.edge ∧
      ((f w).1 3 = r ↔ (B.toSphere w).1 3 = r) := fun w hw => by
    by_cases hi : w ∈ interior B.domain
    · exact ⟨(hint w hi).1.1, (hint w hi).2⟩
    · obtain ⟨h1, h2⟩ := hfr w ⟨subset_closure hw, hi⟩
      exact ⟨(P.filled_subset h1).1, h2⟩
  -- the lower rim runs along one circle
  obtain ⟨u, hu, hcirc⟩ : ∃ u ∈ S.marks, ∀ s ∈ Icc (0 : ℝ) 1,
      lowerRim D s ∈ range fun z => B.rim u (z, 0) := by
    set C : Circle → Set ℂ := fun u => range fun z => B.rim u (z, 0)
    have hCc : ∀ u ∈ S.marks, IsClosed (C u) := fun u hu => by
      refine (isCompact_range ?_).isClosed
      exact ((B.rim_isOpenEmbedding u hu).continuous.comp (Continuous.subtype_mk
        (continuous_id.prodMk continuous_const) fun z => ⟨mem_univ z, by norm_num⟩))
    have hcover : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ S.marks, lowerRim D s ∈ C u := fun s hs => by
      simpa [B.frontier_eq, mem_iUnion₂, C] using hD.lower s hs
    obtain ⟨u, hu, hu0⟩ := hcover 0 (left_mem_Icc.2 zero_le_one)
    refine ⟨u, hu, fun s hs => ?_⟩
    have hpre : IsPreconnected (lowerRim D '' Icc 0 1) :=
      isPreconnected_Icc.image _ hD.toIsSideDisc.continuousOn_lowerRim
    set T := ⋃ v ∈ S.marks.erase u, C v
    have hT : IsClosed T := (S.marks.erase u).finite_toSet.isClosed_biUnion fun v hv =>
      hCc v (Finset.mem_of_mem_erase hv)
    have hsub : lowerRim D '' Icc 0 1 ⊆ C u ∪ T := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨v, hv, hvt⟩ := hcover t ht
      by_cases huv : v = u
      · exact Or.inl (huv ▸ hvt)
      · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨huv, hv⟩) hvt)
    have hdisj : lowerRim D '' Icc 0 1 ∩ (C u ∩ T) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun y hy => by
        obtain ⟨⟨z, rfl⟩, hyT⟩ := hy.2
        obtain ⟨v, hv, z', e⟩ := mem_iUnion₂.1 hyT
        exact Finset.ne_of_mem_erase hv (B.rim_inj v (Finset.mem_of_mem_erase hv) u hu z' z e)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre _ _ (hCc u hu) hT hsub hdisj with
      h | h
    · exact h (mem_image_of_mem _ hs)
    · exact ((eq_empty_iff_forall_notMem.1 hdisj) _ ⟨mem_image_of_mem _
        (left_mem_Icc.2 zero_le_one), hu0, h (mem_image_of_mem _
          (left_mem_Icc.2 zero_le_one))⟩).elim
  have hinj : InjOn (f ∘ D) (closedBall 0 1) := fun a ha b hb e => hD.injOn ha hb (by
    have e : f (D a) = f (D b) := e
    by_cases hla : ‖a‖ = 1 ∧ a.im ≤ 0 <;> by_cases hlb : ‖b‖ = 1 ∧ b.im ≤ 0
    · obtain ⟨s, hs, ea, -⟩ := exists_lowerRim_eq D hla.1 hla.2
      obtain ⟨t, ht, eb, -⟩ := exists_lowerRim_eq D hlb.1 hlb.2
      obtain ⟨z, hz⟩ := hcirc s hs
      obtain ⟨z', hz'⟩ := hcirc t ht
      rw [ea, eb, ← hz, ← hz', hrim u hu, hrim u hu] at e
      have := hfill.injOn_rim (S.markSign u : ℤ) (x₁ := (u, z)) ⟨⟨hu, rfl⟩, mem_univ z⟩
        (x₂ := (u, z')) ⟨⟨hu, rfl⟩, mem_univ z'⟩ e
      rw [ea, eb, ← hz, ← hz', show z = z' from congrArg Prod.snd this]
    · exact absurd (e ▸ (hfr _ (hlow a hla.1 hla.2)).1) (hint _ (hball b hb hlb)).1.2
    · exact absurd (e.symm ▸ (hfr _ (hlow b hlb.1 hlb.2)).1) (hint _ (hball a ha hla)).1.2
    · have hia := hball a ha hla
      have hib := hball b hb hlb
      rw [hin _ hia, hin _ hib] at e
      exact congrArg Subtype.val (B.isEmbedding_interior.injective
        (a₁ := ⟨D a, hia⟩) (a₂ := ⟨D b, hib⟩)
        (hfill.bijOn_pull.injOn (B.mapsTo_planar hia) (B.mapsTo_planar hib) e)))
  refine ⟨f ∘ D, ⟨⟨hf.comp hD.continuousOn hdom, hinj⟩, ?_, fun w hw => ?_⟩,
    fun w hw => (hedge _ (hdom hw)).1, fun w hw hfw => ?_, fun w hw him => ?_⟩
  · rintro w ⟨hw, him⟩
    have hd := hdom (mem_closedBall_zero_iff.2 hw.le)
    obtain ⟨s, hs, e, -⟩ := exists_upperRim_eq D hw him
    refine ⟨(hedge _ hd).1, (hedge _ hd).2.2 ((hG _).1 ?_)⟩
    rw [e]
    exact hD.upper_eq s hs
  · exact (hfr _ (hlow w hw.1 hw.2)).1
  · by_contra h
    exact (hint _ (hball w hw h)).1.2 hfw
  · show (f (D w)).1 3 ≠ r
    obtain ⟨s, -, e, hs⟩ := exists_lowerRim_eq D hw him.le
    rw [ne_eq, (hfr _ (hlow w hw him.le)).2, ← hG, e]
    exact (hD.lower_neg s (hs him)).ne

end IsFilledBy

end Canon.Sutured.Piece

end
