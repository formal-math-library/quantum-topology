import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.BallPainting
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.RimColours
import Canon.Other.Proofs.Lemmas.Topology.SquareCorners

/-!
# The slabs of a tight carving as squares

The four crossings cut the rim of a slab into four arcs, dark and light by turns, so the disc is
a square with upright sides in the band and level sides in the boundary of the manifold, the same
at every height of the slab.

## Main results

* `Canon.Carving.IsTight.exists_slab_square`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval

namespace Canon.Carving

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {W : Type} [TopologicalSpace W] [T2Space W] {K : Carving W}

/-- The rim has four crossings, at four successive angles. -/
private theorem exists_angles [SecondCountableTopology W] [CompactSpace W] (hK : K.IsTight)
    (i : Fin K.numSlabs) : ∃ θ : Fin 4 → ℝ, StrictMono θ ∧ θ 3 < θ 0 + 2 * Real.pi ∧
      (∀ k, rimPt (θ k) ∈ K.crossings i) ∧
      ∀ t ∈ Ico (θ 0) (θ 0 + 2 * Real.pi), rimPt t ∈ K.crossings i → t ∈ range θ := by
  classical
  set A := {t ∈ Ico (0 : ℝ) (2 * Real.pi) | rimPt t ∈ K.crossings i}
  have hbij : BijOn rimPt A (K.crossings i) := by
    refine ⟨fun t ht => ht.2, fun t ht u hu h => ?_, fun z hz => ?_⟩
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (injective_circleToDisc h)
      have h1 : |(k : ℝ)| < 1 := by
        have : |t - u| < 2 * Real.pi := abs_sub_lt_iff.2
          ⟨by linarith [ht.1.2, hu.1.1], by linarith [ht.1.1, hu.1.2]⟩
        rw [hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at this
        exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 this
      obtain rfl : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      simpa using hk
    · obtain ⟨u, rfl⟩ := range_circleToDisc.ge hz.1
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      have hmod : rimPt (toIcoMod Real.two_pi_pos 0 t) = rimPt t := by
        rw [rimPt, rimPt, ← self_sub_toIcoDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
      exact ⟨_, ⟨by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t, hmod.symm ▸ hz⟩, hmod⟩
  have hfin : A.Finite := hbij.finite_iff_finite.2 (hK.isTransverse.finite_crossings i)
  have hcard : hfin.toFinset.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card A hfin, ← hK.ncard_crossings i, ← hbij.image_eq,
      hbij.injOn.ncard_image]
  refine ⟨hfin.toFinset.orderEmbOfFin hcard, OrderEmbedding.strictMono _, ?_, fun k => ?_,
    fun t ht hc => ?_⟩
  · have h0 := hfin.mem_toFinset.1 (hfin.toFinset.orderEmbOfFin_mem hcard 0)
    have h3 := hfin.mem_toFinset.1 (hfin.toFinset.orderEmbOfFin_mem hcard 3)
    linarith [h0.1.1, h3.1.2]
  · exact (hfin.mem_toFinset.1 (hfin.toFinset.orderEmbOfFin_mem hcard k)).2
  · rw [hfin.toFinset.range_orderEmbOfFin hcard, hfin.coe_toFinset]
    have h0 := hfin.mem_toFinset.1 (hfin.toFinset.orderEmbOfFin_mem hcard 0)
    refine ⟨⟨h0.1.1.trans ht.1, lt_of_not_ge fun hge => ?_⟩, hc⟩
    have hper : rimPt (t - 2 * Real.pi) = rimPt t := by
      rw [rimPt, rimPt, Circle.periodic_exp.sub_eq]
    have hm : t - 2 * Real.pi ∈ A :=
      ⟨⟨by linarith, by linarith [ht.2, h0.1.2]⟩, hper.symm ▸ hc⟩
    obtain ⟨k, hk⟩ := (hfin.toFinset.range_orderEmbOfFin hcard).ge (hfin.coe_toFinset.ge hm)
    linarith [(OrderEmbedding.monotone _) (Fin.zero_le k) |>.trans_eq hk, ht.2]

/-- Each slab of a tight carving is a square with upright sides in the band and level sides in
the boundary of the manifold. -/
theorem IsTight.exists_slab_square [SecondCountableTopology W] [CompactSpace W] (hK : K.IsTight)
    (i : Fin K.numSlabs) : ∃ κ : I × I ≃ₜ closedBall (0 : E2) 1,
      (∀ z, ‖(κ z : E2)‖ = 1 ↔ (z.1 = 0 ∨ z.1 = 1) ∨ (z.2 = 0 ∨ z.2 = 1)) ∧
      (∀ z, z.1 = 0 ∨ z.1 = 1 → ∀ t, K.slab i (κ z, t) ∈ K.bandSides) ∧
      ∀ z, z.2 = 0 ∨ z.2 = 1 → ∀ t, K.slab i (κ z, t) ∈ K.outer := by
  obtain ⟨θ, hθ, h30, hcr, honly⟩ := exists_angles hK i
  have h01 : θ 0 < θ 1 := hθ (by decide)
  have h12 : θ 1 < θ 2 := hθ (by decide)
  have h23 : θ 2 < θ 3 := hθ (by decide)
  have hsucc : ∀ m n : Fin 4, (n : ℕ) = m + 1 → ∀ k, θ k ≤ θ m ∨ θ n ≤ θ k := fun m n h k => by
    rcases le_or_gt k m with hk | hk
    exacts [Or.inl (hθ.monotone hk), Or.inr (hθ.monotone (Fin.le_def.2 (by omega)))]
  -- no crossings between successive angles
  have hno : ∀ {a b : ℝ}, θ 0 ≤ a → b ≤ θ 0 + 2 * Real.pi → (∀ k, θ k ≤ a ∨ b ≤ θ k) →
      ∀ t ∈ Ioo a b, rimPt t ∉ K.crossings i := fun {a b} ha hb hgap t ht hc => by
    obtain ⟨k, rfl⟩ := honly t ⟨ha.trans ht.1.le, ht.2.trans_le hb⟩ hc
    rcases hgap k with h | h <;> linarith [ht.1, ht.2]
  obtain ⟨κ, hκn, hκ0, hκ1, hκ2, hκ3⟩ := exists_square_of_four_angles h01 h12 h23 h30
  have d : ∀ {a b : ℝ}, a < b → θ 0 ≤ a → b ≤ θ 0 + 2 * Real.pi → (∀ k, θ k ≤ a ∨ b ≤ θ k) → _ :=
    fun {a b} hab ha hb hgap => hK.isTransverse.arc_colour i hab (hno ha hb hgap)
  have c0 := d h01 le_rfl (by linarith) (hsucc 0 1 rfl)
  have c1 := d h12 h01.le (by linarith) (hsucc 1 2 rfl)
  have c2 := d h23 (by linarith) (by linarith) (hsucc 2 3 rfl)
  have c3 := d h30 (by linarith) le_rfl (fun k => Or.inl (hθ.monotone (Fin.le_last k)))
  have n1 := hK.isTransverse.not_both i h01 h12 (hcr 1)
  have n2 := hK.isTransverse.not_both i h12 h23 (hcr 2)
  have n3 := hK.isTransverse.not_both i h23 h30 (hcr 3)
  have join : ∀ {a b c : ℝ} {P : ℝ → Prop}, (∀ t ∈ Icc a b, P t) → (∀ t ∈ Icc b c, P t) →
      ∀ t ∈ Icc a c, P t := fun h h' t ht =>
    (le_total t _).elim (fun hl => h t ⟨ht.1, hl⟩) fun hl => h' t ⟨hl, ht.2⟩
  rcases c0 with c0 | c0
  · -- the bottom is dark: turn the square
    have c1 := c1.resolve_left fun h => n1.1 (join c0 h)
    have c2 := c2.resolve_right fun h => n2.2 (join c1 h)
    have c3 := c3.resolve_left fun h => n3.1 (join c2 h)
    refine ⟨(Homeomorph.prodComm I I).trans κ, fun z => (hκn (z.2, z.1)).trans or_comm, ?_, ?_⟩ <;>
      rintro ⟨x, y⟩ hz t <;> dsimp only at hz <;> rcases hz with rfl | rfl
    · obtain ⟨u, hu, he⟩ := hκ0 y
      exact (show K.slab i (κ (y, 0), t) ∈ K.bandSides from he ▸ c0 u hu t)
    · obtain ⟨u, hu, he⟩ := hκ2 y
      exact (show K.slab i (κ (y, 1), t) ∈ K.bandSides from he ▸ c2 u hu t)
    · obtain ⟨u, hu, he⟩ := hκ3 x
      exact (show K.slab i (κ (0, x), t) ∈ K.outer from he ▸ c3 u hu t)
    · obtain ⟨u, hu, he⟩ := hκ1 x
      exact (show K.slab i (κ (1, x), t) ∈ K.outer from he ▸ c1 u hu t)
  · have c1 := c1.resolve_right fun h => n1.2 (join c0 h)
    have c2 := c2.resolve_left fun h => n2.1 (join c1 h)
    have c3 := c3.resolve_right fun h => n3.2 (join c2 h)
    refine ⟨κ, hκn, ?_, ?_⟩ <;> rintro ⟨x, y⟩ (rfl | rfl) t
    · obtain ⟨u, hu, he⟩ := hκ3 y; exact he ▸ c3 u hu t
    · obtain ⟨u, hu, he⟩ := hκ1 y; exact he ▸ c1 u hu t
    · obtain ⟨u, hu, he⟩ := hκ0 x; exact he ▸ c0 u hu t
    · obtain ⟨u, hu, he⟩ := hκ2 x; exact he ▸ c2 u hu t

end Canon.Carving
