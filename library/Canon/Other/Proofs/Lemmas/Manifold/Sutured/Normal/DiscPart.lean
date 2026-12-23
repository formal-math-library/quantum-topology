import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.FilledSphere

/-!
# A disc part with a filled suture

A part of the edge with the Euler characteristic of a disc whose only sutures are one filled
suture caps to a sphere.

## Main results

* `Canon.Sutured.Piece.hasFilledSphere_of_disc_part`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {P : Piece N}
  {s : Bool} {x z : N}

theorem mem_part_iff : z ∈ P.part s ↔ z ∈ P.edge ∧ 0 ≤ sideSign s * P.sign z := by
  cases s
  · exact and_congr Iff.rfl (by simp [sideSign])
  · exact and_congr Iff.rfl (by simp [sideSign])

variable [T2Space N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- A component of a part is a neighbourhood in the edge of its points off the sutures. -/
theorem part_component_mem_nhdsWithin (hz : z ∈ connectedComponentIn (P.part s) x)
    (h0 : P.sign z ≠ 0) : connectedComponentIn (P.part s) x ∈ 𝓝[P.edge] z := by
  have := show LocallyPathConnectedSpace (P.part s) by
    cases s
    exacts [(P.isTopologicalManifoldWithBoundary_rMinus).1.locallyPathConnectedSpace,
      (P.isTopologicalManifoldWithBoundary_rPlus).1.locallyPathConnectedSpace]
  obtain ⟨hzE, hpos⟩ := mem_part_iff.1 (connectedComponentIn_subset _ _ hz)
  have hne : sideSign s * P.sign z ≠ 0 :=
    mul_ne_zero (by cases s <;> simp [sideSign]) h0
  have hA : P.part s ∈ 𝓝[P.edge] z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
      (continuous_const.mul P.continuous_sign)).mem_nhds
        (lt_of_le_of_ne hpos (Ne.symm hne)))] with y hy hy'
    exact mem_part_iff.2 ⟨hy, le_of_lt hy'⟩
  exact nhdsWithin_le_of_mem hA (connectedComponentIn_mem_nhdsWithin hz)

/-- A part with the Euler characteristic of a disc whose only sutures are one filled suture makes
the edge cap to a sphere. -/
theorem hasFilledSphere_of_disc_part (hN : IsOrientableManifold 3 N) (hx : x ∈ P.filled)
    (hK : ∀ z ∈ connectedComponentIn (P.part s) x, z ∈ P.sutures →
      z ∈ connectedComponentIn P.filled x)
    (hχ : eulerCharacteristic (connectedComponentIn (P.part s) x) = 1) : P.HasFilledSphere := by
  obtain ⟨b, hb, hsign, hfB, -⟩ := P.exists_isBands_sign
  have := P.finite_filledCircles.to_subtype
  set K := connectedComponentIn (P.part s) x
  have hxA : x ∈ P.part s := sutures_subset_part s (P.filled_subset hx)
  have hKA : K ⊆ P.part s := connectedComponentIn_subset _ _
  have hss : sideSign s * sideSign s = 1 := by cases s <;> simp [sideSign]
  -- a path in the part from a point of it
  have hpath : ∀ (γ : ℝ → N) (a c : ℝ), ContinuousOn γ (uIcc a c) →
      (∀ t ∈ uIcc a c, γ t ∈ P.part s) → γ a ∈ K → γ c ∈ K := fun γ a c hγ hγA ha => by
    rw [show K = connectedComponentIn (P.part s) (γ a) from connectedComponentIn_eq ha]
    exact (isPreconnected_uIcc.image γ hγ).subset_connectedComponentIn
      (mem_image_of_mem γ left_mem_uIcc) (image_subset_iff.2 hγA)
      (mem_image_of_mem γ right_mem_uIcc)
  have hband : ∀ z ∈ K, |P.sign z| ≤ 1 → z ∈ P.filledBand 1 := by
    intro z hz hz1
    obtain ⟨e, hes, he0⟩ := P.exists_band
    obtain ⟨⟨a, t⟩, hat⟩ := e.surjective ⟨z, (hKA hz |> part_subset_edge s), hz1⟩
    have hzt : P.sign z = t.1 := by rw [← hes (a, t), hat]
    set γ : ℝ → N := fun u => (e (a, projIcc (-1) 1 (by norm_num) u) : N)
    have hγ : Continuous γ := continuous_subtype_val.comp
      (e.continuous.comp (continuous_const.prodMk continuous_projIcc))
    have hγt : γ t = z := by
      show (e (a, projIcc (-1) 1 _ t.1) : N) = z
      rw [projIcc_val, hat]
    have hγ0 : γ 0 = a := by
      rw [← he0 a]
      exact congrArg (fun u => (e (a, u) : N)) (Subtype.ext (by simp [projIcc]))
    have hγA : ∀ u ∈ uIcc (t : ℝ) 0, γ u ∈ P.part s := by
      intro u hu
      refine mem_part_iff.2 ⟨(e (a, projIcc (-1) 1 (by norm_num) u)).2.1, ?_⟩
      have hu1 : u ∈ Icc (-1 : ℝ) 1 := uIcc_subset_Icc t.2 (by norm_num) hu
      show 0 ≤ sideSign s * P.sign (e (a, projIcc (-1) 1 _ u) : N)
      rw [hes, projIcc_of_mem _ hu1]
      have h1 := (mem_part_iff.1 (hKA hz)).2
      rw [hzt] at h1
      rcases le_total (t : ℝ) 0 with h | h
      · rw [uIcc_of_le h] at hu
        cases s <;> simp [sideSign] at h1 ⊢ <;> linarith [hu.1, hu.2]
      · rw [uIcc_of_ge h] at hu
        cases s <;> simp [sideSign] at h1 ⊢ <;> linarith [hu.1, hu.2]
    have haK : (a : N) ∈ K := hγ0 ▸ hpath γ t 0 hγ.continuousOn hγA (hγt.symm ▸ hz)
    refine ⟨a, connectedComponentIn_subset _ _ (hK a haK a.2),
      (isPreconnected_range hγ).subset_connectedComponentIn ⟨0, hγ0⟩ ?_ ⟨t, hγt⟩⟩
    rintro _ ⟨u, rfl⟩
    exact (e (a, projIcc (-1) 1 (by norm_num) u)).2
  have hcore : ∀ z ∈ K, z ∈ P.bandCore b ↔ 1 ≤ |P.sign z| := by
    refine fun z hz => ⟨fun hc => not_lt.1 fun hlt => hc.2 ?_, fun h => ⟨part_subset_edge s
      (hKA hz), fun hI => ?_⟩⟩
    · obtain ⟨C, ⟨w, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 (hfB.subset (hband z hz hlt.le))
      refine mem_iUnion.2 ⟨C, (w, t), ⟨trivial, ?_⟩, rfl⟩
      rw [hsign C w t ht] at hlt
      exact abs_lt.1 hlt
    · obtain ⟨C, ⟨w, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 hI
      rw [hsign C w t (Ioo_subset_Icc_self ht)] at h
      exact absurd (abs_lt.2 ht) (not_lt.2 h)
  -- a point of the part beyond the band
  obtain ⟨m, e, hm, he, hes, -, he0⟩ := P.exists_openBand
  set r : ℝ := sideSign s * ((1 + m) / (2 * m))
  have hm0 : 0 < m := by linarith
  have hq : (1 + m) / (2 * m) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
  let l : ℝ → Ioo (-1 : ℝ) 1 := fun u => ⟨sideSign s * ((1 + m) / (2 * m) * (projIcc 0 1
    zero_le_one u).1), by
      have h1 := (projIcc (0 : ℝ) 1 zero_le_one u).2
      cases s <;> simp [sideSign] <;> constructor <;> nlinarith [h1.1, h1.2, hq.1, hq.2]⟩
  have hl : Continuous l := Continuous.subtype_mk (continuous_const.mul
    (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))) _
  set γ : ℝ → N := fun u => (e (⟨x, P.filled_subset hx⟩, l u)).1
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (he.continuous.comp (continuous_const.prodMk hl))
  have hγs : ∀ u, sideSign s * P.sign (γ u) = (1 + m) / 2 * (projIcc 0 1 zero_le_one u).1 :=
    fun u => by
      show sideSign s * P.sign (e (_, l u)).1 = _
      rw [hes]
      show sideSign s * (m * (sideSign s * ((1 + m) / (2 * m) * _))) = _
      rw [mul_left_comm m (sideSign s), ← mul_assoc, hss, one_mul]
      field_simp
  have hγA : ∀ u, γ u ∈ P.part s := fun u => mem_part_iff.2 ⟨(e _).2, by
    rw [hγs]; exact mul_nonneg (by linarith) (projIcc (0 : ℝ) 1 zero_le_one u).2.1⟩
  have hyK : γ 1 ∈ K := by
    refine hpath γ 0 1 hγ.continuousOn (fun u _ => hγA u) ?_
    rw [show γ 0 = x from (congrArg (fun u => (e (_, u)).1) (Subtype.ext (by simp [l, projIcc]))
      ).trans (he0 ⟨x, P.filled_subset hx⟩)]
    exact mem_connectedComponentIn hxA
  set y := γ 1
  have hy1 : 1 < |P.sign y| := by
    have h := hγs 1
    rw [projIcc_right, mul_one] at h
    refine lt_of_lt_of_le (b := sideSign s * P.sign y) (by rw [h]; linarith) ?_
    cases s <;> simp [sideSign, neg_le_abs, le_abs_self]
  have hyS : y ∈ P.edge \ P.filledBand 1 := ⟨part_subset_edge s (hKA hyK), fun hB => by
    obtain ⟨w, -, hyw⟩ := hB
    exact absurd (connectedComponentIn_subset _ _ hyw).2 (not_le.2 hy1)⟩
  have hyf : y ∉ P.filled := fun h => by
    rw [(P.filled_subset h).2, abs_zero] at hy1
    linarith
  -- the component off the filled sutures is the part
  have hoff : P.offFilled y = K \ P.filled := by
    refine Subset.antisymm (fun z hz => ?_) ?_
    · have hyZ : y ∈ P.edge \ P.filled := ⟨hyS.1, hyf⟩
      set S := P.offFilled y
      have hSZ : S ⊆ P.edge \ P.filled := connectedComponentIn_subset _ _
      have : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
      have hcl : IsClosed (Subtype.val ⁻¹' K : Set S) :=
        ((P.finite_parts s).2 x hxA).preimage continuous_subtype_val
      have hop : IsOpen (Subtype.val ⁻¹' K : Set S) := isOpen_iff_mem_nhds.2 fun w hw => by
        have h0 : P.sign w.1 ≠ 0 := fun h => (hSZ w.2).2
          (connectedComponentIn_subset _ _ (hK w.1 hw ⟨(hSZ w.2).1, h⟩))
        exact (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto w,
          Eventually.of_forall fun v => (hSZ v.2).1⟩).eventually
            (part_component_mem_nhdsWithin hw h0)
      have huniv := IsClopen.eq_univ ⟨hcl, hop⟩
        ⟨⟨y, mem_connectedComponentIn hyZ⟩, hyK⟩
      exact ⟨huniv.ge (mem_univ (⟨z, hz⟩ : S)), (hSZ hz).2⟩
    · exact (isPreconnected_part_sdiff (part_eq s) hxA P.filled_subset).subset_connectedComponentIn
        ⟨hyK, hyf⟩ fun z hz => ⟨part_subset_edge s (hKA hz.1), hz.2⟩
  have hX : P.offFilled y ∩ P.bandCore b = {z | z ∈ K ∧ 1 ≤ |P.sign z|} := by
    rw [hoff]
    ext z
    exact ⟨fun h => ⟨h.1.1, (hcore z h.1.1).1 h.2⟩,
      fun h => ⟨⟨h.1, (hb.core_subset ((hcore z h.1).2 h.2)).2⟩, (hcore z h.1).2 h.2⟩⟩
  have hXχ : eulerCharacteristic ↥(P.offFilled y ∩ P.bandCore b) = 1 := by
    rw [hX, ← hχ]
    exact eulerCharacteristic_raised hN (part_eq s) hxA (fun _ => ⟨zero_le_one, le_rfl⟩)
      fun _ _ _ => Eventually.of_forall fun _ => rfl
  -- its only side of a band is that of the filled suture
  let C₀ : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
  have hsides : P.bandSides b y = {(C₀, s)} := by
    ext ⟨C, s'⟩
    have hsg := hsign C 1 _ (sideSign_mem s')
    have h0 : b C (1, 0) ∈ (C : Set N) := hb.zero C ▸ ⟨((1 : Circle), (0 : ℝ)), ⟨trivial, rfl⟩, rfl⟩
    set β : ℝ → N := fun u => b C (1, sideSign s' * (projIcc 0 1 zero_le_one u).1)
    have hβ : Continuous β := (hb.continuousOn C).comp_continuous (continuous_const.prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)))
      fun u => ⟨trivial, side_mem (projIcc (0 : ℝ) 1 zero_le_one u).2⟩
    have hβA : s' = s → ∀ u, β u ∈ P.part s := fun hs u => by
      have hu := side_mem (σ := s') (projIcc (0 : ℝ) 1 zero_le_one u).2
      refine mem_part_iff.2 ⟨hb.mapsTo C ⟨trivial, hu⟩, ?_⟩
      show 0 ≤ sideSign s * P.sign (b C (1, _))
      rw [hsign C 1 _ hu, hs, ← mul_assoc, hss, one_mul]
      exact (projIcc (0 : ℝ) 1 zero_le_one u).2.1
    have hβ0 : β 0 = b C (1, 0) := by simp [β, projIcc]
    have hβ1 : β 1 = b C (1, sideSign s') := by simp [β, projIcc]
    show b C (1, sideSign s') ∈ P.offFilled y ↔ _
    rw [hoff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨h, -⟩
      obtain rfl : s' = s := by
        have h1 := (mem_part_iff.1 (hKA h)).2
        rw [hsg] at h1
        cases s <;> cases s' <;> first | rfl | (simp [sideSign] at h1; linarith)
      refine ⟨Subtype.ext ?_, rfl⟩
      have h2 := hK _ (hβ0 ▸ hpath β 1 0 hβ.continuousOn (fun u _ => hβA rfl u) (hβ1 ▸ h))
        (P.filled_subset (filledCircle_subset C h0))
      obtain ⟨w, hw, hwC⟩ := C.2
      rw [← hwC] at h0
      show (C : Set N) = connectedComponentIn P.filled x
      rw [← hwC, connectedComponentIn_eq h0, ← connectedComponentIn_eq h2]
    · rintro ⟨rfl, hs'⟩
      refine ⟨hβ1 ▸ hpath β 0 1 hβ.continuousOn (fun u _ => hβA hs' u) ?_, fun hf => ?_⟩
      · rw [hβ0]
        exact connectedComponentIn_mono x (P.filled_subset.trans (sutures_subset_part s)) h0
      · have := (hb.mem_filled_iff (sideSign_mem s')).1 hf
        cases s' <;> simp [sideSign] at this
  -- the count
  obtain ⟨b', hb', heq, hn⟩ := P.exists_bands_of_component hyS
  obtain ⟨f, -⟩ := hb.exists_homotopyEquiv (y := y)
  obtain ⟨f', -⟩ := hb'.exists_homotopyEquiv (y := y)
  refine ⟨y, hyS, ?_⟩
  simp only
  rw [hn, heq, eulerCharacteristic_eq_of_homotopyEquiv (f'.trans f.symm), ← hb.bandSides_eq hb',
    hsides, ncard_singleton, hXχ]
  norm_num

end Canon.Sutured.Piece

end
