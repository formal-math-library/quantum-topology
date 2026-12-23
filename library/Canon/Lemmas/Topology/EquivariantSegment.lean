import Canon.Lemmas.Topology.EquivariantGluing
import Canon.Lemmas.Topology.EquivariantMap

/-!
# Equivariant segments in a universal bundle

The total space of a universal principal bundle is contractible, and its points can be joined by
paths that depend continuously on the two ends and are carried to each other by the group.  So two
equivariant maps into it have a homotopy through equivariant maps that is natural in them.

## Main result

* `IsUniversalPrincipalBundle.exists_equivariantSegment`: the paths.
-/

open Set Topology

namespace IsUniversalPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG BG : Type*}
  [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {π : EG → BG}

/-- **Equivariant segments.** For a universal principal bundle there is a continuous family of
paths in the total space, one from each point to each other point, that the group permutes. -/
theorem exists_equivariantSegment (h : IsUniversalPrincipalBundle G π) :
    ∃ S : C((EG × EG) × ℝ, EG), (∀ (g : G) a t, S (g • a, t) = g • S (a, t)) ∧
      (∀ a, S (a, 0) = a.1) ∧ ∀ a, S (a, 1) = a.2 := by
  have hπ : IsPrincipalBundle G π := .of_isUniversalPrincipalBundle h
  have hs : ContinuousSMul G EG := hπ.continuousSMul
  have hE : ContractibleSpace EG := h.2.2.2.2
  obtain ⟨ι, ρ, c, hc⟩ := h.1
  obtain ⟨r, W, j, hr0, hrpos, hrfin, hW, hrW, hj⟩ := ρ.exists_seq_refinement
  have hp : Continuous fun a : EG × EG => π a.1 := hπ.continuous.comp continuous_fst
  have hsrc : ∀ n (a : EG × EG), π a.1 ∈ W n → a.1 ∈ (c (j n (π a.1))).source := fun n a ha => by
    rw [(c _).mem_source]
    exact (hc _).1 (subset_tsupport _ (hj n _ ha).1)
  have hfA : ContinuousOn
      (fun x : (EG × EG) × ℝ => if x.2 < 1 / 2 then x.1.1 else x.1.2)
      {x | min 1 |2 * x.2 - 1| ≠ 0} := by
    rintro ⟨a, t⟩ hx
    have ht : t ≠ 1 / 2 := fun h2 => hx (by
      show min 1 |2 * t - 1| = 0
      rw [h2]
      norm_num)
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hO : IsOpen {x : (EG × EG) × ℝ | x.2 < 1 / 2} :=
        isOpen_lt continuous_snd continuous_const
      exact ((continuous_fst.comp continuous_fst).continuousOn.congr
        fun x hx => if_pos hx).continuousAt (hO.mem_nhds hlt)
    · have hO : IsOpen {x : (EG × EG) × ℝ | 1 / 2 < x.2} :=
        isOpen_lt continuous_const continuous_snd
      exact ((continuous_snd.comp continuous_fst).continuousOn.congr
        fun x hx => if_neg (not_lt.2 (le_of_lt hx))).continuousAt (hO.mem_nhds hgt)
  obtain ⟨Φ, hΦ, hΦA⟩ := IsPrincipalBundle.exists_continuousMap_prod_smul_of_weights
    (G := G) (E := EG × EG) (Y := EG) (T := ℝ)
    (fun n => (fun a : EG × EG => π a.1) ⁻¹' W n)
    (fun n a => (c (j n (π a.1)) a.1).2⁻¹) (fun n a => r n (π a.1)) (fun t => min 1 |2 * t - 1|)
    (fun x => if x.2 < 1 / 2 then x.1.1 else x.1.2)
    (fun n => (hW n).preimage hp)
    (fun n a ha => by
      refine ContinuousAt.continuousWithinAt ?_
      have hev : ∀ᶠ b in 𝓝 a, (c (j n (π a.1)) b.1).2⁻¹ = (c (j n (π b.1)) b.1).2⁻¹ := by
        filter_upwards [hp.continuousAt.eventually (hj n _ ha).2] with b hb
        rw [hb]
      exact (((c _).continuousOn_toFun.snd.inv).continuousAt
        ((c _).open_source.mem_nhds (hsrc n a ha))).comp continuous_fst.continuousAt |>.congr hev)
    (fun n a ha g => by
      have hpa : π (g • a).1 = π a.1 := hπ.map_smul g a.1
      refine ⟨by rw [mem_preimage, hpa]; exact ha, ?_⟩
      rw [hpa]
      show (c (j n (π a.1)) (g • a.1)).2⁻¹ = _
      rw [((hc _).2 a.1 (hsrc n a ha) g).2, mul_inv_rev, inv_inv])
    (fun n => (r n).continuous.comp hp) (fun n a => hr0 n (π a.1))
    (fun n g a => congrArg (r n) (hπ.map_smul g a.1))
    (fun n a ha => hrW n (tsupport_comp_subset_preimage (r n) hp ha))
    (fun a => by
      obtain ⟨V, hV, N, hN⟩ := hrfin (π a.1)
      exact ⟨_, hp.continuousAt hV, N, fun n hn b hb => hN n hn (π b.1) hb⟩)
    (fun a => hrpos (π a.1)) (by fun_prop) (fun t => le_min zero_le_one (abs_nonneg _))
    (fun t => min_le_left _ _) hfA (fun g a t _ => by
      show (if t < 1 / 2 then g • a.1 else g • a.2) = g • (if t < 1 / 2 then a.1 else a.2)
      split_ifs <;> rfl)
  refine ⟨Φ, hΦ, fun a => ?_, fun a => ?_⟩
  · rw [hΦA a 0 (by norm_num)]
    exact if_pos (by norm_num)
  · rw [hΦA a 1 (by norm_num)]
    exact if_neg (by norm_num)

end IsUniversalPrincipalBundle
