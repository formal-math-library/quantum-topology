/-
Regular levels of a connected Morse surface bounded by several circles.
-/
import Canon.Lemmas.Bordism.ComponentOrthogonal
import Canon.Lemmas.Bordism.MorseSurfaceBottom
import Canon.Lemmas.Bordism.RegularLevels

/-!
# Regular levels of a connected Morse surface bounded by several circles

The levels of `BordismB.IsMorseOn.exists_regular_levels` for a surface with any nonempty outgoing
end.  Near the top the level is a copy of the end, moved along the collar, so that two of its
points joined above it are joined in it.

## Main results

* `TopologicalFour.Lasagna.exists_forall_level_near_top`: the levels near the outgoing end.
* `TopologicalFour.Lasagna.exists_regular_levels_of_nonempty`: the regular levels, the Euler count
  and the joinedness of the level circles.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace TopologicalFour.Lasagna

open BordismB

/-- **The levels near the outgoing end.**  For a level `T ≤ 1` close to `1` every point of the
level is joined inside `f⁻¹ [T, 1]` to a point of the end and conversely, and two points of the
level joined there are joined inside the level. -/
theorem exists_forall_level_near_top {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {f : W.carrier → ℝ} (hf : IsMorseOn W f 0 1) :
    ∃ ε > 0, ∀ T, 1 - ε < T → T ≤ 1 →
      (∀ x, f x = T → ∃ y, f y = 1 ∧ y ∈ connectedComponentIn (f ⁻¹' Icc T 1) x) ∧
      (∀ y, f y = 1 → ∃ x, f x = T ∧ y ∈ connectedComponentIn (f ⁻¹' Icc T 1) x) ∧
      ∀ x x', f x = T → f x' = T → x' ∈ connectedComponentIn (f ⁻¹' Icc T 1) x →
        x' ∈ connectedComponentIn (f ⁻¹' {T}) x := by
  obtain ⟨ε₀, hε₀, hcol⟩ := hf.outCollar
  obtain ⟨ε₁, hε₁, hout⟩ := hf.exists_outCollar_eq
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun T hT hT1 => ?_⟩
  have hTε : 1 - T < ε₀ := by linarith [min_le_left ε₀ ε₁]
  have hT1' : 1 - ε₁ < T := by linarith [min_le_right ε₀ ε₁]
  have hval : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 - T → ∀ q : N.carrier,
      f (W.outCollar (halfLineMk τ, q)) = 1 - τ := by
    intro τ hτ hτT q
    have h1 : halfLineCoord (halfLineMk τ) = τ := halfLineCoord_mk_of_nonneg hτ
    refine (hcol (halfLineMk τ, q) ?_).trans ?_
    · show halfLineCoord (halfLineMk τ) < ε₀
      linarith
    · show 1 - halfLineCoord (halfLineMk τ) = 1 - τ
      rw [h1]
  have hσ : 0 ≤ 1 - T := by linarith
  have hlevel : ∀ q, W.outCollar (halfLineMk (1 - T), q) ∈ f ⁻¹' {T} := fun q => by
    show f _ = T
    rw [hval _ hσ le_rfl q]
    ring
  have hseg : ∀ q : N.carrier, W.outCollar (halfLineMk 0, q) ∈
      connectedComponentIn (f ⁻¹' Icc T 1) (W.outCollar (halfLineMk (1 - T), q)) := by
    intro q
    have hc : Continuous fun τ : ℝ => W.outCollar (halfLineMk τ, q) :=
      W.continuous_outCollar.comp (continuous_halfLineMk.prodMk continuous_const)
    refine (isPreconnected_Icc.image _ hc.continuousOn).subset_connectedComponentIn
      ⟨1 - T, ⟨hσ, le_rfl⟩, rfl⟩ ?_ ⟨0, ⟨le_rfl, hσ⟩, rfl⟩
    rintro _ ⟨τ, hτ, rfl⟩
    show f (W.outCollar (halfLineMk τ, q)) ∈ Icc T 1
    rw [hval τ hτ.1 hτ.2]
    exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨fun x hx => ?_, fun y hy => ?_, fun x x' hx hx' hxx' => ?_⟩
  · obtain ⟨q, hq⟩ := hout x (by rw [hx]; exact hT1')
    rw [hx] at hq
    exact ⟨_, (hval 0 le_rfl hσ q).trans (sub_zero 1), hq ▸ hseg q⟩
  · obtain ⟨q, hq⟩ := hout y (by rw [hy]; linarith)
    rw [hy, sub_self] at hq
    exact ⟨_, hlevel q, hq ▸ hseg q⟩
  · obtain ⟨q, hq⟩ := hout x (by rw [hx]; exact hT1')
    obtain ⟨q', hq'⟩ := hout x' (by rw [hx']; exact hT1')
    rw [hx] at hq
    rw [hx'] at hq'
    set C : Set W.carrier := connectedComponentIn (f ⁻¹' Icc T 1) x with hC
    have hCrange : C ⊆ range W.outCollar := fun w hw => by
      have hwI : f w ∈ Icc T 1 := connectedComponentIn_subset (f ⁻¹' Icc T 1) x hw
      obtain ⟨r, hr⟩ := hout w (lt_of_lt_of_le hT1' hwI.1)
      exact ⟨_, hr⟩
    have hpre : IsPreconnected (Prod.snd '' (W.outCollar ⁻¹' C)) :=
      (isPreconnected_connectedComponentIn.preimage_of_isOpenMap
        W.isOpenEmbedding_outCollar.injective W.isOpenEmbedding_outCollar.isOpenMap hCrange).image
        _ continuousOn_snd
    have hxI : x ∈ f ⁻¹' Icc T 1 := ⟨hx.ge, hx.le.trans hT1⟩
    have hqC : q ∈ Prod.snd '' (W.outCollar ⁻¹' C) :=
      ⟨(halfLineMk (1 - T), q), by rw [mem_preimage, hq]; exact mem_connectedComponentIn hxI, rfl⟩
    have hq'C : q' ∈ Prod.snd '' (W.outCollar ⁻¹' C) :=
      ⟨(halfLineMk (1 - T), q'), by rw [mem_preimage, hq']; exact hxx', rfl⟩
    have hc : Continuous fun r : N.carrier => W.outCollar (halfLineMk (1 - T), r) :=
      W.continuous_outCollar.comp (continuous_const.prodMk continuous_id)
    exact (hpre.image _ hc.continuousOn).subset_connectedComponentIn ⟨q, hqC, hq⟩
      (by rintro _ ⟨r, -, rfl⟩; exact hlevel r) ⟨q', hq'C, hq'⟩

section Slicing

open BordismB.AdaptedMorseFunction

variable {N : ClosedOrientedManifold 1} {W : BordismB (ClosedOrientedManifold.empty 1) N}
  {f : AdaptedMorseFunction W} {q : ℕ}
  {oin : Fin 0 ≃ ConnectedComponents (ClosedOrientedManifold.empty 1).carrier}
  {oout : Fin q ≃ ConnectedComponents N.carrier}

/-- A Morse function adapted to a bordism without incoming end and with an outgoing end has a
critical point, namely the lowest one. -/
theorem exists_isCriticalPoint_of_nonempty [Nonempty N.carrier]
    (hf : IsMorseOn W f.toFun 0 1) :
    ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x := by
  obtain ⟨ε, hε, hcol⟩ := hf.outCollar
  obtain ⟨q⟩ := ‹Nonempty N.carrier›
  have hx₀ : f.toFun (W.outCollar (halfLineMk (ε / 2), q)) < 1 := by
    have h1 : halfLineCoord (halfLineMk (ε / 2)) = ε / 2 :=
      halfLineCoord_mk_of_nonneg (half_pos hε).le
    have h2 := hcol (halfLineMk (ε / 2), q) (by
      show halfLineCoord (halfLineMk (ε / 2)) < ε
      rw [h1]
      exact half_lt_self hε)
    rw [h2]
    show 1 - halfLineCoord (halfLineMk (ε / 2)) < 1
    rw [h1]
    linarith
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn
    ⟨W.outCollar (halfLineMk (ε / 2), q), mem_univ _⟩
    hf.contMDiff.continuous.continuousOn
  have hxlt : f.toFun x < 1 := (hx (mem_univ _)).trans_lt hx₀
  have hxint : (𝓡∂ 2).IsInteriorPoint x := by
    by_contra h
    rw [← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at h
    exact hxlt.ne (hf.eq_of_mem_boundary h)
  exact ⟨x, Manifold.isCriticalPoint_of_isLocalMin hxint (hf.contMDiff.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun z => hx (mem_univ z))⟩

/-- **The critical points of a slicing of a surface without incoming end.**  Every slab of a
slicing of a connected bordism from the empty manifold to `q` circles contains exactly one
critical point `zs i`, the first one is a minimum and its slab is connected, and the signed count
of the critical points, `-1` for the index `1` and `1` otherwise, is `2 - 2 g - q`. -/
theorem exists_critical_of_slicing [ConnectedSpace W.carrier] [Nonempty N.carrier]
    (s : f.Slicing oin oout) (hf : IsMorseOn W f.toFun 0 1)
    (x₀ : W.carrier) :
    ∃ zs : Fin s.slabs → W.carrier,
      (∀ i, IsCriticalPoint (𝓡∂ 2) f.toFun (zs i) ∧
        f.toFun (zs i) ∈ Ioo (s.level i.castSucc) (s.level i.succ)) ∧
      (∀ i x, IsCriticalPoint (𝓡∂ 2) f.toFun x → x ∈ s.slab i → x = zs i) ∧
      (∀ i : Fin s.slabs, i.val = 0 → morseIndexB (𝓡∂ 2) f.toFun (zs i) = 0 ∧
        ∀ y ∈ s.slab i, y ∈ connectedComponentIn (s.slab i) (zs i)) ∧
      ∑ i, (if morseIndexB (𝓡∂ 2) f.toFun (zs i) = 1 then (-1 : ℤ) else 1) =
        2 - 2 * (genus W (ConnectedComponents.mk x₀) : ℤ) - q := by
  classical
  obtain ⟨xc, hxc⟩ := exists_isCriticalPoint_of_nonempty hf
  have hc : ∃ x, IsNondegenerateCriticalPointB (𝓡∂ 2) f.toFun x := ⟨xc, f.nondegenerate xc hxc⟩
  have hex : ∀ i : Fin s.slabs, ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
      f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) := by
    intro i
    rcases s.existsUnique_critical i with ⟨x, hx, -⟩ | ⟨-, hn⟩
    · exact ⟨x, hx⟩
    · exact absurd hxc (hn xc)
  choose zs hzs using hex
  have huniq : ∀ i x, IsCriticalPoint (𝓡∂ 2) f.toFun x → x ∈ s.slab i → x = zs i :=
    fun i x hx hxs => s.eq_of_isCriticalPoint_of_mem_slab i hx (hzs i).1 hxs
      (Ioo_subset_Icc_self (hzs i).2)
  refine ⟨zs, hzs, huniq, ?_, ?_⟩
  · -- the first slab
    intro i hi
    have hi0 : i.castSucc = 0 := Fin.ext (by simp [hi])
    have hcount : s.count i.castSucc = 0 := by rw [hi0, s.count_zero]
    have hcirc : Nonempty BordismB.circle.carrier := ⟨(1 : Circle)⟩
    have hsum : Nonempty (BordismB.circle.sum BordismB.circle).carrier := ⟨Sum.inl (1 : Circle)⟩
    -- no component of the first slab has a circle of the lower level
    have hno : ∀ {M' N' : ClosedOrientedManifold 1} (E : BordismB M' N') (y : W.carrier),
        Nonempty M'.carrier →
        ¬ HasFormBetween W f.toFun (s.level i.castSucc) (s.level i.succ) y E := by
      intro M' N' E y hM h
      obtain ⟨d, -⟩ := Slicing.exists_incoming_eq h
      exact Nat.not_lt_zero _ (lt_of_lt_of_eq d.isLt hcount)
    obtain ⟨x, hx, h⟩ := s.exists_isElementaryBetween hc i
    have hxs : x ∈ s.slab i := by
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩ <;> exact h.1
    have hxz : x = zs i :=
      huniq i x hx.2.1 hxs
    rcases h with ⟨h0, h⟩ | ⟨-, h⟩ | ⟨-, h | h⟩
    · refine ⟨hxz ▸ h0, fun y hy => ?_⟩
      by_contra hyx
      rw [← hxz] at hyx
      exact hno _ y hcirc (h.2.2 y hy hyx)
    · exact absurd h.2.1 (hno _ x hcirc)
    · exact absurd h.2.1 (hno _ x hsum)
    · exact absurd h.2.1 (hno _ x hcirc)
  · -- the Euler characteristic
    have hE := s.card_index_zero_add_card_index_two_sub_of_connected x₀
    have hiff : ∀ (i : Fin s.slabs) (j : ℕ), (∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
        f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        morseIndexB (𝓡∂ 2) f.toFun x = j) ↔ morseIndexB (𝓡∂ 2) f.toFun (zs i) = j := by
      intro i j
      constructor
      · rintro ⟨x, hx, hxI, rfl⟩
        rw [huniq i x hx (Ioo_subset_Icc_self hxI)]
      · intro h
        exact ⟨zs i, (hzs i).1, (hzs i).2, h⟩
    have hcard : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, IsCriticalPoint (𝓡∂ 2) f.toFun x ∧
          f.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          morseIndexB (𝓡∂ 2) f.toFun x = j} =
        ∑ i : Fin s.slabs, if morseIndexB (𝓡∂ 2) f.toFun (zs i) = j then 1 else 0 := by
      intro j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hj : morseIndexB (𝓡∂ 2) f.toFun (zs i) = j
      · rw [if_pos hj, if_pos ((hiff i j).2 hj)]
      · rw [if_neg hj, if_neg fun h => hj ((hiff i j).1 h)]
    have hidx : ∀ i, morseIndexB (𝓡∂ 2) f.toFun (zs i) = 0 ∨
        morseIndexB (𝓡∂ 2) f.toFun (zs i) = 1 ∨ morseIndexB (𝓡∂ 2) f.toFun (zs i) = 2 := by
      intro i
      obtain ⟨k, hk, hcase⟩ := s.exists_morseIndex_slab hc i
      have hki : morseIndexB (𝓡∂ 2) f.toFun (zs i) = k :=
        ((hk _).1 ⟨zs i, (hzs i).1, (hzs i).2, rfl⟩)
      rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (hki.trans h)
      · exact Or.inr (Or.inr (hki.trans h))
      · exact Or.inr (Or.inl (hki.trans h))
      · exact Or.inr (Or.inl (hki.trans h))
    have hterm : ∀ i, (if morseIndexB (𝓡∂ 2) f.toFun (zs i) = 1 then (-1 : ℤ) else 1) =
        ((if morseIndexB (𝓡∂ 2) f.toFun (zs i) = 0 then 1 else 0 : ℕ) : ℤ) +
          ((if morseIndexB (𝓡∂ 2) f.toFun (zs i) = 2 then 1 else 0 : ℕ) : ℤ) -
          ((if morseIndexB (𝓡∂ 2) f.toFun (zs i) = 1 then 1 else 0 : ℕ) : ℤ) := by
      intro i
      rcases hidx i with h | h | h <;> rw [h] <;> norm_num
    rw [hcard 0, hcard 2, hcard 1] at hE
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    push_cast at hE ⊢
    linarith

end Slicing

open Classical in
/-- **Regular levels of a connected Morse surface bounded by several circles.**  The conclusion
of `BordismB.IsMorseOn.exists_regular_levels` for a bordism to a nonempty `N` with `q`
components; the signed count of the critical points above the first level is `1 - 2 g - q`. -/
theorem exists_regular_levels_of_nonempty {N : ClosedOrientedManifold 1} [Nonempty N.carrier]
    {W : BordismB (ClosedOrientedManifold.empty 1) N} {f : W.carrier → ℝ}
    (hf : IsMorseOn W f 0 1) (hinj : InjOn f (criticalSet W f)) [ConnectedSpace W.carrier]
    (x₀ : W.carrier) :
    ∃ p₀ ∈ criticalSet W f, (∀ x ∈ criticalSet W f, f p₀ ≤ f x) ∧ ∀ ε > 0, ∀ δ > 0,
      ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (z : Fin m → W.carrier) (η : ℝ),
        StrictMono t ∧ t 0 < f p₀ + ε ∧ 1 - δ < t (Fin.last m) ∧ 0 < η ∧ f p₀ < t 0 - η ∧
        t (Fin.last m) + η < 1 ∧
        (∀ j, ∀ x ∈ criticalSet W f, f x ∉ Icc (t j - η) (t j + η)) ∧
        (∀ i : Fin m,
          (z i ∈ criticalSet W f ∧ f (z i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
            ∀ x ∈ criticalSet W f, f x ∈ Icc (t i.castSucc) (t i.succ) → x = z i) ∨
          (z i ∉ criticalSet W f ∧
            ∀ x ∈ criticalSet W f, f x ∉ Icc (t i.castSucc) (t i.succ))) ∧
        (∑ i : Fin m, (if z i ∈ criticalSet W f then
            (if Manifold.morseIndexB (𝓡∂ 2) f (z i) = 1 then (-1 : ℤ) else 1) else 0) =
          1 - 2 * (genus W (ConnectedComponents.mk x₀) : ℤ) -
            Nat.card (ConnectedComponents N.carrier)) ∧
        ∀ (n : Fin (m + 1) → ℕ) (C : ∀ j, Fin (n j) → Set W.carrier),
          (∀ j, Function.Injective (C j)) →
          (∀ j, Set.range (C j) =
            {A | ∃ x, f x = t j ∧ A = connectedComponentIn (f ⁻¹' {t j}) x}) →
          ∀ R : ∀ i : Fin m, Fin (n i.castSucc) → Fin (n i.succ) → Prop,
            (∀ i a b, R i a b → ∃ x ∈ C i.castSucc a, ∃ y ∈ C i.succ b,
              y ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) x) →
            (∀ i a, (∃ b, R i a b) ∨ (z i ∈ criticalSet W f ∧
              Manifold.morseIndexB (𝓡∂ 2) f (z i) = 2 ∧ ∃ x ∈ C i.castSucc a,
                z i ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) x)) →
            (∀ i b, (∃ a, R i a b) ∨ (z i ∈ criticalSet W f ∧
              Manifold.morseIndexB (𝓡∂ 2) f (z i) = 0 ∧ ∃ y ∈ C i.succ b,
                z i ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) y)) →
            ∀ S : ∀ j, Fin (n j) → Bool,
              (∀ (i : Fin m) a b, R i a b → S i.castSucc a = S i.succ b) →
              ∀ j a j' a', S j a = S j' a' := by
  obtain ⟨F, rfl⟩ := hf.exists_adaptedMorseFunction hinj
  -- a slicing
  have hfin : Finite (ConnectedComponents N.carrier) := N.finite_connectedComponents
  obtain ⟨s⟩ := F.nonempty_slicing
    (Equiv.equivOfIsEmpty (Fin 0) (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier))
    (Finite.equivFin (ConnectedComponents N.carrier)).symm
  obtain ⟨zs, hzs, hzsu, hzs0, heuler⟩ := exists_critical_of_slicing s hf x₀
  have hm : 0 < s.slabs := s.slabs_pos
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin s.slabs, i0.val = 0 := ⟨⟨0, hm⟩, rfl⟩
  obtain ⟨il, hil⟩ : ∃ il : Fin s.slabs, il.val + 1 = s.slabs :=
    ⟨⟨s.slabs - 1, by omega⟩, by simp only; omega⟩
  have hcs0 : ∀ i : Fin s.slabs, i.val = 0 → i.castSucc = 0 := fun i hi =>
    Fin.ext (by simp [hi])
  have hcsne : ∀ i : Fin s.slabs, i.val ≠ 0 → i.castSucc ≠ 0 := fun i hi h =>
    hi (by simpa using congrArg Fin.val h)
  have hsl : ∀ i : Fin s.slabs, i.val + 1 = s.slabs → i.succ = Fin.last s.slabs := fun i hi =>
    Fin.ext (by simp [hi])
  have hsne : ∀ i : Fin s.slabs, i.val + 1 ≠ s.slabs → i.succ ≠ Fin.last s.slabs := fun i hi h =>
    hi (by simpa using congrArg Fin.val h)
  have hcrit : ∀ x, x ∈ criticalSet W F.toFun → ∃ i, x = zs i := by
    intro x hx
    obtain ⟨i, hi⟩ := s.exists_mem_slab x
    exact ⟨i, hzsu i x hx hi⟩
  have hlev0 : s.level i0.castSucc = 0 := by rw [hcs0 i0 hi0, s.level_zero]
  have hlevl : s.level il.succ = 1 := by rw [hsl il hil, s.level_last]
  have hmono := s.strictMono_level
  -- the values of the critical points are ordered as the slabs
  have hlt_of_lt : ∀ i i' : Fin s.slabs, i < i' → s.level i.succ ≤ s.level i'.castSucc :=
    fun i i' h => hmono.monotone (Fin.succ_le_castSucc_iff.2 h)
  refine ⟨zs i0, (hzs i0).1, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := hcrit x hx
    rcases eq_or_lt_of_le (show i0 ≤ i from Fin.le_def.2 (by omega)) with h | h
    · rw [h]
    · exact ((hzs i0).2.2.trans_le (hlt_of_lt i0 i h)).le.trans (hzs i).2.1.le
  intro ε hε δ hδ
  -- the critical values
  have hv0 : 0 < F.toFun (zs i0) := by
    have := (hzs i0).2.1
    rwa [hlev0] at this
  have hvl : F.toFun (zs il) < 1 := by
    have := (hzs il).2.2
    rwa [hlevl] at this
  -- the first level
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = F.toFun (zs i0) +
      min ε (s.level i0.succ - F.toFun (zs i0)) / 2 := ⟨_, rfl⟩
  have hgap : 0 < s.level i0.succ - F.toFun (zs i0) := sub_pos.2 (hzs i0).2.2
  have hmin0 : 0 < min ε (s.level i0.succ - F.toFun (zs i0)) := lt_min hε hgap
  have ht₀a : F.toFun (zs i0) < t₀ := by rw [ht₀]; linarith
  have ht₀b : t₀ < F.toFun (zs i0) + ε := by
    rw [ht₀]; linarith [min_le_left ε (s.level i0.succ - F.toFun (zs i0))]
  have ht₀c : t₀ < s.level i0.succ := by
    rw [ht₀]; linarith [min_le_right ε (s.level i0.succ - F.toFun (zs i0))]
  have hl1 : ∀ j : Fin (s.slabs + 1), s.level j ≤ 1 := fun j => (s.level_mem_Icc j).2
  -- the last level
  obtain ⟨εc, hεc, hcol⟩ := exists_forall_level_near_top hf
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (1 - δ) (max (F.toFun (zs il))
      (max (s.level il.castSucc) (max t₀ (1 - εc)))) := ⟨_, rfl⟩
  have hB1 : 1 - δ ≤ B := by rw [hB]; exact le_max_left _ _
  have hB2 : F.toFun (zs il) ≤ B := by
    rw [hB]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hB3 : s.level il.castSucc ≤ B := by
    rw [hB]
    exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hB4 : t₀ ≤ B := by
    rw [hB]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hB5 : 1 - εc ≤ B := by
    rw [hB]
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hBlt : B < 1 := by
    rw [hB]
    refine max_lt (by linarith) (max_lt hvl (max_lt ?_ (max_lt ?_ (by linarith))))
    · exact lt_of_lt_of_le (hmono (Fin.castSucc_lt_succ (i := il))) (hl1 _)
    · exact lt_of_lt_of_le ht₀c (hl1 _)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (B + 1) / 2 := ⟨_, rfl⟩
  have hBT : B < T := by rw [hT]; linarith
  have hT1 : T < 1 := by rw [hT]; linarith
  -- the levels
  obtain ⟨t, ht⟩ : ∃ t : Fin (s.slabs + 1) → ℝ, t = fun j =>
      if j = 0 then t₀ else if j = Fin.last s.slabs then T else s.level j := ⟨_, rfl⟩
  have hlast0 : Fin.last s.slabs ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  have ht0 : t 0 = t₀ := by rw [ht]; simp
  have htl : t (Fin.last s.slabs) = T := by rw [ht]; simp [hlast0]
  have htm : ∀ j : Fin (s.slabs + 1), j ≠ 0 → j ≠ Fin.last s.slabs → t j = s.level j := by
    intro j h0 hl
    rw [ht]; simp [h0, hl]
  have hA : ∀ i : Fin s.slabs, t i.castSucc = if i.val = 0 then t₀ else s.level i.castSucc := by
    intro i
    by_cases hi : i.val = 0
    · rw [if_pos hi, hcs0 i hi, ht0]
    · rw [if_neg hi, htm _ (hcsne i hi) (Fin.castSucc_lt_last i).ne]
  have hBB : ∀ i : Fin s.slabs, t i.succ = if i.val + 1 = s.slabs then T else s.level i.succ := by
    intro i
    by_cases hi : i.val + 1 = s.slabs
    · rw [if_pos hi, hsl i hi, htl]
    · rw [if_neg hi, htm _ (Fin.succ_ne_zero i) (hsne i hi)]
  have hi0eq : ∀ i : Fin s.slabs, i.val = 0 → i = i0 := fun i hi => Fin.ext (by rw [hi, hi0])
  have hileq : ∀ i : Fin s.slabs, i.val + 1 = s.slabs → i = il := fun i hi =>
    Fin.ext (by omega)
  have htmono : StrictMono t := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    rw [hA i, hBB i]
    by_cases h1 : i.val = 0 <;> by_cases h2 : i.val + 1 = s.slabs
    · rw [if_pos h1, if_pos h2]; linarith
    · rw [if_pos h1, if_neg h2, hi0eq i h1]; exact ht₀c
    · rw [if_neg h1, if_pos h2, hileq i h2]; linarith
    · rw [if_neg h1, if_neg h2]; exact hmono Fin.castSucc_lt_succ
  -- the levels against the levels of the slicing
  have htle : ∀ i : Fin s.slabs, t i.succ ≤ s.level i.succ := by
    intro i
    rw [hBB i]
    by_cases h2 : i.val + 1 = s.slabs
    · rw [if_pos h2, hileq i h2, hlevl]; exact hT1.le
    · rw [if_neg h2]
  have htge : ∀ i : Fin s.slabs, s.level i.castSucc ≤ t i.castSucc := by
    intro i
    rw [hA i]
    by_cases h1 : i.val = 0
    · rw [if_pos h1, hi0eq i h1, hlev0]; linarith
    · rw [if_neg h1]
  -- the critical values against the levels
  have hzT : ∀ i, F.toFun (zs i) < T := by
    intro i
    rcases eq_or_lt_of_le (show i ≤ il from Fin.le_def.2 (by omega)) with h | h
    · rw [h]; linarith
    · exact lt_of_lt_of_le ((hzs i).2.2.trans_le (hlt_of_lt i il h)) (hB3.trans hBT.le)
  have hz0 : ∀ i : Fin s.slabs, i.val ≠ 0 → s.level i0.succ < F.toFun (zs i) := by
    intro i hi
    have h : i0 < i := Fin.lt_def.2 (by omega)
    exact (hlt_of_lt i0 i h).trans_lt (hzs i).2.1
  have hne : ∀ (j : Fin (s.slabs + 1)) (i : Fin s.slabs), F.toFun (zs i) ≠ t j := by
    intro j i
    by_cases h0 : j = 0
    · rw [h0, ht0]
      by_cases hi : i.val = 0
      · rw [hi0eq i hi]; exact ht₀a.ne
      · exact (ht₀c.trans (hz0 i hi)).ne'
    · by_cases hl : j = Fin.last s.slabs
      · rw [hl, htl]; exact (hzT i).ne
      · rw [htm j h0 hl]; exact s.regular _ (hzs i).1 j
  -- the distance of the levels from the critical values
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : ℝ, η₁ = (Finset.univ : Finset (Fin (s.slabs + 1) × Fin s.slabs)).inf'
      ⟨(0, i0), Finset.mem_univ _⟩ (fun q => |F.toFun (zs q.2) - t q.1|) := ⟨_, rfl⟩
  have hη₁pos : 0 < η₁ := by
    rw [hη₁]
    exact (Finset.lt_inf'_iff _).2 fun q _ => abs_pos.2 (sub_ne_zero.2 (hne q.1 q.2))
  have hη₁le : ∀ j i, η₁ ≤ |F.toFun (zs i) - t j| := by
    intro j i
    rw [hη₁]
    exact Finset.inf'_le (fun q : Fin (s.slabs + 1) × Fin s.slabs => |F.toFun (zs q.2) - t q.1|)
      (Finset.mem_univ (j, i))
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (η₁ / 2) (min ((t₀ - F.toFun (zs i0)) / 2) ((1 - T) / 2)) :=
    ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hη]
    exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hη1 : η ≤ η₁ / 2 := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ (t₀ - F.toFun (zs i0)) / 2 := by
    rw [hη]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hη3 : η ≤ (1 - T) / 2 := by
    rw [hη]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  -- the critical points of the slabs
  obtain ⟨ybd, hybd⟩ : ∃ ybd : W.carrier, F.toFun ybd = 1 :=
    ⟨W.outCollar (halfLineMk 0, Classical.arbitrary N.carrier), hf.apply_outCollar_zero _⟩
  have hybdc : ybd ∉ criticalSet W F.toFun := by
    intro h
    have := (F.apply_mem_Ioo_of_isCriticalPoint h).2
    rw [hybd] at this
    exact lt_irrefl _ this
  obtain ⟨z, hz⟩ : ∃ z : Fin s.slabs → W.carrier, z = fun i => if i.val = 0 then ybd else zs i :=
    ⟨_, rfl⟩
  have hz_zero : ∀ i : Fin s.slabs, i.val = 0 → z i = ybd := fun i hi => by rw [hz]; simp [hi]
  have hz_pos : ∀ i : Fin s.slabs, i.val ≠ 0 → z i = zs i := fun i hi => by rw [hz]; simp [hi]
  have hznot : ∀ i : Fin s.slabs, i.val = 0 → z i ∉ criticalSet W F.toFun := fun i hi => by
    rw [hz_zero i hi]; exact hybdc
  have hzmem : ∀ i : Fin s.slabs, i.val ≠ 0 → z i ∈ criticalSet W F.toFun := fun i hi => by
    rw [hz_pos i hi]; exact (hzs i).1
  have hslab : ∀ i : Fin s.slabs,
      (z i ∈ criticalSet W F.toFun ∧ F.toFun (z i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
        ∀ x ∈ criticalSet W F.toFun, F.toFun x ∈ Icc (t i.castSucc) (t i.succ) → x = z i) ∨
      (z i ∉ criticalSet W F.toFun ∧
        ∀ x ∈ criticalSet W F.toFun, F.toFun x ∉ Icc (t i.castSucc) (t i.succ)) := by
    intro i
    by_cases hi : i.val = 0
    · refine Or.inr ⟨hznot i hi, ?_⟩
      intro x hx hxI
      obtain ⟨i', rfl⟩ := hcrit x hx
      have h1 : t i.castSucc = t₀ := by rw [hA i, if_pos hi]
      have h2 : t i.succ ≤ s.level i0.succ := by rw [← hi0eq i hi]; exact htle i
      rw [h1] at hxI
      by_cases hi' : i'.val = 0
      · rw [hi0eq i' hi'] at hxI
        exact absurd hxI.1 (not_le.2 ht₀a)
      · exact absurd (hxI.2.trans h2) (not_le.2 (hz0 i' hi'))
    · refine Or.inl ⟨hzmem i hi, ?_, ?_⟩
      · rw [hz_pos i hi]
        have h1 : t i.castSucc = s.level i.castSucc := by rw [hA i, if_neg hi]
        refine ⟨h1 ▸ (hzs i).2.1, ?_⟩
        rw [hBB i]
        by_cases h2 : i.val + 1 = s.slabs
        · rw [if_pos h2]; exact hzT i
        · rw [if_neg h2]; exact (hzs i).2.2
      · intro x hx hxI
        rw [hz_pos i hi]
        exact hzsu i x hx ⟨(htge i).trans hxI.1, hxI.2.trans (htle i)⟩
  refine ⟨s.slabs, t, z, η, htmono, ?_, ?_, hηpos, ?_, ?_, ?_, hslab, ?_, ?_⟩
  · rw [ht0]; exact ht₀b
  · rw [htl]; linarith
  · rw [ht0]; linarith
  · rw [htl]; linarith
  · intro j x hx hxI
    obtain ⟨i, rfl⟩ := hcrit x hx
    have h1 := hη₁le j i
    have h2 : |F.toFun (zs i) - t j| ≤ η :=
      abs_le.2 ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    linarith
  · -- the signed count
    have hterm : ∀ i : Fin s.slabs, (if z i ∈ criticalSet W F.toFun then
        (if Manifold.morseIndexB (𝓡∂ 2) F.toFun (z i) = 1 then (-1 : ℤ) else 1) else 0) =
        (if Manifold.morseIndexB (𝓡∂ 2) F.toFun (zs i) = 1 then (-1 : ℤ) else 1) -
          (if i = i0 then 1 else 0) := by
      intro i
      by_cases hi : i.val = 0
      · have h01 : ¬ Manifold.morseIndexB (𝓡∂ 2) F.toFun (zs i0) = 1 := by
          rw [(hzs0 i0 hi0).1]; exact zero_ne_one
        rw [if_neg (hznot i hi), if_pos (hi0eq i hi), hi0eq i hi, if_neg h01]
        ring
      · have hne0 : ¬ i = i0 := fun h => hi (by rw [h, hi0])
        rw [if_pos (hzmem i hi), hz_pos i hi, if_neg hne0, sub_zero]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, heuler,
      Finset.sum_ite_eq' Finset.univ i0 fun _ => (1 : ℤ), if_pos (Finset.mem_univ _)]
    ring
  · -- the circles of the levels are joined
    intro n C hCinj hCrange R hR hleft hright S hS
    have hTc : 1 - εc < T := lt_of_le_of_lt hB5 hBT
    -- the components of the levels
    have hCmem : ∀ j (a : Fin (n j)), ∃ x, F.toFun x = t j ∧
        C j a = connectedComponentIn (F.toFun ⁻¹' {t j}) x := by
      intro j a
      have h : C j a ∈ Set.range (C j) := mem_range_self a
      rw [hCrange j] at h
      exact h
    have hCsub : ∀ j (a : Fin (n j)) x, x ∈ C j a → F.toFun x = t j := by
      intro j a x hx
      obtain ⟨x', -, hx'⟩ := hCmem j a
      rw [hx'] at hx
      exact connectedComponentIn_subset (F.toFun ⁻¹' {t j}) x' hx
    have hCeq : ∀ j (a : Fin (n j)) x, x ∈ C j a →
        C j a = connectedComponentIn (F.toFun ⁻¹' {t j}) x := by
      intro j a x hx
      obtain ⟨x', -, hx'⟩ := hCmem j a
      rw [hx'] at hx ⊢
      exact connectedComponentIn_eq hx
    have hCex : ∀ j x, F.toFun x = t j → ∃ a : Fin (n j), x ∈ C j a := by
      intro j x hx
      have h : connectedComponentIn (F.toFun ⁻¹' {t j}) x ∈ Set.range (C j) := by
        rw [hCrange j]
        exact ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := h
      exact ⟨a, ha ▸ mem_connectedComponentIn hx⟩
    have hCne : ∀ j (a : Fin (n j)), ∃ x, x ∈ C j a := by
      intro j a
      obtain ⟨x, hx, hxa⟩ := hCmem j a
      exact ⟨x, hxa ▸ mem_connectedComponentIn hx⟩
    have hCpre : ∀ j (a : Fin (n j)), IsPreconnected (C j a) := by
      intro j a
      obtain ⟨x, -, hxa⟩ := hCmem j a
      rw [hxa]
      exact isPreconnected_connectedComponentIn
    -- two points of a circle lie in one component of every set that contains the level
    have hCjoin : ∀ j (a : Fin (n j)) (A : Set W.carrier), F.toFun ⁻¹' {t j} ⊆ A →
        ∀ x ∈ C j a, ∀ y ∈ C j a, y ∈ connectedComponentIn A x := by
      intro j a A hA x hx y hy
      exact (hCpre j a).subset_connectedComponentIn hx (fun w hw => hA (hCsub j a w hw)) hy
    have hDjoin : ∀ j (d : Fin (s.count j)) (A : Set W.carrier),
        F.toFun ⁻¹' {s.level j} ⊆ A →
        ∀ x ∈ s.circle j d, ∀ y ∈ s.circle j d, y ∈ connectedComponentIn A x := by
      intro j d A hA x hx y hy
      exact (s.isPreconnected_circle j d).subset_connectedComponentIn hx
        (fun w hw => hA (s.circle_subset_preimage j d hw)) hy
    -- the circles of the levels against the circles of the slicing
    obtain ⟨Lk, hLk⟩ : ∃ Lk : ∀ j, Fin (n j) → Fin (s.count j) → Prop, ∀ j a d, Lk j a d ↔
        ∃ x ∈ C j a, ∃ y ∈ s.circle j d,
          y ∈ connectedComponentIn (F.toFun ⁻¹' Icc (t j) (s.level j)) x :=
      ⟨_, fun _ _ _ => Iff.rfl⟩
    have L1 : ∀ j, j ≠ 0 → ∀ a : Fin (n j), ∃ d, Lk j a d := by
      intro j h0 a
      obtain ⟨x, hx⟩ := hCne j a
      have hxt := hCsub j a x hx
      by_cases hl : j = Fin.last s.slabs
      · subst hl
        rw [htl] at hxt
        obtain ⟨y, hy1, hy⟩ := (hcol T hTc hT1.le).1 x hxt
        obtain ⟨d, hd⟩ := s.exists_mem_circle (Fin.last s.slabs) (hy1.trans s.level_last.symm)
        refine ⟨d, (hLk _ a d).2 ⟨x, hx, y, hd, ?_⟩⟩
        rw [htl, s.level_last]
        exact hy
      · obtain ⟨d, hd⟩ := s.exists_mem_circle j (hxt.trans (htm j h0 hl))
        refine ⟨d, (hLk j a d).2 ⟨x, hx, x, hd, mem_connectedComponentIn ?_⟩⟩
        show F.toFun x ∈ Icc (t j) (s.level j)
        rw [hxt, htm j h0 hl]
        exact ⟨le_rfl, le_rfl⟩
    have L2 : ∀ j, j ≠ 0 → ∀ d : Fin (s.count j), ∃ a, Lk j a d := by
      intro j h0 d
      obtain ⟨y, hy⟩ := s.nonempty_circle j d
      have hyt : F.toFun y = s.level j := s.circle_subset_preimage j d hy
      by_cases hl : j = Fin.last s.slabs
      · subst hl
        rw [s.level_last] at hyt
        obtain ⟨x, hxT, hyx⟩ := (hcol T hTc hT1.le).2.1 y hyt
        obtain ⟨a, ha⟩ := hCex (Fin.last s.slabs) x (hxT.trans htl.symm)
        refine ⟨a, (hLk _ a d).2 ⟨x, ha, y, hy, ?_⟩⟩
        rw [htl, s.level_last]
        exact hyx
      · obtain ⟨a, ha⟩ := hCex j y (hyt.trans (htm j h0 hl).symm)
        refine ⟨a, (hLk j a d).2 ⟨y, ha, y, hy, mem_connectedComponentIn ?_⟩⟩
        show F.toFun y ∈ Icc (t j) (s.level j)
        rw [hyt, htm j h0 hl]
        exact ⟨le_rfl, le_rfl⟩
    have L3 : ∀ j, j ≠ 0 → ∀ (a a' : Fin (n j)) (d : Fin (s.count j)),
        Lk j a d → Lk j a' d → a = a' := by
      intro j h0 a a' d h h'
      apply hCinj j
      by_cases hl : j = Fin.last s.slabs
      · subst hl
        obtain ⟨x, hx, y, hy, hyx⟩ := (hLk _ a d).1 h
        obtain ⟨x', hx', y', hy', hyx'⟩ := (hLk _ a' d).1 h'
        have hxT : F.toFun x = T := (hCsub _ a x hx).trans htl
        have hxT' : F.toFun x' = T := (hCsub _ a' x' hx').trans htl
        rw [htl, s.level_last] at hyx hyx'
        have hyy' : y' ∈ connectedComponentIn (F.toFun ⁻¹' Icc T 1) y := by
          refine hDjoin _ d _ ?_ y hy y' hy'
          intro w (hw : F.toFun w = s.level (Fin.last s.slabs))
          show F.toFun w ∈ Icc T 1
          rw [hw, s.level_last]
          exact ⟨hT1.le, le_rfl⟩
        have hxx' := (hcol T hTc hT1.le).2.2 x x' hxT hxT' (mem_connectedComponentIn_trans
          (mem_connectedComponentIn_trans hyx hyy') (mem_connectedComponentIn_symm hyx'))
        rw [hCeq _ a x hx, hCeq _ a' x' hx', htl]
        exact connectedComponentIn_eq hxx'
      · obtain ⟨x, hx, y, hy, hyx⟩ := (hLk j a d).1 h
        obtain ⟨x', hx', y', hy', hyx'⟩ := (hLk j a' d).1 h'
        have hset : F.toFun ⁻¹' Icc (t j) (s.level j) = F.toFun ⁻¹' {t j} := by
          rw [htm j h0 hl, Icc_self]
        rw [hset] at hyx hyx'
        have hya : y ∈ C j a := by rw [hCeq j a x hx]; exact hyx
        have hya' : y' ∈ C j a' := by rw [hCeq j a' x' hx']; exact hyx'
        have hyy' : y' ∈ connectedComponentIn (F.toFun ⁻¹' {t j}) y := by
          rw [htm j h0 hl, ← s.circle_eq_connectedComponentIn j d hy]
          exact hy'
        rw [hCeq j a y hya, hCeq j a' y' hya']
        exact connectedComponentIn_eq hyy'
    -- the choice of circles of the slicing
    obtain ⟨S', hS'⟩ : ∃ S' : ∀ j, Fin (s.count j) → Bool,
        ∀ j d, S' j d = true ↔ ∃ a, Lk j a d ∧ S j a = true :=
      ⟨fun j d => decide (∃ a, Lk j a d ∧ S j a = true), fun j d => by simp⟩
    have hS'val : ∀ j, j ≠ 0 → ∀ a d, Lk j a d → S' j d = S j a := by
      intro j h0 a d h
      cases hSa : S j a
      · cases hS'd : S' j d
        · rfl
        · obtain ⟨a', ha', hSa'⟩ := (hS' j d).1 hS'd
          rw [L3 j h0 a' a d ha' h, hSa] at hSa'
          exact absurd hSa' (by simp)
      · exact (hS' j d).2 ⟨a, h, hSa⟩
    obtain ⟨R', hR'def⟩ : ∃ R' : ∀ i : Fin s.slabs,
        Fin (s.count i.castSucc) → Fin (s.count i.succ) → Prop,
        ∀ i d d', R' i d d' ↔ ∃ a b, Lk i.castSucc a d ∧ Lk i.succ b d' ∧ R i a b :=
      ⟨_, fun _ _ _ => Iff.rfl⟩
    -- the slabs of the levels lie in the slabs of the slicing
    have hsub1 : ∀ i : Fin s.slabs, F.toFun ⁻¹' Icc (t i.castSucc) (t i.succ) ⊆ s.slab i :=
      fun i w hw => ⟨(htge i).trans hw.1, hw.2.trans (htle i)⟩
    have htsucc_ge : ∀ i : Fin s.slabs, s.level i.castSucc ≤ t i.succ :=
      fun i => (htge i).trans (htmono (Fin.castSucc_lt_succ (i := i))).le
    have hsub2 : ∀ i : Fin s.slabs, F.toFun ⁻¹' Icc (t i.succ) (s.level i.succ) ⊆ s.slab i :=
      fun i w hw => ⟨(htsucc_ge i).trans hw.1, hw.2⟩
    have hlev_succ_t : ∀ i : Fin s.slabs, F.toFun ⁻¹' {t i.succ} ⊆ s.slab i := by
      intro i w hw
      have hw' : F.toFun w = t i.succ := hw
      show F.toFun w ∈ Icc (s.level i.castSucc) (s.level i.succ)
      rw [hw']
      exact ⟨htsucc_ge i, htle i⟩
    have hlev_succ_s : ∀ i : Fin s.slabs, F.toFun ⁻¹' {s.level i.succ} ⊆ s.slab i := by
      intro i w hw
      have hw' : F.toFun w = s.level i.succ := hw
      show F.toFun w ∈ Icc (s.level i.castSucc) (s.level i.succ)
      rw [hw']
      exact ⟨(hmono (Fin.castSucc_lt_succ (i := i))).le, le_rfl⟩
    have hlev_cs_s : ∀ i : Fin s.slabs, F.toFun ⁻¹' {s.level i.castSucc} ⊆ s.slab i := by
      intro i w hw
      have hw' : F.toFun w = s.level i.castSucc := hw
      show F.toFun w ∈ Icc (s.level i.castSucc) (s.level i.succ)
      rw [hw']
      exact ⟨le_rfl, (hmono (Fin.castSucc_lt_succ (i := i))).le⟩
    have Ksucc : ∀ (i : Fin s.slabs) (b : Fin (n i.succ)) (d' : Fin (s.count i.succ)),
        Lk i.succ b d' → ∀ x ∈ C i.succ b, ∀ y ∈ s.circle i.succ d',
          y ∈ connectedComponentIn (s.slab i) x := by
      intro i b d' h x hx y hy
      obtain ⟨x₁, hx₁, y₁, hy₁, h₁⟩ := (hLk _ b d').1 h
      have e1 : x₁ ∈ connectedComponentIn (s.slab i) x :=
        hCjoin i.succ b _ (hlev_succ_t i) x hx x₁ hx₁
      have e2 : y₁ ∈ connectedComponentIn (s.slab i) x₁ :=
        connectedComponentIn_mono x₁ (hsub2 i) h₁
      have e3 : y ∈ connectedComponentIn (s.slab i) y₁ :=
        hDjoin i.succ d' _ (hlev_succ_s i) y₁ hy₁ y hy
      exact mem_connectedComponentIn_trans (mem_connectedComponentIn_trans e1 e2) e3
    have Kcs : ∀ i : Fin s.slabs, i.val ≠ 0 → ∀ (a : Fin (n i.castSucc))
        (d : Fin (s.count i.castSucc)), Lk i.castSucc a d →
        ∀ x ∈ C i.castSucc a, ∀ y ∈ s.circle i.castSucc d,
          y ∈ connectedComponentIn (s.slab i) x := by
      intro i hi a d h x hx y hy
      obtain ⟨x₁, hx₁, y₁, hy₁, h₁⟩ := (hLk _ a d).1 h
      have hteq : t i.castSucc = s.level i.castSucc := by rw [hA i, if_neg hi]
      have hlev_t : F.toFun ⁻¹' {t i.castSucc} ⊆ s.slab i := by
        rw [hteq]
        exact hlev_cs_s i
      have hsub3 : F.toFun ⁻¹' Icc (t i.castSucc) (s.level i.castSucc) ⊆ s.slab i := by
        rw [hteq, Icc_self]
        exact hlev_cs_s i
      have e1 : x₁ ∈ connectedComponentIn (s.slab i) x :=
        hCjoin i.castSucc a _ hlev_t x hx x₁ hx₁
      have e2 : y₁ ∈ connectedComponentIn (s.slab i) x₁ :=
        connectedComponentIn_mono x₁ hsub3 h₁
      have e3 : y ∈ connectedComponentIn (s.slab i) y₁ :=
        hDjoin i.castSucc d _ (hlev_cs_s i) y₁ hy₁ y hy
      exact mem_connectedComponentIn_trans (mem_connectedComponentIn_trans e1 e2) e3
    have hcount0 : ∀ i : Fin s.slabs, i.val = 0 → s.count i.castSucc = 0 := fun i hi => by
      rw [hcs0 i hi, s.count_zero]
    -- the hypotheses of the slicing
    have hR' : ∀ i d d', R' i d d' → s.incoming i d = s.outgoing i d' := by
      intro i d d' h
      obtain ⟨a, b, ha, hb, hab⟩ := (hR'def i d d').1 h
      by_cases hi : i.val = 0
      · exact absurd (lt_of_lt_of_eq d.isLt (hcount0 i hi)) (Nat.not_lt_zero _)
      · obtain ⟨x, hx, y, hy, hyx⟩ := hR i a b hab
        obtain ⟨u, hu⟩ := s.nonempty_circle i.castSucc d
        obtain ⟨v, hv⟩ := s.nonempty_circle i.succ d'
        rw [s.incoming_eq_connectedComponentIn i d hu, s.outgoing_eq_connectedComponentIn i d' hv]
        have h1 : u ∈ connectedComponentIn (s.slab i) x := Kcs i hi a d ha x hx u hu
        have h2 : y ∈ connectedComponentIn (s.slab i) x :=
          connectedComponentIn_mono x (hsub1 i) hyx
        have h3 : v ∈ connectedComponentIn (s.slab i) y := Ksucc i b d' hb y hy v hv
        exact connectedComponentIn_eq (mem_connectedComponentIn_trans
          (mem_connectedComponentIn_trans (mem_connectedComponentIn_symm h1) h2) h3)
    have hleft' : ∀ i d, (∃ d', R' i d d') ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) F.toFun x ∧
        morseIndexB (𝓡∂ 2) F.toFun x = 2 ∧ x ∈ s.incoming i d := by
      intro i d
      by_cases hi : i.val = 0
      · exact absurd (lt_of_lt_of_eq d.isLt (hcount0 i hi)) (Nat.not_lt_zero _)
      · obtain ⟨a, ha⟩ := L2 i.castSucc (hcsne i hi) d
        rcases hleft i a with ⟨b, hab⟩ | ⟨hzc, hidx, x, hx, hzx⟩
        · obtain ⟨d', hd'⟩ := L1 i.succ (Fin.succ_ne_zero i) b
          exact Or.inl ⟨d', (hR'def i d d').2 ⟨a, b, ha, hd', hab⟩⟩
        · refine Or.inr ⟨z i, hzc, hidx, ?_⟩
          obtain ⟨u, hu⟩ := s.nonempty_circle i.castSucc d
          rw [s.incoming_eq_connectedComponentIn i d hu]
          exact mem_connectedComponentIn_trans
            (mem_connectedComponentIn_symm (Kcs i hi a d ha x hx u hu))
            (connectedComponentIn_mono x (hsub1 i) hzx)
    have hright' : ∀ i d', (∃ d, R' i d d') ∨ ∃ x, IsCriticalPoint (𝓡∂ 2) F.toFun x ∧
        morseIndexB (𝓡∂ 2) F.toFun x = 0 ∧ x ∈ s.outgoing i d' := by
      intro i d'
      obtain ⟨v, hv⟩ := s.nonempty_circle i.succ d'
      by_cases hi : i.val = 0
      · refine Or.inr ⟨zs i, (hzs i).1, (hzs0 i hi).1, ?_⟩
        rw [s.outgoing_eq_connectedComponentIn i d' hv]
        exact mem_connectedComponentIn_symm ((hzs0 i hi).2 v
          (hlev_succ_s i (s.circle_subset_preimage i.succ d' hv)))
      · obtain ⟨b, hb⟩ := L2 i.succ (Fin.succ_ne_zero i) d'
        rcases hright i b with ⟨a, hab⟩ | ⟨hzc, hidx, y, hy, hzy⟩
        · obtain ⟨d, hd⟩ := L1 i.castSucc (hcsne i hi) a
          exact Or.inl ⟨d, (hR'def i d d').2 ⟨a, b, hd, hb, hab⟩⟩
        · refine Or.inr ⟨z i, hzc, hidx, ?_⟩
          rw [s.outgoing_eq_connectedComponentIn i d' hv]
          exact mem_connectedComponentIn_trans
            (mem_connectedComponentIn_symm (Ksucc i b d' hb y hy v hv))
            (connectedComponentIn_mono y (hsub1 i) hzy)
    have hS'' : ∀ i d d', R' i d d' → S' i.castSucc d = S' i.succ d' := by
      intro i d d' h
      obtain ⟨a, b, ha, hb, hab⟩ := (hR'def i d d').1 h
      by_cases hi : i.val = 0
      · exact absurd (lt_of_lt_of_eq d.isLt (hcount0 i hi)) (Nat.not_lt_zero _)
      · rw [hS'val i.castSucc (hcsne i hi) a d ha, hS'val i.succ (Fin.succ_ne_zero i) b d' hb]
        exact hS i a b hab
    have key := s.eq_of_relation R' hR' hleft' hright' S' hS''
    -- back to the circles of the levels
    have hback : ∀ j (a : Fin (n j)), ∃ j₁ d₁, S j a = S' j₁ d₁ := by
      intro j a
      by_cases h0 : j = 0
      · have hj : j = i0.castSucc := by rw [h0, hcs0 i0 hi0]
        subst hj
        rcases hleft i0 a with ⟨b, hab⟩ | ⟨hzc, -⟩
        · obtain ⟨d, hd⟩ := L1 i0.succ (Fin.succ_ne_zero i0) b
          exact ⟨i0.succ, d, (hS i0 a b hab).trans
            (hS'val i0.succ (Fin.succ_ne_zero i0) b d hd).symm⟩
        · exact absurd hzc (hznot i0 hi0)
      · obtain ⟨d, hd⟩ := L1 j h0 a
        exact ⟨j, d, (hS'val j h0 a d hd).symm⟩
    intro j a j' a'
    obtain ⟨j₁, d₁, h₁⟩ := hback j a
    obtain ⟨j₂, d₂, h₂⟩ := hback j' a'
    rw [h₁, h₂]
    exact key j₁ d₁ j₂ d₂

end TopologicalFour.Lasagna
