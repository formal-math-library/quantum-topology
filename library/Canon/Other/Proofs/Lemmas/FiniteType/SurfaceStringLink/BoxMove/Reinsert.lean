import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Data
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.InsertionUnique
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Stack

/-!
# A move made with another insertion

Two insertions of one braid differ by a diffeomorphism supported in the box. Shrunk off the faces
of the box, it is absorbed by the chart: the straight slots bulge round its support, so they are
moved to isotopic arcs. Up to isotopy a move is thus made with any chosen insertion of its braid.

## Main results

* `Canon.SlabTangle.IsInserted.exists_reinserted`
* `Canon.SlabTangle.IsInserted.isIsotopic_of_one`
* `Canon.SlabTangle.IsDataMove.exists_reinserted`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Real (smoothTransition)
open Canon.BraidWord (strand strandX strandY)

namespace Canon.SlabTangle

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h N : ℕ}

/-- A smooth shrinking of the box as a family of diffeomorphisms that keep the tracks of every
word, moving them along their heights, with a margin left under the lid, over the floor and
before the front at the end. -/
theorem exists_shrinkDiffeo (N : ℕ) :
    ∃ (T : ℝ → V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (η : ℝ), 0 < η ∧ η < 1 / 2 ∧
      (ContDiff ℝ ∞ fun q : ℝ × V => T q.1 q.2) ∧
      (ContDiff ℝ ∞ fun q : ℝ × V => (T q.1).symm q.2) ∧ (∀ x, T 0 x = x) ∧
      (∀ τ, MapsTo (T τ) (slotBox N) (slotBox N)) ∧
      (∀ x ∈ slotBox N, T 1 x 1 ≤ 1 - η ∧ T 1 x 2 ∈ Icc (-1 + η) (2 - η)) ∧
      (∀ τ (v : BraidWord N) p z,
        T τ (strand v p z) = strand v p (T τ (slotLine p z) 2)) ∧
      ∀ τ (v : BraidWord N) p z,
        (T τ).symm (strand v p z) = strand v p ((T τ).symm (slotLine p z) 2) := by
  obtain ⟨g, T, U, hT, hU, hUT, hTU, hTi, hg0, hg1, hg2, hbox, hopen⟩ := exists_shrink N
  have hTs : ∀ τ, ContDiff ℝ ∞ (T τ) := fun τ =>
    hT.comp (contDiff_const.prodMk contDiff_id)
  have hUs : ∀ τ, ContDiff ℝ ∞ (U τ) := fun τ =>
    hU.comp (contDiff_const.prodMk contDiff_id)
  let D : ℝ → V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V := fun τ =>
    { toFun := T τ
      invFun := U τ
      left_inv := hUT τ
      right_inv := hTU τ
      contMDiff_toFun := (hTs τ).contMDiff
      contMDiff_invFun := (hUs τ).contMDiff }
  have hinj : ∀ τ, Injective (T τ) := fun τ => (D τ).injective
  have hline : ∀ τ p z, T τ (slotLine (N := N) p z) 2 = z + smoothTransition τ * g 2 z :=
    fun τ p z => by rw [hTi, slotLine_two]
  have hside : ∀ τ (p : Fin N) z, (z ≤ 0 → z + smoothTransition τ * g 2 z ≤ 0) ∧
      (1 ≤ z → 1 ≤ z + smoothTransition τ * g 2 z) := fun τ p z => by
    set f : ℝ → ℝ := fun u => T τ (slotLine p u) 2 with hf
    have hfc : Continuous f := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((hTs τ).continuous.comp (BraidWord.contDiff_strand _ p).continuous)
    have hfi : Injective f := fun u u' e => by
      have e' : T τ (slotLine p u) = T τ (slotLine p u') := by
        ext i
        fin_cases i
        · simp [hTi, slotLine_eq]
        · simp [hTi, slotLine_eq]
        · exact e
      simpa [slotLine_eq] using congrArg (fun x : V => x 2) (hinj τ e')
    have hf0 : f 0 = 0 := by simp [f, hline, hg2 0 (by norm_num)]
    have hf1 : f 1 = 1 := by simp [f, hline, hg2 1 (by norm_num)]
    have hm : StrictMono f := by
      rcases hfc.strictMono_of_inj hfi with hm | hm
      · exact hm
      · have := hm (zero_lt_one (α := ℝ))
        rw [hf0, hf1] at this
        exact absurd this (by norm_num)
    rw [← hline τ p z]
    exact ⟨fun hz => hf0 ▸ hm.monotone hz, fun hz => hf1 ▸ hm.monotone hz⟩
  have hkeep : ∀ τ (v : BraidWord N) p z,
      T τ (strand v p z) = strand v p (z + smoothTransition τ * g 2 z) := fun τ v p z => by
    set z' := z + smoothTransition τ * g 2 z with hz'
    have hxy : strandX v p (v.length * (1 - z)) = strandX v p (v.length * (1 - z')) ∧
        strandY v p (v.length * (1 - z)) = strandY v p (v.length * (1 - z')) := by
      have hlow : ∀ u : ℝ, u ≤ 0 → (v.length : ℝ) ≤ v.length * (1 - u) := fun u hu =>
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
      have hhigh : ∀ u : ℝ, 1 ≤ u → (v.length : ℝ) * (1 - u) ≤ 0 := fun u hu =>
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
      rcases le_or_gt z 0 with h0 | h0
      · exact ⟨by rw [BraidWord.strandX_below v p (hlow z h0),
            BraidWord.strandX_below v p (hlow z' ((hside τ p z).1 h0))],
          by rw [BraidWord.strandY_below v p (hlow z h0),
            BraidWord.strandY_below v p (hlow z' ((hside τ p z).1 h0))]⟩
      rcases le_or_gt 1 z with h1 | h1
      · exact ⟨by rw [BraidWord.strandX_above v p (hhigh z h1),
            BraidWord.strandX_above v p (hhigh z' ((hside τ p z).2 h1))],
          by rw [BraidWord.strandY_above v p (hhigh z h1),
            BraidWord.strandY_above v p (hhigh z' ((hside τ p z).2 h1))]⟩
      simp [z', hg2 z ⟨h0.le, h1.le⟩]
    obtain ⟨hx, hy⟩ := BraidWord.strand_mem_box v p (v.length * (1 - z))
    rw [abs_le] at hy
    ext i
    rw [hTi]
    fin_cases i <;> simp [strand]
    · rw [hg0 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_zero, add_zero]
      exact hxy.1
    · rw [hg1 _ ⟨by linarith [hy.1], by linarith [hy.2]⟩, mul_zero, add_zero]
      exact hxy.2
    · rfl
  have hC : IsCompact (T 1 '' slotBox N) := (isCompact_slotBox N).image (hTs 1).continuous
  obtain ⟨η, hη, hη2, hmargin⟩ : ∃ η, 0 < η ∧ η < 1 / 2 ∧
      ∀ x ∈ slotBox N, T 1 x 1 ≤ 1 - η ∧ T 1 x 2 ∈ Icc (-1 + η) (2 - η) := by
    have h := IsCompact.eventually_forall_of_forall_eventually (K := T 1 '' slotBox N)
      (x₀ := (0 : ℝ))
      (P := fun η y => y 1 < 1 - η ∧ -1 + η < y 2 ∧ y 2 < 2 - η) hC fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        obtain ⟨-, h1, h2⟩ := hopen hx
        have hc : ∀ i : Fin 3, Continuous fun w : ℝ × V => w.2 i := fun i => by fun_prop
        exact (((hc 1).tendsto (0, T 1 x)).eventually_lt
          ((continuous_const.sub continuous_fst).tendsto _) (by simpa using h1.2)).and
          ((((continuous_const.add continuous_fst).tendsto (0, T 1 x)).eventually_lt
            ((hc 2).tendsto _) (by simpa using h2.1)).and
          (((hc 2).tendsto (0, T 1 x)).eventually_lt
            ((continuous_const.sub continuous_fst).tendsto _) (by simpa using h2.2)))
    obtain ⟨η, hη, hη'⟩ := (h.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)) |>.exists
    exact ⟨η, hη'.1, hη'.2, fun x hx => ⟨(hη _ (mem_image_of_mem _ hx)).1.le,
      (hη _ (mem_image_of_mem _ hx)).2.1.le, (hη _ (mem_image_of_mem _ hx)).2.2.le⟩⟩
  refine ⟨D, η, hη, hη2, hT, hU, fun x => ?_, hbox, hmargin, fun τ v p z => ?_,
    fun τ v p z => ?_⟩
  · show T 0 x = x
    ext i
    simp [hTi, smoothTransition.zero_of_nonpos le_rfl]
  · show T τ (strand v p z) = strand v p (T τ (slotLine p z) 2)
    rw [hline, hkeep]
  · apply hinj τ
    show T τ (U τ (strand v p z)) = T τ (strand v p (U τ (slotLine p z) 2))
    rw [hTU, hkeep]
    congr 1
    have e := hTi τ (U τ (slotLine p z)) 2
    rw [hTU, slotLine_two] at e
    exact e

/-- The map `Φ` carried by `T`, supported in the box if `Φ` is and `T` keeps the box. -/
private theorem conjugate_eq_self_of_mapsTo {T Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}
    (hT : MapsTo T (slotBox N) (slotBox N)) (hΦ : ∀ x ∉ slotBox N, Φ x = x) :
    ∀ x ∉ slotBox N, conjugate T Φ x = x := fun _ hx =>
  conjugate_eq_self T hΦ fun ⟨_, hy, hyx⟩ => hx (hyx ▸ hT hy)

variable {obst : Finset (Fin N)}

/-- A diffeomorphism supported in the box whose carried tracks at an obstacle lie in its slot
carries them onto it. -/
private theorem image_strand_eq_slot {T Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V}
    (hT : MapsTo T (slotBox N) (slotBox N)) (hΦ : ∀ x ∉ slotBox N, Φ x = x)
    (hkeep : ∀ (v : BraidWord N) p z, T (strand v p z) = strand v p (T (slotLine p z) 2))
    (hkeep' : ∀ (v : BraidWord N) p z,
      T.symm (strand v p z) = strand v p (T.symm (slotLine p z) 2))
    {w : BraidWord N} (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1) {q : Fin N}
    (hq : Φ '' (strand w q '' Icc (-1 : ℝ) 2) = slot q) :
    conjugate T Φ '' (strand w q '' Icc (-1 : ℝ) 2) = slot q := by
  have hsupp := conjugate_eq_self_of_mapsTo hT hΦ
  have hon : ∀ z, ∃ u, Φ (strand w q z) = slotLine q u := fun z => by
    by_cases hz : z ∈ Icc (-1 : ℝ) 2
    · obtain ⟨u, -, hu⟩ := (hq.subset ⟨_, ⟨z, hz, rfl⟩, rfl⟩ : Φ (strand w q z) ∈ slot q)
      exact ⟨u, hu.symm⟩
    · refine ⟨z, ?_⟩
      rw [BraidWord.strand_eq_nil w hw q fun h => hz ⟨by linarith [h.1], by linarith [h.2]⟩]
      exact eq_self_of_height Φ.continuous hΦ fun h => hz (Ioo_subset_Icc_self
        (by rwa [BraidWord.strand_two] at h))
  have hsub : ∀ z ∈ Icc (-1 : ℝ) 2, ∃ u ∈ Icc (-1 : ℝ) 2,
      conjugate T Φ (strand w q z) = slotLine q u := fun z hz => by
    obtain ⟨u, hu⟩ := hon (T.symm (slotLine q z) 2)
    have e : conjugate T Φ (strand w q z) = slotLine q (T (slotLine q u) 2) := by
      simp only [conjugate, Diffeomorph.coe_trans, comp_apply]
      rw [hkeep', hu]
      exact hkeep [] q u
    refine ⟨_, ?_, e⟩
    have hm : conjugate T Φ (strand w q z) ∈ slotBox N :=
      mapsTo_support hsupp (strand_mem_slotBox w q hz)
    rw [e] at hm
    simpa [slotLine_two] using hm.2.2
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨u, hu, e⟩ := hsub z hz
    exact ⟨u, hu, e.symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hc : Continuous fun z => conjugate T Φ (strand w q z) 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((conjugate T Φ).continuous.comp (BraidWord.contDiff_strand w q).continuous)
    have hend : ∀ z ∈ ({-1, 2} : Set ℝ), conjugate T Φ (strand w q z) 2 = z := fun z hz => by
      rw [eq_self_of_height (conjugate T Φ).continuous hsupp (by
        rw [BraidWord.strand_two]
        rcases hz with rfl | rfl <;> simp), BraidWord.strand_two]
    obtain ⟨z, hz, hzu⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 2 by norm_num) hc.continuousOn
      (show u ∈ Icc _ _ by rw [hend _ (by simp), hend _ (by simp)]; exact hu)
    obtain ⟨u', -, e⟩ := hsub z hz
    refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
    replace hzu : conjugate T Φ (strand w q z) 2 = u := hzu
    rw [e, slotLine_two] at hzu
    rw [e, hzu]

/-- The straight slots bulged to the front by `c β`. -/
private def bulge (β : ℝ → ℝ) (c : ℝ) (p : Fin N) (z : ℝ) : V :=
  slotLine p z + (c * β z) • EuclideanSpace.single (1 : Fin 3) 1

private theorem bulge_apply (β : ℝ → ℝ) (c : ℝ) (p : Fin N) (z : ℝ) :
    bulge β c p z 0 = (p : ℕ) + 1 ∧ bulge β c p z 1 = c * β z ∧ bulge β c p z 2 = z := by
  simp [bulge, slotLine_eq]

/-- A bump that is full on the heights of the margin and vanishes outside the box. -/
private theorem exists_bulgeBump {η : ℝ} (hη : 0 < η) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ z, β z ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ Icc (-1 + η) (2 - η), β z = 1) ∧ ∀ z ∉ Ioo (-1 : ℝ) 2, β z = 0 := by
  refine ⟨fun z => smoothTransition ((z + 1) / η) * smoothTransition ((2 - z) / η),
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const η)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)),
    fun z => ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)⟩, fun z hz => ?_, fun z hz => ?_⟩
  · show _ * _ = _
    rw [smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith [hz.1]),
      smoothTransition.one_of_one_le (by rw [le_div_iff₀ hη]; linarith [hz.2]), one_mul]
  · show _ * _ = _
    simp only [mem_Ioo, not_and_or, not_lt] at hz
    rcases hz with hz | hz
    · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le),
        zero_mul]
    · rw [smoothTransition.zero_of_nonpos
        (show (2 - z) / η ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero]

/-- Up to isotopy an insertion is made with any other insertion of the same braid, in a chart
that agrees with the given one at and beyond the lid and the floor of the box, and the ends of
the slots stay where they are. -/
theorem IsInserted.exists_reinserted {e : V → V} {γ γ' : SlabTangle n h} {g : BraidGroup N}
    (hg : BraidGroup.toPerm g = 1) {X X' : Fin N → Set V} (hX : IsInsertion obst g X)
    (hX' : IsInsertion obst g X') (hI : IsInserted e obst X γ γ') :
    ∃ (e' : V → V) (γ₁ γ₁' : SlabTangle n h), γ₁.IsIsotopic γ ∧ γ₁'.IsIsotopic γ' ∧
      IsInserted e' obst X' γ₁ γ₁' ∧ (∀ x : V, x 2 ∉ Ioo (-1 : ℝ) 2 → e' x = e x) ∧
      ∀ i t (p : Fin N) z, z ∉ Ioo (-1 : ℝ) 2 → γ.toFun i t = e (slotLine p z) →
        γ₁.toFun i t = γ.toFun i t := by
  classical
  obtain ⟨T, η, hη, hη2, hTs, hTs', hT0, hTbox, hmargin, hkeep, hkeep'⟩ := exists_shrinkDiffeo N
  obtain ⟨w, Φ, hw, hΦ, hXw, hXo⟩ := id hX
  obtain ⟨w', Φ', hw', hΦ', hXw', hXo'⟩ := id hX'
  obtain ⟨D, hDb, hD⟩ := carries_of_ofWord_eq (hw'.trans hw.symm)
  have hwp : BraidGroup.toPerm (BraidGroup.ofWord w) = 1 := by rw [hw, hg]
  have hwp' : BraidGroup.toPerm (BraidGroup.ofWord w') = 1 := by rw [hw', hg]
  -- the shrunk families of arcs
  have harcs : ∀ (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (w : BraidWord N), (∀ x ∉ slotBox N, Φ x = x) →
      BraidGroup.toPerm (BraidGroup.ofWord w) = 1 →
      (∀ q ∈ obst, Φ '' (strand w q '' Icc (-1 : ℝ) 2) = slot q) →
      (∀ τ, IsSlotArcs obst fun p z => conjugate (T τ) Φ (strand w p z)) ∧
        ∀ p, ContDiff ℝ ∞ fun q : ℝ × ℝ => conjugate (T q.1) Φ (strand w p q.2) :=
    fun Φ w hΦ hw hq => ⟨fun τ => isSlotArcs_map_strand
      (conjugate_eq_self_of_mapsTo (hTbox τ) hΦ) hw fun q hqo =>
        image_strand_eq_slot (hTbox τ) hΦ (hkeep τ) (hkeep' τ) hw (hq q hqo),
      fun p => hTs.comp (contDiff_fst.prodMk (Φ.contMDiff.contDiff.comp
        (hTs'.comp (contDiff_fst.prodMk ((BraidWord.contDiff_strand w p).comp contDiff_snd)))))⟩
  obtain ⟨hA, hAs⟩ := harcs Φ w hΦ hwp fun q hq => (hXw q).symm.trans (hXo q hq)
  obtain ⟨hA', hAs'⟩ := harcs Φ' w' hΦ' hwp' fun q hq => (hXw' q).symm.trans (hXo' q hq)
  have hconj0 : ∀ (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) x, conjugate (T 0) Φ x = Φ x := fun Φ x => by
    simp only [conjugate, Diffeomorph.coe_trans, comp_apply, hT0]
    congr 1
    exact (hT0 _).symm.trans ((T 0).apply_symm_apply x)
  -- the change, shrunk off the faces of the box
  set Ψ := (Φ'.symm.trans D).trans Φ with hΨdef
  have hΨ : ∀ x ∉ slotBox N, Ψ x = x := fun x hx => trans_eq_self
    (fun y hy => trans_eq_self (fun u hu => symm_eq_self hΦ' hu)
      (fun u hu => hDb u fun hb => hu (box_subset_slotBox hb)) hy) hΦ hx
  set Θ := conjugate (T 1) Ψ with hΘdef
  have hΘ : ∀ x ∉ slotBox N, Θ x = x := conjugate_eq_self_of_mapsTo (hTbox 1) hΨ
  have hΘA : ∀ p z, Θ (conjugate (T 1) Φ' (strand w' p z)) = conjugate (T 1) Φ (strand w p z) :=
    fun p z => by
    show T 1 (Φ (D (Φ'.symm ((T 1).symm (T 1 (Φ' ((T 1).symm (strand w' p z)))))))) =
      T 1 (Φ ((T 1).symm (strand w p z)))
    rw [Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply, hkeep', hD, ← hkeep']
  have hΘfix : ∀ q ∈ obst, Θ '' slot q = slot q := fun q hq => by
    have e1 := image_strand_eq_slot (hTbox 1) hΦ' (hkeep 1) (hkeep' 1) hwp'
      ((hXw' q).symm.trans (hXo' q hq))
    have e2 := image_strand_eq_slot (hTbox 1) hΦ (hkeep 1) (hkeep' 1) hwp
      ((hXw q).symm.trans (hXo q hq))
    conv_lhs => rw [← e1]
    rw [← e2, image_image, image_image, image_image]
    exact image_congr fun z _ => hΘA q z
  -- the bulged slots
  obtain ⟨β, hβs, hβI, hβ1, hβ0⟩ := exists_bulgeBump hη
  let c : ℝ → ℝ := fun s => (1 - η / 2) * smoothTransition s
  have hc01 : ∀ s z, c s * β z ∈ Icc (0 : ℝ) 1 := fun s z =>
    ⟨mul_nonneg (mul_nonneg (by linarith) (smoothTransition.nonneg s)) (hβI z).1,
      mul_le_one₀ (mul_le_one₀ (by linarith) (smoothTransition.nonneg s)
        (smoothTransition.le_one s)) (hβI z).1 (hβI z).2⟩
  have hBstr : ∀ s p, ∀ z ∉ Ioo (-1 : ℝ) 2, bulge (N := N) β (c s) p z = slotLine p z :=
    fun s p z hz => by simp [bulge, hβ0 z hz]
  have hBs : ∀ p : Fin N, ContDiff ℝ ∞ fun q : ℝ × ℝ => bulge β (c q.1) p q.2 := fun p =>
    ((BraidWord.contDiff_strand _ p).comp contDiff_snd).add
      (((contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)).mul
        (hβs.comp contDiff_snd)).smul contDiff_const)
  have hBd : ∀ s (p : Fin N) z, deriv (bulge β (c s) p) z ≠ 0 := fun s p z h0 => by
    have hd : HasDerivAt (bulge β (c s) p) 0 z := h0 ▸ (((hBs p).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) z).hasDerivAt
    have h2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt z hd
    rw [map_zero] at h2
    exact one_ne_zero ((hasDerivAt_id' z).unique
      (by simpa [Function.comp_def, (bulge_apply β (c s) p _).2.2] using h2))
  have hBm : ∀ s (p : Fin N), ∀ z ∈ Icc (-1 : ℝ) 2, bulge β (c s) p z ∈ slotBox N :=
    fun s p z hz => by
    obtain ⟨e0, e1, e2⟩ := bulge_apply β (c s) p z
    have hp : ((p : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast p.isLt
    refine ⟨?_, ?_, ?_⟩
    · rw [e0]
      exact ⟨by positivity, by linarith⟩
    · rw [e1]
      exact ⟨by linarith [(hc01 s z).1], (hc01 s z).2⟩
    · rwa [e2]
  have hBi : ∀ s (p q : Fin N) z z', bulge β (c s) p z = bulge β (c s) q z' →
      p = q ∧ z = z' := fun s p q z z' e => by
    have e0 := congrArg (fun x : V => x 0) e
    have e2 := congrArg (fun x : V => x 2) e
    simp only [(bulge_apply β (c s) p z).1, (bulge_apply β (c s) q z').1] at e0
    simp only [(bulge_apply β (c s) p z).2.2, (bulge_apply β (c s) q z').2.2] at e2
    exact ⟨Fin.ext (by exact_mod_cast add_right_cancel e0), e2⟩
  have hBav : ∀ s, ∀ p ∉ obst, ∀ q ∈ obst, ∀ z, bulge β (c s) p z ∉ slot q := by
    rintro s p hp q hq z ⟨u, -, hu⟩
    have e0 := congrArg (fun x : V => x 0) hu
    simp only [(bulge_apply β (c s) p z).1, BraidWord.strand_nil] at e0
    simp at e0
    exact hp (Fin.ext (show (p : ℕ) = q by exact_mod_cast e0.symm) ▸ hq)
  have hB : ∀ s, IsSlotArcs obst (bulge β (c s)) := fun s =>
    { contDiff := fun p => (hBs p).comp (contDiff_const.prodMk contDiff_id)
      deriv_ne_zero := hBd s
      straight := hBstr s
      mem := hBm s
      injective := fun p q z _ z' _ => hBi s p q z z'
      avoids := fun p hp q hq z _ => hBav s p hp q hq z }
  have hΘB : ∀ s, IsSlotArcs obst fun p z => Θ (bulge β (c s) p z) := fun s =>
    isSlotArcs_map hΘ (hB s).contDiff (hBd s) (hBstr s) (hBm s) (hB s).injective
      fun p hp q hq z _ hh => hBav s p hp q hq z (by
        rw [← hΘfix q hq] at hh
        exact (Θ.injective.mem_set_image).1 hh)
  have hΘB1 : ∀ (p : Fin N) z, Θ (bulge β (c 1) p z) = bulge β (c 1) p z := fun p z =>
    conjugate_eq_self _ hΨ (by
      rintro ⟨x, hx, he⟩
      obtain ⟨hy1, hy2⟩ := hmargin x hx
      obtain ⟨-, e1, e2⟩ := bulge_apply β (c 1) p z
      rw [he, e1] at hy1
      rw [he, e2] at hy2
      rw [hβ1 z hy2, show c 1 = 1 - η / 2 by simp [c, smoothTransition.one_of_one_le le_rfl],
        mul_one] at hy1
      linarith)
  have hB0 : ∀ p z, bulge (N := N) β (c 0) p z = slotLine p z := fun p z => by
    simp [bulge, c, smoothTransition.zero_of_nonpos le_rfl]
  have hcr := hI.crosses
  set γ₁ := hcr.insertArcs (hΘB 0)
  have hγ₁ : γ₁.IsIsotopic γ := by
    refine .trans _ _ _ (.rel _ _ (hcr.joined_insertArcs
      (A := fun s p z => Θ (bulge β (c s) p z))
      (fun p => Θ.contMDiff.contDiff.comp (hBs p)) hΘB)) ?_
    refine .trans _ _ _ (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_)
      (.trans _ _ _ (.symm _ _ (.rel _ _ (hcr.joined_insertArcs (A := fun s => bulge β (c s))
        hBs hB))) (isIsotopic_of_image_eq fun i => image_congr fun t _ => ?_))
    · rw [Crosses.insertArcs_toFun, Crosses.insertArcs_toFun]
      congr 1
      exact funext fun p => funext fun z => (hΘB1 p z).symm
    · rw [Crosses.insertArcs_toFun, show bulge β (c 0) = slotLine (N := N) from
        funext fun p => funext (hB0 p)]
      exact (hcr.insertArcs_slotLine i t).symm
  have hbox : (e ∘ Θ) '' slotBox N = e '' slotBox N := by rw [image_comp, image_support hΘ]
  have hpos' := isPositiveEmbedding_comp_support hI.1 hΘ
  obtain ⟨-, hht, hfix, -, -, -⟩ := id hI
  have hfix' : fixedLines n h ∩ (e ∘ Θ) '' slotBox N = (e ∘ Θ) '' ⋃ p ∈ obst, slot p := by
    have hu : Θ '' (⋃ p ∈ obst, slot p) = ⋃ p ∈ obst, slot p := by
      rw [image_iUnion₂]
      exact iUnion₂_congr hΘfix
    rw [hbox, hfix, image_comp, hu]
  have hI₁ := hcr.isInserted_insertArcs (hΘB 0)
  have hI₂ := hcr.isInserted_insertArcs (hA 1)
  set γA := hcr.insertArcs (hA 1)
  have hI' : IsInserted (e ∘ Θ) obst
      (fun p => (fun z => conjugate (T 1) Φ' (strand w' p z)) '' Icc (-1 : ℝ) 2) γ₁ γA := by
    refine ⟨hpos', fun x hx => hht _ (mapsTo_support hΘ hx), hfix', ?_, ?_, fun i => ?_⟩
    · rw [hbox, hI₁.2.2.2.2.1, image_comp]
      simp only [image_iUnion, slot, image_image, hB0]
    · rw [hbox, hI₂.2.2.2.2.1, image_comp]
      simp only [image_iUnion, image_image, hΘA]
    · rw [hbox, ← hI₁.2.2.2.2.2 i]
      exact hI₂.2.2.2.2.2 i
  have hcr' := hI'.crosses
  -- the two ends of the shrinking
  have hAX : ∀ (Φ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V) (w : BraidWord N) (X : Fin N → Set V),
      (∀ p, X p = Φ '' (strand w p '' Icc (-1) 2)) →
      (fun p => (fun z => conjugate (T 0) Φ (strand w p z)) '' Icc (-1 : ℝ) 2) = X :=
    fun Φ w X hX => funext fun p => by
      rw [hX, image_image]
      exact image_congr fun z _ => hconj0 Φ _
  have h0 : IsInserted e obst X γ (hcr.insertArcs (hA 0)) :=
    hAX Φ w X hXw ▸ hcr.isInserted_insertArcs (hA 0)
  have h0' : IsInserted (e ∘ Θ) obst X' γ₁ (hcr'.insertArcs (hA' 0)) :=
    hAX Φ' w' X' hXw' ▸ hcr'.isInserted_insertArcs (hA' 0)
  have hX1 : IsInsertion obst g
      (fun p => (fun z => conjugate (T 1) Φ' (strand w' p z)) '' Icc (-1 : ℝ) 2) :=
    ⟨w', conjugate (T 1) Φ', hw', conjugate_eq_self_of_mapsTo (hTbox 1) hΦ',
      fun p => by rw [image_image], fun q hq => by
        show (fun z => conjugate (T 1) Φ' (strand w' q z)) '' Icc (-1 : ℝ) 2 = slot q
        rw [← image_image]
        exact image_strand_eq_slot (hTbox 1) hΦ' (hkeep 1) (hkeep' 1) hwp'
          ((hXw' q).symm.trans (hXo' q hq))⟩
  refine ⟨e ∘ Θ, γ₁, hcr'.insertArcs (hA' 0), hγ₁, ?_, h0', fun x hx => ?_,
    fun i t p z hz hγ => ?_⟩
  · exact .trans _ _ _ (.rel _ _ (hcr'.joined_insertArcs
      (A := fun τ p z => conjugate (T τ) Φ' (strand w' p z)) hAs' hA'))
      (.trans _ _ _ ((hcr'.isInserted_insertArcs (hA' 1)).isIsotopic hg hX1 hI')
        (.trans _ _ _ (.symm _ _ (.rel _ _ (hcr.joined_insertArcs
          (A := fun τ p z => conjugate (T τ) Φ (strand w p z)) hAs hA)))
          (h0.isIsotopic hg hX hI)))
  · exact congrArg e (eq_self_of_height Θ.continuous hΘ hx)
  · show (hcr.insertArcs (hΘB 0)).toFun i t = _
    rw [Crosses.insertArcs_toFun]
    by_cases hb : γ.toFun i t ∈ e '' slotBox N
    · rw [hγ] at hb ⊢
      have hz' : z ∈ Icc (-1 : ℝ) 2 := by
        obtain ⟨x, hx, hxe⟩ := hb
        rw [hcr.injective hxe] at hx
        simpa [slotLine_two] using hx.2.2
      rw [hcr.replaceSlots_slot _ p hz', hB0, eq_self_of_height Θ.continuous hΘ
        (by rwa [slotLine_two])]
    · exact replaceSlots_of_notMem _ hb

/-- An insertion of the trivial braid changes a tangle by an isotopy. -/
theorem IsInserted.isIsotopic_of_one {e : V → V} {γ γ' : SlabTangle n h} {X : Fin N → Set V}
    (hX : IsInsertion obst (1 : BraidGroup N) X) (hI : IsInserted e obst X γ γ') :
    γ'.IsIsotopic γ := by
  obtain ⟨e', γ₁, γ₁', h1, h1', hI', -, -⟩ :=
    hI.exists_reinserted (map_one _) hX (isInsertion_slot obst)
  obtain ⟨he, hht, hf, hs, -, -⟩ := id hI'
  exact .trans _ _ _ (.symm _ _ h1') (.trans _ _ _ (hI'.isIsotopic (map_one _)
    (isInsertion_slot obst) ⟨he, hht, hf, hs, hs, fun _ => rfl⟩) h1)

/-- Up to isotopy of both tangles a move with data is made with any chosen insertion. -/
theorem IsDataMove.exists_reinserted {d : MoveData n h N} {γ γ' : SlabTangle n h}
    {X : Fin (N + 2) → Set V} (hg : BraidGroup.toPerm (BraidGroup.ofWord d.word) = 1)
    (hX : IsInsertion d.obstacles (BraidGroup.ofWord d.word) X) (hd : IsDataMove d γ γ') :
    ∃ (e : V → V) (γ₁ γ₁' : SlabTangle n h) (s : Fin (N + 2) × Bool → ℝ),
      γ₁.IsIsotopic γ ∧ γ₁'.IsIsotopic γ' ∧ IsInserted e d.obstacles X γ₁ γ₁' ∧
      (∀ a, s a ∈ Icc (0 : ℝ) 1 ∧ γ₁.component (d.colour a.1) (s a) =
        e (BraidWord.strand ([] : BraidWord (N + 2)) a.1 (if a.2 then 2 else -1))) ∧
      ∀ a b, d.le a b = true ↔ d.colour a.1 = d.colour b.1 ∧ s a ≤ s b := by
  obtain ⟨X₀, e₀, s, hX₀, hI, hs, hle⟩ := hd
  obtain ⟨e, γ₁, γ₁', h1, h1', hI', he, hends⟩ := hI.exists_reinserted hg hX₀ hX
  refine ⟨e, γ₁, γ₁', s, h1, h1', hI', fun a => ⟨(hs a).1, ?_⟩, hle⟩
  have hz : (if a.2 = true then (2 : ℝ) else -1) ∉ Ioo (-1 : ℝ) 2 := by
    cases a.2 <;> simp
  rw [he _ (by rwa [BraidWord.strand_two]), ← (hs a).2]
  rcases hk : d.colour a.1 with i | j
  · exact hends i _ a.1 _ hz (by simpa [component, hk] using (hs a).2)
  · rfl

end Canon.SlabTangle
