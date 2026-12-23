/-
Covers of locally planar spaces in which no four members meet.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Covers of order three of locally planar spaces

Slightly thickened bricks of the plane cover it so that no four of them meet.  Hence every open
cover of a compact Hausdorff space, each point of which has a compact neighbourhood that embeds
in the plane, has a finite open refinement in which no four members meet.

## Main definitions

* `planarBrick η j`: the open brick with sides about `η` in the row and column given by `j`.

## Main results

* `planarBrick_not_four`: no four bricks meet.
* `exists_open_refinement_no_four_of_planar`: the refinement.
-/

open Set Metric Complex
open scoped Topology

universe u

/-- The brick of the row `j.1` and the column `j.2`, of size `η`, thickened by `η / 8`; each row
is shifted by half a brick against the one below. -/
def planarBrick (η : ℝ) (j : ℤ × ℤ) : Set ℂ :=
  {z | z.im / η ∈ Ioo ((j.1 : ℝ) - 1 / 8) (j.1 + 9 / 8) ∧
    z.re / η ∈ Ioo ((j.2 : ℝ) + j.1 / 2 - 1 / 8) (j.2 + j.1 / 2 + 9 / 8)}

/-- The bricks are open. -/
theorem isOpen_planarBrick (η : ℝ) (j : ℤ × ℤ) : IsOpen (planarBrick η j) :=
  (isOpen_Ioo.preimage (continuous_im.div_const η)).inter
    (isOpen_Ioo.preimage (continuous_re.div_const η))

/-- The bricks cover the plane. -/
theorem exists_mem_planarBrick (η : ℝ) (z : ℂ) : ∃ j, z ∈ planarBrick η j := by
  refine ⟨(⌊z.im / η⌋, ⌊z.re / η - ⌊z.im / η⌋ / 2⌋), ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [Int.floor_le (z.im / η), Int.lt_floor_add_one (z.im / η),
      Int.floor_le (z.re / η - ⌊z.im / η⌋ / 2), Int.lt_floor_add_one (z.re / η - ⌊z.im / η⌋ / 2)]

/-- Two points of one brick are close. -/
theorem dist_le_of_mem_planarBrick {η : ℝ} (hη : 0 < η) {j : ℤ × ℤ} {z w : ℂ}
    (hz : z ∈ planarBrick η j) (hw : w ∈ planarBrick η j) : dist z w ≤ 3 * η := by
  obtain ⟨⟨hz₀, hz₁⟩, hz₂, hz₃⟩ := hz
  obtain ⟨⟨hw₀, hw₁⟩, hw₂, hw₃⟩ := hw
  rw [div_lt_iff₀ hη] at hz₁ hz₃ hw₁ hw₃
  rw [lt_div_iff₀ hη] at hz₀ hz₂ hw₀ hw₂
  rw [dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h₁ : |(z - w).re| ≤ 5 / 4 * η := by rw [abs_le, sub_re]; constructor <;> linarith
  have h₂ : |(z - w).im| ≤ 5 / 4 * η := by rw [abs_le, sub_im]; constructor <;> linarith
  linarith

/-- **No four bricks meet**: at a point the numbers `2 j.2 + j.1` of the bricks are distinct and
differ by at most two. -/
theorem planarBrick_not_four {η : ℝ} {z : ℂ} {a b c d : ℤ × ℤ} (ha : z ∈ planarBrick η a)
    (hb : z ∈ planarBrick η b) (hc : z ∈ planarBrick η c) (hd : z ∈ planarBrick η d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    False := by
  have key : ∀ i j : ℤ × ℤ, z ∈ planarBrick η i → z ∈ planarBrick η j → i ≠ j →
      2 * i.2 + i.1 ≠ 2 * j.2 + j.1 ∧ 2 * i.2 + i.1 - (2 * j.2 + j.1) ≤ 2 := by
    rintro i j ⟨⟨hi₀, hi₁⟩, hi₂, hi₃⟩ ⟨⟨hj₀, hj₁⟩, hj₂, hj₃⟩ hne
    have h₁ : i.1 < j.1 + 2 := by exact_mod_cast (show (i.1 : ℝ) < j.1 + 2 by linarith)
    have h₁' : j.1 < i.1 + 2 := by exact_mod_cast (show (j.1 : ℝ) < i.1 + 2 by linarith)
    have h₂ : 2 * i.2 + i.1 < 2 * j.2 + j.1 + 3 := by
      exact_mod_cast (show 2 * (i.2 : ℝ) + i.1 < 2 * j.2 + j.1 + 3 by linarith)
    refine ⟨fun h => hne (Prod.ext ?_ ?_), by omega⟩ <;> omega
  have := key a b ha hb hab
  have := key b a hb ha hab.symm
  have := key a c ha hc hac
  have := key c a hc ha hac.symm
  have := key a d ha hd had
  have := key d a hd ha had.symm
  have := key b c hb hc hbc
  have := key c b hc hb hbc.symm
  have := key b d hb hd hbd
  have := key d b hd hb hbd.symm
  have := key c d hc hd hcd
  have := key d c hd hc hcd.symm
  omega

variable {B : Type u} [TopologicalSpace B] [T2Space B] {ι : Type*}

/-- A finite open cover can be shrunk so that no four members meet on a given compact set that
embeds in the plane. -/
theorem exists_open_shrinking_no_four_on_planar [Finite ι] [Nonempty ι] {V : ι → Set B}
    (hVo : ∀ i, IsOpen (V i)) (hV : ⋃ i, V i = univ) {K : Set B} (hK : IsCompact K) {χ : B → ℂ}
    (hχ : ContinuousOn χ K) (hinj : InjOn χ K) :
    ∃ V' : ι → Set B, (∀ i, IsOpen (V' i) ∧ V' i ⊆ V i) ∧ (⋃ i, V' i) = univ ∧
      ∀ x ∈ K, ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        x ∈ V' a → x ∈ V' b → x ∈ V' c → x ∈ V' d → False := by
  classical
  -- a Lebesgue number for the images of the members
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (hK.image_of_continuousOn hχ)
    (c := fun i => (χ '' (K \ V i))ᶜ)
    (fun i => ((hK.diff (hVo i)).image_of_continuousOn (hχ.mono sdiff_subset)).isClosed.isOpen_compl)
    fun p hp => by
      obtain ⟨x, hx, rfl⟩ := hp
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.symm ▸ mem_univ x)
      refine mem_iUnion.2 ⟨i, ?_⟩
      rintro ⟨y, hy, he⟩
      exact hy.2 (hinj hy.1 hx he ▸ hi)
  set η : ℝ := δ / 4
  have hη : 0 < η := by positivity
  obtain ⟨t, ht⟩ := (hK.image_of_continuousOn hχ).elim_finite_subcover (planarBrick η)
    (isOpen_planarBrick η) fun p _ => mem_iUnion.2 (exists_mem_planarBrick η p)
  have hsel : ∀ j, ∃ i, ∀ y ∈ K, χ y ∈ planarBrick η j → y ∈ V i := by
    intro j
    by_cases hj : ∃ y ∈ K, χ y ∈ planarBrick η j
    · obtain ⟨y₀, hy₀, hy₀'⟩ := hj
      obtain ⟨i, hi⟩ := hball (χ y₀) (mem_image_of_mem χ hy₀)
      refine ⟨i, fun y hy hy' => by_contra fun hne => hi ?_ (mem_image_of_mem χ ⟨hy, hne⟩)⟩
      exact mem_ball.2 ((dist_le_of_mem_planarBrick hη hy' hy₀').trans_lt
        (show 3 * (δ / 4) < δ by linarith))
    · exact ⟨Classical.arbitrary ι, fun y hy hy' => absurd ⟨y, hy, hy'⟩ hj⟩
  choose sel hsel using hsel
  choose O hOo hO using fun j => continuousOn_iff'.1 hχ _ (isOpen_planarBrick η j)
  refine ⟨fun i => V i \ K ∪ ⋃ j ∈ t.filter fun j => sel j = i, V i ∩ O j, fun i => ⟨?_, ?_⟩,
    ?_, fun x hx a b c d hab hac had hbc hbd hcd ha hb hc hd => ?_⟩
  · exact ((hVo i).sdiff hK.isClosed).union
      (isOpen_biUnion fun j _ => (hVo i).inter (hOo j))
  · exact union_subset sdiff_subset (iUnion₂_subset fun j _ => inter_subset_left)
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_cases hx : x ∈ K
    · obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 (ht (mem_image_of_mem χ hx))
      refine ⟨sel j, Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_filter.2 ⟨hjt, rfl⟩,
        hsel j x hx hj, ?_⟩)⟩
      exact ((Set.ext_iff.1 (hO j) x).1 ⟨hj, hx⟩).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.symm ▸ mem_univ x)
      exact ⟨i, Or.inl ⟨hi, hx⟩⟩
  · have key : ∀ i, x ∈ V i \ K ∪ ⋃ j ∈ t.filter fun j => sel j = i, V i ∩ O j →
        ∃ j, sel j = i ∧ χ x ∈ planarBrick η j := by
      rintro i (⟨-, h⟩ | h)
      · exact absurd hx h
      · obtain ⟨j, hj, -, hxO⟩ := mem_iUnion₂.1 h
        exact ⟨j, (Finset.mem_filter.1 hj).2, ((Set.ext_iff.1 (hO j) x).2 ⟨hxO, hx⟩).1⟩
    obtain ⟨ja, rfl, ha'⟩ := key a ha
    obtain ⟨jb, rfl, hb'⟩ := key b hb
    obtain ⟨jc, rfl, hc'⟩ := key c hc
    obtain ⟨jd, rfl, hd'⟩ := key d hd
    exact planarBrick_not_four ha' hb' hc' hd' (ne_of_apply_ne sel hab) (ne_of_apply_ne sel hac)
      (ne_of_apply_ne sel had) (ne_of_apply_ne sel hbc) (ne_of_apply_ne sel hbd)
      (ne_of_apply_ne sel hcd)

/-- **Refinements of order three.**  In a compact Hausdorff space each point of which has a
compact neighbourhood that embeds in the plane, every cover by neighbourhoods has a finite open
refinement in which no four members meet. -/
theorem exists_open_refinement_no_four_of_planar [CompactSpace B]
    (hB : ∀ b : B, ∃ K ∈ 𝓝 b, IsCompact K ∧ ∃ χ : B → ℂ, ContinuousOn χ K ∧ InjOn χ K)
    (W : B → Set B) (hW : ∀ b, W b ∈ 𝓝 b) :
    ∃ (m : ℕ) (U : Fin m → Set B), (∀ a, IsOpen (U a) ∧ ∃ b, U a ⊆ W b) ∧
      (⋃ a, U a) = univ ∧ ∀ a b c d, b < a → c < b → d < c → U a ∩ U b ∩ U c ∩ U d = ∅ := by
  classical
  choose K hK hKc χ hχ hinj using hB
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : B => interior (W b))
    (fun _ => isOpen_interior) fun b _ => mem_iUnion.2 ⟨b, mem_interior_iff_mem_nhds.2 (hW b)⟩
  obtain ⟨r, hr⟩ := isCompact_univ.elim_finite_subcover (fun b : B => interior (K b))
    (fun _ => isOpen_interior) fun b _ => mem_iUnion.2 ⟨b, mem_interior_iff_mem_nhds.2 (hK b)⟩
  let V : Fin s.card → Set B := fun i => interior (W (s.equivFin.symm i))
  have hV : ⋃ i, V i = univ := eq_univ_of_forall fun x => by
    obtain ⟨b, hb, hx⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact mem_iUnion.2 ⟨s.equivFin ⟨b, hb⟩, by simpa [V] using hx⟩
  have step : ∀ r : Finset B, ∃ U : Fin s.card → Set B, (∀ i, IsOpen (U i) ∧ U i ⊆ V i) ∧
      (⋃ i, U i) = univ ∧ ∀ k ∈ r, ∀ x ∈ K k, ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c →
        b ≠ d → c ≠ d → x ∈ U a → x ∈ U b → x ∈ U c → x ∈ U d → False := by
    intro r
    induction r using Finset.induction with
    | empty => exact ⟨V, fun i => ⟨isOpen_interior, Subset.rfl⟩, hV, by simp⟩
    | @insert k r _ ih =>
      obtain ⟨U, hU, hUc, hUr⟩ := ih
      obtain ⟨i₀, -⟩ := mem_iUnion.1 (hUc.symm ▸ mem_univ k)
      have : Nonempty (Fin s.card) := ⟨i₀⟩
      obtain ⟨U', hU', hUc', hUk⟩ := exists_open_shrinking_no_four_on_planar
        (fun i => (hU i).1) hUc (hKc k) (hχ k) (hinj k)
      refine ⟨U', fun i => ⟨(hU' i).1, (hU' i).2.trans (hU i).2⟩, hUc', ?_⟩
      refine (Finset.forall_mem_insert _ _ _).2
        ⟨hUk, fun l hl x hx a b c d h₁ h₂ h₃ h₄ h₅ h₆ ha hb hc hd => ?_⟩
      exact hUr l hl x hx a b c d h₁ h₂ h₃ h₄ h₅ h₆ ((hU' a).2 ha) ((hU' b).2 hb) ((hU' c).2 hc)
        ((hU' d).2 hd)
  obtain ⟨U, hU, hUc, hUr⟩ := step r
  refine ⟨_, U, fun i => ⟨(hU i).1, _, (hU i).2.trans interior_subset⟩, hUc,
    fun a b c d hba hcb hdc => eq_empty_of_forall_notMem ?_⟩
  rintro x ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  obtain ⟨k, hk, hx⟩ := mem_iUnion₂.1 (hr (mem_univ x))
  exact hUr k hk x (interior_subset hx) a b c d hba.ne' (hcb.trans hba).ne'
    ((hdc.trans hcb).trans hba).ne' hcb.ne' (hdc.trans hcb).ne' hdc.ne' ha hb hc hd
