/-
The Schoenflies theorem for a fan of arcs in a closed Jordan domain.
-/
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Canon.Lemmas.Jordan.Annulus

/-!
# The Schoenflies theorem with a fan of arcs

A *fan* in the closed Jordan domain of a Jordan curve `J` is a finite family of arcs from one
point `p` of `J` to other points of `J`, which otherwise run inside `J` and meet one another in
`p` only.  A homeomorphism between two Jordan curves extends to a homeomorphism between their
closed Jordan domains which maps a given fan of the first onto a given fan of the second, arc by
arc, provided the end points correspond.  The proof cuts along one arc of the fan, distributes the
other arcs over the two cells, and glues the homeomorphisms of the two cells along the cut.

## Main statements

* `Jordan.IsCut.subset_inside_left`: an arc that leaves a crosscut for a point of the first arc
  of the curve runs inside the first cell.
* `Jordan.exists_homeomorph_cell_fan`: the extension.
* `Jordan.IsJordanCurve.exists_homeomorph_of_cell`: a homeomorphism of a closed Jordan domain
  which fixes the curve pointwise extends by the identity to a homeomorphism of the plane.
-/

open Set Topology

namespace Jordan

/-- An arc from a point `p` of a crosscut to a point `q` of the first arc of the curve, which
meets the crosscut in `p` only and otherwise runs inside the curve, runs inside the first of the
two cells of the crosscut. -/
theorem IsCut.subset_inside_left {J J₁ J₂ L b : Set ℂ} {x y p q : ℂ} (h : IsCut J J₁ J₂ L x y)
    (hb : IsArc b p q) (hbL : b ∩ L = {p}) (hq : q ∈ J₁) (hqx : q ≠ x) (hqy : q ≠ y)
    (hsub : b ⊆ inside J ∪ {p, q}) : b ⊆ inside (J₁ ∪ L) ∪ {p, q} := by
  have hqJ₂ : q ∉ J₂ := fun hq₂ => by
    have hq' : q ∈ ({x, y} : Set ℂ) := h.inter_eq ▸ (⟨hq, hq₂⟩ : q ∈ J₁ ∩ J₂)
    rcases hq' with hq' | hq'
    · exact hqx hq'
    · exact hqy hq'
  have hqL : q ∉ L := fun hqL => by
    rcases h.subset hqL with hq' | hq' | hq'
    · exact (Jordan.disjoint_inside J).le_bot ⟨hq', h.left_subset hq⟩
    · exact hqx hq'
    · exact hqy hq'
  have hqcell : q ∉ cell (J₂ ∪ L) := by
    rintro (hq' | hq' | hq')
    · exact (Jordan.disjoint_inside J).le_bot ⟨h.inside_right_subset hq', h.left_subset hq⟩
    · exact hqJ₂ hq'
    · exact hqL hq'
  -- a point of the arc other than `p` and `q` lies inside one of the two cells
  have hmem : ∀ z ∈ b, z ≠ p → z ≠ q → z ∈ inside (J₁ ∪ L) ∨ z ∈ inside (J₂ ∪ L) := by
    intro z hzb hzp hzq
    have hzL : z ∉ L := fun hzL =>
      hzp (show z ∈ ({p} : Set ℂ) from hbL ▸ (⟨hzb, hzL⟩ : z ∈ b ∩ L))
    have hzJ : z ∈ inside J := by
      rcases hsub hzb with hz | hz | hz
      · exact hz
      · exact absurd hz hzp
      · exact absurd hz hzq
    rw [h.inside_eq] at hzJ
    rcases hzJ with (hz | hz) | hz
    · exact Or.inl hz
    · exact Or.inr hz
    · exact absurd hz.1 hzL
  have hcover : b \ {p} ⊆ inside (J₂ ∪ L) ∪ (cell (J₂ ∪ L))ᶜ := by
    rintro z ⟨hzb, hzp⟩
    by_cases hzq : z = q
    · exact Or.inr (hzq ▸ hqcell)
    · rcases hmem z hzb hzp hzq with hz | hz
      · exact Or.inr fun hz' => h.disjoint_inside_cell.le_bot ⟨hz, hz'⟩
      · exact Or.inl hz
  have hright : b \ {p} ⊆ (cell (J₂ ∪ L))ᶜ :=
    hb.symm.isPreconnected_diff_right.subset_right_of_subset_union
      h.isJordanCurve_right.isOpen_inside h.isJordanCurve_right.isCompact_cell.isClosed.isOpen_compl
      (disjoint_compl_right.mono_left (inside_subset_cell _)) hcover
      ⟨q, ⟨hb.right_mem, hb.ne.symm⟩, hqcell⟩
  intro z hzb
  by_cases hzp : z = p
  · exact Or.inr (Or.inl hzp)
  by_cases hzq : z = q
  · exact Or.inr (Or.inr hzq)
  rcases hmem z hzb hzp hzq with hz | hz
  · exact Or.inl hz
  · exact absurd (inside_subset_cell _ hz) (hright ⟨hzb, hzp⟩)

/-- **The Schoenflies theorem with a fan.**  Let `h₀` be a homeomorphism from the Jordan curve
`J` onto the Jordan curve `J'` and `p` a point of `J`.  Let `a j` be arcs from `p` to points `q j`
of `J` which otherwise run inside `J` and meet one another in `p` only, and `a' j` arcs from
`h₀ p` to the points `h₀ (q j)` which otherwise run inside `J'` and meet one another in `h₀ p`
only, for the indices `j` of a finite set.  Then `h₀` extends to a homeomorphism between the closed
Jordan domains which maps each `a j` onto `a' j`. -/
theorem exists_homeomorph_cell_fan {ι : Type*} (s : Finset ι) {J J' : Set ℂ} {h₀ : ℂ → ℂ}
    (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J)
    (himg : h₀ '' J = J') {p : ℂ} (hp : p ∈ J) (q : ι → ℂ) (a a' : ι → Set ℂ)
    (hq : ∀ j ∈ s, q j ∈ J) (ha : ∀ j ∈ s, IsArc (a j) p (q j))
    (hsub : ∀ j ∈ s, a j ⊆ inside J ∪ {p, q j})
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ∩ a j = {p})
    (ha' : ∀ j ∈ s, IsArc (a' j) (h₀ p) (h₀ (q j)))
    (hsub' : ∀ j ∈ s, a' j ⊆ inside J' ∪ {h₀ p, h₀ (q j)})
    (hd' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a' i ∩ a' j = {h₀ p}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J ∧ ∀ j ∈ s, H '' a j = a' j := by
  classical
  induction s using Finset.strongInduction generalizing J J' h₀ p with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · obtain ⟨H, hHc, hHinj, hHimg, hHeq⟩ := exists_homeomorph_cell hJ hJ' hc hinj himg
    exact ⟨H, hHc, hHinj, hHimg, hHeq, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  -- cut along the arc `a i`
  have hpq : p ≠ q i := (ha i hi).ne
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hun, hint⟩ := hJ.exists_arcs hp (hq i hi) hpq
  have hcut : IsCut J J₁ J₂ (a i) p (q i) := ⟨hJ, hJ₁, hJ₂, hun, hint, ha i hi, hsub i hi⟩
  have hJ₁J : J₁ ⊆ J := hcut.left_subset
  have hJ₂J : J₂ ⊆ J := hcut.right_subset
  have hcut' : IsCut J' (h₀ '' J₁) (h₀ '' J₂) (a' i) (h₀ p) (h₀ (q i)) :=
    ⟨hJ', hJ₁.image (hc.mono hJ₁J) (hinj.mono hJ₁J), hJ₂.image (hc.mono hJ₂J) (hinj.mono hJ₂J),
      by rw [← image_union, hun, himg], by rw [← hinj.image_inter hJ₁J hJ₂J, hint, image_pair],
      ha' i hi, hsub' i hi⟩
  obtain ⟨g, hg, hginj, hgimg, hgp, hgq⟩ := (ha i hi).exists_map (ha' i hi)
  obtain ⟨k₁, hk₁c, hk₁inj, hk₁img, hk₁, hk₁L⟩ :=
    hcut.exists_map_left hcut' hc hinj rfl rfl rfl hg hginj hgimg hgp hgq
  obtain ⟨k₂, hk₂c, hk₂inj, hk₂img, hk₂, hk₂L⟩ :=
    hcut.symm.exists_map_left hcut'.symm hc hinj rfl rfl rfl hg hginj hgimg hgp hgq
  have hne : ∀ j ∈ s, j ≠ i → q j ≠ q i := fun j hj hji h => hpq.symm (by
    have hmem : q i ∈ a i ∩ a j := ⟨(ha i hi).right_mem, h ▸ (ha j hj).right_mem⟩
    rw [hd i hi j hj (Ne.symm hji)] at hmem
    exact hmem)
  -- one of the two cells, with the arcs of the fan that end on its arc of the curve
  have key : ∀ (K₁ K₂ : Set ℂ) (k : ℂ → ℂ), IsCut J K₁ K₂ (a i) p (q i) →
      IsCut J' (h₀ '' K₁) (h₀ '' K₂) (a' i) (h₀ p) (h₀ (q i)) → ContinuousOn k (K₁ ∪ a i) →
      InjOn k (K₁ ∪ a i) → k '' (K₁ ∪ a i) = h₀ '' K₁ ∪ a' i → EqOn k h₀ K₁ →
      ∃ H : ℂ → ℂ, ContinuousOn H (cell (K₁ ∪ a i)) ∧ InjOn H (cell (K₁ ∪ a i)) ∧
        H '' cell (K₁ ∪ a i) = cell (h₀ '' K₁ ∪ a' i) ∧ EqOn H k (K₁ ∪ a i) ∧
        ∀ j ∈ s, j ≠ i → q j ∈ K₁ → a j ⊆ cell (K₁ ∪ a i) ∧ H '' a j = a' j := by
    intro K₁ K₂ k hK hK' hkc hkinj hkimg hk
    have hpK : p ∈ K₁ := hK.left.left_mem
    have hin : ∀ j ∈ s, j ≠ i → q j ∈ K₁ → a j ⊆ inside (K₁ ∪ a i) ∪ {p, q j} :=
      fun j hj hji hjK => hK.subset_inside_left (ha j hj) (hd j hj i hi hji) hjK
        (ha j hj).ne.symm (hne j hj hji) (hsub j hj)
    have ht : (s.erase i).filter (fun j => q j ∈ K₁) ⊂ s :=
      (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hi)
    have hts : ∀ j ∈ (s.erase i).filter (fun j => q j ∈ K₁), j ∈ s ∧ j ≠ i ∧ q j ∈ K₁ :=
      fun j hj => ⟨Finset.mem_of_mem_erase (Finset.mem_filter.1 hj).1,
        Finset.ne_of_mem_erase (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩
    obtain ⟨H, hHc, hHinj, hHimg, hHeq, hHa⟩ := ih _ ht hK.isJordanCurve_left
      hK'.isJordanCurve_left hkc hkinj hkimg (Or.inl hpK) (fun j hj => Or.inl (hts j hj).2.2)
      (fun j hj => ha j (hts j hj).1) (fun j hj => hin j (hts j hj).1 (hts j hj).2.1 (hts j hj).2.2)
      (fun j hj l hl hjl => hd j (hts j hj).1 l (hts l hl).1 hjl)
      (fun j hj => by rw [hk hpK, hk (hts j hj).2.2]; exact ha' j (hts j hj).1)
      (fun j hj => by
        rw [hk hpK, hk (hts j hj).2.2]
        obtain ⟨hjs, hji, hjK⟩ := hts j hj
        exact hK'.subset_inside_left (ha' j hjs) (hd' j hjs i hi hji) (mem_image_of_mem h₀ hjK)
          (fun h => (ha j hjs).ne.symm (hinj (hq j hjs) hp h))
          (fun h => hne j hjs hji (hinj (hq j hjs) (hq i hi) h)) (hsub' j hjs))
      (fun j hj l hl hjl => by rw [hk hpK]; exact hd' j (hts j hj).1 l (hts l hl).1 hjl)
    refine ⟨H, hHc, hHinj, hHimg, hHeq, fun j hj hji hjK => ⟨fun z hz => ?_, hHa j ?_⟩⟩
    · rcases hin j hj hji hjK hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr (Or.inl (hz ▸ hpK))
      · exact Or.inr (Or.inl (hz ▸ hjK))
    · exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hji, hj⟩, hjK⟩
  obtain ⟨H₁, hH₁c, hH₁inj, hH₁img, hH₁eq, hH₁a⟩ := key J₁ J₂ k₁ hcut hcut' hk₁c hk₁inj hk₁img hk₁
  obtain ⟨H₂, hH₂c, hH₂inj, hH₂img, hH₂eq, hH₂a⟩ :=
    key J₂ J₁ k₂ hcut.symm hcut'.symm hk₂c hk₂inj hk₂img hk₂
  have hL : EqOn H₁ H₂ (a i) := fun z hz =>
    ((hH₁eq (Or.inr hz)).trans (hk₁L hz)).trans ((hH₂eq (Or.inr hz)).trans (hk₂L hz)).symm
  have hLimg : H₁ '' a i = a' i := by
    rw [← hgimg]
    exact image_congr fun z hz => (hH₁eq (Or.inr hz)).trans (hk₁L hz)
  obtain ⟨H, hHc, hHinj, hHimg, hE₁, hE₂⟩ :=
    hcut.exists_glue hcut' hH₁c hH₁inj hH₁img hH₂c hH₂inj hH₂img hL hLimg
  refine ⟨H, hHc, hHinj, hHimg, fun z hz => ?_, fun j hj => ?_⟩
  · rw [← hun] at hz
    rcases hz with hz | hz
    · exact (hE₁ (Or.inr (Or.inl hz))).trans ((hH₁eq (Or.inl hz)).trans (hk₁ hz))
    · exact (hE₂ (Or.inr (Or.inl hz))).trans ((hH₂eq (Or.inl hz)).trans (hk₂ hz))
  · by_cases hji : j = i
    · rw [hji, ← hLimg]
      exact image_congr fun z hz => hE₁ (Or.inr (Or.inr hz))
    · have hqj : q j ∈ J₁ ∪ J₂ := hun ▸ hq j hj
      rcases hqj with hqj | hqj
      · rw [← (hH₁a j hj hji hqj).2]
        exact image_congr fun z hz => hE₁ ((hH₁a j hj hji hqj).1 hz)
      · rw [← (hH₂a j hj hji hqj).2]
        exact image_congr fun z hz => hE₂ ((hH₂a j hj hji hqj).1 hz)

/-- A homeomorphism of the closed Jordan domain of a Jordan curve onto itself which fixes every
point of the curve extends by the identity to a homeomorphism of the plane. -/
theorem IsJordanCurve.exists_homeomorph_of_cell {J : Set ℂ} (hJ : IsJordanCurve J) {H : ℂ → ℂ}
    (hc : ContinuousOn H (cell J)) (hinj : InjOn H (cell J)) (himg : H '' cell J = cell J)
    (hfix : ∀ z ∈ J, H z = z) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn G H (cell J) ∧ ∀ z, z ∉ inside J → G z = z := by
  classical
  have hG₁ : EqOn (fun z => if z ∈ cell J then H z else z) H (cell J) := fun z hz => if_pos hz
  have hG₀ : ∀ z, z ∉ cell J → (fun z => if z ∈ cell J then H z else z) z = z :=
    fun z hz => if_neg hz
  have hG₂ : ∀ z, z ∉ inside J → (fun z => if z ∈ cell J then H z else z) z = z := by
    intro z hz
    by_cases hzc : z ∈ cell J
    · rw [hG₁ hzc]
      exact hfix z (hzc.resolve_left hz)
    · exact hG₀ z hzc
  have hcl : IsClosed (cell J) := hJ.isCompact_cell.isClosed
  have hcl' : IsClosed (inside J)ᶜ := hJ.isOpen_inside.isClosed_compl
  have hcov : cell J ∪ (inside J)ᶜ = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ inside J
    · exact Or.inl (Or.inl hz)
    · exact Or.inr hz
  have hGc : Continuous fun z => if z ∈ cell J then H z else z := by
    rw [← continuousOn_univ, ← hcov]
    exact (hc.congr hG₁).union_of_isClosed (continuousOn_id.congr fun z hz => hG₂ z hz) hcl hcl'
  have hmem : ∀ z ∈ cell J, (fun z => if z ∈ cell J then H z else z) z ∈ cell J := fun z hz => by
    rw [hG₁ hz, ← himg]
    exact mem_image_of_mem H hz
  have hGinj : Function.Injective fun z => if z ∈ cell J then H z else z := by
    intro x y hxy
    by_cases hx : x ∈ cell J <;> by_cases hy : y ∈ cell J
    · rw [hG₁ hx, hG₁ hy] at hxy
      exact hinj hx hy hxy
    · exact absurd (hG₀ y hy ▸ hxy ▸ hmem x hx) hy
    · exact absurd (hG₀ x hx ▸ hxy.symm ▸ hmem y hy) hx
    · rwa [hG₀ x hx, hG₀ y hy] at hxy
  have hGsurj : Function.Surjective fun z => if z ∈ cell J then H z else z := by
    intro w
    by_cases hw : w ∈ cell J
    · rw [← himg] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨z, hG₁ hz⟩
    · exact ⟨w, hG₀ w hw⟩
  have hGclosed : IsClosedMap fun z => if z ∈ cell J then H z else z := by
    intro F hF
    have himgF : (fun z => if z ∈ cell J then H z else z) '' F =
        H '' (F ∩ cell J) ∪ F ∩ (inside J)ᶜ := by
      ext w
      constructor
      · rintro ⟨z, hzF, rfl⟩
        by_cases hz : z ∈ cell J
        · exact Or.inl ⟨z, ⟨hzF, hz⟩, (hG₁ hz).symm⟩
        · have hz' : z ∉ inside J := fun h => hz (Or.inl h)
          exact Or.inr (by rw [hG₂ z hz']; exact ⟨hzF, hz'⟩)
      · rintro (⟨z, ⟨hzF, hz⟩, rfl⟩ | ⟨hwF, hw⟩)
        · exact ⟨z, hzF, hG₁ hz⟩
        · exact ⟨w, hwF, hG₂ w hw⟩
    rw [himgF]
    exact ((hJ.isCompact_cell.inter_left hF).image_of_continuousOn
      (hc.mono inter_subset_right)).isClosed.union (hF.inter hcl')
  exact ⟨(Equiv.ofBijective _ ⟨hGinj, hGsurj⟩).toHomeomorphOfContinuousClosed hGc hGclosed,
    hG₁, hG₂⟩

end Jordan
