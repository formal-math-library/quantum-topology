/-
Replacing the first part of an arc of a cone move gives a cone move.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.Jordan.ArcChain

/-!
# A cone move with one arc replaced

Let `L'` come from `L` by a cone move at the marked point `m` relative to `K`, let `β` be the
first part, from `m` to a point `b`, of one of the arcs of `L'` in the disc of the move, and
let `α` be another arc from `m` to `b` inside the open disc, which meets `L'` in `m` and `b`
only.  Then `L' \ β ∪ α` comes from `L` by a cone move at `m` relative to `K`, in the same
chart: the compact set of the move is enlarged by the pictures of `α` and `β`, and the arc
through `b` is replaced by `α` followed by the rest of the old arc.

## Main results

* `MarkedSurface.exists_arcs_diff_union_arc`: the new family of arcs.
* `MarkedSurface.isConeMove_diff_union_arc_of_planar`: the statement in a planar chart.
* `MarkedSurface.isConeMove_diff_union_arc_of_halfPlanar`: the statement in a half-planar
  chart.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **The new family of arcs.**  Let the part of `L'` in a set `D` be the union of arcs
`arc v` from `m`, any two of which meet in `m` only; let the arc `arc v₀` be the arc `β` from
`m` to `b` followed by the arc `lam`, and let `α ⊆ D` be an arc from `m` to `b` that meets `L'`
in `m` and `b` only.  Then the part of `L' \ β ∪ α` in `D` is the union of the arcs `arc v`,
`v ≠ v₀`, and of the arc `α ∪ lam`, with the same end points, and any two of these meet in `m`
only. -/
theorem exists_arcs_diff_union_arc {L' α β lam D : Set S} {m b : S} {dL : Finset ℂ} {v₀ : ℂ}
    {arc : ℂ → Set S} {q : ℂ → S} (harc : ∀ v ∈ dL, Jordan.IsArc (arc v) m (q v))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ D = ⋃ v ∈ dL, arc v) (hv₀ : v₀ ∈ dL) (hβ : Jordan.IsArc β m b)
    (hlam : Jordan.IsArc lam b (q v₀)) (hun : β ∪ lam = arc v₀) (hint : β ∩ lam = {b})
    (hα : Jordan.IsArc α m b) (hαD : α ⊆ D) (hαL : α ∩ L' = {m, b}) :
    ∃ arc' : ℂ → Set S, (∀ v ∈ dL, Jordan.IsArc (arc' v) m (q v)) ∧
      (∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc' v ∩ arc' w = {m}) ∧
      (L' \ β ∪ α) ∩ D = ⋃ v ∈ dL, arc' v := by
  classical
  have hmb : m ≠ b := hβ.ne
  have hsubL : ∀ v ∈ dL, arc v ⊆ L' ∩ D := fun v hv =>
    hL' ▸ subset_biUnion_of_mem (u := fun v => arc v) hv
  have hβarc : β ⊆ arc v₀ := hun ▸ subset_union_left
  have hlamarc : lam ⊆ arc v₀ := hun ▸ subset_union_right
  have hmlam : m ∉ lam := fun h => hmb (hint.subset ⟨hβ.left_mem, h⟩)
  have hαlam : α ∩ lam = {b} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hα.right_mem, hlam.left_mem⟩)
    rintro y ⟨hyα, hylam⟩
    rcases hαL.subset ⟨hyα, (hsubL v₀ hv₀ (hlamarc hylam)).1⟩ with rfl | rfl
    · exact absurd hylam hmlam
    · rfl
  have hbarc : ∀ w ∈ dL, w ≠ v₀ → b ∉ arc w := fun w hw hne hb =>
    hmb ((hdisj v₀ hv₀ w hw hne.symm).subset ⟨hβarc hβ.right_mem, hb⟩ : b = m).symm
  have hnew : ∀ w ∈ dL, w ≠ v₀ → (α ∪ lam) ∩ arc w = {m} := by
    intro w hw hne
    refine Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨Or.inl hα.left_mem, (harc w hw).left_mem⟩)
    rintro y ⟨hy | hy, hyw⟩
    · rcases hαL.subset ⟨hy, (hsubL w hw hyw).1⟩ with rfl | rfl
      · rfl
      · exact absurd hyw (hbarc w hw hne)
    · exact (hdisj v₀ hv₀ w hw hne.symm).subset ⟨hlamarc hy, hyw⟩
  obtain ⟨arc', h₀, hne'⟩ : ∃ arc' : ℂ → Set S, arc' v₀ = α ∪ lam ∧
      ∀ v, v ≠ v₀ → arc' v = arc v :=
    ⟨fun v => if v = v₀ then α ∪ lam else arc v, if_pos rfl, fun v hv => if_neg hv⟩
  refine ⟨arc', fun v hv => ?_, fun v hv w hw hne => ?_, ?_⟩
  · by_cases h : v = v₀
    · rw [h, h₀]
      exact hα.union hlam hαlam
    · rw [hne' v h]
      exact harc v hv
  · by_cases h₁ : v = v₀ <;> by_cases h₂ : w = v₀
    · exact absurd (h₁.trans h₂.symm) hne
    · rw [h₁, h₀, hne' w h₂]
      exact hnew w hw h₂
    · rw [h₂, h₀, hne' v h₁, inter_comm]
      exact hnew v hv h₁
    · rw [hne' v h₁, hne' w h₂]
      exact hdisj v hv w hw hne
  · ext y
    simp only [mem_inter_iff, mem_union, mem_sdiff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨hyL, hyβ⟩ | hyα, hyD⟩
      · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (hL'.subset (⟨hyL, hyD⟩ : y ∈ L' ∩ D))
        by_cases h : v = v₀
        · refine ⟨v₀, hv₀, ?_⟩
          rw [h₀]
          exact Or.inr ((hun.superset (h ▸ hyv) : y ∈ β ∪ lam).resolve_left hyβ)
        · exact ⟨v, hv, by rwa [hne' v h]⟩
      · exact ⟨v₀, hv₀, by rw [h₀]; exact Or.inl hyα⟩
    · rintro ⟨v, hv, hyv⟩
      by_cases h : v = v₀
      · rw [h, h₀] at hyv
        rcases hyv with hyα | hylam
        · exact ⟨Or.inr hyα, hαD hyα⟩
        · have hy := hsubL v₀ hv₀ (hlamarc hylam)
          by_cases hyβ : y ∈ β
          · have hyb : y = b := hint.subset ⟨hyβ, hylam⟩
            exact ⟨Or.inr (hyb ▸ hα.right_mem), hy.2⟩
          · exact ⟨Or.inl ⟨hy.1, hyβ⟩, hy.2⟩
      · rw [hne' v h] at hyv
        have hy := hsubL v hv hyv
        by_cases hyβ : y ∈ β
        · have hym : y = m := (hdisj v hv v₀ hv₀ h).subset ⟨hyv, hβarc hyβ⟩
          exact ⟨Or.inr (hym ▸ hα.left_mem), hy.2⟩
        · exact ⟨Or.inl ⟨hy.1, hyβ⟩, hy.2⟩

omit [TopologicalSpace S] in
/-- Outside a set that contains `α` and `β` and outside which `L'` agrees with `L`, the set
`L' \ β ∪ α` agrees with `L`. -/
theorem diff_union_diff_eq {L L' α β A : Set S} (hLA : L' \ A = L \ A) :
    (L' \ β ∪ α) \ (A ∪ (α ∪ β)) = L \ (A ∪ (α ∪ β)) := by
  ext y
  have h1 : y ∈ L' \ A ↔ y ∈ L \ A := by rw [hLA]
  simp only [mem_sdiff, mem_union] at h1 ⊢
  tauto

/-- **A cone move in a planar chart with one arc replaced.**  Let `L'` come from `L` by a cone
move relative to `K` in the planar chart `e`, with arcs `arc v`; let `arc v₀` be the arc `β`
from `m` to `b` followed by the arc `lam`, and let `α` be an arc from `m` to `b` which meets
`L'` in `m` and `b` only, the arcs `α` and `β` lying over the open unit disc.  Then
`L' \ β ∪ α` comes from `L` by a cone move relative to `K`. -/
theorem isConeMove_diff_union_arc_of_planar {K L L' α β lam : Set S} {m b : S}
    {dK dL : Finset ℂ} {v₀ : ℂ} (hm : m ∈ M) (hdd : Disjoint dK dL)
    (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (e : OpenPartialHomeomorph S ℂ) (hme : m ∈ e.source)
    (hm0 : e m = 0) (hball : closedBall 0 1 ⊆ e.target) (hM : e.source ∩ M = {m})
    (hK : e '' (K ∩ e.source) = star dK ∩ e.target)
    (hL : e '' (L ∩ e.source) = star dL ∩ e.target) {A : Set ℂ} (hAc : IsCompact A)
    (hA : A ⊆ ball 0 1) (hLA : L' \ e.symm '' A = L \ e.symm '' A) {arc : ℂ → Set S}
    (harc : ∀ v ∈ dL, Jordan.IsArc (arc v) m (e.symm v))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ e.symm '' closedBall 0 1 = ⋃ v ∈ dL, arc v) (hv₀ : v₀ ∈ dL)
    (hβ : Jordan.IsArc β m b) (hlam : Jordan.IsArc lam b (e.symm v₀))
    (hun : β ∪ lam = arc v₀) (hint : β ∩ lam = {b}) (hα : Jordan.IsArc α m b)
    (hαball : α ⊆ e.symm '' ball 0 1) (hβball : β ⊆ e.symm '' ball 0 1)
    (hαL : α ∩ L' = {m, b}) : IsConeMove M K L (L' \ β ∪ α) m := by
  obtain ⟨arc', harc', hdisj', hL''⟩ := exists_arcs_diff_union_arc harc hdisj hL' hv₀ hβ hlam
    hun hint hα (hαball.trans (image_mono ball_subset_closedBall)) hαL
  have hsub : α ∪ β ⊆ e.symm '' ball 0 1 := union_subset hαball hβball
  have hsrc : α ∪ β ⊆ e.source := by
    rintro _ hx
    obtain ⟨z, hz, rfl⟩ := hsub hx
    exact e.map_target (hball (ball_subset_closedBall hz))
  have himg : e.symm '' (A ∪ e '' (α ∪ β)) = e.symm '' A ∪ (α ∪ β) := by
    rw [image_union]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [e.left_inv (hsrc hx)]
    · intro hy
      exact ⟨e y, mem_image_of_mem e hy, e.left_inv (hsrc hy)⟩
  refine ⟨hm, dK, dL, hdd, hn, Or.inl ⟨e, hme, hm0, hball, hM, hK, hL,
    ⟨A ∪ e '' (α ∪ β), hAc.union ((hα.isCompact.union hβ.isCompact).image_of_continuousOn
      (e.continuousOn.mono hsrc)), union_subset hA ?_, ?_⟩, arc', harc', hdisj', hL''⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hx
    rwa [e.right_inv (hball (ball_subset_closedBall hz))]
  · rw [himg]
    exact diff_union_diff_eq hLA

/-- **A cone move in a half-planar chart with one arc replaced.**  The same as
`MarkedSurface.isConeMove_diff_union_arc_of_planar` for a cone move in a half-planar chart. -/
theorem isConeMove_diff_union_arc_of_halfPlanar {K L L' α β lam : Set S} {m b : S}
    {dK dL : Finset ℂ} {v₀ : ℂ} (hm : m ∈ M) (hdd : Disjoint dK dL)
    (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (e : OpenPartialHomeomorph S halfPlane) (hme : m ∈ e.source)
    (hm0 : (e m : ℂ) = 0) (hball : {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ e.target)
    (hM : e.source ∩ M = {m}) (him : ∀ v ∈ dK ∪ dL, 0 < v.im)
    (hK : e '' (K ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dK ∩ e.target)
    (hL : e '' (L ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dL ∩ e.target)
    {A : Set halfPlane} (hAc : IsCompact A) (hA : A ⊆ {z : halfPlane | ‖(z : ℂ)‖ < 1})
    (hLA : L' \ e.symm '' A = L \ e.symm '' A) {arc : ℂ → Set S}
    (harc : ∀ v ∈ dL, ∃ z : halfPlane, (z : ℂ) = v ∧ Jordan.IsArc (arc v) m (e.symm z))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} = ⋃ v ∈ dL, arc v) (hv₀ : v₀ ∈ dL)
    (hβ : Jordan.IsArc β m b)
    (hlam : ∃ z : halfPlane, (z : ℂ) = v₀ ∧ Jordan.IsArc lam b (e.symm z))
    (hun : β ∪ lam = arc v₀) (hint : β ∩ lam = {b}) (hα : Jordan.IsArc α m b)
    (hαball : α ⊆ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ < 1})
    (hβball : β ⊆ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ < 1}) (hαL : α ∩ L' = {m, b}) :
    IsConeMove M K L (L' \ β ∪ α) m := by
  have hlt : {z : halfPlane | ‖(z : ℂ)‖ < 1} ⊆ {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} :=
    fun z (hz : ‖(z : ℂ)‖ < 1) => (le_of_lt hz : ‖(z : ℂ)‖ ≤ 1)
  have : Nonempty halfPlane := ⟨⟨0, le_of_eq Complex.zero_im.symm⟩⟩
  choose! z hzv hzarc using harc
  obtain ⟨z', hz', hlam'⟩ := hlam
  have hz'eq : z' = z v₀ := Subtype.ext (hz'.trans (hzv v₀ hv₀).symm)
  rw [hz'eq] at hlam'
  obtain ⟨arc', harc', hdisj', hL''⟩ := exists_arcs_diff_union_arc (q := fun v => e.symm (z v))
    hzarc hdisj hL' hv₀ hβ hlam' hun hint hα (hαball.trans (image_mono hlt)) hαL
  have hsub : α ∪ β ⊆ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ < 1} := union_subset hαball hβball
  have hsrc : α ∪ β ⊆ e.source := by
    rintro _ hx
    obtain ⟨w, hw, rfl⟩ := hsub hx
    exact e.map_target (hball (hlt hw))
  have himg : e.symm '' (A ∪ e '' (α ∪ β)) = e.symm '' A ∪ (α ∪ β) := by
    rw [image_union]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [e.left_inv (hsrc hx)]
    · intro hy
      exact ⟨e y, mem_image_of_mem e hy, e.left_inv (hsrc hy)⟩
  refine ⟨hm, dK, dL, hdd, hn, Or.inr ⟨e, hme, hm0, hball, hM, him, hK, hL,
    ⟨A ∪ e '' (α ∪ β), hAc.union ((hα.isCompact.union hβ.isCompact).image_of_continuousOn
      (e.continuousOn.mono hsrc)), union_subset hA ?_, ?_⟩, arc',
    fun v hv => ⟨z v, hzv v hv, harc' v hv⟩, hdisj', hL''⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsub hx
    rwa [e.right_inv (hball (hlt hw))]
  · rw [himg]
    exact diff_union_diff_eq hLA

end MarkedSurface
