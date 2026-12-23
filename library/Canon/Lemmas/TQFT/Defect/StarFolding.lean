/-
The word read around a line.
-/
import Canon.Lemmas.TQFT.Defect.StarTransitions
import Canon.Lemmas.TQFT.Defect.FoldingWord

/-!
# The word read around a line

* `FoldsAt`: the word that some star chart at a point reads.
* `FoldsAt.unique`, `existsUnique_isFolding`: it depends on the line alone.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped Real

noncomputable section

universe u

namespace OrientedStratified.Stratification

open Book

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}
  {e e' : OpenPartialHomeomorph X (SignedModel (halfSpace 3))} {x : X} {p p' : ℕ}
  {ε : Fin p → ℤˣ} {ε' : Fin p' → ℤˣ} {η η' : ℤˣ} {s : Set X}
  {w w' : Set X ⊕ Cycle (Set X × ℤˣ)}

/-- `w` is read in some star chart at `x`. -/
def FoldsAt (S : Stratification halfSpace 3 X) (x : X) (w : Set X ⊕ Cycle (Set X × ℤˣ)) : Prop :=
  ∃ (p : ℕ) (ε : Fin p → ℤˣ) (η : ℤˣ), ∃ e, S.IsStarChart ε η x e ∧
    ((p = 0 ∧ ∃ β ∈ S.strataOfDim 3, w = .inl β ∧ ∀ᶠ y in 𝓝 x, y ∈ S.stratum 3 → y ∈ β) ∨
      (p ≠ 0 ∧ ∃ T : Fin p → Set X, (∀ α, T α ∈ S.strataOfDim 2) ∧ w = .inr (loopWord ε η T) ∧
        ∀ᶠ y in 𝓝 x, ∀ α, OnPage α (coords e y) → y ∈ T α))

theorem FoldsAt.eventually_foldsAt (h : S.FoldsAt x w) :
    ∀ᶠ y in 𝓝 x, y ∈ S.stratum 1 → S.FoldsAt y w := by
  obtain ⟨p, ε, η, e, he, ⟨hp, β, hβ, hw, hev⟩ | ⟨hp, T, hT, hw, hev⟩⟩ := h <;>
    filter_upwards [e.open_source.mem_nhds he.mem_source, hev.eventually_nhds] with y hy hy' hy1
  · exact ⟨p, ε, η, e, he.move hy hy1, .inl ⟨hp, β, hβ, hw, hy'⟩⟩
  · exact ⟨p, ε, η, e, he.move hy hy1, .inr ⟨hp, T, hT, hw, hy'⟩⟩

theorem IsStarChart.exists_foldsAt (h : S.IsStarChart ε η x e) : ∃ w, S.FoldsAt x w := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · obtain ⟨A, hA, hAm, hev⟩ :=
      h.positive.exists_piece h.mem_axis univ_mem 0 (isPreconnected_univ (α := ℝ))
    have hA3 : A ⊆ S.stratum 3 := fun a ha => by
      obtain ⟨-, hae, r, hr, t, -, heq⟩ := hAm a ha
      refine (h.bulk_iff_page hae).2 ⟨fun h0 => ?_, fun h0 => absurd h0 (by omega)⟩
      have := congrArg (fun v => ‖rot 0 v‖) heq
      rw [show rot 0 (coords e a) = 0 from rot_eq_zero h0, norm_rot_polar 0 hr.le, norm_zero] at this
      linarith
    obtain ⟨y₀, ⟨-, -, hy₀ax⟩, hy₀⟩ := ((h.positive.frequently_polar h.mem_axis 0
      (P := fun v => ¬(v 0 = 0 ∧ v 1 = 0)) fun r hr z _ h0 => by
        simp [polar] at h0; linarith).and_eventually hev).exists
    have hmem : ∀ {y}, (∀ r > 0, ∀ t ∈ (univ : Set ℝ),
        coords e y = polar r (0 + t) (coords e y 2) → y ∈ A) →
        ¬(coords e y 0 = 0 ∧ coords e y 1 = 0) → y ∈ A := fun {y} hy h0 => by
      refine hy _ (norm_pos_iff.2 fun h1 => h0 ?_) _ trivial (Book.eq_polar 0 (coords e y))
      exact ⟨by simpa [rot] using congrArg Complex.re h1,
        by simpa [rot] using congrArg Complex.im h1⟩
    refine ⟨_, p, ε, η, e, h, .inl ⟨hp, _, mem_strataOfDim (hA3 (hmem hy₀ hy₀ax)), rfl, ?_⟩⟩
    filter_upwards [hev, e.open_source.mem_nhds h.mem_source] with y hy hys hy3
    exact hA.subset_connectedComponentIn (hmem hy₀ hy₀ax) hA3
      (hmem hy ((h.bulk_iff_page hys).1 hy3).1)
  · have key : ∀ α : Fin p, ∃ T ∈ S.strataOfDim 2,
        ∀ᶠ y in 𝓝 x, OnPage α (coords e y) → y ∈ T := by
      intro α
      obtain ⟨A, hA, hAm, hev⟩ := h.positive.exists_piece h.mem_axis univ_mem
        (pageAt p (α : ℤ)) (isPreconnected_singleton (x := (0 : ℝ)))
      have hA2 : A ⊆ S.stratum 2 := fun a ha => by
        obtain ⟨-, hae, r, hr, t, rfl, heq⟩ := hAm a ha
        refine (h.sheet_iff_page hae).2 ⟨hp, α, ?_⟩
        rw [heq, add_zero]
        exact onPageAt_polar hp _ hr _
      obtain ⟨y₀, ⟨-, -, hy₀⟩, hy₀'⟩ := ((h.frequently_page hp α).and_eventually hev).exists
      have hmem : ∀ {y}, (∀ r > 0, ∀ t ∈ ({0} : Set ℝ),
          coords e y = polar r (pageAt p (α : ℤ) + t) (coords e y 2) → y ∈ A) →
          OnPageAt p (α : ℤ) (coords e y) → y ∈ A := fun hy hm =>
        hy _ hm.re_pos 0 rfl (by rw [add_zero]; exact hm.eq_polar)
      refine ⟨_, mem_strataOfDim (hA2 (hmem hy₀' hy₀)), ?_⟩
      filter_upwards [hev] with y hy hym
      exact hA.subset_connectedComponentIn (hmem hy₀' hy₀) hA2 (hmem hy ((onPage_iff α _).1 hym))
    choose T hT hTev using key
    exact ⟨_, p, ε, η, e, h, .inr ⟨hp.ne', T, hT, rfl, eventually_all.2 hTev⟩⟩

theorem FoldsAt.unique_interior (h : S.FoldsAt x w) (h' : S.FoldsAt x w')
    (hint : ∀ e, S.IsPositiveChart x e → 0 < coords e x 2) : w = w' := by
  obtain ⟨p, ε, η, e, he, hw⟩ := h
  obtain ⟨p', ε', η', e', he', hw'⟩ := h'
  obtain rfl := he.card_eq he'
  rcases hw with ⟨hp, β, hβ, rfl, hev⟩ | ⟨hp, T, hT, rfl, hev⟩ <;>
    rcases hw' with ⟨hp', β', hβ', rfl, hev'⟩ | ⟨hp', T', hT', rfl, hev'⟩
  · obtain ⟨y, ⟨hys, -, hy⟩, h1, h2⟩ := ((he.positive.frequently_polar he.mem_axis 0
      (P := fun v => ¬(v 0 = 0 ∧ v 1 = 0)) fun r hr z _ h0 => by
        simp [polar] at h0; linarith).and_eventually (hev.and hev')).exists
    have hy3 : y ∈ S.stratum 3 :=
      (he.bulk_iff_page hys).2 ⟨hy, fun h0 => absurd h0 (by omega)⟩
    rw [eq_of_mem_strataOfDim hβ hβ' (h1 hy3) (h2 hy3)]
  · exact absurd hp hp'
  · exact absurd hp' hp
  · have hp0 : 0 < p := Nat.pos_of_ne_zero hp
    obtain ⟨-, f, hf⟩ := he.exists_pageMap he' hp0
    have hpos := hint e he.positive
    refine congrArg Sum.inr (loopWord_eq hp0 (f 0) fun m => ?_).symm
    have hidx : index hp0 (f 0 + (η * η' : ℤˣ) * m) = index hp0 (f m) := by
      refine index_congr hp0 ?_
      have := dvd_neg.2 (he.order_eq he' hpos hp0 hp0 hf m)
      rwa [show -(f m - f 0 - (η * η' : ℤˣ) * m) = f 0 + (η * η' : ℤˣ) * m - f m by ring] at this
    rw [hidx]
    refine ⟨?_, he.sign_eq he' hpos hp0 hp0 (hf m)⟩
    obtain ⟨y, ⟨-, -, hy⟩, hy', h1, h2⟩ :=
      ((he.frequently_page hp0 m).and_eventually ((hf m).and (hev.and hev'))).exists
    exact eq_of_mem_strataOfDim (hT' _) (hT _) (h2 _ ((hy' hy).onPage hp0)) (h1 _ (hy.onPage hp0))

/-- The word read at a point is unique. -/
theorem FoldsAt.unique (h : S.FoldsAt x w) (h' : S.FoldsAt x w') : w = w' := by
  obtain ⟨p, ε, η, e, he, -⟩ := id h
  obtain ⟨y, ⟨hy, hy1, hpos⟩, h1, h2⟩ :=
    (he.frequently_axis.and_eventually (h.eventually_foldsAt.and h'.eventually_foldsAt)).exists
  exact (h1 hy1).unique_interior (h2 hy1) fun e' he' =>
    (exists_transition (e := e) ⟨he.positive.1, hy, he.positive.2.2⟩ he' hpos).1

/-- The folding of a line exists and is unique. -/
theorem existsUnique_isFolding (hS : S.IsAdmissible) (hs : s ∈ S.strataOfDim 1) :
    ∃! w, S.IsFolding s w := by
  obtain ⟨x₀, hx₀, hseq⟩ := id hs
  obtain ⟨w, ⟨x, hx, hw⟩, huniq⟩ := existsUnique_of_local
    (isPreconnected_of_mem_strataOfDim hs) ⟨x₀, hseq ▸ mem_connectedComponentIn hx₀⟩ S.FoldsAt
    (fun x hx => by
      obtain ⟨p, ε, η, e, he⟩ :=
        hS.exists_starChart x (subset_stratum_of_mem_strataOfDim hs hx)
      exact he.exists_foldsAt)
    (fun _ _ _ _ ha hb => ha.unique hb)
    (fun _ _ _ ha => ha.eventually_foldsAt.mono fun y hy hys =>
      hy (subset_stratum_of_mem_strataOfDim hs hys))
  exact ⟨w, ⟨hs, x, hx, hw⟩, fun w' ⟨_, y, hy, hw'⟩ => huniq w' ⟨y, hy, hw'⟩⟩

/-- Every star chart at every point of the line reads the folding. -/
theorem IsFolding.foldsAt (h : S.IsFolding s w) (hS : S.IsAdmissible) (hx : x ∈ s) :
    S.FoldsAt x w := by
  obtain ⟨p, ε, η, e, he⟩ := hS.exists_starChart x (subset_stratum_of_mem_strataOfDim h.1 hx)
  obtain ⟨w', hw'⟩ := he.exists_foldsAt
  rwa [(existsUnique_isFolding hS h.1).unique (y₁ := w) (y₂ := w') h ⟨h.1, x, hx, hw'⟩]

end OrientedStratified.Stratification
