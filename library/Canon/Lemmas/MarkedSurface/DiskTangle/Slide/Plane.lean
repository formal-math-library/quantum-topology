/-
Sliding an arc across a lens in the closed unit disc.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Crosscut
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Collar
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.ThreeCells
import Canon.Lemmas.Jordan.LadderPush

/-!
# Sliding an arc across a lens in the closed unit disc

Two arcs `α`, `β` from `a` to `b` in the closed unit disc, which touch the unit circle exactly in
`a` and `b`, bound a lens.  Let a closed set `K` meet the lens exactly in finitely many pairwise
disjoint strands from `α` to `β` (and possibly in `a`, `b`), crossing `α ∪ β` at their ends.
Then a homeomorphism of the closed unit disc that fixes the unit circle pointwise maps `K ∪ α`
onto `K ∪ β`.

The arc `α` cuts the unit disc, and `β` lies on one side of it.  On the other side `α` has an
outer collar that `K` meets only in hairs, one at the end of each strand, and so has `β` on its
far side (`MarkedSurface.exists_outer_collar`).  The two collars and the lens make up the thick
lens, the closed Jordan domain of the two outer arcs `α'`, `β'` (`Jordan.IsCut.inside_union_eq`),
which `K` meets exactly in the strands prolonged by their hairs.  These are crosscuts of the
thick lens from `α'` to `β'`, each met once by `α` and once by `β`, so a homeomorphism of the
thick lens that fixes its boundary pushes `α` onto `β` along them
(`Jordan.exists_homeomorph_cell_of_strands`); it is extended by the identity.

## Main results

* `Jordan.IsCut.subset_inside_or_of_inter_eq`: of two crosscuts with the same end points and no
  other common point, the second lies in one of the two cells of the first.
* `MarkedSurface.exists_homeomorph_slide`: the homeomorphism of the closed unit disc.
* `MarkedSurface.exists_homeomorph_slide_past`: the same, keeping `K` and pushing `α` beyond `β`.
-/

open Set Topology Metric

namespace Jordan

/-- Of two crosscuts of a Jordan curve with the same end points and no other common point, the
second lies in one of the two cells of the first. -/
theorem IsCut.subset_inside_or_of_inter_eq {J J₁ J₂ L L' : Set ℂ} {p q : ℂ}
    (h : IsCut J J₁ J₂ L p q) (hL' : IsArc L' p q) (hL'J : L' ⊆ inside J ∪ {p, q})
    (hLL' : L ∩ L' = {p, q}) :
    L' ⊆ inside (J₁ ∪ L) ∪ {p, q} ∨ L' ⊆ inside (J₂ ∪ L) ∪ {p, q} := by
  have hsub : L' \ {p, q} ⊆ inside (J₁ ∪ L) ∪ inside (J₂ ∪ L) := by
    rintro z ⟨hz, hzne⟩
    have hzJ : z ∈ inside J := (hL'J hz).resolve_right hzne
    rw [h.inside_eq] at hzJ
    rcases hzJ with hzJ | hzJ
    · exact hzJ
    · exact absurd (hLL' ▸ (⟨hzJ.1, hz⟩ : z ∈ L ∩ L')) hzne
  rcases hL'.isPreconnected_diff.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside hsub with h₁ | h₂
  · refine Or.inl fun z hz => ?_
    by_cases hz' : z ∈ ({p, q} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (h₁ ⟨hz, hz'⟩)
  · refine Or.inr fun z hz => ?_
    by_cases hz' : z ∈ ({p, q} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (h₂ ⟨hz, hz'⟩)

end Jordan

namespace MarkedSurface

/-- The slide of `α` onto `β` and the slide of `α` past `β`, from one thick lens. -/
private theorem exists_homeomorph_slide_aux {K α β : Set ℂ} {a b : ℂ} (hK : IsClosed K)
    (hKD : K ⊆ closedBall 0 1)
    (hα : Jordan.IsArc α a b) (hβ : Jordan.IsArc β a b) (hαβ : α ∩ β = {a, b})
    (hαD : α ⊆ closedBall 0 1) (hβD : β ⊆ closedBall 0 1)
    (hαS : α ∩ sphere 0 1 = {a, b}) (hβS : β ∩ sphere 0 1 = {a, b})
    {n : ℕ} (σ : Fin n → Set ℂ) (u v : Fin n → ℂ)
    (hσ : ∀ i, Jordan.IsArc (σ i) (u i) (v i)) (hσK : ∀ i, σ i ⊆ K)
    (hσJ : ∀ i, σ i ⊆ Jordan.inside (α ∪ β) ∪ {u i, v i})
    (hu : ∀ i, u i ∈ α \ {a, b}) (hv : ∀ i, v i ∈ β \ {a, b})
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hKB : K ∩ Jordan.cell (α ∪ β) ⊆ (⋃ i, σ i) ∪ {a, b})
    (hcu : ∀ i, CrossesAt K (α ∪ β) (u i)) (hcv : ∀ i, CrossesAt K (α ∪ β) (v i)) :
    (∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, G z = z) ∧
      G '' (K ∪ α) = K ∪ β) ∧
    ∃ (G : ℂ → ℂ) (S : Set ℂ), ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, G z = z) ∧ G '' K = K ∧
      IsPreconnected S ∧ Disjoint S α ∧ S ⊆ ball 0 1 ∧ β \ {a, b} ⊆ S ∧
      G '' α \ {a, b} ⊆ S \ Jordan.cell (α ∪ β) := by
  classical
  have haα : a ∈ α := hα.left_mem
  have hbα : b ∈ α := hα.right_mem
  have haβ : a ∈ β := hβ.left_mem
  have hbβ : b ∈ β := hβ.right_mem
  -- the unit circle is cut by `α`, and `β` lies on the side of `J₂`
  obtain ⟨J₁, J₂, hcut, hside⟩ : ∃ J₁ J₂ : Set ℂ, Jordan.IsCut (sphere 0 1) J₁ J₂ α a b ∧
      β ⊆ Jordan.inside (J₂ ∪ α) ∪ {a, b} := by
    obtain ⟨J₁, J₂, hcut⟩ := exists_isCut_sphere hα hαD hαS
    obtain ⟨J₁', J₂', hcutβ⟩ := exists_isCut_sphere hβ hβD hβS
    rcases hcut.subset_inside_or_of_inter_eq hβ hcutβ.subset hαβ with h1 | h1
    · exact ⟨J₂, J₁, hcut.symm, h1⟩
    · exact ⟨J₁, J₂, hcut, h1⟩
  have hαJ₁ : α ∩ J₁ = {a, b} := by
    refine Subset.antisymm (fun z hz => hαS ▸ ⟨hz.1, hcut.left_subset hz.2⟩) ?_
    rintro z (rfl | rfl)
    · exact ⟨haα, hcut.left.left_mem⟩
    · exact ⟨hbα, hcut.left.right_mem⟩
  have hβJ₂ : β ∩ J₂ = {a, b} := by
    refine Subset.antisymm (fun z hz => hβS ▸ ⟨hz.1, hcut.right_subset hz.2⟩) ?_
    rintro z (rfl | rfl)
    · exact ⟨haβ, hcut.right.left_mem⟩
    · exact ⟨hbβ, hcut.right.right_mem⟩
  -- the strands at `α` and at `β`
  have hσα : ∀ i, ∀ z ∈ σ i, z ∈ α → z = u i := by
    intro i z hz hzα
    rcases hσJ i hz with h1 | h1 | h1
    · exact absurd (Or.inl hzα) h1.1
    · exact h1
    · have h2 : z ∈ ({a, b} : Set ℂ) := hαβ ▸ (⟨hzα, h1 ▸ (hv i).1⟩ : z ∈ α ∩ β)
      exact absurd (h1 ▸ h2) (hv i).2
  have hσβ : ∀ i, ∀ z ∈ σ i, z ∈ β → z = v i := by
    intro i z hz hzβ
    rcases hσJ i hz with h1 | h1 | h1
    · exact absurd (Or.inr hzβ) h1.1
    · have h2 : z ∈ ({a, b} : Set ℂ) := hαβ ▸ (⟨h1 ▸ (hu i).1, hzβ⟩ : z ∈ α ∩ β)
      exact absurd (h1 ▸ h2) (hu i).2
    · exact h1
  have hKα : ∀ x ∈ K ∩ α, x ≠ a → x ≠ b → ∃ i, x = u i := by
    intro x hx hxa hxb
    rcases hKB ⟨hx.1, Or.inr (Or.inl hx.2)⟩ with h1 | h1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact ⟨i, hσα i x hi hx.2⟩
    · rcases h1 with h1 | h1
      · exact absurd h1 hxa
      · exact absurd h1 hxb
  have hKβ : ∀ x ∈ K ∩ β, x ≠ a → x ≠ b → ∃ i, x = v i := by
    intro x hx hxa hxb
    rcases hKB ⟨hx.1, Or.inr (Or.inr hx.2)⟩ with h1 | h1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact ⟨i, hσβ i x hi hx.2⟩
    · rcases h1 with h1 | h1
      · exact absurd h1 hxa
      · exact absurd h1 hxb
  have hfinα : (K ∩ α).Finite := by
    refine ((finite_range u).union (toFinite {a, b})).subset fun x hx => ?_
    by_cases hxab : x ∈ ({a, b} : Set ℂ)
    · exact Or.inr hxab
    · obtain ⟨i, rfl⟩ := hKα x hx (fun h1 => hxab (Or.inl h1)) fun h1 => hxab (Or.inr h1)
      exact Or.inl (mem_range_self i)
  have hfinβ : (K ∩ β).Finite := by
    refine ((finite_range v).union (toFinite {a, b})).subset fun x hx => ?_
    by_cases hxab : x ∈ ({a, b} : Set ℂ)
    · exact Or.inr hxab
    · obtain ⟨i, rfl⟩ := hKβ x hx (fun h1 => hxab (Or.inl h1)) fun h1 => hxab (Or.inr h1)
      exact Or.inl (mem_range_self i)
  have huβ : ∀ i, u i ∉ β := fun i h1 =>
    (hu i).2 (hαβ ▸ (⟨(hu i).1, h1⟩ : u i ∈ α ∩ β))
  have hvα : ∀ i, v i ∉ α := fun i h1 =>
    (hv i).2 (hαβ ▸ (⟨h1, (hv i).1⟩ : v i ∈ α ∩ β))
  have hcrossα : ∀ x ∈ K ∩ α, x ≠ a → x ≠ b → CrossesAt K α x := by
    intro x hx hxa hxb
    obtain ⟨i, rfl⟩ := hKα x hx hxa hxb
    refine (hcu i).of_inter_eq hβ.isClosed.isOpen_compl (huβ i) rfl ?_
    rw [union_inter_distrib_right, inter_compl_self, union_empty]
  have hcrossβ : ∀ x ∈ K ∩ β, x ≠ a → x ≠ b → CrossesAt K β x := by
    intro x hx hxa hxb
    obtain ⟨i, rfl⟩ := hKβ x hx hxa hxb
    refine (hcv i).of_inter_eq hα.isClosed.isOpen_compl (hvα i) rfl ?_
    rw [union_inter_distrib_right, inter_compl_self, empty_union]
  -- the two outer collars
  obtain ⟨α', τ, e, hα', hα'in, hτ, hτdisj, hKα'⟩ :=
    exists_outer_collar hK hα hcut.left hαJ₁ hfinα hcrossα
  obtain ⟨β', τ', e', hβ', hβ'in, hτ', hτ'disj, hKβ'⟩ :=
    exists_outer_collar hK hβ hcut.right hβJ₂ hfinβ hcrossβ
  -- the three cells
  obtain ⟨hα'β', hins, hinsJ, hc12, hc23, hc13⟩ :=
    hcut.inside_union_eq hβ (union_comm J₂ α ▸ hside) hα' hα'in hβ' hβ'in
  have hz12 : ∀ z, z ∈ Jordan.cell (α ∪ α') → z ∈ Jordan.cell (α ∪ β) → z ∈ α :=
    fun z h1 h2 => hc12 ▸ (⟨h1, h2⟩ : z ∈ Jordan.cell (α ∪ α') ∩ Jordan.cell (α ∪ β))
  have hz23 : ∀ z, z ∈ Jordan.cell (α ∪ β) → z ∈ Jordan.cell (β ∪ β') → z ∈ β :=
    fun z h1 h2 => hc23 ▸ (⟨h1, h2⟩ : z ∈ Jordan.cell (α ∪ β) ∩ Jordan.cell (β ∪ β'))
  have hz13 : ∀ z, z ∈ Jordan.cell (α ∪ α') → z ∈ Jordan.cell (β ∪ β') →
      z ∈ ({a, b} : Set ℂ) :=
    fun z h1 h2 => hc13 ▸ (⟨h1, h2⟩ : z ∈ Jordan.cell (α ∪ α') ∩ Jordan.cell (β ∪ β'))
  have huK : ∀ i, u i ∈ K ∩ α := fun i => ⟨hσK i (hσ i).left_mem, (hu i).1⟩
  have hvK : ∀ i, v i ∈ K ∩ β := fun i => ⟨hσK i (hσ i).right_mem, (hv i).1⟩
  have hua : ∀ i, u i ≠ a := fun i h1 => (hu i).2 (Or.inl h1)
  have hub : ∀ i, u i ≠ b := fun i h1 => (hu i).2 (Or.inr h1)
  have hva : ∀ i, v i ≠ a := fun i h1 => (hv i).2 (Or.inl h1)
  have hvb : ∀ i, v i ≠ b := fun i h1 => (hv i).2 (Or.inr h1)
  have hT_ := fun i => hτ (u i) (huK i) (hua i) (hub i)
  have hT' := fun i => hτ' (v i) (hvK i) (hva i) (hvb i)
  have hαα' : ∀ z ∈ α, z ∈ α' → z ∈ ({a, b} : Set ℂ) := by
    intro z hz hz'
    rcases hα'in hz' with h1 | h1
    · exact absurd (Or.inl hz) h1.1
    · exact h1
  have hββ' : ∀ z ∈ β, z ∈ β' → z ∈ ({a, b} : Set ℂ) := by
    intro z hz hz'
    rcases hβ'in hz' with h1 | h1
    · exact absurd (Or.inl hz) h1.1
    · exact h1
  -- the hairs at `α` and at `β`
  have hTα : ∀ i, ∀ z ∈ τ (u i), z ∈ α → z = u i := by
    intro i z hz hzα
    rcases (hT_ i).2.2.2 hz with h1 | h1 | h1
    · exact absurd (Or.inl hzα) h1.1
    · exact h1
    · exact absurd (hαα' z hzα (h1 ▸ (hT_ i).2.1.1)) (h1 ▸ (hT_ i).2.1.2)
  have hT'β : ∀ i, ∀ z ∈ τ' (v i), z ∈ β → z = v i := by
    intro i z hz hzβ
    rcases (hT' i).2.2.2 hz with h1 | h1 | h1
    · exact absurd (Or.inl hzβ) h1.1
    · exact h1
    · exact absurd (hββ' z hzβ (h1 ▸ (hT' i).2.1.1)) (h1 ▸ (hT' i).2.1.2)
  have hTab : ∀ i, ∀ z ∈ τ (u i), z ∉ ({a, b} : Set ℂ) := by
    intro i z hz hzab
    have hzα : z ∈ α := by
      rcases hzab with rfl | rfl
      · exact haα
      · exact hbα
    exact (hu i).2 (hTα i z hz hzα ▸ hzab)
  have hT'ab : ∀ i, ∀ z ∈ τ' (v i), z ∉ ({a, b} : Set ℂ) := by
    intro i z hz hzab
    have hzβ : z ∈ β := by
      rcases hzab with rfl | rfl
      · exact haβ
      · exact hbβ
    exact (hv i).2 (hT'β i z hz hzβ ▸ hzab)
  -- the three zones
  have hTZ : ∀ i, τ (u i) ⊆ Jordan.cell (α ∪ α') := by
    intro i z hz
    rcases (hT_ i).2.2.2 hz with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h1 ▸ (hu i).1))
    · exact Or.inr (Or.inr (h1 ▸ (hT_ i).2.1.1))
  have hσZ : ∀ i, σ i ⊆ Jordan.cell (α ∪ β) := by
    intro i z hz
    rcases hσJ i hz with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h1 ▸ (hu i).1))
    · exact Or.inr (Or.inr (h1 ▸ (hv i).1))
  have hT'Z : ∀ i, τ' (v i) ⊆ Jordan.cell (β ∪ β') := by
    intro i z hz
    rcases (hT' i).2.2.2 hz with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h1 ▸ (hv i).1))
    · exact Or.inr (Or.inr (h1 ▸ (hT' i).2.1.1))
  have hαZ₁ : α ⊆ Jordan.cell (α ∪ α') := fun z hz => Or.inr (Or.inl hz)
  have hαZ₂ : α ⊆ Jordan.cell (α ∪ β) := fun z hz => Or.inr (Or.inl hz)
  have hβZ₂ : β ⊆ Jordan.cell (α ∪ β) := fun z hz => Or.inr (Or.inr hz)
  have hβZ₃ : β ⊆ Jordan.cell (β ∪ β') := fun z hz => Or.inr (Or.inl hz)
  have huinj : ∀ i j, u i = u j → i = j := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hdisj i j hne) (hσ i).left_mem (hij ▸ (hσ j).left_mem)
  have hvinj : ∀ i j, v i = v j → i = j := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hdisj i j hne) (hσ i).right_mem (hij ▸ (hσ j).right_mem)
  -- how the pieces of the prolonged strands meet
  have hTσ : ∀ i j, ∀ z ∈ τ (u i), z ∈ σ j → z = u i ∧ i = j := by
    intro i j z hz hz'
    have hzα : z ∈ α := hz12 z (hTZ i hz) (hσZ j hz')
    have h1 := hTα i z hz hzα
    exact ⟨h1, huinj i j (h1 ▸ hσα j z hz' hzα)⟩
  have hσT' : ∀ i j, ∀ z ∈ σ i, z ∈ τ' (v j) → z = v i ∧ i = j := by
    intro i j z hz hz'
    have hzβ : z ∈ β := hz23 z (hσZ i hz) (hT'Z j hz')
    have h1 := hσβ i z hz hzβ
    exact ⟨h1, hvinj i j (h1 ▸ hT'β j z hz' hzβ)⟩
  have hTT' : ∀ i j, ∀ z ∈ τ (u i), z ∉ τ' (v j) := by
    intro i j z hz hz'
    exact hTab i z hz (hz13 z (hTZ i hz) (hT'Z j hz'))
  have hTT : ∀ i j, i ≠ j → Disjoint (τ (u i)) (τ (u j)) := fun i j hij =>
    hτdisj (u i) (huK i) (u j) (huK j) (hua i) (hub i) (hua j) (hub j) fun h1 =>
      hij (huinj i j h1)
  have hT'T' : ∀ i j, i ≠ j → Disjoint (τ' (v i)) (τ' (v j)) := fun i j hij =>
    hτ'disj (v i) (hvK i) (v j) (hvK j) (hva i) (hvb i) (hva j) (hvb j) fun h1 =>
      hij (hvinj i j h1)
  -- the prolonged strands are crosscuts of the thick lens
  have harc : ∀ i, Jordan.IsArc (τ (u i) ∪ σ i ∪ τ' (v i)) (e (u i)) (e' (v i)) := by
    intro i
    have h1 : Jordan.IsArc (τ (u i) ∪ σ i) (e (u i)) (v i) := by
      refine (hT_ i).1.symm.union (hσ i) (Subset.antisymm ?_ ?_)
      · rintro z ⟨hz, hz'⟩
        exact (hTσ i i z hz hz').1
      · rintro z rfl
        exact ⟨(hT_ i).1.left_mem, (hσ i).left_mem⟩
    refine h1.union (hT' i).1 (Subset.antisymm ?_ ?_)
    · rintro z ⟨hz | hz, hz'⟩
      · exact absurd hz' (hTT' i i z hz)
      · exact (hσT' i i z hz hz').1
    · rintro z rfl
      exact ⟨Or.inr (hσ i).right_mem, (hT' i).1.left_mem⟩
  have hαin : α ⊆ Jordan.inside (α' ∪ β') ∪ {a, b} := by
    intro z hz
    by_cases hzab : z ∈ ({a, b} : Set ℂ)
    · exact Or.inr hzab
    · refine Or.inl ?_
      rw [hins]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hz, hzab⟩)))
  have hβin : β ⊆ Jordan.inside (α' ∪ β') ∪ {a, b} := by
    intro z hz
    by_cases hzab : z ∈ ({a, b} : Set ℂ)
    · exact Or.inr hzab
    · refine Or.inl ?_
      rw [hins]
      exact Or.inl (Or.inr ⟨hz, hzab⟩)
  have harcin : ∀ i, τ (u i) ∪ σ i ∪ τ' (v i) ⊆
      Jordan.inside (α' ∪ β') ∪ {e (u i), e' (v i)} := by
    have hui : ∀ i, u i ∈ Jordan.inside (α' ∪ β') := fun i =>
      (hαin (hu i).1).resolve_right (hu i).2
    have hvi : ∀ i, v i ∈ Jordan.inside (α' ∪ β') := fun i =>
      (hβin (hv i).1).resolve_right (hv i).2
    rintro i z ((hz | hz) | hz)
    · rcases (hT_ i).2.2.2 hz with h1 | h1 | h1
      · refine Or.inl ?_
        rw [hins]
        exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
      · exact Or.inl (h1 ▸ hui i)
      · exact Or.inr (Or.inl h1)
    · rcases hσJ i hz with h1 | h1 | h1
      · refine Or.inl ?_
        rw [hins]
        exact Or.inl (Or.inl (Or.inr h1))
      · exact Or.inl (h1 ▸ hui i)
      · exact Or.inl (h1 ▸ hvi i)
    · rcases (hT' i).2.2.2 hz with h1 | h1 | h1
      · refine Or.inl ?_
        rw [hins]
        exact Or.inr h1
      · exact Or.inl (h1 ▸ hvi i)
      · exact Or.inr (Or.inr h1)
  have harcdisj : ∀ i j, i ≠ j →
      Disjoint (τ (u i) ∪ σ i ∪ τ' (v i)) (τ (u j) ∪ σ j ∪ τ' (v j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro z ((hz | hz) | hz) ((hz' | hz') | hz')
    · exact Set.disjoint_left.1 (hTT i j hij) hz hz'
    · exact hij (hTσ i j z hz hz').2
    · exact hTT' i j z hz hz'
    · exact hij (hTσ j i z hz' hz).2.symm
    · exact Set.disjoint_left.1 (hdisj i j hij) hz hz'
    · exact hij (hσT' i j z hz hz').2
    · exact hTT' j i z hz' hz
    · exact hij (hσT' j i z hz' hz).2.symm
    · exact Set.disjoint_left.1 (hT'T' i j hij) hz hz'
  have harcα : ∀ i, ∃ x, (τ (u i) ∪ σ i ∪ τ' (v i)) ∩ α = {x} := by
    intro i
    refine ⟨u i, Subset.antisymm ?_ ?_⟩
    · rintro z ⟨(hz | hz) | hz, hzα⟩
      · exact hTα i z hz hzα
      · exact hσα i z hz hzα
      · exact absurd (hz13 z (hαZ₁ hzα) (hT'Z i hz)) (hT'ab i z hz)
    · rintro z rfl
      exact ⟨Or.inl (Or.inr (hσ i).left_mem), (hu i).1⟩
  have harcβ : ∀ i, ∃ x, (τ (u i) ∪ σ i ∪ τ' (v i)) ∩ β = {x} := by
    intro i
    refine ⟨v i, Subset.antisymm ?_ ?_⟩
    · rintro z ⟨(hz | hz) | hz, hzβ⟩
      · exact absurd (hz13 z (hTZ i hz) (hβZ₃ hzβ)) (hTab i z hz)
      · exact hσβ i z hz hzβ
      · exact hT'β i z hz hzβ
    · rintro z rfl
      exact ⟨Or.inl (Or.inr (hσ i).right_mem), (hv i).1⟩
  -- the thick lens in the closed unit disc
  have hJ' : Jordan.IsJordanCurve (α' ∪ β') := hα'.isJordanCurve_union hβ'.symm hα'β'
  have hinsball : Jordan.inside (α' ∪ β') ⊆ ball 0 1 := by
    rw [← Jordan.inside_sphere one_pos]
    exact hinsJ
  have hQD : Jordan.cell (α' ∪ β') ⊆ closedBall 0 1 := by
    rw [hJ'.cell_eq_closure]
    exact (closure_mono hinsball).trans closure_ball_subset_closedBall
  have hcurve : ∀ z ∈ Jordan.cell (α' ∪ β'), z ∉ Jordan.inside (α' ∪ β') → z ∈ α' ∪ β' :=
    fun z hz hz' => hz.resolve_left hz'
  have habQ : ∀ z ∈ ({a, b} : Set ℂ), z ∈ α' ∪ β' := by
    rintro z (rfl | rfl)
    · exact Or.inl hα'.left_mem
    · exact Or.inl hα'.right_mem
  have hαQ : α ⊆ Jordan.cell (α' ∪ β') := fun z hz =>
    (hαin hz).elim (fun h1 => Or.inl h1) fun h1 => Or.inr (habQ z h1)
  have hβQ : β ⊆ Jordan.cell (α' ∪ β') := fun z hz =>
    (hβin hz).elim (fun h1 => Or.inl h1) fun h1 => Or.inr (habQ z h1)
  have harcQ : ∀ i, τ (u i) ∪ σ i ∪ τ' (v i) ⊆ Jordan.cell (α' ∪ β') := by
    intro i z hz
    rcases harcin i hz with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (h1 ▸ (hT_ i).2.1.1))
    · exact Or.inr (Or.inr (h1 ▸ (hT' i).2.1.1))
  have harcK : ∀ i, τ (u i) ∪ σ i ∪ τ' (v i) ⊆ K := fun i =>
    union_subset (union_subset (hT_ i).2.2.1 (hσK i)) (hT' i).2.2.1
  -- all of `K` in the thick lens lies on the prolonged strands
  have hKQ : K ∩ Jordan.cell (α' ∪ β') ⊆ (⋃ i, (τ (u i) ∪ σ i ∪ τ' (v i))) ∪ {a, b} := by
    have h₁ : K ∩ Jordan.cell (α ∪ α') ⊆ (⋃ i, (τ (u i) ∪ σ i ∪ τ' (v i))) ∪ {a, b} := by
      intro z hz
      rcases hKα' hz with h1 | h1
      · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 h1
        obtain ⟨i, rfl⟩ := hKα x hx.1 (fun h2 => hx.2 (Or.inl h2)) fun h2 => hx.2 (Or.inr h2)
        exact Or.inl (mem_iUnion.2 ⟨i, Or.inl (Or.inl hzx)⟩)
      · exact Or.inr h1
    have h₂ : K ∩ Jordan.cell (α ∪ β) ⊆ (⋃ i, (τ (u i) ∪ σ i ∪ τ' (v i))) ∪ {a, b} := by
      intro z hz
      rcases hKB hz with h1 | h1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        exact Or.inl (mem_iUnion.2 ⟨i, Or.inl (Or.inr hi)⟩)
      · exact Or.inr h1
    have h₃ : K ∩ Jordan.cell (β ∪ β') ⊆ (⋃ i, (τ (u i) ∪ σ i ∪ τ' (v i))) ∪ {a, b} := by
      intro z hz
      rcases hKβ' hz with h1 | h1
      · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 h1
        obtain ⟨i, rfl⟩ := hKβ x hx.1 (fun h2 => hx.2 (Or.inl h2)) fun h2 => hx.2 (Or.inr h2)
        exact Or.inl (mem_iUnion.2 ⟨i, Or.inr hzx⟩)
      · exact Or.inr h1
    rintro z ⟨hzK, hz | hz | hz⟩
    · rw [hins] at hz
      rcases hz with (((hz | hz) | hz) | hz) | hz
      · exact h₁ ⟨hzK, Or.inl hz⟩
      · exact h₂ ⟨hzK, hαZ₂ hz.1⟩
      · exact h₂ ⟨hzK, Or.inl hz⟩
      · exact h₂ ⟨hzK, hβZ₂ hz.1⟩
      · exact h₃ ⟨hzK, Or.inl hz⟩
    · exact h₁ ⟨hzK, Or.inr (Or.inr hz)⟩
    · exact h₃ ⟨hzK, Or.inr (Or.inr hz)⟩
  -- the push of `α` onto a crosscut of the thick lens that meets each strand once
  have push : ∀ T, Jordan.IsArc T a b → T ⊆ Jordan.inside (α' ∪ β') ∪ {a, b} →
      (∀ i, ∃ x, (τ (u i) ∪ σ i ∪ τ' (v i)) ∩ T = {x}) →
      ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
        G '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, G z = z) ∧
        G '' K = K ∧ G '' α = T := by
    intro T hT hTin hTσ
    obtain ⟨H, hHc, hHi, hHim, hHfix, hHα, hHσ⟩ :=
      Jordan.exists_homeomorph_cell_of_strands hα' hβ' hα'β' hα hαin hT hTin
        (fun i => τ (u i) ∪ σ i ∪ τ' (v i)) (fun i => e (u i)) (fun i => e' (v i)) harc harcin
        (fun i => (hT_ i).2.1) (fun i => (hT' i).2.1) harcdisj harcα hTσ
    -- the push, extended by the identity of the closed unit disc
    have hA₂c : IsClosed (closedBall (0 : ℂ) 1 \ Jordan.inside (α' ∪ β')) :=
      isClosed_closedBall.sdiff hJ'.isOpen_inside
    have heq : EqOn H id
        (Jordan.cell (α' ∪ β') ∩ (closedBall (0 : ℂ) 1 \ Jordan.inside (α' ∪ β'))) :=
      fun z hz => hHfix z (hcurve z hz.1 hz.2.2)
    have hsep : H '' Jordan.cell (α' ∪ β') ∩
        id '' (closedBall (0 : ℂ) 1 \ Jordan.inside (α' ∪ β')) ⊆
        H '' (Jordan.cell (α' ∪ β') ∩ (closedBall (0 : ℂ) 1 \ Jordan.inside (α' ∪ β'))) := by
      rw [hHim, image_id]
      intro z hz
      exact ⟨z, hz, hHfix z (hcurve z hz.1 hz.2.2)⟩
    obtain ⟨G, hGc, hGi, hGQ, hGA⟩ := Jordan.exists_glue_of_isClosed hJ'.isCompact_cell.isClosed
      hA₂c hHc continuousOn_id hHi (injOn_id _) heq hsep
    have hunion : Jordan.cell (α' ∪ β') ∪ (closedBall (0 : ℂ) 1 \ Jordan.inside (α' ∪ β')) =
        closedBall 0 1 := by
      ext z
      constructor
      · rintro (hz | hz)
        · exact hQD hz
        · exact hz.1
      · intro hz
        by_cases hz' : z ∈ Jordan.inside (α' ∪ β')
        · exact Or.inl (Or.inl hz')
        · exact Or.inr ⟨hz, hz'⟩
    rw [hunion] at hGc hGi
    refine ⟨G, hGc, hGi, ?_, ?_, ?_, ?_⟩
    · rw [← hunion, image_union, hGQ.image_eq, hGA.image_eq, hHim, image_id]
    · intro z hz
      refine hGA ⟨sphere_subset_closedBall hz, fun h1 => ?_⟩
      exact (mem_ball_zero_iff.1 (hinsball h1)).ne (mem_sphere_zero_iff_norm.1 hz)
    · ext w
      constructor
      · rintro ⟨z, hzK, rfl⟩
        by_cases hzQ : z ∈ Jordan.cell (α' ∪ β')
        · rw [hGQ hzQ]
          rcases hKQ ⟨hzK, hzQ⟩ with h1 | h1
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
            exact harcK i (hHσ i ▸ mem_image_of_mem H hi)
          · rwa [hHfix z (habQ z h1)]
        · rwa [hGA ⟨hKD hzK, fun h1 => hzQ (Or.inl h1)⟩]
      · intro hwK
        by_cases hwQ : w ∈ Jordan.cell (α' ∪ β')
        · rcases hKQ ⟨hwK, hwQ⟩ with h1 | h1
          · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
            rw [← hHσ i] at hi
            obtain ⟨z, hz, rfl⟩ := hi
            exact ⟨z, harcK i hz, hGQ (harcQ i hz)⟩
          · exact ⟨w, hwK, (hGQ hwQ).trans (hHfix w (habQ w h1))⟩
        · exact ⟨w, hwK, hGA ⟨hKD hwK, fun h1 => hwQ (Or.inl h1)⟩⟩
    · rw [(hGQ.mono hαQ).image_eq, hHα]
  constructor
  · obtain ⟨G, hGc, hGi, hGim, hGS, hGK, hGα⟩ := push β hβ hβin harcβ
    exact ⟨G, hGc, hGi, hGim, hGS, by rw [image_union, hGK, hGα]⟩
  · -- the collar inside the collar at `β`
    have hββ'eq : β ∩ β' = {a, b} := Subset.antisymm (fun z hz => hββ' z hz.1 hz.2)
      (by
        rintro z (rfl | rfl)
        exacts [⟨haβ, hβ'.left_mem⟩, ⟨hbβ, hβ'.right_mem⟩])
    obtain ⟨T, ρ, f, hT, hTin, hρ, -, hKT⟩ :=
      exists_outer_collar hK hβ hβ' hββ'eq hfinβ hcrossβ
    have hcutT : Jordan.IsCut (β ∪ β') β β' T a b :=
      ⟨hβ.isJordanCurve_union hβ'.symm hββ'eq, hβ, hβ', rfl, hββ'eq, hT, hTin⟩
    have hTarc : T ⊆ Jordan.inside (α' ∪ β') ∪ {a, b} := fun z hz =>
      (hTin hz).imp_left fun h => hins ▸ Or.inr h
    -- the inner hair at a point lies in the hair at that point
    have hsub : ∀ i, ρ (v i) ⊆ τ' (v i) := by
      intro i
      obtain ⟨h1, -, h3, h4⟩ := hρ (v i) (hvK i) (hva i) (hvb i)
      have hin : ρ (v i) ⊆ Jordan.cell (β ∪ β') := fun z hz => by
        refine hcutT.cell_left_subset ?_
        rcases h4 hz with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (h ▸ (hv i).1))
        · exact Or.inr (Or.inr (mem_singleton_iff.1 h ▸ (hρ (v i) (hvK i) (hva i) (hvb i)).2.1.1))
      set R : Set ℂ := (⋃ j ∈ {j | j ≠ i}, τ' (v j)) ∪ {a, b}
      have hRc : IsClosed R :=
        ((toFinite {j | j ≠ i}).isClosed_biUnion fun j _ => (hT' j).1.isClosed).union
          (toFinite {a, b}).isClosed
      have hcov : ρ (v i) ⊆ τ' (v i) ∪ R := by
        intro z hz
        rcases hKβ' ⟨h3 hz, hin hz⟩ with h | h
        · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 h
          obtain ⟨j, rfl⟩ := hKβ x hx.1 (fun h2 => hx.2 (Or.inl h2)) fun h2 => hx.2 (Or.inr h2)
          by_cases hj : j = i
          · exact Or.inl (hj ▸ hzx)
          · exact Or.inr (Or.inl (mem_biUnion (x := j) hj hzx))
        · exact Or.inr (Or.inr h)
      have hRi : Disjoint (τ' (v i)) R := disjoint_left.2 fun z hz hzR => by
        rcases hzR with h | h
        · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
          exact Set.disjoint_left.1 (hT'T' i j (Ne.symm hj)) hz hzj
        · exact hT'ab i z hz h
      intro z hz
      rcases hcov hz with h | h
      · exact h
      · exfalso
        obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 h1.isPreconnected _ _
          (hT' i).1.isClosed hRc hcov ⟨v i, h1.left_mem, (hT' i).1.left_mem⟩ ⟨z, hz, h⟩
        exact Set.disjoint_left.1 hRi hy hy'
    have hTσ : ∀ i, ∃ x, (τ (u i) ∪ σ i ∪ τ' (v i)) ∩ T = {x} := by
      intro i
      obtain ⟨-, h2, h3, -⟩ := hρ (v i) (hvK i) (hva i) (hvb i)
      refine ⟨f (v i), Subset.antisymm ?_ ?_⟩
      · rintro z ⟨hz, hzT⟩
        have hzK : z ∈ K := harcK i hz
        have hzab : z ∉ ({a, b} : Set ℂ) := by
          rcases hz with (hz | hz) | hz
          · exact hTab i z hz
          · intro h
            rcases h with rfl | rfl
            · exact (hu i).2 (Or.inl (hσα i z hz haα).symm)
            · exact (hu i).2 (Or.inr (hσα i z hz hbα).symm)
          · exact hT'ab i z hz
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 ((hKT ⟨hzK, Or.inr (Or.inr hzT)⟩).resolve_right hzab)
        obtain ⟨j, rfl⟩ := hKβ x hx.1 (fun h => hx.2 (Or.inl h)) fun h => hx.2 (Or.inr h)
        have hzj : z ∈ τ' (v j) := hsub j hzx
        have hji : j = i := by
          rcases hz with (hz | hz) | hz
          · exact absurd hzj (hTT' i j z hz)
          · exact (hσT' i j z hz hzj).2.symm
          · by_contra hne
            exact Set.disjoint_left.1 (hT'T' j i hne) hzj hz
        subst hji
        rcases (hρ (v j) (hvK j) (hva j) (hvb j)).2.2.2 hzx with h | h | h
        · exact absurd (Or.inr hzT) h.1
        · exfalso
          rcases hTin hzT with h' | h'
          · exact h'.1 (Or.inl (h ▸ (hv j).1))
          · exact hzab h'
        · exact h
      · rintro z rfl
        exact ⟨Or.inr (hsub i (hρ (v i) (hvK i) (hva i) (hvb i)).1.right_mem), h2.1⟩
    obtain ⟨G, hGc, hGi, hGim, hGS, hGK, hGα⟩ := push T hT hTarc hTσ
    -- the side of `α` on which `β` and the image of `α` lie
    have hαJ₂ : J₂ ∩ α = {a, b} := Subset.antisymm
      (fun z hz => hαS ▸ ⟨hz.2, hcut.right_subset hz.1⟩)
      (by
        rintro z (rfl | rfl)
        exacts [⟨hcut.right.left_mem, haα⟩, ⟨hcut.right.right_mem, hbα⟩])
    have hcutβ : Jordan.IsCut (J₂ ∪ α) J₂ α β a b :=
      ⟨hcut.isJordanCurve_right, hcut.right, hα, rfl, hαJ₂, hβ, hside⟩
    have hcutβ' : Jordan.IsCut (β ∪ J₂) β J₂ β' a b :=
      ⟨hβ.isJordanCurve_union hcut.right.symm hβJ₂, hβ, hcut.right, rfl, hβJ₂, hβ', hβ'in⟩
    have hTS : ∀ z ∈ T, z ∉ ({a, b} : Set ℂ) → z ∈ Jordan.inside (β ∪ β') :=
      fun z hz hzab => (hTin hz).resolve_right hzab
    refine ⟨G, Jordan.inside (J₂ ∪ α), hGc, hGi, hGim, hGS, hGK,
      hcut.isJordanCurve_right.isConnected_inside.isPreconnected,
      disjoint_left.2 fun z hz hzα => hz.1 (Or.inr hzα), ?_, ?_, ?_⟩
    · rw [← Jordan.inside_sphere one_pos]
      exact hcut.inside_right_subset
    · exact fun z hz => (hside hz.1).resolve_right hz.2
    · rw [hGα]
      refine fun z hz => ⟨?_, fun h => ?_⟩
      · have h := hcutβ'.inside_left_subset (hTS z hz.1 hz.2)
        rw [union_comm β J₂] at h
        exact hcutβ.inside_left_subset h
      · exact (hTS z hz.1 hz.2).1 (Or.inl (hz23 z h (Or.inl (hTS z hz.1 hz.2))))

/-- **Sliding an arc across a lens in the closed unit disc.**  The arcs `α`, `β` from `a` to `b`
in the closed unit disc touch the unit circle exactly in their common end points and bound a
lens; the closed set `K` of the closed unit disc meets the lens exactly in the pairwise disjoint
strands `σ i` from `α` to `β` (and possibly in `a`, `b`) and crosses `α ∪ β` at their ends.  Then
a homeomorphism of the closed unit disc that fixes the unit circle pointwise maps `K ∪ α` onto
`K ∪ β`. -/
theorem exists_homeomorph_slide {K α β : Set ℂ} {a b : ℂ} (hK : IsClosed K)
    (hKD : K ⊆ closedBall 0 1)
    (hα : Jordan.IsArc α a b) (hβ : Jordan.IsArc β a b) (hαβ : α ∩ β = {a, b})
    (hαD : α ⊆ closedBall 0 1) (hβD : β ⊆ closedBall 0 1)
    (hαS : α ∩ sphere 0 1 = {a, b}) (hβS : β ∩ sphere 0 1 = {a, b})
    {n : ℕ} (σ : Fin n → Set ℂ) (u v : Fin n → ℂ)
    (hσ : ∀ i, Jordan.IsArc (σ i) (u i) (v i)) (hσK : ∀ i, σ i ⊆ K)
    (hσJ : ∀ i, σ i ⊆ Jordan.inside (α ∪ β) ∪ {u i, v i})
    (hu : ∀ i, u i ∈ α \ {a, b}) (hv : ∀ i, v i ∈ β \ {a, b})
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hKB : K ∩ Jordan.cell (α ∪ β) ⊆ (⋃ i, σ i) ∪ {a, b})
    (hcu : ∀ i, CrossesAt K (α ∪ β) (u i)) (hcv : ∀ i, CrossesAt K (α ∪ β) (v i)) :
    ∃ G : ℂ → ℂ, ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, G z = z) ∧
      G '' (K ∪ α) = K ∪ β :=
  (exists_homeomorph_slide_aux hK hKD hα hβ hαβ hαD hβD hαS hβS σ u v hσ hσK hσJ hu hv hdisj hKB
    hcu hcv).1

/-- **Sliding an arc past a lens in the closed unit disc.**  In the situation of
`MarkedSurface.exists_homeomorph_slide` a homeomorphism of the closed unit disc that fixes the
unit circle maps `K` onto itself and `α` to an arc that runs on the far side of `β`: without its
ends it misses the lens and lies with `β` in a connected part `S` of the open disc off `α`. -/
theorem exists_homeomorph_slide_past {K α β : Set ℂ} {a b : ℂ} (hK : IsClosed K)
    (hKD : K ⊆ closedBall 0 1)
    (hα : Jordan.IsArc α a b) (hβ : Jordan.IsArc β a b) (hαβ : α ∩ β = {a, b})
    (hαD : α ⊆ closedBall 0 1) (hβD : β ⊆ closedBall 0 1)
    (hαS : α ∩ sphere 0 1 = {a, b}) (hβS : β ∩ sphere 0 1 = {a, b})
    {n : ℕ} (σ : Fin n → Set ℂ) (u v : Fin n → ℂ)
    (hσ : ∀ i, Jordan.IsArc (σ i) (u i) (v i)) (hσK : ∀ i, σ i ⊆ K)
    (hσJ : ∀ i, σ i ⊆ Jordan.inside (α ∪ β) ∪ {u i, v i})
    (hu : ∀ i, u i ∈ α \ {a, b}) (hv : ∀ i, v i ∈ β \ {a, b})
    (hdisj : ∀ i j, i ≠ j → Disjoint (σ i) (σ j))
    (hKB : K ∩ Jordan.cell (α ∪ β) ⊆ (⋃ i, σ i) ∪ {a, b})
    (hcu : ∀ i, CrossesAt K (α ∪ β) (u i)) (hcv : ∀ i, CrossesAt K (α ∪ β) (v i)) :
    ∃ (G : ℂ → ℂ) (S : Set ℂ), ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      G '' closedBall 0 1 = closedBall 0 1 ∧ (∀ z ∈ sphere (0 : ℂ) 1, G z = z) ∧ G '' K = K ∧
      IsPreconnected S ∧ Disjoint S α ∧ S ⊆ ball 0 1 ∧ β \ {a, b} ⊆ S ∧
      G '' α \ {a, b} ⊆ S \ Jordan.cell (α ∪ β) :=
  (exists_homeomorph_slide_aux hK hKD hα hβ hαβ hαD hβD hαS hβS σ u v hσ hσK hσJ hu hv hdisj hKB
    hcu hcv).2

end MarkedSurface
