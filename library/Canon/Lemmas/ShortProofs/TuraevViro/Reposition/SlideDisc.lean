/-
The crosscuts of the slides in a disc with holes on the axis.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.PathSpine

/-!
# Slides in a disc with holes on the axis

A triangulated space with a planar model is a cell glued along a spine in the closed lower half:
the circles, a path from the mark `1` and pieces reaching the axis.  On the free side of the path
an arc with its ends is a crosscut of the cell between the ends of a run of sides over the path,
and an isotopy fixed on the circles lowers it with the rest of the lower half.

## Main results

* `IsHoledDisc.exists_crosscut_below`: the free side below.
* `IsHoledDisc.exists_crosscut_between`: the side towards an arc ending further left.
-/

open Set Function Metric AbstractSimplicialComplex
open scoped unitInterval

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {k : ℕ} {cen rad : Fin k → ℝ}
  {κ : X → ℂ} {n m : ℕ} {L : AbstractSimplicialComplex (Fin n)} {hL : L.stdRealization ≃ₜ X}
  {U : Type*} [Fintype U] [DecidableEq U] {w : List U} {D : Finset (Finset U)} {π : U → Fin n}
  {q : (U → ℝ) → ℂ} {χ : ℂ → X} {v : Fin (m + 1) → Fin n} {o x : X} {α : ℝ → X}

/-- The crosscut of an arc beside the path, off the rest of the spine. -/
private theorem exists_crosscut_of_isBeside (hκ : IsHoledDisc κ cen rad) (hd : Disc w D)
    (hπ : IsImmersed π w D) (hcell : IsCell χ) (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = hL ⟨_, hy⟩)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) (hm : 0 < m)
    (hv : Injective v)
    (hedge : ∀ a : Fin m, ∃ p ∈ sides w,
      ({π p.1, π p.2} : Finset (Fin n)) = {v a.castSucc, v a.succ})
    (hαv : IsPathCurve hL v α) (hα : IsLowerArc κ cen rad o x α)
    (hx : x ∈ rimPoints κ cen rad) (ho : o ∈ rimPoints κ cen rad) {ℬ : Set (Set X)}
    (hspine : χ '' sphere 0 1 ⊆ rimPoints κ cen rad ∪ α '' Icc 0 1 ∪ ⋃₀ ℬ)
    {γ : ℝ → X} {R : Set X} (hγR : IsHoledDisc.IsBeside κ cen rad α γ R)
    (hfree : ∀ B ∈ ℬ, Disjoint B (R ∪ γ '' Ioo 0 1)) :
    ∃ (c : ℝ → ℂ) (i j : U) (u u' : List U) (P : I → X → X), IsCrosscut c ∧
      w ~r i :: u ++ j :: u' ∧
      (((i :: u ++ [j]).map π = List.ofFn v ∧ c 0 = q (Pi.single i 1) ∧
          c 1 = q (Pi.single j 1)) ∨
        ((i :: u ++ [j]).map π = (List.ofFn v).reverse ∧ c 0 = q (Pi.single j 1) ∧
          c 1 = q (Pi.single i 1))) ∧
      IsIsotopyFixing (rimPoints κ cen rad) P ∧
      (∀ z, z ∉ rimPoints κ cen rad → (κ z).im ≤ 0 → (κ (P 1 z)).im < 0) ∧
      IsLowerArc κ cen rad o x (P 1 ∘ χ ∘ c) := by
  obtain ⟨hγc, hγi, h0, h1, hγoff, ⟨P, hP, hdown, hγdown⟩, hR, hRc, hRd, hcl⟩ := hγR
  have : T2Space X := (hκ.continuous.isClosedEmbedding hκ.injective).isEmbedding.t2Space
  have hoff : ∀ z ∈ R ∪ γ '' Ioo 0 1, z ∉ χ '' sphere 0 1 := fun z hz hzS => by
    have hz' : z ∉ rimPoints κ cen rad ∧ z ∉ α '' Icc 0 1 := by
      rcases hz with hzR | ⟨t, ht, rfl⟩
      · exact ⟨fun hc => disjoint_left.1 hRd hzR (Or.inl (Or.inl hc)),
          fun hc => disjoint_left.1 hRd hzR (Or.inr hc)⟩
      · exact hγoff t ht
    rcases hspine hzS with (h | h) | ⟨B, hB, hzB⟩
    exacts [hz'.1 h, hz'.2 h, disjoint_left.1 (hfree B hB) hzB hz]
  obtain ⟨c, i, j, u, u', hc, hcγ, hrot, hcase⟩ := exists_run_crosscut hd hπ hcell hq hχ hturn hm
    hv hedge hαv hγc hγi h0 h1 (fun t ht => hoff _ (Or.inr (mem_image_of_mem γ ht))) hR hRc
    (Set.disjoint_left.2 fun z hz => hoff z (Or.inl hz))
    (hRd.mono_right fun z hz => Or.inl (Or.inr hz)) hcl
  refine ⟨c, i, j, u, u', P, hc, hrot, hcase, hP, hdown,
    ⟨(hP.continuous.comp (Continuous.prodMk_right 1)).comp_continuousOn
      (hγc.congr fun t ht => hcγ t ht), fun s hs t ht e => ?_, ?_, ?_, fun t ht => ?_⟩⟩
  · refine hγi hs ht ?_
    rw [← hcγ s hs, ← hcγ t ht]
    exact (hP.bijective 1).1 e
  · show P 1 (χ (c 0)) = o
    rw [hcγ 0 (left_mem_Icc.2 zero_le_one), h0, hα.left, hP.fixed 1 o ho]
  · show P 1 (χ (c 1)) = x
    rw [hcγ 1 (right_mem_Icc.2 zero_le_one), h1, hα.right, hP.fixed 1 x hx]
  · show P 1 (χ (c t)) ∉ _ ∧ (κ (P 1 (χ (c t)))).im ≤ 0
    rw [hcγ t (Ioo_subset_Icc_self ht)]
    exact ⟨fun hc' => (hγoff t ht).1
      (((hP.bijective 1).1 (hP.fixed 1 _ hc') : P 1 (γ t) = γ t) ▸ hc'), (hγdown t ht).le⟩

/-- The members of `ℬ` lie in the closed lower half off the path and reach the axis right of
`a`. -/
def ReachRight (κ : X → ℂ) (cen rad : Fin k → ℝ) (α : ℝ → X) (a : ℝ) (ℬ : Set (Set X)) : Prop :=
  ∀ B ∈ ℬ, IsPreconnected B ∧ (∀ z ∈ B, z ∉ rimPoints κ cen rad ∧ (κ z).im ≤ 0) ∧
    Disjoint B (α '' Icc 0 1) ∧
    ∃ y ∈ closure B, y ∈ rimPoints κ cen rad ∧ ∃ b ∈ Ioo a 1, κ y = (b : ℝ)

/-- **The crosscut of the slide below.**  The spine is the circles, the path and pieces reaching
the axis right of its end. -/
theorem IsHoledDisc.exists_crosscut_below (hκ : IsHoledDisc κ cen rad) (hd : Disc w D)
    (hπ : IsImmersed π w D) (hcell : IsCell χ) (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = hL ⟨_, hy⟩)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) (hm : 0 < m)
    (hv : Injective v)
    (hedge : ∀ a : Fin m, ∃ p ∈ sides w,
      ({π p.1, π p.2} : Finset (Fin n)) = {v a.castSucc, v a.succ})
    (hαv : IsPathCurve hL v α) (hα : IsLowerArc κ cen rad o x α) (ho : κ o = 1) {a : ℝ}
    (hx : κ x = a) (ha : a < 1) (hxR : x ∈ rimPoints κ cen rad) {ℬ : Set (Set X)}
    (hℬ : ReachRight κ cen rad α a ℬ)
    (hspine : χ '' sphere 0 1 ⊆ rimPoints κ cen rad ∪ α '' Icc 0 1 ∪ ⋃₀ ℬ) :
    ∃ (c : ℝ → ℂ) (i j : U) (u u' : List U) (P : I → X → X), IsCrosscut c ∧
      w ~r i :: u ++ j :: u' ∧
      (((i :: u ++ [j]).map π = List.ofFn v ∧ c 0 = q (Pi.single i 1) ∧
          c 1 = q (Pi.single j 1)) ∨
        ((i :: u ++ [j]).map π = (List.ofFn v).reverse ∧ c 0 = q (Pi.single j 1) ∧
          c 1 = q (Pi.single i 1))) ∧
      IsIsotopyFixing (rimPoints κ cen rad) P ∧
      (∀ z, z ∉ rimPoints κ cen rad → (κ z).im ≤ 0 → (κ (P 1 z)).im < 0) ∧
      IsLowerArc κ cen rad o x (P 1 ∘ χ ∘ c) := by
  obtain ⟨γ, R, hbeside, hfree⟩ := hκ.exists_lens_below ho hx ha hxR hα
  exact exists_crosscut_of_isBeside hκ hd hπ hcell hq hχ hturn hm hv hedge hαv hα hxR
    (mem_rimPoints_of_eq_one ho) hspine hbeside fun B hB =>
      hfree B (hℬ B hB).1 (hℬ B hB).2.1 (hℬ B hB).2.2.1 (hℬ B hB).2.2.2

/-- **The crosscut of the slide between.**  The spine has also an arc `α'` ending left of the
path. -/
theorem IsHoledDisc.exists_crosscut_between (hκ : IsHoledDisc κ cen rad) (hd : Disc w D)
    (hπ : IsImmersed π w D) (hcell : IsCell χ) (hq : IsCoordinates q w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = hL ⟨_, hy⟩)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) (hm : 0 < m)
    (hv : Injective v)
    (hedge : ∀ a : Fin m, ∃ p ∈ sides w,
      ({π p.1, π p.2} : Finset (Fin n)) = {v a.castSucc, v a.succ})
    (hαv : IsPathCurve hL v α) (hα : IsLowerArc κ cen rad o x α) (ho : κ o = 1) {a b : ℝ}
    (hx : κ x = b) (hab : a < b) (hb : b < 1) (hxR : x ∈ rimPoints κ cen rad) {y : X}
    (hy : κ y = a) (hyR : y ∈ rimPoints κ cen rad) {α' : ℝ → X}
    (hα' : IsLowerArc κ cen rad o y α')
    (happ : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α' s ≠ α t) {ℬ : Set (Set X)}
    (hℬ : ReachRight κ cen rad α b ℬ)
    (hspine : χ '' sphere 0 1 ⊆
      rimPoints κ cen rad ∪ α '' Icc 0 1 ∪ ⋃₀ insert (α' '' Icc 0 1) ℬ) :
    ∃ (c : ℝ → ℂ) (i j : U) (u u' : List U) (P : I → X → X), IsCrosscut c ∧
      w ~r i :: u ++ j :: u' ∧
      (((i :: u ++ [j]).map π = List.ofFn v ∧ c 0 = q (Pi.single i 1) ∧
          c 1 = q (Pi.single j 1)) ∨
        ((i :: u ++ [j]).map π = (List.ofFn v).reverse ∧ c 0 = q (Pi.single j 1) ∧
          c 1 = q (Pi.single i 1))) ∧
      IsIsotopyFixing (rimPoints κ cen rad) P ∧
      (∀ z, z ∉ rimPoints κ cen rad → (κ z).im ≤ 0 → (κ (P 1 z)).im < 0) ∧
      IsLowerArc κ cen rad o x (P 1 ∘ χ ∘ c) := by
  obtain ⟨γ, R, hbeside, hdisj, hfree⟩ :=
    hκ.exists_lens_between ho hx hy hab hb hxR hyR hα hα' happ
  refine exists_crosscut_of_isBeside hκ hd hπ hcell hq hχ hturn hm hv hedge hαv hα hxR
    (mem_rimPoints_of_eq_one ho) hspine hbeside fun B hB => ?_
  rcases hB with rfl | hB
  · exact hdisj.symm
  · exact hfree B (hℬ B hB).1 (hℬ B hB).2.1 (hℬ B hB).2.2.1 (hℬ B hB).2.2.2

end ShortProofs.TuraevViroExtended
