/-
Reading a window of a tangle diagram from its points: a window is read from its levels with
one node, a level with one crossing from its points, and the points of a family of tangles near
a point of the plane from the branches through it.
-/
import Canon.Lemmas.Tangle.MorseCrossLayer
import Canon.Lemmas.Tangle.LevelWords

/-!
# Branches through a point and the word of a window

The local analysis of an event of a family of tangle diagrams (a triple point, a tangency, a
crossing at a critical point of the height) describes the points of the diagram in a small
window round the event point, level by level, and reads the word of the window off this
description. This file collects what the events share.

* `TangleB.isWordIn_of_forall₂_isLayerAt`: a window whose exceptional levels carry one node each
  reads as the list of their slabs.
* `TangleB.isLayerAt_of_cross`, `TangleB.exists_isLevelWord_of_finite`: a level read from the list
  of its points.
* `TangleB.exists_branches`: the regular points over one point of the plane continue to branches
  that are graphs over the height, and near the point the diagram consists of these branches.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- **A window read from its layers.** If the levels `zs` of a window, listed upwards, carry
one node each and read as the slabs `ss`, and all other levels of the window are regular, then
the window reads as the word `ss`. -/
theorem isWordIn_of_forall₂_isLayerAt {T : TangleB a c} {x₀ x₁ a' b' : ℝ} {zs : List ℝ}
    {ss : List (Slab RibbonCat.sig)} (hs : zs.Pairwise (· < ·))
    (hz : ∀ z ∈ zs, a' < z ∧ z < b') (h : List.Forall₂ (T.IsLayerAt x₀ x₁) zs ss)
    (hreg : ∀ z ∈ Icc a' b', z ∉ zs → ∃ l, T.IsLevelWord x₀ x₁ z l) :
    T.IsWordIn x₀ x₁ a' b' [] ss := by
  refine ⟨zs, ss.map fun s => [s], hs, hz, ?_, ?_, fun z hzI hzs => ⟨hreg z hzI hzs, by simp⟩⟩
  · rw [List.forall₂_map_right_iff]
    exact h.imp fun z s hl => isItemAt_nil_iff.mpr ⟨s, hl, rfl⟩
  · have key : ∀ l : List (Slab RibbonCat.sig), l = (l.map fun s => [s]).flatten := fun l => by
      induction l with
      | nil => rfl
      | cons s l ih => simpa using ih
    exact key ss

/-- **A level with one crossing, from its points.** Let the points of the level `z` in the
window be the points `jA`, `jB` of two branches over one point of the plane, with different
depths and different slopes, the slope of `jA` being the larger one, and the regular points of
two lists `jsL`, on the left of the crossing, and `jsR`, on its right, each listed from left to
right. Then the level reads as the slab of the crossing between the directions of `jsL` and
`jsR`. -/
theorem isLayerAt_of_cross {T : TangleB a c} {x₀ x₁ z : ℝ}
    {jA jB : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {jsL jsR : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}
    {p s t : Bool} (hclear : T.IsClearLevel x₀ x₁ z)
    (hmem : ∀ j, j ∈ T.levelJets x₀ x₁ z ↔ j ∈ jsL ∨ j = jA ∨ j = jB ∨ j ∈ jsR)
    (hx : jA.1.1 = jB.1.1) (hy : jA.1.2.1 ≠ jB.1.2.1) (hwA : jA.2.2.2 ≠ 0) (hwB : jB.2.2.2 ≠ 0)
    (hslope : jB.2.1 / jB.2.2.2 < jA.2.1 / jA.2.2.2)
    (hp : p = true ↔ jA.1.2.1 < jB.1.2.1) (hs : s = true ↔ jA.2.2.2 < 0)
    (ht : t = true ↔ jB.2.2.2 < 0)
    (hL : jsL.Pairwise fun j j' => j.1.1 < j'.1.1) (hR : jsR.Pairwise fun j j' => j.1.1 < j'.1.1)
    (hLx : ∀ j ∈ jsL, j.1.1 < jA.1.1) (hRx : ∀ j ∈ jsR, jA.1.1 < j.1.1)
    (hLreg : ∀ j ∈ jsL, j.2.2.2 ≠ 0) (hRreg : ∀ j ∈ jsR, j.2.2.2 ≠ 0) :
    T.IsLayerAt x₀ x₁ z ⟨jetSigns jsL, .box (p, s, t), jetSigns jsR⟩ := by
  obtain ⟨hA, hzA, hA₀, hA₁⟩ := (hmem jA).mpr (Or.inr (Or.inl rfl))
  obtain ⟨hB, hzB, -, -⟩ := (hmem jB).mpr (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨hclear, jA.1.1, hA₀, hA₁, ?_,
    ⟨jsL, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hL, hLreg, rfl⟩,
    ⟨jsR, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, hR, hRreg, rfl⟩⟩
  · refine ⟨jA, hA, jB, hB, Prod.ext rfl hzA, Prod.ext hx.symm hzB, hy, fun j hj hq => ?_, hwA,
      hwB, hslope, hp, hs, ht⟩
    have h1 : j.1.1 = jA.1.1 := (congrArg Prod.fst hq : (proj j.1).1 = (jA.1.1, z).1)
    have h2 : j.1.2.2 = z := (congrArg Prod.snd hq : (proj j.1).2 = (jA.1.1, z).2)
    rcases (hmem j).mp ⟨hj, h2, h1 ▸ hA₀, h1 ▸ hA₁⟩ with h | rfl | rfl | h
    · exact absurd h1 (hLx j h).ne
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h1 (hRx j h).ne'
  · obtain ⟨h1, h2, h3, h4⟩ := (hmem j).mpr (Or.inl hj)
    exact ⟨h1, h2, h3, hLx j hj⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hj
    rcases (hmem j).mp ⟨h1, h2, h3, h4.trans hA₁⟩ with h | rfl | rfl | h
    · exact h
    · exact absurd h4 (lt_irrefl _)
    · exact absurd h4 (hx ▸ lt_irrefl _)
    · exact absurd h4 (not_lt.mpr (hRx j h).le)
  · obtain ⟨h1, h2, h3, h4⟩ := (hmem j).mpr (Or.inr (Or.inr (Or.inr hj)))
    exact ⟨h1, h2, hRx j hj, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hj
    rcases (hmem j).mp ⟨h1, h2, hA₀.trans h3, h4⟩ with h | rfl | rfl | h
    · exact absurd h3 (not_lt.mpr (hLx j h).le)
    · exact absurd h3 (lt_irrefl _)
    · exact absurd h3 (hx ▸ lt_irrefl _)
    · exact h

/-- A level whose points in the window are finitely many regular points over different points
of the plane, with no point over the ends of the window, is regular. -/
theorem exists_isLevelWord_of_finite {T : TangleB a c} {x₀ x₁ z : ℝ}
    (hclear : T.IsClearLevel x₀ x₁ z) (hfin : (T.levelJets x₀ x₁ z).Finite)
    (hreg : ∀ j ∈ T.levelJets x₀ x₁ z, j.2.2.2 ≠ 0)
    (hinj : ∀ j ∈ T.levelJets x₀ x₁ z, ∀ j' ∈ T.levelJets x₀ x₁ z, j.1.1 = j'.1.1 → j = j') :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  obtain ⟨l, hl⟩ := T.exists_isStrandWord hfin hreg hinj
  exact ⟨l, hclear, hl⟩

/-- **The branches through a point of the plane.** Let finitely many points of `G e`, all of
them regular points of the height, be the points of `G e` over the point `q` of the plane,
which lies strictly between the faces of the box. Then each of them continues to a branch
`J i (u, z)`: a point with velocity of `G u` at the height `z`, continuous at `(e, q.2)`, whose
abscissa is, near `(e, q.2)`, a differentiable function of the height with derivative the slope
`dx / dz`. In every small window round the abscissa of `q`, for `(u, z)` near `(e, q.2)`, the
points of the level `z` of `G u` are exactly the points of the branches, and no point of the
level lies over the ends of the window. -/
theorem exists_branches {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ} {q : ℝ × ℝ}
    (hq : 0 < q.2 ∧ q.2 < (G e).height) {ι : Type*} [Finite ι] (κ : ι → Fin a ⊕ Fin c)
    (t : ι → ℝ) (ht : ∀ i, t i ∈ familyDomain (κ i))
    (hproj : ∀ i, proj ((G e).comp (κ i) (t i)) = q)
    (hreg : ∀ i, (deriv ((G e).comp (κ i)) (t i)).2.2 ≠ 0)
    (halone : ∀ j ∈ (G e).jets, proj j.1 = q → ∃ i, j.1 = (G e).comp (κ i) (t i)) :
    ∃ J : ι → ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      (∀ i, J i (e, q.2) = ((G e).comp (κ i) (t i), deriv ((G e).comp (κ i)) (t i))) ∧
      (∀ i, ContinuousAt (J i) (e, q.2)) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝 (e, q.2), ∀ i, ContinuousAt (fun p' => (J i p').1.1) p ∧
        HasDerivAt (fun z => (J i (p.1, z)).1.1) ((J i p).2.1 / (J i p).2.2.2) p.2) ∧
      ∃ ε > 0, ∀ x₀ x₁ : ℝ, q.1 - ε < x₀ → x₀ < q.1 → q.1 < x₁ → x₁ < q.1 + ε →
        ∀ᶠ p : ℝ × ℝ in 𝓝 (e, q.2), (G p.1).IsClearLevel x₀ x₁ p.2 ∧
          ∀ j, j ∈ (G p.1).levelJets x₀ x₁ p.2 ↔ ∃ i, j = J i p := by
  have hdom : ∀ (κ' : Fin a ⊕ Fin c) {t' : ℝ}, t' ∈ Icc (0 : ℝ) 1 → t' ∈ familyDomain κ' := by
    intro κ' t' ht'
    cases κ' with
    | inl i => exact ht'
    | inr j => exact mem_univ t'
  have hz₀ : ∀ i, ((G e).comp (κ i) (t i)).2.2 = q.2 := fun i =>
    (congrArg Prod.snd (hproj i) : (proj ((G e).comp (κ i) (t i))).2 = q.2)
  have hx₀ : ∀ i, ((G e).comp (κ i) (t i)).1 = q.1 := fun i =>
    (congrArg Prod.fst (hproj i) : (proj ((G e).comp (κ i) (t i))).1 = q.1)
  choose J U hUo hU hJ0 hJc hJ using fun i => exists_branch_jet hG (ht i) (hz₀ i) hq (hreg i)
  refine ⟨J, hJ0, hJc, (eventually_all.mpr hJ).mono fun p hp i => (hp i).2.2.2, ?_⟩
  -- the parameters of the branches, up to the periods of the closed curves
  let P : Fin a ⊕ Fin c → Set ℝ := fun κ' => ⋃ (n : ℤ), ⋃ (_ : κ'.isLeft = true → n = 0),
    (fun s : ℝ => s - n) ⁻¹' ⋃ (i : ι), ⋃ (_ : κ' = κ i), U i
  have hP : ∀ κ', IsOpen (P κ') := fun κ' => isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => hUo i).preimage
      (continuous_id.sub continuous_const)
  have hPmem : ∀ κ' s, s ∈ P κ' ↔ ∃ n : ℤ, (κ'.isLeft = true → n = 0) ∧
      ∃ i, κ' = κ i ∧ s - n ∈ U i := by
    intro κ' s
    simp only [P, mem_iUnion, mem_preimage, exists_prop]
  -- the other points of the level of `q` stay away from the abscissa of `q`
  have hfar : ∀ κ', ∀ᶠ x in 𝓝 q.1, ∀ s ∈ Icc (0 : ℝ) 1, ((G e).comp κ' s).2.2 = q.2 →
      ((G e).comp κ' s).1 = x → s ∈ P κ' := by
    intro κ'
    have hc : Continuous ((G e).comp κ') := ((G e).comp_contDiff κ').continuous
    let C : Set ℝ := Icc (0 : ℝ) 1 ∩ ((P κ')ᶜ ∩ {s | ((G e).comp κ' s).2.2 = q.2})
    have hC : IsCompact C := isCompact_Icc.inter_right
      ((hP κ').isClosed_compl.inter
        (isClosed_eq (continuous_snd.comp (continuous_snd.comp hc)) continuous_const))
    have hcl : IsClosed ((fun s => ((G e).comp κ' s).1) '' C) :=
      (hC.image (continuous_fst.comp hc)).isClosed
    have hnot : q.1 ∉ (fun s => ((G e).comp κ' s).1) '' C := by
      rintro ⟨s, ⟨hs, hsP, hsz⟩, hsx⟩
      refine hsP ?_
      have hjet := comp_mem_jets (G e) κ' (hdom κ' hs)
      obtain ⟨i, hi⟩ := halone _ hjet (Prod.ext hsx hsz)
      obtain ⟨hκ, m, hm, hmt⟩ := familyCurve_eq_imp G e (hdom κ' hs) (ht i)
        (by rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]; exact hi)
      exact (hPmem _ _).mpr ⟨m, hm, i, hκ, by rw [hmt, add_sub_cancel_right]; exact hU i⟩
    filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with x hx s hs hsz hsx
    by_contra hcon
    exact hx ⟨s, ⟨hs, hcon, hsz⟩, hsx⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hfar)
  refine ⟨ε, hε, fun x₀ x₁ h₀ h₀' h₁ h₁' => ?_⟩
  have hstray := eventually_forall_comp_mem hG (isClosed_Icc (a := x₀) (b := x₁)) hP (by
    intro κ' s hs hsz hsx
    refine hball (y := ((G e).comp κ' s).1) ?_ κ' s hs hsz rfl
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hsx.1], by linarith [hsx.2]⟩)
  have hin : ∀ i, ∀ᶠ p in 𝓝 (e, q.2), (J i p).1.1 ∈ Ioo x₀ x₁ := by
    intro i
    have hc : ContinuousAt (fun p => (J i p).1.1) (e, q.2) :=
      continuousAt_fst.comp (continuousAt_fst.comp (hJc i))
    have h1 : Ioo x₀ x₁ ∈ 𝓝 ((J i (e, q.2)).1.1) := by
      rw [hJ0 i, hx₀ i]
      exact Ioo_mem_nhds h₀' h₁
    exact hc.tendsto.eventually h1
  filter_upwards [hstray, eventually_all.mpr hJ, eventually_all.mpr hin] with p hstr hbr hpin
  have key : ∀ j ∈ (G p.1).jets, j.1.2.2 = p.2 → j.1.1 ∈ Icc x₀ x₁ → ∃ i, j = J i p := by
    intro j hj hjz hjx
    obtain ⟨κ', s, hs, rfl⟩ := (mem_jets_iff_comp _).mp hj
    obtain ⟨n, hn, i, hκ, hsU⟩ := (hPmem κ' s).mp (hstr κ' s hs hjz hjx)
    obtain ⟨hc1, hc2⟩ := comp_sub_int (G p.1) κ' s hn
    subst hκ
    have h1 := (hbr i).2.2.1 (s - n) hsU (by rw [hc1]; exact hjz)
    rw [hc1, hc2] at h1
    exact ⟨i, h1⟩
  refine ⟨fun j hj hjz => ⟨fun hx => ?_, fun hx => ?_⟩, fun j => ⟨fun hj => ?_, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := key j hj hjz ⟨hx.ge, hx ▸ (h₀'.trans h₁).le⟩
    exact (hpin i).1.ne' hx
  · obtain ⟨i, rfl⟩ := key j hj hjz ⟨hx ▸ (h₀'.trans h₁).le, hx.le⟩
    exact (hpin i).2.ne hx
  · exact key j hj.1 hj.2.1 ⟨hj.2.2.1.le, hj.2.2.2.le⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(hbr i).1, (hbr i).2.1, (hpin i).1, (hpin i).2⟩

end TangleB
