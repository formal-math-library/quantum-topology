/-
Walks along lines that cross the ends of disjoint walls.
-/
import Canon.Lemmas.ContinuousLog.CircleLift
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Walks across walls

Disjoint walls cut a space into regions. A walk along a line crosses the ends of some walls and runs
through segments between them. If every wall has two sides and no region has one segment, a walk
that comes back to its first region comes back to its first segment: otherwise it would cross some
wall twice in a row. Two walks from one region to another leave it at the ends of one wall.

## Main definitions

* `StatementNotions.OpenModuli.IsWalk`: walks that cross walls at their ends.
* `StatementNotions.OpenModuli.HasSides`: walls with two sides.

## Main results

* `StatementNotions.OpenModuli.HasSides.eq_of_region_eq`: walks to the same region.
* `StatementNotions.OpenModuli.HasSides.exists_eq_of_region_ne`: walks to another region.
* `StatementNotions.OpenModuli.notMem_of_strip`: a strip separates a simply connected space.
-/

open Filter Topology Set
open scoped unitInterval

namespace StatementNotions.OpenModuli

/-- The points `c l ε t` lie next to the end `t` of the wall `l` on the side `ε`. A walk from `x` to
`y` crosses the ends in the list and stays in the fibres of `π` otherwise. -/
def IsWalk {Z D Λ : Type*} (π : Z → D) (c : Λ → Bool → Bool → Z) :
    Z → List (Λ × Bool × Bool) → Z → Prop
  | x, [], y => π x = π y
  | x, a :: w, y => π x = π (c a.1 a.2.1 a.2.2) ∧ IsWalk π c (c a.1 (!a.2.1) a.2.2) w y

namespace IsWalk

variable {Z D Λ : Type*} {π : Z → D} {c : Λ → Bool → Bool → Z} {x x' y y' z : Z}
  {w w' : List (Λ × Bool × Bool)}

theorem congr (h : IsWalk π c x w y) (hx : π x' = π x) (hy : π y = π y') : IsWalk π c x' w y' := by
  induction w generalizing x x' with
  | nil => exact hx.trans (Eq.trans h hy)
  | cons a w ih => exact ⟨hx.trans h.1, ih h.2 rfl⟩

theorem trans (h : IsWalk π c x w y) (h' : IsWalk π c y w' z) : IsWalk π c x (w ++ w') z := by
  induction w generalizing x with
  | nil => exact h'.congr h rfl
  | cons a w ih => exact ⟨h.1, ih h.2⟩

theorem append_iff {a : Λ × Bool × Bool} :
    IsWalk π c x (w ++ a :: w') y ↔
      IsWalk π c x w (c a.1 a.2.1 a.2.2) ∧ IsWalk π c (c a.1 (!a.2.1) a.2.2) w' y := by
  induction w generalizing x with
  | nil => exact Iff.rfl
  | cons b w ih => exact (and_congr_right' ih).trans and_assoc.symm

end IsWalk

/-- The points `x` lie in the segment `π x` and in the region `ρ x`, on the side `τ l x` of the wall
`l`. Every wall has two sides, and no region next to a wall has one segment. -/
structure HasSides {Z A B D Λ : Type*} (π : Z → D) (ρ : Z → A) (τ : Λ → Z → B)
    (c : Λ → Bool → Bool → Z) : Prop where
  region_eq : ∀ x y, π x = π y → ρ x = ρ y
  side_eq : ∀ l x y, ρ x = ρ y → τ l x = τ l y
  side_next : ∀ l m, l ≠ m → ∀ ε t, τ m (c l ε t) = τ m (c l (!ε) t)
  region_self : ∀ l ε t t', ρ (c l ε t) = ρ (c l ε t')
  side_ne : ∀ l ε t t', τ l (c l ε t) ≠ τ l (c l (!ε) t')
  segment_ne : ∀ l ε t, π (c l ε t) ≠ π (c l ε (!t))

namespace HasSides

variable {Z A B D Λ : Type*} {π : Z → D} {ρ : Z → A} {τ : Λ → Z → B} {c : Λ → Bool → Bool → Z}
  (hs : HasSides π ρ τ c) {x x' y y' : Z} {w w' : List (Λ × Bool × Bool)}

include hs

/-- A walk that does not cross a wall stays on one side of it. -/
theorem side_eq_of_isWalk {l : Λ} (hw : ∀ a ∈ w, a.1 ≠ l) (h : IsWalk π c x w y) :
    τ l x = τ l y := by
  induction w generalizing x with
  | nil => exact hs.side_eq _ _ _ (hs.region_eq _ _ h)
  | cons a w ih =>
    refine (hs.side_eq _ _ _ (hs.region_eq _ _ h.1)).trans
      ((hs.side_next _ _ (hw a (by simp)) _ _).trans ?_)
    exact ih (fun b hb => hw b (by simp [hb])) h.2

/-- The first time that a walk crosses a wall. -/
theorem exists_eq_append {l : Λ} {ε t : Bool} (hw : ¬ ∀ a ∈ w, a.1 ≠ l) (h : IsWalk π c x w y)
    (hx : τ l x = τ l (c l ε t)) : ∃ w₁ t' w₂, w = w₁ ++ (l, ε, t') :: w₂ ∧
      IsWalk π c x w₁ (c l ε t') ∧ IsWalk π c (c l (!ε) t') w₂ y := by
  classical
  match hf : w.find? fun a => a.1 = l with
  | none => exact (hw fun a ha => by simpa using List.find?_eq_none.1 hf a ha).elim
  | some (l', ε', t') =>
    obtain ⟨hl, w₁, w₂, rfl, hw₁⟩ := List.find?_eq_some_iff_append.1 hf
    obtain rfl : l' = l := by simpa using hl
    obtain ⟨h1, h2⟩ := IsWalk.append_iff.1 h
    obtain rfl : ε' = ε := by
      by_contra hε
      obtain rfl := Bool.eq_not_iff.2 hε
      exact hs.side_ne l' ε t t'
        (hx.symm.trans (hs.side_eq_of_isWalk (fun a ha => by simpa using hw₁ a ha) h1))
    exact ⟨w₁, t', w₂, rfl, h1, h2⟩

/-- **Walks to the same region** come back to the same segment. -/
theorem eq_of_region_eq (h : IsWalk π c x w y) (hxy : ρ x = ρ y) : π x = π y := by
  induction hn : w.length using Nat.strong_induction_on generalizing w x y with
  | _ n ih =>
    subst hn
    match w, h with
    | [], h => exact h
    | (l, ε, t) :: w, ⟨hx, h⟩ =>
      have h1 := (hs.side_eq l _ _ hxy).symm.trans (hs.side_eq l _ _ (hs.region_eq _ _ hx))
      by_cases hw : ∀ a ∈ w, a.1 ≠ l
      · exact (hs.side_ne l ε t t (h1.symm.trans (hs.side_eq_of_isWalk hw h).symm)).elim
      obtain ⟨w₁, t', w₂, rfl, h2, h3⟩ := hs.exists_eq_append hw h rfl
      have h4 := ih _ (by simp) h2 (hs.region_self _ _ _ _) rfl
      obtain rfl : t' = t := by
        by_contra ht
        exact hs.segment_ne _ _ _ (Bool.eq_not_iff.2 ht ▸ h4)
      rw [Bool.not_not] at h3
      exact ih _ (by simp; omega) (h3.congr hx rfl) hxy rfl

/-- **Walks to another region.** Two walks from one region to another leave it at the ends of one
wall. -/
theorem exists_eq_of_region_ne (h : IsWalk π c x w x') (h' : IsWalk π c y w' y') (hxy : ρ x = ρ y)
    (hxy' : ρ x' = ρ y') (hne : ρ x ≠ ρ x') :
    ∃ l ε t t', π x = π (c l ε t) ∧ π y = π (c l ε t') := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hn
    match w, h with
    | [], h => exact (hne (hs.region_eq _ _ h)).elim
    | (l, ε, t) :: w, ⟨hx, h⟩ =>
      have h1 := hs.side_eq l _ _ (hs.region_eq _ _ hx)
      by_cases hw : ∀ a ∈ w, a.1 ≠ l
      · -- the wall separates the two regions, so the other walk crosses it too
        have h2 := hs.side_eq_of_isWalk hw h
        have h3 := (hs.side_eq l _ _ hxy).symm.trans h1
        by_cases hw' : ∀ a ∈ w', a.1 ≠ l
        · refine (hs.side_ne l ε t t (h3.symm.trans ?_)).elim
          rw [h2, hs.side_eq l _ _ hxy', hs.side_eq_of_isWalk hw' h']
        obtain ⟨w₁, t', -, -, h4, -⟩ := hs.exists_eq_append hw' h' h3
        refine ⟨l, ε, t, t', hx, hs.eq_of_region_eq h4 ?_⟩
        rw [← hxy, hs.region_eq _ _ hx, hs.region_self l ε t t']
      · -- the walk comes back across the wall, so there is a shorter one
        obtain ⟨w₁, t', w₂, rfl, h2, h3⟩ := hs.exists_eq_append hw h rfl
        have h4 := hs.eq_of_region_eq h2 (hs.region_self _ _ _ _)
        obtain rfl : t' = t := by
          by_contra ht
          exact hs.segment_ne _ _ _ (Bool.eq_not_iff.2 ht ▸ h4)
        rw [Bool.not_not] at h3
        exact ih _ (by simp; omega) (h3.congr hx rfl) rfl

end HasSides

variable {X : Type*} [TopologicalSpace X]

/-- A property that neighbouring points of a dense part have together is constant along paths. -/
theorem of_joinedIn {B F : Set X} {R : X → Prop} (hFB : F ⊆ B) (hBF : B ⊆ closure F)
    (hR : ∀ b ∈ B, ∃ N ∈ 𝓝[B] b, ∀ z ∈ N ∩ F, ∀ z' ∈ N ∩ F, R z → R z') {x y : X}
    (h : JoinedIn B x y) (hx : x ∈ F) (hy : y ∈ F) (hRx : R x) : R y := by
  obtain ⟨γ, hγ⟩ := h
  have key : ∀ {N b}, (∀ᶠ z in 𝓝[B] b, z ∈ N) → b ∈ B →
      (∀ z ∈ N ∩ F, ∀ z' ∈ N ∩ F, R z → R z') →
      ((∀ᶠ z in 𝓝[F] b, R z) ↔ ∃ z ∈ N ∩ F, R z) := by
    intro N b hN hb h
    have := mem_closure_iff_nhdsWithin_neBot.1 (hBF hb)
    have h1 : ∀ᶠ z in 𝓝[F] b, z ∈ N ∩ F :=
      (hN.filter_mono (nhdsWithin_mono _ hFB)).and self_mem_nhdsWithin
    exact ⟨fun h2 => (h1.and h2).exists, fun ⟨z, hz, hRz⟩ => h1.mono fun z' hz' =>
      h z hz z' hz' hRz⟩
  have hloc : IsLocallyConstant fun r => ∀ᶠ z in 𝓝[F] (γ r), R z := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun r => ?_
    obtain ⟨N, hN, h⟩ := hR _ (hγ r)
    have h1 : Tendsto γ (𝓝 r) (𝓝[B] (γ r)) :=
      tendsto_nhdsWithin_iff.2 ⟨γ.continuous.tendsto r, .of_forall hγ⟩
    filter_upwards [h1.eventually (eventually_eventually_nhdsWithin.2 hN)] with r' hr'
    exact propext ((key hr' (hγ r') h).trans (key hN (hγ r) h).symm)
  have h0 : ∀ᶠ z in 𝓝[F] (γ 0), R z := by
    obtain ⟨N, hN, h⟩ := hR _ (hγ 0)
    refine (key hN (hγ 0) h).2 ⟨x, ⟨?_, hx⟩, hRx⟩
    simpa using mem_of_mem_nhdsWithin (hγ 0) hN
  have h1 : ∀ᶠ z in 𝓝[F] (γ 1), R z := (hloc.apply_eq_of_preconnectedSpace 0 1).mp h0
  rw [γ.target] at h1
  exact h1.self_of_nhdsWithin hy

/-- **A strip separates a simply connected space**: a connected part that does not meet the middle
line does not meet both sides. -/
theorem notMem_of_strip [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [T2Space X]
    {f : C(ℝ × ℝ, X)} (hf : IsOpenEmbedding fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => f z)
    {Z : Set X} (hZ : IsPreconnected Z) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f (0, t) ∉ Z) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (h1 : f (-1 / 2, u) ∈ Z) :
    f (1 / 2, v) ∉ Z := by
  intro h2
  have hπ := Real.pi_pos
  have : PreconnectedSpace ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo.prod isPreconnected_Icc)
  -- a map to the circle that runs once around it across the strip
  let c : ℝ → ℝ := fun s => max 0 (min 1 (s + 1 / 2)) * (2 * Real.pi)
  have hc : Continuous c := by fun_prop
  have hc0 : ∀ s ≤ -1 / 2, c s = 0 := fun s hs => by
    simp only [c, min_eq_right (by linarith : s + 1 / 2 ≤ 1),
      max_eq_left (by linarith : s + 1 / 2 ≤ 0), zero_mul]
  have hc1 : ∀ s, 1 / 2 ≤ s → c s = 2 * Real.pi := fun s hs => by
    simp only [c, min_eq_left (by linarith : 1 ≤ s + 1 / 2), max_eq_right zero_le_one, one_mul]
  let w : X → Circle := Function.extend
    (fun z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) => f z) (fun z => Circle.exp (c z.1.1)) 1
  have hw : ∀ z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), w (f z) = Circle.exp (c z.1.1) :=
    hf.injective.extend_apply _ _
  have hw1 : ∀ x, x ∉ f '' (Icc (-1 / 2) (1 / 2) ×ˢ Icc 0 1) → w x = 1 := fun x hx => by
    by_cases hx' : ∃ z : ↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), f z = x
    · obtain ⟨z, rfl⟩ := hx'
      rw [hw]
      rcases le_total z.1.1 (-1 / 2) with h | h
      · rw [hc0 _ h, Circle.exp_zero]
      · rw [hc1, Circle.exp_two_pi]
        by_contra! h'
        exact hx ⟨z, ⟨⟨h, h'.le⟩, z.2.2⟩, rfl⟩
    · exact Function.extend_apply' _ _ _ hx'
  have hwc : Continuous w := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ f '' (Icc (-1 / 2) (1 / 2) ×ˢ Icc 0 1)
    · obtain ⟨z, hz, rfl⟩ := hx
      refine (hf.continuousAt_iff (x := ⟨z, ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
        hz.2⟩)).1 (Continuous.continuousAt ?_)
      exact (Circle.exp.continuous.comp (hc.comp (by fun_prop))).congr fun z => (hw z).symm
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [((isCompact_Icc.prod isCompact_Icc).image
        f.continuous).isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (hw1 y hy).symm
  obtain ⟨g, ⟨-, hg⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨w, hwc⟩
    (f (-1 / 2, u)) _ (Circle.exp_arg _)
  have hg : ∀ x, Circle.exp (g x) = w x := congrFun hg
  have h3 : g (f (-1 / 2, u)) - c (-1 / 2) = g (f (1 / 2, v)) - c (1 / 2) :=
    Circle.apply_eq_apply_of_exp_eq
      (⟨fun z => g (f z) - c z.1.1, by fun_prop⟩ : C(↥(Ioo (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1), ℝ))
      (fun z z' => by simp [Circle.exp_sub, hg, hw]) ⟨(-1 / 2, u), by norm_num, hu⟩
      ⟨(1 / 2, v), by norm_num, hv⟩
  rw [hc0 _ le_rfl, hc1 _ le_rfl] at h3
  -- the map runs through the middle line
  obtain ⟨z, hz, hgz⟩ := hZ.intermediate_value h1 h2 g.continuous.continuousOn
    (show g (f (-1 / 2, u)) + Real.pi ∈ _ from ⟨by linarith, by linarith⟩)
  have h4 : w z = Circle.exp Real.pi := by
    rw [← hg, hgz, Circle.exp_add, hg, hw ⟨(-1 / 2, u), by norm_num, hu⟩, hc0 _ le_rfl,
      Circle.exp_zero, one_mul]
  obtain ⟨z, hz', rfl⟩ : z ∈ f '' (Icc (-1 / 2) (1 / 2) ×ˢ Icc 0 1) := by
    by_contra h
    exact Circle.exp_pi_ne_one (h4.symm.trans (hw1 z h))
  have h5 : c z.1 = (z.1 + 1 / 2) * (2 * Real.pi) := by
    simp only [c, min_eq_right (by linarith [hz'.1.2] : z.1 + 1 / 2 ≤ 1),
      max_eq_right (by linarith [hz'.1.1] : 0 ≤ z.1 + 1 / 2)]
  rw [hw ⟨z, ⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩, hz'.2⟩, h5, Circle.exp_eq_exp] at h4
  obtain ⟨m, hm⟩ := h4
  have h6 : z.1 = m := by
    refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
    linear_combination hm
  have h7 : m = 0 := by
    have h8 : |(m : ℝ)| < 1 := h6 ▸ abs_lt.2 ⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h8)
  refine h0 _ hz'.2 ?_
  rwa [show ((0 : ℝ), z.2) = z from Prod.ext (by simp [h6, h7]) rfl]

end StatementNotions.OpenModuli
