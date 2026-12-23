/-
The turn of the ends of a deck transformation for a general notion of a long interval.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Turn

/-!
# The turn for a general notion of length

Let a horizontal leaf be given and call some of its intervals long, so that all intervals of some
length are long and long intervals stay long when their left end moves a little to the right.
If no two separated vertical leaves are a long interval apart, there is a point of the leaf such
that every vertical leaf before it, and every one a long interval after it, has both ends of the
deck transformation on the side of that point.

* `StandardForms.CurveGraph.exists_turn_of`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
  {D : FlatCover G X} {γ : G} {l : ℝ → X}

/-- **The turn.** If no two separated vertical leaves are a long interval apart along the leaf,
some point has both ends beside it for all vertical leaves before it and for those a long interval
after it. -/
theorem exists_turn_of (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    (Long : ℝ → ℝ → Prop) {R : ℝ} (hR : ∀ x x', x + R ≤ x' → Long x x')
    (hopen : ∀ x x', Long x x' → ∃ x'' > x, ∀ z ∈ Ioo x x'', Long z x')
    (hno : ∀ x x' m m', D.IsVSeg m univ → m 0 = l x → Separates γ (range m) → D.IsVSeg m' univ →
      m' 0 = l x' → Separates γ (range m') → Long x x' → False) :
    ∃ u, ∀ x m, D.IsVSeg m univ → m 0 = l x → x < u ∨ (u < x ∧ Long u x) →
      EndsBeside γ (range m) (l u) := by
  -- the sides of the leaf through `l x`
  have hside : ∀ {x m}, D.IsVSeg m univ → m 0 = l x →
      IsSidePair (range m) (connectedComponentIn (range m)ᶜ (l (x + 1)))
        (connectedComponentIn (range m)ᶜ (l (x - 1))) ∧
      (∀ u, x < u → connectedComponentIn (range m)ᶜ (l (x + 1)) =
        connectedComponentIn (range m)ᶜ (l u)) ∧
      ∀ u, u < x → connectedComponentIn (range m)ᶜ (l (x - 1)) =
        connectedComponentIn (range m)ᶜ (l u) := fun {x m} hm he => by
    obtain ⟨h, hf, hb⟩ := cross_sides P hm ordConnected_univ hl (t := x) (mem_univ (x - 1))
      (mem_univ (x + 1)) (by linarith) (by linarith) ⟨0, he⟩
    exact ⟨h, fun u hu => connectedComponentIn_eq (hf u (mem_univ u) hu),
      fun u hu => connectedComponentIn_eq (hb u (mem_univ u) hu)⟩
  have hmem : ∀ {x m}, D.IsVSeg m univ → m 0 = l x →
      l (x + 1) ∈ connectedComponentIn (range m)ᶜ (l (x + 1)) ∧
      l (x - 1) ∈ connectedComponentIn (range m)ᶜ (l (x - 1)) := fun {x m} hm he => by
    obtain ⟨-, hf, hb⟩ := cross_sides P hm ordConnected_univ hl (t := x) (mem_univ (x - 1))
      (mem_univ (x + 1)) (by linarith) (by linarith) ⟨0, he⟩
    exact ⟨hf _ (mem_univ _) (lt_add_one x), hb _ (mem_univ _) (by linarith)⟩
  have hcases : ∀ {x m}, D.IsVSeg m univ → m 0 = l x → Separates γ (range m) ∨
      EndsBeside γ (range m) (l (x + 1)) ∨ EndsBeside γ (range m) (l (x - 1)) := fun hm he =>
    separates_or_endsBeside_side P.rotate (isHSeg_rotate_univ.2 hm) hγ (hside hm he).1
      (hmem hm he).1 (hmem hm he).2
  -- forward ends stay forward further back, backward ones further on
  have hnest : ∀ {x x' m m'}, D.IsVSeg m univ → m 0 = l x → D.IsVSeg m' univ → m' 0 = l x' →
      x < x' → (EndsBeside γ (range m') (l (x' + 1)) → EndsBeside γ (range m) (l (x + 1))) ∧
        (EndsBeside γ (range m) (l (x - 1)) → EndsBeside γ (range m') (l (x' - 1))) :=
    fun {x x' m m'} hm he hm' he' hlt => by
      obtain ⟨h1, h2⟩ := up_subset_up P.rotate (isHSeg_rotate_univ.2 hm)
        (isHSeg_rotate_univ.2 hm') ordConnected_univ (isVSeg_rotate.2 hl) (t := x) (t' := x')
        (t₁ := x - 1) (t₂ := x' + 1) (mem_univ _) (mem_univ _) (by linarith) hlt (by linarith)
        ⟨0, he⟩ ⟨0, he'⟩
      exact ⟨fun hb => hb.mono ((subset_union_left.trans h1).trans
          ((hside hm he).2.1 _ (by linarith)).symm.subset),
        fun hb => hb.mono ((subset_union_left.trans h2).trans
          ((hside hm' he').2.2 _ (by linarith)).symm.subset)⟩
  set F := {x | ∃ m, D.IsVSeg m univ ∧ m 0 = l x ∧ EndsBeside γ (range m) (l (x + 1))}
  have hne : F.Nonempty := by
    by_contra hF
    obtain ⟨c, hc⟩ : ∃ c, ∀ x < c, ∀ m, D.IsVSeg m univ → m 0 = l x →
        EndsBeside γ (range m) (l (x - 1)) := by
      by_cases hS : ∃ x m, D.IsVSeg m univ ∧ m 0 = l x ∧ Separates γ (range m)
      · obtain ⟨x₀, m₀, hm₀, he₀, hs₀⟩ := hS
        exact ⟨x₀ - R, fun x hx m hm he => (hcases hm he).elim
          (fun h => (hno _ _ _ _ hm he h hm₀ he₀ hs₀ (hR _ _ (by linarith))).elim)
          fun h => h.resolve_left fun h' => hF ⟨x, m, hm, he, h'⟩⟩
      · exact ⟨0, fun x _ m hm he => (hcases hm he).elim (fun h => absurd ⟨x, m, hm, he, h⟩ hS)
          fun h => h.resolve_left fun h' => hF ⟨x, m, hm, he, h'⟩⟩
    refine not_forall_endsBeside_forward P hγ (hl.comp_const_sub 0 (mapsTo_univ _ _)) (-c)
      fun x hx m hm he => ?_
    have := hc (-x) (by linarith) m hm (by simpa using he)
    simpa [sub_eq_add_neg, add_comm, neg_add_rev] using this
  have hbdd : BddAbove F := by
    by_contra hF
    refine not_forall_endsBeside_forward P hγ hl 0 fun x _ m hm he => ?_
    obtain ⟨x', ⟨m', hm', he', hb'⟩, hlt⟩ := not_bddAbove_iff.1 hF x
    exact (hnest hm he hm' he' hlt).1 hb'
  refine ⟨sSup F, fun x m hm he hx => ?_⟩
  rcases hx.symm with ⟨h, hlong⟩ | h
  · -- farther on
    have hb : EndsBeside γ (range m) (l (x - 1)) := by
      rcases hcases hm he with hs | hf | hb
      · exfalso
        obtain ⟨x'', hx'', hL⟩ := hopen _ _ hlong
        obtain ⟨x', hx', m', hm', he'⟩ :=
          hl.exists_complete (lt_min hx'' h) (subset_univ _)
        rcases hcases hm' he' with hs' | hf' | hb'
        · exact hno _ _ _ _ hm' he' hs' hm he hs (hL x' ⟨hx'.1, hx'.2.trans_le (min_le_left _ _)⟩)
        · exact hx'.1.not_ge (le_csSup hbdd ⟨m', hm', he', hf'⟩)
        · exact not_endsBeside_of_separates P.rotate (isHSeg_rotate_univ.2 hm) hγ hs _
            ((hnest hm' he' hm he (hx'.2.trans_le (min_le_right _ _))).2 hb')
      · exact absurd (le_csSup hbdd ⟨m, hm, he, hf⟩) (by linarith)
      · exact hb
    exact hb.mono ((hside hm he).2.2 _ (by linarith)).subset
  · -- farther back
    obtain ⟨x', ⟨m', hm', he', hb'⟩, hlt⟩ := exists_lt_of_lt_csSup hne h
    exact ((hnest hm he hm' he' hlt).1 hb').mono ((hside hm he).2.1 _ (by linarith)).subset

end StandardForms.CurveGraph
