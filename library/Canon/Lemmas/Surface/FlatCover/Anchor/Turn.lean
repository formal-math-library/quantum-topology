/-
The point where the ends of a deck transformation turn along a leaf.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.Leaves
import Canon.Lemmas.Surface.FlatCover.CompleteLeaves

/-!
# The turn along a horizontal leaf

Vertical leaves far out along a horizontal leaf miss a given compact set, so a deck
transformation cannot have both ends beyond all of them.  Hence, unless the transformation is
horizontally long by `ε`, there is a point of the leaf such that every vertical leaf at distance
more than `ε` from it along the leaf has both ends on the side of that point.

* `Surface.FlatCover.IsHSeg.exists_complete`: complete transverse leaves are dense.
* `Surface.FlatCover.exists_disjoint_far`: far vertical leaves miss a compact set.
* `Surface.FlatCover.exists_turn`: the turn.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [T2Space X]
  {D : FlatCover G X} {γ : G} {g l p : ℝ → X} {s : Set ℝ}

/-- In every interval of a horizontal segment some point lies on a complete vertical leaf. -/
theorem IsHSeg.exists_complete (hg : D.IsHSeg g s) {a b : ℝ} (hab : a < b) (hs : Ioo a b ⊆ s) :
    ∃ t ∈ Ioo a b, ∃ m, D.IsVSeg m univ ∧ m 0 = g t := by
  by_contra! h
  have hsub : Ioo a b ⊆ {t ∈ s | ¬ ∃ m, D.IsVSeg m univ ∧ m 0 = g t} := fun t ht =>
    ⟨hs ht, fun ⟨m, hm, he⟩ => h t ht m hm he⟩
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.1 (hg.countable_not_complete.mono hsub))

/-- In every interval of a vertical segment some point lies on a complete horizontal leaf. -/
theorem IsVSeg.exists_complete (hg : D.IsVSeg g s) {a b : ℝ} (hab : a < b) (hs : Ioo a b ⊆ s) :
    ∃ t ∈ Ioo a b, ∃ l, D.IsHSeg l univ ∧ l 0 = g t := by
  by_contra! h
  have hsub : Ioo a b ⊆ {t ∈ s | ¬ ∃ l, D.IsHSeg l univ ∧ l 0 = g t} := fun t ht =>
    ⟨hs ht, fun ⟨l, hl, he⟩ => h t ht l hl he⟩
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.1 (hg.countable_not_complete.mono hsub))

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]

omit [ContinuousConstSMul G X] in
/-- **Far vertical leaves miss compact sets.** -/
theorem exists_disjoint_far (P : D.IsIrreducible) (hp : D.IsHSeg p univ) {K : Set X}
    (hK : IsCompact K) :
    ∃ R : ℝ, ∀ x, R < |x| → ∀ m, D.IsVSeg m univ → p x ∈ range m → Disjoint (range m) K := by
  refine hK.induction_on (p := fun S => ∃ R : ℝ, ∀ x, R < |x| → ∀ m, D.IsVSeg m univ →
    p x ∈ range m → Disjoint (range m) S) ⟨0, fun _ _ _ _ _ => disjoint_empty _⟩
    (fun S T hST ⟨R, hR⟩ => ⟨R, fun x hx m hm he => (hR x hx m hm he).mono_right hST⟩)
    (fun S T ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', fun x hx m hm he => disjoint_union_right.2
      ⟨hR x ((le_max_left _ _).trans_lt hx) m hm he,
        hR' x ((le_max_right _ _).trans_lt hx) m hm he⟩⟩) fun z _ => ?_
  obtain ⟨U, hU, n, v, a, b, _, hv, hcross⟩ := exists_nhds_transversal (D := D.rotate) z
  -- on one transversal the leaves through `p x` and `p x'` are as far apart as `x` and `x'`
  have hb : ∀ i, ∃ R : ℝ, ∀ x m, D.IsVSeg m univ → p x ∈ range m →
      (∃ u ∈ Ioo (a i) (b i), v i u ∈ range m) → |x| ≤ R := fun i => by
    by_cases h : ∃ x m, D.IsVSeg m univ ∧ p x ∈ range m ∧ ∃ u ∈ Ioo (a i) (b i), v i u ∈ range m
    · obtain ⟨x₀, m₀, hm₀, he₀, u₀, hu₀, hv₀⟩ := h
      refine ⟨|x₀| + (b i - a i), fun x m hm he ⟨u, hu, hvu⟩ => ?_⟩
      have := vdist_eq P.rotate (isHSeg_rotate_univ.2 hm₀) (isHSeg_rotate_univ.2 hm)
        (g := p) (g' := v i) (a := x₀) (b := x) (a' := u₀) (b' := u)
        (isVSeg_rotate.2 (hp.mono (subset_univ _)))
        ((hv i).mono (ordConnected_Ioo.uIcc_subset hu₀ hu)) he₀ he hv₀ hvu
      linarith [abs_sub_abs_le_abs_sub x x₀, abs_lt.2 (show -(b i - a i) < u - u₀ ∧
        u - u₀ < b i - a i from ⟨by linarith [hu.1, hu₀.2], by linarith [hu.2, hu₀.1]⟩)]
    · exact ⟨0, fun x m hm he hu => absurd ⟨x, m, hm, he, hu⟩ h⟩
  choose R hR using hb
  obtain ⟨M, hM⟩ := (finite_range R).bddAbove
  refine ⟨U ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin, M,
    fun x hx m hm he => Set.disjoint_left.2 ?_⟩
  rintro _ ⟨t, rfl⟩ ⟨hy, -⟩
  obtain ⟨i, u, hu, t₀, -, e⟩ := hcross m (isHSeg_rotate_univ.2 hm) t hy
  linarith [hR i x m hm he ⟨u, hu, t₀, e⟩, hM (mem_range_self i)]

/-- **Not all ends are forward.** The two ends are not beyond all vertical leaves which cross a
horizontal leaf far out on one side. -/
theorem not_forall_endsBeside_forward (P : D.IsIrreducible) (hγ : ¬ IsOfFinOrder γ)
    (hp : D.IsHSeg p univ) (c : ℝ) :
    ¬ ∀ x > c, ∀ m, D.IsVSeg m univ → m 0 = p x → EndsBeside γ (range m) (p (x + 1)) := by
  intro hall
  let π := PathConnectedSpace.somePath (p 0) (γ • p 0)
  obtain ⟨R, hR⟩ := exists_disjoint_far P hp (isCompact_range π.continuous)
  obtain ⟨x, hx, m, hm, he⟩ := hp.exists_complete (lt_add_one (max (max c R) 0)) (subset_univ _)
  obtain ⟨⟨hxc, hxR⟩, hx0⟩ : (c < x ∧ R < x) ∧ 0 < x :=
    ⟨max_lt_iff.1 (max_lt_iff.1 hx.1).1, (max_lt_iff.1 hx.1).2⟩
  obtain ⟨h, hfwd, hback⟩ := cross_sides P hm ordConnected_univ hp (t := x) (mem_univ (x - 1))
    (mem_univ (x + 1)) (by linarith) (by linarith) ⟨0, he⟩
  have hdm := hR x (hxR.trans_le (le_abs_self x)) m hm ⟨0, he⟩
  have hp0 : p 0 ∈ connectedComponentIn (range m)ᶜ (p (x - 1)) := hback 0 (mem_univ _) hx0
  have hπ : γ • p 0 ∈ connectedComponentIn (range m)ᶜ (p (x - 1)) :=
    h.symm.subset_of_mem (isPreconnected_range π.continuous) hdm.symm ⟨0, π.source⟩ hp0
      ⟨1, π.target⟩
  have hm' := isHSeg_rotate_univ.2 hm
  have hd : Disjoint ((γ • ·) '' range m) (range m) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty, ← range_comp]
    intro hne
    exact (P.noInvariantLeaf_rotate m hm').2 γ (fun e => hγ (e ▸ IsOfFinOrder.one))
      ((range_comp _ _).symm.trans ((hm'.smul γ).range_eq hm' hne))
  have hx1 : p (x + 1) ∈ connectedComponentIn (range m)ᶜ (p (x + 1)) :=
    hfwd _ (mem_univ _) (lt_add_one x)
  have hends := fun z => (endsBeside_iff_endsIn P.rotate hm' hγ h hx1 z).1 (hall x hxc m hm he)
  exact Set.disjoint_left.1 (h.disjoint_image_outer hd (fun z => (hends z).1)
    fun z => (hends z).2).2.2 ⟨p 0, hp0, rfl⟩ hπ

/-- **The turn.** Unless `γ` is horizontally long by `ε`, there is a point of the leaf beside
which all vertical leaves farther than `ε` along it have both ends. -/
theorem exists_turn (P : D.IsIrreducible) (hl : D.IsHSeg l univ) (hγ : ¬ IsOfFinOrder γ)
    {ε : ℝ} (hε : 0 < ε) (hno : ¬ D.HLong γ ε) :
    ∃ u, ∀ x m, D.IsVSeg m univ → m 0 = l x → ε < |x - u| → EndsBeside γ (range m) (l u) := by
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
  have hlong : ∀ {x x' m m'}, D.IsVSeg m univ → m 0 = l x → Separates γ (range m) →
      D.IsVSeg m' univ → m' 0 = l x' → Separates γ (range m') → x + ε ≤ x' → False :=
    fun {x x' m m'} hm he hs hm' he' hs' hlt =>
      hno ⟨fun t => l (t + x), x' - x, m, m', by linarith,
        hl.comp_add_const x (mapsTo_univ _ _), hm, hm', by simpa using he, by simpa using he',
        hs, hs'⟩
  set F := {x | ∃ m, D.IsVSeg m univ ∧ m 0 = l x ∧ EndsBeside γ (range m) (l (x + 1))}
  have hne : F.Nonempty := by
    by_contra hF
    obtain ⟨c, hc⟩ : ∃ c, ∀ x < c, ∀ m, D.IsVSeg m univ → m 0 = l x →
        EndsBeside γ (range m) (l (x - 1)) := by
      by_cases hS : ∃ x m, D.IsVSeg m univ ∧ m 0 = l x ∧ Separates γ (range m)
      · obtain ⟨x₀, m₀, hm₀, he₀, hs₀⟩ := hS
        exact ⟨x₀ - ε, fun x hx m hm he => (hcases hm he).elim
          (fun h => (hlong hm he h hm₀ he₀ hs₀ (by linarith)).elim)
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
  rcases lt_abs.1 hx with h | h
  · -- farther on
    have hb : EndsBeside γ (range m) (l (x - 1)) := by
      rcases hcases hm he with hs | hf | hb
      · exfalso
        obtain ⟨x', hx', m', hm', he'⟩ :=
          hl.exists_complete (show sSup F < x - ε by linarith) (subset_univ _)
        rcases hcases hm' he' with hs' | hf' | hb'
        · exact hlong hm' he' hs' hm he hs (by linarith [hx'.2])
        · exact hx'.1.not_ge (le_csSup hbdd ⟨m', hm', he', hf'⟩)
        · exact not_endsBeside_of_separates P.rotate (isHSeg_rotate_univ.2 hm) hγ hs _
            ((hnest hm' he' hm he (by linarith [hx'.2])).2 hb')
      · exact absurd (le_csSup hbdd ⟨m, hm, he, hf⟩) (by linarith)
      · exact hb
    exact hb.mono ((hside hm he).2.2 _ (by linarith)).subset
  · -- farther back
    obtain ⟨x', ⟨m', hm', he', hb'⟩, hlt⟩ :=
      exists_lt_of_lt_csSup hne (show x < sSup F by linarith)
    exact ((hnest hm he hm' he' hlt).1 hb').mono ((hside hm he).2.1 _ (by linarith)).subset

end Surface.FlatCover
