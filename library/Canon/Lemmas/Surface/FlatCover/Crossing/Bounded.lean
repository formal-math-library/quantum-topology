/-
No deck transformation is horizontally long by every length.
-/
import Canon.Lemmas.Surface.FlatCover.Segments
import Canon.Lemmas.Surface.FlatCover.Crossing.Spread
import Canon.Lemmas.Surface.FlatCover.Crossing.Tails
import Mathlib.Data.Fintype.Sum

/-!
# The length of a deck transformation is bounded

Let `γ` separate the vertical leaves through both ends of a long piece of a horizontal leaf `l`.
All vertical leaves in between meet the translates of a compact path from a point `y` to `γ • y`,
and one translate only meets the leaves of a short piece of `l`.  So near either end `l` crosses
two consecutive translates of a fixed separated vertical leaf `m`.  The relation which such
crossings induce on `m` preserves distances, so it is a translation by some `τ ≠ 0`, and `l`,
`γ • l` and two translates of `m` bound a rectangle of height `|τ|` and great width, which
minimality forbids.

The facts on leaves are hypotheses of the lemmas, with their names in the assembly.

* `Surface.FlatCover.exists_crossings`: the crossings with consecutive translates.
* `Surface.FlatCover.exists_not_long`: the bound.
-/

open Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
  [ContinuousConstSMul G X] [PathConnectedSpace X]

/-- The standing facts on leaves of the structure which the bound uses: crossing leaves have
two sides, leaves are equal once they meet, horizontal segments between two vertical leaves have
one length, compact sets have finitely many translates on a leaf, and almost all points of a
horizontal leaf lie on complete vertical leaves. -/
structure LeafFacts (D : FlatCover G X) : Prop where
  sides : ∀ l m, D.IsHSeg l univ → D.IsVSeg m univ → ∀ t u t₁ t₂, l t = m u → t₁ < t → t < t₂ →
    Disjoint (connectedComponentIn (range m)ᶜ (l t₁)) (connectedComponentIn (range m)ᶜ (l t₂)) ∧
      (l t₁ ∈ (range m)ᶜ ∧ l t₂ ∈ (range m)ᶜ) ∧
      (range m ⊆ closure (connectedComponentIn (range m)ᶜ (l t₁)) ∧
        range m ⊆ closure (connectedComponentIn (range m)ᶜ (l t₂))) ∧
      (range m)ᶜ ⊆ connectedComponentIn (range m)ᶜ (l t₁) ∪ connectedComponentIn (range m)ᶜ (l t₂)
  range_eq : ∀ m m', D.IsVSeg m univ → D.IsVSeg m' univ → (range m ∩ range m').Nonempty →
    range m = range m'
  dist_eq : ∀ m m' g g' a b a' b', D.IsVSeg m univ → D.IsVSeg m' univ →
    D.IsHSeg g (uIcc a b) → D.IsHSeg g' (uIcc a' b') → g a ∈ range m → g b ∈ range m' →
    g' a' ∈ range m → g' b' ∈ range m' → |b - a| = |b' - a'|
  finite_meet : ∀ (γ : G) m C, ¬ IsOfFinOrder γ → D.IsVSeg m univ → IsCompact C →
    {k : ℤ | ((γ ^ k • ·) '' C ∩ range m).Nonempty}.Finite
  countable_incomplete : ∀ l, D.IsHSeg l univ →
    {s : ℝ | ¬ ∃ m, D.IsVSeg m univ ∧ m 0 = l s}.Countable

/-- A compact path from `y` to `γ • y` with finitely many horizontal pieces such that, up to
countably many leaves, every vertical leaf through the path meets a piece. -/
structure Band (D : FlatCover G X) (γ : G) where
  K : Set X
  y : X
  n : ℕ
  piece : Fin n → ℝ → X
  len : Fin n → ℝ
  exceptional : Set (Set X)
  countable_exceptional : exceptional.Countable
  isCompact : IsCompact K
  isPreconnected : IsPreconnected K
  mem : y ∈ K
  smul_mem : γ • y ∈ K
  isHSeg : ∀ i, D.IsHSeg (piece i) (Icc 0 (len i))
  meet : ∀ m, D.IsVSeg m univ → (range m ∩ K).Nonempty →
    range m ∈ exceptional ∨ ∃ i, ∃ x ∈ Icc (0 : ℝ) (len i), piece i x ∈ range m

variable {D : FlatCover G X} {γ : G}

omit [ContinuousConstSMul G X] [PathConnectedSpace X] in
/-- A separating deck transformation has infinite order. -/
theorem Separates.not_isOfFinOrder {A : Set X} (h : Separates γ A) : ¬ IsOfFinOrder γ := by
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, e⟩
  exact h.pow_ne_one hn.ne' e

/-- The tails of a separating deck transformation beside a leaf. -/
theorem LeafFacts.exists_tails (F : LeafFacts D) {m : ℝ → X} (hm : D.IsVSeg m univ)
    (h : Separates γ (range m)) {K : Set X} (hKc : IsCompact K) (hK : IsPreconnected K) {y : X}
    (hy : y ∈ K) (hy' : γ • y ∈ K) :
    ∃ (N : ℕ) (p q : X), connectedComponentIn (range m)ᶜ p ∩ connectedComponentIn (range m)ᶜ q = ∅ ∧
      (∀ k : ℤ, (N : ℤ) ≤ k → (γ ^ k • ·) '' K ⊆ connectedComponentIn (range m)ᶜ p) ∧
      ∀ k : ℤ, k ≤ -(N : ℤ) → (γ ^ k • ·) '' K ⊆ connectedComponentIn (range m)ᶜ q :=
  h.exists_tails (fun C hC => F.finite_meet γ m C h.not_isOfFinOrder hm hC) hKc hK hy hy'

omit [ContinuousConstSMul G X] [PathConnectedSpace X] in
/-- **Nesting.** Of two vertical leaves crossing `l` at `t ≠ s` the far side of the first lies,
with the leaf, on the side of `l t` of the second. -/
theorem LeafFacts.far_subset (F : LeafFacts D) {l m m' : ℝ → X} (hl : D.IsHSeg l univ)
    (hm : D.IsVSeg m univ) (hm' : D.IsVSeg m' univ) {s t t' : ℝ} (e : m 0 = l s) (et : m' 0 = l t)
    (hst : (t' - t) * (s - t) < 0) :
    connectedComponentIn (range m')ᶜ (l t') ∪ range m' ⊆ connectedComponentIn (range m)ᶜ (l t) ∧
      Disjoint (connectedComponentIn (range m')ᶜ (l t')) (connectedComponentIn (range m')ᶜ (l s)) ∧
      l t' ∈ (range m')ᶜ ∧ l s ∈ (range m')ᶜ ∧
      (range m')ᶜ ⊆ connectedComponentIn (range m')ᶜ (l t') ∪
        connectedComponentIn (range m')ᶜ (l s) := by
  have hts : t ≠ s := fun h => by subst h; simp at hst
  have ht : l t ∈ (range m)ᶜ := by
    rcases hts.lt_or_gt with h | h
    · exact (F.sides l m hl hm s 0 t (s + 1) e.symm h (lt_add_one s)).2.1.1
    · exact (F.sides l m hl hm s 0 (s - 1) t e.symm (sub_one_lt s) h).2.1.2
  obtain ⟨hd, ⟨hms, hmt⟩, hcl, hu⟩ :
      Disjoint (connectedComponentIn (range m')ᶜ (l t')) (connectedComponentIn (range m')ᶜ (l s)) ∧
        (l s ∈ (range m')ᶜ ∧ l t' ∈ (range m')ᶜ) ∧
        range m' ⊆ closure (connectedComponentIn (range m')ᶜ (l t')) ∧
        (range m')ᶜ ⊆ connectedComponentIn (range m')ᶜ (l t') ∪
          connectedComponentIn (range m')ᶜ (l s) := by
    rcases hts.lt_or_gt with h | h
    · obtain ⟨hd, ⟨h₁, h₂⟩, ⟨hc, -⟩, hu⟩ :=
        F.sides l m' hl hm' t 0 t' s et.symm (by nlinarith) h
      exact ⟨hd, ⟨h₂, h₁⟩, hc, hu⟩
    · obtain ⟨hd, ⟨h₁, h₂⟩, ⟨-, hc⟩, hu⟩ :=
        F.sides l m' hl hm' t 0 s t' et.symm h (by nlinarith)
      exact ⟨hd.symm, ⟨h₁, h₂⟩, hc, by rwa [union_comm]⟩
  have hdisj : Disjoint (range m) (range m') := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    exact fun hne => ht ((F.range_eq m m' hm hm' hne).symm ▸ ⟨0, et⟩)
  have hmem : range m ⊆ connectedComponentIn (range m')ᶜ (l s) :=
    (isPreconnected_range (continuousOn_univ.1 hm.continuousOn)).subset_connectedComponentIn
      ⟨0, e⟩ fun w hw => disjoint_left.1 hdisj hw
  refine ⟨?_, hd, hmt, hms, hu⟩
  refine (isPreconnected_connectedComponentIn.subset_closure subset_union_left
    (union_subset subset_closure hcl)).subset_connectedComponentIn (.inr ⟨0, et⟩) ?_
  rintro z (hz | hz) hzm
  · exact disjoint_left.1 hd hz (hmem hzm)
  · exact disjoint_left.1 hdisj hzm hz

/-- An outer side of a separated leaf holds a tail. -/
theorem LeafFacts.exists_tail_far (F : LeafFacts D) {l m m' : ℝ → X}
    (hl : D.IsHSeg l univ) (hm : D.IsVSeg m univ) (hm' : D.IsVSeg m' univ) {s t t' : ℝ}
    (e : m 0 = l s) (et : m' 0 = l t) (hst : (t' - t) * (s - t) < 0)
    (hsep : Separates γ (range m')) {K : Set X} (hKc : IsCompact K) (hK : IsPreconnected K) {y : X}
    (hy : y ∈ K) (hy' : γ • y ∈ K) :
    ∃ N : ℕ, (∀ k : ℤ, (N : ℤ) ≤ k →
        (γ ^ k • ·) '' K ⊆ connectedComponentIn (range m)ᶜ (l t)) ∨
      ∀ k : ℤ, k ≤ -(N : ℤ) → (γ ^ k • ·) '' K ⊆ connectedComponentIn (range m)ᶜ (l t) := by
  obtain ⟨hsub, -, -, -, hu⟩ := F.far_subset hl hm hm' e et hst
  obtain ⟨N, p, q, hpq, hp, hq⟩ := F.exists_tails hm' hsep hKc hK hy hy'
  have hp0 := hp N le_rfl ⟨y, hy, rfl⟩
  have hq0 := hq (-N : ℤ) le_rfl ⟨y, hy, rfl⟩
  refine ⟨N, ?_⟩
  rcases hu (connectedComponentIn_subset _ _ hp0) with h | h
  · left
    intro k hk
    refine (hp k hk).trans (Subset.trans ?_ (subset_union_left.trans hsub))
    rw [connectedComponentIn_eq hp0, ← connectedComponentIn_eq h]
  · rcases hu (connectedComponentIn_subset _ _ hq0) with h' | h'
    · right
      intro k hk
      refine (hq k hk).trans (Subset.trans ?_ (subset_union_left.trans hsub))
      rw [connectedComponentIn_eq hq0, ← connectedComponentIn_eq h']
    · exfalso
      have e1 : connectedComponentIn (range m')ᶜ p = connectedComponentIn (range m')ᶜ q := by
        rw [connectedComponentIn_eq hp0, ← connectedComponentIn_eq h, connectedComponentIn_eq hq0,
          ← connectedComponentIn_eq h']
      exact (eq_empty_iff_forall_notMem.1 hpq) _ ⟨hp0, e1 ▸ hp0⟩

/-- A vertical leaf between two separated ones meets a translate of the band. -/
theorem LeafFacts.exists_meet (F : LeafFacts D) (B : Band D γ) {l m₀ m₁ m : ℝ → X} {a s : ℝ}
    (hs : s ∈ Ioo 0 a) (hl : D.IsHSeg l univ) (h₀ : D.IsVSeg m₀ univ) (h₁ : D.IsVSeg m₁ univ)
    (hm : D.IsVSeg m univ) (e₀ : m₀ 0 = l 0) (e₁ : m₁ 0 = l a) (e : m 0 = l s)
    (s₀ : Separates γ (range m₀)) (s₁ : Separates γ (range m₁)) :
    ∃ k : ℤ, ((γ ^ k • ·) '' B.K ∩ range m).Nonempty := by
  by_contra hne
  push Not at hne
  obtain ⟨hd, -, -, -⟩ := F.sides l m hl hm s 0 0 a e.symm hs.1 hs.2
  obtain ⟨N₀, hk₀⟩ := F.exists_tail_far hl hm h₀ e e₀ (t' := -1) (by nlinarith [hs.1]) s₀
    B.isCompact B.isPreconnected B.mem B.smul_mem
  obtain ⟨N₁, hk₁⟩ := F.exists_tail_far hl hm h₁ e e₁ (t' := a + 1) (by nlinarith [hs.2]) s₁
    B.isCompact B.isPreconnected B.mem B.smul_mem
  obtain ⟨k₀, hk₀⟩ : ∃ k, (γ ^ k • ·) '' B.K ⊆ connectedComponentIn (range m)ᶜ (l 0) :=
    hk₀.elim (fun h => ⟨_, h _ le_rfl⟩) fun h => ⟨_, h _ le_rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k, (γ ^ k • ·) '' B.K ⊆ connectedComponentIn (range m)ᶜ (l a) :=
    hk₁.elim (fun h => ⟨_, h _ le_rfl⟩) fun h => ⟨_, h _ le_rfl⟩
  -- all the translates are in one connected set off `m`
  have hU : IsPreconnected (⋃ k : ℤ, (γ ^ k • ·) '' B.K) :=
    IsPreconnected.iUnion_of_chain
      (fun k => B.isPreconnected.image _ (continuous_const_smul _).continuousOn) fun k =>
      ⟨γ ^ (k + 1) • B.y, ⟨γ • B.y, B.smul_mem, by simp [zpow_add_one, mul_smul]⟩,
        ⟨B.y, B.mem, by simp [Order.succ_eq_add_one]⟩⟩
  have hmem : ∀ k : ℤ, γ ^ k • B.y ∈ ⋃ k : ℤ, (γ ^ k • ·) '' B.K := fun k =>
    mem_iUnion_of_mem k ⟨B.y, B.mem, rfl⟩
  have hsub := hU.subset_connectedComponentIn (F := (range m)ᶜ) (hmem k₀) fun z hz hzm => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    exact (eq_empty_iff_forall_notMem.1 (hne k) z) ⟨hk, hzm⟩
  have h1 := hsub (hmem k₁)
  rw [← connectedComponentIn_eq (hk₀ ⟨B.y, B.mem, rfl⟩)] at h1
  exact hd.le_bot ⟨h1, hk₁ ⟨B.y, B.mem, rfl⟩⟩

/-- **Crossings near both ends.** In every block of length greater than a constant between two
separated leaves a horizontal leaf crosses two consecutive translates of a separated vertical
leaf, and the three consecutive ones. -/
theorem LeafFacts.exists_crossings (F : LeafFacts D) (B : Band D γ) {m : ℝ → X}
    (hm : D.IsVSeg m univ) (h : Separates γ (range m)) :
    ∃ c > 0, ∀ (l m₀ m₁ : ℝ → X) (a : ℝ), D.IsHSeg l univ → D.IsVSeg m₀ univ → D.IsVSeg m₁ univ →
      m₀ 0 = l 0 → m₁ 0 = l a → Separates γ (range m₀) → Separates γ (range m₁) →
      ∀ b, 0 ≤ b → b + c ≤ a → ∃ j : ℤ, ∀ i : ℤ, 0 ≤ i → i ≤ 2 →
        ∃ s ∈ Icc b (b + c), l s ∈ (γ ^ (j + i) • ·) '' range m := by
  obtain ⟨N, p, q, hpq, hp, hq⟩ := F.exists_tails hm h B.isCompact B.isPreconnected B.mem B.smul_mem
  set M := 2 * N + 3
  set d := ∑ i, max (B.len i) 0
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ => le_max_right _ _
  refine ⟨((M + 1) * B.n : ℕ) * d + 1, by positivity, ?_⟩
  intro l m₀ m₁ a hl h₀ h₁ e₀ e₁ s₀ s₁ b hb hba
  set c : ℝ := ((M + 1) * B.n : ℕ) * d + 1
  have hc0 : 0 < c := by positivity
  -- the generic points, and the leaves of the exceptional ranges
  set E₁ := {s : ℝ | ¬ ∃ m, D.IsVSeg m univ ∧ m 0 = l s}
  let E₂ := ⋃ p ∈ (univ : Set ℤ) ×ˢ B.exceptional, {s : ℝ | l s ∈ (γ ^ p.1 • ·) '' p.2 ∧
    ∃ m, D.IsVSeg m univ ∧ (γ ^ p.1 • ·) '' p.2 = range m}
  have hE : (E₁ ∪ E₂).Countable := by
    refine (F.countable_incomplete l hl).union
      ((countable_univ.prod B.countable_exceptional).biUnion fun pr _ => ?_)
    refine Set.Subsingleton.countable fun s ⟨hs, m', hm', he⟩ t ⟨ht, _⟩ => ?_
    rw [he] at hs ht
    obtain ⟨u, hu⟩ := hs
    have hu' : D.IsVSeg (fun v => m' (v + u)) univ := hm'.comp_add_const u (mapsTo_univ _ _)
    rcases lt_trichotomy s t with hst | hst | hst
    · exact absurd ht (F.sides l _ hl hm' s u (s - 1) t hu.symm (by linarith) hst).2.1.2
    · exact hst
    · exact absurd ht (F.sides l _ hl hm' s u t (s + 1) hu.symm hst (by linarith)).2.1.1
  -- two translates far apart
  obtain ⟨sA, hsA, mA, hmA, eA, kA, hkA, sB, hsB, mB, hmB, eB, kB, hkB, hAB⟩ :
      ∃ sA ∈ Ioo b (b + c), ∃ mA, D.IsVSeg mA univ ∧ mA 0 = l sA ∧ ∃ kA : ℤ,
        ((γ ^ kA • ·) '' B.K ∩ range mA).Nonempty ∧ ∃ sB ∈ Ioo b (b + c), ∃ mB,
          D.IsVSeg mB univ ∧ mB 0 = l sB ∧ ∃ kB : ℤ,
            ((γ ^ kB • ·) '' B.K ∩ range mB).Nonempty ∧ (M : ℤ) < kB - kA := by
    by_contra hcon
    push Not at hcon
    let A : ℤ × Fin B.n → Set ℝ := fun ki =>
      {s | ∃ m', D.IsVSeg m' univ ∧ m' 0 = l s ∧
        ∃ x ∈ Icc (0 : ℝ) (B.len ki.2), γ ^ ki.1 • B.piece ki.2 x ∈ range m'}
    have hA : ∀ ki, ∀ s ∈ A ki, ∀ t ∈ A ki, |s - t| ≤ d := by
      rintro ki s ⟨m', hm', em', x, hx, hxm⟩ t ⟨m'', hm'', em'', x', hx', hxm'⟩
      have := F.dist_eq m' m'' l (fun x => γ ^ ki.1 • B.piece ki.2 x) s t x x' hm' hm''
        (hl.mono (subset_univ _))
        (((B.isHSeg ki.2).mono (uIcc_subset_Icc hx hx')).smul _)
        (em' ▸ ⟨0, rfl⟩) (em'' ▸ ⟨0, rfl⟩) hxm hxm'
      rw [abs_sub_comm, this]
      exact (abs_le.2 ⟨by linarith [hx.2, hx'.1], by linarith [hx.1, hx'.2]⟩).trans
        ((le_max_left _ 0).trans (Finset.single_le_sum
          (f := fun i => max (B.len i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ ki.2)))
    have hmeet : ∀ s ∈ Ioo b (b + c), s ∉ E₁ ∪ E₂ → ∃ k i, s ∈ A (k, i) ∧
        ∃ m', D.IsVSeg m' univ ∧ m' 0 = l s ∧ ((γ ^ k • ·) '' B.K ∩ range m').Nonempty := by
      intro s hs hsE
      obtain ⟨m', hm', em'⟩ := not_not.1 fun h => hsE (.inl h)
      obtain ⟨k, hk⟩ := F.exists_meet B (s := s) (a := a) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        hl h₀ h₁ hm' e₀ e₁ em' s₀ s₁
      obtain ⟨_, ⟨z, hz, rfl⟩, hzm⟩ := id hk
      have hback : range (fun t => γ ^ (-k) • m' t) = (γ ^ (-k) • ·) '' range m' := by
        rw [← range_comp]; rfl
      rcases B.meet _ (hm'.smul (γ ^ (-k))) ⟨z, hback ▸ ⟨γ ^ k • z, hzm, by simp⟩, hz⟩ with
        hex | ⟨i, x, hx, hxm⟩
      · refine absurd (.inr (mem_biUnion (mk_mem_prod (mem_univ k) hex) ⟨?_, m', hm', ?_⟩)) hsE
        · rw [hback, image_image]
          exact ⟨m' 0, ⟨0, rfl⟩, by simp [em']⟩
        · rw [hback, image_image]
          simp
      · rw [hback] at hxm
        obtain ⟨w, hw, hwx⟩ := hxm
        refine ⟨k, i, ⟨m', hm', em', x, hx, ?_⟩, m', hm', em', hk⟩
        have : γ ^ k • B.piece i x = w := by rw [← hwx]; simp
        rwa [this]
    -- all indices lie in one window
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℤ, ∀ s ∈ Ioo b (b + c), s ∉ E₁ ∪ E₂ → ∀ k i, s ∈ A (k, i) →
        (∃ m', D.IsVSeg m' univ ∧ m' 0 = l s ∧ ((γ ^ k • ·) '' B.K ∩ range m').Nonempty) →
          k₀ ≤ k ∧ k ≤ k₀ + M := by
      let S := {k : ℤ | ∃ s ∈ Ioo b (b + c), ∃ m', D.IsVSeg m' univ ∧ m' 0 = l s ∧
        ((γ ^ k • ·) '' B.K ∩ range m').Nonempty}
      have hS : ∀ k ∈ S, ∀ k' ∈ S, k' - k ≤ M := by
        rintro k ⟨s, hs, m', hm', em', hk⟩ k' ⟨s', hs', m'', hm'', em'', hk'⟩
        exact hcon s hs m' hm' em' k hk s' hs' m'' hm'' em'' k' hk'
      rcases S.eq_empty_or_nonempty with h0 | ⟨k, hk⟩
      · exact ⟨0, fun s hs _ k i _ hk => absurd (show k ∈ S from ⟨s, hs, hk⟩) (by simp [h0])⟩
      obtain ⟨k₀, hk₀, hmin⟩ := Int.exists_least_of_bdd
        (P := fun j => j ∈ S) ⟨k - M, fun j hj => by linarith [hS j hj k hk]⟩ ⟨k, hk⟩
      exact ⟨k₀, fun s hs _ j i _ hj => ⟨hmin j ⟨s, hs, hj⟩, by
        linarith [hS k₀ hk₀ j ⟨s, hs, hj⟩]⟩⟩
    have hlen := sub_le_card_mul_of_subset (ι := Fin (M + 1) × Fin B.n) hd
      (A := fun ji => A (k₀ + (ji.1 : ℕ), ji.2)) (fun ji => hA _) hE (a := b) (b := b + c)
      fun s hs => by
        by_cases hsE : s ∈ E₁ ∪ E₂
        · exact .inl hsE
        obtain ⟨k, i, hsA, hk⟩ := hmeet s hs hsE
        obtain ⟨h1, h2⟩ := hk₀ s hs hsE k i hsA hk
        refine .inr (mem_iUnion.2 ⟨(⟨(k - k₀).toNat, by omega⟩, i), ?_⟩)
        show s ∈ A (k₀ + ((k - k₀).toNat : ℕ), i)
        rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel]
    simp only [Fintype.card_prod, Fintype.card_fin, add_sub_cancel_left] at hlen
    simp only [c] at hlen
    linarith
  -- a translate of `m` between them is crossed
  refine ⟨kA + N, fun i hi0 hi2 => ?_⟩
  set j := kA + N + i
  set f := Homeomorph.smul (γ ^ j) (α := X)
  set Am := (γ ^ j • ·) '' range m
  have hAm : Am = range fun t => γ ^ j • m t := (range_comp _ _).symm
  by_contra hno
  push Not at hno
  have side : ∀ (s k : _) (m' : ℝ → X) (z : X), s ∈ Ioo b (b + c) → D.IsVSeg m' univ → m' 0 = l s →
      ((γ ^ k • ·) '' B.K ∩ range m').Nonempty →
      (γ ^ (k - j) • ·) '' B.K ⊆ connectedComponentIn (range m)ᶜ z →
      l s ∈ f '' connectedComponentIn (range m)ᶜ z := by
    intro s k m' z hs hm' es hk hz
    obtain ⟨_, ⟨x, hx, rfl⟩, hxm⟩ := hk
    have hzmem := hz ⟨x, hx, rfl⟩
    have hzc := connectedComponentIn_subset _ _ hzmem
    rw [connectedComponentIn_eq hzmem, Homeomorph.image_connectedComponentIn f hzc]
    have e1 : f (γ ^ (k - j) • x) = γ ^ k • x := by
      show γ ^ j • γ ^ (k - j) • x = γ ^ k • x
      rw [smul_smul, ← zpow_add, add_sub_cancel]
    rw [e1, image_compl_eq f.bijective, show f '' range m = Am from rfl]
    refine (isPreconnected_range (continuousOn_univ.1 hm'.continuousOn)).subset_connectedComponentIn
      (F := Amᶜ) hxm ?_ (es ▸ ⟨0, rfl⟩)
    intro w hw hwA
    rw [hAm] at hwA
    have := F.range_eq m' _ hm' (hm.smul _) ⟨w, hw, hwA⟩
    exact hno s (Ioo_subset_Icc_self hs) (hAm ▸ this ▸ es ▸ ⟨0, rfl⟩)
  have hA' := side sA kA mA q hsA hmA eA hkA (hq _ (by omega))
  have hB' := side sB kB mB p hsB hmB eB hkB (hp _ (by omega))
  have hconn : IsPreconnected (l '' uIcc sA sB) :=
    isPreconnected_uIcc.image _ (hl.mono (subset_univ _)).continuousOn
  have hsub := hconn.subset_connectedComponentIn (F := Amᶜ) (mem_image_of_mem l left_mem_uIcc)
    (by
      rintro _ ⟨s, hs, rfl⟩ hsA'
      exact hno s (uIcc_subset_Icc (Ioo_subset_Icc_self hsA) (Ioo_subset_Icc_self hsB) hs) hsA')
    (mem_image_of_mem l right_mem_uIcc)
  have hcomp : ∀ {z w}, w ∈ f '' connectedComponentIn (range m)ᶜ z →
      connectedComponentIn Amᶜ w = f '' connectedComponentIn (range m)ᶜ z := by
    rintro z _ ⟨w, hw, rfl⟩
    rw [connectedComponentIn_eq hw,
      Homeomorph.image_connectedComponentIn f (connectedComponentIn_subset _ _ hw),
      image_compl_eq f.bijective]
    rfl
  rw [hcomp hA'] at hsub
  obtain ⟨u, hu, hue⟩ := hsub
  obtain ⟨v, hv, hve⟩ := hB'
  rw [← f.injective (hve.trans hue.symm)] at hu
  exact (eq_empty_iff_forall_notMem.1 hpq) v ⟨hv, hu⟩

/-- The pairs of points of `m` and of `γ • m` on one horizontal leaf. -/
def crossPairs (D : FlatCover G X) (γ : G) (m : ℝ → X) : Set (ℝ × ℝ) :=
  {p | ∃ l, D.IsHSeg l univ ∧ m p.1 ∈ range l ∧ γ • m p.2 ∈ range l}

omit [ContinuousConstSMul G X] [PathConnectedSpace X] in
/-- A horizontal leaf crossing two consecutive translates gives a pair. -/
theorem mem_crossPairs {l m : ℝ → X} (hl : D.IsHSeg l univ) {j : ℤ} {s t x y : ℝ}
    (hx : l s = γ ^ j • m x) (hy : l t = γ ^ (j + 1) • m y) : (x, y) ∈ D.crossPairs γ m := by
  refine ⟨fun u => γ ^ (-j) • l u, hl.smul _, ⟨s, by simp [hx]⟩, ⟨t, ?_⟩⟩
  simp only [hy, smul_smul, ← zpow_add, neg_add_cancel_left, zpow_one]

/-- **The bound.** A deck transformation is not long by every length. -/
theorem exists_not_long (F : LeafFacts D) (B : Band D γ)
    (hInv : D.NoInvariantLeaf)
    (hrange : ∀ l l', D.IsHSeg l univ → D.IsHSeg l' univ → (range l ∩ range l').Nonempty →
      range l = range l')
    (hdistV : ∀ l l' g g' a b a' b', D.IsHSeg l univ → D.IsHSeg l' univ →
      D.IsVSeg g (uIcc a b) → D.IsVSeg g' (uIcc a' b') → g a ∈ range l → g b ∈ range l' →
      g' a' ∈ range l → g' b' ∈ range l' → |b - a| = |b' - a'|)
    (hwidth : ∀ ε > 0, ∃ W, ∀ l l' m m' (s t s' t' x y x' y' : ℝ), D.IsHSeg l univ →
      D.IsHSeg l' univ → D.IsVSeg m univ → D.IsVSeg m' univ → l s = m x → l t = m' y →
      l' s' = m x' → l' t' = m' y' → |x' - x| = ε → |t - s| ≤ W)
    (hgen : ∀ H, 0 ≤ H → D.HLong γ H → ∃ l m₀ m₁ a, H ≤ a ∧ D.IsHSeg l univ ∧ D.IsVSeg m₀ univ ∧
      D.IsVSeg m₁ univ ∧ m₀ 0 = l 0 ∧ m₁ 0 = l a ∧ Separates γ (range m₀) ∧
      Separates γ (range m₁)) :
    ∃ H, ¬ D.HLong γ H := by
  by_contra hcon
  push Not at hcon
  obtain ⟨-, m, -, -, -, -, hm, -, -, -, hsep, -⟩ := hgen 0 le_rfl (hcon 0)
  have hfin : ∀ {k : ℤ}, γ ^ k = 1 → k = 0 := fun {k} hk => by
    by_contra h0
    exact hsep.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2 ⟨k, h0, hk⟩)
  -- a horizontal leaf is not invariant, so it meets the translates at different heights
  have hmove : ∀ l, D.IsHSeg l univ → ∀ (j k : ℤ) (x : ℝ) (s t : ℝ), l s = γ ^ j • m x →
      l t = γ ^ k • m x → j = k := by
    intro l hl j k x s t hs ht
    by_contra hjk
    have h1 : (γ ^ (k - j) • ·) '' range l = range l := by
      rw [← range_comp]
      refine hrange _ l (hl.smul _) hl ⟨l t, ⟨s, ?_⟩, ⟨t, rfl⟩⟩
      simp [hs, ht, smul_smul, ← zpow_add]
    exact (hInv l hl).2 (γ ^ (k - j)) (fun h => hjk (by have := hfin h; omega)) h1
  have hR : ∀ p ∈ D.crossPairs γ m, ∀ q ∈ D.crossPairs γ m, |p.2 - q.2| = |p.1 - q.1| := by
    rintro ⟨x, y⟩ ⟨l, hl, hx, hy⟩ ⟨x', y'⟩ ⟨l', hl', hx', hy'⟩
    exact (hdistV l' l m (fun u => γ • m u) x' x y' y hl' hl (hm.mono (subset_univ _))
      ((hm.mono (subset_univ _)).smul γ) hx' hx hy' hy).symm
  obtain ⟨c, hc, hcr⟩ := F.exists_crossings B hm hsep
  -- the translation
  obtain ⟨l₀, a₀, b₀, A₀, hA₀, hl₀, h₀, h₁, e₀, e₁, t₀, t₁⟩ := hgen c hc.le (hcon c)
  obtain ⟨j₀, hj₀⟩ := hcr l₀ a₀ b₀ A₀ hl₀ h₀ h₁ e₀ e₁ t₀ t₁ 0 le_rfl (by linarith)
  obtain ⟨s₀, -, _, ⟨u, rfl⟩, hu⟩ := hj₀ 0 le_rfl (by norm_num)
  obtain ⟨s₁, -, _, ⟨v, rfl⟩, hv⟩ := hj₀ 1 (by norm_num) (by norm_num)
  obtain ⟨s₂, -, _, ⟨w, rfl⟩, hw⟩ := hj₀ 2 (by norm_num) le_rfl
  simp only [add_zero] at hu hv hw
  have huv := mem_crossPairs (γ := γ) hl₀ hu.symm hv.symm
  have hvw := mem_crossPairs (γ := γ) hl₀ (j := j₀ + 1) hv.symm
    (show l₀ s₂ = _ by rw [← hw, add_assoc, one_add_one_eq_two])
  have hwu : w ≠ u := fun h => by
    have := hmove l₀ hl₀ j₀ (j₀ + 2) u s₀ s₂ hu.symm (h ▸ hw.symm)
    omega
  have hτ : v - u ≠ 0 := fun h => by
    have := hmove l₀ hl₀ j₀ (j₀ + 1) u s₀ s₁ hu.symm ((sub_eq_zero.1 h) ▸ hv.symm)
    omega
  obtain ⟨W, hW⟩ := hwidth |v - u| (abs_pos.2 hτ)
  -- a long piece gives a wide rectangle of that height
  obtain ⟨l, n₀, n₁, a, ha, hl, h₀', h₁', e₀', e₁', t₀', t₁'⟩ :=
    hgen (2 * c + |W| + 1) (by positivity) (hcon _)
  have ha' : c ≤ a := by linarith [abs_nonneg W]
  obtain ⟨j, hj⟩ := hcr l n₀ n₁ a hl h₀' h₁' e₀' e₁' t₀' t₁' 0 le_rfl (by linarith)
  obtain ⟨i, hi⟩ := hcr l n₀ n₁ a hl h₀' h₁' e₀' e₁' t₀' t₁' (a - c) (by linarith) (by linarith)
  obtain ⟨σ, -, _, ⟨x, rfl⟩, hx⟩ := hj 0 le_rfl (by norm_num)
  obtain ⟨σ', hσ', _, ⟨x', rfl⟩, hx'⟩ := hj 1 (by norm_num) (by norm_num)
  obtain ⟨ρ, -, _, ⟨y, rfl⟩, hy⟩ := hi 0 le_rfl (by norm_num)
  obtain ⟨ρ', hρ', _, ⟨y', rfl⟩, hy'⟩ := hi 1 (by norm_num) (by norm_num)
  simp only [add_zero] at hx hx' hy hy'
  have hxx := sub_eq_sub_of_isometric hR huv hvw hwu (mem_crossPairs (γ := γ) hl hx.symm hx'.symm)
  have := hW l (fun t => γ • l t) (fun t => γ ^ (j + 1) • m t) (fun t => γ ^ (i + 1) • m t) σ' ρ' σ ρ
    x' y' x y hl (hl.smul γ) (hm.smul _) (hm.smul _) hx'.symm hy'.symm
    (by simp only [← hx, smul_smul, ← zpow_one_add, add_comm])
    (by simp only [← hy, smul_smul, ← zpow_one_add, add_comm])
    (by rw [abs_sub_comm, hxx])
  linarith [le_abs_self (ρ' - σ'), le_abs_self W, hσ'.2, hρ'.1]

end Surface.FlatCover
