import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.IdealGluing.EdgeWalk
import Canon.Other.Proofs.Lemmas.Topology.TileContinuation

/-!
# The stars of placed tetrahedra

At an interior point the star is one tetrahedron, at a point of a face two, at a point of an edge
the tetrahedra of a cycle. In each case the star is finite, covers a neighbourhood of the point,
and induces the stars of the points nearby.

## Main results

* `Canon.IdealGluing.finite_tileStar`
* `Canon.IdealGluing.starSystem`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.IdealGluing

open UpperHalfSpace3 IdealTetrahedron

variable {ι : Type*} {D : IdealGluing ι} {G : Type*} [Group G] [MulAction G UpperHalfSpace3]
  {p : ι → Fin 4 → G}

/-- The star at an interior point. -/
theorem tileStar_eq_singleton {t : G × ι} {x : UpperHalfSpace3}
    (hpos : ∀ b, D.tileCoord t x b ≠ 0) : D.tileStar p x t = {t} := by
  refine Set.ext fun t' => ⟨fun h => ?_, fun h => ?_⟩
  swap
  · rw [Set.mem_singleton_iff.1 h]
    exact mem_tileStar_self x t
  rcases h.cases_head with h | ⟨c, ⟨a, -, ha, -⟩, -⟩
  · exact h.symm
  · exact absurd ha (hpos a)

/-- The star at a point of a face. -/
theorem tileStar_eq_pair (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι}
    {x : UpperHalfSpace3} (ht : x ∈ D.tile t) {a : Fin 4} (ha : D.tileCoord t x a = 0)
    (hpos : ∀ b, b ≠ a → D.tileCoord t x b ≠ 0) :
    D.tileStar p x t = {t, D.neighbourTile p t a} := by
  refine Set.ext fun t' => ⟨fun h => ?_, ?_⟩
  · induction h with
    | refl => exact mem_insert _ _
    | @tail u v _ hc ih =>
      obtain ⟨b, -, hb, rfl⟩ := hc
      rcases ih with rfl | rfl
      · have : b = a := by_contra fun hne => hpos b hne hb
        exact this ▸ mem_insert_of_mem _ rfl
      · obtain ⟨c, rfl⟩ := (D.perm t.2 a).surjective b
        rw [tileCoord_neighbourTile_of_zero hD hp ha] at hb
        have : c = a := by_contra fun hne => hpos c hne hb
        subst this
        exact Or.inl (neighbourTile_neighbourTile hD hp t c)
  · rintro (rfl | rfl)
    exacts [mem_tileStar_self x _, Relation.ReflTransGen.single ⟨a, ht, ha, rfl⟩]

variable (D p) in
/-- The placed tetrahedron met after `n` crossings round an edge. -/
def walkTile (F : Flag ι) (γ : G) (n : ℕ) : G × ι :=
  (γ * D.cycleElt p F n, (D.next^[n] F).1)

variable (D p) in
/-- A point on the open edge of a flag of a walk. -/
def OnEdge (F : Flag ι) (γ : G) (x : UpperHalfSpace3) (n : ℕ) : Prop :=
  x ∈ D.tile (D.walkTile p F γ n) ∧ ∀ b, D.tileCoord (D.walkTile p F γ n) x b = 0 ↔
    b = (D.next^[n] F).2 2 ∨ b = (D.next^[n] F).2 3

omit [MulAction G UpperHalfSpace3] in
/-- A step of a walk crosses the face to leave by. -/
theorem walkTile_succ (F : Flag ι) (γ : G) (n : ℕ) : D.walkTile p F γ (n + 1) =
    D.neighbourTile p (D.walkTile p F γ n) ((D.next^[n] F).2 3) := by
  simp only [walkTile, neighbourTile, Function.iterate_succ_apply', cycleElt, mul_assoc]
  rfl

theorem OnEdge.succ (hD : D.IsMatched) (hp : D.IsGauge p) {F : Flag ι} {γ : G}
    {x : UpperHalfSpace3} {n : ℕ} (h : D.OnEdge p F γ x n) : D.OnEdge p F γ x (n + 1) := by
  obtain ⟨hx, hzero⟩ := h
  have ha := (hzero _).2 (Or.inr rfl)
  refine ⟨?_, fun b => ?_⟩
  · rw [walkTile_succ]
    exact Cross.mem hD hp ⟨_, hx, ha, rfl⟩
  · obtain ⟨c, rfl⟩ := (D.perm (D.next^[n] F).1 ((D.next^[n] F).2 3)).surjective b
    rw [Function.iterate_succ_apply', next_two, next_three, walkTile_succ,
      (D.perm _ _).injective.eq_iff, (D.perm _ _).injective.eq_iff,
      show D.perm (D.next^[n] F).1 ((D.next^[n] F).2 3) =
        D.perm (D.walkTile p F γ n).2 ((D.next^[n] F).2 3) from rfl,
      tileCoord_neighbourTile_of_zero hD hp ha, hzero]
    exact or_comm

omit [MulAction G UpperHalfSpace3] in
theorem IsEdgeCycle.walkTile_period {F : Flag ι} {m : ℕ} (h : D.IsEdgeCycle p F m) (γ : G) :
    D.walkTile p F γ m = D.walkTile p F γ 0 := by
  simp [walkTile, h.iterate_eq, h.cycleElt_eq, cycleElt]

/-- A point on the edge at one place of a cycle is on it at every place. -/
theorem OnEdge.all (hD : D.IsMatched) (hp : D.IsGauge p) {F : Flag ι} {γ : G}
    {x : UpperHalfSpace3} {m n₀ : ℕ} (hF : D.IsEdgeCycle p F m) (hn₀ : n₀ ≤ m)
    (h : D.OnEdge p F γ x n₀) (n : ℕ) : D.OnEdge p F γ x n := by
  have up : ∀ a, D.OnEdge p F γ x a → ∀ k, D.OnEdge p F γ x (a + k) := by
    intro a ha k
    induction k with
    | zero => exact ha
    | succ k ih => exact ih.succ hD hp
  have hm : D.OnEdge p F γ x m := Nat.add_sub_cancel' hn₀ ▸ up n₀ h (m - n₀)
  have h0 : D.OnEdge p F γ x 0 := by
    obtain ⟨h1, h2⟩ := hm
    rw [hF.walkTile_period] at h1 h2
    rw [hF.iterate_eq] at h2
    exact ⟨h1, h2⟩
  simpa using up 0 h0 n

/-- The star at a point of an edge consists of the tetrahedra of its cycle. -/
theorem tileStar_eq_walk (hD : D.IsMatched) (hp : D.IsGauge p) {F : Flag ι} {γ : G}
    {x : UpperHalfSpace3} {m n₀ : ℕ} (hF : D.IsEdgeCycle p F m) (hn₀ : n₀ < m)
    (hall : ∀ n, D.OnEdge p F γ x n) :
    D.tileStar p x (D.walkTile p F γ n₀) = D.walkTile p F γ '' Iio m := by
  have hchain : ∀ n, D.walkTile p F γ n ∈ D.tileStar p x (D.walkTile p F γ 0) := by
    intro n
    induction n with
    | zero => exact mem_tileStar_self x _
    | succ n ih =>
      exact ih.tail ⟨_, (hall n).1, ((hall n).2 _).2 (Or.inr rfl), walkTile_succ F γ n⟩
  refine subset_antisymm (fun t h => ?_) ?_
  · induction h with
    | refl => exact ⟨n₀, hn₀, rfl⟩
    | @tail u v _ hc ih =>
      obtain ⟨n, hn, rfl⟩ := ih
      obtain ⟨b, -, hb, rfl⟩ := hc
      rcases ((hall n).2 b).1 hb with rfl | rfl
      · obtain ⟨k, hk, hkn, hkF⟩ : ∃ k, k < m ∧
            D.walkTile p F γ (k + 1) = D.walkTile p F γ n ∧ D.next^[k + 1] F = D.next^[n] F := by
          rcases n with _ | k
          · exact ⟨m - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h => by simp [h] at hn)
              one_pos, by rw [Nat.sub_add_cancel (Nat.one_le_of_lt hn), hF.walkTile_period],
              by rw [Nat.sub_add_cancel (Nat.one_le_of_lt hn), hF.iterate_eq]; rfl⟩
          · exact ⟨k, Nat.lt_of_succ_lt hn, rfl, rfl⟩
        refine ⟨k, hk, ?_⟩
        rw [← hkn, ← hkF, Function.iterate_succ_apply', next_two, walkTile_succ]
        exact (neighbourTile_neighbourTile hD hp (D.walkTile p F γ k) _).symm
      · rw [← walkTile_succ]
        rcases (Nat.succ_le_of_lt hn).eq_or_lt with h' | h'
        · exact ⟨0, lt_of_le_of_lt (Nat.zero_le n) hn,
            by rw [show n + 1 = m from h', hF.walkTile_period]⟩
        · exact ⟨n + 1, h', rfl⟩
  · rintro _ ⟨n, -, rfl⟩
    exact (tileStar_symm hD hp (hchain n₀)).trans (hchain n)

/-- A point is in the interior, on a face or on an edge of a placed tetrahedron. -/
theorem tile_point_cases (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι} {x : UpperHalfSpace3}
    (ht : x ∈ D.tile t) : (∀ b, D.tileCoord t x b ≠ 0) ∨
      (∃ a, D.tileCoord t x a = 0 ∧ ∀ b, b ≠ a → D.tileCoord t x b ≠ 0) ∨
      ∃ F m γ n₀, D.IsEdgeCycle p F m ∧ n₀ < m ∧ D.walkTile p F γ n₀ = t ∧
        ∀ n, D.OnEdge p F γ x n := by
  obtain ⟨k, l, hkl, hk, hl⟩ := exists_two_pos hD ht
  by_cases h1 : ∀ b, D.tileCoord t x b ≠ 0
  · exact Or.inl h1
  push Not at h1
  obtain ⟨a, ha⟩ := h1
  by_cases h2 : ∀ b, b ≠ a → D.tileCoord t x b ≠ 0
  · exact Or.inr (Or.inl ⟨a, ha, h2⟩)
  push Not at h2
  obtain ⟨c, hca, hc⟩ := h2
  obtain ⟨F, m, n₀, hF, hn₀, hi, hedge⟩ := hp.exists_cycle t.2 k l hkl
  refine Or.inr (Or.inr ⟨F, m, t.1 * (D.cycleElt p F n₀)⁻¹, n₀, hF, hn₀, ?_, ?_⟩)
  · simp [walkTile, hi, mul_assoc]
  have hwalk : D.walkTile p F (t.1 * (D.cycleElt p F n₀)⁻¹) n₀ = t := by
    simp [walkTile, hi, mul_assoc]
  have hne : ∀ b, D.tileCoord t x b = 0 → b ≠ k ∧ b ≠ l := fun b hb =>
    ⟨fun e => hk.ne' (e ▸ hb), fun e => hl.ne' (e ▸ hb)⟩
  have hfour : ∀ k l a c b : Fin 4, k ≠ l → c ≠ a → a ≠ k → a ≠ l → c ≠ k → c ≠ l →
      b ≠ k → b ≠ l → b = a ∨ b = c := by decide
  set τ := (D.next^[n₀] F).2
  have hτ : ∀ j : Fin 4, j ≠ 0 → j ≠ 1 → τ j ≠ k ∧ τ j ≠ l := by
    intro j h0 h1
    rcases hedge with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> rw [← e0, ← e1]
    exacts [⟨τ.injective.ne h0, τ.injective.ne h1⟩, ⟨τ.injective.ne h1, τ.injective.ne h0⟩]
  have hzero : ∀ b, D.tileCoord t x b = 0 ↔ b = τ 2 ∨ b = τ 3 := by
    intro b
    constructor
    · intro hb
      exact hfour k l (τ 2) (τ 3) b hkl (τ.injective.ne (by decide))
        (hτ 2 (by decide) (by decide)).1 (hτ 2 (by decide) (by decide)).2
        (hτ 3 (by decide) (by decide)).1 (hτ 3 (by decide) (by decide)).2 (hne b hb).1 (hne b hb).2
    · intro hb
      have hb' : b ≠ k ∧ b ≠ l := by
        rcases hb with rfl | rfl
        exacts [hτ 2 (by decide) (by decide), hτ 3 (by decide) (by decide)]
      rcases hfour k l a c b hkl hca (hne a ha).1 (hne a ha).2 (hne c hc).1 (hne c hc).2
        hb'.1 hb'.2 with rfl | rfl
      exacts [ha, hc]
  exact OnEdge.all hD hp hF hn₀.le ⟨by rw [hwalk]; exact ht, fun b => by rw [hwalk]; exact hzero b⟩

/-- The stars are finite. -/
theorem finite_tileStar (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι} {x : UpperHalfSpace3}
    (ht : x ∈ D.tile t) : (D.tileStar p x t).Finite := by
  rcases tile_point_cases hD hp ht with h | ⟨a, ha, h⟩ | ⟨F, m, γ, n₀, hF, hn₀, hw, hall⟩
  · rw [tileStar_eq_singleton h]; exact finite_singleton t
  · rw [tileStar_eq_pair hD hp ht ha h]; exact toFinite _
  · rw [← hw, tileStar_eq_walk hD hp hF hn₀ hall]; exact (finite_Iio m).image _

/-- Rays of a cycle next to each other are independent over the reals. -/
theorem eq_zero_of_edgeDir_combination (hD : D.IsMatched) (F : Flag ι) (n : ℕ) {a b : ℝ}
    (h : (a : ℂ) * D.edgeDir F n + b * D.edgeDir F (n + 1) = 0) : a = 0 ∧ b = 0 := by
  have hz := edgeDir_succ_div hD F n
  have him := flagRatio_im_ne_zero hD (D.next^[n] F)
  have hne : D.edgeDir F n ≠ 0 := fun h0 => him (by rw [← hz, h0]; simp)
  have h' : (a : ℂ) + b * D.flagRatio (D.next^[n] F) = 0 := by
    rw [← hz]
    field_simp
    linear_combination h
  have hb : b = 0 := by
    have := congrArg Complex.im h'
    simpa [him] using this
  exact ⟨by simpa [hb] using h', hb⟩

variable [IsIsometricSMul G UpperHalfSpace3]

/-- Near a point the coordinates that do not vanish there stay positive. -/
theorem eventually_pos {x : UpperHalfSpace3} {S : Set (G × ι)} (hS : S.Finite)
    (hx : ∀ t ∈ S, x ∈ D.tile t) : ∀ᶠ y in 𝓝 x, ∀ t ∈ S, ∀ b,
      D.tileCoord t x b ≠ 0 → 0 < D.tileCoord t y b := by
  refine (eventually_all_finite hS).2 fun t ht => eventually_all.2 fun b => ?_
  by_cases hb : D.tileCoord t x b = 0
  · exact Eventually.of_forall fun y h => absurd hb h
  · filter_upwards [(continuous_tileCoord t b).continuousAt.eventually
      (lt_mem_nhds ((hx t ht b).lt_of_ne (Ne.symm hb)))] with y hy _
    exact hy

/-- A star covers a neighbourhood of its point. -/
theorem eventually_mem_tileStar (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι}
    {x : UpperHalfSpace3} (ht : x ∈ D.tile t) :
    ∀ᶠ y in 𝓝 x, ∃ t' ∈ D.tileStar p x t, y ∈ D.tile t' := by
  filter_upwards [eventually_pos (finite_tileStar hD hp ht)
    fun t' h => mem_of_mem_tileStar hD hp ht h] with y hy
  rcases tile_point_cases hD hp ht with h | ⟨a, ha, h⟩ | ⟨F, m, γ, n₀, hF, hn₀, hw, hall⟩
  · exact ⟨t, mem_tileStar_self x t, fun b => (hy t (mem_tileStar_self x t) b (h b)).le⟩
  · by_cases hya : 0 ≤ D.tileCoord t y a
    · refine ⟨t, mem_tileStar_self x t, fun b => ?_⟩
      by_cases hb : b = a
      · exact hb ▸ hya
      · exact (hy t (mem_tileStar_self x t) b (h b hb)).le
    · have hmem : D.neighbourTile p t a ∈ D.tileStar p x t :=
        Relation.ReflTransGen.single ⟨a, ht, ha, rfl⟩
      refine ⟨_, hmem, fun b => ?_⟩
      obtain ⟨c, rfl⟩ := (D.perm t.2 a).surjective b
      by_cases hc : c = a
      · subst hc
        rw [tileCoord_neighbourTile_opposite hD hp]
        nlinarith [hD.opposite t.2 c]
      · refine (hy _ hmem _ ?_).le
        rw [tileCoord_neighbourTile_of_zero hD hp ha]
        exact h c hc
  · obtain ⟨n, hn, α, β, hα, hβ, heq⟩ :=
      exists_mem_sector (hF.isTurning hD) (D.frameValue F γ y)
    have hstar : D.walkTile p F γ n ∈ D.tileStar p x t := by
      rw [← hw, tileStar_eq_walk hD hp hF hn₀ hall]; exact ⟨n, hn, rfl⟩
    refine ⟨_, hstar, fun b => ?_⟩
    rw [frameValue_eq hD hp F γ n] at heq
    obtain ⟨h3, h2⟩ := eq_zero_of_edgeDir_combination hD F n
      (a := D.tileCoord (D.walkTile p F γ n) y ((D.next^[n] F).2 3) - α)
      (b := D.tileCoord (D.walkTile p F γ n) y ((D.next^[n] F).2 2) - β)
      (by unfold walkTile; push_cast; linear_combination heq)
    by_cases hb : D.tileCoord (D.walkTile p F γ n) x b = 0
    · rcases ((hall n).2 b).1 hb with rfl | rfl <;> linarith
    · exact (hy _ hstar b hb).le

/-- Two members of a star that share a nearby point are in one star there. -/
theorem eventually_linked (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι}
    {x : UpperHalfSpace3} (ht : x ∈ D.tile t) : ∀ᶠ y in 𝓝 x, ∀ t' ∈ D.tileStar p x t,
      ∀ t'' ∈ D.tileStar p x t, y ∈ D.tile t' → y ∈ D.tile t'' →
        t'' ∈ D.tileStar p y t' := by
  filter_upwards [eventually_pos (finite_tileStar hD hp ht)
    fun t' h => mem_of_mem_tileStar hD hp ht h] with y hy
  intro t' ht' t'' ht'' hy' hy''
  rcases tile_point_cases hD hp ht with h | ⟨a, ha, h⟩ | ⟨F, m, γ, n₀, hF, hn₀, hw, hall⟩
  · rw [tileStar_eq_singleton h] at ht' ht''
    rw [ht', ht'']
    exact mem_tileStar_self y t
  · rw [tileStar_eq_pair hD hp ht ha h] at ht' ht''
    rcases ht' with rfl | rfl <;> rcases ht'' with rfl | rfl
    · exact mem_tileStar_self y _
    · exact Relation.ReflTransGen.single ⟨a, hy', tileCoord_eq_zero_of_mem hD hp hy' hy'', rfl⟩
    · exact tileStar_symm hD hp (Relation.ReflTransGen.single
        ⟨a, hy'', tileCoord_eq_zero_of_mem hD hp hy'' hy', rfl⟩)
    · exact mem_tileStar_self y _
  · have hstar : D.tileStar p x t = D.walkTile p F γ '' Iio m := by
      rw [← hw, tileStar_eq_walk hD hp hF hn₀ hall]
    rw [hstar] at ht' ht'' hy
    obtain ⟨r, hr, rfl⟩ := ht'
    obtain ⟨s, hs, rfl⟩ := ht''
    suffices key : ∀ r < m, ∀ s < m, r < s → y ∈ D.tile (D.walkTile p F γ r) →
        y ∈ D.tile (D.walkTile p F γ s) →
        D.walkTile p F γ s ∈ D.tileStar p y (D.walkTile p F γ r) by
      rcases lt_trichotomy r s with h | rfl | h
      · exact key r hr s hs h hy' hy''
      · exact mem_tileStar_self y _
      · exact tileStar_symm hD hp (key s hs r hr h hy'' hy')
    clear r hr s hs hy' hy''
    intro r hr s hs hrs hy' hy''
    have e1 := frameValue_eq hD hp F γ r y
    have e2 := frameValue_eq hD hp F γ s y
    rw [e1] at e2
    by_cases hzero : D.frameValue F γ y = 0
    · have hcoord : ∀ n, D.tileCoord (D.walkTile p F γ n) y ((D.next^[n] F).2 3) = 0 ∧
          D.tileCoord (D.walkTile p F γ n) y ((D.next^[n] F).2 2) = 0 := fun n =>
        eq_zero_of_edgeDir_combination hD F n ((frameValue_eq hD hp F γ n y).symm.trans hzero)
      obtain ⟨d, rfl⟩ : ∃ d, s = r + d := ⟨s - r, (Nat.add_sub_cancel' hrs.le).symm⟩
      clear e2 hrs hy''
      induction d with
      | zero => exact mem_tileStar_self y _
      | succ d ih =>
        refine (ih (by omega)).tail ?_
        refine ⟨_, fun b => ?_, (hcoord (r + d)).1, walkTile_succ F γ (r + d)⟩
        by_cases hb : D.tileCoord (D.walkTile p F γ (r + d)) x b = 0
        · rcases ((hall _).2 b).1 hb with rfl | rfl
          exacts [(hcoord _).2.ge, (hcoord _).1.ge]
        · exact (hy _ ⟨r + d, by simp; omega, rfl⟩ b hb).le
    · rcases sector_overlap (hF.isTurning hD) hrs hs (hy' _) (hy' _) (hy'' _) (hy'' _) e2
        (e1 ▸ hzero) with ⟨rfl, h0, -⟩ | ⟨rfl, hm, -, h0⟩
      · exact Relation.ReflTransGen.single ⟨_, hy', h0, walkTile_succ F γ r⟩
      · refine tileStar_symm hD hp (Relation.ReflTransGen.single ⟨_, hy'', h0, ?_⟩)
        rw [← walkTile_succ, hm, hF.walkTile_period]

/-- A star induces the stars of the points nearby. -/
theorem eventually_tileStar (hD : D.IsMatched) (hp : D.IsGauge p) {t : G × ι}
    {x : UpperHalfSpace3} (ht : x ∈ D.tile t) : ∀ᶠ y in 𝓝 x, ∀ t' ∈ D.tileStar p x t,
      y ∈ D.tile t' → D.tileStar p y t' = D.tileStar p x t ∩ tilesAt D.tile y := by
  filter_upwards [eventually_pos (finite_tileStar hD hp ht)
    fun t' h => mem_of_mem_tileStar hD hp ht h, eventually_linked hD hp ht] with y hy hlink
  intro t' ht' hyt'
  refine subset_antisymm (fun u hu => ⟨?_, mem_of_mem_tileStar hD hp hyt' hu⟩)
    fun u hu => hlink t' ht' u hu.1 hyt' hu.2
  induction hu with
  | refl => exact ht'
  | @tail u v _ hc ih =>
    obtain ⟨a, -, ha, rfl⟩ := hc
    refine ih.tail ⟨a, mem_of_mem_tileStar hD hp ht ih, ?_, rfl⟩
    by_contra hne
    exact (hy u ih a hne).ne' ha

variable (D) in
/-- The stars of the placed tetrahedra. -/
def starSystem (hD : D.IsMatched) (hp : D.IsGauge p) : StarSystem (D.tile (G := G)) where
  star := D.tileStar p
  mem_star {x t} _ := mem_tileStar_self x t
  star_subset ht _ h := mem_of_mem_tileStar hD hp ht h
  star_eq _ h := tileStar_eq hD hp h
  eventually_exists ht := eventually_mem_tileStar hD hp ht
  eventually_star ht := eventually_tileStar hD hp ht

end Canon.IdealGluing

end
