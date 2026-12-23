/-
Crossing words: the transport of a system of two-sided walls with values in the free group.
-/
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Conj

/-!
# Crossing words of closed curves

A *wall system* of a space `X` is a family of closed sets `K j`, the walls, with pairwise
disjoint open collars `V j` and continuous side functions `s j` on the collars which vanish
exactly on the walls.  Reading a path as the word of the walls it crosses, with the sign of
the crossing, gives a path transport with values in the free group on the walls
(`Surface.IsWallSystem.exists_transport`): it is glued from the trivial transport off the walls
and the gauge transforms of the trivial transport on the collars.

For closed curves this gives a lower bound for the number of meeting points with a wall in a
free homotopy class.  The transports along a period of two freely homotopic closed curves are
conjugate; a curve which meets a wall at finitely many parameters has a word with at most as
many letters of this wall; a curve with a *reduced itinerary*, one that never crosses the same
wall twice in a row in opposite directions, has a cyclically reduced word; and a cyclically
reduced word has at most as many letters of each kind as any word of a conjugate element.

## Main definitions

* `PathTransport.alongCurve`: the transport along a piece of a curve `ℝ → X`.
* `Surface.IsWallSystem`: wall systems.
* `Surface.wallSide`: the potential of the crossing transport on the collars.
* `Surface.IsWallItinerary`: the reduced itineraries of a closed curve of period `1`.

## Main statements

* `FreeGroup.IsCyclicallyReduced.countP_le_of_isConj`: letters of conjugates of a cyclically
  reduced word.
* `PathTransport.isConj_alongCurve_of_loopHomotopic`: free homotopy and conjugacy.
* `Surface.IsWallSystem.exists_transport`: the crossing transport.
* `Surface.IsWallItinerary.isConj_mk_word_alongCurve`: the word of a reduced itinerary.
* `Surface.IsWallItinerary.ncard_le_encard_of_loopHomotopic`: a closed curve with a reduced
  itinerary meets every wall at most as often as any freely homotopic closed curve.
-/

open Set Topology unitInterval

universe u v

namespace FreeGroup

variable {α : Type*}

/-- A cyclically reduced word has at most as many letters with a given property as any word
representing a conjugate element: compare the `n`-th powers. -/
theorem IsCyclicallyReduced.countP_le_of_isConj {L L' : List (α × Bool)}
    (hL : IsCyclicallyReduced L) (h : IsConj (mk L) (mk L')) (p : α × Bool → Bool) :
    L.countP p ≤ L'.countP p := by
  classical
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  -- `mk L = c⁻¹ * mk L' * c`
  have hpow : ∀ n : ℕ, mk (List.replicate n L).flatten =
      mk (c⁻¹.toWord ++ (List.replicate n L').flatten ++ c.toWord) := by
    intro n
    rw [← mul_mk, ← mul_mk, ← pow_mk, ← pow_mk, mk_toWord, mk_toWord, ← hc, conj_pow]
    group
  have hcount : ∀ (M : List (α × Bool)) (n : ℕ),
      (List.replicate n M).flatten.countP p = n * M.countP p := by
    intro M n
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih]; ring
  by_contra hlt
  rw [not_le] at hlt
  set N := c⁻¹.toWord.countP p + c.toWord.countP p + 1 with hN
  have h1 := reduce.sound (hpow N)
  rw [((hL.flatten_replicate N).isReduced).reduce_eq] at h1
  have h2 : List.Sublist (List.replicate N L).flatten
      (c⁻¹.toWord ++ (List.replicate N L').flatten ++ c.toWord) := by
    rw [h1]; exact reduce.red.sublist
  have h3 := h2.countP_le (p := p)
  rw [hcount, List.countP_append, List.countP_append, hcount] at h3
  have h4 : N * (L'.countP p + 1) ≤ N * L.countP p := Nat.mul_le_mul_left N hlt
  have h5 : N * (L'.countP p + 1) = N * L'.countP p + N := by ring
  omega

end FreeGroup

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The transport of a path transport along the piece of a curve `c : ℝ → X` between two
parameters `a` and `b`, run through from `a` to `b`. -/
noncomputable def alongCurve (τ : PathTransport X G) {c : ℝ → X} (hc : Continuous c) (a b : ℝ) : G :=
  τ.toFun ((Path.segment a b).map hc)

variable (τ : PathTransport X G) {c : ℝ → X} (hc : Continuous c)

/-- The transports along two consecutive pieces of a curve multiply. -/
theorem alongCurve_mul (a b d : ℝ) : τ.alongCurve hc a b * τ.alongCurve hc b d = τ.alongCurve hc a d := by
  unfold alongCurve
  rw [← τ.map_trans, ← Path.map_trans]
  exact τ.map_homotopic ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨c, hc⟩)

/-- The transport along a piece of a curve reduced to one parameter is trivial. -/
theorem alongCurve_self (a : ℝ) : τ.alongCurve hc a a = 1 := by
  have h := τ.alongCurve_mul hc a a a
  exact mul_eq_left.1 h

/-- The transport along a piece of a curve run backwards is the inverse. -/
theorem alongCurve_inv (a b : ℝ) : (τ.alongCurve hc a b)⁻¹ = τ.alongCurve hc b a := by
  rw [inv_eq_iff_mul_eq_one, τ.alongCurve_mul hc, τ.alongCurve_self hc]

/-- The transport along a piece of a curve inside a set with a potential. -/
theorem alongCurve_eq_of_isPotentialOn {P : Set X} {w : X → G} (hw : τ.IsPotentialOn P w) {a b : ℝ}
    (h : ∀ x ∈ uIcc a b, c x ∈ P) : τ.alongCurve hc a b = (w (c a))⁻¹ * w (c b) := by
  refine hw _ fun t => h _ ?_
  have : Path.segment a b t ∈ range (Path.segment a b) := ⟨t, rfl⟩
  rwa [Path.range_segment, segment_eq_uIcc] at this

/-- The transport along a piece of a curve of period `1` does not change when the piece is
moved by a period. -/
theorem alongCurve_add_one (hp : Function.Periodic c 1) (a b : ℝ) :
    τ.alongCurve hc (a + 1) (b + 1) = τ.alongCurve hc a b := by
  refine τ.toFun_congr _ _ fun t => ?_
  change c (AffineMap.lineMap (a + 1) (b + 1) (t : ℝ)) = c (AffineMap.lineMap a b (t : ℝ))
  rw [← hp (AffineMap.lineMap a b (t : ℝ))]
  congr 1
  simp only [AffineMap.lineMap_apply_ring']
  ring

/-- The transports along two periods of a closed curve of period `1` are conjugate. -/
theorem isConj_alongCurve_add_one (hp : Function.Periodic c 1) (a b : ℝ) :
    IsConj (τ.alongCurve hc a (a + 1)) (τ.alongCurve hc b (b + 1)) := by
  rw [isConj_iff]
  refine ⟨τ.alongCurve hc b a, ?_⟩
  rw [τ.alongCurve_mul hc, τ.alongCurve_inv hc, ← τ.alongCurve_add_one hc hp a b, τ.alongCurve_mul hc]

/-- The transports along a period of two freely homotopic closed curves are conjugate. -/
theorem isConj_alongCurve_of_loopHomotopic {c' : ℝ → X} (hc' : Continuous c')
    (h : Surface.LoopHomotopic c c') : IsConj (τ.alongCurve hc 0 1) (τ.alongCurve hc' 0 1) := by
  obtain ⟨H, hH, h0, h1, hper⟩ := h
  let F : ContinuousMap.Homotopy (⟨c, hc⟩ : C(ℝ, X)) ⟨c', hc'⟩ :=
    { toFun := fun p => H ((p.1 : ℝ), p.2)
      continuous_toFun := hH.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => h0 x
      map_one_left := fun x => h1 x }
  have key := τ.map_homotopic (Path.Homotopic.map_trans_evalAt F (Path.segment (0 : ℝ) 1))
  rw [τ.map_trans, τ.map_trans] at key
  have e : τ.toFun (F.evalAt 1) = τ.toFun (F.evalAt 0) :=
    τ.toFun_congr _ _ fun t => by
      change H ((t : ℝ), (1 : ℝ)) = H ((t : ℝ), (0 : ℝ))
      have := hper (t : ℝ) 0
      rwa [zero_add] at this
  rw [isConj_iff]
  refine ⟨(τ.toFun (F.evalAt 0))⁻¹, ?_⟩
  rw [inv_inv]
  have e1 : τ.toFun ((Path.segment (0 : ℝ) 1).map (map_continuous (⟨c, hc⟩ : C(ℝ, X)))) =
      τ.alongCurve hc 0 1 := rfl
  have e2 : τ.toFun ((Path.segment (0 : ℝ) 1).map (map_continuous (⟨c', hc'⟩ : C(ℝ, X)))) =
      τ.alongCurve hc' 0 1 := rfl
  rw [e1, e2, e] at key
  rw [mul_assoc, key, inv_mul_cancel_left]

end PathTransport

namespace Surface

variable {X : Type u} [TopologicalSpace X] {J : Type v}

/-- A *wall system* of the space `X`: closed sets `K j`, the walls, whose union is closed, with
pairwise disjoint open collars `V j ⊇ K j` and side functions `s j`, continuous on the collar
`V j`, which vanish exactly at the points of the wall `K j`.  The side function tells the two
sides of the wall apart near the wall: the positive and the negative one. -/
structure IsWallSystem (K V : J → Set X) (s : J → X → ℝ) : Prop where
  isClosed_iUnion : IsClosed (⋃ j, K j)
  isOpen : ∀ j, IsOpen (V j)
  pairwise_disjoint : Pairwise (Function.onFun Disjoint V)
  subset : ∀ j, K j ⊆ V j
  continuousOn : ∀ j, ContinuousOn (s j) (V j)
  eq_zero_iff : ∀ j, ∀ x ∈ V j, s j x = 0 ↔ x ∈ K j

open Classical in
/-- The *side* of a point for a system of collars `V` with side functions `s`: the generator
`j` of the free group at the points of the collar `V j` at which `s j` is positive, the unit
at all other points. -/
noncomputable def wallSide (V : J → Set X) (s : J → X → ℝ) (x : X) : FreeGroup J :=
  if h : ∃ j, x ∈ V j ∧ 0 < s j x then FreeGroup.of h.choose else 1

namespace IsWallSystem

variable {K V : J → Set X} {s : J → X → ℝ}

open Classical in
/-- The side of a point of the collar `V j`. -/
theorem wallSide_of_mem (hW : IsWallSystem K V s) {j : J} {x : X} (hx : x ∈ V j) :
    wallSide V s x = if 0 < s j x then FreeGroup.of j else 1 := by
  have huniq : ∀ j', x ∈ V j' → j' = j := by
    intro j' hj'
    by_contra hne
    exact (hW.pairwise_disjoint hne).le_bot ⟨hj', hx⟩
  unfold wallSide
  by_cases h0 : 0 < s j x
  · have h : ∃ j, x ∈ V j ∧ 0 < s j x := ⟨j, hx, h0⟩
    rw [dif_pos h, if_pos h0, huniq _ h.choose_spec.1]
  · have h : ¬ ∃ j, x ∈ V j ∧ 0 < s j x := by
      rintro ⟨j', hj', hpos⟩
      rw [huniq j' hj'] at hpos
      exact h0 hpos
    rw [dif_neg h, if_neg h0]

/-- Along a path in one collar which does not meet the wall the side is constant. -/
theorem wallSide_eq_of_path (hW : IsWallSystem K V s) {a b : X} (p : Path a b)
    (hp : ∀ t, p t ∉ ⋃ j, K j) (hp' : ∀ t, p t ∈ ⋃ j, V j) :
    wallSide V s a = wallSide V s b := by
  classical
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hp' 0)
  rw [p.source] at hj
  -- the path stays in the collar `V j`
  have hsub : range p ⊆ V j := by
    have hpre : IsPreconnected (range p) := isPreconnected_range p.continuous
    refine hpre.subset_left_of_subset_union (hW.isOpen j)
      (isOpen_iUnion fun j' => isOpen_iUnion fun _ : j' ≠ j => hW.isOpen j') ?_ ?_
      ⟨a, ⟨0, p.source⟩, hj⟩
    · rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨j', hne, hj'⟩ : ∃ j', j' ≠ j ∧ x ∈ V j' := by simpa using hx'
      exact (hW.pairwise_disjoint hne).le_bot ⟨hj', hx⟩
    · rintro _ ⟨t, rfl⟩
      obtain ⟨j', hj'⟩ := mem_iUnion.1 (hp' t)
      by_cases hjj : j' = j
      · exact Or.inl (hjj ▸ hj')
      · exact Or.inr (mem_iUnion.2 ⟨j', mem_iUnion.2 ⟨hjj, hj'⟩⟩)
  have ha : a ∈ V j := hj
  have hb : b ∈ V j := by simpa using hsub ⟨1, rfl⟩
  rw [hW.wallSide_of_mem ha, hW.wallSide_of_mem hb]
  -- the side function does not vanish along the path
  have hcont : Continuous fun t => s j (p t) :=
    (hW.continuousOn j).comp_continuous p.continuous fun t => hsub ⟨t, rfl⟩
  have hne : ∀ t, s j (p t) ≠ 0 := fun t h0 =>
    hp t (mem_iUnion.2 ⟨j, (hW.eq_zero_iff j _ (hsub ⟨t, rfl⟩)).1 h0⟩)
  have hiff : 0 < s j a ↔ 0 < s j b := by
    by_contra hcon
    have key : ∃ t : I, s j (p t) = 0 := by
      have hpc : IsPreconnected (univ : Set I) := isPreconnected_univ
      rcases lt_or_gt_of_ne (by simpa using hne 0 : s j a ≠ 0) with h0 | h0 <;>
        rcases lt_or_gt_of_ne (by simpa using hne 1 : s j b ≠ 0) with h1 | h1
      · exact absurd (by constructor <;> intro h <;> linarith) hcon
      · have := hpc.intermediate_value (mem_univ (0 : I)) (mem_univ (1 : I)) hcont.continuousOn
          (show (0 : ℝ) ∈ Icc (s j (p 0)) (s j (p 1)) by
            rw [p.source, p.target]; exact ⟨h0.le, h1.le⟩)
        obtain ⟨t, -, ht⟩ := this
        exact ⟨t, ht⟩
      · have := hpc.intermediate_value (mem_univ (1 : I)) (mem_univ (0 : I)) hcont.continuousOn
          (show (0 : ℝ) ∈ Icc (s j (p 1)) (s j (p 0)) by
            rw [p.source, p.target]; exact ⟨h1.le, h0.le⟩)
        obtain ⟨t, -, ht⟩ := this
        exact ⟨t, ht⟩
      · exact absurd (iff_of_true h0 h1) hcon
    obtain ⟨t, ht⟩ := key
    exact hne t ht
  by_cases h0 : 0 < s j a
  · rw [if_pos h0, if_pos (hiff.1 h0)]
  · rw [if_neg h0, if_neg fun h => h0 (hiff.2 h)]

/-- **The crossing transport of a wall system.**  There is a path transport with values in the
free group on the walls which is trivial on the paths that do not meet the walls and for which
the side is a potential on the union of the collars: a path inside a collar which starts on the
negative and ends on the positive side of its wall has the generator of the wall as its
value. -/
theorem exists_transport (hW : IsWallSystem K V s) :
    ∃ τ : PathTransport X (FreeGroup J), τ.IsPotentialOn (⋃ j, K j)ᶜ (fun _ => 1) ∧
      τ.IsPotentialOn (⋃ j, V j) (wallSide V s) := by
  have hU : IsOpen (⋃ j, K j)ᶜ := hW.isClosed_iUnion.isOpen_compl
  have hV : IsOpen (⋃ j, V j) := isOpen_iUnion hW.isOpen
  have hUV : (⋃ j, K j)ᶜ ∪ ⋃ j, V j = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ ⋃ j, K j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨j, hW.subset j hj⟩)
    · exact Or.inl hx
  obtain ⟨τ, ⟨h1, h2⟩, -⟩ := PathTransport.existsUnique_of_isOpen_union hU hV hUV
    (PathTransport.trivial _ (FreeGroup J))
    ((PathTransport.trivial _ (FreeGroup J)).gauge fun x => wallSide V s x.1)
    (fun {a b} p hp hp' => by
      rw [PathTransport.trivial_toFun, PathTransport.trivial_gauge_toFun]
      change 1 = (wallSide V s a)⁻¹ * wallSide V s b
      rw [hW.wallSide_eq_of_path p hp hp', inv_mul_cancel])
  refine ⟨τ, fun a b γ hγ => ?_, fun a b γ hγ => ?_⟩
  · have e : τ.toFun γ = τ.toFun ((γ.subtypeMk hγ).map continuous_subtype_val) :=
      τ.toFun_congr _ _ fun _ => rfl
    have e' : τ.toFun ((γ.subtypeMk hγ).map continuous_subtype_val) =
        (τ.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun (γ.subtypeMk hγ) := rfl
    rw [e, e', h1, PathTransport.trivial_toFun, inv_one, one_mul]
  · have e : τ.toFun γ = τ.toFun ((γ.subtypeMk hγ).map continuous_subtype_val) :=
      τ.toFun_congr _ _ fun _ => rfl
    have e' : τ.toFun ((γ.subtypeMk hγ).map continuous_subtype_val) =
        (τ.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun (γ.subtypeMk hγ) := rfl
    rw [e, e', h2, PathTransport.trivial_gauge_toFun]

variable {τ : PathTransport X (FreeGroup J)} {c : ℝ → X}

/-- The transport along a piece of a curve which meets the walls at one parameter only, where
it crosses the wall `j` from the negative to the positive side (`ε = true`) or back, is the
generator of the wall or its inverse. -/
theorem alongCurve_eq_of_crossing (hW : IsWallSystem K V s)
    (hτU : τ.IsPotentialOn (⋃ j, K j)ᶜ fun _ => 1) (hτV : τ.IsPotentialOn (⋃ j, V j) (wallSide V s))
    (hc : Continuous c) {b b' x₀ : ℝ} (hb : b < x₀) (hb' : x₀ < b')
    (honly : ∀ x ∈ Icc b b', c x ∈ ⋃ j, K j → x = x₀) {j : J} (hj : c x₀ ∈ K j) {ε : Bool}
    (hl : ∀ᶠ x in 𝓝[<] x₀, (0 < s j (c x) ↔ ε = false))
    (hr : ∀ᶠ x in 𝓝[>] x₀, (0 < s j (c x) ↔ ε = true)) :
    τ.alongCurve hc b b' = FreeGroup.mk [(j, ε)] := by
  classical
  have hmem : c ⁻¹' V j ∈ 𝓝 x₀ :=
    ((hW.isOpen j).preimage hc).mem_nhds (hW.subset j hj)
  obtain ⟨l, r, hx₀, hlr⟩ := mem_nhds_iff_exists_Ioo_subset.1 hmem
  obtain ⟨a₁, ha₁s, ha₁⟩ := (hl.and (Ioo_mem_nhdsLT (max_lt hx₀.1 hb))).exists
  obtain ⟨a₂, ha₂s, ha₂⟩ := (hr.and (Ioo_mem_nhdsGT (lt_min hx₀.2 hb'))).exists
  have hla₁ : l < a₁ := (le_max_left _ _).trans_lt ha₁.1
  have hba₁ : b < a₁ := (le_max_right _ _).trans_lt ha₁.1
  have ha₂r : a₂ < r := ha₂.2.trans_le (min_le_left _ _)
  have ha₂b : a₂ < b' := ha₂.2.trans_le (min_le_right _ _)
  have h1 : τ.alongCurve hc b a₁ = 1 := by
    rw [τ.alongCurve_eq_of_isPotentialOn hc hτU, inv_one, one_mul]
    intro x hx hxK
    rw [uIcc_of_le hba₁.le] at hx
    have := honly x ⟨hx.1, hx.2.trans (ha₁.2.le.trans hb'.le)⟩ hxK
    linarith [hx.2, ha₁.2]
  have h3 : τ.alongCurve hc a₂ b' = 1 := by
    rw [τ.alongCurve_eq_of_isPotentialOn hc hτU, inv_one, one_mul]
    intro x hx hxK
    rw [uIcc_of_le ha₂b.le] at hx
    have := honly x ⟨hb.le.trans (ha₂.1.le.trans hx.1), hx.2⟩ hxK
    linarith [hx.1, ha₂.1]
  have hV : ∀ x ∈ Icc a₁ a₂, c x ∈ V j := fun x hx =>
    hlr ⟨hla₁.trans_le hx.1, hx.2.trans_lt ha₂r⟩
  have h2 : τ.alongCurve hc a₁ a₂ = (wallSide V s (c a₁))⁻¹ * wallSide V s (c a₂) := by
    refine τ.alongCurve_eq_of_isPotentialOn hc hτV fun x hx => ?_
    rw [uIcc_of_le (ha₁.2.trans ha₂.1).le] at hx
    exact mem_iUnion.2 ⟨j, hV x hx⟩
  rw [← τ.alongCurve_mul hc b a₁ b', ← τ.alongCurve_mul hc a₁ a₂ b', h1, h2, h3, one_mul, mul_one,
    hW.wallSide_of_mem (hV a₁ ⟨le_rfl, (ha₁.2.trans ha₂.1).le⟩),
    hW.wallSide_of_mem (hV a₂ ⟨(ha₁.2.trans ha₂.1).le, le_rfl⟩)]
  cases ε with
  | true =>
    rw [if_neg (fun h => Bool.noConfusion (ha₁s.1 h)), if_pos (ha₂s.2 rfl), inv_one, one_mul]
    rfl
  | false =>
    rw [if_pos (ha₁s.2 rfl), if_neg (fun h => Bool.noConfusion (ha₂s.1 h)), mul_one]
    rfl

open Classical in
/-- A piece of a curve which lies off the walls or in one collar, with its two ends off the
wall `i`: its transport is the element of a word with at most one letter, and if this is a
letter of the wall `i` the piece meets the wall `i` between its ends. -/
theorem exists_word_of_piece (hW : IsWallSystem K V s)
    (hτU : τ.IsPotentialOn (⋃ j, K j)ᶜ fun _ => 1) (hτV : τ.IsPotentialOn (⋃ j, V j) (wallSide V s))
    (hc : Continuous c) {a b : ℝ} (hab : a ≤ b)
    (hsub : (∀ x ∈ Icc a b, c x ∉ ⋃ j, K j) ∨ ∃ j, ∀ x ∈ Icc a b, c x ∈ V j) (i : J)
    (ha : c a ∉ K i) (hb : c b ∉ K i) :
    ∃ L : List (J × Bool), FreeGroup.mk L = τ.alongCurve hc a b ∧
      (L.countP (fun x => decide (x.1 = i)) = 0 ∨
        (L.countP (fun x => decide (x.1 = i)) = 1 ∧ ∃ x ∈ Ioo a b, c x ∈ K i)) := by
  classical
  rcases hsub with hU | ⟨j', hj'⟩
  · refine ⟨[], ?_, Or.inl rfl⟩
    rw [τ.alongCurve_eq_of_isPotentialOn hc hτU (fun x hx => hU x (by rwa [uIcc_of_le hab] at hx)),
      inv_one, one_mul]
    rfl
  · have hval : τ.alongCurve hc a b = (wallSide V s (c a))⁻¹ * wallSide V s (c b) :=
      τ.alongCurve_eq_of_isPotentialOn hc hτV fun x hx =>
        mem_iUnion.2 ⟨j', hj' x (by rwa [uIcc_of_le hab] at hx)⟩
    have hVa : c a ∈ V j' := hj' a ⟨le_rfl, hab⟩
    have hVb : c b ∈ V j' := hj' b ⟨hab, le_rfl⟩
    rw [hW.wallSide_of_mem hVa, hW.wallSide_of_mem hVb] at hval
    have hcont : ContinuousOn (fun x => s j' (c x)) (Icc a b) :=
      (hW.continuousOn j').comp hc.continuousOn fun x hx => hj' x hx
    -- a sign change of the side function of the wall `i` gives a point of the wall
    have hcross : j' = i → (0 < s j' (c a) ↔ ¬ 0 < s j' (c b)) → ∃ x ∈ Ioo a b, c x ∈ K i := by
      rintro rfl hsign
      have hane : s j' (c a) ≠ 0 := fun h0 => ha ((hW.eq_zero_iff j' _ hVa).1 h0)
      have hbne : s j' (c b) ≠ 0 := fun h0 => hb ((hW.eq_zero_iff j' _ hVb).1 h0)
      have hx : ∃ x ∈ Ioo a b, s j' (c x) = 0 := by
        by_cases hpos : 0 < s j' (c a)
        · have hneg : s j' (c b) < 0 := lt_of_le_of_ne (not_lt.1 (hsign.1 hpos)) hbne
          obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' hab hcont ⟨hneg, hpos⟩
          exact ⟨x, hx, hx0⟩
        · have hneg : s j' (c a) < 0 := lt_of_le_of_ne (not_lt.1 hpos) hane
          have hpos' : 0 < s j' (c b) := by
            by_contra h
            exact hpos (hsign.2 h)
          obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo hab hcont ⟨hneg, hpos'⟩
          exact ⟨x, hx, hx0⟩
      obtain ⟨x, hx, hx0⟩ := hx
      exact ⟨x, hx, (hW.eq_zero_iff j' _ (hj' x ⟨hx.1.le, hx.2.le⟩)).1 hx0⟩
    by_cases hp : 0 < s j' (c a) <;> by_cases hq : 0 < s j' (c b)
    · refine ⟨[], ?_, Or.inl rfl⟩
      rw [hval, if_pos hp, if_pos hq, inv_mul_cancel]
      rfl
    · refine ⟨[(j', false)], ?_, ?_⟩
      · rw [hval, if_pos hp, if_neg hq, mul_one]
        rfl
      · by_cases hji : j' = i
        · exact Or.inr ⟨by simp [hji], hcross hji (iff_of_true hp hq)⟩
        · exact Or.inl (by simp [hji])
    · refine ⟨[(j', true)], ?_, ?_⟩
      · rw [hval, if_neg hp, if_pos hq, inv_one, one_mul]
        rfl
      · by_cases hji : j' = i
        · exact Or.inr ⟨by simp [hji], hcross hji (iff_of_false hp (not_not.2 hq))⟩
        · exact Or.inl (by simp [hji])
    · refine ⟨[], ?_, Or.inl rfl⟩
      rw [hval, if_neg hp, if_neg hq, inv_one, one_mul]
      rfl

open Classical in
/-- A closed curve of period `1` which meets the wall `i` at finitely many parameters of a
period: the transport along a suitable period is the element of a word with at most as many
letters of the wall `i`. -/
theorem exists_word_of_finite (hW : IsWallSystem K V s)
    (hτU : τ.IsPotentialOn (⋃ j, K j)ᶜ fun _ => 1) (hτV : τ.IsPotentialOn (⋃ j, V j) (wallSide V s))
    (hc : Continuous c) (hp : Function.Periodic c 1) (i : J)
    (hfin : {x ∈ Ico (0 : ℝ) 1 | c x ∈ K i}.Finite) :
    ∃ (η : ℝ) (L : List (J × Bool)), FreeGroup.mk L = τ.alongCurve hc η (η + 1) ∧
      (L.countP (fun x => decide (x.1 = i)) : ℕ∞) ≤ {x ∈ Ico (0 : ℝ) 1 | c x ∈ K i}.encard := by
  classical
  have hfract : ∀ x : ℝ, c (Int.fract x) = c x := fun x => by
    have := hp.sub_int_mul_eq (x := x) ⌊x⌋
    rwa [mul_one] at this
  -- a Lebesgue number of the cover by the complement of the walls and the collars
  let cov : Option J → Set ℝ := fun o => c ⁻¹' (o.elim (⋃ j, K j)ᶜ V)
  have hcov_open : ∀ o, IsOpen (cov o) := by
    rintro (_ | j)
    · exact hW.isClosed_iUnion.isOpen_compl.preimage hc
    · exact (hW.isOpen j).preimage hc
  have hcov : Icc (0 : ℝ) 2 ⊆ ⋃ o, cov o := fun x _ => by
    by_cases hx : c x ∈ ⋃ j, K j
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨some j, hW.subset j hj⟩
    · exact mem_iUnion.2 ⟨none, hx⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hcov_open hcov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℕ := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hN1 : (1 : ℝ) / N < δ := by rw [hN]; push_cast; exact hn
  -- a shift `η` for which no point of the subdivision lies on the wall `i`
  have hbad : {η ∈ Ico (0 : ℝ) 1 | ∃ r ∈ Finset.range (N + 1), c (η + r / N) ∈ K i}.Finite := by
    have : {η ∈ Ico (0 : ℝ) 1 | ∃ r ∈ Finset.range (N + 1), c (η + r / N) ∈ K i} =
        ⋃ r ∈ Finset.range (N + 1), {η ∈ Ico (0 : ℝ) 1 | c (η + r / N) ∈ K i} := by
      ext η
      simp only [Set.mem_ofPred_eq, mem_iUnion, exists_prop]
      tauto
    rw [this]
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun r _ => ?_
    refine Set.Finite.of_injOn (f := fun η : ℝ => Int.fract (η + r / N)) (fun η hη => ?_)
      (fun η hη η' hη' h => ?_) hfin
    · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by rw [hfract]; exact hη.2⟩
    · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h
      have hz' : (z : ℝ) = η - η' := by rw [← hz]; ring
      have h1 : (z : ℝ) < 1 := by rw [hz']; linarith [hη.1.2, hη'.1.1]
      have h2 : (-1 : ℝ) < z := by rw [hz']; linarith [hη.1.1, hη'.1.2]
      have hz0 : z = 0 := by
        have h1' : z < 1 := by exact_mod_cast h1
        have h2' : -1 < z := by exact_mod_cast h2
        omega
      rw [hz0, Int.cast_zero] at hz'
      linarith
  obtain ⟨η, hη, hηbad⟩ := (Ico_infinite (zero_lt_one' ℝ)).exists_notMem_finite hbad
  have hoff : ∀ r : ℕ, r ≤ N → c (η + r / N) ∉ K i := fun r hr h =>
    hηbad ⟨hη, r, Finset.mem_range.2 (by omega), h⟩
  -- the words of the first `r` pieces
  have step : ∀ r : ℕ, r ≤ N → ∃ L : List (J × Bool),
      FreeGroup.mk L = τ.alongCurve hc η (η + r / N) ∧
      (L.countP (fun x => decide (x.1 = i)) : ℕ∞) ≤
        {x ∈ Ioo η (η + r / N) | c x ∈ K i}.encard := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨[], ?_, by simp⟩
      rw [Nat.cast_zero, zero_div, add_zero, τ.alongCurve_self hc]
      rfl
    | succ r ih =>
      intro hr
      obtain ⟨L, hL, hcount⟩ := ih (by omega)
      have hrN : (r : ℝ) / N ≤ 1 := by
        rw [div_le_one hNpos]
        exact_mod_cast (by omega : r ≤ N)
      have hr0 : (0 : ℝ) ≤ (r : ℝ) / N := by positivity
      have hab : η + (r : ℝ) / N ≤ η + ((r + 1 : ℕ) : ℝ) / N := by
        have : (r : ℝ) / N ≤ ((r + 1 : ℕ) : ℝ) / N := by
          apply div_le_div_of_nonneg_right _ hNpos.le
          push_cast
          linarith
        linarith
      have hlen : η + ((r + 1 : ℕ) : ℝ) / N - (η + (r : ℝ) / N) = 1 / N := by
        push_cast
        ring
      obtain ⟨o, ho⟩ := hball (η + (r : ℝ) / N) ⟨by linarith [hη.1], by linarith [hη.2]⟩
      have hpiece : ∀ x ∈ Icc (η + (r : ℝ) / N) (η + ((r + 1 : ℕ) : ℝ) / N),
          c x ∈ o.elim (⋃ j, K j)ᶜ V := by
        intro x hx
        refine ho ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2]
      have hsub : (∀ x ∈ Icc (η + (r : ℝ) / N) (η + ((r + 1 : ℕ) : ℝ) / N), c x ∉ ⋃ j, K j) ∨
          ∃ j, ∀ x ∈ Icc (η + (r : ℝ) / N) (η + ((r + 1 : ℕ) : ℝ) / N), c x ∈ V j := by
        cases o with
        | none => exact Or.inl hpiece
        | some j => exact Or.inr ⟨j, hpiece⟩
      obtain ⟨L', hL', hcnt'⟩ := hW.exists_word_of_piece hτU hτV hc hab hsub i
        (hoff r (by omega)) (hoff (r + 1) hr)
      refine ⟨L ++ L', by rw [← FreeGroup.mul_mk, hL, hL', τ.alongCurve_mul hc], ?_⟩
      rw [List.countP_append]
      have hmono : {x ∈ Ioo η (η + (r : ℝ) / N) | c x ∈ K i} ⊆
          {x ∈ Ioo η (η + ((r + 1 : ℕ) : ℝ) / N) | c x ∈ K i} := fun x hx =>
        ⟨⟨hx.1.1, hx.1.2.trans_le hab⟩, hx.2⟩
      rcases hcnt' with h0 | ⟨h1, x, hx, hxK⟩
      · rw [h0, add_zero]
        exact hcount.trans (Set.encard_le_encard hmono)
      · rw [h1]
        have hnot : x ∉ {x ∈ Ioo η (η + (r : ℝ) / N) | c x ∈ K i} := fun hmem =>
          absurd hmem.1.2 (not_lt.2 hx.1.le)
        have hins : insert x {x ∈ Ioo η (η + (r : ℝ) / N) | c x ∈ K i} ⊆
            {x ∈ Ioo η (η + ((r + 1 : ℕ) : ℝ) / N) | c x ∈ K i} := by
          intro y hy
          rcases hy with rfl | hy
          · exact ⟨⟨by linarith [hx.1, hη.1], hx.2⟩, hxK⟩
          · exact hmono hy
        calc ((L.countP (fun x => decide (x.1 = i)) + 1 : ℕ) : ℕ∞)
            ≤ {x ∈ Ioo η (η + (r : ℝ) / N) | c x ∈ K i}.encard + 1 := by
              push_cast
              exact add_le_add_left hcount 1
          _ = (insert x {x ∈ Ioo η (η + (r : ℝ) / N) | c x ∈ K i}).encard :=
              (Set.encard_insert_of_notMem hnot).symm
          _ ≤ _ := Set.encard_le_encard hins
  obtain ⟨L, hL, hcount⟩ := step N le_rfl
  rw [div_self hNpos.ne'] at hL hcount
  refine ⟨η, L, hL, hcount.trans ?_⟩
  refine Set.encard_le_encard_of_injOn (f := Int.fract) (fun x hx => ?_) fun x hx y hy h => ?_
  · exact ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, by rw [hfract]; exact hx.2⟩
  · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h
    have h1 : (z : ℝ) < 1 := by rw [← hz]; linarith [hx.1.2, hy.1.1]
    have h2 : (-1 : ℝ) < z := by rw [← hz]; linarith [hx.1.1, hy.1.2]
    have hz0 : z = 0 := by
      have h1' : z < 1 := by exact_mod_cast h1
      have h2' : -1 < z := by exact_mod_cast h2
      omega
    rw [hz0, Int.cast_zero] at hz
    linarith

end IsWallSystem

/-- A *reduced itinerary* of the closed curve `c` of period `1` for the walls `K` with the
side functions `s`: the curve is on a wall exactly at the times `t k`, `k : ℤ`, of which there
are `m` in each period; at the time `t k` it is on the wall `j k` and crosses it, from the
negative to the positive side if `ε k = true` and from the positive to the negative side if
`ε k = false`; and it never crosses the same wall twice in a row in opposite directions.  The
data are periodic, as for `Surface.IdealTriangulation.IsCutStructure`. -/
structure IsWallItinerary (K : J → Set X) (s : J → X → ℝ) (c : ℝ → X) (m : ℕ) (t : ℤ → ℝ)
    (j : ℤ → J) (ε : ℤ → Bool) : Prop where
  strictMono : StrictMono t
  t_add : ∀ k, t (k + m) = t k + 1
  j_add : ∀ k, j (k + m) = j k
  ε_add : ∀ k, ε (k + m) = ε k
  mem_iUnion_iff : ∀ x, c x ∈ ⋃ i, K i ↔ x ∈ Set.range t
  mem : ∀ k, c (t k) ∈ K (j k)
  eventually_left : ∀ k, ∀ᶠ x in 𝓝[<] (t k), (0 < s (j k) (c x) ↔ ε k = false)
  eventually_right : ∀ k, ∀ᶠ x in 𝓝[>] (t k), (0 < s (j k) (c x) ↔ ε k = true)
  reduced : ∀ k, j (k + 1) = j k → ε (k + 1) = ε k

namespace IsWallItinerary

variable {K V : J → Set X} {s : J → X → ℝ} {τ : PathTransport X (FreeGroup J)} {c : ℝ → X}
  {m : ℕ} {t : ℤ → ℝ} {j : ℤ → J} {ε : ℤ → Bool}

/-- The word of an itinerary: the letters of its first `n` crossings. -/
def word (j : ℤ → J) (ε : ℤ → Bool) (n : ℕ) : List (J × Bool) :=
  (List.range n).map fun r : ℕ => (j r, ε r)

omit [TopologicalSpace X] in
/-- A period of an itinerary has at least one wall time. -/
theorem pos (hI : IsWallItinerary K s c m t j ε) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · have := hI.t_add 0
    rw [h] at this
    simp at this
  · exact h

/-- The transport along the first `n` crossings of a curve with an itinerary is the element of
its word. -/
theorem alongCurve_eq_mk_word (hI : IsWallItinerary K s c m t j ε) (hW : IsWallSystem K V s)
    (hτU : τ.IsPotentialOn (⋃ j, K j)ᶜ fun _ => 1) (hτV : τ.IsPotentialOn (⋃ j, V j) (wallSide V s))
    (hc : Continuous c) (n : ℕ) :
    τ.alongCurve hc ((t (-1) + t 0) / 2) ((t ((n : ℤ) - 1) + t n) / 2) = FreeGroup.mk (word j ε n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_sub, τ.alongCurve_self hc]
    rfl
  | succ n ih =>
    have hlt : ∀ k : ℤ, t k < t (k + 1) := fun k => hI.strictMono (lt_add_one k)
    have hstep : τ.alongCurve hc ((t ((n : ℤ) - 1) + t n) / 2) ((t (n : ℤ) + t ((n : ℤ) + 1)) / 2) =
        FreeGroup.mk [(j n, ε n)] := by
      have h1 := hlt ((n : ℤ) - 1)
      rw [sub_add_cancel] at h1
      have h2 := hlt n
      refine hW.alongCurve_eq_of_crossing hτU hτV hc (x₀ := t n) (by linarith) (by linarith) ?_
        (hI.mem n) (hI.eventually_left n) (hI.eventually_right n)
      intro x hx hxK
      obtain ⟨l, rfl⟩ := (hI.mem_iUnion_iff x).1 hxK
      have hl1 : (n : ℤ) - 1 < l := by
        rw [← hI.strictMono.lt_iff_lt]
        linarith [hx.1]
      have hl2 : l < (n : ℤ) + 1 := by
        rw [← hI.strictMono.lt_iff_lt]
        linarith [hx.2]
      have : l = n := by omega
      rw [this]
    have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    rw [e, ← τ.alongCurve_mul hc _ ((t ((n : ℤ) - 1) + t n) / 2), ih]
    have e' : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    rw [e', hstep, FreeGroup.mul_mk, word, word, List.range_succ, List.map_append]
    rfl

omit [TopologicalSpace X] in
/-- The word of a full period of an itinerary is cyclically reduced. -/
theorem isCyclicallyReduced_word (hI : IsWallItinerary K s c m t j ε) :
    FreeGroup.IsCyclicallyReduced (word j ε m) := by
  have hm := hI.pos
  refine ⟨?_, ?_⟩
  · rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
    intro r hr
    simp only [word, List.getElem_map, List.getElem_range]
    intro h
    have := hI.reduced r (by push_cast at h ⊢; exact h.symm)
    push_cast
    exact this.symm
  · intro a ha b hb
    have hlast : (word j ε m).getLast? = some (j ((m : ℤ) - 1), ε ((m : ℤ) - 1)) := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [word, List.range_succ, List.map_append]
      simp
    have hhead : (word j ε m).head? = some (j 0, ε 0) := by
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      rw [word, List.range_succ_eq_map]
      simp
    rw [hlast] at ha
    rw [hhead] at hb
    obtain rfl : (j ((m : ℤ) - 1), ε ((m : ℤ) - 1)) = a := by simpa using ha
    obtain rfl : (j 0, ε 0) = b := by simpa using hb
    intro h
    have h1 := hI.reduced ((m : ℤ) - 1)
    have h2 := hI.j_add 0
    have h3 := hI.ε_add 0
    rw [sub_add_cancel] at h1
    rw [zero_add] at h2 h3
    change j ((m : ℤ) - 1) = j 0 at h
    change ε ((m : ℤ) - 1) = ε 0
    rw [h2, h3] at h1
    exact (h1 h.symm).symm

open Classical in
/-- The number of letters of the wall `i` in the word of a full period. -/
theorem countP_word (j : ℤ → J) (ε : ℤ → Bool) (m : ℕ) (i : J) :
    (word j ε m).countP (fun x => decide (x.1 = i)) = {k : ℤ | 0 ≤ k ∧ k < m ∧ j k = i}.ncard := by
  have hset : {k : ℤ | 0 ≤ k ∧ k < m ∧ j k = i} =
      (fun r : ℕ => (r : ℤ)) '' ((Finset.range m).filter fun r : ℕ => j r = i : Finset ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, mem_image]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨k.toNat, ⟨by omega, ?_⟩, by omega⟩
      rwa [Int.toNat_of_nonneg h0]
    · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
      exact ⟨by omega, by omega, h2⟩
  have key : ∀ n : ℕ, (word j ε n).countP (fun x => decide (x.1 = i)) =
      ((Finset.range n).filter fun r : ℕ => j r = i).card := by
    intro n
    induction n with
    | zero => simp [word]
    | succ n ih =>
      rw [word, List.range_succ, List.map_append, List.countP_append, ← word, ih,
        Finset.range_add_one, Finset.filter_insert]
      by_cases h : j n = i
      · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
        simp [h]
      · rw [if_neg h]
        simp [h]
  rw [hset, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset, key]


/-- The element of the word of a full period of a reduced itinerary is conjugate to the
transport of the crossing transport along a period of the curve. -/
theorem isConj_mk_word_alongCurve (hI : IsWallItinerary K s c m t j ε) (hW : IsWallSystem K V s)
    (hτU : τ.IsPotentialOn (⋃ j, K j)ᶜ fun _ => 1) (hτV : τ.IsPotentialOn (⋃ j, V j) (wallSide V s))
    (hc : Continuous c) (hp : Function.Periodic c 1) :
    IsConj (FreeGroup.mk (word j ε m)) (τ.alongCurve hc 0 1) := by
  have hword := hI.alongCurve_eq_mk_word hW hτU hτV hc m
  have e : (t ((m : ℤ) - 1) + t m) / 2 = (t (-1) + t 0) / 2 + 1 := by
    have e1 := hI.t_add (-1)
    have e2 := hI.t_add 0
    rw [show (-1 : ℤ) + m = m - 1 by ring] at e1
    rw [zero_add] at e2
    rw [e1, e2]
    ring
  rw [e] at hword
  rw [← hword]
  have a1 := τ.isConj_alongCurve_add_one hc hp ((t (-1) + t 0) / 2) 0
  rwa [zero_add] at a1

/-- **Crossing numbers of a reduced itinerary are minimal.**  Let `c` be a closed curve with a
reduced itinerary for a wall system: it crosses a wall at each of its `m` wall times of a
period, and never crosses the same wall twice in a row in opposite directions.  Then every
closed curve `c'` freely homotopic to `c` meets each wall `K i` at least as often, in a period,
as `c` does. -/
theorem ncard_le_encard_of_loopHomotopic (hW : IsWallSystem K V s)
    (hI : IsWallItinerary K s c m t j ε) {c' : ℝ → X} (h : LoopHomotopic c c') (i : J) :
    ({k : ℤ | 0 ≤ k ∧ k < m ∧ j k = i}.ncard : ℕ∞) ≤
      {x ∈ Set.Ico (0 : ℝ) 1 | c' x ∈ K i}.encard := by
  classical
  obtain ⟨τ, hτU, hτV⟩ := hW.exists_transport
  obtain ⟨H, hH, h0, h1, hper⟩ := id h
  have hc : Continuous c := by
    have : c = fun x => H (0, x) := funext fun x => (h0 x).symm
    rw [this]
    exact hH.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous c' := by
    have : c' = fun x => H (1, x) := funext fun x => (h1 x).symm
    rw [this]
    exact hH.comp (continuous_const.prodMk continuous_id)
  have hp : Function.Periodic c 1 := fun x => by rw [← h0, ← h0, hper]
  have hp' : Function.Periodic c' 1 := fun x => by rw [← h1, ← h1, hper]
  by_cases hfin : {x ∈ Set.Ico (0 : ℝ) 1 | c' x ∈ K i}.Finite
  swap
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top
  obtain ⟨η, L', hL', hcount⟩ := hW.exists_word_of_finite hτU hτV hc' hp' i hfin
  have hconj : IsConj (FreeGroup.mk (word j ε m)) (FreeGroup.mk L') := by
    rw [hL']
    have a3 := τ.isConj_alongCurve_add_one hc' hp' 0 η
    rw [zero_add] at a3
    exact ((hI.isConj_mk_word_alongCurve hW hτU hτV hc hp).trans
      (τ.isConj_alongCurve_of_loopHomotopic hc hc' h)).trans a3
  have hle := hI.isCyclicallyReduced_word.countP_le_of_isConj hconj fun x => decide (x.1 = i)
  rw [← countP_word]
  exact (Nat.cast_le.2 hle).trans hcount

end IsWallItinerary

end Surface
