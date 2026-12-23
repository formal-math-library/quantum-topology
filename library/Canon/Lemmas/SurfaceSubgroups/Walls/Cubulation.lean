/-
The cube complex of a wall system of a cocompact group of isometries of hyperbolic 3-space.
-/
import Canon.Lemmas.SurfaceSubgroups.Pocset.Quotient
import Canon.Lemmas.SurfaceSubgroups.Walls.Orientation
import Canon.Lemmas.SurfaceSubgroups.Walls.System

/-!
# Cubulation by walls of bounded geometry

Bergeron and Wise: when a torsion-free discrete cocompact group of isometries of hyperbolic
3-space has a system of walls at infinity, finite above every diameter and separating the ends of
all geodesics, it acts freely and cocompactly on the CAT(0) cube complex dual to the walls.

Crossing walls have meeting frontiers, so one point sees all walls of a crossing family as big;
moved into a compact set, they are among finitely many. A point chooses the big side of all but
finitely many walls. A sequence of group elements tending to a point at infinity eventually
flips the infinitely many walls that have that point in their small side, so it fixes no vertex.

* `SurfaceSubgroups.Walls.exists_cubulation`: the theorem for a wall system.
-/

open Set Metric Filter Topology
open scoped Pointwise

namespace SurfaceSubgroups.Walls

open Hyperbolic UpperHalfSpace Pocset

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (W : WallSystem Γ)

/-- The halfspaces of a wall system: the sides of its walls. -/
@[ext]
structure Side where
  /-- The open set of the sphere at infinity. -/
  carrier : Set IdealSphere
  mem : carrier ∈ W.sides

variable {W}

/-- Sides are ordered by inclusion. -/
instance : PartialOrder (Side W) := PartialOrder.lift Side.carrier fun _ _ h => Side.ext h

/-- The complementary halfspace is the exterior. -/
instance : Compl (Side W) := ⟨fun a => ⟨outside a.carrier, W.outside_mem _ a.mem⟩⟩

/-- The sides of a wall system form a pocset. -/
instance : IsPocset (Side W) where
  compl_compl a := Side.ext (W.isWallSide _ a.mem).outside_outside
  compl_le_compl h := outside_subset_outside h
  not_le_compl a := (W.isWallSide _ a.mem).not_subset_outside

/-- The group acts on the sides by its action on the sphere at infinity. -/
instance : MulAction Γ (Side W) where
  smul g a := ⟨idealHomeo (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' a.carrier,
    W.image_mem g g.2 _ a.mem⟩
  one_smul a := Side.ext <| by
    show idealHomeo (1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' a.carrier = a.carrier
    exact (image_congr fun ξ _ => idealMap_one ξ).trans (image_id _)
  mul_smul g h a := Side.ext <| by
    show idealHomeo ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) * h) '' a.carrier =
      idealHomeo (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) ''
        (idealHomeo (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' a.carrier)
    rw [image_image]
    exact image_congr fun ξ _ => idealMap_mul _ _ ξ

/-- The sides with two frontier points at distance at least `ε`. -/
def largeSides (W : WallSystem Γ) (ε : ℝ) : Set (Side W) :=
  {a | ∃ p ∈ frontier a.carrier, ∃ q ∈ frontier a.carrier, ε ≤ dist p q}

/-- Above each diameter there are finitely many sides. -/
theorem finite_largeSides {ε : ℝ} (hε : 0 < ε) : (largeSides W ε).Finite :=
  Set.Finite.of_finite_image ((W.finite_large ε hε).subset (by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.mem, ha⟩)) fun a _ b _ h => Side.ext h

/-- The frontier of the exterior of a side of a system is the frontier of the side. -/
theorem frontier_compl (a : Side W) : frontier aᶜ.carrier = frontier a.carrier :=
  (W.isWallSide _ a.mem).frontier_outside

/-- Sides that are not large have, over a compact set of points, a side big from all of them. -/
theorem exists_big_of_notMem_large {K : Set UpperHalfSpace} (hK : IsCompact K) :
    ∃ r > 0, ∀ a : Side W, a ∉ largeSides W r →
      (∀ x ∈ K, IsBigFrom x a.carrier) ∨ ∀ x ∈ K, IsBigFrom x aᶜ.carrier := by
  obtain ⟨r, hr, h⟩ := exists_isBigFrom_of_frontier_small hK
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨V, hV, hbig⟩ := h _ (W.isWallSide _ a.mem)
    fun p hp q hq => le_of_not_ge fun hpq => ha ⟨p, hp, q, hq, hpq⟩
  rcases hV with rfl | rfl
  · exact Or.inl hbig
  · exact Or.inr hbig

/-- A side below a given side does not have an arbitrarily small complement. -/
theorem exists_radius_not_le (a : Side W) :
    ∃ r > 0, ∀ b : Side W, b ≤ a → ¬∀ p ∉ b.carrier, ∀ q ∉ b.carrier, dist p q ≤ r := by
  have h := W.isWallSide _ a.mem
  obtain ⟨p, hp⟩ := h.outside_nonempty
  obtain ⟨q, hq⟩ := h.frontier_nonempty
  have hq' : q ∉ a.carrier := by
    rw [frontier, h.isOpen.interior_eq] at hq
    exact hq.2
  have hpq : p ≠ q := fun e => by
    rw [← h.frontier_outside, frontier, (isOpen_outside _).interior_eq] at hq
    exact hq.2 (e ▸ hp)
  refine ⟨dist p q / 2, half_pos (dist_pos.2 hpq), fun b hb hcon => ?_⟩
  have := hcon p (fun hpb => Set.disjoint_left.1 (disjoint_outside _) (hb hpb) hp) q
    fun hqb => hq' (hb hqb)
  linarith [dist_pos.2 hpq]

/-- A wall system has a base orientation containing every side that is big from the centre. -/
theorem exists_base (W : WallSystem Γ) :
    ∃ o : Base (Side W), ∀ a : Side W, IsBigFrom basePoint a.carrier → a ∈ o.carrier := by
  obtain ⟨r, hr, hbig⟩ := exists_big_of_notMem_large (W := W)
    (isCompact_singleton (x := basePoint))
  have hund : {a : Side W | ¬IsBigFrom basePoint a.carrier ∧
      ¬IsBigFrom basePoint aᶜ.carrier}.Finite :=
    (finite_largeSides hr).subset fun a ha => by
      by_contra hl
      rcases hbig a hl with h | h
      · exact ha.1 (h _ rfl)
      · exact ha.2 (h _ rfl)
  obtain ⟨ω, hω, hsub⟩ := exists_isOrientation_superset
    (S := {a : Side W | IsBigFrom basePoint a.carrier})
    (fun a ha b hb => IsBigFrom.not_subset_outside ha hb) hund
  refine ⟨⟨ω, hω, fun a => ?_⟩, fun a ha => hsub ha⟩
  obtain ⟨δ, hδ, hδa⟩ := exists_radius_not_le a
  set ρ := min (1 / 4 : ℝ) (δ / 2) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine (finite_largeSides (W := W) hρ0).subset fun b hb => ?_
  by_contra hl
  have hsmall : ∀ p ∈ frontier b.carrier, ∀ q ∈ frontier b.carrier, dist p q ≤ ρ :=
    fun p hp q hq => le_of_not_ge fun hpq => hl ⟨p, hp, q, hq, hpq⟩
  obtain ⟨V, hV, hd⟩ := exists_side_dist_le (W.isWallSide _ b.mem) hρ0.le hsmall
  have hbigV : IsBigFrom basePoint V := fun p hp q hq => by
    rw [visualDist_basePoint]
    have := hd p hp q hq
    have := min_le_left (1 / 4 : ℝ) (δ / 2)
    have := dist_nonneg (x := p) (y := q)
    linarith
  rcases hV with rfl | rfl
  · exact hδa b hb.2 fun p hp q hq => (hd p hp q hq).trans (by
      linarith [min_le_right (1 / 4 : ℝ) (δ / 2)])
  · exact (hω.mem_iff b).1 hb.1 (hsub hbigV)

variable {o : Base (Side W)} (ho : ∀ a : Side W, IsBigFrom basePoint a.carrier → a ∈ o.carrier)

/-- Translates of sides that are big from the centre are big from the translated centre. -/
theorem isBigFrom_smul (g : Γ) (a : Side W) :
    IsBigFrom ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) basePoint) (g • a).carrier ↔
      IsBigFrom basePoint a.carrier :=
  isBigFrom_image

include ho in
/-- A side that is big from a translated centre is in the translated base orientation. -/
theorem mem_smul_base {g : Γ} {a : Side W}
    (ha : IsBigFrom ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) basePoint) a.carrier) :
    a ∈ g • o.carrier := by
  rw [mem_smul_set_iff_inv_smul_mem]
  refine ho _ ((isBigFrom_smul g _).1 ?_)
  rwa [smul_inv_smul]

include ho in
/-- The action moves the base orientation finitely. -/
theorem isBaseAction : IsBaseAction Γ o where
  smul_le_smul g {_ _} h := image_mono h
  smul_compl g a := Side.ext (image_outside _ _)
  finite_smul_diff g := by
    obtain ⟨r, hr, hbig⟩ := exists_big_of_notMem_large (W := W)
      ((isCompact_singleton (x := basePoint)).insert
        ((g : UpperHalfSpace ≃ᵢ UpperHalfSpace) basePoint))
    refine (finite_largeSides (W := W) hr).subset fun a ha => ?_
    by_contra hl
    rcases hbig a hl with h | h
    · exact ha.2 (ho a (h _ (Or.inr rfl)))
    · have h₁ := mem_smul_base ho (g := g) (a := aᶜ) (h _ (Or.inl rfl))
      have h₂ := ha.1
      rw [mem_smul_set_iff_inv_smul_mem] at h₁ h₂
      rw [show g⁻¹ • aᶜ = (g⁻¹ • a)ᶜ from Side.ext (image_outside _ _)] at h₁
      exact (o.isOrientation.mem_iff _).1 h₂ h₁

/-- Pairwise crossing walls can be moved to walls of diameter above a fixed bound. -/
theorem exists_smul_subset_large {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ x, ∃ g ∈ Γ, g x ∈ K) (W : WallSystem Γ) :
    ∃ ε > 0, ∀ T : Set (Side W), T.Finite →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ≠ bᶜ → Crosses a b) →
      ∃ g : Γ, g • T ⊆ largeSides W ε := by
  obtain ⟨m, M, -, hM, hb⟩ := exists_pos_visualDist_bounds hK
  refine ⟨1 / (8 * M), by positivity, fun T hT hcross => ?_⟩
  have hmeet : ∀ U ∈ Side.carrier '' T, ∀ V ∈ Side.carrier '' T,
      (frontier U ∩ frontier V).Nonempty := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb', rfl⟩
    by_cases hab : a = b
    · subst hab
      simpa using (W.isWallSide _ a.mem).frontier_nonempty
    by_cases hab' : a = bᶜ
    · subst hab'
      rw [frontier_compl, inter_self]
      exact (W.isWallSide _ b.mem).frontier_nonempty
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hcross a ha b hb' hab hab'
    exact inter_frontier_nonempty_of_crosses (W.isWallSide _ a.mem) (W.isWallSide _ b.mem)
      h₁ h₂ h₃ h₄
  obtain ⟨x, hx⟩ := exists_common_point (hT.image Side.carrier)
    (by rintro _ ⟨a, -, rfl⟩; exact W.isWallSide _ a.mem) hmeet
    (by rintro _ ⟨a, -, rfl⟩; exact W.exists_ne_of_mem a.mem)
  obtain ⟨g, hg, hgx⟩ := hcov x
  refine ⟨⟨g, hg⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := hx _ ⟨a, ha, rfl⟩
  refine ⟨idealMap g p, ?_, idealMap g q, ?_, ?_⟩
  · show _ ∈ frontier (idealHomeo g '' a.carrier)
    rw [← (idealHomeo g).image_frontier]
    exact mem_image_of_mem _ hp
  · show _ ∈ frontier (idealHomeo g '' a.carrier)
    rw [← (idealHomeo g).image_frontier]
    exact mem_image_of_mem _ hq
  · have h := (hb _ hgx (idealMap g p) (idealMap g q)).2
    rw [visualDist_idealMap] at h
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- The dual complex has bounded dimension. -/
theorem bounded {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ x, ∃ g ∈ Γ, g x ∈ K) : Bounded o := by
  obtain ⟨ε, hε, h⟩ := exists_smul_subset_large hK hcov W
  refine ⟨(largeSides W ε).ncard, fun σ hσ => ?_⟩
  obtain ⟨g, hg⟩ := h (free o σ) hσ.finite_free fun a ha b hb hab _ => hσ.crosses ha hb hab
  rw [← ncard_image_of_injective (free o σ) (MulAction.injective g)]
  exact ncard_le_ncard hg (finite_largeSides hε)

include ho in
/-- An element of infinite order of a discrete group fixes no vertex of the dual complex. -/
theorem pow_smul_ne {g : Γ} (hg : ¬IsOfFinOrder g)
    (hdisc : ∀ R, {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      f ∈ Γ ∧ dist basePoint (f basePoint) ≤ R}.Finite)
    {k : ℕ} (hk : 0 < k) {ω : Set (Side W)} (hω : IsCube o ω) (hfree : free o ω = ∅) :
    g ^ k • ω ≠ ω := by
  intro hfix
  have hG := isBaseAction ho
  set h := g ^ k with hh
  have hinj : Function.Injective fun n : ℕ => h ^ n := by
    intro a b hab
    simp only [hh, ← pow_mul] at hab
    exact Nat.eq_of_mul_eq_mul_left hk ((injective_pow_iff_not_isOfFinOrder.2 hg) hab)
  have hfixn : ∀ n : ℕ, h ^ n • ω = ω := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
  have hωor := hω.isOrientation hfree
  set x : ℕ → UpperHalfSpace := fun n => ((h ^ n : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) basePoint
  have hleave : ∀ K : Set UpperHalfSpace, IsCompact K → ∀ᶠ n in atTop, x n ∉ K := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall basePoint
    have hfin : {n : ℕ | x n ∈ K}.Finite :=
      ((hdisc R).preimage (f := fun n : ℕ => ((h ^ n : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace))
        (Subtype.val_injective.comp hinj).injOn).subset fun n hn => ⟨(h ^ n).2, by
          have := hR hn
          rwa [mem_closedBall, dist_comm] at this⟩
    rw [← Nat.cofinite_eq_atTop]
    exact hfin.eventually_cofinite_notMem
  obtain ⟨φ, ξ, hφ, hlim⟩ := exists_subseq_tendsto_ballPoint hleave
  -- the size of the change of the base orientation is bounded
  have hdiff₁ : (ω \ o.carrier).Finite := hω.finite_diff
  have hdiff₂ : (o.carrier \ ω).Finite :=
    (hdiff₁.image compl).subset fun a ha => ⟨aᶜ,
      ⟨(hωor.compl_mem_iff a).2 ha.2, (o.isOrientation.mem_iff a).1 ha.1⟩, compl_compl' a⟩
  set N := (ω \ o.carrier).ncard + (o.carrier \ ω).ncard
  obtain ⟨T, hTsub, hTcard⟩ := ((W.infinite_setOf_small_side ξ).preimage
    (f := Side.carrier) fun U hU => ⟨⟨U, hU.1⟩, rfl⟩).exists_subset_card_eq (N + 1)
  -- far along the sequence all these walls are flipped
  obtain ⟨δ, hδ, hTδ⟩ : ∃ δ > 0, ∀ a ∈ T, ∀ p ∉ a.carrier, δ ≤ dist p ξ := by
    have hopen : IsOpen (⋂ a ∈ T, a.carrier) :=
      isOpen_biInter_finset fun a _ => (W.isWallSide _ a.mem).isOpen
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen ξ
      (mem_iInter₂.2 fun a ha => (hTsub ha).2.1)
    exact ⟨δ, hδ, fun a ha p hp => le_of_not_gt fun hlt =>
      hp (mem_iInter₂.1 (hball (mem_ball.2 hlt)) a ha)⟩
  obtain ⟨n, hn⟩ := (eventually_visualDist_lt hlim hδ (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  have hflip : (T : Set (Side W)) ⊆ h ^ φ n • o.carrier \ o.carrier := by
    intro a ha
    refine ⟨mem_smul_base ho fun p hp q hq => hn p q (hTδ a ha p hp) (hTδ a ha q hq), ?_⟩
    exact fun hao => (o.isOrientation.mem_iff a).1 hao (ho aᶜ (hTsub ha).2.2)
  have hbound : h ^ φ n • o.carrier \ o.carrier ⊆
      (h ^ φ n • (o.carrier \ ω)) ∪ (ω \ o.carrier) := by
    rintro a ⟨ha, hao⟩
    by_cases haω : a ∈ ω
    · exact Or.inr ⟨haω, hao⟩
    · refine Or.inl ?_
      rw [smul_set_sdiff, hfixn]
      exact ⟨ha, haω⟩
  have hle := ncard_le_ncard (hflip.trans hbound) (hdiff₂.smul_set.union hdiff₁)
  rw [ncard_coe_finset, hTcard] at hle
  have := (ncard_union_le (h ^ φ n • (o.carrier \ ω)) (ω \ o.carrier))
  rw [← image_smul, ncard_image_of_injective _ (MulAction.injective _)] at this
  rw [← image_smul] at hle
  omega

omit o in
/-- A torsion-free discrete cocompact group of isometries of hyperbolic 3-space with a wall
system acts freely and cocompactly by cubical maps on a CAT(0) cube complex. -/
theorem exists_cubulation (W : WallSystem Γ) {K : Set UpperHalfSpace} (hK : IsCompact K)
    (hcov : ∀ x, ∃ g ∈ Γ, g x ∈ K)
    (hdisc : ∀ R, {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      f ∈ Γ ∧ dist basePoint (f basePoint) ≤ R}.Finite)
    (htf : ∀ g : Γ, g ≠ 1 → ¬IsOfFinOrder g) :
    ∃ (X : Type) (_ : TopologicalSpace X) (C : CubeComplex X) (_ : MulAction Γ X),
      C.IsCATZero ∧ C.IsCubicalAction Γ ∧ IsCancelSMul Γ X ∧ ProperlyDiscontinuousSMul Γ X ∧
        CompactSpace (MulAction.orbitRel.Quotient Γ X) := by
  obtain ⟨o, ho⟩ := exists_base W
  have := isBaseAction ho
  have hb : Bounded o := bounded hK hcov
  have hfree : ∀ g : Γ, g ≠ 1 → ∀ p : Point o, g • p ≠ p := fun g hg p =>
    smul_ne_self (fun f hf k hk ω hω hfr => pow_smul_ne ho (htf f hf) hdisc hk hω hfr) hg p
  refine ⟨Point o, inferInstance, complex o hb, inferInstance, isCATZero hb, isCubicalAction hb,
    isCancelSMul hfree, properlyDiscontinuousSMul hb hfree, compactSpace_quotient hb ?_⟩
  obtain ⟨ε, hε, h⟩ := exists_smul_subset_large hK hcov W
  exact ⟨_, (finite_largeSides (W := W) hε).finite_subsets, fun T hT =>
    h T hT.finite hT.crosses⟩

end SurfaceSubgroups.Walls
