/-
Covering data of an action on hyperbolic space make its image a torsion-free lattice.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.CoveringData
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice
import Canon.Lemmas.Hyperbolic.Rigidity.TopologicalRigidity
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper

/-!
# Lattices from covering data

An action on hyperbolic space with finite covering data is properly discontinuous, it is
faithful if no listed element other than `1` acts trivially, and a subgroup without elements of
finite order acts
freely.  If in addition a point of a peripheral set that the peripheral group moves no less than
`δ` is near the orbit of the centre, the image of a torsion-free subgroup of finite index is a
torsion-free lattice, to which rigidity applies.

## Main results

* `LowDimensionalTopology.IsCoveringData.injective`, `LowDimensionalTopology.IsCoveringData.finite_dist_le`.
* `LowDimensionalTopology.IsCoveringData.isTorsionFreeLattice`.
-/

open Set Metric Pointwise Topology Hyperbolic Hyperbolic.HalfSpaceModel

namespace LowDimensionalTopology

variable {G X J : Type*} [Group G]

namespace IsCoveringData

section Proper

variable [MetricSpace X] [ProperSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
  [MulAction G X] [IsIsometricSMul G X] {o : X} {R r : ℝ} {H : J → Set X} {P : J → Subgroup G}
  {E : Set G} {F : (j : J) → Set (G ⧸ P j)} (h : IsCoveringData o R r H P E F)

include h in
omit [ProperSpace X] in
/-- Two elements that move the centre nearly alike differ by a listed element. -/
theorem inv_mul_mem {g g' : G} (hd : dist (g • o) (g' • o) < R) : g⁻¹ * g' ∈ E := by
  refine h.mem_of_meet ⟨(g⁻¹ * g') • o, ?_, smul_mem_smul_set (mem_ball_self h.radius_pos)⟩
  rwa [mem_ball', ← dist_smul g, smul_smul, mul_inv_cancel_left]

include h in
/-- Only finitely many elements move a point by at most a bound. -/
theorem finite_dist_le (hE : E.Finite) (x : X) (M : ℝ) : {g : G | dist (g • x) x ≤ M}.Finite := by
  have hsub : {g : G | dist (g • x) x ≤ M} ⊆
      {g | g • o ∈ closedBall o (2 * dist x o + M)} := fun g hg => by
    rw [mem_ofPred_eq] at hg
    rw [mem_ofPred_eq, mem_closedBall]
    linarith [dist_triangle (g • o) (g • x) o, dist_triangle (g • x) x o,
      (dist_smul g o x : dist (g • o) (g • x) = dist o x), dist_comm o x]
  refine Finite.subset ?_ hsub
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall o (2 * dist x o + M)) (half_pos h.radius_pos)
  have : ∀ y : X, {g : G | g • o ∈ ball y (R / 2)}.Finite := fun y => by
    rcases eq_empty_or_nonempty {g : G | g • o ∈ ball y (R / 2)} with he | ⟨g, hg⟩
    · rw [he]
      exact finite_empty
    · refine (hE.image (g * ·)).subset fun g' hg' => ⟨g⁻¹ * g', h.inv_mul_mem ?_, by simp⟩
      calc dist (g • o) (g' • o) ≤ dist (g • o) y + dist (g' • o) y := dist_triangle_right _ _ _
        _ < R / 2 + R / 2 := add_lt_add hg hg'
        _ = R := add_halves R
  refine (ht.biUnion fun y _ => this y).subset fun g hg => ?_
  obtain ⟨y, hy, hgy⟩ := mem_iUnion₂.1 (hcov hg)
  exact mem_iUnion₂.2 ⟨y, hy, hgy⟩

include h in
omit [ProperSpace X] in
/-- The action is faithful if no listed element other than `1` acts trivially. -/
theorem eq_one_of_forall_smul_eq (hker : ∀ u ∈ E, (∀ x : X, u • x = x) → u = 1) {g : G}
    (hg : ∀ x : X, g • x = x) : g = 1 :=
  hker g (h.mem_of_meet ⟨o, mem_ball_self h.radius_pos, by
    simpa only [hg] using (smul_mem_smul_set (a := g) (mem_ball_self (x := o) h.radius_pos))⟩) hg

include h in
/-- A torsion-free subgroup acts freely. -/
theorem eq_one_of_smul_eq (hE : E.Finite) (K : Subgroup G)
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) {g : G} (hgK : g ∈ K) {x : X}
        (hg : g • x = x) : g = 1 := by
  have hfix : ∀ k : ℕ, g ^ k • x = x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hg, ih]
  have hfin : (range fun k : ℕ => g ^ k).Finite :=
    (h.finite_dist_le hE x 0).subset fun _ ⟨k, hk⟩ => by simp [← hk, hfix]
  obtain ⟨a, b, hab, he⟩ := hfin.exists_lt_map_eq_of_forall_mem (f := fun k : ℕ => g ^ k)
    fun k => mem_range_self k
  have h1 : g ^ (b - a) = 1 := by
    have : g ^ a * g ^ (b - a) = g ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' hab.le]
      exact he.symm
    simpa using this
  exact htf g hgK (isOfFinOrder_iff_pow_eq_one.2 ⟨b - a, by omega, h1⟩)

end Proper

section Lattice

variable {n : ℕ} [MulAction G (HalfSpaceModel n)] [IsIsometricSMul G (HalfSpaceModel n)]
  {o : HalfSpaceModel n} {R r : ℝ} {H : J → Set (HalfSpaceModel n)} {P : J → Subgroup G}
  {E : Set G} {F : (j : J) → Set (G ⧸ P j)} (h : IsCoveringData o R r H P E F)
  (ρ : G →* (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (hρ : ∀ g x, ρ g x = g • x)

include h hρ in
/-- The representation is injective. -/
theorem injective (hker : ∀ u ∈ E, ρ u = 1 → u = 1) : Function.Injective ρ :=
  (injective_iff_map_eq_one ρ).2 fun g hg => h.eq_one_of_forall_smul_eq
    (fun u hu hu' => hker u hu (IsometryEquiv.ext fun x => by rw [hρ, hu']; rfl))
    fun x => by rw [← hρ, hg]; rfl

include h hρ in
/-- The image of a torsion-free subgroup of finite index is a torsion-free lattice if thick points
of the peripheral sets are near the orbit. -/
theorem isTorsionFreeLattice [Finite J] (hE : E.Finite) (K : Subgroup G)
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) [K.Normal] [K.FiniteIndex]
    (hthick : ∀ j, ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ x ∈ H j,
      (∀ p ∈ P j, p ∈ K → ρ p ≠ 1 → δ ≤ dist (p • x) x) → ∃ g : G, dist x (g • o) ≤ D) :
    IsTorsionFreeLattice (K.map ρ) where
  free := by
    rintro _ ⟨g, hgK, rfl⟩ x hx
    rw [h.eq_one_of_smul_eq hE K htf hgK ((hρ g x).symm.trans hx), map_one]
  finite_le x M := ((h.finite_dist_le hE x M).image ρ).subset fun _ ⟨⟨g, _, hg⟩, hd⟩ =>
    ⟨g, by simpa [← hg, hρ] using hd, hg⟩
  exists_card_le δ hδ := by
    choose D hD using fun j => hthick j δ hδ
    have := Fintype.ofFinite J
    obtain ⟨D', hD'⟩ : ∃ D', R ≤ D' ∧ ∀ j, D j ≤ D' := by
      obtain ⟨D', hD'⟩ := ((finite_range D).insert R).bddAbove
      exact ⟨D', hD' (mem_insert _ _), fun j => hD' (mem_insert_of_mem _ (mem_range_self j))⟩
    obtain ⟨D'', hD''⟩ : ∃ D'', ∀ q : G ⧸ K, dist (q.out • o) o ≤ D'' := by
      obtain ⟨D'', hD''⟩ := (finite_range fun q : G ⧸ K => dist (q.out • o) o).bddAbove
      exact ⟨D'', fun q => hD'' (mem_range_self q)⟩
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
      (isCompact_closedBall o (D' + D'')) (half_pos hδ)
    refine ⟨ht.toFinset.card, fun s hs hsep => ?_⟩
    have hnear : ∀ x ∈ s, ∃ g : K, ∃ y ∈ t, dist ((g : G) • x) y < δ / 2 := by
      intro x hx
      obtain ⟨g, hg⟩ : ∃ g : G, dist x (g • o) ≤ D' := by
        obtain ⟨g, hg⟩ | ⟨j, g, y, hy, hgy⟩ := h.exists_mem_or_mem x
        · exact ⟨g, hg.le.trans hD'.1⟩
        · have hth : ∀ p ∈ P j, p ∈ K → ρ p ≠ 1 → δ ≤ dist (p • y) y := fun p _ hpK hp => by
            have := hs x hx (ρ (g * p * g⁻¹)) ⟨_, ‹K.Normal›.conj_mem p hpK g, rfl⟩
              (by rwa [map_mul, map_mul, map_inv, ne_eq, conj_eq_one_iff])
            have hgy' : g • y = x := hgy
            rwa [hρ, ← hgy', smul_smul, inv_mul_cancel_right, mul_smul, dist_smul] at this
          obtain ⟨k, hk⟩ := hD j y hy hth
          refine ⟨g * k, ?_⟩
          have hgy' : g • y = x := hgy
          rw [← hgy', mul_smul, dist_smul]
          exact hk.trans (hD'.2 j)
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul K g
      set τ := (g : G ⧸ K).out with hτ
      set k := τ * (c : G)⁻¹ * τ⁻¹ with hk
      have hk' : k ∈ K := ‹K.Normal›.conj_mem _ (K.inv_mem c.2) τ
      have hgk : k * τ = g := by rw [hk, inv_mul_cancel_right, hc, mul_inv_cancel_right]
      have hmem : k⁻¹ • x ∈ closedBall o (D' + D'') := by
        rw [mem_closedBall]
        refine (dist_triangle _ (τ • o) o).trans (add_le_add ?_ (hD'' _))
        rwa [← dist_smul k, smul_inv_smul, smul_smul, hgk]
      obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (hcov hmem)
      exact ⟨⟨_, K.inv_mem hk'⟩, y, hy, hd⟩
    choose g y hy hd using hnear
    classical
    refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ s then y x hx else x)
      (fun x hx => by simpa [show x ∈ s from hx] using hy x hx) fun x hx x' hx' he => ?_
    by_contra hne
    simp only [show x ∈ s from hx, show x' ∈ s from hx', dite_true] at he
    have := hsep x hx x' hx' hne (ρ (((g x' hx' : G))⁻¹ * g x hx))
      ⟨_, K.mul_mem (K.inv_mem (g x' hx').2) (g x hx).2, rfl⟩
    rw [hρ, ← dist_smul (g x' hx' : G), smul_smul, mul_inv_cancel_left] at this
    have h2 := hd x' hx'
    rw [← he] at h2
    linarith [dist_triangle_right ((g x hx : G) • x) ((g x' hx' : G) • x') (y x hx), hd x hx]

end Lattice

end IsCoveringData

end LowDimensionalTopology
