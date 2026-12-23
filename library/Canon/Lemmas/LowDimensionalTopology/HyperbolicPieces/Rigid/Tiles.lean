/-
Tiles of the upper half-space by the translates of a domain of a system of cusps.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Rigid.HoroballShrink
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.CuspChart

/-!
# The tiles of a system of cusps

The tile of a system of cusps is a ball about the base point with the part of each horoball over a
ball of `ℝⁿ`.  Its translates cover, a compact set meets finitely many of them, finitely many meet
the tile itself, and the labels of points tending to a boundary point that is not a cusp tend to
that point.

## Main definitions

* `LowDimensionalTopology.tile`.

## Main results

* `LowDimensionalTopology.exists_mem_tile`, `LowDimensionalTopology.finite_mem_tile`, `LowDimensionalTopology.finite_neighbours`.
* `LowDimensionalTopology.tendsto_label`: the labels have the limit of the points.
-/

open OnePoint Real Filter Topology Hyperbolic Hyperbolic.HalfSpaceModel

noncomputable section

namespace LowDimensionalTopology

variable {n k : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p₀ : HalfSpaceModel n} {R : ℝ}

/-- The closed ball about the base point and the parts of the horoballs over balls of `ℝⁿ`. -/
def tile (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) (p₀ : HalfSpaceModel n) (R : ℝ) :
    Set (HalfSpaceModel n) :=
  Metric.closedBall p₀ |R| ∪ ⋃ i, {x | 1 ≤ (a i x).height ∧ ‖horiz (a i x)‖ ≤ |R|}

/-- The base point is in the tile. -/
theorem base_mem_tile (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (p₀ : HalfSpaceModel n) (R : ℝ) : p₀ ∈ tile a p₀ R :=
  .inl (Metric.mem_closedBall_self (abs_nonneg R))

/-- The tile is closed. -/
theorem isClosed_tile : IsClosed (tile a p₀ R) := by
  refine Metric.isClosed_closedBall.union (isClosed_iUnion_of_finite fun i => ?_)
  exact (isClosed_le continuous_const (((EuclideanSpace.proj (Fin.last n)).continuous.comp
    continuous_subtype_val).comp (a i).continuous)).inter
    (isClosed_le (continuous_horiz.comp (a i).continuous).norm continuous_const)

/-- The translates of the tile cover. -/
theorem exists_mem_tile (hc : IsCuspSystem Γ a p₀ R) (x : HalfSpaceModel n) :
    ∃ g ∈ Γ, g⁻¹ x ∈ tile a p₀ R := by
  rcases hc.cover x with ⟨g, hg, hd⟩ | ⟨i, g, hg, hgx⟩
  · refine ⟨g, hg, .inl ?_⟩
    rw [Metric.mem_closedBall, ← g.dist_eq, IsometryEquiv.apply_inv_self]
    exact hd.trans (le_abs_self R)
  · obtain ⟨t, ht, hv⟩ := hc.cocompact i (horiz (a i (g x)))
    obtain ⟨L, v, hL⟩ := hc.exists_eq_similarity ht
    refine ⟨g⁻¹ * t, Γ.mul_mem (Γ.inv_mem hg) ht.1, .inr (Set.mem_iUnion.2 ⟨i, ?_⟩)⟩
    rw [mul_inv_rev, inv_inv, IsometryEquiv.mul_apply]
    have hH := hc.height_eq i t ht (t⁻¹ (g x))
    have hh := hL (t⁻¹ (g x))
    rw [IsometryEquiv.apply_inv_self] at hH hh
    refine ⟨hH ▸ hgx, le_trans ?_ (le_abs_self R)⟩
    rw [hL, IsometryEquiv.apply_symm_apply, hh] at hv
    simpa using hv

/-- A point of the tile at bounded height in the charts is at bounded distance from the base
point. -/
theorem exists_dist_le (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (p₀ : HalfSpaceModel n) (R C : ℝ) : ∃ M : ℝ, |R| ≤ M ∧ ∀ i x, 1 ≤ (a i x).height →
      (a i x).height ≤ C → ‖horiz (a i x)‖ ≤ |R| → dist x p₀ ≤ M := by
  obtain ⟨B, hB⟩ :=
    (Set.finite_range fun i => dist ((a i).symm (mk' 0 1 one_pos)) p₀).bddAbove
  refine ⟨max |R| (1 + (|R| ^ 2 + C ^ 2 + 1) / 2 + B), le_max_left _ _, fun i x h1 h2 h3 => ?_⟩
  refine le_max_of_le_right ((dist_triangle x ((a i).symm (mk' 0 1 one_pos)) p₀).trans
    (add_le_add ?_ (hB ⟨i, rfl⟩)))
  rw [← (a i).dist_eq, IsometryEquiv.apply_symm_apply, ← mul_one (2 : ℝ)]
  exact dist_le_of_bounds (height_mk' _ _ _) one_pos h1 h2 (by simpa using h3)

/-- Over a point of the tile there is one near the base point in the same horoball. -/
theorem exists_projection (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (p₀ : HalfSpaceModel n) (R : ℝ) : ∃ M : ℝ, ∀ y ∈ tile a p₀ R, ∃ z, dist z p₀ ≤ M ∧
      (z = y ∨ ∃ i, 1 ≤ (a i y).height ∧ 1 ≤ (a i z).height) := by
  obtain ⟨M, hRM, hM⟩ := exists_dist_le a p₀ R 1
  refine ⟨M, fun y hy => ?_⟩
  rcases hy with hy | hy
  · exact ⟨y, (Metric.mem_closedBall.1 hy).trans hRM, .inl rfl⟩
  · obtain ⟨i, hy1, hy2⟩ := Set.mem_iUnion.1 hy
    refine ⟨(a i).symm (mk' (horiz (a i y)) 1 one_pos), hM i _ ?_ ?_ ?_, .inr ⟨i, hy1, ?_⟩⟩ <;>
      simp [hy2]

/-- A compact set meets finitely many tiles. -/
theorem finite_mem_tile (hΓ : IsTorsionFreeLattice Γ) (hc : IsCuspSystem Γ a p₀ R)
    {K : Set (HalfSpaceModel n)} (hK : IsCompact K) :
    {g | g ∈ Γ ∧ ∃ x ∈ K, g⁻¹ x ∈ tile a p₀ R}.Finite := by
  have hloc : ∀ y, {g | g ∈ Γ ∧ ∃ x ∈ Metric.closedBall y 1, g⁻¹ x ∈ tile a p₀ R}.Finite := by
    intro y
    have hbound : ∀ M, {g | g ∈ Γ ∧ dist (g p₀) y ≤ M}.Finite := fun M =>
      (hΓ.finite_le p₀ (M + dist y p₀)).subset fun g hg =>
        ⟨hg.1, (dist_triangle (g p₀) y p₀).trans (add_le_add hg.2 le_rfl)⟩
    have hbox : ∀ i, {g | g ∈ Γ ∧ ∃ x ∈ Metric.closedBall y 1,
        1 ≤ (a i (g⁻¹ x)).height ∧ ‖horiz (a i (g⁻¹ x))‖ ≤ |R|}.Finite := by
      intro i
      rcases Set.eq_empty_or_nonempty {g | g ∈ Γ ∧ ∃ x ∈ Metric.closedBall y 1,
        1 ≤ (a i (g⁻¹ x)).height ∧ ‖horiz (a i (g⁻¹ x))‖ ≤ |R|} with he | ⟨g₀, hg₀, x₀, hx₀, hh₀, -⟩
      · rw [he]; exact Set.finite_empty
      have hlow : ∀ {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} {x}, x ∈ Metric.closedBall y 1 →
          1 ≤ (a i (g⁻¹ x)).height → exp (-3) ≤ (a i (g⁻¹ y)).height := fun {g x} hx h => by
        refine le_trans ?_ (height_mul_exp_neg_dist_le (a i (g⁻¹ x)) (a i (g⁻¹ y)))
        rw [(a i).dist_eq, (g⁻¹).dist_eq]
        refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le h)
        exact exp_le_exp.2 (by linarith [Metric.mem_closedBall.1 hx])
      obtain ⟨M, -, hM⟩ := exists_dist_le a p₀ R (exp 1 * (a i (g₀⁻¹ y)).height)
      refine (hbound (M + 1)).subset ?_
      rintro g ⟨hg, x, hx, hh, hv⟩
      refine ⟨hg, ?_⟩
      obtain ⟨-, hs⟩ := hc.separated i i (g⁻¹ * g₀) (Γ.mul_mem (Γ.inv_mem hg) hg₀) (g₀⁻¹ y)
        (hlow hx₀ hh₀) (by rw [IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self];
                           exact hlow hx hh)
      have hH := hc.height_eq i _ hs (g₀⁻¹ y)
      rw [IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self] at hH
      have h1 : (a i (g⁻¹ x)).height ≤ exp 1 * (a i (g₀⁻¹ y)).height := by
        refine (height_le_exp_dist_mul (a i (g⁻¹ y)) (a i (g⁻¹ x))).trans ?_
        rw [(a i).dist_eq, (g⁻¹).dist_eq, hH]
        exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (Metric.mem_closedBall.1 hx))
          (height_pos' _).le
      have h2 := hM i _ hh h1 hv
      rw [← g.dist_eq, IsometryEquiv.apply_inv_self] at h2
      linarith [dist_triangle (g p₀) x y, dist_comm x (g p₀), Metric.mem_closedBall.1 hx]
    refine ((hbound (|R| + 1)).union (Set.finite_iUnion hbox)).subset ?_
    rintro g ⟨hg, x, hx, hy | hy⟩
    · rw [Metric.mem_closedBall, ← g.dist_eq, IsometryEquiv.apply_inv_self] at hy
      exact .inl ⟨hg, by
        linarith [dist_triangle (g p₀) x y, dist_comm x (g p₀), Metric.mem_closedBall.1 hx]⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
      exact .inr (Set.mem_iUnion.2 ⟨i, hg, x, hx, hi⟩)
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => Metric.closedBall y 1)
    fun y _ => Metric.closedBall_mem_nhds y one_pos
  refine (t.finite_toSet.biUnion fun y _ => hloc y).subset ?_
  rintro g ⟨hg, x, hx, hgx⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
  exact Set.mem_iUnion₂.2 ⟨y, hy, hg, x, hxy, hgx⟩

/-- Finitely many translates meet the tile. -/
theorem finite_neighbours (hΓ : IsTorsionFreeLattice Γ) (hc : IsCuspSystem Γ a p₀ R) :
    {f | f ∈ Γ ∧ ∃ x ∈ tile a p₀ R, f⁻¹ x ∈ tile a p₀ R}.Finite := by
  obtain ⟨M, hRM, hM⟩ := exists_dist_le a p₀ R 1
  have hfin := finite_mem_tile hΓ hc (isCompact_closedBall p₀ M)
  refine (hfin.union (hfin.preimage inv_injective.injOn)).subset ?_
  rintro f ⟨hf, x, hx, hfx⟩
  rcases hx with hx | hx
  · exact .inl ⟨hf, x, Metric.closedBall_subset_closedBall hRM hx, hfx⟩
  rcases hfx with hfx | hfx
  · refine .inr ⟨Γ.inv_mem hf, f⁻¹ x, Metric.closedBall_subset_closedBall hRM hfx, ?_⟩
    rw [inv_inv, IsometryEquiv.apply_inv_self]
    exact .inr hx
  obtain ⟨i, hx1, hx2⟩ := Set.mem_iUnion.1 hx
  obtain ⟨j, hy1, hy2⟩ := Set.mem_iUnion.1 hfx
  have he : exp (-3) ≤ 1 := exp_le_one_iff.2 (by norm_num)
  obtain ⟨rfl, hs⟩ := hc.separated i j f⁻¹ (Γ.inv_mem hf) x (he.trans hx1) (he.trans hy1)
  obtain ⟨L, v, hL⟩ := hc.exists_eq_similarity hs
  rw [hL, horiz_similarity, one_smul] at hy2
  set z := (a i).symm (mk' (horiz (a i x)) 1 one_pos)
  refine .inl ⟨hf, z, Metric.mem_closedBall.2 (hM i z ?_ ?_ ?_),
    .inr (Set.mem_iUnion.2 ⟨i, ?_, ?_⟩)⟩ <;> simp [z, hL, hx2, hy2]

/-- The labels of points that tend to a boundary point that is not a cusp tend to it as well. -/
theorem tendsto_label (hc : IsCuspSystem Γ a p₀ R) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ∉ cuspFeet Γ a) {α : Type*} {l : Filter α} {p : α → HalfSpaceModel n}
    {g : α → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
    (hp : Tendsto p l (boundaryNhds (u : OnePoint _))) (hg : ∀ t, g t ∈ Γ)
    (hgp : ∀ t, (g t)⁻¹ (p t) ∈ tile a p₀ R) :
    Tendsto (fun t => g t p₀) l (boundaryNhds (u : OnePoint _)) := by
  obtain ⟨M, hM⟩ := exists_projection a p₀ R
  choose z hz hzp using fun t => hM _ (hgp t)
  refine tendsto_boundaryNhds_of_dist_le (x := fun t => g t (z t)) (D := M) ?_
    fun t => by rw [IsometryEquiv.dist_eq]; exact hz t
  rw [boundaryNhds_coe, tendsto_comap_iff] at hp ⊢
  refine Metric.tendsto_nhds.2 fun δ hδ => ?_
  have hsmall := (tendsto_comap_iff.2 hp).eventually (boundaryNhds_coe u ▸
    eventually_small_horoball hc hu (half_pos hδ))
  filter_upwards [hsmall, Metric.tendsto_nhds.1 hp (δ / 2) (half_pos hδ)] with t ht hpt
  simp only [Function.comp_apply, dist_eq_norm] at hpt ⊢
  have h : ‖(g t (z t)).1 - (p t).1‖ ≤ δ / 2 := by
    rcases hzp t with h | ⟨i, hi, hiz⟩
    · rw [h, IsometryEquiv.apply_inv_self, sub_self, norm_zero]; linarith
    · exact ht i (g t)⁻¹ (Γ.inv_mem (hg t)) hi _ (by rwa [IsometryEquiv.inv_apply_self])
  linarith [norm_sub_le_norm_sub_add_norm_sub (g t (z t)).1 (p t).1 (joinCoord u 0)]

end LowDimensionalTopology
