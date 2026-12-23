/-
Systems of moves on blocks.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Frame
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Uniform
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Basic

/-!
# Systems of moves on blocks

An isotopy which fixes a cone-locus, run to the time `lam * σ`, is approximated on each block by
its value at the centre, after a small move of the model block.  In a system of patches the
corrected maps agree where blocks meet, for the colours treated so far.  Where the isotopy does
not depend on the centre over a region around the block, the move is the identity.

## Main definitions

* `Topology.LocusFrame.blockValue`: the map on a block.
* `Topology.LocusFrame.StillOn`: the isotopy at time `lam * σ` does not depend on the centre.
* `Topology.LocusFrame.IsPatchSystem`.

## Main results

* `Topology.LocusFrame.IsPatchSystem.refl`: the empty system.
* `Topology.LocusFrame.IsPatchSystem.eventually_piece`: the map of a neighbour is close to the
  one of a block.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

/-- The basic of a chart. -/
abbrev BasicChart.Basic {X : StratifiedSpace.{0}}
    (φ : BasicChart ConicallySmoothStructure X) : Type :=
  EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier

variable {Y : ConicallySmoothStratifiedSpace}

/-- Points close in a space to a point of a compact part of a chart are close in the chart. -/
theorem exists_nhdsSet_diagonal_chart {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}
    (hφ : φ ∈ Y.charts) {X : Set φ.Basic} (hX : IsCompact X) {W : Set (φ.Basic × φ.Basic)}
    (hW : W ∈ 𝓝ˢ (diagonal φ.Basic)) :
    ∃ V ∈ 𝓝ˢ (diagonal Y.carrier), ∀ x ∈ X, ∀ y, (φ.map x, y) ∈ V →
      ∃ x', y = φ.map x' ∧ (x, x') ∈ W := by
  have hemb := Y.str.isOpenEmbedding_map hφ
  refine ⟨(φ.map '' X)ᶜ ×ˢ univ ∪ Prod.map φ.map φ.map '' W, mem_nhdsSet_iff_forall.2 ?_,
    fun x hx y h => ?_⟩
  · rintro ⟨y, y'⟩ (rfl : y = y')
    by_cases hy : y ∈ φ.map '' X
    · obtain ⟨x, -, rfl⟩ := hy
      exact mem_of_superset ((hemb.prodMap hemb).isOpenMap.image_mem_nhds
        (mem_nhdsSet_iff_forall.1 hW (x, x) rfl)) subset_union_right
    · exact mem_of_superset (((hX.image hemb.continuous).isClosed.isOpen_compl.prod
        isOpen_univ).mem_nhds (show (y, y) ∈ (φ.map '' X)ᶜ ×ˢ univ from ⟨hy, trivial⟩))
        subset_union_left
  · obtain ⟨⟨x₁, x₂⟩, hw, he⟩ := h.resolve_left fun h => h.1 ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact ⟨x₂, h2.symm, by rwa [← hemb.injective h1]⟩

namespace Conical

variable {d : ℕ} {X : Type}

theorem toBlock_injective (b : ℕ × (Fin d → ℤ)) :
    Function.Injective (toBlock (X := X) b) :=
  Function.LeftInverse.injective fun x => affineInv_affine (dyadic_ne_zero b.1) (centre b) x

/-- The inverse of a relative position. -/
abbrev neighbourInv (t : ℤ × (Fin d → ℤ)) : EuclideanSpace ℝ (Fin d) × OpenCone X →
    EuclideanSpace ℝ (Fin d) × OpenCone X :=
  affineInv ((2 : ℝ≥0) ^ t.1) ((2 : ℝ)⁻¹ • lattice t.2)

theorem neighbourInv_neighbourMap (t : ℤ × (Fin d → ℤ))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) : neighbourInv t (neighbourMap t x) = x :=
  affineInv_affine (zpow_ne_zero _ two_ne_zero) _ x

theorem neighbourMap_neighbourInv (t : ℤ × (Fin d → ℤ))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) : neighbourMap t (neighbourInv t x) = x :=
  affine_affineInv (zpow_ne_zero _ two_ne_zero) _ x

/-- A block at a relative position has its centre near and its level next to the given one. -/
theorem centre_eq_of_neighbour [Nonempty (OpenCone X)] {b b' : ℕ × (Fin d → ℤ)}
    {t : ℤ × (Fin d → ℤ)}
    (h : ∀ y : EuclideanSpace ℝ (Fin d) × OpenCone X,
      toBlock b (neighbourMap t y) = toBlock b' y) :
    centre b' = centre b + (dyadic b.1 : ℝ) • (2 : ℝ)⁻¹ • lattice t.2 := by
  simpa [toBlock, neighbourMap, affine] using
    (congrArg Prod.fst (h (0, Classical.arbitrary _))).symm

/-- The size of the region on which an isotopy has to be still for `n` colours. -/
def stillRadius (d n : ℕ) : ℝ := 3 ^ n * (6 * (d + 1) * (d + 2))

theorem norm_lattice_le {t : ℤ × (Fin d → ℤ)} (ht : t ∈ neighbours d) :
    ‖(2 : ℝ)⁻¹ • lattice t.2‖ ≤ 3 * (d + 1) * (d + 2) := by
  have hj : ∀ j, ‖lattice t.2 j‖ ≤ 6 * (d + 2) := fun j => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 ht).2 j)
    rw [lattice_apply, Real.norm_eq_abs, abs_le]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have h : ‖lattice t.2‖ ^ 2 ≤ ((d + 1) * (6 * (d + 2)) : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ j, ‖lattice t.2 j‖ ^ 2 ≤ ∑ _j : Fin d, ((6 * (d + 2)) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hj j) 2
      _ ≤ _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [mul_pow ((d : ℝ) + 1)]
            exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  linarith

end Conical

open Conical

namespace LocusFrame

variable {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (F : LocusFrame φ E)

/-- The map on a block: the move of the model, then the isotopy at the time of the centre. -/
def blockValue (σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ)
    (Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y) (b : ℕ × (Fin φ.dim → ℤ)) (p : ℝ × E)
    (x : φ.Basic) : Y.carrier :=
  F.family.fn ((p.1 * σ (p.2, centre b), p.2),
    φ.map (toBlock b (φ.read (Ψ b).fn ((p, x.1), x.2))))

/-- Over the parameter `e` the isotopy at the times `lam * σ` does not depend on the centre, for
centres and points within `ρ` of `q` on the cone-locus. -/
def StillOn (σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ) (e : E)
    (q : EuclideanSpace ℝ (Fin φ.dim)) (ρ : ℝ) : Prop :=
  ∀ q' ∈ Metric.closedBall q ρ, ∀ q'' ∈ Metric.closedBall q ρ, ∀ x : φ.Basic, ‖x.1 - q‖ ≤ ρ →
    (OpenCone.radius x.2 : ℝ) ≤ ρ → ∀ lam ∈ Icc (-3 : ℝ) 3,
      F.family.fn ((lam * σ (e, q'), e), φ.map x) = F.family.fn ((lam * σ (e, q''), e), φ.map x)

variable {F}

theorem StillOn.mono {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ} {e : E}
    {q q₁ : EuclideanSpace ℝ (Fin φ.dim)} {ρ ρ₁ : ℝ} (h : F.StillOn σ e q ρ)
    (hq : ‖q₁ - q‖ + ρ₁ ≤ ρ) : F.StillOn σ e q₁ ρ₁ := by
  have hd : ∀ z, ‖z - q₁‖ ≤ ρ₁ → ‖z - q‖ ≤ ρ := fun z hz =>
    (norm_sub_le_norm_sub_add_norm_sub z q₁ q).trans (by linarith)
  intro q' hq' q'' hq'' x hx hx' lam hlam
  rw [mem_closedBall_iff_norm] at hq' hq''
  exact h q' (mem_closedBall_iff_norm.2 (hd _ hq')) q'' (mem_closedBall_iff_norm.2 (hd _ hq''))
    x (hd _ hx) (hx'.trans (by linarith [norm_nonneg (q₁ - q)])) lam hlam

variable (F)

/-- A system of patches for the colours in `C`, over the parameters `K` and the multiples up to
`a`, on the blocks of level at least `k₀` centred in `B`, agreeing up to the margin `μ`. -/
structure IsPatchSystem (σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin φ.dim)))
    (C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))) (μ a : ℝ) (K : Set E)
    (k₀ : ℕ) (Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y) : Prop where
  /-- They are moves. -/
  isMove : ∀ b, (Ψ b).IsMove
  /-- They live on the model block. -/
  support : ∀ b z, z.2 ∉ φ.map '' band φ.dim (1 / 8) → (Ψ b).fn z = z.2
  /-- They tend to the identity. -/
  small : ∀ W ∈ 𝓝ˢ (diagonal φ.Basic), ∀ᶠ k in atTop, ∀ n p (x : φ.Basic),
    (x, φ.read (Ψ (k, n)).fn ((p, x.1), x.2)) ∈ W
  /-- They start at the identity. -/
  start : ∀ b e y, (Ψ b).fn ((0, e), y) = y
  /-- They are trivial where the isotopy is still. -/
  still : ∀ b, colour b ∈ C → k₀ ≤ b.1 → centre b ∈ B → ∀ e ∈ K,
    F.StillOn σ e (centre b) (dyadic b.1 * stillRadius φ.dim C.card) →
      ∀ lam ∈ Icc (-a) a, ∀ y, (Ψ b).fn ((lam, e), y) = y
  /-- The maps agree where blocks meet. -/
  agree : ∀ b b', colour b ∈ C → colour b' ∈ C → k₀ ≤ b.1 → k₀ ≤ b'.1 → centre b ∈ B →
    centre b' ∈ B → ∀ lam ∈ Icc (-a) a, ∀ e ∈ K, ∀ x ∈ closedBand φ.dim μ,
      ∀ x' ∈ closedBand φ.dim μ, toBlock b x = toBlock b' x' →
        F.blockValue σ Ψ b (lam, e) x = F.blockValue σ Ψ b' (lam, e) x'

variable {F}

namespace IsPatchSystem

variable {σ : E × EuclideanSpace ℝ (Fin φ.dim) → ℝ} {B : Set (EuclideanSpace ℝ (Fin φ.dim))}
  {C : Finset (ZMod 2 × (Fin φ.dim → ZMod (3 * (φ.dim + 2) + 1)))} {μ a : ℝ} {K : Set E} {k₀ : ℕ}
  {Ψ : ℕ × (Fin φ.dim → ℤ) → PartialFamily (ℝ × E) Y}

variable (F σ B μ a K k₀) in
/-- The system for no colours. -/
protected theorem refl :
    F.IsPatchSystem σ B ∅ μ a K k₀ fun _ => PartialFamily.refl (ℝ × E) Y where
  isMove _ := PartialFamily.isMove_refl
  support _ _ _ := rfl
  small W hW := Eventually.of_forall fun k n p x => by
    rw [BasicChart.read_eq F.mem_charts (y := x) rfl]
    exact subset_of_mem_nhdsSet hW rfl
  start _ _ _ := rfl
  still _ h := absurd h (Finset.notMem_empty _)
  agree _ _ h := absurd h (Finset.notMem_empty _)

/-- A move of the model block keeps the chart. -/
theorem map_read_eq (h : F.IsPatchSystem σ B C μ a K k₀ Ψ) (b : ℕ × (Fin φ.dim → ℤ)) (p : ℝ × E)
    (x : φ.Basic) : φ.map (φ.read (Ψ b).fn ((p, x.1), x.2)) = (Ψ b).fn (p, φ.map x) := by
  refine BasicChart.map_read ?_
  show (Ψ b).fn (p, φ.map x) ∈ range φ.map
  have hW : ∀ z : (ℝ × E) × Y.carrier, z ∉ (univ : Set (ℝ × E)) ×ˢ range φ.map →
      (Ψ b).fn z = z.2 :=
    fun z hz => h.support b z fun ⟨x, _, hx⟩ => hz ⟨trivial, x, hx⟩
  exact (((h.isMove b).mk_fn_mem_iff hW (p, φ.map x)).2 ⟨trivial, x, rfl⟩).2

theorem read_eq_self (h : F.IsPatchSystem σ B C μ a K k₀ Ψ) {b : ℕ × (Fin φ.dim → ℤ)} {p : ℝ × E}
    {x : φ.Basic} (hx : (Ψ b).fn (p, φ.map x) = φ.map x) :
    φ.read (Ψ b).fn ((p, x.1), x.2) = x :=
  (Y.str.isOpenEmbedding_map F.mem_charts).injective ((h.map_read_eq b p x).trans hx)

theorem read_injective (h : F.IsPatchSystem σ B C μ a K k₀ Ψ) {b : ℕ × (Fin φ.dim → ℤ)}
    {p : ℝ × E} {x x' : φ.Basic}
    (hx : φ.read (Ψ b).fn ((p, x.1), x.2) = φ.read (Ψ b).fn ((p, x'.1), x'.2)) : x = x' := by
  have h1 := congrArg φ.map hx
  rw [h.map_read_eq, h.map_read_eq] at h1
  exact (Y.str.isOpenEmbedding_map F.mem_charts).injective
    ((Ψ b).eq_of_fn_eq ((h.isMove b).mem_source _) ((h.isMove b).mem_source _) h1)

/-- **The map of a neighbour is close to the map of the block**: read in the model of a block,
the map of a neighbour followed by the inverse of the isotopy at the time of the centre of the
block is close to the identity, at all small sizes. -/
theorem eventually_piece (h : F.IsPatchSystem σ B C μ a K k₀ Ψ) (ha : a ≤ 3) (hK : IsCompact K)
    (hKU : K ⊆ F.params) (hB : IsCompact B) (hBF : B ⊆ F.base) (hσc : Continuous σ)
    (hσs : HasCompactSupport σ) (hσ1 : ∀ z, |σ z| ≤ 1) (hμ : μ < 1 / 8)
    {W : Set (φ.Basic × φ.Basic)} (hW : W ∈ 𝓝ˢ (diagonal φ.Basic)) :
    ∀ᶠ k in atTop, ∀ n, centre (k, n) ∈ B → ∀ t ∈ neighbours φ.dim, ∀ b',
      (∀ y : φ.Basic, toBlock (k, n) (neighbourMap t y) = toBlock b' y) → (k : ℤ) = b'.1 + t.1 →
      ∀ lam ∈ Icc (-a) a, ∀ e ∈ K, ∀ y ∈ closedBand φ.dim μ,
        neighbourMap t y ∈ closedBand φ.dim μ →
        ((lam * σ (e, centre b'), e),
            φ.map (toBlock b' (φ.read (Ψ b').fn (((lam, e), y.1), y.2)))) ∈ F.family.source ∧
          ((lam * σ (e, centre (k, n)), e), F.blockValue σ Ψ b' (lam, e) y) ∈ F.family.target ∧
          ∃ x', F.family.symm.fn
              ((lam * σ (e, centre (k, n)), e), F.blockValue σ Ψ b' (lam, e) y) =
                φ.map (toBlock (k, n) x') ∧ (neighbourMap t y, x') ∈ W := by
  have := Y.str.compactSpace_link F.mem_charts
  have : Nonempty (OpenCone φ.link.carrier) := ⟨OpenCone.apex⟩
  obtain ⟨W', hW', hWW'⟩ := exists_nhdsSet_diagonal_comp
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) μ) hW
  obtain ⟨δ, hδ, hclose⟩ := F.exists_eventually_close hK hKU hB hBF
    (isCompact_closedBand (X := φ.link.carrier) (d := φ.dim) (1 / 8)) hW'
  obtain ⟨V, hV, hVband⟩ := exists_nhdsSet_diagonal_mem
    (isClosed_closedBand (X := φ.link.carrier) (d := φ.dim) μ) (isOpen_band (1 / 8))
    (closedBand_subset_band hμ)
  have hsmall : ∀ t ∈ neighbours φ.dim, ∀ᶠ k' in atTop, ∀ n' p (y : φ.Basic),
      (neighbourMap t y, neighbourMap t (φ.read (Ψ (k', n')).fn ((p, y.1), y.2))) ∈ V ∩ W' := by
    intro t _
    have hc : Continuous (neighbourMap (X := φ.link.carrier) t) := continuous_affine _ _
    exact h.small _ ((hc.prodMap hc).tendsto_nhdsSet (fun z hz => congrArg (neighbourMap t) hz)
      (inter_mem hV hW'))
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 ((Finset.eventually_all _).2 hsmall)
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1
    (hσs.uniformContinuous_of_continuous hσc) (δ / 4) (by positivity)
  have hd : Tendsto (fun k => (dyadic k : ℝ) * (3 * ((φ.dim : ℝ) + 1) * (φ.dim + 2))) atTop
      (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.tendsto 0).comp tendsto_dyadic).mul_const
      (3 * ((φ.dim : ℝ) + 1) * (φ.dim + 2))
  filter_upwards [tendsto_dyadic.eventually hclose, hd.eventually (eventually_lt_nhds hη),
    eventually_ge_atTop (k₁ + 1)] with k hk hkη hkk₁ n hn t ht b' hb' hlev lam hlam e he y hy hty
  have ht1 := Finset.mem_Icc.1 (Finset.mem_product.1 ht).1
  have hk' : k₁ ≤ b'.1 := by omega
  set w₀ := neighbourMap t (φ.read (Ψ b').fn (((lam, e), y.1), y.2))
  obtain ⟨hwV, hwW⟩ := hk₁ b'.1 hk' t ht b'.2 (lam, e) y
  have hlam3 : |lam| ≤ 3 := abs_le.2 ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
  have hI : ∀ q, lam * σ (e, q) ∈ Icc (-3 : ℝ) 3 := fun q => by
    have : |lam * σ (e, q)| ≤ 3 * 1 := by
      rw [abs_mul]
      exact mul_le_mul hlam3 (hσ1 _) (abs_nonneg _) (by norm_num)
    rw [mul_one, abs_le] at this
    exact this
  have hdiff : |lam * σ (e, centre b') - lam * σ (e, centre (k, n))| ≤ δ := by
    have hdist : dist (e, centre b') (e, centre (k, n)) < η := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, centre_eq_of_neighbour hb',
        dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (norm_lattice_le ht) (NNReal.coe_nonneg _)).trans_lt hkη
    have h4 := huc hdist
    rw [Real.dist_eq] at h4
    rw [← mul_sub, abs_mul]
    calc |lam| * |σ (e, centre b') - σ (e, centre (k, n))| ≤ 3 * (δ / 4) :=
          mul_le_mul hlam3 h4.le (abs_nonneg _) (by norm_num)
      _ ≤ δ := by linarith
  obtain ⟨hsrc, w, x', hw, hwt, hx', hxW⟩ := hk (dyadic_pos k) e he _ hn w₀
    (band_subset_closedBand _ (hVband _ hty _ hwV)) _ (hI _) _ (hI _) hdiff
  have hval : φ.map (toBlock b' (φ.read (Ψ b').fn (((lam, e), y.1), y.2))) =
      φ.map (affine (dyadic k) (centre (k, n)) w₀) := congrArg φ.map (hb' _).symm
  have hbv : F.blockValue σ Ψ b' (lam, e) y = φ.map w :=
    (congrArg (fun z => F.family.fn ((lam * σ (e, centre b'), e), z)) hval).trans hw
  rw [hval, hbv]
  exact ⟨hsrc, hwt, x', hx', hWW' _ hty _ _ hwW hxW⟩

end IsPatchSystem

end LocusFrame

end Topology
