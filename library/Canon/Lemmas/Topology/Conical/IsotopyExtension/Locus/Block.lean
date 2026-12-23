/-
Dyadic blocks along the cone-locus of a basic.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Read

/-!
# Dyadic blocks along the cone-locus

A translation and scaling of `ℝ^d × C(L)` takes the model block, a ball times a band of radii, to
the block of a level `k` and a lattice point `n`; its size is `2⁻ᵏ`.  The blocks cover the small
radii.  Blocks which meet differ by one of finitely many translations and scalings, and they do
not have the same colour, of which there are finitely many.

## Main definitions

* `Topology.Conical.affine s q`: scale by `s`, then translate by `q`.
* `Topology.Conical.dyadic k`, `Topology.Conical.centre b`, `Topology.Conical.toBlock b`.
* `Topology.Conical.band d μ`, `Topology.Conical.closedBand d μ`: model blocks with margin `μ`.
* `Topology.Conical.neighbours d`: the finitely many changes between blocks which meet.
* `Topology.Conical.colour b`.

## Main results

* `Topology.Conical.exists_neighbour`, `Topology.Conical.eq_of_colour_eq`: blocks which meet.
* `Topology.Conical.exists_toBlock_eq`: the blocks cover.
* `Topology.exists_affineFamily`: translations and scalings as partial families.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology.Conical

variable {d : ℕ} {X : Type}

/-- Scale a point of `ℝ^d × C(X)` by `s` and translate it by `q`. -/
def affine (s : ℝ≥0) (q : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d) × OpenCone X) :
    EuclideanSpace ℝ (Fin d) × OpenCone X :=
  (q + (s : ℝ) • x.1, OpenCone.scale s x.2)

/-- The inverse of `affine s q`. -/
def affineInv (s : ℝ≥0) (q : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) : EuclideanSpace ℝ (Fin d) × OpenCone X :=
  ((s : ℝ)⁻¹ • (x.1 - q), OpenCone.scale s⁻¹ x.2)

theorem affineInv_affine {s : ℝ≥0} (hs : s ≠ 0) (q : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) : affineInv s q (affine s q x) = x := by
  simp [affine, affineInv, inv_smul_smul₀ (NNReal.coe_ne_zero.2 hs), OpenCone.scale_scale,
    inv_mul_cancel₀ hs]

theorem affine_affineInv {s : ℝ≥0} (hs : s ≠ 0) (q : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) : affine s q (affineInv s q x) = x := by
  simp [affine, affineInv, smul_inv_smul₀ (NNReal.coe_ne_zero.2 hs), OpenCone.scale_scale,
    mul_inv_cancel₀ hs]

theorem affineInv_eq {s : ℝ≥0} (q : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) :
    affineInv s q x = affine s⁻¹ (-((s : ℝ)⁻¹ • q)) x := by
  simp [affine, affineInv, smul_sub, NNReal.coe_inv, neg_add_eq_sub]

theorem affine_affine (s t : ℝ≥0) (q p : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d) × OpenCone X) :
    affine s q (affine t p x) = affine (s * t) (q + (s : ℝ) • p) x := by
  simp [affine, OpenCone.scale_scale, smul_add, smul_smul, add_assoc]

variable [TopologicalSpace X]

theorem continuous_affine (s : ℝ≥0) (q : EuclideanSpace ℝ (Fin d)) :
    Continuous (affine (X := X) s q) :=
  (continuous_const.add (continuous_fst.const_smul (s : ℝ))).prodMk
    ((OpenCone.continuous_scale s).comp continuous_snd)

theorem continuous_affineInv (s : ℝ≥0) (q : EuclideanSpace ℝ (Fin d)) :
    Continuous (affineInv (X := X) s q) :=
  ((continuous_fst.sub continuous_const).const_smul (s : ℝ)⁻¹).prodMk
    ((OpenCone.continuous_scale s⁻¹).comp continuous_snd)

omit [TopologicalSpace X]

/-- The size of the blocks of level `k`. -/
def dyadic (k : ℕ) : ℝ≥0 := 2⁻¹ ^ k

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := pow_pos (by norm_num) k

theorem dyadic_ne_zero (k : ℕ) : dyadic k ≠ 0 := (dyadic_pos k).ne'

theorem dyadic_le_one (k : ℕ) : dyadic k ≤ 1 := pow_le_one₀ zero_le (by norm_num)

theorem tendsto_dyadic : Tendsto dyadic atTop (𝓝 0) :=
  NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

theorem two_mul_dyadic_succ (k : ℕ) : 2 * dyadic (k + 1) = dyadic k := by
  rw [dyadic, dyadic, pow_succ, mul_comm, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]

/-- The point with integer coordinates `n`. -/
def lattice (n : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j => (n j : ℝ)

@[simp] theorem lattice_apply (n : Fin d → ℤ) (j : Fin d) : lattice n j = n j := rfl

/-- The centre of a block. -/
def centre (b : ℕ × (Fin d → ℤ)) : EuclideanSpace ℝ (Fin d) := (dyadic b.1 : ℝ) • lattice b.2

/-- The map of the model onto a block. -/
def toBlock (b : ℕ × (Fin d → ℤ)) : EuclideanSpace ℝ (Fin d) × OpenCone X →
    EuclideanSpace ℝ (Fin d) × OpenCone X :=
  affine (dyadic b.1) (centre b)

/-- The half width of the model block. -/
abbrev width (d : ℕ) : ℝ := d + 1

/-- The open model block with margin `μ`. -/
def band (d : ℕ) (μ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × OpenCone X) :=
  {x | ‖x.1‖ < width d + μ ∧ 1 / 2 - μ < (OpenCone.radius x.2 : ℝ) ∧
    (OpenCone.radius x.2 : ℝ) < 1 + μ}

/-- The closed model block with margin `μ`. -/
def closedBand (d : ℕ) (μ : ℝ) : Set (EuclideanSpace ℝ (Fin d) × OpenCone X) :=
  {x | ‖x.1‖ ≤ width d + μ ∧ 1 / 2 - μ ≤ (OpenCone.radius x.2 : ℝ) ∧
    (OpenCone.radius x.2 : ℝ) ≤ 1 + μ}

theorem band_subset_closedBand (μ : ℝ) : band d μ ⊆ (closedBand d μ : Set (_ × OpenCone X)) :=
  fun _ hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩

theorem closedBand_subset_band {μ ν : ℝ} (h : μ < ν) :
    closedBand d μ ⊆ (band d ν : Set (_ × OpenCone X)) :=
  fun _ hx => ⟨lt_of_le_of_lt hx.1 (by linarith), lt_of_lt_of_le (by linarith) hx.2.1,
    lt_of_le_of_lt hx.2.2 (by linarith)⟩

theorem band_mono {μ ν : ℝ} (h : μ ≤ ν) : band d μ ⊆ (band d ν : Set (_ × OpenCone X)) :=
  fun _ hx => ⟨hx.1.trans_le (by linarith), lt_of_le_of_lt (by linarith) hx.2.1,
    hx.2.2.trans_le (by linarith)⟩

theorem snd_ne_apex_of_mem_closedBand {μ : ℝ} (hμ : μ < 1 / 2)
    {x : EuclideanSpace ℝ (Fin d) × OpenCone X} (hx : x ∈ closedBand d μ) :
    x.2 ≠ OpenCone.apex := fun h => by
  have := hx.2.1
  rw [h, OpenCone.radius_apex, NNReal.coe_zero] at this
  linarith

theorem isOpen_band [TopologicalSpace X] (μ : ℝ) :
    IsOpen (band d μ : Set (_ × OpenCone X)) := by
  have hr : Continuous fun x : EuclideanSpace ℝ (Fin d) × OpenCone X =>
      (OpenCone.radius x.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const))

theorem isClosed_closedBand [TopologicalSpace X] (μ : ℝ) :
    IsClosed (closedBand d μ : Set (_ × OpenCone X)) := by
  have hr : Continuous fun x : EuclideanSpace ℝ (Fin d) × OpenCone X =>
      (OpenCone.radius x.2 : ℝ) :=
    NNReal.continuous_coe.comp (OpenCone.continuous_radius.comp continuous_snd)
  exact (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_le continuous_const hr).inter (isClosed_le hr continuous_const))

theorem isCompact_closedBand [TopologicalSpace X] [CompactSpace X] (μ : ℝ) :
    IsCompact (closedBand d μ : Set (_ × OpenCone X)) := by
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (width d + μ)).prod
    (OpenCone.isCompact_radius_le (Real.toNNReal (1 + μ)))).of_isClosed_subset
      (isClosed_closedBand μ) fun x hx => ⟨mem_closedBall_zero_iff.2 hx.1, ?_⟩
  exact (Real.toNNReal_coe (r := OpenCone.radius x.2)).symm.trans_le
    (Real.toNNReal_le_toNNReal hx.2.2)

/-- The change of coordinates of a relative position: a scale and half a lattice point. -/
def neighbourMap (t : ℤ × (Fin d → ℤ)) : EuclideanSpace ℝ (Fin d) × OpenCone X →
    EuclideanSpace ℝ (Fin d) × OpenCone X :=
  affine ((2 : ℝ≥0) ^ t.1) ((2 : ℝ)⁻¹ • lattice t.2)

/-- The relative positions of blocks which meet. -/
def neighbours (d : ℕ) : Finset (ℤ × (Fin d → ℤ)) :=
  Finset.Icc (-1) 1 ×ˢ Fintype.piFinset fun _ => Finset.Icc (-(6 * (d + 2) : ℤ)) (6 * (d + 2))

theorem abs_apply_le_norm (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) : |x j| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le x j

/-- Blocks which meet have levels which differ by one at most. -/
theorem level_le_of_toBlock_eq {b b' : ℕ × (Fin d → ℤ)}
    {x x' : EuclideanSpace ℝ (Fin d) × OpenCone X} (hx : x ∈ closedBand d (1 / 8))
    (hx' : x' ∈ closedBand d (1 / 8)) (h : toBlock b x = toBlock b' x') : b'.1 ≤ b.1 + 1 := by
  by_contra hlt
  have h1 : (dyadic b.1 : ℝ) * OpenCone.radius x.2 = dyadic b'.1 * OpenCone.radius x'.2 := by
    have := congrArg (fun y => (OpenCone.radius y.2 : ℝ)) h
    simpa [toBlock, affine, OpenCone.radius_scale] using this
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show b.1 + 2 ≤ b'.1 by omega)
  have h2 : (dyadic b'.1 : ℝ) ≤ dyadic b.1 / 4 := by
    have h0 : dyadic b'.1 = dyadic b.1 * 2⁻¹ ^ 2 * dyadic m := by
      rw [dyadic, dyadic, dyadic, hm, pow_add, pow_add]
    rw [h0, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv]
    have hm1 : (dyadic m : ℝ) ≤ 1 := by exact_mod_cast dyadic_le_one m
    have : (0 : ℝ) ≤ dyadic b.1 := NNReal.coe_nonneg _
    calc (dyadic b.1 : ℝ) * ((2 : ℝ≥0) : ℝ)⁻¹ ^ 2 * dyadic m
        ≤ dyadic b.1 * ((2 : ℝ≥0) : ℝ)⁻¹ ^ 2 := mul_le_of_le_one_right (by positivity) hm1
      _ = dyadic b.1 / 4 := by norm_num; ring
  have hs : (0 : ℝ) < dyadic b.1 := dyadic_pos _
  nlinarith [hx.2.1, hx'.2.2, mul_le_mul_of_nonneg_right h2 (OpenCone.radius x'.2).coe_nonneg]

/-- A block which meets another is at one of finitely many relative positions. -/
theorem exists_neighbour {b b' : ℕ × (Fin d → ℤ)}
    {x x' : EuclideanSpace ℝ (Fin d) × OpenCone X} (hx : x ∈ closedBand d (1 / 8))
    (hx' : x' ∈ closedBand d (1 / 8)) (h : toBlock b x = toBlock b' x') :
    ∃ t ∈ neighbours d, (∀ y : EuclideanSpace ℝ (Fin d) × OpenCone X,
        toBlock b (neighbourMap t y) = toBlock b' y) ∧
      ((b.1 : ℤ) = b'.1 + t.1 ∧ (t.1 = 0 → ∀ j, t.2 j = 2 * (b'.2 j - b.2 j))) := by
  obtain ⟨k, n⟩ := b
  obtain ⟨k', n'⟩ := b'
  have h₁ : k' ≤ k + 1 := level_le_of_toBlock_eq hx hx' h
  have h₂ : k ≤ k' + 1 := level_le_of_toBlock_eq hx' hx h.symm
  set w : Fin d → ℤ := fun j =>
    if k' + 1 = k then 4 * n' j - 2 * n j else if k' = k then 2 * (n' j - n j)
      else n' j - 2 * n j with hw
  have hscale : dyadic k * (2 : ℝ≥0) ^ ((k : ℤ) - k') = dyadic k' := by
    rw [dyadic, dyadic, ← zpow_natCast, ← zpow_natCast, inv_zpow', inv_zpow',
      ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have hpos : (dyadic k : ℝ) • (2 : ℝ)⁻¹ • lattice w =
      centre (k', n') - centre (k, n) := by
    ext j
    simp only [centre, PiLp.sub_apply, PiLp.smul_apply, lattice_apply, smul_eq_mul, hw]
    split_ifs with h3 h4
    · subst h3
      rw [← two_mul_dyadic_succ k']
      push_cast
      ring
    · subst h4
      push_cast
      ring
    · obtain rfl : k' = k + 1 := by omega
      rw [← two_mul_dyadic_succ k]
      push_cast
      ring
  have hmap : ∀ y : EuclideanSpace ℝ (Fin d) × OpenCone X,
      toBlock (k, n) (neighbourMap ((k : ℤ) - k', w) y) = toBlock (k', n') y := fun y => by
    simp only [toBlock, neighbourMap, affine_affine, hscale, hpos]
    rw [add_sub_cancel]
  refine ⟨((k : ℤ) - k', w), ?_, hmap, by simp, fun h0 j => ?_⟩
  · refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have hxeq : neighbourMap ((k : ℤ) - k', w) x' = x := by
      have := congrArg (affineInv (dyadic k) (centre (k, n))) ((hmap x').trans h.symm)
      simpa [toBlock, affineInv_affine (dyadic_ne_zero k)] using this
    have hb : ∀ j, -(6 * (d + 2) : ℤ) ≤ w j ∧ w j ≤ 6 * (d + 2) := fun j => by
      have hj : (2 : ℝ)⁻¹ * (w j : ℝ) + ((2 : ℝ≥0) ^ ((k : ℤ) - k') : ℝ≥0) * x'.1 j = x.1 j := by
        have := congrArg (fun y : EuclideanSpace ℝ (Fin d) × OpenCone X => y.1 j) hxeq
        simpa [neighbourMap, affine] using this
      have hle : (((2 : ℝ≥0) ^ ((k : ℤ) - k') : ℝ≥0) : ℝ) ≤ 2 := by
        have : (2 : ℝ≥0) ^ ((k : ℤ) - k') ≤ 2 ^ (1 : ℤ) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        rw [zpow_one] at this
        exact_mod_cast this
      have ha := (abs_apply_le_norm x.1 j).trans hx.1
      have ha' := (abs_apply_le_norm x'.1 j).trans hx'.1
      have hprod : |(((2 : ℝ≥0) ^ ((k : ℤ) - k') : ℝ≥0) : ℝ) * x'.1 j| ≤
          2 * (width d + 1 / 8) := by
        rw [abs_mul, NNReal.abs_eq]
        exact mul_le_mul hle ha' (abs_nonneg _) (by norm_num)
      have hW : |(w j : ℝ)| ≤ 6 * (d + 2) := by
        rw [abs_le] at ha hprod ⊢
        constructor <;> simp only [width] at * <;> linarith
      rw [abs_le] at hW
      exact ⟨by exact_mod_cast hW.1, by exact_mod_cast hW.2⟩
    exact Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 (hb j)
  · simp only at h0
    have hk : k' = k := by omega
    simp only [hw]
    rw [if_neg (by omega), if_pos hk]

/-- The colour of a block: the parity of the level and the lattice point modulo a large number. -/
def colour (b : ℕ × (Fin d → ℤ)) : ZMod 2 × (Fin d → ZMod (3 * (d + 2) + 1)) :=
  ((b.1 : ZMod 2), fun j => (b.2 j : ZMod (3 * (d + 2) + 1)))

/-- Blocks of one colour which meet are equal. -/
theorem eq_of_colour_eq {b b' : ℕ × (Fin d → ℤ)}
    {x x' : EuclideanSpace ℝ (Fin d) × OpenCone X} (hx : x ∈ closedBand d (1 / 8))
    (hx' : x' ∈ closedBand d (1 / 8)) (h : toBlock b x = toBlock b' x')
    (hc : colour b = colour b') : b = b' := by
  obtain ⟨t, ht, -, hlev, hpos⟩ := exists_neighbour hx hx' h
  obtain ⟨ht1, ht2⟩ := Finset.mem_product.1 ht
  rw [Finset.mem_Icc] at ht1
  have hpar : b.1 % 2 = b'.1 % 2 := (ZMod.natCast_eq_natCast_iff' _ _ 2).1 (congrArg Prod.fst hc)
  have ht0 : t.1 = 0 := by omega
  refine Prod.ext (by omega) (funext fun j => ?_)
  have hmod : ((3 * (d + 2) + 1 : ℕ) : ℤ) ∣ b'.2 j - b.2 j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd hc) j)
  have hb := hpos ht0 j
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ht2 j)
  have h0 : b'.2 j - b.2 j = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hmod ?_
    rw [abs_lt]
    push_cast
    omega
  omega

/-- The blocks cover: a point of small radius is in the closed model of a block of its size,
centred near it. -/
theorem exists_toBlock_eq (y : EuclideanSpace ℝ (Fin d) × OpenCone X) (h0 : y.2 ≠ OpenCone.apex)
    (h1 : OpenCone.radius y.2 ≤ 1) :
    ∃ (b : ℕ × (Fin d → ℤ)) (x : EuclideanSpace ℝ (Fin d) × OpenCone X),
      x ∈ closedBand d 0 ∧ toBlock b x = y ∧ dyadic b.1 ≤ 2 * OpenCone.radius y.2 ∧
      ‖centre b - y.1‖ ≤ dyadic b.1 * width d := by
  set r := OpenCone.radius y.2 with hr
  have hr0 : 0 < r := pos_iff_ne_zero.2 fun h => h0 (OpenCone.radius_eq_zero_iff.1 h)
  have hex : ∃ k, dyadic (k + 1) < r := by
    obtain ⟨k, hk⟩ := (tendsto_dyadic.eventually (eventually_lt_nhds hr0)).exists
    refine ⟨k, lt_of_le_of_lt ?_ hk⟩
    rw [dyadic, dyadic, pow_succ]
    exact mul_le_of_le_one_right zero_le (by norm_num)
  classical
  set k := Nat.find hex with hk
  have hlo : dyadic (k + 1) < r := Nat.find_spec hex
  have hhi : r ≤ dyadic k := by
    rcases Nat.eq_zero_or_eq_succ_pred k with h | h
    · rwa [h, dyadic, pow_zero]
    · rw [h]
      exact not_lt.1 (Nat.find_min hex (show k.pred < k by omega))
  have hs : (0 : ℝ) < dyadic k := dyadic_pos k
  set u : EuclideanSpace ℝ (Fin d) := (dyadic k : ℝ)⁻¹ • y.1
  set n : Fin d → ℤ := fun j => round (u j)
  have hnorm : ‖u - lattice n‖ ≤ width d := by
    have h : ‖u - lattice n‖ ^ 2 ≤ width d ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j, ‖(u - lattice n) j‖ ^ 2 ≤ ∑ _j : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by
              have : ‖(u - lattice n) j‖ ≤ 1 / 2 := by
                simpa [Real.norm_eq_abs] using abs_sub_round (u j)
              nlinarith [norm_nonneg ((u - lattice n) j)]
        _ ≤ width d ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                mul_one, width]
              nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h
  refine ⟨(k, n), affineInv (dyadic k) (centre (k, n)) y, ?_,
    affine_affineInv (dyadic_ne_zero k) _ _, ?_, ?_⟩
  · have h2 : affineInv (dyadic k) (centre (k, n)) y =
        (u - lattice n, OpenCone.scale (dyadic k)⁻¹ y.2) := by
      refine Prod.ext ?_ rfl
      simp [affineInv, centre, u, smul_sub, inv_smul_smul₀ hs.ne']
    rw [h2]
    refine ⟨by simpa using hnorm, ?_, ?_⟩ <;>
      rw [OpenCone.radius_scale, NNReal.coe_mul, NNReal.coe_inv, ← hr]
    · rw [sub_zero, inv_mul_eq_div, le_div_iff₀ hs]
      have : (dyadic (k + 1) : ℝ) ≤ r := by exact_mod_cast hlo.le
      have h3 : (2 : ℝ) * dyadic (k + 1) = dyadic k := by exact_mod_cast two_mul_dyadic_succ k
      linarith
    · rw [add_zero, inv_mul_eq_div, div_le_one hs]
      exact_mod_cast hhi
  · show dyadic k ≤ 2 * r
    rw [← two_mul_dyadic_succ k]
    exact mul_le_mul_of_nonneg_left hlo.le zero_le
  · have h2 : centre (k, n) - y.1 = -((dyadic k : ℝ) • (u - lattice n)) := by
      simp [centre, u, smul_sub, smul_inv_smul₀ hs.ne']
    rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hnorm hs.le

/-- Translations and scalings are conically smooth. -/
theorem smoothOn_affine {S : StratifiedSpace.{0}} (a : ConicallySmoothStructure S)
    [CompactSpace S.carrier] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ℝ≥0}
    (hs : s ≠ 0) (q : EuclideanSpace ℝ (Fin d)) :
    conicallySmoothLevel.SmoothOn a a (E × EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) univ
      fun x : (E × EuclideanSpace ℝ (Fin d)) × OpenCone S.carrier => affine s q (x.1.2, x.2) := by
  have hrad : conicallySmoothLevel.SmoothOn a a (E × EuclideanSpace ℝ (Fin d))
      (E × EuclideanSpace ℝ (Fin d)) univ fun x => (x.1, OpenCone.scale s x.2) := by
    refine smoothOn_radial a (S := univ) (q := fun _ => s) isOpen_univ continuousOn_const
      (fun _ _ _ => hs) ?_ (mapsTo_univ _ _)
    refine ((contDiff_const (c := Real.log s)).add contDiff_id).contDiffOn.congr fun t _ => ?_
    rw [Real.log_mul (NNReal.coe_ne_zero.2 hs) (Real.exp_pos t).ne', Real.log_exp, id]
  exact ((smoothOn_base a (U := univ) (u := fun p : E × EuclideanSpace ℝ (Fin d) =>
    q + (s : ℝ) • p.2) isOpen_univ
      (contDiff_const.add (contDiff_snd.const_smul (s : ℝ))).contDiffOn (mapsTo_univ _ _)).comp
    hrad (mapsTo_univ _ _)).congr fun x _ => rfl

end Conical

open Conical

variable {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- Translations and scalings of a chart are partial families. -/
theorem exists_affineFamily (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hφ : φ ∈ Y.charts) {s : ℝ≥0} (hs : s ≠ 0) (q : EuclideanSpace ℝ (Fin φ.dim)) :
    ∃ S : PartialFamily E Y, S.source = univ ×ˢ range φ.map ∧
      S.target = univ ×ˢ range φ.map ∧ (∀ e x, S.fn (e, φ.map x) = φ.map (affine s q x)) ∧
      ∀ e x, S.symm.fn (e, φ.map x) = φ.map (affineInv s q x) := by
  have := Y.str.compactSpace_link hφ
  have hinv : conicallySmoothLevel.SmoothOn φ.str φ.str (E × EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin φ.dim)) univ fun x => affineInv s q (x.1.2, x.2) :=
    (smoothOn_affine φ.str E (inv_ne_zero hs) _).congr fun x _ => affineInv_eq q _
  let S : PartialFamily E Y := PartialFamily.ofChart hφ isOpen_univ isOpen_univ
    (smoothOn_affine φ.str E hs q) hinv (fun _ _ => trivial) (fun _ _ => trivial)
    (fun x _ => affineInv_affine hs q (x.1.2, x.2)) fun x _ => affine_affineInv hs q (x.1.2, x.2)
  have hrange : φ.prodMap E '' univ = univ ×ˢ range φ.map := by
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨trivial, _, rfl⟩
    · rintro ⟨-, x, hx⟩
      exact ⟨((z.1, x.1), x.2), trivial, Prod.ext rfl hx⟩
  refine ⟨S, hrange, hrange, fun e x => ?_, fun e x => ?_⟩
  · exact congrArg Prod.snd ((isOpenEmbedding_prodMap (E := E) hφ).injective.extend_apply
      (fun x => (x.1.1, φ.map (affine s q (x.1.2, x.2)))) id ((e, x.1), x.2))
  · exact congrArg Prod.snd ((isOpenEmbedding_prodMap (E := E) hφ).injective.extend_apply
      (fun x => (x.1.1, φ.map (affineInv s q (x.1.2, x.2)))) id ((e, x.1), x.2))

end Topology
