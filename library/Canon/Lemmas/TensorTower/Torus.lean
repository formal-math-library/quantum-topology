import Canon.Lemmas.TensorTower.TemperleyLieb
import Canon.Lemmas.TensorTower.Minimal
import Canon.Lemmas.Subfactor.TensorJonesTower

/-!
# The torus-invariant part of the tensor power of `M_2(ℂ)`

The circle acts on the infinite tensor power of `M_2(ℂ)` by conjugation with `diag (1, z)` at the
even sites and with `diag (1, z⁻¹)` at the odd sites. Its generator is the charge
`∑ a, (-1) ^ a • e₁₁ at the site a`, and an element of the algebra of the sites `0, …, k - 1` is
invariant exactly when it commutes with the charge of these sites. The invariant elements of the
algebras of intervals of sites contain the Jones projections and are stable under the
conditional expectations, so they form a λ-lattice of modulus `2` (`LambdaLattice.torusLattice`
in `Canon/Lemmas/LambdaLattice/Torus.lean`): the standard invariant of the subfactor
`{diag (x, θ x)} ⊆ M_2(R)` of index `4` given by an automorphism `θ` no power of which is inner.

## Main definitions

* `TensorTower.charge k`: the charge of the sites `0, …, k - 1`.
* `TensorTower.torus i j`: the elements of the algebra of the sites `i, …, j - 1` that commute
  with the charge.
* `TensorTower.torusTop`: the union of the algebras `torus 0 k`.
-/

open Module

namespace TensorTower

/-- The charge of the sites `0, …, k - 1` of the tensor power of `M_2(ℂ)`: the sum of the matrix
units `e₁₁` at the even sites minus the sum of the matrix units `e₁₁` at the odd sites. -/
noncomputable def charge (k : ℕ) : TensorTower 2 :=
  ∑ a ∈ Finset.range k, ((-1 : ℂ) ^ a) • siteUnit a 1 1

/-- The charge is self-adjoint. -/
theorem star_charge (k : ℕ) : star (charge k) = charge k := by
  unfold charge
  rw [star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [star_smul, star_siteUnit, star_pow, star_neg, star_one]

/-- The difference of the charges of the sites `0, …, l - 1` and of the sites `0, …, j - 1` lies
in the algebra of the sites `j, …, l - 1`. -/
theorem charge_sub_charge_mem {j l : ℕ} (hjl : j ≤ l) : charge l - charge j ∈ interval 2 j l := by
  have h : charge l - charge j =
      ∑ a ∈ Finset.Ico j l, ((-1 : ℂ) ^ a) • siteUnit (n := 2) a 1 1 := by
    unfold charge
    rw [sub_eq_iff_eq_add', Finset.sum_range_add_sum_Ico _ hjl]
  rw [h]
  exact sum_mem fun a ha => (interval 2 j l).smul_mem
    (loc_mono (Finset.singleton_subset_iff.2 ha) (siteUnit_mem_loc a 1 1)) _

/-- The charge of the sites `0, …, k - 1` lies in the algebra of these sites. -/
theorem charge_mem (k : ℕ) : charge k ∈ interval 2 0 k := by
  have h := charge_sub_charge_mem (Nat.zero_le k)
  have h0 : charge 0 = 0 := by simp [charge]
  rwa [h0, sub_zero] at h

/-- The torus-invariant part of the algebra of the sites `i, …, j - 1`: its elements that commute
with the charge of the sites `0, …, j - 1`. -/
noncomputable def torus (i j : ℕ) : StarSubalgebra ℂ (TensorTower 2) :=
  interval 2 i j ⊓ StarSubalgebra.centralizer ℂ {charge j}

/-- Membership in the torus-invariant part. -/
theorem mem_torus {i j : ℕ} {x : TensorTower 2} :
    x ∈ torus i j ↔ x ∈ interval 2 i j ∧ charge j * x = x * charge j := by
  unfold torus
  rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (h2 _ rfl).1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro b rfl
    exact ⟨h2, by rw [star_charge]; exact h2⟩

/-- The torus-invariant part lies in the algebra of the interval. -/
theorem torus_le_interval (i j : ℕ) : torus i j ≤ interval 2 i j :=
  inf_le_left

/-- The torus-invariant part of an empty interval consists of the scalars. -/
theorem torus_eq_bot (i j : ℕ) (h : j ≤ i) : torus i j = ⊥ := by
  rw [torus, interval_eq_bot i j h, bot_inf_eq]

/-- The torus-invariant parts increase with the interval. -/
theorem torus_mono (i j k l : ℕ) (hk : k ≤ i) (hl : j ≤ l) : torus i j ≤ torus k l := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_torus.1 hx
  refine mem_torus.2 ⟨interval_mono i j k l hk hl hx1, ?_⟩
  have h1 : x * (charge l - charge j) = (charge l - charge j) * x :=
    interval_commute i j j l le_rfl hx1 (charge_sub_charge_mem hl)
  have h2 : charge l = charge j + (charge l - charge j) := by abel
  rw [h2, add_mul, mul_add, hx2, h1]

/-- A matrix unit at the second site of the projection onto the maximally entangled vector acts
on it from the left as the transposed matrix unit at the first site. -/
theorem siteUnit_mul_jonesAt_transpose {n : ℕ} {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    siteUnit (n := n) b k l * jonesAt a b = siteUnit a l k * jonesAt a b := by
  unfold jonesAt
  rw [mul_smul_comm, mul_smul_comm, siteUnit_mul_pairSum_transpose hab]

/-- A matrix unit at the second site of the projection onto the maximally entangled vector acts
on it from the right as the transposed matrix unit at the first site. -/
theorem jonesAt_mul_siteUnit_transpose {n : ℕ} {a b : ℕ} (hab : a ≠ b) (k l : Fin n) :
    jonesAt (n := n) a b * siteUnit b k l = jonesAt a b * siteUnit a l k := by
  have h := congrArg star (siteUnit_mul_jonesAt_transpose (n := n) hab l k)
  rwa [star_mul, star_mul, star_jonesAt hab, star_siteUnit, star_siteUnit] at h

/-- The Jones projection of the sites `a` and `a + 1` commutes with the charge. -/
theorem jones_succ_mem_torus (a : ℕ) : jones 2 (a + 1) ∈ torus a (a + 2) := by
  have hmem : jones 2 (a + 1) ∈ interval 2 a (a + 2) := by
    simpa using jones_mem (n := 2) (a + 1) (by omega)
  refine mem_torus.2 ⟨hmem, ?_⟩
  have hc : charge (a + 2) =
      charge a + ((-1 : ℂ) ^ a) • (siteUnit a 1 1 - siteUnit (a + 1) 1 1) := by
    unfold charge
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ, smul_sub, add_assoc, mul_neg_one,
      neg_smul, sub_eq_add_neg]
  have h0 : charge a * jones 2 (a + 1) = jones 2 (a + 1) * charge a :=
    interval_commute 0 a a (a + 2) le_rfl (charge_mem a) hmem
  have h1 : (siteUnit a 1 1 - siteUnit (a + 1) 1 1) * jones 2 (a + 1) = 0 := by
    rw [jones_succ, sub_mul, siteUnit_mul_jonesAt_transpose (by omega : a ≠ a + 1), sub_self]
  have h2 : jones 2 (a + 1) * (siteUnit a 1 1 - siteUnit (a + 1) 1 1) = 0 := by
    rw [jones_succ, mul_sub, jonesAt_mul_siteUnit_transpose (by omega : a ≠ a + 1), sub_self]
  rw [hc, add_mul, mul_add, h0, smul_mul_assoc, mul_smul_comm, h1, h2]

/-- The Jones projection `e m` is torus-invariant. -/
theorem jones_mem_torus {i j m : ℕ} (h1 : i + 1 ≤ m) (h2 : m + 1 ≤ j) :
    jones 2 m ∈ torus i j := by
  obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
  exact torus_mono a (a + 2) i j (by omega) (by omega) (jones_succ_mem_torus a)

/-- The Temperley-Lieb algebra of an interval is torus-invariant. -/
theorem tl_le_torus (i j : ℕ) : tl 2 i j ≤ torus i j := by
  refine StarAlgebra.adjoin_le ?_
  rintro x ⟨m, h1, h2, rfl⟩
  exact jones_mem_torus h1 h2

/-- Under the conditional expectation onto the local algebra of `S`, an element of the local
algebra of a set of sites disjoint from `S` may be moved from one side of a product to the
other. -/
theorem cond_mul_comm_of_disjoint {n : ℕ} [NeZero n] {S S' : Finset ℕ} (hd : Disjoint S S')
    {y : TensorTower n} (hy : y ∈ loc n S') (x : TensorTower n) :
    cond S (y * x) = cond S (x * y) := by
  refine eq_of_tr_mul_eq (cond_mem_loc S _) (cond_mem_loc S _) fun w hw => ?_
  rw [tr_cond_mul S _ hw, tr_cond_mul S _ hw]
  calc tr (y * x * w) = tr (x * w * y) := by rw [mul_assoc, tr_mul_comm]
    _ = tr (x * y * w) := by rw [mul_assoc, commute_of_mem_loc hd hw hy, mul_assoc]

/-- The conditional expectation onto the algebra of an interval maps torus-invariant elements
to torus-invariant elements. -/
theorem intervalCond_mem_torus (i j k l : ℕ) {z : TensorTower 2} (hz : z ∈ torus k l) :
    intervalCond i j z ∈ torus i j := by
  rcases Nat.lt_or_ge i j with hij | hij
  swap
  · rw [torus_eq_bot i j hij, ← interval_eq_bot (n := 2) i j hij]
    exact intervalCond_mem i j z
  refine mem_torus.2 ⟨intervalCond_mem i j z, ?_⟩
  obtain ⟨-, hz2⟩ := mem_torus.1
    (torus_mono k l 0 (max l j) (Nat.zero_le k) (le_max_left l j) hz)
  have hin : charge j - charge i ∈ loc 2 (Finset.Ico i j) := charge_sub_charge_mem hij.le
  have h1 : intervalCond i j (charge i * z) = intervalCond i j (z * charge i) :=
    cond_mul_comm_of_disjoint (Finset.disjoint_left.2 fun a ha ha' => by
      rw [Finset.mem_Ico] at ha ha'; omega) (charge_mem i) z
  have h2 : intervalCond i j ((charge (max l j) - charge j) * z) =
      intervalCond i j (z * (charge (max l j) - charge j)) :=
    cond_mul_comm_of_disjoint (Finset.disjoint_left.2 fun a ha ha' => by
      rw [Finset.mem_Ico] at ha ha'; omega) (charge_sub_charge_mem (le_max_right l j)) z
  have h3 : intervalCond i j ((charge j - charge i) * z) =
      (charge j - charge i) * intervalCond i j z := by
    have h := cond_mul_mul (Finset.Ico i j) hin (one_mem _) z
    rwa [mul_one, mul_one] at h
  have h4 : intervalCond i j (z * (charge j - charge i)) =
      intervalCond i j z * (charge j - charge i) := by
    have h := cond_mul_mul (Finset.Ico i j) (one_mem _) hin z
    rwa [one_mul, one_mul] at h
  have h5 : charge (max l j) =
      charge i + (charge j - charge i) + (charge (max l j) - charge j) := by abel
  have h6 : intervalCond i j (charge (max l j) * z) = intervalCond i j (z * charge (max l j)) := by
    rw [hz2]
  rw [h5, add_mul, add_mul, mul_add, mul_add, map_add, map_add, map_add, map_add, h1, h2, h3,
    h4, add_left_inj, add_right_inj] at h6
  have h7 : charge i * intervalCond i j z = intervalCond i j z * charge i :=
    interval_commute 0 i i j le_rfl (charge_mem i) (intervalCond_mem i j z)
  have h8 : charge j = charge i + (charge j - charge i) := by abel
  rw [h8, add_mul, mul_add, h7, h6]

/-- The shift of the charge of the sites `0, …, j - 1` is the matrix unit `e₁₁` at the site `0`
minus the charge of the sites `0, …, j`. -/
theorem shift_charge (j : ℕ) : shift 2 (charge j) = siteUnit 0 1 1 - charge (j + 1) := by
  unfold charge
  rw [Finset.sum_range_succ', map_sum, pow_zero, one_smul, sub_add_cancel_right,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, pow_succ, mul_neg_one, neg_smul, neg_neg]
  congr 1
  exact relabel_siteUnit succEmb a 1 1

/-- Every element of the local algebra of the image of `T` under an injective map of the sites is
the relabelling of an element of the local algebra of `T`. -/
theorem exists_relabel_eq {n : ℕ} {T : Finset ℕ} (φ : ℕ ↪ ℕ) {y : TensorTower n}
    (hy : y ∈ loc n (T.map φ)) : ∃ x ∈ loc n T, relabel φ x = y := by
  obtain ⟨Y, rfl⟩ := mem_loc.1 hy
  refine ⟨of T (Y.submatrix (pull φ T).symm (pull φ T).symm), of_mem_loc _, ?_⟩
  rw [relabel_of]
  congr 1
  funext p q
  simp [relabelFun_apply]

/-- The shift maps the torus-invariant part of an interval onto that of the shifted interval. -/
theorem map_shift_torus (i j : ℕ) : (torus i j).map (shift 2) = torus (i + 1) (j + 1) := by
  have hIco : (Finset.Ico i j).map succEmb = Finset.Ico (i + 1) (j + 1) :=
    Finset.map_add_right_Ico i j 1
  have hmem : ∀ x : TensorTower 2, x ∈ interval 2 i j → shift 2 x ∈ interval 2 (i + 1) (j + 1) := by
    intro x hx
    have h := relabel_mem_loc succEmb hx
    rwa [hIco] at h
  have key : ∀ x : TensorTower 2, x ∈ interval 2 i j →
      (charge (j + 1) * shift 2 x = shift 2 x * charge (j + 1) ↔
        charge j * x = x * charge j) := by
    intro x hx
    have h0 : siteUnit 0 1 1 * shift 2 x = shift 2 x * siteUnit 0 1 1 :=
      siteUnit_commute (by simp) 1 1 (hmem x hx)
    have hc : charge (j + 1) = siteUnit 0 1 1 - shift 2 (charge j) := by
      rw [shift_charge]
      abel
    rw [hc, sub_mul, mul_sub, h0, sub_right_inj, ← map_mul, ← map_mul]
    exact shift_injective.eq_iff
  ext y
  rw [StarSubalgebra.mem_map, mem_torus]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hx1, hx2⟩ := mem_torus.1 hx
    exact ⟨hmem x hx1, (key x hx1).2 hx2⟩
  · rintro ⟨hy1, hy2⟩
    obtain ⟨x, hx, rfl⟩ := exists_relabel_eq succEmb (by rw [hIco]; exact hy1)
    exact ⟨x, mem_torus.2 ⟨hx, (key x hx).1 hy2⟩, rfl⟩

/-- The torus-invariant parts of an interval and of the shifted interval have the same
dimension. -/
theorem finrank_torus_succ (i j : ℕ) :
    finrank ℂ (torus i j) = finrank ℂ (torus (i + 1) (j + 1)) := by
  have h1 : (torus (i + 1) (j + 1)).toSubalgebra.toSubmodule =
      (torus i j).toSubalgebra.toSubmodule.map (shift 2).toAlgHom.toLinearMap := by
    rw [← map_shift_torus]
    rfl
  have h2 : finrank ℂ (torus (i + 1) (j + 1)) =
      finrank ℂ ((torus (i + 1) (j + 1)).toSubalgebra.toSubmodule) := rfl
  rw [h2, h1]
  exact (Submodule.equivMapOfInjective (shift 2).toAlgHom.toLinearMap shift_injective
    (torus i j).toSubalgebra.toSubmodule).finrank_eq

/-- Right multiplication by `e j` maps the torus-invariant part of `[i, j + 1)` onto the image of
the torus-invariant part of `[i, j)`. -/
theorem map_mulRight_jones_torus (i j : ℕ) (hij : i + 1 ≤ j) :
    (torus i (j + 1)).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (jones 2 j)) =
      (torus i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (jones 2 j)) := by
  refine le_antisymm ?_ (Submodule.map_mono (torus_mono i j i (j + 1) le_rfl (by omega)))
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ torus i (j + 1) := hx
  have hxe : x * jones 2 j ∈ torus i (j + 1) := mul_mem hx' (jones_mem_torus hij le_rfl)
  have herase : (Finset.Ico i (j + 1)).erase j = Finset.Ico i j := by
    ext a
    rw [Finset.mem_erase, Finset.mem_Ico, Finset.mem_Ico]
    omega
  obtain ⟨y, hy, hxy⟩ := exists_mul_jonesAt_eq (n := 2) (a := j - 1) (b := j)
    (T := Finset.Ico i (j + 1)) (by omega) (by rw [Finset.mem_Ico]; omega)
    (by rw [Finset.mem_Ico]; omega) (torus_le_interval i (j + 1) hx')
  rw [herase] at hy
  rw [← jones_of_pos (by omega : 1 ≤ j)] at hxy
  have hcond : intervalCond i j (x * jones 2 j) = ((2 : ℂ)⁻¹ ^ 2) • y := by
    have h := cond_mul_mul (Finset.Ico i j) hy (one_mem _) (jones 2 j)
    rw [mul_one, mul_one] at h
    have h' : intervalCond i j (jones 2 j) = ((2 : ℂ)⁻¹ ^ 2) • 1 := by
      simpa using intervalCond_jones (n := 2) i j hij
    rw [hxy]
    show cond (Finset.Ico i j) (y * jones 2 j) = _
    rw [h]
    show y * intervalCond i j (jones 2 j) = _
    rw [h', mul_smul_comm, mul_one]
  have hyt : y ∈ torus i j := by
    have h4 : y = (4 : ℂ) • intervalCond i j (x * jones 2 j) := by
      rw [hcond, smul_smul]
      norm_num
    rw [h4]
    exact (torus i j).smul_mem (intervalCond_mem_torus i j i (j + 1) hxe) 4
  exact ⟨y, hyt, hxy.symm⟩

/-- Right multiplication by `e j` maps the torus-invariant part of `[i, j + 1)` onto a space of
the dimension of the torus-invariant part of `[i, j)`. -/
theorem finrank_torus_mul_jones (i j : ℕ) (hij : i + 1 ≤ j) :
    finrank ℂ ((torus i (j + 1)).toSubalgebra.toSubmodule.map
      (LinearMap.mulRight ℂ (jones 2 j))) = finrank ℂ (torus i j) := by
  rw [map_mulRight_jones_torus i j hij, jones_of_pos (by omega : 1 ≤ j),
    ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ?_
  intro x y hxy
  have h0 : (x.1 - y.1) * jonesAt (j - 1) j = 0 := by
    have := hxy
    simp only [LinearMap.domRestrict_apply, LinearMap.mulRight_apply] at this
    rw [sub_mul, this, sub_self]
  have hmem : x.1 - y.1 ∈ loc 2 (Finset.Ico i j) :=
    sub_mem (torus_le_interval i j x.2) (torus_le_interval i j y.2)
  exact Subtype.ext (sub_eq_zero.1 (eq_zero_of_mul_jonesAt_eq_zero (by omega)
    (by rw [Finset.mem_Ico]; omega) hmem h0))

/-- The union of the torus-invariant parts of the intervals `[0, k)`. -/
noncomputable def torusTop : StarSubalgebra ℂ (TensorTower 2) where
  carrier := {x | ∃ k, x ∈ torus 0 k}
  mul_mem' := by
    rintro x y ⟨k, hx⟩ ⟨l, hy⟩
    exact ⟨max k l, mul_mem (torus_mono 0 k 0 (max k l) le_rfl (le_max_left k l) hx)
      (torus_mono 0 l 0 (max k l) le_rfl (le_max_right k l) hy)⟩
  one_mem' := ⟨0, one_mem _⟩
  add_mem' := by
    rintro x y ⟨k, hx⟩ ⟨l, hy⟩
    exact ⟨max k l, add_mem (torus_mono 0 k 0 (max k l) le_rfl (le_max_left k l) hx)
      (torus_mono 0 l 0 (max k l) le_rfl (le_max_right k l) hy)⟩
  zero_mem' := ⟨0, zero_mem _⟩
  algebraMap_mem' r := ⟨0, algebraMap_mem _ r⟩
  star_mem' := by
    rintro x ⟨k, hx⟩
    exact ⟨k, star_mem hx⟩

/-- Every torus-invariant part lies in the union. -/
theorem torus_le_torusTop (i j : ℕ) : torus i j ≤ torusTop :=
  fun _ hx => ⟨j, torus_mono i j 0 j (Nat.zero_le i) le_rfl hx⟩

/-- The Jones projections lie in the union of the torus-invariant parts. -/
theorem jones_mem_torusTop (j : ℕ) : jones 2 j ∈ torusTop := by
  by_cases hj : j = 0
  · rw [hj, jones_zero]
    exact zero_mem _
  · exact torus_le_torusTop (j - 1) (j + 1) (jones_mem_torus (by omega) le_rfl)

/-- The torus-invariant part of the algebra of the site `0` consists of the diagonal matrices of
that site. -/
theorem exists_eq_of_mem_torus_zero_one {x : TensorTower 2} (hx : x ∈ torus 0 1) :
    ∃ c d : ℂ, x = c • siteUnit 0 0 0 + d • siteUnit 0 1 1 := by
  obtain ⟨hx1, hx2⟩ := mem_torus.1 hx
  have hch : charge 1 = siteUnit 0 1 1 := by simp [charge]
  rw [hch] at hx2
  obtain ⟨y, hy, hxy⟩ := exists_eq_sum_mul_siteUnit (n := 2) (T := Finset.Ico 0 1) (a := 0)
    (by simp) hx1
  have hy' : ∀ k l, ∃ c : ℂ, y k l = c • (1 : TensorTower 2) := by
    intro k l
    have h1 := hy k l
    have h2 : (Finset.Ico 0 1).erase 0 = ∅ := by decide
    rw [h2, loc_empty, StarSubalgebra.mem_bot] at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  choose c hc using hy'
  have hx3 : x = c 0 0 • siteUnit 0 0 0 + c 0 1 • siteUnit 0 0 1 +
      (c 1 0 • siteUnit 0 1 0 + c 1 1 • siteUnit 0 1 1) := by
    rw [hxy]
    simp only [Fin.sum_univ_two, hc, smul_mul_assoc, one_mul]
  have h01 : c 0 1 = 0 := by
    have h := congrArg (fun z => siteUnit (n := 2) 0 0 0 * z) hx2
    simp only [hx3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h
    have h' : (0 : TensorTower 2) = c 0 1 • siteUnit 0 0 1 := by
      simpa [siteUnit_mul_siteUnit] using h
    exact (smul_eq_zero.1 h'.symm).resolve_right (siteUnit_ne_zero 0 0 1)
  have h10 : c 1 0 = 0 := by
    have h := congrArg (fun z => z * siteUnit (n := 2) 0 0 0) hx2
    simp only [hx3, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at h
    have h' : c 1 0 • siteUnit 0 1 0 = (0 : TensorTower 2) := by
      simpa [siteUnit_mul_siteUnit, mul_assoc] using h
    exact (smul_eq_zero.1 h').resolve_right (siteUnit_ne_zero 0 1 0)
  refine ⟨c 0 0, c 1 1, ?_⟩
  rw [hx3, h01, h10, zero_smul, zero_smul, add_zero, zero_add]

/-- The torus-invariant part of the algebra of the site `0` is commutative. -/
theorem mul_comm_of_mem_torus_zero_one {x y : TensorTower 2} (hx : x ∈ torus 0 1)
    (hy : y ∈ torus 0 1) : x * y = y * x := by
  obtain ⟨c, d, rfl⟩ := exists_eq_of_mem_torus_zero_one hx
  obtain ⟨c', d', rfl⟩ := exists_eq_of_mem_torus_zero_one hy
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  simp [siteUnit_mul_siteUnit, smul_smul, mul_comm]

end TensorTower
