/-
Equally spaced parallel lines of the plane, and the links that they cover in the once-punctured
torus and in the torus.
-/
import Canon.Lemmas.Skein.Punctured.Fill

/-!
# Parallel copies of a slope curve on the once-punctured torus and on the torus

The once-punctured torus is covered by the plane without the integer lattice.  For a pair `u` of
coprime integers and `g ≥ 1`, the `g` straight lines of direction `u` on which the determinant
with `u` takes the values `(2 k + 1) / (2 g)`, `0 ≤ k < g`, miss the lattice and cover `g`
pairwise disjoint simple closed curves of the punctured torus, parallel copies of the curve of
slope `u`.  The points of these curves are the solutions of `x₁ ^ (g u₂) = -x₂ ^ (g u₁)`.

## Main results

* `Skein.Punctured.pClass_lines`: the class of `n` parallel lines of direction `u` is the
  `n`-th power of the class of the curve of slope `u`.
* `Skein.Punctured.pSet_lineBase`: the `g` equally spaced lines cover the solutions of
  `x₁ ^ (g u₂) = -x₂ ^ (g u₁)` in the punctured torus.
* `Skein.Punctured.curveClass_puncturedTorus_zpow_eq_neg_zpow`,
  `Skein.Punctured.curveClass_torus_zpow_eq_neg_zpow`: the class of this system of curves, in the
  skein algebra of the punctured torus and of the torus, is the `g`-th power of the class of the
  curve of slope `u`.
* `Skein.Punctured.exists_setOf_zpow_eq_neg_zpow_eq_iUnion`: in the torus the system consists of
  `g` pairwise disjoint translates of the curve of slope `u`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a system of `n` parallel straight lines of direction `u` of the plane, in the
skein algebra of the punctured torus, is the `n`-th power of the class of the curve of slope
`u`. -/
theorem pClass_lines {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    ∀ {n : ℕ} (β : Fin n → ℝ × ℝ),
      IsPMulti (fun (k : Fin n) (s : ℝ) => β k + s • ((u.1 : ℝ), (u.2 : ℝ))) →
      pClass o' R A (fun (k : Fin n) (s : ℝ) => β k + s • ((u.1 : ℝ), (u.2 : ℝ))) =
        slopeClass o' R A u ^ n := by
  intro n
  induction n with
  | zero =>
    intro β _
    rw [pClass_of_isEmpty, pow_zero]
  | succ n ih =>
    intro β hβ
    obtain ⟨w, hw⟩ := hβ.1 0
    rw [pClass_succAbove o' R A hβ 0, pow_succ', pClass_line o' R A hu hw.2.2.2.1]
    congr 1
    have h := ih (fun j => β j.succ) (hβ.comp (Fin.succ_injective n))
    simpa only [Fin.succAbove_zero] using h

/-! ### Equally spaced parallel lines -/

/-- The base point of the `k`-th of `g` equally spaced straight lines of direction `u`: the
multiple `(2 k + 1) / (2 g)` of a lattice vector `w` with `det (u, w) = 1`. -/
def lineBase (u : ℤ × ℤ) (g k : ℕ) : ℝ × ℝ :=
  ((2 * (k : ℝ) + 1) / (2 * (g : ℝ))) • (-(Int.gcdB u.1 u.2 : ℝ), (Int.gcdA u.1 u.2 : ℝ))

/-- Bézout's identity for a pair of coprime integers, in the real numbers. -/
theorem bezout_real {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    (u.1 : ℝ) * (Int.gcdA u.1 u.2 : ℝ) + (u.2 : ℝ) * (Int.gcdB u.1 u.2 : ℝ) = 1 := by
  have h := Int.gcd_eq_gcd_ab u.1 u.2
  rw [Int.isCoprime_iff_gcd_eq_one.1 hu] at h
  exact_mod_cast h.symm

/-- On the `k`-th of `g` equally spaced lines of direction `u` the determinant with `u` takes
the value `(2 k + 1) / (2 g)`. -/
theorem two_mul_det_lineBase {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {g : ℕ} (hg : 0 < g) (k : ℕ)
    (s : ℝ) :
    2 * (g : ℝ) * ((u.1 : ℝ) * (lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ))).2 -
      u.2 * (lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ))).1) = 2 * k + 1 := by
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  have hab := bezout_real hu
  simp only [lineBase, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp
  linear_combination (2 * (k : ℝ) + 1) * hab

/-- The equally spaced lines of direction `u` miss the lattice. -/
theorem lineBase_add_smul_notMem_lattice {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {g k : ℕ}
    (hk : k < g) (s : ℝ) : lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice := by
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le k) hk
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have h := two_mul_det_lineBase hu hg k 0
  simp only [zero_smul, add_zero] at h
  have hk' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
  refine line_notMem_lattice u (ne_intCast_of_pos_of_lt_one ?_ ?_) s
  · have : 0 < 2 * (g : ℝ) * ((u.1 : ℝ) * (lineBase u g k).2 - u.2 * (lineBase u g k).1) := by
      rw [h]
      positivity
    exact (mul_pos_iff_of_pos_left (by positivity)).1 this
  · by_contra hcon
    rw [not_lt] at hcon
    have : 2 * (g : ℝ) * 1 ≤
        2 * (g : ℝ) * ((u.1 : ℝ) * (lineBase u g k).2 - u.2 * (lineBase u g k).1) :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    rw [h] at this
    linarith

/-- The `g` equally spaced straight lines of direction `u` are the lifts of the components of a
link of the punctured torus. -/
theorem isPMulti_lineBase {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (g : ℕ) :
    IsPMulti (fun (k : Fin g) (s : ℝ) => lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ))) := by
  refine ⟨fun k => ⟨u, isPLoop_line hu (lineBase_add_smul_notMem_lattice hu k.isLt)⟩,
    fun i j s s' h => ?_⟩
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 h
  have e1 : (lineBase u g i + s • ((u.1 : ℝ), (u.2 : ℝ))).1 -
      (lineBase u g j + s' • ((u.1 : ℝ), (u.2 : ℝ))).1 = m := congrArg Prod.fst hmn
  have e2 : (lineBase u g i + s • ((u.1 : ℝ), (u.2 : ℝ))).2 -
      (lineBase u g j + s' • ((u.1 : ℝ), (u.2 : ℝ))).2 = n := congrArg Prod.snd hmn
  have hi := two_mul_det_lineBase hu hg i s
  have hj := two_mul_det_lineBase hu hg j s'
  have key : ((i : ℕ) : ℝ) - (j : ℕ) = (g : ℝ) * ((u.1 : ℝ) * n - u.2 * m) := by
    rw [← e1, ← e2]
    linear_combination (-1 / 2 : ℝ) * hi + (1 / 2 : ℝ) * hj
  have key' : ((i : ℕ) : ℤ) - (j : ℕ) = (g : ℤ) * (u.1 * n - u.2 * m) := by exact_mod_cast key
  have habs : |((i : ℕ) : ℤ) - (j : ℕ)| < (g : ℤ) := by
    rw [abs_lt]
    have h1 := i.isLt
    have h2 := j.isLt
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨_, key'⟩ habs
  exact Fin.ext (by omega)

/-- The class of `g` equally spaced straight lines of direction `u`, in the skein algebra of the
punctured torus, is the `g`-th power of the class of the curve of slope `u`. -/
theorem pClass_lineBase {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (g : ℕ) :
    pClass o' R A (fun (k : Fin g) (s : ℝ) => lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ))) =
      slopeClass o' R A u ^ g :=
  pClass_lines o' R A hu _ (isPMulti_lineBase hu g)

/-! ### The links covered by the equally spaced lines -/

/-- The condition `x₁ ^ (g u₂) = -x₂ ^ (g u₁)` on a point `(exp (2π i X), exp (2π i Y))` of the
torus, in the coordinates of the plane: `2 g (u₂ X - u₁ Y)` is an odd integer. -/
theorem pexp_zpow_eq_neg_zpow_iff (u : ℤ × ℤ) (g : ℕ) (p : ℝ × ℝ) :
    (pexp p).1 ^ ((g : ℤ) * u.2) = -(pexp p).2 ^ ((g : ℤ) * u.1) ↔
      ∃ m : ℤ, 2 * (g : ℝ) * ((u.2 : ℝ) * p.1 - u.1 * p.2) = 2 * m + 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [Cover.pexp_apply, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul,
    ← circle_exp_pi_mul_eq_neg, ← Circle.exp_add, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    push_cast at hm
    have h2 : Real.pi * (2 * (g : ℝ) * ((u.2 : ℝ) * p.1 - u.1 * p.2)) =
        Real.pi * (2 * m + 1) := by linear_combination hm
    exact mul_left_cancel₀ hpi h2
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    push_cast
    linear_combination Real.pi * hm

/-- **The link covered by `g` equally spaced lines of direction `u`.**  For coprime `u₁`, `u₂`
the curves of the punctured torus covered by the `g` equally spaced straight lines of direction
`u` are the points `x` with `x₁ ^ (g u₂) = -x₂ ^ (g u₁)`. -/
theorem pSet_lineBase {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {g : ℕ} (hg : 0 < g) :
    pSet (fun (k : Fin g) (s : ℝ) => lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ))) =
      {x : Surface.puncturedTorus | (x : Circle × Circle).1 ^ ((g : ℤ) * u.2) =
        -(x : Circle × Circle).2 ^ ((g : ℤ) * u.1)} := by
  have hg' : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hg.ne'
  have hab := bezout_real hu
  ext x
  simp only [pSet, mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rintro ⟨k, s, rfl⟩
    rw [coe_proj_of_notMem (lineBase_add_smul_notMem_lattice hu k.isLt s),
      pexp_zpow_eq_neg_zpow_iff]
    refine ⟨-((k : ℕ) : ℤ) - 1, ?_⟩
    have h := two_mul_det_lineBase hu hg k s
    push_cast
    linear_combination -h
  · intro hx
    obtain ⟨θ₁, h1⟩ := Circle.exp_surjective (x : Circle × Circle).1
    obtain ⟨θ₂, h2⟩ := Circle.exp_surjective (x : Circle × Circle).2
    have hpi : (2 * Real.pi) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
    set P : ℝ × ℝ := (θ₁ / (2 * Real.pi), θ₂ / (2 * Real.pi)) with hP
    have hxP : pexp P = (x : Circle × Circle) := by
      rw [Cover.pexp_apply]
      refine Prod.ext ?_ ?_
      · show Circle.exp (2 * Real.pi * (θ₁ / (2 * Real.pi))) = _
        rw [mul_div_cancel₀ _ hpi, h1]
      · show Circle.exp (2 * Real.pi * (θ₂ / (2 * Real.pi))) = _
        rw [mul_div_cancel₀ _ hpi, h2]
    rw [← hxP, pexp_zpow_eq_neg_zpow_iff] at hx
    obtain ⟨m, hm⟩ := hx
    -- the index of the line and the lattice vector by which the point is moved onto it
    set n : ℤ := -m - 1 with hn
    have hk0 : 0 ≤ n % (g : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hg.ne')
    have hk1 : n % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hg)
    have hdiv : (g : ℤ) * (n / (g : ℤ)) + n % (g : ℤ) = n := Int.mul_ediv_add_emod n g
    set t : ℤ := n / (g : ℤ) with ht
    have hkt : ((n % (g : ℤ)).toNat : ℤ) = n % (g : ℤ) := Int.toNat_of_nonneg hk0
    have hklt : (n % (g : ℤ)).toNat < g := by
      have : ((n % (g : ℤ)).toNat : ℤ) < (g : ℤ) := by rw [hkt]; exact hk1
      exact_mod_cast this
    set k : Fin g := ⟨(n % (g : ℤ)).toNat, hklt⟩ with hk
    have hkR : ((k : ℕ) : ℝ) = (n : ℝ) - (g : ℝ) * (t : ℝ) := by
      have h3 : ((k : ℕ) : ℤ) = n - (g : ℤ) * t := by
        show ((n % (g : ℤ)).toNat : ℤ) = _
        rw [hkt]
        linarith
      exact_mod_cast h3
    set s : ℝ := (Int.gcdA u.1 u.2 : ℝ) * P.1 + (Int.gcdB u.1 u.2 : ℝ) * P.2 with hs
    have hline : lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice :=
      lineBase_add_smul_notMem_lattice hu k.isLt s
    -- the point `P` differs from a point of the `k`-th line by `t` times the lattice vector `w`
    have hdet : (u.1 : ℝ) * P.2 - u.2 * P.1 =
        (2 * ((k : ℕ) : ℝ) + 1) / (2 * (g : ℝ)) + t := by
      rw [hkR, hn]
      push_cast
      field_simp
      linear_combination -hm
    have hdiff : lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ)) - P ∈ lattice := by
      refine mem_lattice_iff_exists_eq_mk.2 ⟨t * Int.gcdB u.1 u.2, -(t * Int.gcdA u.1 u.2), ?_⟩
      refine Prod.ext ?_ ?_
      · simp only [lineBase, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        push_cast
        rw [hs]
        linear_combination (Int.gcdB u.1 u.2 : ℝ) * hdet + P.1 * hab
      · simp only [lineBase, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        push_cast
        rw [hs]
        linear_combination -(Int.gcdA u.1 u.2 : ℝ) * hdet + P.2 * hab
    refine ⟨k, s, Subtype.ext ?_⟩
    rw [coe_proj_of_notMem hline, ← hxP]
    exact Cover.pexp_eq_pexp_iff.2 hdiff

/-- The class, in the skein algebra of the punctured torus, of the system of curves
`x₁ ^ (g u₂) = -x₂ ^ (g u₁)`, for coprime `u₁`, `u₂` and `g ≥ 1`, is the `g`-th power of the
class of the curve of slope `u`. -/
theorem curveClass_puncturedTorus_zpow_eq_neg_zpow {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {g : ℕ}
    (hg : 0 < g) :
    curveClass o' R A {x : Surface.puncturedTorus | (x : Circle × Circle).1 ^ ((g : ℤ) * u.2) =
        -(x : Circle × Circle).2 ^ ((g : ℤ) * u.1)} = slopeClass o' R A u ^ g := by
  rw [← pSet_lineBase hu hg]
  exact pClass_lineBase o' R A hu g

/-! ### The torus -/

/-- The point `(1, 1)` of the torus satisfies no equation `x₁ ^ m = -x₂ ^ n`. -/
theorem one_zpow_ne_neg_one_zpow (m n : ℤ) :
    ((1 : Circle × Circle).1) ^ m ≠ -((1 : Circle × Circle).2) ^ n := by
  rw [Prod.fst_one, Prod.snd_one, one_zpow, one_zpow]
  exact fun h => Torus.neg_one_ne_one h.symm

/-- The points of the torus with `x₁ ^ m = -x₂ ^ n` are the points of the punctured torus with
this property. -/
theorem image_val_setOf_zpow_eq_neg_zpow (m n : ℤ) :
    (Subtype.val : Surface.puncturedTorus → Circle × Circle) ''
        {x : Surface.puncturedTorus | (x : Circle × Circle).1 ^ m =
          -(x : Circle × Circle).2 ^ n} =
      {y : Circle × Circle | y.1 ^ m = -y.2 ^ n} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    refine ⟨⟨y, ?_⟩, hy, rfl⟩
    rintro rfl
    exact one_zpow_ne_neg_one_zpow m n hy

/-- The image in the torus of a straight line of direction `u` of the plane is a translate of
the curve of slope `u` of the torus. -/
theorem range_pexp_line (u : ℤ × ℤ) (b : ℝ × ℝ) :
    (range fun s : ℝ => pexp (b + s • ((u.1 : ℝ), (u.2 : ℝ)))) =
      (fun p : Circle × Circle =>
        (Circle.exp (2 * Real.pi * b.1) * p.1, Circle.exp (2 * Real.pi * b.2) * p.2)) ''
        torusCurve u.1 u.2 := by
  have h : (fun s : ℝ => pexp (b + s • ((u.1 : ℝ), (u.2 : ℝ)))) =
      (fun p : Circle × Circle => (Circle.exp (2 * Real.pi * b.1) * p.1,
        Circle.exp (2 * Real.pi * b.2) * p.2)) ∘ Torus.slopeParam u.1 u.2 := by
    funext s
    simp only [Function.comp_apply, Cover.pexp_apply, Torus.slopeParam, ← Circle.exp_add]
    refine Prod.ext ?_ ?_
    · refine congrArg Circle.exp ?_
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · refine congrArg Circle.exp ?_
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [h, range_comp, range_slopeParam_eq_torusCurve]

/-- The image in the torus of the curves of the punctured torus covered by a system of curves of
the plane off the lattice. -/
theorem image_val_pSet {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : ∀ i s, γ i s ∉ lattice) :
    (Subtype.val : Surface.puncturedTorus → Circle × Circle) '' pSet γ =
      ⋃ i, range fun s => pexp (γ i s) := by
  ext x
  simp only [pSet, mem_image, mem_iUnion, mem_range]
  constructor
  · rintro ⟨y, ⟨i, s, rfl⟩, rfl⟩
    exact ⟨i, s, (coe_proj_of_notMem (hγ i s)).symm⟩
  · rintro ⟨i, s, rfl⟩
    exact ⟨proj (γ i s), ⟨i, s, rfl⟩, coe_proj_of_notMem (hγ i s)⟩

/-- **The system of curves `x₁ ^ (g u₂) = -x₂ ^ (g u₁)` of the torus**, for coprime `u₁`, `u₂`
and `g ≥ 1`, consists of `g` pairwise disjoint translates of the curve of slope `u`. -/
theorem exists_setOf_zpow_eq_neg_zpow_eq_iUnion {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {g : ℕ}
    (hg : 0 < g) :
    ∃ α β : Fin g → ℝ,
      {y : Circle × Circle | y.1 ^ ((g : ℤ) * u.2) = -y.2 ^ ((g : ℤ) * u.1)} =
          ⋃ k, (fun p : Circle × Circle => (Circle.exp (α k) * p.1, Circle.exp (β k) * p.2)) ''
            torusCurve u.1 u.2 ∧
        Pairwise (Function.onFun Disjoint fun k =>
          (fun p : Circle × Circle => (Circle.exp (α k) * p.1, Circle.exp (β k) * p.2)) ''
            torusCurve u.1 u.2) := by
  have hγ := isPMulti_lineBase hu g
  have hoff : ∀ (k : Fin g) (s : ℝ), lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice :=
    fun k s => lineBase_add_smul_notMem_lattice hu k.isLt s
  refine ⟨fun k => 2 * Real.pi * (lineBase u g k).1, fun k => 2 * Real.pi * (lineBase u g k).2,
    ?_, fun i j hij => ?_⟩
  · rw [← image_val_setOf_zpow_eq_neg_zpow, ← pSet_lineBase hu hg, image_val_pSet hoff]
    exact iUnion_congr fun k => range_pexp_line u (lineBase u g k)
  · have key : ∀ k : Fin g, (fun p : Circle × Circle =>
        (Circle.exp (2 * Real.pi * (lineBase u g k).1) * p.1,
          Circle.exp (2 * Real.pi * (lineBase u g k).2) * p.2)) '' torusCurve u.1 u.2 =
        range fun s : ℝ => pexp (lineBase u g k + s • ((u.1 : ℝ), (u.2 : ℝ))) :=
      fun k => (range_pexp_line u (lineBase u g k)).symm
    simp only [Function.onFun]
    rw [key i, key j, Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
    exact hij (hγ.2 i j s s' (Cover.pexp_eq_pexp_iff.1 hs'.symm))

/-- **The class of the system of curves `x₁ ^ (g u₂) = -x₂ ^ (g u₁)` of the torus**, for coprime
`u₁`, `u₂` and `g ≥ 1`, in the skein algebra of the torus with any orientation, is the `g`-th
power of the class of the curve of slope `u`. -/
theorem curveClass_torus_zpow_eq_neg_zpow
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) {u : ℤ × ℤ}
    (hu : IsCoprime u.1 u.2) {g : ℕ} (hg : 0 < g) :
    curveClass o R A {y : Circle × Circle | y.1 ^ ((g : ℤ) * u.2) = -y.2 ^ ((g : ℤ) * u.1)} =
      curveClass o R A (torusCurve u.1 u.2) ^ g := by
  have ho := Manifold.Orientation.restrictOpens_preserves o Surface.puncturedTorus
  have hγ := isPMulti_lineBase hu g
  have h1 := mapAlgHom_val_curveClass (o.restrictOpens Surface.puncturedTorus) R A ho
    (exists_framedLink_pSet hγ)
  rw [pSet_lineBase hu hg, image_val_setOf_zpow_eq_neg_zpow,
    curveClass_puncturedTorus_zpow_eq_neg_zpow _ R A hu hg, map_pow,
    mapAlgHom_val_slopeClass _ R A ho hu] at h1
  exact h1.symm

end Skein.Punctured
