/-
Straight lines and the circle round the origin as lifted curves.
-/
import Canon.Lemmas.Skein.Punctured.Core
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Straight lines and the circle round the origin as lifted curves

The straight lines of the plane with a direction `u` of coprime integer coordinates which miss
the integer lattice are lifts of simple closed curves of the once-punctured torus, and all of
them have the same class in the skein algebra: a line `b + s u` misses the lattice exactly when
`det (u, b)` is not an integer; two lines for which this number lies between the same consecutive
integers are joined by a family of parallel lines off the lattice, and a translation by a lattice
vector, which does not change the curve of the punctured torus, moves the number by any integer.
The circle of radius `1 / (2π)` round the origin is the lift of a simple closed curve as well.

## Main results

* `Skein.Punctured.isPLoop_line`, `Skein.Punctured.isPLoop_slopeLoop`,
  `Skein.Punctured.isPLoop_punctureLoop`: lines off the lattice and the circle round the origin
  are lifts of simple closed curves.
* `Skein.Punctured.IsPLoop.exists_link`: the lift of a simple closed curve covers a link of the
  punctured torus with one component.
* `Skein.Punctured.pClass_line`: all lines of direction `u` off the lattice have the class of the
  curve of slope `u`.
* `Skein.Punctured.slopeClass_neg`: the slopes `u` and `-u` give the same class.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-! ### The lattice and the lines of a given direction -/

/-- A point of the plane lies in the lattice exactly when its two coordinates are integers. -/
theorem mem_lattice_iff_exists_eq_mk {p : ℝ × ℝ} :
    p ∈ lattice ↔ ∃ m n : ℤ, p = ((m : ℝ), (n : ℝ)) := by
  rw [lattice, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩
    exact ⟨m, n, rfl⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨(m, n), rfl⟩

/-- A pair of coprime integers has a positive square norm. -/
theorem sq_add_sq_pos_of_isCoprime {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    0 < (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 := by
  obtain ⟨a, c, hac⟩ := hu
  rcases eq_or_ne u.1 0 with h1 | h1
  · have h2 : u.2 ≠ 0 := by
      rintro h2
      rw [h1, h2] at hac
      simp at hac
    have : (u.2 : ℝ) ≠ 0 := by exact_mod_cast h2
    positivity
  · have : (u.1 : ℝ) ≠ 0 := by exact_mod_cast h1
    positivity

/-- A line `b + s u` on which `det (u, b)` is not an integer misses the lattice. -/
theorem line_notMem_lattice (u : ℤ × ℤ) {b : ℝ × ℝ}
    (h : ∀ k : ℤ, (u.1 : ℝ) * b.2 - u.2 * b.1 ≠ k) (s : ℝ) :
    b + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice := by
  intro hmem
  obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 hmem
  have h1 : b.1 + s * u.1 = m := by simpa using congrArg Prod.fst hmn
  have h2 : b.2 + s * u.2 = n := by simpa using congrArg Prod.snd hmn
  refine h (u.1 * n - u.2 * m) ?_
  push_cast
  linear_combination (u.1 : ℝ) * h2 - (u.2 : ℝ) * h1

/-- If the line `b + s u`, with `u₁` and `u₂` coprime, misses the lattice, then `det (u, b)` is
not an integer. -/
theorem line_det_ne_intCast {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {b : ℝ × ℝ}
    (hb : ∀ s : ℝ, b + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice) (k : ℤ) :
    (u.1 : ℝ) * b.2 - u.2 * b.1 ≠ k := by
  intro hk
  have hN := sq_add_sq_pos_of_isCoprime hu
  obtain ⟨a, c, hac⟩ := hu
  have hac' : (a : ℝ) * u.1 + c * u.2 = 1 := by exact_mod_cast hac
  set p : ℝ × ℝ := (b.1 + k * c, b.2 - k * a) with hp
  have hdet : (u.1 : ℝ) * p.2 - u.2 * p.1 = 0 := by
    simp only [hp]
    linear_combination hk - (k : ℝ) * hac'
  refine hb (-((u.1 : ℝ) * p.1 + u.2 * p.2) / ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2)) ?_
  refine mem_lattice_iff_exists_eq_mk.2 ⟨-(k * c), k * a, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    push_cast
    field_simp
    simp only [hp] at hdet ⊢
    linear_combination -(u.2 : ℝ) * hdet
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    push_cast
    field_simp
    simp only [hp] at hdet ⊢
    linear_combination (u.1 : ℝ) * hdet

/-- A real number strictly between `0` and `1` is not an integer. -/
theorem ne_intCast_of_pos_of_lt_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (k : ℤ) : x ≠ k := by
  rintro rfl
  have h0' : (0 : ℤ) < k := by exact_mod_cast h0
  have h1' : k < 1 := by exact_mod_cast h1
  omega

/-- A straight line with a direction `u` of coprime integer coordinates which misses the lattice
is the lift of a simple closed curve advancing by `u`. -/
theorem isPLoop_line {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {b : ℝ × ℝ}
    (hb : ∀ s : ℝ, b + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice) :
    IsPLoop (fun s : ℝ => b + s • ((u.1 : ℝ), (u.2 : ℝ))) u := by
  refine ⟨contDiff_const.add (contDiff_id.smul contDiff_const), fun s => ?_, fun s => ?_, hb,
    fun s s' h => ?_⟩
  · beta_reduce
    rw [add_smul, one_smul, add_assoc]
  · have hd : HasDerivAt (fun s : ℝ => b + s • ((u.1 : ℝ), (u.2 : ℝ)))
        ((1 : ℝ) • ((u.1 : ℝ), (u.2 : ℝ))) s := ((hasDerivAt_id s).smul_const _).const_add b
    rw [hd.deriv, one_smul]
    intro h0
    have hN := sq_add_sq_pos_of_isCoprime hu
    have h1 : (u.1 : ℝ) = 0 := congrArg Prod.fst h0
    have h2 : (u.2 : ℝ) = 0 := congrArg Prod.snd h0
    rw [h1, h2] at hN
    norm_num at hN
  · obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 h
    obtain ⟨a, c, hac⟩ := hu
    have hac' : (a : ℝ) * u.1 + c * u.2 = 1 := by exact_mod_cast hac
    have e1 : b.1 + s * u.1 - (b.1 + s' * u.1) = m := by simpa using congrArg Prod.fst hmn
    have e2 : b.2 + s * u.2 - (b.2 + s' * u.2) = n := by simpa using congrArg Prod.snd hmn
    refine ⟨-(a * m + c * n), ?_⟩
    push_cast
    linear_combination (s - s') * hac' - (a : ℝ) * e1 - (c : ℝ) * e2

/-! ### The link covered by a lifted curve -/

/-- The lift of a simple closed curve covers a link of the punctured torus with one component,
run through with period `2π`. -/
theorem IsPLoop.exists_link {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      (∀ i t, K i t = proj (c (t / (2 * Real.pi)))) ∧ K.carrier = pSet ![c] := by
  obtain ⟨hsm, hper, hder, hoff, hinj⟩ := hc
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hsm' : ContDiff ℝ ∞ fun t : ℝ => c (t / (2 * Real.pi)) :=
    hsm.comp (contDiff_id.div_const _)
  have hoff' : ∀ t : ℝ, c (t / (2 * Real.pi)) ∉ lattice := fun t => hoff _
  have hder' : ∀ t : ℝ, deriv (fun t : ℝ => c (t / (2 * Real.pi))) t ≠ 0 := by
    intro t
    have h1 : HasDerivAt c (deriv c (t / (2 * Real.pi))) (t / (2 * Real.pi)) :=
      ((hsm.differentiable (by simp)) _).hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => t / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
      (hasDerivAt_id t).div_const _
    have h3 := h1.scomp t h2
    rw [show (fun t : ℝ => c (t / (2 * Real.pi))) = c ∘ fun t : ℝ => t / (2 * Real.pi) from rfl,
      h3.deriv]
    exact smul_ne_zero (one_div_ne_zero hpi) (hder _)
  let K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1 :=
    { toFun := fun _ t => proj (c (t / (2 * Real.pi)))
      contMDiff' := fun _ => contMDiff_proj_comp hsm'.contMDiff hoff'
      periodic' := fun _ t => by
        show proj (c ((t + 2 * Real.pi) / (2 * Real.pi))) = proj (c (t / (2 * Real.pi)))
        rw [proj_eq_proj_iff (hoff' _) (hoff' _), add_div, div_self hpi, hper,
          add_sub_cancel_left]
        exact mem_lattice_iff_exists_eq_mk.2 ⟨w.1, w.2, rfl⟩
      mfderiv_ne_zero' := fun _ t h0 => by
        have hi := (injective_mfderiv_proj_comp_iff hsm' hoff' t).2 (hder' t)
        have h1 : (1 : ℝ) = 0 := hi (by rw [h0]; rfl)
        exact one_ne_zero h1
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, by
        obtain ⟨k, hk⟩ := hinj _ _ ((proj_eq_proj_iff (hoff' s) (hoff' t)).1 h)
        refine ⟨-k, ?_⟩
        push_cast
        field_simp at hk
        linarith⟩ }
  refine ⟨K, fun i t => rfl, ?_⟩
  ext x
  simp only [Knot.Link.carrier, pSet, mem_iUnion, mem_range, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨i, t, rfl⟩
    exact ⟨i, t / (2 * Real.pi), rfl⟩
  · rintro ⟨i, s, rfl⟩
    refine ⟨i, s * (2 * Real.pi), ?_⟩
    show proj (c (s * (2 * Real.pi) / (2 * Real.pi))) = proj (c s)
    rw [mul_div_assoc, div_self hpi, mul_one]

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Two curves of the plane with the same image in the punctured torus, point by point, have the
same class. -/
theorem pClass_congr_proj {c c' : ℝ → ℝ × ℝ} (h : ∀ s, proj (c s) = proj (c' s)) :
    pClass o' R A ![c] = pClass o' R A ![c'] := by
  have hset : pSet ![c] = pSet ![c'] := by
    simp only [pSet, Matrix.cons_val_fin_one, h]
  rw [pClass, pClass, hset]

/-! ### Straight lines -/

/-- The straight line of slope `u` is the lift of a simple closed curve. -/
theorem isPLoop_slopeLoop {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) : IsPLoop (slopeLoop u) u := by
  have hN := sq_add_sq_pos_of_isCoprime hu
  set b₁ : ℝ × ℝ := (1 / (2 * ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2))) • (-(u.2 : ℝ), (u.1 : ℝ))
    with hb₁
  have hdet₁ : (u.1 : ℝ) * b₁.2 - u.2 * b₁.1 = 1 / 2 := by
    simp only [hb₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  refine isPLoop_line hu (b := b₁) (line_notMem_lattice u fun k => ?_)
  rw [hdet₁]
  exact ne_intCast_of_pos_of_lt_one (by norm_num) (by norm_num) k

/-- A line of direction `u` on which `det (u, ·)` lies strictly between `0` and `1` has the class
of the curve of slope `u`: the two lines are joined by a family of parallel lines off the
lattice. -/
theorem pClass_line_of_det_pos_of_det_lt_one {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {b : ℝ × ℝ}
    (h0 : 0 < (u.1 : ℝ) * b.2 - u.2 * b.1) (h1 : (u.1 : ℝ) * b.2 - u.2 * b.1 < 1) :
    pClass o' R A ![fun s : ℝ => b + s • ((u.1 : ℝ), (u.2 : ℝ))] = slopeClass o' R A u := by
  have hN := sq_add_sq_pos_of_isCoprime hu
  set b₁ : ℝ × ℝ := (1 / (2 * ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2))) • (-(u.2 : ℝ), (u.1 : ℝ))
    with hb₁
  have hdet₁ : (u.1 : ℝ) * b₁.2 - u.2 * b₁.1 = 1 / 2 := by
    simp only [hb₁, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  -- the moving base point
  set β : ℝ → ℝ × ℝ := fun τ => b + Real.smoothTransition τ • (b₁ - b) with hβ
  have hβsm : ContDiff ℝ ∞ β :=
    contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)
  have hoff : ∀ τ s : ℝ, β τ + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice := by
    intro τ
    refine line_notMem_lattice u fun k => ?_
    have hρ0 := Real.smoothTransition.nonneg τ
    have hρ1 := Real.smoothTransition.le_one τ
    have hdet : (u.1 : ℝ) * (β τ).2 - u.2 * (β τ).1 =
        (1 - Real.smoothTransition τ) * ((u.1 : ℝ) * b.2 - u.2 * b.1) +
          Real.smoothTransition τ * (1 / 2) := by
      simp only [hβ, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_sub, Prod.snd_sub]
      linear_combination Real.smoothTransition τ * hdet₁
    rw [hdet]
    refine ne_intCast_of_pos_of_lt_one ?_ ?_ k
    · nlinarith [mul_nonneg (sub_nonneg.2 hρ1) h0.le, mul_nonneg hρ0 (sub_nonneg.2 h1.le)]
    · nlinarith [mul_nonneg (sub_nonneg.2 hρ1) (sub_nonneg.2 h1.le), mul_nonneg hρ0 h0.le]
  -- the family of links
  have key : ∀ τ : ℝ, ∃ K : Knot.Link ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus 1,
      (∀ i t, K i t = proj (β τ + (t / (2 * Real.pi)) • ((u.1 : ℝ), (u.2 : ℝ)))) ∧
        K.carrier = pSet ![fun s : ℝ => β τ + s • ((u.1 : ℝ), (u.2 : ℝ))] :=
    fun τ => (isPLoop_line hu (hoff τ)).exists_link
  choose Φ hΦ hcar using key
  have hsmooth : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞
      fun p : ℝ × ℝ => Φ p.1 i p.2 := by
    intro i
    have hfun : (fun p : ℝ × ℝ => Φ p.1 i p.2) =
        fun p : ℝ × ℝ => proj (β p.1 + (p.2 / (2 * Real.pi)) • ((u.1 : ℝ), (u.2 : ℝ))) :=
      funext fun p => hΦ p.1 i p.2
    rw [hfun]
    refine contMDiff_proj_comp ?_ fun p => hoff p.1 _
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((hβsm.comp contDiff_fst).add
      ((contDiff_snd.div_const _).smul contDiff_const)).contMDiff
  have hfam := SkeinModule.mk_ofSet_eq_of_link_family (thickenedOrientation o') R A hsmooth
    (fun _ _ _ _ => BoundarylessManifold.isInteriorPoint) (a := -1) (b := 1) (by norm_num)
  have hβ0 : β 0 = b := by simp [hβ, Real.smoothTransition.zero]
  have hβ1 : β 1 = b₁ := by simp [hβ, Real.smoothTransition.one]
  rw [hcar 0, hcar 1, hβ0, hβ1] at hfam
  rw [slopeClass, pClass_eq_mk_ofSet, pClass_eq_mk_ofSet]
  exact hfam

/-- All straight lines of slope `u` off the lattice have the class of the curve of slope `u`. -/
theorem pClass_line {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) {b : ℝ × ℝ}
    (hb : ∀ s : ℝ, b + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice) :
    pClass o' R A ![fun s : ℝ => b + s • ((u.1 : ℝ), (u.2 : ℝ))] = slopeClass o' R A u := by
  have hδ := line_det_ne_intCast hu hb
  obtain ⟨a, c, hac⟩ := id hu
  have hac' : (a : ℝ) * u.1 + c * u.2 = 1 := by exact_mod_cast hac
  set k : ℤ := ⌊(u.1 : ℝ) * b.2 - u.2 * b.1⌋ with hk
  -- the translate by the lattice vector `(k c, -k a)`, on which the determinant drops by `k`
  set b' : ℝ × ℝ := (b.1 + k * c, b.2 - k * a) with hb'
  have hdet : (u.1 : ℝ) * b'.2 - u.2 * b'.1 = (u.1 : ℝ) * b.2 - u.2 * b.1 - k := by
    simp only [hb']
    linear_combination -(k : ℝ) * hac'
  have h0 : 0 < (u.1 : ℝ) * b'.2 - u.2 * b'.1 := by
    rw [hdet]
    exact sub_pos.2 (lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hδ k)))
  have h1 : (u.1 : ℝ) * b'.2 - u.2 * b'.1 < 1 := by
    rw [hdet]
    linarith [Int.lt_floor_add_one ((u.1 : ℝ) * b.2 - u.2 * b.1)]
  have hoff' : ∀ s : ℝ, b' + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice :=
    line_notMem_lattice u (ne_intCast_of_pos_of_lt_one h0 h1)
  rw [← pClass_line_of_det_pos_of_det_lt_one o' R A hu h0 h1]
  refine pClass_congr_proj o' R A fun s => ?_
  rw [proj_eq_proj_iff (hb s) (hoff' s)]
  refine mem_lattice_iff_exists_eq_mk.2 ⟨-(k * c), k * a, Prod.ext ?_ ?_⟩
  · simp only [hb', Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    push_cast
    ring
  · simp only [hb', Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    push_cast
    ring

/-- The curves of slopes `u` and `-u` have the same class. -/
theorem slopeClass_neg {u : ℤ × ℤ} (hu : IsCoprime u.1 u.2) :
    slopeClass o' R A (-u) = slopeClass o' R A u := by
  have hN := sq_add_sq_pos_of_isCoprime hu
  set b₂ : ℝ × ℝ := (1 / (2 * ((u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2))) • ((u.2 : ℝ), -(u.1 : ℝ))
    with hb₂
  have hdet : (u.1 : ℝ) * b₂.2 - u.2 * b₂.1 = -(1 / 2) := by
    simp only [hb₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
    ring
  have hoff : ∀ s : ℝ, b₂ + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice := by
    refine line_notMem_lattice u fun k hk => ?_
    rw [hdet] at hk
    have h2 : (2 * k : ℤ) = -1 := by
      have : (2 : ℝ) * k = -1 := by linarith
      exact_mod_cast this
    omega
  have hL : ∀ s : ℝ, slopeLoop (-u) s = b₂ + (-s) • ((u.1 : ℝ), (u.2 : ℝ)) := by
    intro s
    simp only [slopeLoop, hb₂, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_sq, neg_neg]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      ring
  rw [← pClass_line o' R A hu hoff]
  have hset : pSet ![slopeLoop (-u)] =
      pSet ![fun s : ℝ => b₂ + s • ((u.1 : ℝ), (u.2 : ℝ))] := by
    ext x
    simp only [pSet, mem_iUnion, mem_range, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, -s, by rw [hL]⟩
    · rintro ⟨i, s, rfl⟩
      exact ⟨i, -s, by rw [hL, neg_neg]⟩
  rw [slopeClass, pClass, pClass, hset]

/-! ### The circle round the origin -/

/-- The circle round the origin is the lift of a simple closed curve. -/
theorem isPLoop_punctureLoop : IsPLoop punctureLoop 0 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  refine ⟨?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s s' h => ?_⟩
  · exact ContDiff.const_smul (1 / (2 * Real.pi))
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).prodMk
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  · simp only [punctureLoop, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp
  · have h1 : HasDerivAt (fun s : ℝ => Real.cos (2 * Real.pi * s))
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).cos
    have h2 : HasDerivAt (fun s : ℝ => Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * s) * (2 * Real.pi)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi)).sin
    have h3 : HasDerivAt punctureLoop ((1 / (2 * Real.pi)) •
        (-Real.sin (2 * Real.pi * s) * (2 * Real.pi),
          Real.cos (2 * Real.pi * s) * (2 * Real.pi))) s :=
      (h1.prodMk h2).const_smul (1 / (2 * Real.pi))
    rw [h3.deriv]
    intro h0
    have e1 : -Real.sin (2 * Real.pi * s) = 0 := by
      have := congrArg Prod.fst h0
      simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
      field_simp at this
      linarith
    have e2 : Real.cos (2 * Real.pi * s) = 0 := by
      have := congrArg Prod.snd h0
      simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
      field_simp at this
      linarith
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
  · intro hmem
    obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 hmem
    have e1 : 1 / (2 * Real.pi) * Real.cos (2 * Real.pi * s) = m := by
      simpa [punctureLoop] using congrArg Prod.fst hmn
    have e2 : 1 / (2 * Real.pi) * Real.sin (2 * Real.pi * s) = n := by
      simpa [punctureLoop] using congrArg Prod.snd hmn
    have hc := Real.cos_le_one (2 * Real.pi * s)
    have hc' := Real.neg_one_le_cos (2 * Real.pi * s)
    have hs := Real.sin_le_one (2 * Real.pi * s)
    have hs' := Real.neg_one_le_sin (2 * Real.pi * s)
    have hm : m = 0 := by
      have h1 : |(m : ℝ)| < 1 := by
        rw [← e1, one_div, ← div_eq_inv_mul, abs_lt]
        constructor
        · rw [lt_div_iff₀ hpi]
          nlinarith
        · rw [div_lt_one hpi]
          linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have hn : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        rw [← e2, one_div, ← div_eq_inv_mul, abs_lt]
        constructor
        · rw [lt_div_iff₀ hpi]
          nlinarith
        · rw [div_lt_one hpi]
          linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hm, Int.cast_zero] at e1
    rw [hn, Int.cast_zero] at e2
    have e1' : Real.cos (2 * Real.pi * s) = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h (one_div_ne_zero hpi.ne')
      · exact h
    have e2' : Real.sin (2 * Real.pi * s) = 0 := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h (one_div_ne_zero hpi.ne')
      · exact h
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s)]
  · obtain ⟨m, n, hmn⟩ := mem_lattice_iff_exists_eq_mk.1 h
    have e1 : 1 / (2 * Real.pi) * Real.cos (2 * Real.pi * s) -
        1 / (2 * Real.pi) * Real.cos (2 * Real.pi * s') = m := by
      simpa [punctureLoop] using congrArg Prod.fst hmn
    have e2 : 1 / (2 * Real.pi) * Real.sin (2 * Real.pi * s) -
        1 / (2 * Real.pi) * Real.sin (2 * Real.pi * s') = n := by
      simpa [punctureLoop] using congrArg Prod.snd hmn
    have hc := Real.cos_le_one (2 * Real.pi * s)
    have hc' := Real.neg_one_le_cos (2 * Real.pi * s)
    have hs := Real.sin_le_one (2 * Real.pi * s)
    have hs' := Real.neg_one_le_sin (2 * Real.pi * s)
    have kc := Real.cos_le_one (2 * Real.pi * s')
    have kc' := Real.neg_one_le_cos (2 * Real.pi * s')
    have ks := Real.sin_le_one (2 * Real.pi * s')
    have ks' := Real.neg_one_le_sin (2 * Real.pi * s')
    have hm : m = 0 := by
      have h1 : |(m : ℝ)| < 1 := by
        rw [← e1, ← mul_sub, abs_lt]
        constructor
        · rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hpi]
          nlinarith
        · rw [one_div, ← div_eq_inv_mul, div_lt_one hpi]
          linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    have hn : n = 0 := by
      have h1 : |(n : ℝ)| < 1 := by
        rw [← e2, ← mul_sub, abs_lt]
        constructor
        · rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ hpi]
          nlinarith
        · rw [one_div, ← div_eq_inv_mul, div_lt_one hpi]
          linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hm, Int.cast_zero, ← mul_sub] at e1
    rw [hn, Int.cast_zero, ← mul_sub] at e2
    have e1' : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h (one_div_ne_zero hpi.ne')
      · exact sub_eq_zero.1 h
    have e2' : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
      rcases mul_eq_zero.1 e2 with h | h
      · exact absurd h (one_div_ne_zero hpi.ne')
      · exact sub_eq_zero.1 h
    have hang : ((2 * Real.pi * s' : ℝ) : Real.Angle) = ((2 * Real.pi * s : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj (by simpa using e1'.symm) (by simpa using e2'.symm)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    refine ⟨k, ?_⟩
    have : 2 * Real.pi * (s' - (s + k)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpi.ne'
    · linarith

end Skein.Punctured
