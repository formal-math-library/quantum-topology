import Canon.Lemmas.RepresentationTheory.CellAction.Edge
import Canon.Lemmas.RepresentationTheory.CellAction.Steps
import Mathlib.Algebra.Ring.GeomSum

/-!
# Steps along an edge

A twist at the partner letter of a vertex of level `n` of an edge splits between the vertices of
the two neighbouring levels: with `a`, `b` the coefficients of `(1 + η) ^ n`, the coordinates
`x`, `y` give `b x + a N y` one level below and `y` one level above.
-/

open MvPolynomial

namespace CellAction

variable {k S : Type*} [Field k] [NeZero (2 : k)] [Fintype S] [DecidableEq S]
  {Ω : Weights k S} {V : Type*}

namespace Weights

omit [NeZero (2 : k)] in
/-- Modulo the edge, powers of the top variable are multiples of powers of the neighbour sum. -/
theorem X_pow_sub_mem {s o : S} (h : Ω.IsEdge s o) (i : ℕ) :
    X s ^ i - C ((-(Ω.entry s o)⁻¹) ^ i) * Ω.nbrSum o ^ i ∈ Ω.edgeIdeal s o := by
  rw [map_pow, ← mul_pow]
  refine Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ i) ?_
  have he : (C (Ω.entry s o)⁻¹ : MvPolynomial S k) * C (Ω.entry s o) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h.entry_ne, map_one]
  convert Ideal.mul_mem_left _ (C (Ω.entry s o)⁻¹) (Ω.nbrSum_add_mem (o := o) h.ne) using 1
  rw [map_neg]
  linear_combination -(X s) * he

omit [NeZero (2 : k)] in
/-- The product that has to vanish at a level: a power of the neighbour sum and the combination
of the two coordinates. -/
theorem pow_mul_top_mem {s o : S} (h : Ω.IsEdge s o) (p : ℕ) :
    Ω.nbrSum o ^ p * (C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o +
      C (pairSeq (Ω.edgeConst s o) (p + 1)).2 * Ω.root o) ∈ Ω.levelIdeal s o (p + 1) := by
  have h1 := Ideal.mul_mem_left _ (C ((2 : k) ^ (p + 1))) (Ω.pow_mem_levelIdeal (s := s) (o := o)
    (p + 1))
  have h2 : (C ((2 : k) ^ (p + 1)) : MvPolynomial S k) * X o ^ (p + 1) =
      (Ω.root o + Ω.nbrSum o) ^ (p + 1) := by
    rw [map_pow, ← mul_pow, map_ofNat, Ω.root_eq, sub_add_cancel]
  rw [h2] at h1
  convert sub_mem h1 (Ω.edgeIdeal_le_levelIdeal _ (Ω.root_pow_sub_mem h p)) using 1
  ring

end Weights

namespace Cells

variable {𝒞 : Cells Ω V} {M N : Type*} [AddCommGroup M] [Module (MvPolynomial S k) M]
  [AddCommGroup N] [Module (MvPolynomial S k) N] {v w : V} {s o : S} {u : M →+ N} {x y : M}
  {p : ℕ}

variable (h : Ω.IsEdge s o) (hJ : 𝒞.ideal v = Ω.levelIdeal s o (p + 1))
include h hJ

/-- The edge ideal kills both coordinates. -/
theorem smul_edgeIdeal (ht : Ω.IsTwist o u) (he : 𝒞.IsSolution v (u x + Ω.root o • u y))
    {f : MvPolynomial S k} (hf : f ∈ Ω.edgeIdeal s o) : f • x = 0 ∧ f • y = 0 := by
  obtain ⟨h1, h2⟩ := Ω.parts_mem_edgeIdeal h.ne hf
  obtain ⟨hex, hey⟩ := (ht.eqs_invariant (Ω.evenPart_invariant o f)).1
    (he _ (hJ ▸ Ω.edgeIdeal_le_levelIdeal _ h1))
  obtain ⟨hox, hoy⟩ := (ht.eqs_invariant (Ω.oddPart_invariant o f)).1
    (he _ (hJ ▸ Ω.edgeIdeal_le_levelIdeal _ h2))
  rw [← Ω.evenPart_add_root_mul_oddPart o f]
  simp only [add_smul, mul_smul, hex, hey, hox, hoy, smul_zero, add_zero, and_self]

/-- The relations of the coordinates of a solution at a level. -/
theorem smul_pow_nbrSum (ht : Ω.IsTwist o u) (he : 𝒞.IsSolution v (u x + Ω.root o • u y)) :
    Ω.nbrSum o ^ p • ((C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
        (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x) = 0 ∧
      Ω.nbrSum o ^ (p + 2) • y = 0 := by
  set c := Ω.edgeConst s o with hc
  set a := (pairSeq c (p + 1)).1 with ha
  set b := (pairSeq c (p + 1)).2 with hb
  set lam : k := (2 : k)⁻¹ ^ (p + 1)
  obtain ⟨h1, h2⟩ := (ht.eqs (Ω.evenPart_add_root_mul_oddPart o (X o ^ (p + 1)))
    (Ω.evenPart_invariant o _) (Ω.oddPart_invariant o _)).1
    (he _ (hJ ▸ Ω.pow_mem_levelIdeal (p + 1)))
  obtain ⟨hE, hO⟩ := Ω.parts_X_pow_mem h p
  have hk := fun {f} hf => smul_edgeIdeal h hJ ht he (f := f) hf
  have hEx := (hk hE).1
  have hEy := (hk hE).2
  have hOx := (hk hO).1
  have hOy := (hk (Ideal.mul_mem_left _ (Ω.root o * Ω.root o) hO)).2
  have hsq := (hk (Ideal.mul_mem_left _ (C (lam * b) * Ω.nbrSum o ^ p)
    (Ω.root_sq_add_mem h))).2
  rw [sub_smul, sub_eq_zero] at hEx hEy hOx
  rw [mul_sub, sub_smul, sub_eq_zero] at hOy
  rw [hEy, hOx] at h2
  rw [hEx, hOy] at h1
  rw [mul_add, add_smul, add_eq_zero_iff_eq_neg] at hsq
  rw [show (Ω.root o * Ω.root o * (C (lam * b) * Ω.nbrSum o ^ p)) =
    C (lam * b) * Ω.nbrSum o ^ p * (Ω.root o * Ω.root o) by ring, hsq] at h1
  have hlam : lam ≠ 0 := pow_ne_zero _ (inv_ne_zero two_ne_zero)
  have hinv : ∀ {m : M} {q : k}, q ≠ 0 → (C q : MvPolynomial S k) • m = 0 → m = 0 := by
    intro m q hq hm
    have := congrArg ((C q⁻¹ : MvPolynomial S k) • ·) hm
    simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hq] using this
  refine ⟨hinv hlam ?_, hinv (q := lam * ((1 + c) ^ (p + 1)))
    (mul_ne_zero hlam (pow_ne_zero _ h.one_add_edgeConst_ne_zero)) ?_⟩
  · rw [← h2]
    simp only [map_mul, lam, ha, hb, hc]
    module
  · rw [← pairSeq_norm, ← ha, ← hb]
    have h3 : (C a * Ω.nbrSum o : MvPolynomial S k) •
        ((C (lam * b) * Ω.nbrSum o ^ p) • x + (C (lam * a) * Ω.nbrSum o ^ (p + 1)) • y) -
        (C b : MvPolynomial S k) • ((C (lam * a) * Ω.nbrSum o ^ (p + 1)) • x +
          -((C (lam * b) * Ω.nbrSum o ^ p * (C c * (Ω.nbrSum o * Ω.nbrSum o))) • y)) = 0 := by
      rw [h1, h2, smul_zero, smul_zero, sub_zero]
    rw [← h3]
    simp only [map_mul, map_add, map_pow]
    module

/-- The coordinate of the level below is a solution there. -/
theorem isSolution_below (hw : 𝒞.ideal w = Ω.levelIdeal o s p) (ht : Ω.IsTwist o u)
    (he : 𝒞.IsSolution v (u x + Ω.root o • u y)) :
    𝒞.IsSolution w ((C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
      (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x) := by
  set z := (C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
    (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x
  have hI : ∀ {f}, f ∈ Ω.edgeIdeal s o → f • z = 0 := fun {f} hf => by
    obtain ⟨hx, hy⟩ := smul_edgeIdeal h hJ ht he hf
    rw [smul_add, smul_comm f, smul_comm f, hx, hy, smul_zero, smul_zero, add_zero]
  intro f hf
  rw [hw, Weights.levelIdeal, ← Ω.edgeIdeal_comm] at hf
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [add_smul, hI hq, zero_add, mul_smul]
  have h1 := hI (Weights.X_pow_sub_mem h p)
  rw [sub_smul, sub_eq_zero, mul_smul, (smul_pow_nbrSum h hJ ht he).1, smul_zero] at h1
  rw [h1, smul_zero]

/-- The coordinate of the level above is a solution there. -/
theorem isSolution_above (hw : 𝒞.ideal w = Ω.levelIdeal o s (p + 2)) (ht : Ω.IsTwist o u)
    (he : 𝒞.IsSolution v (u x + Ω.root o • u y)) : 𝒞.IsSolution w y := by
  intro f hf
  rw [hw, Weights.levelIdeal, ← Ω.edgeIdeal_comm] at hf
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [add_smul, (smul_edgeIdeal h hJ ht he hq).2, zero_add, mul_smul]
  have h1 := (smul_edgeIdeal h hJ ht he (Weights.X_pow_sub_mem h (p + 2))).2
  rw [sub_smul, sub_eq_zero, mul_smul, (smul_pow_nbrSum h hJ ht he).2, smul_zero] at h1
  rw [h1, smul_zero]

/-- The level above is one step forward. -/
theorem isNext_level (hπ : 𝒞.π w = o) (hw : 𝒞.ideal w = Ω.levelIdeal o s (p + 2))
    (hb : (pairSeq (Ω.edgeConst s o) (p + 1)).2 ≠ 0) :
    𝒞.IsNext v w ((pairSeq (Ω.edgeConst s o) (p + 1)).1 /
      (pairSeq (Ω.edgeConst s o) (p + 1)).2) := by
  set c := Ω.edgeConst s o
  set a := (pairSeq c (p + 1)).1
  set b := (pairSeq c (p + 1)).2
  intro f hf
  rw [hπ, hw]
  rw [hJ] at hf
  obtain ⟨q, hq, r, hr, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  have hle : ∀ {g}, g ∈ Ω.edgeIdeal s o → g ∈ Ω.levelIdeal o s (p + 2) := fun hg =>
    Ω.edgeIdeal_le_levelIdeal _ (Ω.edgeIdeal_comm o s ▸ hg)
  have hN : Ω.nbrSum o ^ (p + 2) ∈ Ω.levelIdeal o s (p + 2) := by
    have h1 := sub_mem (Ω.pow_mem_levelIdeal (s := o) (o := s) (p + 2))
      (hle (Weights.X_pow_sub_mem h (p + 2)))
    rw [sub_sub_cancel] at h1
    have h2 := Ideal.mul_mem_left _ (C ((-(Ω.entry s o)⁻¹) ^ (p + 2))⁻¹) h1
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _
      (neg_ne_zero.2 (inv_ne_zero h.entry_ne))), map_one, one_mul] at h2
  obtain ⟨e1, e2⟩ := Ω.parts_mem_edgeIdeal h.ne hq
  obtain ⟨h1, h2⟩ := Ω.parts_X_pow_mem h p
  set E := Ω.evenPart o (X o ^ (p + 1))
  set O := Ω.oddPart o (X o ^ (p + 1))
  set lam : k := (2 : k)⁻¹ ^ (p + 1)
  set n := Ω.nbrSum o
  set A := Ω.evenPart o r
  set B := Ω.oddPart o r
  have hsum : Ω.evenPart o (q + r * X o ^ (p + 1)) = Ω.evenPart o q +
      (A * E + Ω.root o * Ω.root o * (B * O)) ∧
      Ω.oddPart o (q + r * X o ^ (p + 1)) = Ω.oddPart o q + (A * O + B * E) := by
    obtain ⟨m1, m2⟩ := Ω.evenPart_mul o r (X o ^ (p + 1))
    rw [← m1, ← m2]
    constructor
    · simp only [Weights.evenPart, map_add]; ring
    · simp only [Weights.oddPart, map_add]; ring
  rw [hsum.1, hsum.2]
  have hdiv : (C (a / b) : MvPolynomial S k) * C b = C a := by
    rw [← map_mul, div_mul_cancel₀ _ hb]
  convert add_mem (add_mem (add_mem (hle (sub_mem e1 (Ideal.mul_mem_left _ (C (a / b) * n) e2)))
    (hle (Ideal.mul_mem_left _ (A - C (a / b) * n * B) h1)))
    (hle (Ideal.mul_mem_left _ (Ω.root o * Ω.root o * B - C (a / b) * n * A) h2)))
    (add_mem (hle (Ideal.mul_mem_left _ (B * (C (lam * b) * n ^ p)) (Ω.root_sq_add_mem h)))
      (Ideal.mul_mem_left _ (-B * (C (a / b) * C (lam * a) + C c * C (lam * b))) hN)) using 1
  simp only [map_mul, lam, n, c]
  linear_combination (-A * C ((2 : k)⁻¹ ^ (p + 1)) * Ω.nbrSum o ^ (p + 1)) * hdiv

omit hJ in
/-- The coefficient of a twist at the partner, in the coordinates of the two levels. -/
theorem cellLin_level (hπ : 𝒞.π v = s) (g : M →+ 𝒞.CellRing v) (hg : Ω.IsInvLinear o g) :
    (pairSeq (Ω.edgeConst s o) (p + 1)).2 * 𝒞.cellLin v (g x + Ω.root o • g y) =
      𝒞.cellLin v (g ((C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
          (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x)) +
        Ω.entry s o * (pairSeq (Ω.edgeConst s o) (p + 2)).2 * 𝒞.cellConst v (g y) := by
  rw [show (pairSeq (Ω.edgeConst s o) (p + 2)).2 =
    (pairSeq (Ω.edgeConst s o) (p + 1)).1 + (pairSeq (Ω.edgeConst s o) (p + 1)).2 from rfl,
    map_add, map_add, map_add, hg _ (by rw [map_mul, Ω.refl_C, Ω.refl_nbrSum]), hg _ (Ω.refl_C o _),
    cellLin_smul, cellLin_smul, cellLin_smul, constCoeff_C, linCoeff_C, constCoeff_mul,
    constCoeff_C, Ω.constCoeff_nbrSum, linCoeff_mul, constCoeff_C, linCoeff_C,
    Ω.constCoeff_root, Ω.linCoeff_root, hπ, Ω.linCoeff_nbrSum, if_neg h.ne]
  ring

omit hJ in
/-- An element killed by the power of the neighbour sum below a level has no constant term, and
its two linear coefficients are proportional. -/
theorem linCoeff_of_smul_mem {f : MvPolynomial S k}
    (hf : Ω.nbrSum o ^ (p + 1) * f ∈ Ω.levelIdeal s o (p + 2)) :
    2 * ((pairSeq (Ω.edgeConst s o) (p + 2)).2 * linCoeff k s f) =
      Ω.entry s o * ((pairSeq (Ω.edgeConst s o) (p + 2)).2 -
        (pairSeq (Ω.edgeConst s o) (p + 2)).1) * linCoeff k o f := by
  obtain ⟨-, l, hl⟩ := Ω.coeff_lineEval_levelIdeal h hf
  rw [mul_comm, map_mul, map_pow, Ω.lineEval_nbrSum h, Polynomial.coeff_mul_X_pow',
    if_pos (by omega), show p + 2 - (p + 1) = 1 by omega, (Ω.coeff_lineEval h.ne f).2,
    QuadraticAlgebra.ext_iff] at hl
  obtain ⟨h1, h2⟩ := hl
  dsimp only at h1 h2
  set a := (pairSeq (Ω.edgeConst s o) (p + 2)).1
  set b := (pairSeq (Ω.edgeConst s o) (p + 2)).2
  have h0 := h.entry_ne
  have h20 : (2 : k) ≠ 0 := two_ne_zero
  field_simp at h1 h2
  linear_combination -b * h1 + (Ω.entry s o * a) * h2

/-- A negligible coordinate below gives no coefficient at the level. -/
theorem cellLin_of_negligible_below {q : ℕ} (hp : p = q + 1) (hπ : 𝒞.π v = s) (hπw : 𝒞.π w = o)
    (hw : 𝒞.ideal w = Ω.levelIdeal o s p) (hb : (pairSeq (Ω.edgeConst s o) (p + 1)).2 ≠ 0)
    {z : M} (hz : Ω.nbrSum o ^ p • z = 0) (hn : 𝒞.Negligible w z)
    (g : M →+ 𝒞.CellRing v) (hg : Ω.IsInvLinear o g) : 𝒞.cellLin v (g z) = 0 := by
  subst hp
  have hle : 𝒞.ideal v ≤ 𝒞.ideal w := by
    rw [hJ, hw]; exact Ω.levelIdeal_le h.symm (q + 1)
  have h1 : Ω.nbrSum o ^ (q + 1) • g z = 0 := by
    rw [← hg _ (by rw [map_pow, Ω.refl_nbrSum]), hz, map_zero]
  obtain ⟨f, hf⟩ := 𝒞.cellMk_surjective v (g z)
  rw [← hf, smul_cellMk] at h1
  have h2 := linCoeff_of_smul_mem (p := q) h (hJ ▸ Ideal.Quotient.eq_zero_iff_mem.1 h1)
  have h3 : 𝒞.cellLin w (𝒞.cellProj v w hle (g z)) = 0 :=
    cellLin_eq_zero_of_negligible hn ((𝒞.cellProj v w hle).toAddMonoidHom.comp g)
      (by rw [hπw]; exact (Ω.isInvLinear_linearMap _ (𝒞.cellProj v w hle)).comp hg)
  rw [← hf, cellProj_mk, cellLin_mk, hπw] at h3
  rw [h3, mul_zero] at h2
  rw [← hf, cellLin_mk, hπ]
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_left hb

/-- A negligible twist at a level has a negligible coordinate below. -/
theorem negligible_below (hπ : 𝒞.π v = s) (hπw : 𝒞.π w = o)
    (hw : 𝒞.ideal w = Ω.levelIdeal o s p) (hbp : (pairSeq (Ω.edgeConst s o) p).2 ≠ 0)
    (ht : Ω.IsTwist o u)
    (hn : 𝒞.Negligible v (u x + Ω.root o • u y)) :
    𝒞.Negligible w ((C (pairSeq (Ω.edgeConst s o) (p + 1)).1 * Ω.nbrSum o) • y +
      (C (pairSeq (Ω.edgeConst s o) (p + 1)).2 : MvPolynomial S k) • x) := by
  set c := Ω.edgeConst s o
  set a := (pairSeq c (p + 1)).1
  set b := (pairSeq c (p + 1)).2
  set r : MvPolynomial S k := C a * Ω.nbrSum o + C b * Ω.root o with hr
  let η : 𝒞.CellRing w →ₗ[MvPolynomial S k] 𝒞.CellRing v :=
    Submodule.mapQ _ _ (LinearMap.lsmul (MvPolynomial S k) _ r) fun f hf => by
      rw [Submodule.mem_comap, LinearMap.lsmul_apply, smul_eq_mul, hJ]
      rw [hw, Weights.levelIdeal, ← Ω.edgeIdeal_comm] at hf
      obtain ⟨q, hq, q', hq', rfl⟩ := Submodule.mem_sup.1 hf
      obtain ⟨q', rfl⟩ := Ideal.mem_span_singleton'.1 hq'
      rw [mul_add, mul_left_comm r]
      refine add_mem (Ω.edgeIdeal_le_levelIdeal _ (Ideal.mul_mem_left _ _ hq))
        (Ideal.mul_mem_left _ q' ?_)
      have h1 := Ideal.mul_mem_left _ r
        (Ω.edgeIdeal_le_levelIdeal (p + 1) (Weights.X_pow_sub_mem h p))
      rw [mul_sub, mul_left_comm r (C _), ← mul_comm (Ω.nbrSum o ^ p)] at h1
      have h2 := Ideal.mul_mem_left _ (C ((-(Ω.entry s o)⁻¹) ^ p)) (Weights.pow_mul_top_mem h p)
      rw [sub_eq_add_neg, ← neg_mem_iff] at h1
      have h3 := sub_mem h2 h1
      convert h3 using 1
      ring
  intro g
  have hg : Ω.IsInvLinear o (η.toAddMonoidHom.comp ((𝒞.cellDemazure w).comp g.toAddMonoidHom)) := by
    refine (Ω.isInvLinear_linearMap _ η).comp ?_
    rw [← hπw]
    exact (isInvLinear_cellDemazure w).comp (Ω.isInvLinear_linearMap _ g)
  have key : ∀ m, 𝒞.cellConst v (η (𝒞.cellDemazure w (g m))) = 0 ∧
      𝒞.cellLin v (η (𝒞.cellDemazure w (g m))) =
        Ω.entry s o * (b - a) * 𝒞.cellLin w (g m) := by
    intro m
    obtain ⟨f, hf⟩ := 𝒞.cellMk_surjective w (𝒞.cellDemazure w (g m))
    rw [← 𝒞.cellConst_cellDemazure w (g m), ← hf,
      show η (𝒞.cellMk w f) = 𝒞.cellMk v (r * f) from rfl, cellConst_mk, cellLin_mk, cellConst_mk,
      hπ, hr]
    simp only [constCoeff_mul, linCoeff_mul, map_add, constCoeff_C, linCoeff_C,
      Ω.constCoeff_nbrSum, Ω.constCoeff_root, Ω.linCoeff_root, Ω.linCoeff_nbrSum, if_neg h.ne]
    constructor <;> ring
  have h1 := (negligible_twist_iff ht).1 hn _ hg
  have h2 := cellLin_level (x := x) (y := y) (p := p) h hπ _ hg
  rw [h1, mul_zero] at h2
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    (key _).1, (key _).2, mul_zero, add_zero] at h2
  refine (mul_eq_zero.1 h2.symm).resolve_left (mul_ne_zero h.entry_ne ?_)
  rw [pairSeq_sub]
  exact mul_ne_zero h.one_add_edgeConst_ne_zero hbp

end Cells

end CellAction
