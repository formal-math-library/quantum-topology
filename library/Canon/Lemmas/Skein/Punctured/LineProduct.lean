/-
The product of the classes of two straight lines of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.StackCores
import Canon.Lemmas.Skein.Punctured.LineCrossings
import Canon.Lemmas.Skein.Punctured.Span
import Canon.Lemmas.Skein.Fibred.Resolve

/-!
# The product of the classes of two straight lines

The product of the classes of the curves of slopes `u` and `v` of the once-punctured torus is
the class of a link with two cores over the two straight lines, whose shadows are regular when
`det (u, v) ≠ 0`.  For the slopes `(1, 0)` and `(0, 1)` the two lines cross once: the two
smoothings of the crossing are links without crossings, so the product is the sum of two
multiples of monomials in the class of the loop round the puncture and the classes of curves.

## Main results

* `Skein.Punctured.isRegularOver_stackCore_line`: the shadows of the cores of the product of two
  straight lines of different slopes are regular.
* `Skein.Punctured.exists_isStd_mk_of_ncard_crossingSet_lt_one`: the class of a framed link
  whose cores have regular shadows without crossings is a multiple of a monomial.
* `Skein.Punctured.exists_isStd_slopeClass_mul_slopeClass`: the product of the classes of the
  curves of slopes `(1, 0)` and `(0, 1)` is a sum of two multiples of monomials.
* `Skein.Punctured.exists_link_diagonals`: the product of the classes of the curves of slopes
  `(1, -1)` and `(1, 1)` is the class of a framed link with two cores over the diagonals
  `s ↦ (s, 1 / 2 - s)` and `s ↦ (s, 1 / 2 + s)`, with regular shadows.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Punctured

/-- The velocity of a straight line is its direction. -/
theorem deriv_line (b d : ℝ × ℝ) (s : ℝ) : deriv (fun s : ℝ => b + s • d) s = d := by
  have h : HasDerivAt (fun s : ℝ => b + s • d) ((1 : ℝ) • d) s :=
    ((hasDerivAt_id s).smul_const _).const_add _
  rw [h.deriv, one_smul]

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)

/-- The shadows of the cores of the product of two straight lines of different slopes are
regular. -/
theorem isRegularOver_stackCore_line {u v : ℤ × ℤ} (hu : IsCoprime u.1 u.2)
    (hv : IsCoprime v.1 v.2) (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0) {b b' : ℝ × ℝ}
    (hb : ∀ s : ℝ, b + s • ((u.1 : ℝ), (u.2 : ℝ)) ∉ lattice)
    (hb' : ∀ s : ℝ, b' + s • ((v.1 : ℝ), (v.2 : ℝ)) ∉ lattice) :
    Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (stackCore (fun s : ℝ => b + s • ((u.1 : ℝ), (u.2 : ℝ)))
        fun s : ℝ => b' + s • ((v.1 : ℝ), (v.2 : ℝ))) univ :=
  isRegularOver_stackCore o' (isPLoop_line hu hb) (isPLoop_line hv hb') fun s s' _ => by
    rw [deriv_line, deriv_line]
    show (u.1 : ℝ) * v.2 - u.2 * v.1 ≠ 0
    exact_mod_cast hdet

variable (R : Type*) [CommRing R] (A : Rˣ)

variable {o' R A}

/-- A multiple of a monomial of degree at most `n` is one of degree at most `n'` for `n ≤ n'`. -/
theorem IsStd.mono {n n' : ℕ} {y : SkeinAlgebra o' R A} (h : IsStd o' R A n y) (hn : n ≤ n') :
    IsStd o' R A n' y := by
  obtain ⟨r, m, c, u, hmc, hu, hy⟩ := h
  exact ⟨r, m, c, u, hmc.trans hn, hu, hy⟩

/-- A multiple of a multiple of a monomial is a multiple of the monomial. -/
theorem IsStd.smul {n : ℕ} {y : SkeinAlgebra o' R A} (h : IsStd o' R A n y) (a : R) :
    IsStd o' R A n (a • y) := by
  obtain ⟨r, m, c, u, hmc, hu, hy⟩ := h
  exact ⟨a * r, m, c, u, hmc, hu, by rw [hy, smul_smul]⟩

variable (o' R A)

/-- The class of a framed link swept out by bands whose cores have regular shadows without
crossings is a multiple of a monomial. -/
theorem exists_isStd_mk_of_ncard_crossingSet_lt_one {n : ℕ}
    {b : Fin n → ℝ × ℝ → Surface.puncturedTorus × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hL : (L : Set (Surface.puncturedTorus × ℝ)) = bandSet b)
    (hreg : Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (fun i s => b i (s, 0)) univ)
    (h0 : (Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      fun i s => b i (s, 0)).ncard < 1) :
    ∃ m : ℕ, IsStd o' R A m (SkeinModule.mk (thickenedOrientation o') R A L) := by
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  have hfin := Fibred.IsRegularOver.finite_crossingSet (Fibred.isFibred_fst hE2 o')
    (Fibred.isCoreSystem_of_isBandFamily hb) hreg
  have hempty := (Set.ncard_eq_zero hfin).1 (Nat.lt_one_iff.1 h0)
  obtain ⟨m, γ, hγ, r, hr⟩ := exists_smul_pClass_of_isSimpleOver o' R A
    (L := L) ⟨n, b, hb, hL, hreg, hempty⟩
  exact ⟨m, hr ▸ (isStd_pClass o' R A hγ).smul r⟩

/-- **The product of the classes of the curves of slopes `(1, 0)` and `(0, 1)`** is the sum of
two multiples of monomials: the two curves cross once, and the two smoothings of the crossing
are links without crossings. -/
theorem exists_isStd_slopeClass_mul_slopeClass :
    ∃ (n : ℕ) (y₀ y₁ : SkeinAlgebra o' R A), IsStd o' R A n y₀ ∧ IsStd o' R A n y₁ ∧
      slopeClass o' R A (1, 0) * slopeClass o' R A (0, 1) = y₀ + y₁ := by
  have h₁ : IsPLoop (slopeLoop (1, 0)) (1, 0) := isPLoop_slopeLoop isCoprime_one_left
  have h₂ : IsPLoop (slopeLoop (0, 1)) (0, 1) := isPLoop_slopeLoop isCoprime_one_right
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  have hp := Fibred.isFibred_fst hE2 o'
  have hc := isCoreSystem_stackCore h₁ h₂
  have hreg : Fibred.IsRegularOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus)
      (stackCore (slopeLoop (1, 0)) (slopeLoop (0, 1))) univ :=
    isRegularOver_stackCore_line o' isCoprime_one_left isCoprime_one_right (by norm_num)
      h₁.2.2.2.1 h₂.2.2.2.1
  have hcross := crossingSet_fst_slopeLoop_base
    (C := stackCore (slopeLoop (1, 0)) (slopeLoop (0, 1))) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨L, hL, hmk⟩ := exists_framedLink_stackBand o' R A h₁ h₂
  obtain ⟨e, φ, i₁, i₂, t₁, c₁, t₂, c₂, hst⟩ := Fibred.exists_isStandardCores hp hc hreg
    (hcross ▸ Set.singleton_nonempty _)
  obtain ⟨n₀, b₀, n₁, b₁, L₀, L₁, hb₀, hb₁, hL₀, hL₁, -, -, hreg₀, hreg₁, hlt₀, hlt₁, hrel⟩ :=
    hst.exists_smoothings hp R A hc hreg (isBandFamily_stackBand h₁ h₂)
      (stackBand_apply_zero _ _) hL
  rw [hcross, Set.ncard_singleton] at hlt₀ hlt₁
  obtain ⟨m₀, hm₀⟩ := exists_isStd_mk_of_ncard_crossingSet_lt_one o' R A hb₀ hL₀ hreg₀ hlt₀
  obtain ⟨m₁, hm₁⟩ := exists_isStd_mk_of_ncard_crossingSet_lt_one o' R A hb₁ hL₁ hreg₁ hlt₁
  refine ⟨max m₀ m₁, _, _, (hm₀.mono (le_max_left _ _)).smul (A : R),
    (hm₁.mono (le_max_right _ _)).smul ((A⁻¹ : Rˣ) : R), ?_⟩
  rw [slopeClass, slopeClass, ← hmk, hrel]

/-- **The product of the classes of the two diagonals** is the class of a framed link with two
cores over the straight lines `s ↦ (s, 1 / 2 - s)` and `s ↦ (s, 1 / 2 + s)`, whose shadows are
regular. -/
theorem exists_link_diagonals :
    ∃ (c : Fin 2 → ℝ → Surface.puncturedTorus × ℝ)
      (b : Fin 2 → ℝ × ℝ → Surface.puncturedTorus × ℝ)
      (L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)),
      Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) c ∧
      Fibred.IsRegularOver (thickenedOrientation o')
        (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) c univ ∧
      IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b ∧ (∀ i s, b i (s, 0) = c i s) ∧
      (L : Set (Surface.puncturedTorus × ℝ)) = bandSet b ∧
      (∀ s : ℝ, (c 0 s).1 = proj (s, 1 / 2 - s)) ∧ (∀ s : ℝ, (c 1 s).1 = proj (s, 1 / 2 + s)) ∧
      SkeinModule.mk (thickenedOrientation o') R A L =
        slopeClass o' R A (1, -1) * slopeClass o' R A (1, 1) := by
  have hu : IsCoprime ((1, -1) : ℤ × ℤ).1 ((1, -1) : ℤ × ℤ).2 := isCoprime_one_left
  have hv : IsCoprime ((1, 1) : ℤ × ℤ).1 ((1, 1) : ℤ × ℤ).2 := isCoprime_one_left
  have hb : ∀ s : ℝ, ((0, 1 / 2) : ℝ × ℝ) + s • (((1 : ℤ) : ℝ), ((-1 : ℤ) : ℝ)) ∉ lattice :=
    line_notMem_lattice (1, -1) fun k => by
      have h : (((1 : ℤ) : ℝ)) * (1 / 2) - ((-1 : ℤ) : ℝ) * 0 = 1 / 2 := by norm_num
      exact h ▸ ne_intCast_of_pos_of_lt_one (by norm_num) (by norm_num) k
  have hb' : ∀ s : ℝ, ((0, 1 / 2) : ℝ × ℝ) + s • (((1 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) ∉ lattice :=
    line_notMem_lattice (1, 1) fun k => by
      have h : (((1 : ℤ) : ℝ)) * (1 / 2) - ((1 : ℤ) : ℝ) * 0 = 1 / 2 := by norm_num
      exact h ▸ ne_intCast_of_pos_of_lt_one (by norm_num) (by norm_num) k
  have h₁ := isPLoop_line hu hb
  have h₂ := isPLoop_line hv hb'
  obtain ⟨L, hL, hmk⟩ := exists_framedLink_stackBand o' R A h₁ h₂
  refine ⟨_, _, L, isCoreSystem_stackCore h₁ h₂,
    isRegularOver_stackCore_line o' hu hv (by norm_num) hb hb', isBandFamily_stackBand h₁ h₂,
    stackBand_apply_zero _ _, hL, fun s => ?_, fun s => ?_, ?_⟩
  · show proj (((0, 1 / 2) : ℝ × ℝ) + s • (((1 : ℤ) : ℝ), ((-1 : ℤ) : ℝ))) = _
    congr 1
    ext
    · simp
    · simp
      ring
  · show proj (((0, 1 / 2) : ℝ × ℝ) + s • (((1 : ℤ) : ℝ), ((1 : ℤ) : ℝ))) = _
    congr 1
    ext <;> simp
  · rw [hmk, pClass_line o' R A hu hb, pClass_line o' R A hv hb']

/-- **Two crossings.**  The shadows of two curves over the diagonals `s ↦ (s, 1 / 2 - s)` and
`s ↦ (s, 1 / 2 + s)` cross in two points, the points under `(1 / 2, 0)` and `(0, 1 / 2)`. -/
theorem crossingSet_fst_diagonals {C : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    (hC₀ : ∀ s : ℝ, (C 0 s).1 = proj (s, 1 / 2 - s))
    (hC₁ : ∀ s : ℝ, (C 1 s).1 = proj (s, 1 / 2 + s)) :
    Fibred.crossingSet (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) C =
      {proj (1 / 2, 0), proj (0, 1 / 2)} := by
  -- the same curves, with the parameters of the straight lines of slopes `(1, -1)` and `(1, 1)`
  have h := crossingSet_fst_slopeLoop_diag
    (C := fun i s => C i (s + (![1 / 4, -(1 / 4)] : Fin 2 → ℝ) i))
    (fun s => by
      show (C 0 (s + 1 / 4)).1 = _
      rw [hC₀, slopeLoop_one_neg_one]
      congr 1
      ext
      · simp
        ring
      · simp
        ring)
    (fun s => by
      show (C 1 (s + -(1 / 4))).1 = _
      rw [hC₁, slopeLoop_one_one]
      congr 1
      ext
      · simp
        ring
      · simp
        ring)
  rw [← h]
  ext y
  constructor
  · rintro ⟨i, j, s, s', hi, hj, hne⟩
    refine ⟨i, j, s - (![1 / 4, -(1 / 4)] : Fin 2 → ℝ) i,
      s' - (![1 / 4, -(1 / 4)] : Fin 2 → ℝ) j, ?_, ?_, ?_⟩
    · simpa using hi
    · simpa using hj
    · rintro ⟨rfl, k, hk⟩
      exact hne ⟨rfl, k, by linarith⟩
  · rintro ⟨i, j, s, s', hi, hj, hne⟩
    refine ⟨i, j, s + (![1 / 4, -(1 / 4)] : Fin 2 → ℝ) i,
      s' + (![1 / 4, -(1 / 4)] : Fin 2 → ℝ) j, hi, hj, ?_⟩
    rintro ⟨rfl, k, hk⟩
    exact hne ⟨rfl, k, by linarith⟩

end Skein.Punctured
