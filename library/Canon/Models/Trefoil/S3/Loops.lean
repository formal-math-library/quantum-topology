import Canon.Models.Trefoil.S3.Statement
import Canon.Models.Trefoil.S3.Monodromy

noncomputable section

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace TrefoilComplement.Loops

open TrefoilComplement Complex

/-- A point of `S³` is the point given by its two complex coordinates. -/
theorem pt_coord (x : 𝕊³) : TrefoilKnotTube.pt (coordA x) (coordB x) = x.1 := by
  ext i
  fin_cases i <;> simp [TrefoilKnotTube.pt, coordA, coordB]

/-- The scale `k` satisfies `2 k² = 1`. -/
theorem two_mul_k_sq : 2 * TrefoilKnotTube.k ^ 2 = 1 := by
  rw [TrefoilKnotTube.k, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- If `r ≥ 0` and `r³ = k (1 - r²)`, then `r = k`. -/
theorem eq_k_of_cube {r : ℝ} (hr : 0 ≤ r)
    (h : r ^ 3 = TrefoilKnotTube.k * (1 - r ^ 2)) : r = TrefoilKnotTube.k := by
  have hk := k_pos
  have h2 := two_mul_k_sq
  have hf : (r - TrefoilKnotTube.k) *
      (r ^ 2 + 2 * TrefoilKnotTube.k * r + 2 * TrefoilKnotTube.k ^ 2) = 0 := by
    linear_combination h - TrefoilKnotTube.k * h2
  have hpos : 0 < r ^ 2 + 2 * TrefoilKnotTube.k * r + 2 * TrefoilKnotTube.k ^ 2 := by
    positivity
  exact sub_eq_zero.1 ((mul_eq_zero.1 hf).resolve_right hpos.ne')

/-- Two complex numbers `a`, `b` with `‖a‖² + ‖b‖² = 1` and `a³ = k b²` are `k ζ²` and `k ζ³`
for a point `ζ` of the circle. -/
theorem exists_circle {a b : ℂ} (hn : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1)
    (h : a ^ 3 = TrefoilKnotTube.k * b ^ 2) :
    ∃ z : Circle, (TrefoilKnotTube.k : ℂ) * (z : ℂ) ^ 2 = a ∧
      (TrefoilKnotTube.k : ℂ) * (z : ℂ) ^ 3 = b := by
  have hk := k_pos
  have h2 := two_mul_k_sq
  have hnorm : ‖a‖ ^ 3 = TrefoilKnotTube.k * ‖b‖ ^ 2 := by
    have := congrArg norm h
    rwa [norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk] at this
  have ha : ‖a‖ = TrefoilKnotTube.k :=
    eq_k_of_cube (norm_nonneg _) (by rw [hnorm]; congr 1; linarith)
  have hb2 : ‖b‖ ^ 2 = TrefoilKnotTube.k ^ 2 := by nlinarith
  have hb : ‖b‖ = TrefoilKnotTube.k :=
    (pow_left_inj₀ (norm_nonneg _) hk.le two_ne_zero).1 hb2
  have hkc : (TrefoilKnotTube.k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at ha; exact hk.ne' ha.symm
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hb; exact hk.ne' hb.symm
  set u : ℂ := a / TrefoilKnotTube.k with hu
  set v : ℂ := b / TrefoilKnotTube.k with hv
  have hau : a = TrefoilKnotTube.k * u := by rw [hu]; field_simp
  have hbv : b = TrefoilKnotTube.k * v := by rw [hv]; field_simp
  have hu0 : u ≠ 0 := div_ne_zero ha0 hkc
  have hv0 : v ≠ 0 := div_ne_zero hb0 hkc
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_div, ha, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, div_self hk.ne']
  have hnv : ‖v‖ = 1 := by
    rw [hv, norm_div, hb, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, div_self hk.ne']
  have hk2 : (TrefoilKnotTube.k : ℂ) ^ 2 * 2 = 1 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h2
    push_cast at this
    linear_combination this
  have huv : u ^ 3 = v ^ 2 := by
    have h' : (TrefoilKnotTube.k : ℂ) ^ 3 * u ^ 3 = (TrefoilKnotTube.k : ℂ) ^ 3 * v ^ 2 := by
      rw [hau, hbv] at h
      linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 3 hkc) h'
  have hζ : ‖v / u‖ = 1 := by rw [norm_div, hnu, hnv, div_one]
  refine ⟨⟨v / u, mem_sphere_zero_iff_norm.2 hζ⟩, ?_, ?_⟩
  · show (TrefoilKnotTube.k : ℂ) * (v / u) ^ 2 = a
    rw [hau, div_pow, ← huv]
    field_simp
  · show (TrefoilKnotTube.k : ℂ) * (v / u) ^ 3 = b
    rw [hbv, div_pow, huv]
    field_simp

/-- The trefoil is the set of points of `S³` with `a³ = k b²`. -/
theorem range_trefoil : owed_range_trefoil := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact coord_trefoil z
  · intro h
    obtain ⟨z, hza, hzb⟩ := exists_circle (norm_coordA_sq_add x) h
    refine ⟨z, Subtype.ext ?_⟩
    show TrefoilKnotTube.pt _ _ = x.1
    rw [hza, hzb, pt_coord]

/-- A point off the trefoil has `a³ ≠ k b²`. -/
theorem coord_mem_D (x : ↥(Set.range TrefoilKnotTube.trefoil)ᶜ) :
    (coordA x.1, coordB x.1) ∈ D := fun h => x.2 ((Set.ext_iff.1 range_trefoil x.1).2 h)

/-- The map `x ↦ (a, b)` from the complement of the trefoil into `D`. -/
def iota : C(↥(Set.range TrefoilKnotTube.trefoil)ᶜ, ↥D) :=
  ⟨fun x => ⟨(coordA x.1, coordB x.1), coord_mem_D x⟩,
    ((continuous_coordA.comp continuous_subtype_val).prodMk
      (continuous_coordB.comp continuous_subtype_val)).subtype_mk _⟩

/-- A pair of coordinates with `a³ ≠ k b²` on `S³` is a point off the trefoil. -/
theorem pt_not_mem {q : ℂ × ℂ} (hn : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1) (hD : q ∈ D) :
    (⟨TrefoilKnotTube.pt q.1 q.2, TrefoilKnotTube.pt_mem_sphere hn⟩ : 𝕊³) ∉
      Set.range TrefoilKnotTube.trefoil := by
  rintro ⟨z, hz⟩
  apply hD
  have h := coord_trefoil z
  rwa [hz, coordA_mk, coordB_mk] at h

/-- The point of the complement of the trefoil with coordinates `q`. -/
def toCompl (q : ℂ × ℂ) (hn : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1) (hD : q ∈ D) :
    ↥(Set.range TrefoilKnotTube.trefoil)ᶜ :=
  ⟨⟨TrefoilKnotTube.pt q.1 q.2, TrefoilKnotTube.pt_mem_sphere hn⟩, pt_not_mem hn hD⟩

/-- Points of the complement with equal coordinates are equal. -/
theorem toCompl_congr {q q' : ℂ × ℂ} (h : q = q') (hn : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1)
    (hD : q ∈ D) (hn' : ‖q'.1‖ ^ 2 + ‖q'.2‖ ^ 2 = 1) (hD' : q' ∈ D) :
    toCompl q hn hD = toCompl q' hn' hD' := by
  subst h; rfl

/-- The map into `D` reads off the coordinates of a point given by its coordinates. -/
theorem iota_toCompl (q : ℂ × ℂ) (hn : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 = 1) (hD : q ∈ D) :
    (iota (toCompl q hn hD)).1 = q :=
  Prod.ext (coordA_mk _ _ _) (coordB_mk _ _ _)

/-- A continuous family of coordinates on `S³` and in `D` is a continuous map into the
complement of the trefoil. -/
def complMap (f : unitInterval → ℂ × ℂ) (hf : Continuous f)
    (hn : ∀ s, ‖(f s).1‖ ^ 2 + ‖(f s).2‖ ^ 2 = 1) (hD : ∀ s, f s ∈ D) :
    C(unitInterval, ↥(Set.range TrefoilKnotTube.trefoil)ᶜ) :=
  ⟨fun s => toCompl (f s) (hn s) (hD s),
    ((TrefoilKnotTube.continuous_pt.comp hf).subtype_mk _).subtype_mk _⟩

/-- The pair `(1, 0)` lies on `S³`. -/
theorem norm_x0 : ‖((1 : ℂ), (0 : ℂ)).1‖ ^ 2 + ‖((1 : ℂ), (0 : ℂ)).2‖ ^ 2 = 1 := by
  simp

/-- The pair `(0, i)` lies on `S³`. -/
theorem norm_y0 : ‖((0 : ℂ), I).1‖ ^ 2 + ‖((0 : ℂ), I).2‖ ^ 2 = 1 := by
  simp

/-- The base point `(1, 0)` of the complement. -/
def xk : ↥(Set.range TrefoilKnotTube.trefoil)ᶜ := toCompl (1, 0) norm_x0 x0_mem

/-- The point `(0, i)` of the complement. -/
def yk : ↥(Set.range TrefoilKnotTube.trefoil)ᶜ := toCompl (0, I) norm_y0 y0_mem

/-- The map into `D` sends `(1, 0)` to `x0`. -/
theorem iota_xk : iota xk = x0 :=
  Subtype.ext (iota_toCompl _ _ _)

/-- The map into `D` sends `(0, i)` to `y0`. -/
theorem iota_yk : iota yk = y0 :=
  Subtype.ext (iota_toCompl _ _ _)

/-- The first core circle `s ↦ (e^{2π i s}, 0)`. -/
def coreA (s : unitInterval) : ℂ × ℂ := (exp (((2 * Real.pi * s : ℝ) : ℂ) * I), 0)

/-- The second core circle `s ↦ (0, i e^{2π i s})`. -/
def coreB (s : unitInterval) : ℂ × ℂ := (0, I * exp (((2 * Real.pi * s : ℝ) : ℂ) * I))

/-- The arc `s ↦ (cos (π s / 2), i sin (π s / 2))`. -/
def arcFun (s : unitInterval) : ℂ × ℂ :=
  ((Real.cos (Real.pi / 2 * s) : ℂ), I * (Real.sin (Real.pi / 2 * s) : ℂ))

/-- The first core circle is continuous. -/
theorem continuous_coreA : Continuous coreA := by
  unfold coreA; fun_prop

/-- The second core circle is continuous. -/
theorem continuous_coreB : Continuous coreB := by
  unfold coreB; fun_prop

/-- The arc is continuous. -/
theorem continuous_arcFun : Continuous arcFun := by
  unfold arcFun; fun_prop

/-- The first core circle lies on `S³`. -/
theorem norm_coreA (s : unitInterval) : ‖(coreA s).1‖ ^ 2 + ‖(coreA s).2‖ ^ 2 = 1 := by
  simp only [coreA]
  rw [Complex.norm_exp_ofReal_mul_I]
  simp

/-- The second core circle lies on `S³`. -/
theorem norm_coreB (s : unitInterval) : ‖(coreB s).1‖ ^ 2 + ‖(coreB s).2‖ ^ 2 = 1 := by
  simp only [coreB]
  rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I]
  simp

/-- The arc lies on `S³`. -/
theorem norm_arcFun (s : unitInterval) : ‖(arcFun s).1‖ ^ 2 + ‖(arcFun s).2‖ ^ 2 = 1 := by
  simp only [arcFun, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  exact Real.cos_sq_add_sin_sq _

/-- The first core circle lies in `D`. -/
theorem coreA_mem (s : unitInterval) : coreA s ∈ D := by
  simp [coreA, D, Complex.exp_ne_zero]

/-- The second core circle lies in `D`. -/
theorem coreB_mem (s : unitInterval) : coreB s ∈ D := by
  have scale_ne : (TrefoilKnotTube.k : ℂ) ≠ 0 :=
    fun h => k_pos.ne' (Complex.ofReal_eq_zero.1 h)
  simp [coreB, D, scale_ne, Complex.exp_ne_zero]

/-- The arc lies in `D`. -/
theorem arcFun_mem (s : unitInterval) : arcFun s ∈ D :=
  arc_mem_D _ ⟨by have := s.2.1; positivity, by
    have := s.2.2; have := Real.pi_pos; nlinarith⟩

/-- The loop in the complement along the first core circle, at `(1, 0)`. -/
def pathX : Path xk xk where
  toContinuousMap := complMap coreA continuous_coreA norm_coreA coreA_mem
  source' := toCompl_congr (by simp [coreA]) (norm_coreA 0) (coreA_mem 0) norm_x0 x0_mem
  target' := toCompl_congr (by simp [coreA]) (norm_coreA 1) (coreA_mem 1) norm_x0 x0_mem

/-- The loop in the complement along the second core circle, at `(0, i)`. -/
def pathY : Path yk yk where
  toContinuousMap := complMap coreB continuous_coreB norm_coreB coreB_mem
  source' := toCompl_congr (by simp [coreB]) (norm_coreB 0) (coreB_mem 0) norm_y0 y0_mem
  target' := toCompl_congr (by simp [coreB]) (norm_coreB 1) (coreB_mem 1) norm_y0 y0_mem

/-- The arc in the complement from `(1, 0)` to `(0, i)`. -/
def arc : Path xk yk where
  toContinuousMap := complMap arcFun continuous_arcFun norm_arcFun arcFun_mem
  source' := toCompl_congr (by simp [arcFun]) (norm_arcFun 0) (arcFun_mem 0) norm_x0 x0_mem
  target' := toCompl_congr (by simp [arcFun]) (norm_arcFun 1) (arcFun_mem 1) norm_y0 y0_mem

/-- The first core loop, in `D`. -/
def loopX : Path (iota xk) (iota xk) := pathX.map iota.continuous

/-- The second core loop, in `D`. -/
def loopY : Path (iota yk) (iota yk) := pathY.map iota.continuous

/-- The arc, in `D`. -/
def arcD : Path (iota xk) (iota yk) := arc.map iota.continuous

/-- The first core loop in `D` runs along the first core circle. -/
theorem loopX_val (s : unitInterval) : (loopX s).1 = coreA s :=
  iota_toCompl (coreA s) (norm_coreA s) (coreA_mem s)

/-- The second core loop in `D` runs along the second core circle. -/
theorem loopY_val (s : unitInterval) : (loopY s).1 = coreB s :=
  iota_toCompl (coreB s) (norm_coreB s) (coreB_mem s)

/-- The root `0` over the base point `(1, 0)`. -/
theorem e0_mem : (iota xk, (0 : ℂ)) ∈ E := by
  show cubic (iota xk).1.1 (iota xk).1.2 0 = 0
  rw [iota_xk]
  simp [x0, cubic]

/-- The point of the root set over `(1, 0)` with root `0`. -/
def e0 : ↥E := ⟨(iota xk, 0), e0_mem⟩

/-- A path of `D` with a continuous choice of roots along it is a map into the root set. -/
def liftMap {x y : ↥D} (γ : Path x y) (g : unitInterval → ℂ) (hg : Continuous g)
    (h : ∀ s, cubic (γ s).1.1 (γ s).1.2 (g s) = 0) : C(unitInterval, ↥E) :=
  ⟨fun s => ⟨(γ s, g s), h s⟩, (γ.continuous.prodMk hg).subtype_mk _⟩

/-- Along the first core circle, a root `τ` with `τ² = 3` moves as `τ e^{iθ/2}`. -/
theorem cubic_coreA_of_sq {τ : ℂ} (θ : ℝ) (hτ : τ ^ 2 = 3) :
    cubic (exp (θ * I)) 0 (τ * exp (θ * I / 2)) = 0 := by
  have half_mul_half : exp (θ * I / 2) * exp (θ * I / 2) = exp (θ * I) := by
    rw [← Complex.exp_add, add_halves]
  unfold cubic
  rw [← half_mul_half]
  linear_combination (τ * exp (θ * I / 2) ^ 3) * hτ

/-- The value of `e^{iθ/2}` at `θ = 2π`. -/
theorem exp_half_one :
    exp (((2 * Real.pi * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * I / 2) = -1 := by
  push_cast
  rw [show (2 * (Real.pi : ℂ) * 1 * I / 2) = Real.pi * I by ring]
  exact Complex.exp_pi_mul_I

/-- The value of `e^{iθ/3}` at `θ = 2π` is not `1`. -/
theorem exp_third_one_ne :
    exp (((2 * Real.pi * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * I / 3) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have h0 : ((1 : ℂ) - 3 * n) * (2 * Real.pi * I) = 0 := by
    push_cast at hn
    linear_combination 3 * hn
  have h1 : (1 : ℂ) - 3 * n = 0 :=
    (mul_eq_zero.1 h0).resolve_right Complex.two_pi_I_ne_zero
  have h2 : (3 * n : ℤ) = 1 := by
    have : ((3 * n : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; linear_combination -h1
    exact_mod_cast this
  omega

/-- The first core loop has a closed lift from `e0`: the root `0`. -/
theorem hX0 : ∃ Γ : C(unitInterval, ↥E), Γ 0 = e0 ∧ Γ 1 = e0 ∧
    ∀ s, rootCover (Γ s) = pathX.map iota.continuous s := by
  refine ⟨liftMap loopX (fun _ => 0) continuous_const (fun s => ?_),
    Subtype.ext (Prod.ext loopX.source rfl), Subtype.ext (Prod.ext loopX.target rfl),
    fun _ => rfl⟩
  rw [loopX_val s]
  simp [coreA, cubic]

/-- The first core loop moves every other root over `(1, 0)`: it carries `τ` to `-τ`. -/
theorem hX : ∀ e : ↥E, rootCover e = iota xk → e ≠ e0 →
    ∃ Γ : C(unitInterval, ↥E), Γ 0 = e ∧ Γ 1 ≠ e ∧
      ∀ s, rootCover (Γ s) = pathX.map iota.continuous s := by
  rintro ⟨⟨d, τ⟩, hτ⟩ he hne
  change d = iota xk at he
  subst he
  have hc : cubic (iota xk).1.1 (iota xk).1.2 τ = 0 := hτ
  rw [iota_xk] at hc
  change cubic 1 0 τ = 0 at hc
  have hτ0 : τ ≠ 0 := by
    intro h0; apply hne; subst h0; rfl
  have h3 : τ ^ 2 = 3 := by
    have : τ * (τ ^ 2 - 3) = 0 := by unfold cubic at hc; linear_combination hc
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hτ0)
  refine ⟨liftMap loopX (fun s => τ * exp (((2 * Real.pi * s : ℝ) : ℂ) * I / 2))
    (by fun_prop) (fun s => ?_), Subtype.ext (Prod.ext loopX.source ?_), ?_,
    fun _ => rfl⟩
  · rw [loopX_val s]
    exact cubic_coreA_of_sq _ h3
  · show τ * exp (((2 * Real.pi * ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * I / 2) = τ
    simp
  · intro h
    have h2 : τ * exp (((2 * Real.pi * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * I / 2) = τ :=
      congrArg (fun z : ↥E => z.1.2) h
    rw [exp_half_one] at h2
    exact hτ0 (by linear_combination -h2 / 2)

/-- The second core loop moves every root over `(0, i)`: it carries `ν` to `ν e^{2πi/3}`. -/
theorem hY : ∀ f : ↥E, rootCover f = iota yk →
    ∃ Γ : C(unitInterval, ↥E), Γ 0 = f ∧ Γ 1 ≠ f ∧
      ∀ s, rootCover (Γ s) = pathY.map iota.continuous s := by
  rintro ⟨⟨d, ν⟩, hν⟩ he
  change d = iota yk at he
  subst he
  have hc : cubic (iota yk).1.1 (iota yk).1.2 ν = 0 := hν
  rw [iota_yk] at hc
  change cubic 0 I ν = 0 at hc
  have h3 : ν ^ 3 = -2 * mu * I := by unfold cubic at hc; linear_combination hc
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [h0] at h3
    have hm : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 mu_pos.ne'
    have : -2 * (mu : ℂ) * I ≠ 0 := by simp [hm]
    exact this (by rw [← h3]; ring)
  refine ⟨liftMap loopY (fun s => ν * exp (((2 * Real.pi * s : ℝ) : ℂ) * I / 3))
    (by fun_prop) (fun s => ?_), Subtype.ext (Prod.ext loopY.source ?_), ?_,
    fun _ => rfl⟩
  · rw [loopY_val s]
    exact cubic_coreB _ h3
  · show ν * exp (((2 * Real.pi * ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * I / 3) = ν
    simp
  · intro h
    have h2 : ν * exp (((2 * Real.pi * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) * I / 3) = ν :=
      congrArg (fun z : ↥E => z.1.2) h
    apply exp_third_one_ne
    exact mul_left_cancel₀ hν0 (by rw [h2, mul_one])

/-- (N): if the roots of the cubic cover `D`, two loops in the complement of the trefoil do not
commute up to homotopy: the first core loop and the conjugate of the second by the arc. -/
theorem not_loopsCommute_of_covering : owed_not_loopsCommute_of_covering := by
  intro hC _ h
  have hh := (h xk pathX ((arc.trans pathY).trans arc.symm)).map iota
  simp only [Path.map_trans] at hh
  exact Monodromy.not_homotopic_of_monodromy hC loopX loopY arcD e0 rfl hX0 hX hY hh

end TrefoilComplement.Loops
