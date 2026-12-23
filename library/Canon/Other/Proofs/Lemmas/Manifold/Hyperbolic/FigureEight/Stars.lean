import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Covolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.EdgeCycles
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp

/-!
# The tessellation by the figure-eight tetrahedra

The translates of the two closed tetrahedra by the figure-eight group are closed, connected and
locally finite. The translates at a point all lie in one cycle round an edge, and neighbours
through faces join any two of them.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.isOpen_tileStar`
* `Canon.UpperHalfSpace3.FigureEight.exists_cycle_at`
* `Canon.UpperHalfSpace3.FigureEight.locallyFinite_tile`
-/

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-! ### The group -/

/-- Riley's group maps onto the figure-eight group. -/
def toGroup : riley →* figureEightGroup :=
  (toIsometry.comp riley.subtype).codRestrict figureEightGroup fun g =>
    map_riley ▸ Subgroup.mem_map_of_mem _ g.2

/-- The map onto the figure-eight group is surjective. -/
theorem toGroup_surjective : Function.Surjective toGroup := fun γ => by
  obtain ⟨g, hg, hgγ⟩ := exists_riley_of_mem γ.2
  exact ⟨⟨g, hg⟩, Subtype.ext hgγ⟩

/-- The action through the map onto the figure-eight group. -/
theorem toGroup_smul (g : riley) (p : UpperHalfSpace3) : toGroup g • p = toSL g.1 • p := rfl

/-- Only a sign is lost in the figure-eight group. -/
theorem eq_or_eq_neg_of_toGroup_eq {g g' : riley} (h : toGroup g = toGroup g') :
    g'.1 = g.1 ∨ g'.1 = -g.1 := by
  rcases eq_one_or_neg_one_of_smul_eq (mul_mem (inv_mem g.2) g'.2) (p := default) (by
    rw [map_mul, mul_smul, map_inv, inv_smul_eq_iff, ← toGroup_smul, ← toGroup_smul, h]) with
    e | e
  · exact Or.inl (inv_mul_eq_one.1 e).symm
  · exact Or.inr (by rw [inv_mul_eq_iff_eq_mul.1 e, mul_neg, mul_one])

/-- Opposite matrices act alike. -/
theorem toIsometry_neg (g : SL(2, EisensteinInt)) : toIsometry (-g) = toIsometry g := by
  rw [← neg_one_mul g, map_mul, toIsometry_neg_one, one_mul]

/-- The face pairings in Riley's group. -/
def rileyPairing (f : Fin 4) : riley := ⟨pairingMatrix f, pairingMatrix_mem f⟩

/-- The face pairings in the figure-eight group. -/
def groupPairing (f : Fin 4) : figureEightGroup := toGroup (rileyPairing f)

/-- The elements of the cycles in Riley's group have the expected matrices. -/
theorem coe_cycleElt (c : Fin 2) (n : Fin 6) :
    (cycleElt rileyPairing c n).1 = cycleElt pairingMatrix c n :=
  map_cycleElt riley.subtype rileyPairing c n

/-- The elements of the cycles in the figure-eight group come from Riley's group. -/
theorem toGroup_cycleElt (c : Fin 2) (n : Fin 6) :
    toGroup (cycleElt rileyPairing c n) = cycleElt groupPairing c n :=
  map_cycleElt toGroup rileyPairing c n

/-- The products round the cycles are one in the figure-eight group. -/
theorem cycleRelator_groupPairing (c : Fin 2) : cycleRelator groupPairing c = 1 := by
  have h : cycleRelator rileyPairing c = 1 := Subtype.ext (by
    rw [cycleRelator, Subgroup.coe_mul, coe_cycleElt]
    exact cycleRelator_pairingMatrix c)
  rw [cycleRelator, ← toGroup_cycleElt, groupPairing, ← map_mul]
  exact (congrArg toGroup h).trans (map_one _)

/-! ### The closed tiles -/

/-- A tile: an element of the figure-eight group and one of the two tetrahedra. -/
abbrev Tile : Type := figureEightGroup × Fin 2

/-- The closed translate of a tetrahedron. -/
def tile (t : Tile) : Set UpperHalfSpace3 :=
  (fun u => t.1 • develop t.2 u) '' {u | IsWeight u}

/-- The tiles cover. -/
theorem exists_mem_tile (x : UpperHalfSpace3) : ∃ t, x ∈ tile t := by
  obtain ⟨g, hg, i, u, hu, rfl⟩ := exists_mem_develop x
  exact ⟨(toGroup ⟨g, hg⟩, i), u, hu, rfl⟩

/-- The coordinates of a point with respect to the cusp forms of a tetrahedron. -/
def coord (i : Fin 2) (p : UpperHalfSpace3) : Fin 4 → ℝ :=
  let A := Complex.normSq p.base + p.height ^ 2
  let s := 2 * p.base.im / √3
  let m := p.base.re + s / 2
  ![![A - m, 1 - m, m - s, s], ![A - s, 1 - s, m, s - m]] i

/-- The coordinates give back the Hermitian matrix up to the height. -/
theorem tileForm_coord (i : Fin 2) (p : UpperHalfSpace3) :
    tileForm i (coord i p) = p.height • p.toHermitian := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have ht : (p.height : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  have hM : p.height • p.toHermitian = !![((Complex.normSq p.base + p.height ^ 2 : ℝ) : ℂ), p.base;
      starRingEnd ℂ p.base, 1] := by
    rw [show p.height • p.toHermitian = (p.height : ℂ) • p.toHermitian from by ext a b; simp,
      toHermitian, smul_smul, mul_inv_cancel₀ ht, one_smul, Complex.mul_conj]
    push_cast
    rfl
  rw [hM]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [coord, tileForm, Matrix.sum_apply, Fin.sum_univ_four, nullForm_apply, vertex,
      toComplex_re, toComplex_im] <;> field_simp <;> grind

/-- A closed tetrahedron consists of the points with non-negative coordinates. -/
theorem mem_develop_iff (i : Fin 2) (p : UpperHalfSpace3) :
    p ∈ develop i '' {u | IsWeight u} ↔ ∀ k, 0 ≤ coord i p k := by
  constructor
  · rintro ⟨u, hu, rfl⟩ k
    have hs := Real.sqrt_pos.2 hu.pos.1
    have h : tileForm i (coord i (develop i u)) =
        tileForm i (((develop i u).height * (√(pairSum u))⁻¹) • u) := by
      rw [tileForm_coord, toHermitian_develop i hu, smul_smul, tileForm, tileForm, Finset.smul_sum]
      simp [smul_smul]
    rw [tileForm_injective i h]
    exact mul_nonneg (by have := (develop i u).height_pos; positivity) (hu.nonneg k)
  · intro h
    obtain ⟨hu, hp⟩ := exists_develop_eq p i h (tileForm_coord i p)
      (by
        have h0 := h 0
        fin_cases i <;> simp [coord, Fin.sum_univ_four] at h0 ⊢ <;> linarith) p.height_pos
    exact ⟨_, hu, hp⟩

/-- A tile is the set of points whose translate back has non-negative coordinates. -/
theorem mem_tile_iff (t : Tile) (p : UpperHalfSpace3) :
    p ∈ tile t ↔ ∀ k, 0 ≤ coord t.2 (t.1⁻¹ • p) k := by
  rw [← mem_develop_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (inv_smul_smul _ _).symm⟩
  · rintro ⟨u, hu, he⟩
    exact ⟨u, hu, by simp [he]⟩

/-- The coordinates are continuous. -/
theorem continuous_coord (i : Fin 2) (k : Fin 4) : Continuous fun p => coord i p k := by
  have hb := continuous_base
  have hh := continuous_height
  have hn : Continuous fun p : UpperHalfSpace3 => Complex.normSq p.base :=
    Complex.continuous_normSq.comp hb
  have hre := Complex.continuous_re.comp hb
  have him := Complex.continuous_im.comp hb
  fin_cases i <;> fin_cases k <;> simp [coord] <;> fun_prop

/-- The tiles are closed. -/
theorem isClosed_tile (t : Tile) : IsClosed (tile t) := by
  rw [show tile t = ⋂ k, {p | 0 ≤ coord t.2 (t.1⁻¹ • p) k} from Set.ext fun p => by
    simp [mem_tile_iff]]
  exact isClosed_iInter fun k =>
    isClosed_le continuous_const ((continuous_coord t.2 k).comp
      (t.1 : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3).symm.continuous)

/-- The weights form a convex set. -/
theorem convex_isWeight : Convex ℝ {u : Fin 4 → ℝ | IsWeight u} := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.nonneg k)) (mul_nonneg hb (hv.nonneg k)), ?_,
    fun k hk => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hu.sum_eq_one, hv.sum_eq_one, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
    have h1 : u k < 1 := lt_of_le_of_ne (hu.sum_eq_one ▸ Finset.single_le_sum
      (fun l _ => hu.nonneg l) (Finset.mem_univ k)) (hu.ne_one k)
    have h2 : v k < 1 := lt_of_le_of_ne (hv.sum_eq_one ▸ Finset.single_le_sum
      (fun l _ => hv.nonneg l) (Finset.mem_univ k)) (hv.ne_one k)
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp at hab hk
      subst hab
      simp at hk
      exact h2.ne hk
    · nlinarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]

/-- Developing is continuous on the weights. -/
theorem continuousOn_develop (i : Fin 2) : ContinuousOn (develop i) {u | IsWeight u} := by
  have hc : ∀ u ∈ {u : Fin 4 → ℝ | IsWeight u}, u 1 + u 2 + u 3 ≠ 0 := fun u hu =>
    (IsWeight.pos hu).2.ne'
  have hs : Continuous fun u : Fin 4 → ℝ => u 1 + u 2 + u 3 := by fun_prop
  have hp : Continuous fun u : Fin 4 → ℝ => √(pairSum u) := by unfold pairSum; fun_prop
  have hnum : Continuous fun u : Fin 4 → ℝ =>
      ∑ k, (u k : ℂ) * toComplex (vertex i k 0) * toComplex (vertex i k 1) := by fun_prop
  have hb : ContinuousOn (fun u => (develop i u).base) {u | IsWeight u} :=
    (hnum.continuousOn.div (Complex.continuous_ofReal.comp hs).continuousOn fun u hu => by
      simpa using (Complex.ofReal_ne_zero.2 (hc u hu))).congr fun u hu => by
        rw [develop, dif_pos (IsWeight.pos hu)]
        rfl
  have hh : ContinuousOn (fun u => (develop i u).height) {u | IsWeight u} :=
    (hp.continuousOn.div hs.continuousOn hc).congr fun u hu => by
      rw [develop, dif_pos (IsWeight.pos hu)]
      rfl
  rw [isInducing_toEuclidean.continuousOn_iff]
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun a => ?_)
  fin_cases a <;> simp
  exacts [Complex.continuous_re.comp_continuousOn hb,
    Complex.continuous_im.comp_continuousOn hb, hh]

/-- The tiles are not empty. -/
theorem isNonempty_tile (t : Tile) : (tile t).Nonempty :=
  ⟨_, fun _ => 1 / 4, ⟨fun _ => by norm_num, by norm_num, fun _ => by norm_num⟩, rfl⟩

/-- The tiles are connected. -/
theorem isPreconnected_tile (t : Tile) : IsPreconnected (tile t) :=
  convex_isWeight.isPreconnected.image _
    ((t.1 : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3).continuous.comp_continuousOn
      (continuousOn_develop t.2))

/-! ### Local finiteness -/

/-- How far inside the horoball of a cusp vector a point is, inverted. -/
def cuspDistance (p : UpperHalfSpace3) (v : Fin 2 → EisensteinInt) : ℝ :=
  (p.toHermitian + nullForm v).det.re - 1

/-- The group moves the cusp distances with the vectors. -/
theorem cuspDistance_smul (g : SL(2, EisensteinInt)) (p : UpperHalfSpace3)
    (v : Fin 2 → EisensteinInt) :
    cuspDistance (toSL g • p) ((g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ v) =
      cuspDistance p v := by
  rw [cuspDistance, cuspDistance, toHermitian_smul, nullForm_mulVec, ← Matrix.add_mul,
    ← Matrix.mul_add]
  simp [Matrix.det_mul]

/-- The cusp distance in coordinates. -/
theorem cuspDistance_eq (p : UpperHalfSpace3) (v : Fin 2 → EisensteinInt) :
    cuspDistance p v = Complex.normSq (toComplex (v 0) - p.base * toComplex (v 1)) / p.height +
      p.height * Complex.normSq (toComplex (v 1)) := by
  have := p.height_pos.ne'
  simp [cuspDistance, Matrix.det_fin_two, toHermitian, nullForm_apply,
    Complex.normSq_apply, pow_two]
  field_simp
  ring

/-- The cusp distances of a point given by weights to the cusps of its tetrahedron. -/
theorem cuspDistance_develop (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u) (k : Fin 4) :
    cuspDistance (develop i u) (vertex i k) = (1 - u k) / √(pairSum u) := by
  have hS := hu.pos.1
  set r := √(pairSum u) with hr
  have hr0 : r ≠ 0 := (Real.sqrt_pos.2 hS).ne'
  have hrr : r * r = pairSum u := Real.mul_self_sqrt hS.le
  have hform : (develop i u).toHermitian + nullForm (vertex i k) =
      r⁻¹ • tileForm i (u + Pi.single k r) := by
    rw [toHermitian_develop i hu, ← hr, tileForm, tileForm]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
    congr 1
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same, smul_smul,
      inv_mul_cancel₀ hr0, one_smul]
  have hpair : pairSum (u + Pi.single k r) = pairSum u + r * (1 - u k) := by
    have hsum := hu.sum_eq_one
    simp [Fin.sum_univ_four] at hsum
    fin_cases k <;> simp [pairSum] <;> rw [← hsum] <;> ring
  rw [cuspDistance, hform, Matrix.det_smul_of_tower, det_tileForm, hpair, Fintype.card_fin,
    Complex.smul_re, Complex.ofReal_re, smul_eq_mul, ← hrr]
  field_simp
  ring

/-- If no cusp of the tetrahedron is nearer than `c`, none is farther than `2 / c`. -/
theorem cuspDistance_develop_le {c : ℝ} (hc : 0 < c) (i : Fin 2) {u : Fin 4 → ℝ} (hu : IsWeight u)
    (h : ∀ k, c ≤ cuspDistance (develop i u) (vertex i k)) (k : Fin 4) :
    cuspDistance (develop i u) (vertex i k) ≤ 2 / c := by
  simp only [cuspDistance_develop i hu] at h ⊢
  have hS := hu.pos.1
  have hr := Real.sqrt_pos.2 hS
  have hrr : √(pairSum u) * √(pairSum u) = pairSum u := Real.mul_self_sqrt hS.le
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
  have hsum := hu.sum_eq_one
  simp [Fin.sum_univ_four] at hsum
  have hS2 : 1 - u m ≤ 2 * pairSum u := by
    have hb : ∀ l, u l ^ 2 ≤ u m * u l := fun l => by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hm l (Finset.mem_univ l)) (hu.nonneg l)
    have : 2 * pairSum u = (u 0 + u 1 + u 2 + u 3) ^ 2 -
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2) := by unfold pairSum; ring
    rw [this, hsum]
    nlinarith [hb 0, hb 1, hb 2, hb 3]
  have hcm := (le_div_iff₀ hr).1 (h m)
  rw [div_le_div_iff₀ hr hc]
  have hc2 : c ≤ 2 * √(pairSum u) := le_of_mul_le_mul_right (by linarith) hr
  nlinarith [mul_nonneg (hu.nonneg k) hc.le]

/-- The tiles are locally finite. -/
theorem locallyFinite_tile : LocallyFinite tile := by
  intro x
  have ht := x.height_pos
  refine ⟨{p | x.height / 2 < p.height ∧ p.height < 2 * x.height ∧ ‖p.base - x.base‖ < 1}, ?_, ?_⟩
  · refine IsOpen.mem_nhds ?_ ⟨by linarith, by linarith, by simp⟩
    exact (isOpen_lt continuous_const continuous_height).inter
      ((isOpen_lt continuous_height continuous_const).inter
        (isOpen_lt (continuous_base.sub continuous_const).norm continuous_const))
  set c := min (x.height / 2) (1 / (2 * x.height))
  have hc : 0 < c := lt_min (by linarith) (by positivity)
  set R := 2 * (2 / c * (2 * x.height)) + 2 * (‖x.base‖ + 1) ^ 2 * (2 / c / (x.height / 2)) +
    2 / c / (x.height / 2)
  have hfin : {v : Fin 2 → EisensteinInt | ∀ a, (norm (v a) : ℝ) ≤ R}.Finite :=
    Set.Finite.pi' fun _ => finite_norm_le R
  let F : Tile → Fin 2 × (Fin 2 → EisensteinInt) × (Fin 2 → EisensteinInt) := fun t =>
    let g := (toGroup_surjective t.1).choose.1
    (t.2, (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex t.2 0,
      (g : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex t.2 1)
  refine Set.Finite.of_finite_image ((Set.finite_univ.prod (hfin.prod hfin)).subset ?_)
    (f := F) ?_
  · rintro _ ⟨⟨γ, i⟩, ⟨y, ⟨u, hu, rfl⟩, hy1, hy2, hy3⟩, rfl⟩
    simp only [F]
    generalize hg : (toGroup_surjective γ).choose = g
    have hgγ : toGroup g = γ := hg ▸ (toGroup_surjective γ).choose_spec
    set y := γ • develop i u with hydef
    have hyt := y.height_pos
    have hbound : ∀ v : Fin 2 → EisensteinInt, v ≠ 0 → c ≤ cuspDistance y v := by
      intro v hv
      rw [cuspDistance_eq]
      have h0 := div_nonneg (Complex.normSq_nonneg (toComplex (v 0) - y.base * toComplex (v 1)))
        hyt.le
      by_cases h1 : v 1 = 0
      · have hn : (1 : ℝ) ≤ norm (v 0) := by
          exact_mod_cast one_le_norm fun h => hv (funext fun a => by fin_cases a <;> simp [h, h1])
        simp only [h1, map_zero, mul_zero, sub_zero, normSq_toComplex, add_zero]
        refine (min_le_right _ _).trans ?_
        rw [div_le_div_iff₀ (by positivity) hyt]
        nlinarith
      · have hn : (1 : ℝ) ≤ norm (v 1) := by exact_mod_cast one_le_norm h1
        rw [normSq_toComplex]
        nlinarith [min_le_left (x.height / 2) (1 / (2 * x.height))]
    have hmove : ∀ k, cuspDistance y
        ((g.1 : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k) =
          cuspDistance (develop i u) (vertex i k) := fun k => by
      rw [hydef, ← hgγ, toGroup_smul, cuspDistance_smul]
    have hsmall : ∀ k a, (norm (((g.1 : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k) a) : ℝ)
        ≤ R := by
      intro k a
      have hle := cuspDistance_develop_le hc i hu (fun l => by
        rw [← hmove]; exact hbound _ (mulVec_vertex_ne_zero _ i l)) k
      rw [← hmove, cuspDistance_eq] at hle
      rw [← normSq_toComplex]
      set w := (g.1 : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex i k
      set B := 2 / c
      have hB : 0 < B := by positivity
      set d := toComplex (w 0) - y.base * toComplex (w 1) with hd
      have hd0 := Complex.normSq_nonneg d
      have hw1 := Complex.normSq_nonneg (toComplex (w 1))
      have hd1 : Complex.normSq d ≤ B * (2 * x.height) := by
        have : Complex.normSq d / y.height ≤ B := by nlinarith
        rw [div_le_iff₀ hyt] at this
        nlinarith
      have hw2 : Complex.normSq (toComplex (w 1)) ≤ B / (x.height / 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := div_nonneg hd0 hyt.le
        nlinarith
      have hR1 : 0 ≤ B * (2 * x.height) := by positivity
      have hR2 : 0 ≤ 2 * (‖x.base‖ + 1) ^ 2 * (B / (x.height / 2)) := by positivity
      fin_cases a
      · have hz : ‖y.base‖ ≤ ‖x.base‖ + 1 := by
          have := norm_le_norm_add_norm_sub' y.base x.base
          linarith
        have htri : ‖toComplex (w 0)‖ ≤ ‖d‖ + ‖y.base‖ * ‖toComplex (w 1)‖ := by
          rw [← _root_.norm_mul, show toComplex (w 0) =
            d + y.base * toComplex (w 1) by rw [hd]; ring]
          exact norm_add_le _ _
        have hsq := pow_le_pow_left₀ (_root_.norm_nonneg _) htri 2
        simp only [Complex.normSq_eq_norm_sq] at hd1 hw2 ⊢
        have hR3 : 0 ≤ B / (x.height / 2) := by positivity
        simp only [Fin.zero_eta, R]
        change ‖toComplex (w 0)‖ ^ 2 ≤ 2 * (B * (2 * x.height)) +
          2 * (‖x.base‖ + 1) ^ 2 * (B / (x.height / 2)) + B / (x.height / 2)
        nlinarith [sq_nonneg (‖d‖ - ‖y.base‖ * ‖toComplex (w 1)‖),
          mul_le_mul (pow_le_pow_left₀ (_root_.norm_nonneg _) hz 2) hw2
              (by positivity) (by positivity)]
      · simp only [Fin.mk_one, R]
        change Complex.normSq (toComplex (w 1)) ≤ 2 * (B * (2 * x.height)) +
          2 * (‖x.base‖ + 1) ^ 2 * (B / (x.height / 2)) + B / (x.height / 2)
        linarith [mul_nonneg (two_pos (α := ℝ)).le hR1]
    exact ⟨mem_univ _, hsmall 0, hsmall 1⟩
  · rintro ⟨γ, i⟩ - ⟨γ', i'⟩ - h
    simp only [F, Prod.mk.injEq] at h
    obtain ⟨rfl, h0, h1⟩ := h
    refine Prod.ext ?_ rfl
    rw [← (toGroup_surjective γ).choose_spec, ← (toGroup_surjective γ').choose_spec]
    refine congrArg toGroup (Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun a b => ?_))
    have e0 := congrFun h0 a
    have e1 := congrFun h1 a
    fin_cases i <;> fin_cases b <;> simp [vertex, Matrix.mulVec, dotProduct] at e0 e1 ⊢ <;>
      assumption

/-- Near a point there are no other tiles than the tiles at the point. -/
theorem isOpen_tileStar (x : UpperHalfSpace3) :
    IsOpen {y | ∀ t, y ∈ tile t → x ∈ tile t} := by
  rw [show {y | ∀ t, y ∈ tile t → x ∈ tile t} = (⋃ t : {t // x ∉ tile t}, tile t.1)ᶜ by
    ext y; simp; grind]
  exact ((locallyFinite_tile.comp_injective Subtype.val_injective).isClosed_iUnion
    fun t => isClosed_tile t.1).isOpen_compl

/-! ### The tiles at a point -/

/-- Products of two units are units. -/
theorem mul_mem_units : ∀ a ∈ units, ∀ b ∈ units, a * b ∈ units := by
  decide +kernel

/-- Conjugates of units are units. -/
theorem conjugate_mem_units : ∀ a ∈ units, conjugate a ∈ units := by
  decide +kernel

/-- A tile at a point of a place whose edge cusps both have positive weight is a place of that
cycle, and gives the two cusps of the edge the same weights. -/
theorem exists_cycleEdge_at (γ γ' : figureEightGroup) {c : Fin 2} {n : Fin 6} {j : Fin 2}
    {u u' : Fin 4 → ℝ} (hu : IsWeight u) (hu' : IsWeight u') (hk1 : u (cycleEdge c n).1 ≠ 0)
    (hl1 : u (cycleEdge c n).2 ≠ 0) (hx : γ' • develop j u' = γ • develop (cycleTile n) u) :
    ∃ m, cycleTile m = j ∧
      γ' = γ * (cycleElt groupPairing c n)⁻¹ * cycleElt groupPairing c m ∧
      u' (cycleEdge c m).1 = u (cycleEdge c n).1 ∧ u' (cycleEdge c m).2 = u (cycleEdge c n).2 := by
  obtain ⟨g, hg⟩ := toGroup_surjective (γ'⁻¹ * γ)
  have hmove : toSL g.1 • develop (cycleTile n) u = develop j u' := by
    rw [← toGroup_smul, hg, mul_smul, ← hx, inv_smul_smul]
  obtain ⟨a, hau, ε, hε, ha⟩ := weights_of_smul_develop_eq hu hu' hmove _ hk1
  obtain ⟨b, hbu, ε', hε', hb⟩ := weights_of_smul_develop_eq hu hu' hmove _ hl1
  obtain ⟨⟨e, he, hee⟩, e', he', hee'⟩ := cycleElt_spec c n
  set h : riley := g * (cycleElt rileyPairing c n)⁻¹ with hdef
  have hv : (h.1 : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex 0 (cycleEdge c 0).1 =
      (e * ε) • vertex j a := by
    rw [hdef, Subgroup.coe_mul, Subgroup.coe_inv, coe_cycleElt, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hee, Matrix.mulVec_smul, ha, smul_smul]
  have hw : (h.1 : Matrix (Fin 2) (Fin 2) EisensteinInt) *ᵥ vertex 0 (cycleEdge c 0).2 =
      (e' * ε') • vertex j b := by
    rw [hdef, Subgroup.coe_mul, Subgroup.coe_inv, coe_cycleElt, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec, hee', Matrix.mulVec_smul, hb, smul_smul]
  have hab : a ≠ b := by
    rintro rfl
    have h1 := colDet_mulVec h.1 (vertex 0 (cycleEdge c 0).1) (vertex 0 (cycleEdge c 0).2)
    rw [hv, hw] at h1
    have h2 := norm_colDet_vertex 0 _ _ (cycleEdge_ne c 0)
    rw [← h1, show colDet ((e * ε) • vertex j a) ((e' * ε') • vertex j a) = 0 by
      simp [colDet]; ring, mul_zero] at h2
    exact zero_ne_one h2
  have hne : edgeFactors 0 (cycleEdge c 0).1 (cycleEdge c 0).2 j a b ≠ [] := by
    have hc := (mem_riley_iff h.1).1 h.2
    rw [residueMatrix, eq_edgeMatrix (cycleEdge_ne c 0) hab (mul_mem_units _ he _ hε) hv hw] at hc
    exact List.ne_nil_of_mem (List.mem_filter.2 ⟨mul_mem_units _ he _ hε, decide_eq_true hc⟩)
  obtain ⟨m, rfl, hm⟩ := exists_cycleEdge_of_edgeFactors c j a b hab hne
  refine ⟨m, rfl, ?_, by rw [hm]; exact hau, by rw [hm]; exact hbu⟩
  obtain ⟨hs, hs'⟩ := cycleElt_spec c m
  rw [hm] at hs hs'
  have hsign := eq_or_eq_neg_of_edge h.2 (inv_mem (cycleElt_mem c m)) (cycleEdge_ne c 0)
    ⟨_, mul_mem_units _ he _ hε, hv⟩ ⟨_, mul_mem_units _ he' _ hε', hw⟩ hs hs'
  have heq : toGroup ((cycleElt rileyPairing c m)⁻¹) = toGroup h := by
    refine Subtype.ext ?_
    change toIsometry ((cycleElt rileyPairing c m)⁻¹).1 = toIsometry h.1
    rw [Subgroup.coe_inv, coe_cycleElt]
    rcases hsign with e₀ | e₀ <;> rw [e₀]
    exact toIsometry_neg _
  rw [hdef, map_inv, map_mul, map_inv, hg, toGroup_cycleElt, toGroup_cycleElt] at heq
  rw [show γ * (cycleElt groupPairing c n)⁻¹ = γ' * (cycleElt groupPairing c m)⁻¹ by
    rw [heq]; group]
  group

/-- The tiles at a point all lie in one cycle round an edge. -/
theorem exists_cycle_at (x : UpperHalfSpace3) : ∃ (δ : figureEightGroup) (c : Fin 2),
    ∀ t, x ∈ tile t → ∃ n, cycleTile n = t.2 ∧ t.1 = δ * cycleElt groupPairing c n := by
  obtain ⟨⟨γ, i⟩, u, hu, hx⟩ := exists_mem_tile x
  simp only at hx
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra hall
    push Not at hall
    simpa [hall] using hu.sum_eq_one
  obtain ⟨l, hlk, hl⟩ : ∃ l, l ≠ k ∧ u l ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu.ne_one k ((Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun l _ hl =>
        hall l hl).symm.trans
      hu.sum_eq_one)
  obtain ⟨c, n, hn, hedge⟩ := exists_cycleEdge i k l (Ne.symm hlk)
  subst hn
  obtain ⟨hk1, hl1⟩ : u (cycleEdge c n).1 ≠ 0 ∧ u (cycleEdge c n).2 ≠ 0 := by
    rcases hedge with h | h <;> simp [h, hk, hl]
  refine ⟨γ * (cycleElt groupPairing c n)⁻¹, c, ?_⟩
  rintro ⟨γ', j⟩ ⟨u', hu', hx'⟩
  obtain ⟨m, hm, hm', -⟩ := exists_cycleEdge_at γ γ' hu hu' hk1 hl1 (hx'.trans hx.symm)
  exact ⟨m, hm, hm'⟩

end Canon.UpperHalfSpace3.FigureEight

end
