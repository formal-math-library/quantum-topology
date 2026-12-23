import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Realises
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Chord
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Map

/-!
# The basic clasper placed over two slots

The basic clasper is turned about its axis, by a quarter turn at the right leaf and not at all at
the left one, and shrunk by three increasing maps of the coordinates. The left leaf then stands
upright over the slot at `2`, the right one over the slot at `3`, and both discs are crossed by
vertical lines. Beside the left leaf the second map jumps, so that lines there are far away from
the two slots.

## Main definitions

* `Canon.Clasper.ChordBundle.place`: the placement;
* `Canon.Clasper.ChordBundle.tree`: the placed clasper.

## Main results

* `Canon.Clasper.ChordBundle.isUpright_tree`
-/

noncomputable section

open Set Real Topology Module Filter Function
open scoped Manifold ContDiff

namespace Canon.Clasper.ChordBundle

open UnknotTube (V)
open ClasperModels (basicClasper)
open ClasperCharts (endChart endChart_zero endChart_one)
open PlaneMotion (shadow)

/-- The first map: shrink, and stretch between the two leaves, so that `9` goes to `3`. -/
def placeX (x : ℝ) : ℝ := 2 + (x + 9) / 100 + 41 / 50 * smoothTransition ((x + 2) / 8)

/-- The second map: shrink, with a jump beside the leaf. -/
def placeY (y : ℝ) : ℝ := y / 100 - 6 * smoothTransition (-4 * y - 9)

/-- The third map: shrink about the middle height. -/
def placeZ (z : ℝ) : ℝ := 1 / 2 + z / 100

/-- The three maps of the placement. -/
def placeMaps : Fin 3 → ℝ → ℝ := ![placeX, placeY, placeZ]

/-- The three maps in the chart of the left leaf. -/
def leafMaps : Fin 3 → ℝ → ℝ := ![fun a => placeX (a - 10), placeY, placeZ]

theorem contDiff_placeMaps (i : Fin 3) : ContDiff ℝ ∞ (placeMaps i) := by
  have hX : ContDiff ℝ ∞ placeX :=
    (contDiff_const.add ((contDiff_id.add contDiff_const).div_const _)).add
      (contDiff_const.mul
        (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)))
  have hY : ContDiff ℝ ∞ placeY := (contDiff_id.div_const _).sub
    (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hZ : ContDiff ℝ ∞ placeZ := contDiff_const.add (contDiff_id.div_const _)
  fin_cases i <;> assumption

theorem deriv_placeMaps_pos (i : Fin 3) (t : ℝ) : 0 < deriv (placeMaps i) t := by
  have hχ : Differentiable ℝ smoothTransition :=
    (smoothTransition.contDiff (n := (1 : ℕ))).differentiable (by simp)
  have h0 : ∀ u, 0 ≤ deriv smoothTransition u := fun u => smoothTransition.monotone.deriv_nonneg
  have hl : ∀ a b : ℝ, HasDerivAt (fun x : ℝ => (x + a) / b) (1 / b) t := fun a b =>
    ((hasDerivAt_id t).add_const a).div_const b
  fin_cases i
  · have h : HasDerivAt placeX
        (1 / 100 + 41 / 50 * (deriv smoothTransition ((t + 2) / 8) * (1 / 8))) t :=
      (((hl 9 100).const_add 2)).add (((hχ _).hasDerivAt.comp t (hl 2 8)).const_mul (41 / 50))
    show 0 < deriv placeX t
    rw [h.deriv]
    nlinarith [h0 ((t + 2) / 8)]
  · have h : HasDerivAt placeY (1 / 100 - 6 * (deriv smoothTransition (-4 * t - 9) * (-4 * 1))) t :=
      ((hasDerivAt_id t).div_const 100).sub
        (((hχ _).hasDerivAt.comp t (((hasDerivAt_id t).const_mul (-4)).sub_const 9)).const_mul 6)
    show 0 < deriv placeY t
    rw [h.deriv]
    nlinarith [h0 (-4 * t - 9)]
  · have h : HasDerivAt placeZ (1 / 100) t := ((hasDerivAt_id t).div_const 100).const_add _
    show 0 < deriv placeZ t
    rw [h.deriv]
    norm_num

theorem strictMono_placeMaps (i : Fin 3) : StrictMono (placeMaps i) :=
  strictMono_of_deriv_pos (deriv_placeMaps_pos i)

theorem contDiff_leafMaps (i : Fin 3) : ContDiff ℝ ∞ (leafMaps i) := by
  fin_cases i
  exacts [(contDiff_placeMaps 0).comp (contDiff_id.sub contDiff_const), contDiff_placeMaps 1,
    contDiff_placeMaps 2]

theorem strictMono_leafMaps (i : Fin 3) : StrictMono (leafMaps i) := by
  fin_cases i
  exacts [fun a b h => strictMono_placeMaps 0 (by linarith), strictMono_placeMaps 1,
    strictMono_placeMaps 2]

/-- The first map in the left half, and at the right leaf. -/
theorem placeX_eq : (∀ x ≤ -2, placeX x = 2 + (x + 9) / 100) ∧
    ∀ x, 6 ≤ x → placeX x = 2 + (x + 9) / 100 + 41 / 50 :=
  ⟨fun x h => by rw [placeX, smoothTransition.zero_of_nonpos (by linarith)]; ring,
    fun x h => by rw [placeX, smoothTransition.one_of_one_le (by linarith)]; ring⟩

/-- The second map under the jump and beyond it. -/
theorem placeY_eq : (∀ y, -(9 / 4) ≤ y → placeY y = y / 100) ∧
    ∀ y, y ≤ -(5 / 2) → placeY y = y / 100 - 6 :=
  ⟨fun y h => by rw [placeY, smoothTransition.zero_of_nonpos (by linarith)]; ring,
    fun y h => by rw [placeY, smoothTransition.one_of_one_le (by linarith)]; ring⟩

/-- The angle of the turn: `0` in the left half, a quarter from `6` on. -/
def turnAngle (x : ℝ) : ℝ := π / 2 * smoothTransition (x / 6)

theorem turnAngle_mem (x : ℝ) : turnAngle x ∈ Icc 0 (π / 2) :=
  ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (smoothTransition.le_one _)⟩

theorem turnAngle_of_nonpos {x : ℝ} (h : x ≤ 0) : turnAngle x = 0 := by
  rw [turnAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem turnAngle_of_ge {x : ℝ} (h : 6 ≤ x) : turnAngle x = π / 2 := by
  rw [turnAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_id.div_const _))

/-- The turn about the axis, by `s` times the angle. -/
def axisTurn (s : ℝ) (p : V) : V :=
  !₂[p 0, cos (s * turnAngle (p 0)) * p 1 - sin (s * turnAngle (p 0)) * p 2,
    sin (s * turnAngle (p 0)) * p 1 + cos (s * turnAngle (p 0)) * p 2]

theorem axisTurn_zero (s : ℝ) (p : V) : axisTurn s p 0 = p 0 := by simp [axisTurn]

theorem axisTurn_neg (s : ℝ) (p : V) : axisTurn (-s) (axisTurn s p) = p := by
  have h := sin_sq_add_cos_sq (s * turnAngle (p 0))
  ext i
  fin_cases i <;> simp [axisTurn]
  · linear_combination p 1 * h
  · linear_combination p 2 * h

theorem contDiff_axisTurn (s : ℝ) : ContDiff ℝ ∞ (axisTurn s) := by
  have hc := UnknotTube.contDiff_coord
  have hθ : ContDiff ℝ ∞ fun p : V => s * turnAngle (p 0) :=
    contDiff_const.mul (contDiff_turnAngle.comp (hc 0))
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp only [axisTurn, PiLp.toLp_apply]
  exacts [hc 0, (hθ.cos.mul (hc 1)).sub (hθ.sin.mul (hc 2)),
    (hθ.sin.mul (hc 1)).add (hθ.cos.mul (hc 2))]

/-- The placement. -/
def place (s : ℝ) (p : V) : V := productMap placeMaps (axisTurn s p)

theorem contDiff_place (s : ℝ) : ContDiff ℝ ∞ (place s) := by
  rw [contDiff_euclidean]
  intro i
  have h := (contDiff_placeMaps i).comp (contDiff_euclidean.1 (contDiff_axisTurn s) i)
  fin_cases i <;> simpa [place, productMap, Function.comp_def] using h

theorem place_apply (s : ℝ) (p : V) (i : Fin 3) :
    place s p i = placeMaps i (axisTurn s p i) := by
  fin_cases i <;> simp [place, productMap]

theorem place_injective (s : ℝ) : Injective (place s) := fun p q h => by
  rw [← axisTurn_neg s p, ← axisTurn_neg s q]
  refine congrArg _ (PiLp.ext fun i => (strictMono_placeMaps i).injective ?_)
  rw [← place_apply, ← place_apply, h]

theorem bijective_fderiv_place (s : ℝ) (p : V) : Bijective (fderiv ℝ (place s) p) := by
  have hd := (contDiff_place s).differentiable (by simp) p
  refine LinearMap.injective_iff_surjective (f := (fderiv ℝ (place s) p).toLinearMap) |>.1 ?_ |>
    fun h => ⟨LinearMap.injective_iff_surjective.2 h, h⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set w := fderiv ℝ (axisTurn s) p v
  have ha := (contDiff_axisTurn s).differentiable (by simp) p
  have hw : w = 0 := PiLp.ext fun i => by
    have e : (fun q => place s q i) = fun q => placeMaps i (axisTurn s q i) :=
      funext fun q => place_apply s q i
    have h1 : HasFDerivAt (fun q => place s q i) _ p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd.hasFDerivAt
    have h2 : HasFDerivAt (fun q => placeMaps i (axisTurn s q i)) _ p :=
      (((contDiff_placeMaps i).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p ha.hasFDerivAt))
    have := congrArg (fun L : V →L[ℝ] ℝ => L v) ((e ▸ h1).unique h2)
    simp at this
    have hv' : fderiv ℝ (place s) p v = 0 := hv
    rw [hv'] at this
    simpa [w, (deriv_placeMaps_pos i _).ne'] using this.symm
  have hinv : (fun q => axisTurn (-s) (axisTurn s q)) = id := funext (axisTurn_neg s)
  have := congrArg (fun L : V →L[ℝ] V => L v)
    ((((contDiff_axisTurn (-s)).differentiable (by simp) _).hasFDerivAt.comp p
      ha.hasFDerivAt).unique (hinv ▸ hasFDerivAt_id p))
  simpa [w, hw] using this.symm

theorem isLocalDiffeomorph_place (s : ℝ) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (place s) := fun p =>
  isLocalDiffeomorphAt_of_injOn isOpen_univ (contDiff_place s).contMDiff.contMDiffOn
    (place_injective s).injOn
    (fun q _ => by
      show Bijective (mfderiv (𝓡 3) (𝓡 3) (place s) q)
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_place s q)
    (mem_univ p)

theorem isOpenEmbedding_place (s : ℝ) : IsOpenEmbedding (place s) :=
  IsLocalHomeomorph.isOpenEmbedding_of_injective
    (isLocalDiffeomorph_place s).isLocalHomeomorph (place_injective s)

/-- In the left half the placement turns nothing. -/
theorem place_of_nonpos (s : ℝ) {p : V} (h : p 0 ≤ 0) : place s p = productMap placeMaps p := by
  rw [place]
  congr 1
  ext i
  fin_cases i <;> simp [axisTurn, turnAngle_of_nonpos h]

theorem preservesOrientationAt_place (s : ℝ) (p : V) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (place s) p := by
  refine PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun q _ => ((contDiff_place s).contMDiff q).of_le (by simp))
    (fun q _ => by
      show Bijective (mfderiv (𝓡 3) (𝓡 3) (place s) q)
      rw [mfderiv_eq_fderiv]
      exact bijective_fderiv_place s q)
    (mem_univ (!₂[-9, 0, 0] : V)) ?_ (mem_univ p)
  refine preservesOrientationAt_affine (L := (1 / 100 : ℝ) • ContinuousLinearMap.id ℝ V) ?_ ?_
  · refine (((ContinuousLinearMap.id ℝ V).hasFDerivAt.const_smul (1 / 100 : ℝ)).const_add
      (!₂[2 + 9 / 100, 0, 1 / 2] : V)).congr_of_eventuallyEq ?_
    have hc := fun i : Fin 3 => (UnknotTube.contDiff_coord i).continuous.continuousAt
      (x := (!₂[-9, 0, 0] : V))
    filter_upwards [(hc 0).eventually_lt_const (show (!₂[-9, 0, 0] : V) 0 < -2 by simp; norm_num),
      (hc 1).eventually_const_lt (show -(9 / 4) < (!₂[-9, 0, 0] : V) 1 by simp)] with q hq0 hq1
    rw [place_of_nonpos s (by linarith)]
    ext i
    fin_cases i
    · simp [productMap, placeMaps, placeX_eq.1 _ hq0.le]; ring
    · simp [productMap, placeMaps, placeY_eq.1 _ hq1.le]; ring
    · simp [productMap, placeMaps, placeZ]; ring
  · rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    simp

theorem isOrientationPreserving_place (s : ℝ) :
    IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) (place s) :=
  preservesOrientationAt_place s

/-- The placed clasper. -/
def tree (s : ℝ) : GraphClasper (standardOrientation 3) :=
  basicClasper.map (isOpenEmbedding_place s) (contDiff_place s).contMDiff
    (isOrientationPreserving_place s)

/-- The left leaf. -/
def leaf (s : ℝ) : Fin (tree s).numConstituents := (0 : Fin 2)

theorem isTree_tree (s : ℝ) : (tree s).IsTree := by
  refine ⟨⟨Nat.zero_lt_two, fun v w => .single ?_⟩, rfl⟩
  exact ⟨⟨0, by show 0 < Constituent.diskLeaf.numEnds; simp [Constituent.numEnds]⟩,
    ⟨0, by show 0 < Constituent.diskLeaf.numEnds; simp [Constituent.numEnds]⟩,
    Subsingleton.elim (α := Fin 1) _ _⟩

theorem isStrict_tree (s : ℝ) : (tree s).IsStrict :=
  ⟨fun v => ⟨v, .refl, rfl⟩, fun _ => Constituent.noConfusion⟩

theorem treeDegree_tree (s : ℝ) : (tree s).treeDegree = 1 := by
  have : IsEmpty {v // (tree s).kind v = .node} := ⟨fun v => Constituent.noConfusion v.2⟩
  simp [(tree s).treeDegree_eq (isTree_tree s).1, GraphClasper.numNodes]

/-- A piece of the model, placed, with where it lies in the model. -/
theorem mem_region_tree {s : ℝ} {x : V} (hx : x ∈ (tree s).region) :
    ∃ p : V, |p 0| ≤ 13 ∧ |p 1| ≤ 2 ∧ |p 2| ≤ 2 ∧ place s p = x ∧
      (p 0 ≤ -7 → x ∈ (tree s).constituentChart (leaf s) '' slab) := by
  rw [tree, GraphClasper.region_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  refine ⟨p, ?_⟩
  rcases hp with hp | hp <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hp
  · obtain ⟨q, hq, rfl⟩ := hi
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩ <;>
      obtain ⟨⟨a, a'⟩, b, c⟩ : q ∈ slab := hq <;>
      [skip; refine ⟨?_, ?_, ?_, rfl, fun h => ?_⟩]
    · refine ⟨?_, ?_, ?_, rfl, fun _ => ⟨q, ⟨⟨a, a'⟩, b, c⟩, rfl⟩⟩
      · show |endChart 0 q 0| ≤ 13
        rw [endChart_zero, abs_le]; simp; constructor <;> linarith
      · show |endChart 0 q 1| ≤ 2
        rw [endChart_zero, abs_le]; simpa using b
      · show |endChart 0 q 2| ≤ 2
        rw [endChart_zero, abs_le]; simpa using c
    · show |endChart 1 q 0| ≤ 13
      rw [endChart_one, abs_le]; simp; constructor <;> linarith
    · show |endChart 1 q 1| ≤ 2
      rw [endChart_one, abs_le]; simpa using c
    · show |endChart 1 q 2| ≤ 2
      rw [endChart_one, abs_le]; simpa using b
    · have h' : endChart 1 q 0 ≤ -7 := h
      simp [endChart_one] at h'
      linarith
  · obtain ⟨q, hq, rfl⟩ := hi
    obtain ⟨⟨a, a'⟩, b, c⟩ := ClasperModels.mem_edgeRegion.1 hq
    refine ⟨?_, abs_le.2 b, abs_le.2 c, rfl, fun h => ?_⟩
    · show |q 0| ≤ 13
      rw [abs_le]; constructor <;> linarith
    · have h' : q 0 ≤ -7 := h
      linarith

/-- The disc of the moving point and all that is placed. -/
def plan : Set ℂ := Metric.closedBall 2 9

theorem mem_interior_plan {w : ℂ} (hx : |w.re - 2| ≤ 2) (hy : |w.im| ≤ 25 / 4) :
    w ∈ interior plan := by
  rw [plan, interior_closedBall _ (by norm_num), Metric.mem_ball, dist_eq_norm]
  refine lt_of_abs_lt (abs_lt_of_sq_lt_sq ?_ (by norm_num))
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  nlinarith [abs_le.1 hx, abs_le.1 hy, sq_abs (w.re - 2), sq_abs w.im]

theorem placeX_bounds {x : ℝ} (h : |x| ≤ 13) : |placeX x - 2| ≤ 11 / 10 := by
  rw [abs_le] at h ⊢
  have h0 := smoothTransition.nonneg ((x + 2) / 8)
  have h1 := smoothTransition.le_one ((x + 2) / 8)
  unfold placeX
  constructor <;> linarith

theorem placeY_bounds {y : ℝ} (h : |y| ≤ 3) : |placeY y| ≤ 25 / 4 := by
  rw [abs_le] at h ⊢
  have h0 := smoothTransition.nonneg (-4 * y - 9)
  have h1 := smoothTransition.le_one (-4 * y - 9)
  unfold placeY
  constructor <;> linarith

theorem abs_axisTurn_le (s : ℝ) {p : V} {A : ℝ} (h1 : |p 1| ≤ A) (h2 : |p 2| ≤ A) :
    |axisTurn s p 1| ≤ 3 / 2 * A ∧ |axisTurn s p 2| ≤ 3 / 2 * A := by
  set θ := s * turnAngle (p 0) with hθ
  have hsum : |cos θ| + |sin θ| ≤ 3 / 2 := by
    nlinarith [sin_sq_add_cos_sq θ, sq_abs (cos θ), sq_abs (sin θ), abs_nonneg (cos θ),
      abs_nonneg (sin θ), sq_nonneg (|cos θ| - |sin θ|)]
  have hA : 0 ≤ A := (abs_nonneg _).trans h1
  have key : ∀ a b u v : ℝ, |a| + |b| ≤ 3 / 2 → |u| ≤ A → |v| ≤ A →
      |a * u + b * v| ≤ 3 / 2 * A := fun a b u v hab hu hv => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg a),
      mul_le_mul_of_nonneg_left hv (abs_nonneg b), mul_le_mul_of_nonneg_right hab hA]
  refine ⟨?_, ?_⟩ <;> simp only [axisTurn, PiLp.toLp_apply, Matrix.cons_val,
    Matrix.cons_val_one, Matrix.cons_val_zero, ← hθ]
  · rw [sub_eq_add_neg, ← neg_mul]
    exact key _ _ _ _ (by rwa [abs_neg]) h1 h2
  · exact key _ _ _ _ (by linarith) h1 h2

/-- The placed clasper stands upright at its left leaf, over the plan. -/
theorem isUpright_tree (s : ℝ) : IsUpright (tree s) (leaf s) leafMaps plan where
  kind_eq := rfl
  contDiff := contDiff_leafMaps
  strictMono := strictMono_leafMaps
  chart_eq p hp := by
    show place s (endChart 0 p) = _
    obtain ⟨⟨-, ha⟩, -⟩ := hp
    rw [endChart_zero, place_of_nonpos s (by simp; linarith)]
    ext i
    fin_cases i <;> simp [productMap, leafMaps, placeMaps]
  isCompact := isCompact_closedBall _ _
  region_subset x hx := by
    obtain ⟨p, h0, h1, h2, rfl, -⟩ := mem_region_tree hx
    obtain ⟨hy, hz⟩ := abs_axisTurn_le s h1 h2
    norm_num at hy hz
    have e : ∀ i, place s p i = placeMaps i (axisTurn s p i) := place_apply s p
    refine interior_maximal (s := PlaneMotion.slab plan)
      (t := shadow ⁻¹' interior plan ∩ {y | y 2 ∈ Ioo 0 1})
      (fun y hy => ⟨interior_subset hy.1, Ioo_subset_Icc_self hy.2⟩)
      ((isOpen_interior.preimage PlaneMotion.contDiff_shadow.continuous).inter
        (isOpen_Ioo.preimage (UnknotTube.contDiff_coord 2).continuous))
      ⟨mem_interior_plan ?_ ?_, ?_⟩
    · simp only [shadow, e, axisTurn_zero]
      exact (placeX_bounds h0).trans (by norm_num)
    · simp only [shadow, e]
      exact placeY_bounds hy
    · rw [mem_ofPred_eq, e, show placeMaps 2 = placeZ from rfl, placeZ, mem_Ioo]
      constructor <;> linarith [(abs_le.1 hz).1, (abs_le.1 hz).2]
  column_subset x hx hs := by
    obtain ⟨p, -, -, -, rfl, hleaf⟩ := mem_region_tree hx
    refine hleaf ((strictMono_placeMaps 0).le_iff_le.1 ?_)
    obtain ⟨⟨a, b⟩, ⟨⟨-, ha⟩, -⟩, e⟩ := hs
    have e0 := congrArg Complex.re e
    simp only [shadow, place_apply, axisTurn_zero, leafMaps, Matrix.cons_val_zero] at e0
    rw [show placeMaps 0 = placeX from rfl] at e0 ⊢
    rw [← e0]
    exact (strictMono_placeMaps 0).monotone (by linarith)

end Canon.Clasper.ChordBundle
