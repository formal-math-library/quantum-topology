import Canon.PlanarAlgebra.Operations
import Canon.Lemmas.PlanarAlgebra.TangleEval
import Canon.Lemmas.PlanarAlgebra.Closures
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The tensor evaluation of the operations on tangles

The values of the tensor evaluation on a single box, on a tangle with one more string, and on
a tangle put into the hole of an annular tangle; the last depends linearly on the evaluation of
the tangle.  Extended linearly to formal combinations of tangles, the evaluation gives the maps
that present the matrix algebras on colourings as a general planar algebra.
-/

namespace PlanarAlgebraB.Tensor

open WordCalc

universe u

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ → Type u}

variable (τ : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- A single box evaluates to the matrix of its label. -/
theorem eval_box {k : ℕ} (x : L k) : eval τ (TangleB.box x) = τ k x :=
  toMat_box τ x

/-- Adding a string on the right of a tangle extends its evaluation by a string. -/
theorem eval_addStrand {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    eval τ T.addStrand = addStrandMat (eval τ T) := by
  obtain ⟨w, hw⟩ := T
  exact toMat_wordOp_succ τ (wf_of_valid hw)

omit [Fintype I] [DecidableEq I] in
/-- Moving a slice `i` strings to the right adds `i` to its position. -/
theorem shift_eq (i : ℕ) : (Slice.shift i : Slice L → Slice L) = fun g => (i + g.1, g.2) := by
  funext g
  rcases g with ⟨p, κ⟩
  rfl

/-- Closing the last string around the right takes the partial trace over the last point. -/
theorem eval_closeRight {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    eval τ T.closeRight = partialTrace (eval τ T) := by
  obtain ⟨w, hw⟩ := T
  exact toMat_closeRight τ (wf_of_valid hw)

/-- Closing the first string around the left takes the partial trace over the first point. -/
theorem eval_closeLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    eval τ T.closeLeft = partialTraceLeft (eval τ T) := by
  obtain ⟨w, hw⟩ := T
  change toMat a b (wordOp τ ((0, Sum.inl true) ::
    (w.map (Slice.shift 1) ++ [(0, Sum.inl false)]))) = _
  rw [shift_eq]
  exact toMat_closeLeft τ (wf_of_valid hw)

/-- Adding a string on the left of a tangle extends its evaluation by an untouched first
point. -/
theorem eval_addStrandLeft {s : Bool} {a b : ℕ} (T : TangleB L s a b) :
    eval τ T.addStrandLeft = addStrandLeftMat (eval τ T) := by
  obtain ⟨w, hw⟩ := T
  change toMat (a + 1) (b + 1) (wordOp τ (w.map (Slice.shift 1))) = _
  rw [shift_eq]
  exact toMat_addStrandLeft τ a b w

/-- Closing the first string around the left behind a new first string takes the partial trace
over the first point and adds an untouched first point. -/
theorem eval_capLeft {s : Bool} {a b : ℕ} (T : TangleB L s (a + 1) (b + 1)) :
    eval τ T.capLeft = addStrandLeftMat (partialTraceLeft (eval τ T)) := by
  obtain ⟨w, hw⟩ := T
  change toMat (a + 1) (b + 1) (wordOp τ ((1, Sum.inl true) ::
    (w.map (Slice.shift 2) ++ [(1, Sum.inl false)]))) = _
  rw [shift_eq]
  exact toMat_capLeft τ (wf_of_valid hw)

/-- The closure of a tangle around the right evaluates to the trace of its evaluation. -/
theorem eval_closure {s : Bool} (k : ℕ) (T : TangleB L s k k) :
    eval τ (TangleB.closure k T) = fun _ _ => Matrix.trace (eval τ T) := by
  induction k with
  | zero =>
    ext α β
    change eval τ T α β = Matrix.trace (eval τ T)
    rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Subsingleton.elim α default,
      Subsingleton.elim β default]
  | succ k ih =>
    change eval τ (TangleB.closure k T.closeRight) = _
    rw [ih, eval_closeRight, trace_partialTrace]

/-- The closure of a tangle around the left evaluates to the trace of its evaluation. -/
theorem eval_closureLeft {s : Bool} (k : ℕ) (T : TangleB L s k k) :
    eval τ (TangleB.closureLeft k T) = fun _ _ => Matrix.trace (eval τ T) := by
  obtain ⟨w, hw⟩ := T
  change toMat 0 0 (wordOp τ ((List.range k).map (fun t => (t, Sum.inl true)) ++
    (w.map (Slice.shift k) ++ (List.range k).reverse.map fun t => (t, Sum.inl false)))) = _
  rw [shift_eq]
  exact toMat_closureLeft τ (wf_of_valid hw)

/-- A closed loop evaluates to the number of colours, whatever the shading. -/
theorem eval_closeRight_one (s : Bool) :
    eval τ (TangleB.closeRight (1 : TangleB L s 1 1)) = (Fintype.card I : K) • 1 :=
  toMat_loop τ

/-- The generators `E i` of Temperley and Lieb are not the identity, when there are two colours
and the scalars are not all equal. -/
theorem eval_jonesE_ne_one [Nontrivial K] {p q : I} (hpq : p ≠ q) {s : Bool} {k i : ℕ}
    (hi : 1 ≤ i) (hk : i + 1 ≤ k) : eval τ (TangleB.jonesE k i : TangleB L s k k) ≠ 1 := by
  unfold TangleB.jonesE
  rw [dif_pos ⟨hi, hk⟩]
  exact toMat_cup_cap_ne_one τ hpq (by omega)

/-- An operator on one letter on the left of a slice commutes with the operator of the
slice. -/
theorem sliceOp_comp_locAt_of_lt {g : Slice L} {p : ℕ} (h : p < g.pos)
    {G : W K I →ₗ[K] W K I} (hG : MapsDeg G 1 1) :
    sliceOp τ g ∘ₗ locAt p 1 G = locAt p 1 G ∘ₗ sliceOp τ g := by
  obtain ⟨i, t⟩ := g
  obtain ⟨d, rfl⟩ : ∃ d, i = p + 1 + d := ⟨i - (p + 1), by have : p < i := h; omega⟩
  exact (locAt_interchange hG (kindOp τ t) (kindBot t) p d).symm

/-- An operator on one letter on the right of a slice, applied below the slice, is the same
operator applied above it, at the position moved by the number of strings that the slice
takes away. -/
theorem sliceOp_comp_locAt_of_le {g : Slice L} {p : ℕ} (h : g.pos + g.top ≤ p)
    {G : W K I →ₗ[K] W K I} :
    sliceOp τ g ∘ₗ locAt (p + g.bot - g.top) 1 G = locAt p 1 G ∘ₗ sliceOp τ g := by
  obtain ⟨i, t⟩ := g
  have ht : Slice.top (i, t) = kindTop t := by rcases t with (_ | _) | x <;> rfl
  have hb : Slice.bot (i, t) = kindBot t := by rcases t with (_ | _) | x <;> rfl
  have hi : Slice.pos (i, t) = i := rfl
  rw [ht, hi] at h
  rw [ht, hb]
  obtain ⟨d, rfl⟩ : ∃ d, p = i + kindTop t + d := ⟨p - (i + kindTop t), by omega⟩
  rw [show i + kindTop t + d + kindBot t - kindTop t = i + kindBot t + d by omega]
  exact locAt_interchange (mapsDeg_kindOp τ t) G 1 i d

/-- A tangle with one end point on each edge whose operator commutes with every operator on
the colour of its string evaluates to a scalar matrix. -/
theorem eval_eq_smul_one_of_comm {w : List (Slice L)} (h : Valid false 1 w 1)
    (hw : ∀ N : Matrix (Fin 1 → I) (Fin 1 → I) K,
      wordOp τ w ∘ₗ locAt 0 1 (matOp N) = locAt 0 1 (matOp N) ∘ₗ wordOp τ w) :
    ∃ c : K, eval τ (TangleB.ofWord w h) = c • (1 : Matrix (Fin 1 → I) (Fin 1 → I) K) := by
  have hloc : ∀ N : Matrix (Fin 1 → I) (Fin 1 → I) K, toMat 1 1 (locAt 0 1 (matOp N)) = N := by
    intro N
    have e : toMat 1 1 (locAt 0 1 (matOp N)) = toMat 1 1 (matOp N) := by
      refine toMat_congr fun y hy => ?_
      have e : y = 1 * y * 1 := by rw [one_mul, mul_one]
      rw [e, locAt_mul 0 1 _ one_mem_Deg hy, one_mul, mul_one, one_mul, mul_one]
    rw [e, toMat_matOp]
  have hdeg : ∀ N : Matrix (Fin 1 → I) (Fin 1 → I) K, MapsDeg (locAt 0 1 (matOp N)) 1 1 :=
    fun N => (mapsDeg_matOp N).locAt 0 0
  have hcomm : ∀ N : Matrix (Fin 1 → I) (Fin 1 → I) K,
      toMat 1 1 (wordOp τ w) * N = N * toMat 1 1 (wordOp τ w) := by
    intro N
    have e := congrArg (toMat 1 1) (hw N)
    rw [toMat_comp 1 (wordOp τ w) (hdeg N), toMat_comp 1 (locAt 0 1 (matOp N))
      ((wf_of_valid h).mapsDeg τ), hloc] at e
    exact e
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.mpr
    fun i j => (hcomm (Matrix.single i j 1)).symm
  refine ⟨c, ?_⟩
  rw [eval_ofWord, ← hc, Matrix.smul_one_eq_diagonal]
  rfl

/-- The matrices of the labels, together with a given matrix for the holes of size `j`; holes
of other sizes get the zero matrix. -/
def holeExt (j : ℕ) (M : Matrix (Fin j → I) (Fin j → I) K) :
    ∀ k, Holed L k → Matrix (Fin k → I) (Fin k → I) K
  | _, some x => τ _ x
  | k, none => if h : k = j then h ▸ M else 0

omit [Fintype I] [DecidableEq I] in
/-- The extended labelling gives the hole of size `j` the matrix `M`. -/
theorem holeExt_none (j : ℕ) (M : Matrix (Fin j → I) (Fin j → I) K) :
    holeExt τ j M j none = M := by
  simp [holeExt]

/-- Filling the hole of a valid list of slices by a list of slices has the same operator as
giving the hole the matrix of that list. -/
theorem wordOp_fill {j : ℕ} {t : List (Slice L)} (ht : Valid false j t j) {s : Bool} {a b : ℕ}
    {w : List (Slice (Holed L))} (hw : Valid s a w b) (hj : ∀ n ∈ holes w, n = j) {x : W K I}
    (hx : x ∈ Deg K I b) :
    wordOp τ (fill t w) x = wordOp (holeExt τ j (toMat j j (wordOp τ t))) w x := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons] at hj
    have hj' : ∀ n ∈ holes w, n = j := fun n hn => hj n (List.mem_append_right _ hn)
    rw [fill_cons, wordOp_append, LinearMap.comp_apply, ih hw.2 hj', wordOp_cons,
      LinearMap.comp_apply]
    have hy := ((wf_of_valid hw.2).mapsDeg (holeExt τ j (toMat j j (wordOp τ t)))).map_mem hx
    rcases g with ⟨i, (_ | _) | ⟨k, _ | y⟩⟩
    · rfl
    · rfl
    · have hk : k = j := hj k (List.mem_append_left _ (List.mem_singleton_self k))
      subst hk
      have hfit : i + k ≤ a := hw.1.1
      change wordOp τ (t.map (Slice.shift i)) _ = locAt i k (matOp (holeExt τ k _ k none)) _
      have e : (Slice.shift i : Slice L → Slice L) = fun g => (i + g.1, g.2) := by
        funext g
        rcases g with ⟨p, κ⟩
        rfl
      have hdeg : i + k ≤ a - k + k := by omega
      rw [e, wordOp_map_shift_eq_locAt τ (wf_of_valid ht) i hdeg hy, holeExt_none,
        locAt_matOp_toMat_wordOp τ (wf_of_valid ht)]
    · rfl

/-- The operator of a list of slices without holes does not depend on the matrix given to
the holes. -/
theorem wordOp_holeExt_of_holes_eq_nil {j : ℕ} (M M' : Matrix (Fin j → I) (Fin j → I) K)
    {w : List (Slice (Holed L))} (h : holes w = []) :
    wordOp (holeExt τ j M) w = wordOp (holeExt τ j M') w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [holes_cons] at h
    obtain ⟨hg, hw⟩ := List.append_eq_nil_iff.1 h
    rw [wordOp_cons, wordOp_cons, ih hw]
    rcases g with ⟨i, (_ | _) | ⟨k, _ | y⟩⟩
    · rfl
    · rfl
    · cases hg
    · rfl

/-- The operator of a list of slices with one hole is additive in the matrix given to the
hole. -/
theorem wordOp_holeExt_add {j : ℕ} (M M' : Matrix (Fin j → I) (Fin j → I) K)
    {w : List (Slice (Holed L))} (h : holes w = [j]) :
    wordOp (holeExt τ j (M + M')) w = wordOp (holeExt τ j M) w + wordOp (holeExt τ j M') w := by
  induction w with
  | nil => cases h
  | cons g w ih =>
    rw [holes_cons] at h
    rw [wordOp_cons, wordOp_cons, wordOp_cons]
    rcases g with ⟨i, (_ | _) | ⟨k, _ | y⟩⟩
    · rw [ih h, LinearMap.comp_add]; rfl
    · rw [ih h, LinearMap.comp_add]; rfl
    · obtain ⟨rfl, hw⟩ := List.cons.inj h
      rw [wordOp_holeExt_of_holes_eq_nil τ (M + M') M hw,
        wordOp_holeExt_of_holes_eq_nil τ M' M hw, ← LinearMap.add_comp]
      congr 1
      change locAt i k (matOp (holeExt τ k (M + M') k none)) =
        locAt i k (matOp (holeExt τ k M k none)) + locAt i k (matOp (holeExt τ k M' k none))
      rw [holeExt_none, holeExt_none, holeExt_none, matOp_add, locAt_add]
    · rw [ih h, LinearMap.comp_add]; rfl

/-- The operator of a list of slices with one hole is homogeneous in the matrix given to the
hole. -/
theorem wordOp_holeExt_smul {j : ℕ} (c : K) (M : Matrix (Fin j → I) (Fin j → I) K)
    {w : List (Slice (Holed L))} (h : holes w = [j]) :
    wordOp (holeExt τ j (c • M)) w = c • wordOp (holeExt τ j M) w := by
  induction w with
  | nil => cases h
  | cons g w ih =>
    rw [holes_cons] at h
    rw [wordOp_cons, wordOp_cons]
    rcases g with ⟨i, (_ | _) | ⟨k, _ | y⟩⟩
    · rw [ih h, LinearMap.comp_smul]; rfl
    · rw [ih h, LinearMap.comp_smul]; rfl
    · obtain ⟨rfl, hw⟩ := List.cons.inj h
      rw [wordOp_holeExt_of_holes_eq_nil τ (c • M) M hw, ← LinearMap.smul_comp]
      congr 1
      change locAt i k (matOp (holeExt τ k (c • M) k none)) =
        c • locAt i k (matOp (holeExt τ k M k none))
      rw [holeExt_none, holeExt_none, matOp_smul, locAt_smul]
    · rw [ih h, LinearMap.comp_smul]; rfl

/-- The tensor evaluation of an annular tangle: the linear map that sends the matrix given to
the hole to the matrix of the whole. -/
noncomputable def annular {j k : ℕ} (A : AnnularTangle L j k) :
    Matrix (Fin j → I) (Fin j → I) K →ₗ[K] Matrix (Fin k → I) (Fin k → I) K :=
  Quot.lift
    (fun w : { w : List (Slice (Holed L)) // Valid false k w k ∧ holes w = [j] } =>
      ({ toFun := fun M => toMat k k (wordOp (holeExt τ j M) w.1)
         map_add' := fun M M' => by rw [wordOp_holeExt_add τ M M' w.2.2, toMat_add]
         map_smul' := fun c M => by
          rw [wordOp_holeExt_smul τ c M w.2.2, toMat_smul, RingHom.id_apply] } :
        Matrix (Fin j → I) (Fin j → I) K →ₗ[K] Matrix (Fin k → I) (Fin k → I) K))
    (fun w _ h => LinearMap.ext fun M =>
      toMat_congr fun _ hx => wordOp_eq_of_step (holeExt τ j M) h w.2.1 hx) A

/-- Putting a tangle into the hole of an annular tangle applies the linear map of the annular
tangle to its evaluation. -/
theorem eval_act {j k : ℕ} (A : AnnularTangle L j k) (T : TangleB L false j j) :
    eval τ (A.act T) = annular τ A (eval τ T) := by
  obtain ⟨w, hw⟩ := A
  obtain ⟨t, ht⟩ := T
  exact toMat_congr fun _ hx =>
    wordOp_fill τ ht hw.1 (fun n hn => List.mem_singleton.1 (hw.2 ▸ hn)) hx

/-- The tensor evaluation extended linearly to formal combinations of tangles with `k` end
points on both edges: a homomorphism of algebras onto matrices. -/
noncomputable def toFun (k : ℕ) :
    MonoidAlgebra K (TangleB L false k k) →ₐ[K] Matrix (Fin k → I) (Fin k → I) K :=
  MonoidAlgebra.lift K (Matrix (Fin k → I) (Fin k → I) K) (TangleB L false k k)
    (evalHom τ false k)

/-- On the multiple `c` of a tangle `T`, the linear extension of the tensor evaluation is `c`
times the evaluation of `T`. -/
theorem toFun_single (k : ℕ) (T : TangleB L false k k) (c : K) :
    toFun τ k (MonoidAlgebra.single T c) = c • eval τ T :=
  MonoidAlgebra.lift_single _ _ _

/-- On a tangle, the linear extension of the tensor evaluation is the evaluation of the tangle. -/
theorem toFun_of (k : ℕ) (T : TangleB L false k k) :
    toFun τ k (MonoidAlgebra.of K _ T) = eval τ T :=
  MonoidAlgebra.lift_of _ _

/-- The presenting maps are compatible with adding a string on the right. -/
theorem toFun_addStrand (k : ℕ) (T : TangleB L false k k) :
    toFun τ (k + 1) (MonoidAlgebra.of K _ T.addStrand) =
      inclMat K I k (toFun τ k (MonoidAlgebra.of K _ T)) := by
  rw [toFun_of, toFun_of, eval_addStrand, inclMat_apply]

/-- Surrounding a formal combination of tangles by an annular tangle applies the linear map of
the annular tangle to its image. -/
theorem toFun_mapDomain_act {j k : ℕ} (A : AnnularTangle L j k)
    (x : MonoidAlgebra K (TangleB L false j j)) :
    toFun τ k (MonoidAlgebra.mapDomain A.act x) = annular τ A (toFun τ j x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, toFun_single, toFun_single, eval_act, map_smul]

/-- The kernels of the presenting maps are stable under surrounding by annular tangles. -/
theorem toFun_annular {j k : ℕ} (A : AnnularTangle L j k)
    (x : MonoidAlgebra K (TangleB L false j j)) (h : toFun τ j x = 0) :
    toFun τ k (MonoidAlgebra.mapDomain A.act x) = 0 := by
  rw [toFun_mapDomain_act, h, map_zero]

/-- When every matrix is the matrix of a label, the presenting maps are onto. -/
theorem toFun_surjective (hτ : ∀ k, Function.Surjective (τ k)) (k : ℕ) :
    Function.Surjective (toFun τ k) := by
  intro M
  obtain ⟨x, rfl⟩ := hτ k M
  exact ⟨MonoidAlgebra.of K _ (TangleB.box x), by rw [toFun_of, eval_box]⟩

/-- The value of a closed network: the one entry of its evaluation, multiplicative for
stacking. -/
noncomputable def closedHom (s : Bool) : TangleB L s 0 0 →* K where
  toFun T := eval τ T default default
  map_one' := by rw [eval_one, Matrix.one_apply_eq]
  map_mul' T T' := by rw [eval_mul, Matrix.mul_apply, Fintype.sum_unique]

/-- The partition function of the tensor evaluation: the values of closed networks, extended
linearly to their formal combinations. -/
noncomputable def Z (s : Bool) : MonoidAlgebra K (TangleB L s 0 0) →ₐ[K] K :=
  MonoidAlgebra.lift K K (TangleB L s 0 0) (closedHom τ s)

/-- On the multiple `c` of a closed network `T`, the partition function is `c` times the one
entry of the evaluation of `T`. -/
theorem Z_single (s : Bool) (T : TangleB L s 0 0) (c : K) :
    Z τ s (MonoidAlgebra.single T c) = c * eval τ T default default :=
  MonoidAlgebra.lift_single _ _ _

/-- On a closed network, the partition function is the one entry of its evaluation. -/
theorem Z_of (s : Bool) (T : TangleB L s 0 0) :
    Z τ s (MonoidAlgebra.of K _ T) = eval τ T default default :=
  MonoidAlgebra.lift_of _ _

/-- A matrix on the colourings of no point is a scalar matrix. -/
theorem matrix_zero_points (M : Matrix (Fin 0 → I) (Fin 0 → I) K) :
    M = algebraMap K _ (M default default) := by
  ext α β
  rw [Matrix.algebraMap_matrix_apply, if_pos (Subsingleton.elim α β), Algebra.algebraMap_self,
    RingHom.id_apply, Subsingleton.elim α default, Subsingleton.elim β default]

/-- The image of a combination of closed networks with unshaded outer region is its partition
function times the unit. -/
theorem toFun_zero (x : MonoidAlgebra K (TangleB L false 0 0)) :
    toFun τ 0 x = algebraMap K _ (Z τ false x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [toFun_single, Z_single, matrix_zero_points (c • eval τ T), Matrix.smul_apply,
      smul_eq_mul]

/-- The image of a combination of closed networks with shaded outer region, put on the right of
a straight string, is its partition function times the unit. -/
theorem toFun_one_mapDomain_addStrandLeft (x : MonoidAlgebra K (TangleB L true 0 0)) :
    toFun τ 1 (MonoidAlgebra.mapDomain TangleB.addStrandLeft x) = algebraMap K _ (Z τ true x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
  | single T c =>
    rw [MonoidAlgebra.mapDomain_single, toFun_single, Z_single, eval_addStrandLeft,
      addStrandLeftMat_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul]

/-- The two closures of a tangle with one string, around the right and around the left, have
the same partition function. -/
theorem Z_closeRight_eq_Z_closeLeft (s : Bool) (T : TangleB L s 1 1) :
    Z τ s (MonoidAlgebra.of K _ T.closeRight) = Z τ (!s) (MonoidAlgebra.of K _ T.closeLeft) := by
  rw [Z_of, Z_of, eval_closeRight, eval_closeLeft, partialTrace_eq_partialTraceLeft]

end PlanarAlgebraB.Tensor
