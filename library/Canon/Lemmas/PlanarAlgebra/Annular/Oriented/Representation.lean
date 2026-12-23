/-
Irreducible representations of every weight from the oriented model.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Oriented.Composite
import Canon.PlanarAlgebra.AnnularTL.Representation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Data.Fintype.Powerset

/-!
# The representations of the oriented model

At the boundary with `2m` points the orientations of flux `2k` span a Hilbert space of dimension
`(2m).choose (m - k)`, and the matrices of weights give a representation of the unshaded category.
For `r ≠ 1` a vector killed by every cap is zero above `k`, so the representation is irreducible
of lowest weight `k`.

## Main definitions

* `AnnularTL.Oriented.rep`: the representation of flux `2k`.

## Main results

* `AnnularTL.Oriented.isIrreducible_rep`, `AnnularTL.Oriented.hasLowestWeight_rep`,
  `AnnularTL.Oriented.finrank_rep`, `AnnularTL.Oriented.map_rotation_rep`.
* `AnnularTL.Oriented.exists_isIrreducible_hasLowestWeight`: at loop values above two there are
  irreducible representations of every lowest weight, with binomial dimensions.
-/

namespace AnnularTL.Oriented

/-- The orientations of a circle with `2m` points of flux `2k`. -/
abbrev State (k m : ℕ) : Type :=
  {f : Fin (2 * m) → Bool // charge f = 2 * (k : ℤ)}

variable {k : ℕ} {r : ℝ}

/-- The matrix of a diagram on the orientations of flux `2k`. -/
noncomputable def stateMatrix (r : ℝ) (k : ℕ) {a b : ℕ} (D : Diagram (2 * a) (2 * b)) :
    Matrix (State k b) (State k a) ℂ :=
  Matrix.of fun g f => (op r D g.1 f.1 : ℂ)

/-- The matrices on the orientations of one flux multiply. -/
theorem stateMatrix_mul (hr : 0 < r) {a b c : ℕ} (E : Diagram (2 * b) (2 * c))
    (D : Diagram (2 * a) (2 * b)) :
    stateMatrix r k E * stateMatrix r k D =
      (loopValue r : ℂ) ^ E.circles D • stateMatrix r k (E.comp D) := by
  ext g f
  have h := congrFun (congrFun (op_mul_op hr E D) g.1) f.1
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [stateMatrix, Matrix.of_apply]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← h, Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  refine (Finset.sum_subtype (Finset.univ.filter fun F => charge F = 2 * (k : ℤ)) (by simp)
    fun F => (op r E g.1 F : ℂ) * (op r D F f.1 : ℂ)).symm.trans ?_
  refine Finset.sum_filter_of_ne fun F _ hF => ?_
  have hne : op r D F f.1 ≠ 0 := fun h0 => hF (by rw [h0, Complex.ofReal_zero, mul_zero])
  exact (charge_eq_of_op_ne_zero hne).trans f.2

/-- The Hilbert representation of the unshaded category on the orientations of flux `2k`. -/
noncomputable def rep (r : ℝ) (hr : 0 < r) (k : ℕ) : UnshadedRep.{0} (loopValue r) where
  space m := EuclideanSpace ℂ (State k m)
  map D := (Matrix.toEuclideanLin (stateMatrix r k D.1)).toContinuousLinearMap
  map_eq_of_looselyEquivalent D D' h := by
    simp only [stateMatrix, op_eq_of_looselyEquivalent h]
  map_id x h := by
    ext v : 1
    have h1 : stateMatrix r k (Diagram.id (2 * x)) = 1 := by
      ext g f
      simp [stateMatrix, op_id, Matrix.one_apply, Subtype.ext_iff, apply_ite Complex.ofReal]
    show Matrix.toEuclideanLin _ v = v
    rw [h1, Matrix.toLpLin_apply, Matrix.one_mulVec]
  map_comp E D h := by
    ext v : 1
    show Matrix.toEuclideanLin (stateMatrix r k E.1)
        (Matrix.toEuclideanLin (stateMatrix r k D.1) v) =
      ((loopValue r : ℂ) ^ E.1.circles D.1) •
        Matrix.toEuclideanLin (stateMatrix r k (E.1.comp D.1)) v
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, stateMatrix_mul hr]
    rw [Matrix.smul_mulVec]
    rfl
  inner_map D h v w := by
    show inner ℂ (Matrix.toEuclideanLin _ v) w = inner ℂ v (Matrix.toEuclideanLin _ w)
    simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [stateMatrix, Matrix.of_apply, op_adjoint, Matrix.transpose_apply,
      Complex.conj_ofReal]
    ring

/-- The spaces are finite-dimensional. -/
theorem isFiniteDimensional_rep (hr : 0 < r) : (rep r hr k).IsFiniteDimensional :=
  fun m => inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ (State k m)))

/-- The flux is the number of points less twice the number of curves crossing towards the hole. -/
theorem charge_eq {n : ℕ} (f : Fin n → Bool) :
    charge f = n - 2 * ((Finset.univ.filter fun i => f i = false).card : ℤ) := by
  rw [charge, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (by simp : ∑ _i : Fin n, (1 : ℤ) = n)
  cases f i <;> simp

/-- Turning a circle keeps the flux. -/
theorem charge_comp_rotIndex {n : ℕ} (f : Fin n → Bool) (c : ℤ) :
    charge (f ∘ rotIndex c) = charge f := by
  let e : Fin n ≃ Fin n := ⟨rotIndex c, rotIndex (-c),
    fun i => by rw [rotIndex_rotIndex, add_neg_cancel, rotIndex_zero],
    fun i => by rw [rotIndex_rotIndex, neg_add_cancel, rotIndex_zero]⟩
  exact Fintype.sum_equiv e _ _ fun i => rfl

/-- An orientation with flux strictly between `-n` and `n` has two neighbouring points, crossed
away from the hole and then towards it. -/
theorem exists_neighbours {n : ℕ} (f : Fin n → Bool) (h₁ : -(n : ℤ) < charge f)
    (h₂ : charge f < n) : ∃ i, f i = true ∧ f (rotIndex 1 i) = false := by
  by_contra hne
  push Not at hne
  rw [charge_eq] at h₁ h₂
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i = true := by
    by_contra hall
    push Not at hall
    rw [Finset.filter_true_of_mem (fun i _ => Bool.eq_false_iff.2 (hall i))] at h₁
    simp at h₁
    omega
  have hall : ∀ c : ℕ, f (rotIndex c i₀) = true := by
    intro c
    induction c with
    | zero => simpa [rotIndex_zero] using hi₀
    | succ c ih =>
      have := hne _ ih
      rw [rotIndex_rotIndex] at this
      simpa using this
  have hall' : ∀ j, f j = true := fun j => by
    have e : rotIndex (((j.val + (n - i₀.val) : ℕ)) : ℤ) i₀ = j := by
      have hn := i₀.isLt
      rw [rotIndex, show (Point.shift _ (((0 : ℤ), i₀) : Point n)) = (1, j) from
        Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos]; omega)]
    rw [← e]
    exact hall _
  rw [Finset.filter_false_of_mem (fun i _ => by simp [hall' i])] at h₂
  simp at h₂

/-- For `r > 1`, a vector above the lowest weight that every cap kills is zero. -/
theorem eq_zero_of_forall_cap (hr₁ : 1 < r) {j : ℕ} (hkj : k ≤ j)
    (v : EuclideanSpace ℂ (State k (j + 1)))
    (hv : ∀ a : ℤ, Matrix.toEuclideanLin
      (stateMatrix r k (a := j + 1) (b := j) ((Diagram.lastCap (2 * j)).shiftInner a)) v = 0) :
    v = 0 := by
  have hr : r ≠ 0 := by linarith
  by_contra hne
  obtain ⟨f₀, -⟩ : ∃ f₀, v f₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (PiLp.ext hall)
  obtain ⟨f, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun f => ‖v f‖)
    ⟨f₀, Finset.mem_univ _⟩
  obtain ⟨F₀, hF₀, hfF₀⟩ :
      ∃ F₀ : Fin (2 * j + 2) → Bool, charge F₀ = 2 * (k : ℤ) ∧ F₀ = f.1 := ⟨f.1, f.2, rfl⟩
  obtain ⟨i, hi, hi'⟩ := exists_neighbours F₀ (by omega) (by omega)
  set a : ℤ := (2 * j : ℕ) - (i.val : ℤ) with ha
  set G : Fin (2 * j + 2) → Bool := F₀ ∘ rotIndex (-a) with hG
  have hpen : rotIndex (-a) (penIndex (2 * j)) = i := by
    rw [rotIndex, show (Point.shift (-a) (((0 : ℤ), penIndex (2 * j)) : Point (2 * j + 2))) =
      (0, i) from Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos, ha])]
  have hGt : G (penIndex (2 * j)) = true := by rw [hG, Function.comp_apply, hpen, hi]
  have hGf : G (ultIndex (2 * j)) = false := by
    have e : ultIndex (2 * j) = rotIndex 1 (penIndex (2 * j)) := by
      rw [rotIndex, show (Point.shift 1 (((0 : ℤ), penIndex (2 * j)) : Point (2 * j + 2))) =
        (0, ultIndex (2 * j)) from Point.pos_injective (by rw [Point.pos_shift]; simp [Point.pos])]
    rw [hG, Function.comp_apply, e, rotIndex_rotIndex, add_comm (1 : ℤ) (-a),
      ← rotIndex_rotIndex, hpen, hi']
  have hGpair : G = pair (G ∘ Fin.castAdd 2) true := by
    conv_lhs => rw [eq_pair (F := G) (by simp [hGt, hGf]), hGt]
  have hcharge : ∀ b, charge (pair (G ∘ Fin.castAdd 2) b) = charge (G ∘ Fin.castAdd 2) := by
    intro b
    rw [charge, sum_addTwo, pair_penIndex, pair_ultIndex]
    simp only [charge, show ∀ i : Fin (2 * j), pair (G ∘ Fin.castAdd 2) b (i.castAdd 2) =
      (G ∘ Fin.castAdd 2) i from fun i => congrFun (pair_castAdd _ b) i]
    cases b <;> simp
  have hg : charge (G ∘ Fin.castAdd 2) = 2 * (k : ℤ) := by
    rw [← hcharge true, ← hGpair, hG, charge_comp_rotIndex]
    exact hF₀
  let f' : State k (j + 1) := ⟨pair (G ∘ Fin.castAdd 2) false ∘ rotIndex a,
    (charge_comp_rotIndex _ a).trans ((hcharge false).trans hg)⟩
  have hback : ∀ (F : Fin (2 * j + 2) → Bool) (b : ℤ), (F ∘ rotIndex b) ∘ rotIndex (-b) = F :=
    fun F b => funext fun x => by
      rw [Function.comp_apply, Function.comp_apply, rotIndex_rotIndex, neg_add_cancel,
        rotIndex_zero]
  have hback' : ∀ (F : Fin (2 * j + 2) → Bool) (b : ℤ), (F ∘ rotIndex (-b)) ∘ rotIndex b = F :=
    fun F b => by simpa using hback F (-b)
  have hff' : f ≠ f' := fun e => by
    have h := congrArg (fun F : State k (j + 1) =>
      ((F.1 : Fin (2 * j + 2) → Bool) ∘ rotIndex (-a)) (penIndex (2 * j))) e
    simp only [f', hback, pair_penIndex] at h
    rw [← hfF₀, show (F₀ ∘ rotIndex (-a)) (penIndex (2 * j)) = true from hGt] at h
    simp at h
  have h := congrArg (fun w : EuclideanSpace ℂ (State k j) => w ⟨G ∘ Fin.castAdd 2, hg⟩) (hv a)
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.zero_apply] at h
  rw [Fintype.sum_eq_add f f' hff' fun F hF => ?_] at h
  · have h1 : (stateMatrix r k (a := j + 1) (b := j) ((Diagram.lastCap (2 * j)).shiftInner a))
        ⟨G ∘ Fin.castAdd 2, hg⟩ f = (r ^ (2 : ℤ) : ℝ) := by
      show ((op r ((Diagram.lastCap (2 * j)).shiftInner a) _ f.1 : ℝ) : ℂ) = _
      rw [← hfF₀, op_shiftInner, op_lastCap_apply r hr, ← hG, if_pos rfl, capWeight, hGt, hGf]
      simp
    have h2 : (stateMatrix r k (a := j + 1) (b := j) ((Diagram.lastCap (2 * j)).shiftInner a))
        ⟨G ∘ Fin.castAdd 2, hg⟩ f' = (r ^ (-2 : ℤ) : ℝ) := by
      show ((op r ((Diagram.lastCap (2 * j)).shiftInner a) _ f'.1 : ℝ) : ℂ) = _
      rw [op_shiftInner, op_lastCap_apply r hr]
      simp only [f', hback, pair_castAdd, if_true, capWeight, pair_penIndex, pair_ultIndex]
      simp
    rw [h1, h2, add_eq_zero_iff_eq_neg] at h
    have hnorm := congrArg norm h
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (zpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (zpow_nonneg (by linarith) _)] at hnorm
    have hlt : r ^ (-2 : ℤ) < r ^ (2 : ℤ) := zpow_lt_zpow_right₀ hr₁ (by norm_num)
    have hle : r ^ (-2 : ℤ) * ‖v f'‖ ≤ r ^ (-2 : ℤ) * ‖v f‖ :=
      mul_le_mul_of_nonneg_left (hmax f' (Finset.mem_univ _)) (zpow_nonneg (by linarith) _)
    have hvf : ‖v f‖ = 0 := by
      by_contra h0
      have := mul_lt_mul_of_pos_right hlt (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      linarith
    refine hne (PiLp.ext fun F => ?_)
    have := hmax F (Finset.mem_univ _)
    rw [hvf] at this
    exact norm_le_zero_iff.1 this
  · show ((op r ((Diagram.lastCap (2 * j)).shiftInner a) _ F.1 : ℝ) : ℂ) * _ = 0
    rw [op_shiftInner, op_lastCap_apply r hr]
    split_ifs with hF'
    · rw [capWeight, if_neg, Complex.ofReal_zero, zero_mul]
      intro hd
      have he := eq_pair hd
      rw [← hF'] at he
      rcases hb : (F.1 ∘ rotIndex (-a)) (penIndex (2 * j)) with _ | _
      · refine hF.2 (Subtype.ext ?_)
        rw [hb] at he
        exact (hback' F.1 a).symm.trans (congrArg (· ∘ rotIndex a) he)
      · refine hF.1 (Subtype.ext ?_)
        rw [hb, ← hGpair] at he
        exact (hback' F.1 a).symm.trans
          ((congrArg (· ∘ rotIndex a) he).trans ((hback' F₀ a).trans hfF₀))
    · simp

/-- At the lowest weight there is one orientation: every curve crosses away from the hole. -/
theorem state_subsingleton (k : ℕ) : Subsingleton (State k k) := by
  refine ⟨fun f g => Subtype.ext (funext fun i => ?_)⟩
  have key : ∀ F : State k k, F.1 i = true := by
    intro F
    have h := F.2
    rw [charge_eq] at h
    by_contra hi
    have : 0 < (Finset.univ.filter fun x => F.1 x = false).card :=
      Finset.card_pos.2 ⟨i, by simpa using hi⟩
    omega
  rw [key f, key g]

/-- There is an orientation at the lowest weight. -/
instance (k : ℕ) : Nonempty (State k k) :=
  ⟨⟨fun _ => true, by simp [charge]⟩⟩

/-- Below the lowest weight there is no orientation. -/
theorem state_isEmpty {m : ℕ} (h : m < k) : IsEmpty (State k m) :=
  ⟨fun f => by have := f.2; rw [charge_eq] at this; omega⟩

/-- The representation has lowest weight `k`. -/
theorem hasLowestWeight_rep (hr : 0 < r) : (rep r hr k).HasLowestWeight k := by
  refine ⟨⟨k, rfl, ?_⟩, fun x hx => ?_⟩
  · show Nontrivial (EuclideanSpace ℂ (State k k))
    obtain ⟨f⟩ := (inferInstance : Nonempty (State k k))
    exact nontrivial_of_ne (EuclideanSpace.single f (1 : ℂ)) 0 fun h => by
      simpa using congrArg (fun w : EuclideanSpace ℂ (State k k) => w f) h
  · have := state_isEmpty (k := k) (m := x) (by simp only [unshadedSize] at hx; omega)
    show Subsingleton (EuclideanSpace ℂ (State k x))
    exact ⟨fun v w => PiLp.ext fun f => isEmptyElim f⟩

/-- Rotations act trivially at the lowest weight. -/
theorem map_rotation_rep (hr : 0 < r) (c : ℤ) (v : (rep r hr k).space k) :
    (rep r hr k).map ⟨Diagram.rotation (2 * k) c, trivial⟩ v = v := by
  have := state_subsingleton k
  have h1 : stateMatrix r k (Diagram.rotation (2 * k) c) = 1 := by
    ext g f
    rw [Subsingleton.elim g f, stateMatrix, Matrix.of_apply, op_rotation_apply, Matrix.one_apply_eq,
      if_pos, Complex.ofReal_one]
    exact congrArg Subtype.val (Subsingleton.elim f
      ⟨f.1 ∘ rotIndex (-c), (charge_comp_rotIndex _ _).trans f.2⟩)
  show Matrix.toEuclideanLin (stateMatrix r k (Diagram.rotation (2 * k) c)) v = v
  rw [h1]
  exact (Matrix.toLpLin_apply 2 2 _ _).trans (by rw [Matrix.one_mulVec]; rfl)

/-- An invariant family that is zero at the lowest weight is zero. -/
theorem eq_bot_of_eq_bot (hr₁ : 1 < r) (hr : 0 < r)
    (W : ∀ m, Submodule ℂ ((rep r hr k).space m)) (hW : (rep r hr k).IsInvariantFamily W)
    (hk : W k = ⊥) : ∀ m, W m = ⊥ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases lt_trichotomy m k with h | rfl | h
    · have := state_isEmpty (k := k) h
      rw [Submodule.eq_bot_iff]
      intro v _
      exact PiLp.ext fun f => isEmptyElim (α := State k m) f
    · exact hk
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [Submodule.eq_bot_iff]
      intro v hv
      refine eq_zero_of_forall_cap hr₁ (by omega) v fun a => ?_
      have := hW.2 (j + 1) j ⟨(Diagram.lastCap (2 * j)).shiftInner a, trivial⟩ v hv
      rw [ih j (Nat.lt_succ_self j), Submodule.mem_bot] at this
      exact this

/-- For `r > 1` the representation is irreducible. -/
theorem isIrreducible_rep (hr₁ : 1 < r) (hr : 0 < r) : (rep r hr k).IsIrreducible := by
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨⟨x, -, hn⟩, -⟩ := hasLowestWeight_rep (k := k) hr
    exact ⟨x, hn⟩
  by_cases hk : W k = ⊥
  · exact Or.inl (eq_bot_of_eq_bot hr₁ hr W hW hk)
  right
  have hfd := isFiniteDimensional_rep (k := k) hr
  have hperp : (rep r hr k).IsInvariantFamily fun m => (W m)ᗮ := by
    refine ⟨fun m => (W m).isClosed_orthogonal, fun x y D v hv w hw => ?_⟩
    have h := hW.2 y x ⟨D.1.adjoint, trivial⟩ w hw
    rw [inner_eq_zero_symm, (rep r hr k).inner_map D trivial]
    exact Submodule.inner_left_of_mem_orthogonal h hv
  have hk' : (W k)ᗮ = ⊥ := by
    have := hfd k
    rw [Submodule.orthogonal_eq_bot_iff]
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hk
    have := state_subsingleton k
    rw [eq_top_iff]
    intro w _
    change EuclideanSpace ℂ (State k k) at v w
    obtain ⟨f⟩ := (inferInstance : Nonempty (State k k))
    have hvf : v f ≠ 0 := fun h0 => hv0 (PiLp.ext fun g => by rw [Subsingleton.elim g f, h0]; rfl)
    have hwv : w = (w f / v f) • v := PiLp.ext fun g => by
      rw [Subsingleton.elim g f]
      show w f = (w f / v f) * v f
      rw [div_mul_cancel₀ _ hvf]
    rw [hwv]
    exact (W k).smul_mem _ hv
  intro m
  have := hfd m
  exact Submodule.orthogonal_eq_bot_iff.1 (eq_bot_of_eq_bot hr₁ hr _ hperp hk' m)

/-- The dimensions are binomial coefficients. -/
theorem finrank_rep (hr : 0 < r) {m : ℕ} (hkm : k ≤ m) :
    Module.finrank ℂ ((rep r hr k).space m) = (2 * m).choose (m - k) := by
  show Module.finrank ℂ (EuclideanSpace ℂ (State k m)) = _
  rw [finrank_euclideanSpace]
  calc Fintype.card (State k m)
      = Fintype.card {A : Finset (Fin (2 * m)) // A.card = m - k} := by
        refine Fintype.card_congr
          { toFun := fun f => ⟨Finset.univ.filter fun i => f.1 i = false, by
              have := f.2; rw [charge_eq] at this; omega⟩
            invFun := fun A => ⟨fun i => decide (i ∉ A.1), by
              rw [charge_eq, show (Finset.univ.filter fun i => decide (i ∉ A.1) = false) = A.1 by
                ext i; simp, A.2]
              omega⟩
            left_inv := fun f => Subtype.ext (funext fun i => by simp)
            right_inv := fun A => Subtype.ext (by ext i; simp) }
    _ = (2 * m).choose (m - k) := by rw [Fintype.card_finset_len, Fintype.card_fin]

/-- A loop value above two is that of a parameter above one. -/
theorem exists_loopValue_eq {δ : ℝ} (hδ : 2 < δ) : ∃ r : ℝ, 1 < r ∧ loopValue r = δ := by
  set q : ℝ := (δ + Real.sqrt (δ ^ 2 - 4)) / 2 with hq
  have hd : (0 : ℝ) < δ ^ 2 - 4 := by nlinarith
  have hq1 : 1 < q := by
    have := Real.sqrt_nonneg (δ ^ 2 - 4)
    rw [hq]
    linarith
  have hsum : q * q - δ * q + 1 = 0 := by
    rw [hq]
    linear_combination (1 / 4 : ℝ) * Real.mul_self_sqrt hd.le
  refine ⟨Real.sqrt (Real.sqrt q), ?_, ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by
      rw [one_pow]
      exact Real.lt_sqrt_of_sq_lt (by simpa using hq1))
  · have h4 : Real.sqrt (Real.sqrt q) ^ 4 = q := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
        Real.sq_sqrt (by linarith)]
    rw [loopValue, zpow_neg, zpow_ofNat, h4]
    field_simp
    linarith

/-- At a loop value above two there is, for every `k`, an irreducible representation of the
unshaded category of lowest weight `k` whose spaces at `2m` points, `m ≥ k`, have dimensions
`(2m).choose (m - k)`. -/
theorem exists_isIrreducible_hasLowestWeight {δ : ℝ} (hδ : 2 < δ) (k : ℕ) :
    ∃ V : UnshadedRep.{0} δ, V.IsFiniteDimensional ∧ V.IsIrreducible ∧
      V.HasLowestWeight k ∧
        ∀ m, k ≤ m → Module.finrank ℂ (V.space m) = (2 * m).choose (m - k) := by
  obtain ⟨r, hr₁, rfl⟩ := exists_loopValue_eq hδ
  have hr : 0 < r := by linarith
  exact ⟨rep r hr k, isFiniteDimensional_rep hr, isIrreducible_rep hr₁ hr, hasLowestWeight_rep hr,
    fun m hm => finrank_rep hr hm⟩

end AnnularTL.Oriented
