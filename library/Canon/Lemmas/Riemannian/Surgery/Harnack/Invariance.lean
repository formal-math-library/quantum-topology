/-
The Harnack tensor under changes of coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.CompNaturality
import Canon.Lemmas.Riemannian.Surgery.Harnack.Components

/-!
# The Harnack tensor is a tensor

Let one map pull the metrics of one Ricci flow in coordinates back to those of another at all
times.

* `Riemannian.Coord.spaceTimeJac`: the Jacobian matrix, fixing the vector of time.
* `Riemannian.Coord.harnack_pullback`, `spaceTimeForm_pullback`: the transformation laws.
-/

open scoped ContDiff Topology
open Set Function Finset Filter

namespace TensorCalc

variable {κ : Type*} [Fintype κ]

/-- The pull-back of a four-tensor by a matrix. -/
def pullQuad (J : κ → κ → ℝ) (T : κ → κ → κ → κ → ℝ) (b c p q : κ) : ℝ :=
  ∑ b', ∑ c', ∑ p', ∑ q', J b' b * J c' c * J p' p * J q' q * T b' c' p' q'

/-- The push-forward of a matrix by a matrix. -/
def pushMat (J U : κ → κ → ℝ) (b c : κ) : ℝ := ∑ i, ∑ j, J b i * J c j * U i j

theorem pushMat_antisymm (J : κ → κ → ℝ) {U : κ → κ → ℝ} (hU : ∀ b c, U b c = -U c b) (b c : κ) :
    pushMat J U b c = -pushMat J U c b := by
  simp only [pushMat, ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hU j i]; ring

theorem quadForm_pullQuad (J : κ → κ → ℝ) (T : κ → κ → κ → κ → ℝ) (U : κ → κ → ℝ) :
    quadForm (pullQuad J T) U = quadForm T (pushMat J U) := by
  calc quadForm (pullQuad J T) U
      = ∑ b, ∑ c, ∑ p, ∑ q, ∑ b', ∑ c', ∑ p', ∑ q',
          T b' c' p' q' * (J b' b * J c' c * U b c) * (J q' q * J p' p * U q p) := by
        simp only [quadForm, pullQuad, sum_mul]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun p _ =>
          sum_congr rfl fun q _ => sum_congr rfl fun b' _ => sum_congr rfl fun c' _ =>
          sum_congr rfl fun p' _ => sum_congr rfl fun q' _ => by ring
    _ = _ := by
        rw [sum_four_comm]
        simp only [quadForm, pushMat, mul_sum, sum_mul]
        exact sum_congr rfl fun b' _ => sum_congr rfl fun c' _ => sum_congr rfl fun p' _ =>
          sum_congr rfl fun q' _ => by
            refine ((sum_congr rfl fun b _ => sum_comm).trans sum_comm).trans ?_
            refine ((sum_congr rfl fun p _ => sum_congr rfl fun b _ => sum_comm).trans
              ((sum_congr rfl fun p _ => sum_comm).trans sum_comm)).trans ?_
            rfl

/-- A matrix with a left inverse pushes onto every antisymmetric matrix. -/
theorem exists_pushMat_eq [DecidableEq κ] {J : κ → κ → ℝ} {K : κ → κ → ℝ}
    (hJK : ∀ a c, ∑ b, J a b * K b c = if a = c then 1 else 0) {V : κ → κ → ℝ}
    (hV : ∀ b c, V b c = -V c b) :
    ∃ U : κ → κ → ℝ, (∀ b c, U b c = -U c b) ∧ pushMat J U = V := by
  refine ⟨pushMat K V, fun b c => pushMat_antisymm K hV b c, funext fun a => funext fun c => ?_⟩
  calc pushMat J (pushMat K V) a c = ∑ x : κ × κ, ∑ y : κ × κ,
        J a x.1 * J c x.2 * (K x.1 y.1 * K x.2 y.2 * V y.1 y.2) := by
        simp only [pushMat, Fintype.sum_prod_type, mul_sum]
    _ = ∑ y : κ × κ, (∑ i, J a i * K i y.1) * (∑ j, J c j * K j y.2) * V y.1 y.2 := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_mul_sum, sum_mul, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = V a c := by simp [hJK, Fintype.sum_prod_type]

theorem wedge_pullback (J k k' : κ → κ → ℝ)
    (h : ∀ b c, k b c = ∑ p, ∑ q, J p b * J q c * k' p q) (b c p q : κ) :
    wedge k k b c p q = pullQuad J (wedge k' k') b c p q := by
  have e : ∀ b c p q, k b q * k c p =
      ∑ b', ∑ c', ∑ p', ∑ q', J b' b * J c' c * J p' p * J q' q * (k' b' q' * k' c' p') := by
    intro b c p q
    rw [h b q, h c p, sum_mul_sum]
    refine sum_congr rfl fun b' _ => sum_congr rfl fun c' _ => ?_
    rw [sum_mul_sum, sum_comm]
    exact sum_congr rfl fun p' _ => sum_congr rfl fun q' _ => by ring
  rw [wedge, e b c p q, e b c q p]
  simp only [pullQuad, wedge, mul_sub, sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun b' _ => sum_congr rfl fun c' _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p' _ => sum_congr rfl fun q' _ => by ring

end TensorCalc

open TensorCalc

namespace Riemannian

namespace Coord

variable {n : ℕ} {G G' : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
  {V V' : Set (Space n)} {τ : Space n → Space n} {t : ℝ} {y : Space n}

/-- The Jacobian matrix on space-time of a map of space. -/
noncomputable def spaceTimeJac (τ : Space n → Space n) (y : Space n) :
    Option (Fin n) → Option (Fin n) → ℝ
  | some l, some i => jac τ l i y
  | none, none => 1
  | _, _ => 0

/-- A sum over index triples is a threefold sum. -/
theorem sum_triple (F : (Fin 3 → Fin n) → ℝ) : ∑ b, F b = ∑ i, ∑ j, ∑ k, F ![i, j, k] := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

/-- The Jacobian on space-time has an inverse. -/
theorem exists_inverse_spaceTimeJac {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hm : IsMetricOn m V) (hy : y ∈ V) (hp : PullsBackNear m m' τ y) :
    ∃ K : Option (Fin n) → Option (Fin n) → ℝ, ∀ a c,
      ∑ b, spaceTimeJac τ y a b * K b c = if a = c then 1 else 0 := by
  let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ τ y).toLinearMap
    (injective_fderiv_of_pullsBack hm hy hp)
  let K : Option (Fin n) → Option (Fin n) → ℝ := fun a b => match a, b with
    | some i, some c => L.symm (vec c) i
    | none, none => 1
    | _, _ => 0
  refine ⟨K, ?_⟩
  rintro (_ | a) (_ | c) <;> simp [Fintype.sum_option, spaceTimeJac, K]
  calc ∑ b, jac τ a b y * L.symm (vec c) b = fderiv ℝ τ y (L.symm (vec c)) a := by
        conv_rhs => rw [← sum_smul_vec (L.symm (vec c))]
        simp [jac, mul_comm]
    _ = vec c a := congrArg (fun v : Space n => v a) (L.apply_symm_apply (vec c))
    _ = _ := by simp [vec]

/-- **The transformation law of the form of space-time.** -/
theorem spaceTimeForm_pullback {m m' : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
    (hp : PullsBackNear m m' τ y) (b c : Option (Fin n)) :
    spaceTimeForm m y b c = ∑ p, ∑ q, spaceTimeJac τ y p b * spaceTimeJac τ y q c *
      spaceTimeForm m' (τ y) p q := by
  rcases b with _ | i <;> rcases c with _ | j <;>
    simp [Fintype.sum_option, spaceTimeJac, spaceTimeForm]
  let F : Space n →ₗ[ℝ] Space n →ₗ[ℝ] ℝ := bilinLM (m' (τ y))
  rw [show gram m y i j = F (fderiv ℝ τ y (vec i)) (fderiv ℝ τ y (vec j)) from hp.self_of_nhds _ _,
    apply_apply_eq_sum_jac]
  rfl

variable (hG : IsFlowOn G I V) (hG' : IsFlowOn G' I V') (hI : I.OrdConnected) (hI' : I.Nontrivial)
  (ht : t ∈ I) (hy : y ∈ V) (hy' : τ y ∈ V') (hτ : ContDiffAt ℝ 3 τ y)
  (hp : ∀ s ∈ I, PullsBackNear (G s) (G' s) τ y)

include hG hG' hy hy' hτ hp in
theorem ric_pullback {s : ℝ} (hs : s ∈ I) (i j : Fin n) :
    ric (G s) i j y = ∑ p, ∑ q, jac τ p i y * jac τ q j y * ric (G' s) p q (τ y) := by
  have h := (compPullsBack_ricComp (hG.isMetricOn s) (hG'.isMetricOn s) hy hy' hτ
    (hp s hs)).self_of_nhds ![i, j]
  rw [sum_pair] at h
  simpa [ricComp, Fin.prod_univ_two] using h

include hG hG' hy hy' hτ hp ht in
theorem ricciCurl_pullback (j k l : Fin n) :
    ricciCurl (G t) j k l y = ∑ a, ∑ b, ∑ c,
      jac τ a j y * jac τ b k y * jac τ c l y * ricciCurl (G' t) a b c (τ y) := by
  have h : ∀ u v w, cov (G t) (ricComp (G t)) ![u, v, w] y = ∑ a, ∑ b, ∑ c,
      jac τ a u y * jac τ b v y * jac τ c w y * cov (G' t) (ricComp (G' t)) ![a, b, c] (τ y) := by
    intro u v w
    have h := ((compPullsBack_ricComp (hG.isMetricOn t) (hG'.isMetricOn t) hy hy' hτ
      (hp t ht)).cov (hG.isMetricOn t) (hG'.isMetricOn t) hy hy' (hτ.of_le (by norm_num)) (hp t ht)
      (contDiffOn_ricComp (hG'.isMetricOn t))).self_of_nhds ![u, v, w]
    rw [sum_triple] at h
    simpa [Fin.prod_univ_three] using h
  simp only [ricciCurl, h, mul_sub, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  · rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring

include hG hG' hy hy' hτ hp ht in
theorem hess_scal_pullback (i j : Fin n) :
    hess (G t) (scal (G t)) i j y =
      ∑ p, ∑ q, jac τ p i y * jac τ q j y * hess (G' t) (scal (G' t)) p q (τ y) := by
  have e : ∀ (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (i j : Fin n) z,
      cov g (cov g (fun (_ : Fin 0 → Fin n) w => scal g w)) ![i, j] z = hess g (scal g) i j z := by
    intro g i j z
    have e0 : ∀ j : Fin n, cov g (fun (_ : Fin 0 → Fin n) w => scal g w) (fun _ => j) =
        pd j (scal g) := fun j => funext fun w => by simp [Coord.cov]
    have e1 : ∀ l : Fin n, Function.update (fun _ : Fin 1 => j) 0 l = fun _ => l := fun l => by
      funext u
      fin_cases u
      rfl
    rw [Coord.cov]
    simp [Fin.tail_def, e1, e0, hess, cov1]
  have h0 : CompPullsBack τ (fun (_ : Fin 0 → Fin n) w => scal (G t) w)
      (fun (_ : Fin 0 → Fin n) w => scal (G' t) w) y := by
    filter_upwards [(hG.isMetricOn t).isOpen.mem_nhds hy,
      hτ.continuousAt ((hG'.isMetricOn t).isOpen.mem_nhds hy'), hτ.eventually (by simp),
      (hp t ht).eventually_nhds] with z hz hz' hτz hpz a
    simp [scal_pullback (hG.isMetricOn t) (hG'.isMetricOn t) hz hz' hτz hpz]
  have h1 := h0.cov (hG.isMetricOn t) (hG'.isMetricOn t) hy hy' (hτ.of_le (by norm_num)) (hp t ht)
    fun _ => contDiffOn_scal (hG'.isMetricOn t)
  have h2 := (h1.cov (hG.isMetricOn t) (hG'.isMetricOn t) hy hy' (hτ.of_le (by norm_num)) (hp t ht)
    (contDiffOn_cov (hG'.isMetricOn t) fun _ => contDiffOn_scal (hG'.isMetricOn t))).self_of_nhds
      ![i, j]
  rw [sum_pair] at h2
  simpa [e, Fin.prod_univ_two] using h2

include hG hG' hI hI' hy hy' hτ hp ht in
theorem harnackTimeBlock_pullback (i j : Fin n) :
    harnackTimeBlock G I t i j y =
      ∑ p, ∑ q, jac τ p i y * jac τ q j y * harnackTimeBlock G' I t p q (τ y) := by
  have hu : UniqueDiffWithinAt ℝ I t := (hG.isMetricFamilyOn hI hI').uniqueDiffWithinAt ht
  have h1 : derivWithin (fun s => ric (G s) i j y) I t = ∑ p, ∑ q, jac τ p i y * jac τ q j y *
      derivWithin (fun s => ric (G' s) p q (τ y)) I t := by
    have hd : ∀ p q, HasDerivWithinAt (fun s => ric (G' s) p q (τ y))
        (derivWithin (fun s => ric (G' s) p q (τ y)) I t) I t := fun p q =>
      ((hG'.hasDerivWithinAt_ric hI hI' ht hy' p q).differentiableWithinAt).hasDerivWithinAt
    have h : HasDerivWithinAt
        (fun s => ∑ p, ∑ q, jac τ p i y * jac τ q j y * ric (G' s) p q (τ y)) _ I t :=
      HasDerivWithinAt.fun_sum fun p _ => HasDerivWithinAt.fun_sum fun q _ =>
        (hd p q).const_mul _
    exact ((h.congr (fun s hs => ric_pullback hG hG' hy hy' hτ hp hs i j)
      (ric_pullback hG hG' hy hy' hτ hp ht i j))).derivWithin hu
  have h2 : ∑ a, (∑ b, ginv (G t) b a y * ric (G t) i b y) * ric (G t) a j y =
      ∑ p, ∑ q, jac τ p i y * jac τ q j y *
        ∑ a, (∑ b, ginv (G' t) b a (τ y) * ric (G' t) p b (τ y)) * ric (G' t) a q (τ y) := by
    have hr : ∀ u v, ric (G t) u v y = ∑ p, ∑ q, jac τ p u y * jac τ q v y * ric (G' t) p q (τ y) :=
      fun u v => ric_pullback hG hG' hy hy' hτ hp ht u v
    let A : Fin n → ℝ := fun q => ∑ p, jac τ p i y * ric (G' t) p q (τ y)
    let B : Fin n → ℝ := fun q => ∑ s, jac τ s j y * ric (G' t) q s (τ y)
    calc _ = ∑ a, ∑ b, ginv (G t) b a y * ((∑ q, A q * jac τ q b y) * ∑ q, B q * jac τ q a y) := by
          refine sum_congr rfl fun a _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun b _ => ?_
          have ha : ric (G t) i b y = ∑ q, A q * jac τ q b y := by
            rw [hr, sum_comm]
            simp only [A, sum_mul]
            exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
          have hb : ric (G t) a j y = ∑ q, B q * jac τ q a y := by
            rw [hr]
            simp only [B, sum_mul]
            exact sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring
          rw [ha, hb]
          ring
      _ = ∑ x : Fin n × Fin n, ∑ z : Fin n × Fin n, A z.1 * B z.2 *
            (ginv (G t) x.2 x.1 y * (jac τ z.1 x.2 y * jac τ z.2 x.1 y)) := by
          simp only [Fintype.sum_prod_type]
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [sum_mul_sum, mul_sum]
          refine sum_congr rfl fun q _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun r _ => by ring
      _ = ∑ q, ∑ r, A q * B r * ginv (G' t) q r (τ y) := by
          rw [sum_comm]
          simp only [Fintype.sum_prod_type]
          refine sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
          rw [← sum_ginv_mul_jac (hG.isMetricOn t) hy (hp t ht) q r, sum_comm]
          simp only [mul_sum]
      _ = _ := by
          simp only [A, B, mul_sum, sum_mul]
          refine ((sum_congr rfl fun q _ => (sum_congr rfl fun r _ => sum_comm).trans
            sum_comm).trans sum_comm).trans ?_
          refine sum_congr rfl fun p _ => ?_
          refine ((sum_congr rfl fun q _ => sum_comm).trans sum_comm).trans ?_
          refine sum_congr rfl fun s _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun r _ => sum_congr rfl fun q _ => by ring
  rw [harnackTimeBlock, h1, h2, hess_scal_pullback hG hG' ht hy hy' hτ hp,
    ric_pullback hG hG' hy hy' hτ hp ht i j]
  simp only [harnackTimeBlock, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    simp only [mul_sub, mul_add, mul_sum]
    simp only [mul_comm, mul_left_comm]

include hG hG' hI hI' hy hy' hτ hp ht in
/-- **The transformation law of the Harnack tensor.** -/
theorem harnack_pullback (b c r s : Option (Fin n)) :
    harnack G I t y b c r s = pullQuad (spaceTimeJac τ y) (harnack G' I t (τ y)) b c r s := by
  have h4 : ∀ i j k l, rmComp (G t) ![i, j, k, l] y = ∑ a, ∑ b, ∑ c, ∑ d,
      jac τ a i y * jac τ b j y * jac τ c k y * jac τ d l y *
        rmComp (G' t) ![a, b, c, d] (τ y) := by
    intro i j k l
    have h := (compPullsBack_rmComp (hG.isMetricOn t) (hG'.isMetricOn t) hy hy' hτ
      (hp t ht)).self_of_nhds ![i, j, k, l]
    rw [sum_quad] at h
    simpa [Fin.prod_univ_four] using h
  have h3 := ricciCurl_pullback hG hG' ht hy hy' hτ hp
  have h2 := harnackTimeBlock_pullback hG hG' hI hI' ht hy hy' hτ hp
  rcases b with _ | i <;> rcases c with _ | j <;> rcases r with _ | k <;> rcases s with _ | l <;>
    simp [pullQuad, Fintype.sum_option, spaceTimeJac, harnack, h4, h3, h2, mul_sum,
      mul_neg, sum_neg_distrib]
  all_goals first
    | (refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_; ring1)
    | (refine (sum_comm.trans (sum_congr rfl fun a _ => sum_comm)).trans
        (sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_); ring1)

end Coord

end Riemannian
