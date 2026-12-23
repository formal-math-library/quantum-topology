/-
The term of order zero of the sum of the derivative and the codifferential in a moving frame.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.ParallelFrame

/-!
# The connection of a moving frame

For a field `L` of frames of `ℝⁿ` there are, at each point, skew maps `Ω v` and a symmetric
bilinear `Γ` with `∂ᵥ L + Γ v ∘ L = L ∘ Ω v`.  The term of order zero of the sum of the derivative
and the codifferential read in the frame is then minus the Clifford multiplication by the frame
composed with the action of `Ω` on forms, and the derivative of the symbol is the commutator with
this action minus the contraction with `Γ`.

## Main definitions

* `FormCoeff.derivation A`: the derivation of forms that extends the transpose of `A`.

## Main results

* `FormCoeff.fderiv_pull_id`: it is the derivative of the pullback at the identity.
* `FormCoeff.star_derivation`: for skew maps it commutes with the star.
* `FormCoeff.exists_connection`: the connection of a frame; `FormCoeff.fderiv_symbol` and
  `FormCoeff.zeroTerm_eq`: the two formulas.
-/

open Module Finset
open scoped RealInnerProductSpace Topology

noncomputable section

namespace FormCoeff

variable {n : ℕ}

/-- The derivation of forms of all degrees that extends the transpose of a linear map. -/
def derivation (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Coeff n →L[ℝ] Coeff n :=
  ∑ k, ∑ l, A (stdBasis n k) l • (wedge k).comp (contraction l)

/-- The derivation at a form. -/
theorem derivation_apply (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (u : Coeff n) :
    derivation A u = ∑ k, ∑ l, A (stdBasis n k) l • wedge k (contraction l u) := by
  simp [derivation]

/-- A derivation and a wedge. -/
theorem derivation_wedge (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : Fin n) (u : Coeff n) :
    derivation A (wedge a u) =
      wedge a (derivation A u) + ∑ k, A (stdBasis n k) a • wedge k u := by
  simp only [derivation_apply, map_sum, map_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ∀ l, A (stdBasis n k) l • wedge k (contraction l (wedge a u)) =
      A (stdBasis n k) l • wedge a (wedge k (contraction l u)) +
        if a = l then A (stdBasis n k) l • wedge k u else 0 := fun l => by
    rw [eq_sub_of_add_eq' (wedge_contraction_add a l u), map_sub,
      eq_neg_of_add_eq_zero_left (wedge_wedge_add k a (contraction l u))]
    split_ifs <;> simp [add_comm]
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ a)]

/-- A derivation and a contraction. -/
theorem derivation_contraction (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : Fin n) (u : Coeff n) :
    derivation A (contraction a u) =
      contraction a (derivation A u) - ∑ l, A (stdBasis n a) l • contraction l u := by
  have h : ∀ k l, A (stdBasis n k) l • wedge k (contraction l (contraction a u)) =
      A (stdBasis n k) l • contraction a (wedge k (contraction l u)) -
        if k = a then A (stdBasis n k) l • contraction l u else 0 := fun k l => by
    rw [eq_neg_of_add_eq_zero_left (contraction_contraction_add l a u), map_neg,
      eq_sub_of_add_eq (wedge_contraction_add k a (contraction l u))]
    split_ifs <;> simp [smul_sub]
  simp only [derivation_apply, map_sum, map_smul, h, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (γ := Fin n) (f := fun k l =>
    if k = a then A (stdBasis n k) l • contraction l u else 0)]
  simp

/-- A derivation kills the form of degree zero. -/
theorem derivation_monomial_empty (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    derivation A (algCoeff (monomial ∅)) = 0 := by
  have h : ∀ l : Fin n, contraction l (algCoeff (monomial ∅)) = 0 := fun l => by
    ext S
    simp [contraction_apply, algCoeff_monomial]
  simp [derivation_apply, h]

/-- **The derivative of the pullback at the identity is the derivation.** -/
theorem fderiv_pull_id (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ pull (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) A = derivation A := by
  set I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  have hp : ∀ u : Coeff n, HasFDerivAt (fun L => pull L u)
      ((ContinuousLinearMap.apply ℝ (Coeff n) u).comp (fderiv ℝ pull I)) I := fun u =>
    (ContinuousLinearMap.apply ℝ (Coeff n) u).hasFDerivAt.comp I
      (((contDiff_pull (n := n)).differentiable (by simp)).differentiableAt.hasFDerivAt)
  suffices h : ∀ S : Finset (Fin n), fderiv ℝ pull I A (algCoeff (monomial S)) =
      derivation A (algCoeff (monomial S)) by
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ S, v S • algCoeff (monomial S) := by
      ext T
      simp [algCoeff_monomial, Pi.single_apply]
    rw [hv]
    simp only [map_sum, map_smul, h]
  intro S
  induction S using Finset.induction_on_min with
  | empty =>
    have h0 : (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
        pull L (algCoeff (monomial ∅))) = fun _ => algCoeff (1 : FormAlgebra n) := funext fun L => by
      show algCoeff (ExteriorAlgebra.map L.toLinearMap.dualMap
        (ofCoeff (algCoeff (monomial ∅)))) = _
      rw [ofCoeff_algCoeff, monomial_empty, map_one]
    have h := hp (algCoeff (monomial ∅))
    rw [h0] at h
    rw [derivation_monomial_empty]
    exact congrArg (· A) (h.unique (hasFDerivAt_const _ I))
  | insert a S h ih =>
    set w : Coeff n := algCoeff (monomial S)
    have hins : algCoeff (monomial (insert a S)) = wedge a w := by
      rw [monomial_insert h, algCoeff_covector_mul]
    have hfun : (fun L => pull L (algCoeff (monomial (insert a S)))) =
        fun L => ∑ k, L (stdBasis n k) a • wedge k (pull L w) := funext fun L => by
      rw [hins, pull_wedge]
    have hd : HasFDerivAt (fun L => ∑ k, L (stdBasis n k) a • wedge k (pull L w)) _ I :=
      HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ =>
        (((EuclideanSpace.proj (𝕜 := ℝ) a).comp (ContinuousLinearMap.apply ℝ
          (EuclideanSpace ℝ (Fin n)) (stdBasis n k))).hasFDerivAt (x := I)).smul
            ((wedge k).hasFDerivAt.comp I (hp w))
    have hu := congrArg (fun K => K A) ((hfun ▸ hp (algCoeff (monomial (insert a S)))).unique hd)
    have hid : pull I w = w := pull_id w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, _root_.sum_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hid] at hu
    rw [hu, hins, derivation_wedge, Finset.sum_add_distrib]
    congr 1
    rw [← ih]
    simp [I, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]

/-- The derivation of a skew map is skew. -/
theorem inner_derivation_left {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, A (stdBasis n i) j = -A (stdBasis n j) i) (u v : Coeff n) :
    ⟪derivation A u, v⟫ = -⟪u, derivation A v⟫ := by
  have hc : ∀ (l : Fin n) (x y : Coeff n), ⟪contraction l x, y⟫ = ⟪x, wedge l y⟫ := fun l x y => by
    rw [real_inner_comm, ← inner_wedge_left, real_inner_comm]
  simp only [derivation_apply, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, inner_wedge_left, hc, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← hc k u]
  have h := hA l k
  simp only [stdBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h ⊢
  rw [h, neg_mul]

/-- A skew derivation annihilates the top coefficient of a product. -/
theorem wedgeTop_derivation {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, A (stdBasis n i) j = -A (stdBasis n j) i) (u v : Coeff n) :
    wedgeTop (derivation A u) v + wedgeTop u (derivation A v) = 0 := by
  set I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) with hI
  set M := LinearMap.toMatrix (stdBasis n) (stdBasis n) A.toLinearMap with hM
  have hMT : M.transpose = -M := by
    ext i j
    have h := hA i j
    simp only [stdBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    simp [hM, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
    exact h
  have hdet : ∀ t : ℝ, (I + t • A).det = (1 + t • M).det := fun t => by
    show LinearMap.det _ = _
    rw [← LinearMap.det_toMatrix (stdBasis n)]
    congr 1
    rw [show ((I + t • A : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = LinearMap.id + t • A.toLinearMap from rfl,
      map_add, map_smul, LinearMap.toMatrix_id]
  have heven : ∀ t : ℝ, (I + -t • A).det = (I + t • A).det := fun t => by
    rw [hdet, hdet, ← Matrix.det_transpose (1 + t • M), Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_smul, hMT, smul_neg, neg_smul]
  have hline : HasDerivAt (fun t : ℝ => I + t • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add I
  have hp : ∀ w : Coeff n, HasDerivAt (fun t : ℝ => pull (I + t • A) w) (derivation A w) 0 :=
    fun w => by
      have h := ((((contDiff_pull (n := n)).differentiable (by simp)).differentiableAt.hasFDerivAt
        (x := I)).comp_hasDerivAt_of_eq (0 : ℝ) hline (by rw [zero_smul ℝ A, add_zero]))
      rw [fderiv_pull_id] at h
      simpa using h.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have hg : HasDerivAt (fun t : ℝ => wedgeTop (pull (I + t • A) u) (pull (I + t • A) v))
      (wedgeTop (derivation A u) v + wedgeTop u (derivation A v)) 0 := by
    have h := HasDerivAt.inner ℝ (hp u) (starInv.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hp v))
    simp only [wedgeTop_eq_inner]
    simp only [zero_smul ℝ A, add_zero, hI, pull_id, Function.comp_def] at h
    simpa [hI, add_comm] using h
  have hg' := hg
  rw [show (fun t : ℝ => wedgeTop (pull (I + t • A) u) (pull (I + t • A) v)) =
      fun t => wedgeTop (pull (I + -t • A) u) (pull (I + -t • A) v) from funext fun t => by
    rw [wedgeTop_pull, wedgeTop_pull, heven]] at hg'
  have hn := (hg.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm)
  have := hg'.unique hn
  linarith

/-- The star is inverted by `FormCoeff.starInv` from the right. -/
theorem star_starInv (u : Coeff n) : star (starInv u) = u := by
  ext S
  simp [starInv_apply, star_apply, ← mul_assoc, starSign_mul_self]

/-- **A skew derivation commutes with the star.** -/
theorem star_derivation {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, A (stdBasis n i) j = -A (stdBasis n j) i) (v : Coeff n) :
    derivation A (star v) = star (derivation A v) := by
  have h : starInv (derivation A (star v)) = derivation A v := ext_inner_left ℝ fun u => by
    rw [← wedgeTop_eq_inner, eq_neg_of_add_eq_zero_right (wedgeTop_derivation hA u (star v)),
      wedgeTop_star, inner_derivation_left hA, neg_neg]
  rw [← h, star_starInv]

/-- A skew derivation and Clifford multiplication. -/
theorem derivation_clifford {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : ∀ i j, A (stdBasis n i) j = -A (stdBasis n j) i) (a : Fin n) (u : Coeff n) :
    derivation A (clifford a u) =
      clifford a (derivation A u) + ∑ k, A (stdBasis n k) a • clifford k u := by
  simp only [clifford, sub_apply, map_sub, derivation_wedge, derivation_contraction, hA a,
    neg_smul, Finset.sum_neg_distrib, smul_sub, Finset.sum_sub_distrib]
  abel

/-- The derivative of the inverse frame applied to the frame. -/
theorem fderiv_inverse_apply
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hL : DifferentiableAt ℝ L z) (hi : (L z).IsInvertible)
    (v x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => (L y).inverse) z v (L z x) = -(L z).inverse (fderiv ℝ L z v x) := by
  have hJd : DifferentiableAt ℝ (fun y => (L y).inverse) z :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp z hL
  have hev : (fun y => (L y).inverse (L y x)) =ᶠ[𝓝 z] fun _ => x :=
    (hL.continuousAt.eventually (ContinuousLinearEquiv.isOpen.eventually_mem hi)).mono
      fun y (hy : (L y).IsInvertible) => hy.inverse_apply_self x
  have h := congrArg (fun K => K v) (((hJd.hasFDerivAt.clm_apply
    (hL.hasFDerivAt.clm_apply (hasFDerivAt_const x z))).unique
      ((hasFDerivAt_const x z).congr_of_eventuallyEq hev)))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

/-- **The connection of a frame**: skew maps `Ω v` and a symmetric `Γ` with
`∂ᵥ L + Γ v ∘ L = L ∘ Ω v`; in the frame the torsion of the connection `Ω` vanishes. -/
theorem exists_connection
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hL : DifferentiableAt ℝ L z) (hi : (L z).IsInvertible) :
    ∃ Ω Γ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ v i j, Ω v (stdBasis n i) j = -Ω v (stdBasis n j) i) ∧ (∀ v w, Γ v w = Γ w v) ∧
      (∀ v x, fderiv ℝ L z v x + Γ v (L z x) = L z (Ω v x)) ∧
      ∀ k j l,
        fderiv ℝ (fun y => (L y).inverse) z (L z (stdBasis n k)) (L z (stdBasis n j)) l +
            Ω (L z (stdBasis n k)) (stdBasis n j) l =
          fderiv ℝ (fun y => (L y).inverse) z (L z (stdBasis n j)) (L z (stdBasis n k)) l +
            Ω (L z (stdBasis n j)) (stdBasis n k) l := by
  set e := stdBasis n
  set J := (L z).inverse
  have hJL : ∀ x, J (L z x) = x := hi.inverse_apply_self
  have hLJ : ∀ x, L z (J x) = x := hi.self_apply_inverse
  set A : Fin n → Fin n → Fin n → ℝ := fun k j l =>
    fderiv ℝ (fun y => (L y).inverse) z (L z (e k)) (L z (e j)) l with hA
  set c : Fin n → Fin n → Fin n → ℝ := fun k j l =>
    (1 / 2 : ℝ) * (-(A k j l - A j k l) + (A j l k - A l j k) - (A l k j - A k l j)) with hc
  let Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (∑ k, ∑ j, ∑ l, c k j l • (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
      ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (e l))).comp J
  have hΩ : ∀ v j l, Ω v (e j) l = ∑ k, J v k * c k j l := fun v j l => by
    simp [Ω, e, Pi.single_apply, mul_comm]
  have hsym : ∀ k j l, A k j l + Ω (L z (e k)) (e j) l = A j k l + Ω (L z (e j)) (e k) l :=
    fun k j l => by
      have he : ∀ k i : Fin n, e k i = if i = k then 1 else 0 := fun k i => by simp [e]
      rw [hΩ, hΩ, hJL, hJL]
      simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc]
      ring
  let Γ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) :=
    (((ContinuousLinearMap.compL ℝ _ _ _ (L z)).comp Ω - fderiv ℝ L z).flip.comp J).flip
  have hΓ : ∀ v x, Γ v (L z x) = L z (Ω v x) - fderiv ℝ L z v x := fun v x => by simp [Γ, hJL]
  have hb : ∀ k j, Γ (L z (e k)) (L z (e j)) = Γ (L z (e j)) (L z (e k)) := fun k j => by
    have hd : ∀ a b, -fderiv ℝ L z (L z (e a)) (e b) =
        L z (fderiv ℝ (fun y => (L y).inverse) z (L z (e a)) (L z (e b))) := fun a b => by
      rw [fderiv_inverse_apply hL hi, map_neg, hLJ]
    rw [hΓ, hΓ, sub_eq_add_neg, sub_eq_add_neg, hd, hd, ← map_add, ← map_add]
    congr 1
    ext l
    simp only [PiLp.add_apply]
    linarith [hsym k j l]
  refine ⟨Ω, Γ, fun v i j => ?_, fun v w => ?_, fun v x => by rw [hΓ]; abel, hsym⟩
  · rw [hΩ, hΩ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [hc]; ring
  · rw [← hLJ v, ← hLJ w]
    generalize J v = x
    generalize J w = y
    rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [hb b a, smul_comm]

/-- **The derivative of the symbol in a frame.** -/
theorem fderiv_symbol
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hL : DifferentiableAt ℝ L z)
    {Ω Γ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hskew : ∀ v i j, Ω v (stdBasis n i) j = -Ω v (stdBasis n j) i)
    (hrel : ∀ v x, fderiv ℝ L z v x + Γ v (L z x) = L z (Ω v x))
    (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y => ∑ k, L y (stdBasis n k) i • clifford k) z v =
      (derivation (Ω v)).comp (∑ k, L z (stdBasis n k) i • clifford k) -
        (∑ k, L z (stdBasis n k) i • clifford k).comp (derivation (Ω v)) -
        ∑ m, Γ v (stdBasis n m) i • ∑ k, L z (stdBasis n k) m • clifford k := by
  set e := stdBasis n
  have hd : HasFDerivAt (fun y => ∑ k, L y (e k) i • clifford k)
      (∑ k, ((EuclideanSpace.proj i).comp ((fderiv ℝ L z).flip (e k))).smulRight (clifford k)) z :=
    HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun k _ =>
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
        (hL.hasFDerivAt.clm_apply (hasFDerivAt_const (e k) z))).congr_fderiv (by ext; simp)
        ).smul_const (clifford k)
  have hdL : ∀ k, fderiv ℝ L z v (e k) i =
      (∑ j, Ω v (e k) j * L z (e j) i) - ∑ m, L z (e k) m * Γ v (e m) i := fun k => by
    rw [eq_sub_of_add_eq (hrel v (e k))]
    conv_lhs => rw [← e.sum_repr (Ω v (e k)), ← e.sum_repr (L z (e k))]
    simp [map_sum, e]
  rw [hd.fderiv]
  refine ContinuousLinearMap.ext fun u => ?_
  have hc : derivation (Ω v) ((∑ k, L z (e k) i • clifford k) u) -
      (∑ k, L z (e k) i • clifford k) (derivation (Ω v) u) =
        ∑ k, ∑ j, (Ω v (e k) j * L z (e j) i) • clifford k u := by
    simp only [_root_.sum_apply, smul_apply, map_sum, map_smul, derivation_clifford (hskew v),
      smul_add, Finset.sum_add_distrib, add_sub_cancel_left, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have hm : (∑ m, Γ v (e m) i • ∑ k, L z (e k) m • clifford k) u =
      ∑ k, ∑ m, (L z (e k) m * Γ v (e m) i) • clifford k u := by
    simp only [_root_.sum_apply, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [sub_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hc, hm,
    ← Finset.sum_sub_distrib, _root_.sum_apply, _root_.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul, ← hdL]
  rfl

/-- The term of order zero of the derivative of forms in a frame is minus the wedges composed with
a connection without torsion. -/
theorem sum_pull_wedge_fderiv
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hL : DifferentiableAt ℝ L z) (hi : (L z).IsInvertible)
    {Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsym : ∀ k j l,
        fderiv ℝ (fun y => (L y).inverse) z (L z (stdBasis n k)) (L z (stdBasis n j)) l +
            Ω (L z (stdBasis n k)) (stdBasis n j) l =
          fderiv ℝ (fun y => (L y).inverse) z (L z (stdBasis n j)) (L z (stdBasis n k)) l +
            Ω (L z (stdBasis n j)) (stdBasis n k) l) (u : Coeff n) :
    (∑ i, (pull (L z)).comp ((wedge i).comp
        (fderiv ℝ (fun y => pull (L y).inverse) z (stdBasis n i)))) u =
      -∑ k, wedge k (derivation (Ω (L z (stdBasis n k))) u) := by
  set e := stdBasis n
  set J := fun y => (L y).inverse
  have hJd : DifferentiableAt ℝ J z :=
    ((hi.contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp z hL
  have hJL : (J z).comp (L z) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext hi.inverse_apply_self
  have hLJ : (L z).comp (J z) = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext hi.self_apply_inverse
  have hc : HasFDerivAt (fun y => (J y).comp (L z)) _ z :=
    hJd.hasFDerivAt.clm_comp (hasFDerivAt_const (L z) z)
  have hK := (((contDiff_pull (n := n)).differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := (J z).comp (L z))).comp z hc
  have hP : ∀ v w, fderiv ℝ (fun y => pull (J y)) z v w =
      pull (J z) (derivation ((fderiv ℝ J z v).comp (L z)) w) := fun v w => by
    have hfun : (fun y => pull (J y)) = fun y => (pull (J z)).comp
        (pull ((J y).comp (L z))) := funext fun y => ContinuousLinearMap.ext fun w => by
      rw [ContinuousLinearMap.comp_apply, pull_pull, ContinuousLinearMap.comp_assoc, hLJ,
        ContinuousLinearMap.comp_id]
    have hd : HasFDerivAt (fun y => (pull (J z)).comp (pull ((J y).comp (L z)))) _ z :=
      (hasFDerivAt_const (pull (J z)) z).clm_comp hK
    rw [hfun, hd.fderiv, hJL]
    simp [fderiv_pull_id]
  let G : EuclideanSpace ℝ (Fin n) →L[ℝ] Coeff n := ∑ k, ∑ l,
    ((EuclideanSpace.proj (𝕜 := ℝ) l).comp ((fderiv ℝ J z).flip (L z (e k)))).smulRight
      (wedge k (contraction l u))
  have hG : ∀ v, derivation ((fderiv ℝ J z v).comp (L z)) u = G v := fun v => by
    simp [G, derivation_apply, e]
  have h1 : (∑ i, (pull (L z)).comp ((wedge i).comp (fderiv ℝ (fun y => pull (J y)) z (e i)))) u =
      ∑ k, wedge k (G (L z (e k))) := by
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, hP, pull_wedge, pull_pull, hJL,
      pull_id, hG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_rhs => rw [← e.sum_repr (L z (e k)), map_sum, map_sum]
    simp only [map_smul]
    rfl
  rw [h1, eq_neg_iff_add_eq_zero]
  simp only [← hG, derivation_apply, ← Finset.sum_add_distrib, ← add_smul, map_sum,
    map_smul, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_eq_zero fun l _ => sum_wedge_wedge_eq_zero (fun k j => hsym k j l) _

/-- **The term of order zero in a frame** of the sum of the derivative and the codifferential is
minus the symbol composed with the action of a connection without torsion. -/
theorem zeroTerm_eq
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hL : DifferentiableAt ℝ L z) (hi : (L z).IsInvertible)
    {Ω : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hskew : ∀ v i j, Ω v (stdBasis n i) j = -Ω v (stdBasis n j) i)
    (hsym : ∀ k j l,
        fderiv ℝ (fun y => (L y).inverse) z (L z (stdBasis n k)) (L z (stdBasis n j)) l +
            Ω (L z (stdBasis n k)) (stdBasis n j) l =
          fderiv ℝ (fun y => (L y).inverse) z (L z (stdBasis n j)) (L z (stdBasis n k)) l +
            Ω (L z (stdBasis n j)) (stdBasis n k) l) :
    (∑ i, (pull (L z)).comp ((wedge i).comp
        (fderiv ℝ (fun y => pull (L y).inverse) z (stdBasis n i)))) -
      parity.comp (starInv.comp ((∑ i, (pull (L z)).comp ((wedge i).comp
        (fderiv ℝ (fun y => pull (L y).inverse) z (stdBasis n i)))).comp star)) =
      -∑ i, (∑ k, L z (stdBasis n k) i • clifford k).comp (derivation (Ω (stdBasis n i))) := by
  set e := stdBasis n
  refine ContinuousLinearMap.ext fun u => ?_
  let G : EuclideanSpace ℝ (Fin n) →L[ℝ] Coeff n := ∑ k, ∑ l,
    ((EuclideanSpace.proj (𝕜 := ℝ) l).comp (Ω.flip (e k))).smulRight (wedge k (contraction l u))
  have hG : ∀ v, derivation (Ω v) u = G v := fun v => by simp [G, derivation_apply, e]
  have h5 : ∀ k, ∑ i, L z (e k) i • clifford k (derivation (Ω (e i)) u) =
      clifford k (derivation (Ω (L z (e k))) u) := fun k => by
    simp only [hG]
    conv_rhs => rw [← e.sum_repr (L z (e k)), map_sum, map_sum]
    simp only [map_smul]
    rfl
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, sum_pull_wedge_fderiv hL hi hsym,
    sum_pull_wedge_fderiv hL hi hsym, map_neg, map_neg, map_sum, map_sum, neg_apply,
    _root_.sum_apply]
  simp only [star_derivation (hskew _), ← contraction_eq, ContinuousLinearMap.comp_apply,
    _root_.sum_apply, smul_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => h5 k]
  simp only [clifford, sub_apply, Finset.sum_sub_distrib]
  abel

end FormCoeff

end
