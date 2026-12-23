/-
The Ricci identity for covariant tensors in local coordinates.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Lemmas.Riemannian.CurvatureTensor

/-!
# The Ricci identity

Let `g` be a metric in coordinates on `ℝⁿ` and `S` a covariant tensor field, given by its
components. This file writes out the second covariant derivative of `S` and proves the Ricci
identity
`∇_a ∇_b S_{i₁…iₘ} − ∇_b ∇_a S_{i₁…iₘ} = − ∑ₛ ∑ₗ (R(∂_a, ∂_b) ∂_{iₛ})ˡ S_{i₁…l…iₘ}`, with `l` in the
place of `iₛ`.

* `Published3.Riemannian.covariantDerivative_covariantDerivative`: the second derivative;
* `Published3.Riemannian.covariantDerivative_covariantDerivative_sub`: the Ricci identity.
-/

namespace Published3.Riemannian

open _root_.Riemannian

variable {n m : ℕ}

/-- The partial derivative `∂_a f` of a function on `ℝⁿ`. -/
noncomputable def coordDeriv (a : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f y (EuclideanSpace.single a 1)

/-- The Christoffel symbol `Γᵏ_{ij}` of the metric `g`, a function of the point. -/
noncomputable def christoffelComponent
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i j k : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  christoffel g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) k

/-- Among the terms `Gᵏ_{iₛ} Hˡ_{iₜ} S_{…k…l…}` in which two indices are changed one after the
other, those in which the two places differ are symmetric in `G` and `H`. -/
theorem sum_sum_update_sub (G H : Fin n → Fin n → ℝ) (J : Fin m → Fin n)
    (S : (Fin m → Fin n) → ℝ) :
    (∑ s, ∑ k, G (J s) k * ∑ t, ∑ l, H (Function.update J s k t) l *
        S (Function.update (Function.update J s k) t l)) -
      (∑ s, ∑ k, H (J s) k * ∑ t, ∑ l, G (Function.update J s k t) l *
        S (Function.update (Function.update J s k) t l)) =
    ∑ s, ∑ l, (∑ k, (G (J s) k * H k l - H (J s) k * G k l)) * S (Function.update J s l) := by
  have key : ∀ G H : Fin n → Fin n → ℝ,
      (∑ s, ∑ k, G (J s) k * ∑ t, ∑ l, H (Function.update J s k t) l *
        S (Function.update (Function.update J s k) t l)) =
      (∑ s, ∑ l, (∑ k, G (J s) k * H k l) * S (Function.update J s l)) +
      ∑ s, ∑ t ∈ Finset.univ.erase s, ∑ k, ∑ l, G (J s) k * H (J t) l *
        S (Function.update (Function.update J s k) t l) := by
    intro G H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h : ∀ k, G (J s) k * ∑ t, ∑ l, H (Function.update J s k t) l *
        S (Function.update (Function.update J s k) t l) =
        (∑ l, G (J s) k * H k l * S (Function.update J s l)) +
        ∑ t ∈ Finset.univ.erase s, ∑ l, G (J s) k * H (J t) l *
          S (Function.update (Function.update J s k) t l) := by
      intro k
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Function.update_self, Function.update_idem, mul_assoc]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase ht), mul_assoc]
    rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_add_distrib, Finset.sum_comm,
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ.erase s)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
  have sym : (∑ s, ∑ t ∈ Finset.univ.erase s, ∑ k, ∑ l, G (J s) k * H (J t) l *
        S (Function.update (Function.update J s k) t l)) =
      ∑ s, ∑ t ∈ Finset.univ.erase s, ∑ k, ∑ l, H (J s) k * G (J t) l *
        S (Function.update (Function.update J s k) t l) := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun s => Finset.univ.erase s)]
    · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      rw [Function.update_comm (Finset.ne_of_mem_erase hs)]
      ring
    · intro x y
      simp [eq_comm]
  rw [key G H, key H G, sym, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sub_mul, ← Finset.sum_sub_distrib]

variable
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {S : CovariantTensor n m} {y : EuclideanSpace ℝ (Fin n)}

/-- The covariant derivative `∇_b S_J`, written out. -/
theorem covariantDerivative_cons (b : Fin n) (J : Fin m → Fin n) :
    covariantDerivative g S (Fin.cons b J) = fun z => coordDeriv b (S J) z -
      ∑ s, ∑ k, christoffelComponent g b (J s) k z * S (Function.update J s k) z := by
  funext z
  simp only [covariantDerivative, Fin.tail_cons, Fin.cons_zero]
  rfl

/-- The partial derivative `∂_a (∇_b S_J)`. -/
theorem coordDeriv_covariantDerivative
    (hΓ : ∀ i j k, DifferentiableAt ℝ (christoffelComponent g i j k) y)
    (hS : ∀ J, ContDiffAt ℝ 2 (S J) y) (a b : Fin n) (J : Fin m → Fin n) :
    coordDeriv a (covariantDerivative g S (Fin.cons b J)) y =
      fderiv ℝ (fderiv ℝ (S J)) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        ∑ s, ∑ k, (coordDeriv a (christoffelComponent g b (J s) k) y *
            S (Function.update J s k) y +
          christoffelComponent g b (J s) k y * coordDeriv a (S (Function.update J s k)) y) := by
  have hd : ∀ J, DifferentiableAt ℝ (S J) y := fun J => (hS J).differentiableAt (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (S J)) y :=
    ((hS J).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : HasFDerivAt (coordDeriv b (S J))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).comp
        (fderiv ℝ (fderiv ℝ (S J)) y)) y :=
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))).hasFDerivAt
      (x := fderiv ℝ (S J) y)).comp y hdd.hasFDerivAt
  have h2 : ∀ s k, HasFDerivAt (fun z => christoffelComponent g b (J s) k z *
      S (Function.update J s k) z) _ y := fun s k =>
    (hΓ b (J s) k).hasFDerivAt.mul (hd (Function.update J s k)).hasFDerivAt
  have h3 := h1.fun_sub (HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) =>
    HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => h2 s k)
  rw [covariantDerivative_cons, coordDeriv, h3.fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    sum_apply, add_apply, smul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm, mul_comm (S _ y)]
  rfl

/-- The second covariant derivative `∇_a ∇_b S_J`, written out. -/
theorem covariantDerivative_covariantDerivative
    (hΓ : ∀ i j k, DifferentiableAt ℝ (christoffelComponent g i j k) y)
    (hS : ∀ J, ContDiffAt ℝ 2 (S J) y) (a b : Fin n) (J : Fin m → Fin n) :
    covariantDerivative g (covariantDerivative g S) (Fin.cons a (Fin.cons b J)) y =
      fderiv ℝ (fderiv ℝ (S J)) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        (∑ s, ∑ k, coordDeriv a (christoffelComponent g b (J s) k) y *
          S (Function.update J s k) y) -
        (∑ k, christoffelComponent g a b k y * covariantDerivative g S (Fin.cons k J) y) -
        ((∑ s, ∑ k, christoffelComponent g b (J s) k y *
            coordDeriv a (S (Function.update J s k)) y) +
          ∑ s, ∑ k, christoffelComponent g a (J s) k y *
            coordDeriv b (S (Function.update J s k)) y) +
        ∑ s, ∑ k, christoffelComponent g a (J s) k y *
          ∑ t, ∑ l, christoffelComponent g b (Function.update J s k t) l y *
            S (Function.update (Function.update J s k) t l) y := by
  have h0 : covariantDerivative g (covariantDerivative g S) (Fin.cons a (Fin.cons b J)) y =
      coordDeriv a (covariantDerivative g S (Fin.cons b J)) y -
      ((∑ k, christoffelComponent g a b k y * covariantDerivative g S (Fin.cons k J) y) +
        ∑ s, ∑ k, christoffelComponent g a (J s) k y *
          covariantDerivative g S (Fin.cons b (Function.update J s k)) y) := by
    rw [covariantDerivative_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
      Fin.cons_update]
  rw [h0, coordDeriv_covariantDerivative hΓ hS]
  simp only [covariantDerivative_cons b, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The Ricci identity in terms of the Christoffel symbols. -/
theorem covariantDerivative_covariantDerivative_sub_eq
    (hsymm : ∀ i j k, christoffelComponent g i j k y = christoffelComponent g j i k y)
    (hΓ : ∀ i j k, DifferentiableAt ℝ (christoffelComponent g i j k) y)
    (hS : ∀ J, ContDiffAt ℝ 2 (S J) y) (a b : Fin n) (J : Fin m → Fin n) :
    covariantDerivative g (covariantDerivative g S) (Fin.cons a (Fin.cons b J)) y -
        covariantDerivative g (covariantDerivative g S) (Fin.cons b (Fin.cons a J)) y =
      -∑ s, ∑ l, (coordDeriv a (christoffelComponent g b (J s) l) y -
          coordDeriv b (christoffelComponent g a (J s) l) y +
        ∑ k, (christoffelComponent g b (J s) k y * christoffelComponent g a k l y -
          christoffelComponent g a (J s) k y * christoffelComponent g b k l y)) *
        S (Function.update J s l) y := by
  have hsym2 : fderiv ℝ (fderiv ℝ (S J)) y (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) =
      fderiv ℝ (fderiv ℝ (S J)) y (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) :=
    ((hS J).isSymmSndFDerivAt (by simp)) _ _
  have halg := sum_sum_update_sub (fun j k => christoffelComponent g a j k y)
    (fun j k => christoffelComponent g b j k y) J (fun I => S I y)
  have hΓ0 : (∑ k, christoffelComponent g b a k y * covariantDerivative g S (Fin.cons k J) y) =
      ∑ k, christoffelComponent g a b k y * covariantDerivative g S (Fin.cons k J) y :=
    Finset.sum_congr rfl fun k _ => by rw [hsymm b a k]
  have hright : (-∑ s, ∑ l, (coordDeriv a (christoffelComponent g b (J s) l) y -
          coordDeriv b (christoffelComponent g a (J s) l) y +
        ∑ k, (christoffelComponent g b (J s) k y * christoffelComponent g a k l y -
          christoffelComponent g a (J s) k y * christoffelComponent g b k l y)) *
        S (Function.update J s l) y) =
      -(∑ s, ∑ l, coordDeriv a (christoffelComponent g b (J s) l) y *
          S (Function.update J s l) y) +
        (∑ s, ∑ l, coordDeriv b (christoffelComponent g a (J s) l) y *
          S (Function.update J s l) y) +
        ∑ s, ∑ l, (∑ k, (christoffelComponent g a (J s) k y * christoffelComponent g b k l y -
          christoffelComponent g b (J s) k y * christoffelComponent g a k l y)) *
        S (Function.update J s l) y := by
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.sum_sub_distrib]
    ring
  rw [covariantDerivative_covariantDerivative hΓ hS, covariantDerivative_covariantDerivative hΓ hS,
    hsym2, hΓ0, hright, ← halg]
  ring

/-- **The Ricci identity** for a covariant tensor field: the difference of the second covariant
derivatives in two orders is minus the action of the curvature tensor on the indices. -/
theorem covariantDerivative_covariantDerivative_sub {U : Set (EuclideanSpace ℝ (Fin n))}
    (hg : IsMetricOn g U) (hy : y ∈ U) (hS : ∀ J, ContDiffAt ℝ 2 (S J) y) (a b : Fin n)
    (J : Fin m → Fin n) :
    covariantDerivative g (covariantDerivative g S) (Fin.cons a (Fin.cons b J)) y -
        covariantDerivative g (covariantDerivative g S) (Fin.cons b (Fin.cons a J)) y =
      -∑ s, ∑ l, curvature g y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
        (EuclideanSpace.single (J s) 1) l * S (Function.update J s l) y := by
  have hd : ∀ u v, DifferentiableAt ℝ (fun z => christoffel g z u v) y := fun u v =>
    ((hg.differentiableAt_christoffelCLM hy).clm_apply (differentiableAt_const u)).clm_apply
      (differentiableAt_const v)
  have hk : ∀ i j k, HasFDerivAt (christoffelComponent g i j k)
      ((EuclideanSpace.proj k).comp (fderiv ℝ (fun z => christoffel g z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y)) y := fun i j k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp y (hd _ _).hasFDerivAt
  have hlin : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) (l : Fin n),
      christoffel g y (EuclideanSpace.single i 1) v l =
        ∑ k, v k * christoffelComponent g i k l y := by
    intro i v l
    have hv : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, ← christoffelCLM_apply, map_sum]
    simp [christoffelComponent]
  have hp : ∀ (l : Fin n) (v : EuclideanSpace ℝ (Fin n)), EuclideanSpace.proj (𝕜 := ℝ) l v = v l :=
    fun _ _ => rfl
  rw [covariantDerivative_covariantDerivative_sub_eq
    (fun i j k => by rw [christoffelComponent, christoffelComponent, christoffel_comm hg.symm])
    (fun i j k => (hk _ _ k).differentiableAt) hS]
  congr 1
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [coordDeriv, coordDeriv, (hk _ _ l).fderiv, (hk _ _ l).fderiv, curvature]
  simp only [PiLp.add_apply, PiLp.sub_apply]
  rw [hlin a, hlin b, Finset.sum_sub_distrib]
  simp only [ContinuousLinearMap.comp_apply, hp]
  simp only [christoffelComponent]
  ring

end Published3.Riemannian
