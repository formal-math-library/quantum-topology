import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Lagrangian
import Canon.Lemmas.SymplecticKhovanov.DiagonalPoints.Lines
import Canon.Lemmas.SymplecticKhovanov.DiagonalPoints.Rest

/-!
# The diagonal matrices in the Lagrangian of a matching

A diagonal matrix in a fibre of the slice distributes the eigenvalues to the two coordinates of the
blocks.  Parallel transport keeps this distribution.  When two eigenvalues collide, the matrix
reaches the singular locus if they are in different coordinates.  So a diagonal matrix is in the
Lagrangian of a matching if every arc joins an eigenvalue in the first coordinate to one in the
second.

## Main definition

* `SymplecticKhovanov.HasDiagonal`

## Main results

* `SymplecticKhovanov.HasDiagonal.mem_iff`
* `SymplecticKhovanov.IsDiagonal.mem_iff`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Polynomial FurtherProofs.SeidelSmith
  SeidelSmith.Transport Set
open scoped ContDiff

namespace SymplecticKhovanov

variable {n : ℕ}

/-- The point `y` of the slice is the diagonal matrix with the eigenvalues `a k`, for `k` in `S`, in
the first coordinate of the blocks and the others in the second. -/
def HasDiagonal (S : Finset (Fin (2 * n))) (a : Fin (2 * n) → ℂ) (y : Slice n) : Prop :=
  blockPolynomial y = Matrix.diagonal ![∏ k ∈ S, (X - C (a k)), ∏ k ∈ Sᶜ, (X - C (a k))]

/-- Points of the slice with the same polynomials agree. -/
theorem injective_blockPolynomial : Injective (blockPolynomial (n := n)) := fun y z h => by
  refine Subtype.ext (PiLp.ext fun ⟨i, a, b⟩ => ?_)
  rw [← coeff_tail, ← coeff_tail, sub_right_injective h]

/-- Products of linear factors without a common root are coprime. -/
theorem isCoprime_prod {m : ℕ} {a : Fin m → ℂ} (ha : Injective a) (S : Finset (Fin m)) :
    IsCoprime (∏ k ∈ S, (X - C (a k))) (∏ k ∈ Sᶜ, (X - C (a k))) :=
  IsCoprime.prod_left fun _ hi => IsCoprime.prod_right fun _ hj =>
    pairwise_coprime_X_sub_C ha (ne_of_mem_of_not_mem hi (Finset.mem_compl.1 hj))

/-- The diagonal entries of the polynomial of a matrix are monic of degree `n`. -/
theorem monic_blockPolynomial (y : Slice n) (b : Fin 2) :
    (blockPolynomial y b b).Monic ∧ (blockPolynomial y b b).natDegree = n := by
  have h := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_blockPolynomial_le y b b)
    (by simp [coeff_blockPolynomial])
  exact ⟨by rw [Monic, leadingCoeff, h]; simp [coeff_blockPolynomial], h⟩

/-- Every diagonal matrix distributes its eigenvalues. -/
theorem IsDiagonal.hasDiagonal {a : Fin (2 * n) → ℂ} (ha : Injective a) {y : Slice n}
    (hd : IsDiagonal y) (hy : (blockPolynomial y).det = ∏ k, (X - C (a k))) :
    HasDiagonal (Finset.univ.filter fun k => (blockPolynomial y 0 0).eval (a k) = 0) a y := by
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun k => (blockPolynomial y 0 0).eval (a k) = 0 :=
    ⟨_, rfl⟩
  have h1 : blockPolynomial y 0 1 = 0 ∧ blockPolynomial y 1 0 = 0 := by
    have h2 : ∀ b c, tail y b c = ∑ i : Fin n, monomial (n - 1 - i) (y.1 (i, b, c)) :=
      fun _ _ => rfl
    simp [blockPolynomial, h2, fun i => (hd i).1, fun i => (hd i).2]
  rw [Matrix.det_fin_two, h1.1, zero_mul, sub_zero] at hy
  have hdvd : ∀ (T : Finset (Fin (2 * n))) b, (∀ k ∈ T, (blockPolynomial y b b).eval (a k) = 0) →
      ∏ k ∈ T, (X - C (a k)) ∣ blockPolynomial y b b := fun T b h =>
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => pairwise_coprime_X_sub_C ha hij) fun k hk =>
      dvd_iff_isRoot.2 (h k hk)
  have h2 := hdvd S 0 fun k hk => by simpa [hS] using hk
  have h3 := hdvd Sᶜ 1 fun k hk => by
    have h4 := congrArg (Polynomial.eval (a k)) hy
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ k) (by simp), mul_eq_zero] at h4
    exact h4.resolve_left (by simpa [hS] using hk)
  have hA : ∀ T : Finset (Fin (2 * n)), (∏ k ∈ T, (X - C (a k))).Monic := fun T =>
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hm := monic_blockPolynomial y
  have h4 := natDegree_le_of_dvd h2 (hm 0).1.ne_zero
  have h5 := natDegree_le_of_dvd h3 (hm 1).1.ne_zero
  rw [(hm _).2, natDegree_finsetProd_X_sub_C_eq_card] at h4 h5
  have h6 := S.card_add_card_compl
  rw [Fintype.card_fin] at h6
  rw [← hS, HasDiagonal, ← eq_of_monic_of_dvd_of_natDegree_le (hA S) (hm 0).1 h2 (by
    rw [(hm _).2, natDegree_finsetProd_X_sub_C_eq_card]; omega),
    ← eq_of_monic_of_dvd_of_natDegree_le (hA Sᶜ) (hm 1).1 h3 (by
    rw [(hm _).2, natDegree_finsetProd_X_sub_C_eq_card]; omega)]
  ext1 b c
  fin_cases b <;> fin_cases c <;> simp [h1]

namespace HasDiagonal

variable {S : Finset (Fin (2 * n))} {a : Fin (2 * n) → ℂ} {y : Slice n} (h : HasDiagonal S a y)
include h

theorem isDiagonal : IsDiagonal y := fun i => by
  have h1 : ∀ {a b : Fin 2}, a ≠ b → tail y a b = 0 := fun {a b} hab => by
    have h2 := congrFun (congrFun h a) b
    rw [blockPolynomial, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab,
      Matrix.diagonal_apply_ne _ hab, zero_sub, neg_eq_zero] at h2
    exact h2
  rw [← coeff_tail, ← coeff_tail, h1 zero_ne_one, h1 one_ne_zero, coeff_zero]
  exact ⟨rfl, rfl⟩

theorem card_eq : S.card = n := by
  have h1 := (monic_blockPolynomial y 0).2
  rw [h] at h1
  simpa using h1

theorem det_eq : (blockPolynomial y).det = ∏ k, (X - C (a k)) := by
  rw [h, Matrix.det_diagonal]
  simpa using Finset.prod_mul_prod_compl S fun k => X - C (a k)

theorem isRigid_fibre (ha : Injective a) (h0 : ∑ k, a k = 0) : IsRigid (fibre n a) y where
  mem := (mem_fibre_iff h0 y).2 h.det_eq
  isDiagonal := h.isDiagonal
  tail_eq_zero v hv := tail_eq_zero_of_mem_tangent (g := 1) (by rw [one_mul, one_mul]; exact h)
    (isCoprime_prod ha S) (fun z hz => ((mem_fibre_iff h0 z).1 hz).trans h.det_eq.symm) hv
    fun _ => one_dvd _

end HasDiagonal

/-- **Diagonal matrices move smoothly with their eigenvalues.** -/
theorem exists_hasDiagonal (hn : 1 ≤ n) {S : Finset (Fin (2 * n))} (hS : S.card = n)
    {a : ℝ → Fin (2 * n) → ℂ} (ha : ContDiff ℝ ∞ a) (h0 : ∀ s, ∑ k, a s k = 0) :
    ∃ u : ℝ → Slice n, Differentiable ℝ u ∧ ∀ s, HasDiagonal S (a s) (u s) := by
  choose u hu hu' using fun s => exists_mem_fibre hn (h0 s) hS
  refine ⟨u, ?_, hu'⟩
  obtain ⟨π, hπ⟩ := (sliceDirection n).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have h1 : ∀ p : Fin n × Fin 2 × Fin 2, ContDiff ℝ ∞ fun s => (u s).1 p := fun ⟨i, b, c⟩ => by
    have h2 : ∀ s, (u s).1 (i, b, c) = -(blockPolynomial (u s) b c).coeff (n - 1 - i) := fun s => by
      rw [blockPolynomial, Matrix.sub_apply, coeff_sub, coeff_tail, Matrix.scalar_apply,
        Matrix.diagonal_apply]
      split_ifs <;> simp [coeff_X_pow, show n - 1 - i.val ≠ n by omega]
    simp only [h2, hu']
    fin_cases b <;> fin_cases c
    · exact (contDiff_coeff_prod _ (contDiff_pi.1 ha) _).neg
    · exact contDiff_const.neg
    · exact contDiff_const.neg
    · exact (contDiff_coeff_prod _ (contDiff_pi.1 ha) _).neg
  have h2 : u = fun s => π.toContinuousLinearMap (WithLp.toLp 2 fun p => (u s).1 p) :=
    funext fun s => (LinearMap.congr_fun hπ (u s)).symm
  rw [h2]
  exact ((π.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
    ((contDiff_piLp 2).2 h1)).differentiable (by simp)

section Pair

variable {S : Finset (Fin (2 * (n + 1)))} {d : ℂ} {ν : Fin (2 * n) → ℂ} {y : Slice (n + 1)}

/-- The numbers of the later points in a set, if two points are put in front. -/
def later (S : Finset (Fin (2 * (n + 1)))) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun k => Fin.succ (n := 2 * n + 1) k.succ ∈ S

theorem later_compl : later Sᶜ = (later S)ᶜ := by
  ext k
  simp [later]

theorem prod_later {M : Type*} [CommMonoid M] (f : ℂ → M) (a b : ℂ) (ν : Fin (2 * n) → ℂ) :
    ∏ k ∈ S, f (consPair a b ν k) =
      (if 0 ∈ S then f a else 1) * (if 1 ∈ S then f b else 1) * ∏ k ∈ later S, f (ν k) := by
  rw [later, Finset.prod_filter, ← Finset.univ_inter S, ← Finset.prod_ite_mem, mul_assoc]
  simp only [Finset.univ_inter]
  exact (Fin.prod_univ_succ (n := 2 * n + 1) _).trans (congrArg _ (Fin.prod_univ_succ _))

theorem mem_doubleLocus_iff_eval : y ∈ doubleLocus n d ν ↔
    (blockPolynomial y).det = (X - C d) ^ 2 * ∏ k, (X - C (ν k)) ∧
      ∀ a b, (blockPolynomial y a b).eval d = 0 := by
  rw [doubleLocus, Set.mem_ofPred_eq, two_le_finrank_ker_iff, charpoly_sliceMatrix]

namespace HasDiagonal

/-- A diagonal matrix in a double locus has the two equal eigenvalues in different coordinates. -/
theorem mem_iff_notMem (h : HasDiagonal S (consPair d d ν) y) (hd : ∀ k, d ≠ ν k)
    (hy : y ∈ doubleLocus n d ν) : 0 ∈ S ↔ 1 ∉ S := by
  have h1 : ∀ T : Finset (Fin (2 * n)), ∏ k ∈ T, (d - ν k) ≠ 0 := fun T =>
    Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 (hd k)
  have h2 := (mem_doubleLocus_iff_eval.1 hy).2 0 0
  have h3 := (mem_doubleLocus_iff_eval.1 hy).2 1 1
  rw [h] at h2 h3
  by_cases h4 : 0 ∈ S <;> by_cases h5 : 1 ∈ S <;>
    simp [prod_later fun z => X - C z, h4, h5, eval_prod, h1] at h2 h3 ⊢

theorem eq_diagonal (h : HasDiagonal S (consPair d d ν) y) (hS : 0 ∈ S ↔ 1 ∉ S) :
    blockPolynomial y = Matrix.diagonal ![(X - C d) * ∏ k ∈ later S, (X - C (ν k)),
      (X - C d) * ∏ k ∈ (later S)ᶜ, (X - C (ν k))] := by
  rw [h, prod_later fun z => X - C z, prod_later fun z => X - C z, later_compl]
  simp only [Finset.mem_compl, hS]
  by_cases h1 : 1 ∈ S <;> simp [h1]

theorem isRigid_doubleLocus (h : HasDiagonal S (consPair d d ν) y) (hS : 0 ∈ S ↔ 1 ∉ S)
    (hν : Injective ν) : IsRigid (doubleLocus n d ν) y := by
  have h1 : y ∈ doubleLocus n d ν := by
    refine mem_doubleLocus_iff_eval.2
      ⟨by rw [h.det_eq, prod_consPair fun z => X - C z, sq], fun a b => ?_⟩
    rw [h.eq_diagonal hS]
    fin_cases a <;> fin_cases b <;> simp
  refine ⟨h1, h.isDiagonal, fun v hv => tail_eq_zero_of_mem_tangent (h.eq_diagonal hS)
    (isCoprime_prod hν _) (fun z hz => (mem_doubleLocus_iff_eval.1 hz).1.trans
      (mem_doubleLocus_iff_eval.1 h1).1.symm) hv fun a => dvd_iff_isRoot.2 ?_⟩
  let ℓ : Slice (n + 1) →ₗ[ℂ] ℂ := leval d ∘ₗ Matrix.entryLinearMap ℂ ℂ[X] a a ∘ₗ tail
  have h2 : ∀ z ∈ doubleLocus n d ν, ℓ z = d ^ (n + 1) := fun z hz => by
    have h3 := (mem_doubleLocus_iff_eval.1 hz).2 a a
    rw [blockPolynomial, Matrix.sub_apply, eval_sub, sub_eq_zero] at h3
    exact h3.symm.trans (by simp)
  exact apply_eq_zero_of_mem_tangent (LinearMap.toContinuousLinearMap ℓ).hasFDerivAt
    (fun z hz => (h2 z hz).trans (h2 y h1).symm) hv

theorem extendByZero_eq_iff (h : HasDiagonal S (consPair 0 0 ν) y) (hS : 0 ∈ S ↔ 1 ∉ S)
    {z : Slice n} : extendByZero n z = y ↔ HasDiagonal (later S) ν z := by
  have h1 : ∀ a b, blockPolynomial y a b = X * Matrix.diagonal ![∏ k ∈ later S, (X - C (ν k)),
      ∏ k ∈ (later S)ᶜ, (X - C (ν k))] a b := fun a b => by
    rw [h.eq_diagonal hS]
    fin_cases a <;> fin_cases b <;> simp
  rw [← injective_blockPolynomial.eq_iff, HasDiagonal, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp only [blockPolynomial_extendByZero, h1, mul_right_inj' X_ne_zero]

end HasDiagonal

end Pair

section Step

variable {δ : Fin (n + 1) → ℝ → ℂ} {S : Finset (Fin (2 * (n + 1)))}

/-- The eigenvalues at the beginning of the path of loci. -/
theorem lociParameter_zero (δ : Fin (n + 1) → ℝ → ℂ) :
    lociParameter δ 0 = (0, centred (endpoints fun k => δ k.succ)) := by
  have h1 : (n + 1 : ℂ) ≠ 0 := n.cast_add_one_ne_zero
  have h2 : ∀ c : ℂ, (c + n * c) / (n + 1) = c := fun c => by
    field_simp
    ring
  simp only [lociParameter, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero, h2,
    sub_self]
  rfl

variable (h : IsCrossinglessMatching δ)
include h

/-- The eigenvalues at the end of the collision. -/
theorem centred_collision_one : centred (collision δ 1) =
    consPair (lociParameter δ 1).1 (lociParameter δ 1).1 (lociParameter δ 1).2 := by
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  obtain ⟨v, hv⟩ := hε.straight 0 (left_mem_Icc.2 zero_le_one) 0
  rw [centred_collision hε.pos hv (by simpa using hε.pos), collisionPoints, collisionData]
  simp

/-- A curve of diagonal matrices along the collision begins in the vanishing cycle, carried back, if
it ends in the singular set. -/
theorem mem_vanishing_iff {u : ℝ → Slice (n + 1)} (hu : Differentiable ℝ u)
    (hu' : ∀ s, HasDiagonal S (centred (collision δ s)) (u s)) {s₀ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ < 1)
    {K : Set (Slice (n + 1))} {c σ : ℝ} {U : Slice (n + 1) → ℝ → Slice (n + 1)}
    (hU : IsRescaledTransport (fun r => fibre (n + 1) (collision δ (s₀ * (1 - r)))) c σ U)
    (hc : ∀ y ∈ vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s₀, ‖y‖ ^ 2 / 4 ≤ c) :
    u 0 ∈ (fun y => U y (1 + σ)) '' vanishingSet (fun s => fibre (n + 1) (collision δ s)) K s₀ ↔
      u 1 ∈ K := by
  have hn := Nat.le_add_left 1 n
  have hT := isTameFamily_fibreEquation hn
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  have hβ : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
  have hO : ∀ s ∈ Ico (0 : ℝ) 1, Injective (collision δ s) := fun s hs => injective_collision h hs
  have hR : ∀ s ∈ Ico (0 : ℝ) 1, IsRigid (fibre (n + 1) (collision δ s)) (u s) := fun s hs => by
    rw [← fibre_centred hn]
    exact (hu' s).isRigid_fibre (fun i j hij => hO s hs (by simpa [centred] using hij))
      (sum_centred hn _)
  have hI : ∀ r ∈ Icc (0 : ℝ) 1, s₀ * (1 - r) ∈ Ico (0 : ℝ) 1 := fun r hr =>
    ⟨mul_nonneg h0 (by linarith [hr.2]), by nlinarith [hr.1, hr.2]⟩
  have hd : ∀ s, IsDiagonal (u s) := fun s => (hu' s).isDiagonal
  simp only [← level_fibreEquation hn] at hU hc hR ⊢
  rw [← hT.mem_vanishingSet_iff hβ h1 (fun s hs => hO s ⟨h0.trans hs.1, hs.2⟩) hu.continuous
    (isTransportLine_of_isRigid hu hd (fun s hs => hR s ⟨h0.trans hs.1, hs.2⟩) 0)]
  have key : ∀ v ∈ vanishingSet (fun s => level (fibreEquation (n + 1)) (collision δ s)) K s₀,
      U v (1 + σ) = u 0 ↔ v = u s₀ := fun v hv => by
    have h2 := hT.transport_eq_iff (β := fun r => collision δ (s₀ * (1 - r)))
      (u := fun r => u (s₀ * (1 - r))) (hβ.comp (by fun_prop)) (fun r hr => hO _ (hI r hr)) hU
      (isTransportLine_of_isRigid (hu.comp (by fun_prop)) (fun s => hd _)
        (fun r hr => hR _ (hI r hr)) σ)
      ((hR _ (hI 1 (right_mem_Icc.2 zero_le_one))).isLiouvilleLine univ) (v := v) ?_ (hc v hv)
    · simpa using h2
    · obtain ⟨w, rfl, hw, -⟩ := hv
      simpa using (hw s₀ ⟨le_rfl, h1⟩).1
  exact ⟨fun ⟨v, hv, h2⟩ => (key v hv).1 h2 ▸ hv, fun h2 => ⟨_, h2, (key _ h2).2 rfl⟩⟩

/-- The diagonal matrices to which the Lagrangian of the later arcs is carried. -/
theorem mem_carried_iff {y : Slice (n + 1)} (hy : HasDiagonal S (centred (collision δ 1)) y)
    {L : Set (Slice n)} (hL : L ⊆ fibre n (endpoints fun k => δ k.succ)) {c σ : ℝ}
    {U : Slice (n + 1) → ℝ → Slice (n + 1)} (hU : IsRescaledTransport (lociPath δ) c σ U)
    (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) {p : Prop}
    (hp : ∀ z, HasDiagonal (later S) (centred (endpoints fun k => δ k.succ)) z → (z ∈ L ↔ p)) :
    y ∈ (fun y => U (extendByZero n y) (1 + σ)) '' L ↔ (0 ∈ S ↔ 1 ∉ S) ∧ p := by
  have hL0 : ∀ z ∈ L, extendByZero n z ∈ lociPath δ 0 := fun z hz =>
    (lociPath_zero δ).ge (mem_image_of_mem _ (hL hz))
  have hc' : ∀ z ∈ L, ‖extendByZero n z‖ ^ 2 / 4 ≤ c := fun z hz =>
    (norm_extendByZero z).symm ▸ hc z hz
  rw [centred_collision_one h] at hy
  by_cases hS : 0 ∈ S ↔ 1 ∉ S
  · obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath h
    -- the diagonal matrix is carried along the loci
    obtain ⟨u, hu, hu'⟩ := exists_hasDiagonal (Nat.le_add_left 1 n) hy.card_eq
      (contDiff_consPair hβ.fst hβ.fst hβ.snd) fun s => by
        rw [sum_consPair]
        linear_combination sum_lociParameter δ s
    obtain rfl : u 1 = y := injective_blockPolynomial ((hu' 1).trans hy.symm)
    have hR : ∀ s, IsRigid (level G (lociParameter δ s)) (u s) := fun s => by
      rw [congrFun hlev s]
      exact (hu' s).isRigid_doubleLocus hS (injective_lociParameter h s)
    have key : ∀ z ∈ L, U (extendByZero n z) (1 + σ) = u 1 ↔ extendByZero n z = u 0 := fun z hz =>
      hG.transport_eq_iff hβ (fun s _ => hO s) (hlev ▸ hU)
        (isTransportLine_of_isRigid hu (fun s => (hR s).isDiagonal) (fun s _ => hR s) σ)
        ((hR 1).isLiouvilleLine univ) ((congrFun hlev 0).ge (hL0 z hz)) (hc' z hz)
    have h0 := hu' 0
    rw [lociParameter_zero] at h0
    obtain ⟨z, -, hz⟩ := (lociPath_zero δ).le ((congrFun hlev 0).le (hR 0).mem)
    have hz' := hp z ((h0.extendByZero_eq_iff hS).1 hz)
    exact ⟨fun ⟨x, hx, h1⟩ => ⟨hS, (hp x ((h0.extendByZero_eq_iff hS).1 ((key x hx).1 h1))).1 hx⟩,
      fun h1 => ⟨z, hz'.2 h1.2, (key z (hz'.2 h1.2)).2 hz⟩⟩
  · refine iff_of_false (fun ⟨z, hz, h1⟩ => hS ?_) fun h1 => hS h1.1
    refine hy.mem_iff_notMem (fun k hk => ?_) ?_
    · have h2 := congrFun (lociParameter_one δ) k
      refine ne_endpoints h (s := 1 / 2) ⟨by norm_num, by norm_num⟩ k ?_
      linear_combination hk + h2
    · rw [← h1, ← lociPath_eq]
      exact (hU.isLiouvilleLine _ (hL0 z hz) (hc' z hz) _
        (right_mem_Icc.2 (by linarith [hU.rescaling_pos]))).1

end Step

variable {δ : Fin n → ℝ → ℂ} {L : Set (Slice n)} (hL : IsMatchingLagrangian n δ L) {y : Slice n}
include hL

/-- **The diagonal matrices in the Lagrangian of a matching**, by the numbers of the eigenvalues in
the first coordinate. -/
theorem HasDiagonal.mem_iff {S : Finset (Fin (2 * n))}
    (hy : HasDiagonal S (centred (endpoints δ)) y) :
    y ∈ L ↔ ∀ k : Fin n, ⟨2 * k.val, by omega⟩ ∈ S ↔ ⟨2 * k.val + 1, by omega⟩ ∉ S := by
  induction n with
  | zero =>
    obtain rfl : L = univ := hL
    exact iff_of_true trivial fun k => k.elim0
  | succ n ih =>
    obtain ⟨h, L', c, σ, U, s₀, V, c', σ', U', hL', hU, hc, hs₀, hR, hU', hc', rfl⟩ := hL
    obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
    have hn := Nat.le_add_left 1 n
    have ha : ContDiff ℝ ∞ fun s => centred (collision δ s) := contDiff_pi.2 fun k =>
      ((contDiff_centred k).restrict_scalars ℝ |>.of_le le_top).comp
        (hε.contDiff_collision.comp (contDiff_prodMk_right 0))
    obtain ⟨u, hu, hu'⟩ := exists_hasDiagonal hn hy.card_eq ha fun s => sum_centred hn _
    have h0 := hu' 0
    rw [collision_zero] at h0
    obtain rfl : u 0 = y := injective_blockPolynomial (h0.trans hy.symm)
    obtain rfl := hR.eq_vanishingSet
    rw [mem_vanishing_iff h hu hu' hs₀ hR.lt_one hU' hc', mem_carried_iff h (hu' 1)
      (areExactIsotopic_of_isMatching hL').right_subset hU hc fun z hz => ih hL' hz,
      Fin.forall_fin_succ]
    simp only [later, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

/-- **The diagonal matrices in the Lagrangian of a matching** have the two ends of every arc, less
the mean of all, as eigenvalues in different coordinates. -/
theorem IsDiagonal.mem_iff (hd : IsDiagonal y) (hy : y ∈ fibre n (endpoints δ)) :
    y ∈ L ↔ ∀ k, (blockPolynomial y 0 0).eval (δ k 0 - (∑ j, endpoints δ j) / (2 * n)) = 0 ↔
      (blockPolynomial y 0 0).eval (δ k 1 - (∑ j, endpoints δ j) / (2 * n)) ≠ 0 := by
  have h1 : Injective (centred (endpoints δ)) := fun i j hij =>
    injective_endpoints (isCrossinglessMatching_of_isMatching hL) (by simpa [centred] using hij)
  rw [(hd.hasDiagonal h1 ((charpoly_sliceMatrix y).symm.trans hy)).mem_iff hL]
  refine forall_congr' fun k => ?_
  have h2 : endpoints δ ⟨2 * k.val, by omega⟩ = δ k 0 ∧
      endpoints δ ⟨2 * k.val + 1, by omega⟩ = δ k 1 := by
    simp [endpoints, Nat.mul_add_div]
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, centred, h2, ne_eq]

end SymplecticKhovanov
