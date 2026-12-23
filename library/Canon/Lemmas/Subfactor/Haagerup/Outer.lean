import Canon.Lemmas.Subfactor.Haagerup.Factor

/-!
# The model of the Haagerup subfactor: the action of `ZMod 3` is outer

Let `S` be an Izumi system, `D` a tracial datum and `π` a star-homomorphism of the twisted core
into `D.alg` that carries `Tr` to `D.tr`. For `g ≠ 0` the automorphism `α g` of the part of
degree `0` is not implemented in the von Neumann algebra `D.subAlg (S.algN π)` of the small
algebra, and more: an operator `u` of this algebra with `Γ(a, 0) u = u Γ(α g a, 0)` for all `a` of
degree `0` is zero (`Haagerup.IzumiSystem.eq_zero_of_forall_op_mul_eq`).

The proof is the usual one for an action that moves a central sequence. For the projection
`p = t₀ t₀⋆` and a level `m` the sum `x = ∑ μ, v_μ p (v_μ)⋆` over the cut at `m`
(`Cuntz.cutSum`, `Haagerup.IzumiSystem.outerProj`) is a projection of degree `0` that commutes
with the level `m` of the part of degree `0`, is orthogonal to `α g x`, and is independent of the
level `m` for the weight functional: `ω (b x) = ω b / d`. If `b` of the level `m` approximates
`u` at the cyclic vector, then `x u x = 0` and `x b x = b x`, so the two-norm of `b x`, which is
that of `b` divided by `√d`, is at most that of `b - u`.
-/

open Cuntz

open scoped InnerProductSpace ComplexOrder

namespace Cuntz

universe u

variable {ι : Type u} {w : ι → ℕ}

/-! ### Substitution of letters -/

/-- A substitution of the letters that keeps their weights keeps the weights of the words. -/
theorem weight_map {σ : ι → ι} (hσ : ∀ i, w (σ i) = w i) (μ : List ι) :
    weight w (μ.map σ) = weight w μ := by
  induction μ with
  | nil => rfl
  | cons i μ ih => rw [List.map_cons, weight_cons, weight_cons, ih, hσ]

/-- A substitution of the letters that keeps their weights keeps every cut. -/
theorem map_mem_cut {σ : ι → ι} (hσ : ∀ i, w (σ i) = w i) {m : ℕ} {μ : List ι}
    (hμ : μ ∈ cut w m) : μ.map σ ∈ cut w m := by
  refine ⟨by rw [weight_map hσ]; exact hμ.1, fun ν hν hne => ?_⟩
  have h1 : ν = (μ.take ν.length).map σ := by
    rw [List.map_take]
    exact List.prefix_iff_eq_take.1 hν
  have h2 : μ.take ν.length ≠ μ := fun h => hne (by rw [h1, h])
  rw [h1, weight_map hσ]
  exact hμ.2 _ (List.take_prefix _ _) h2

/-- A ring homomorphism that substitutes the letters substitutes them in every word. -/
theorem map_wordProd {B : Type*} [Semiring B] {v : ι → B} (φ : B →+* B) {σ : ι → ι}
    (hφ : ∀ i, φ (v i) = v (σ i)) (μ : List ι) : φ (wordProd v μ) = wordProd v (μ.map σ) := by
  induction μ with
  | nil => simp
  | cons i μ ih => rw [List.map_cons, wordProd_cons, wordProd_cons, map_mul, hφ, ih]

variable [Fintype ι] [DecidableEq ι] {B : Type*} [Ring B] [StarRing B] {v : ι → B}

/-! ### The sum of the copies of an element along a cut -/

/-- The sum of the copies `v_μ p (v_μ)⋆` of `p` along the cut at `m`. -/
noncomputable def cutSum (v : ι → B) (hw : ∀ i, 0 < w i) (m : ℕ) (p : B) : B :=
  ∑ μ ∈ (cut_finite hw m).toFinset, wordProd v μ * p * star (wordProd v μ)

/-- For a word `ν` of the cut at `m`, the adjoint of the product along `ν` intertwines the cut sum
of `p` with `p`. -/
theorem IsCuntzFamily.star_wordProd_mul_cutSum (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i)
    {m : ℕ} {ν : List ι} (hν : ν ∈ cut w m) (p : B) :
    star (wordProd v ν) * cutSum v hw m p = p * star (wordProd v ν) := by
  unfold cutSum
  rw [Finset.mul_sum]
  have hterm : ∀ κ ∈ (cut_finite hw m).toFinset,
      star (wordProd v ν) * (wordProd v κ * p * star (wordProd v κ)) =
        if ν = κ then p * star (wordProd v ν) else 0 := by
    intro κ hκ
    have hκ' : κ ∈ cut w m := (Set.Finite.mem_toFinset _).1 hκ
    rw [← mul_assoc, ← mul_assoc, hv.star_wordProd_mul_wordProd_of_mem_cut hν hκ']
    split_ifs with h
    · subst h
      rw [one_mul]
    · rw [zero_mul, zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq _ ν,
    if_pos ((Set.Finite.mem_toFinset _).2 hν)]

/-- For a word `μ` of the cut at `m`, the product along `μ` intertwines `p` with the cut sum of `p`.
-/
theorem IsCuntzFamily.cutSum_mul_wordProd (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i)
    {m : ℕ} {μ : List ι} (hμ : μ ∈ cut w m) (p : B) :
    cutSum v hw m p * wordProd v μ = wordProd v μ * p := by
  unfold cutSum
  rw [Finset.sum_mul]
  have hterm : ∀ κ ∈ (cut_finite hw m).toFinset,
      wordProd v κ * p * star (wordProd v κ) * wordProd v μ =
        if μ = κ then wordProd v μ * p else 0 := by
    intro κ hκ
    have hκ' : κ ∈ cut w m := (Set.Finite.mem_toFinset _).1 hκ
    rw [mul_assoc, hv.star_wordProd_mul_wordProd_of_mem_cut hκ' hμ]
    split_ifs with h1 h2 h2
    · subst h1
      rw [mul_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq _ μ,
    if_pos ((Set.Finite.mem_toFinset _).2 hμ)]

/-- The sum along a cut is multiplicative. -/
theorem IsCuntzFamily.cutSum_mul_cutSum (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) (m : ℕ)
    (p q : B) : cutSum v hw m p * cutSum v hw m q = cutSum v hw m (p * q) := by
  have h : ∀ μ ∈ (cut_finite hw m).toFinset,
      wordProd v μ * p * star (wordProd v μ) * cutSum v hw m q =
        wordProd v μ * (p * q) * star (wordProd v μ) := by
    intro μ hμ
    have hμ' : μ ∈ cut w m := (Set.Finite.mem_toFinset _).1 hμ
    rw [mul_assoc, hv.star_wordProd_mul_cutSum hw hμ' q]
    simp only [mul_assoc]
  conv_lhs => rw [cutSum, Finset.sum_mul, Finset.sum_congr rfl h]
  rfl

omit [DecidableEq ι] in
/-- The sum along a cut commutes with adjoints. -/
theorem star_cutSum (hw : ∀ i, 0 < w i) (m : ℕ) (p : B) :
    star (cutSum v hw m p) = cutSum v hw m (star p) := by
  unfold cutSum
  rw [star_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [star_mul, star_mul, star_star, mul_assoc]

/-- If `p φ(q) = 0` for a ring homomorphism `φ` that commutes with adjoints and substitutes the
letters, keeping their weights, then the sums of `p` and of `q` along a cut satisfy the same. -/
theorem IsCuntzFamily.cutSum_mul_map_cutSum (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i)
    (φ : B →+* B) (hstar : ∀ y, φ (star y) = star (φ y)) {σ : ι → ι}
    (hφ : ∀ i, φ (v i) = v (σ i)) (hσ : ∀ i, w (σ i) = w i) (m : ℕ) {p q : B}
    (h : p * φ q = 0) : cutSum v hw m p * φ (cutSum v hw m q) = 0 := by
  have h1 : φ (cutSum v hw m q) = ∑ κ ∈ (cut_finite hw m).toFinset,
      wordProd v (κ.map σ) * φ q * star (wordProd v (κ.map σ)) := by
    rw [cutSum, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_mul, map_mul, hstar, map_wordProd φ hφ]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  have hκ' : κ.map σ ∈ cut w m := map_mem_cut hσ ((Set.Finite.mem_toFinset _).1 hκ)
  rw [← mul_assoc, ← mul_assoc, hv.cutSum_mul_wordProd hw hκ', mul_assoc (wordProd v _), h,
    mul_zero, zero_mul]

variable [Algebra ℂ B]

/-- The sum along the cut at `m` commutes with the level `m` of the part of degree `0`. -/
theorem IsCuntzFamily.mul_cutSum_comm (hv : IsCuntzFamily v) (hw : ∀ i, 0 < w i) {m : ℕ}
    {b : B} (hb : b ∈ level v w 0 0 m) (p : B) :
    b * cutSum v hw m p = cutSum v hw m p * b := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨⟨μ, ν⟩, ⟨hμ, hν, -⟩, rfl⟩
    have hμ' : μ ∈ cut w m := hμ
    have hν' : ν ∈ cut w m := hν
    show wordProd v μ * star (wordProd v ν) * cutSum v hw m p =
      cutSum v hw m p * (wordProd v μ * star (wordProd v ν))
    rw [mul_assoc, hv.star_wordProd_mul_cutSum hw hν', ← mul_assoc (cutSum v hw m p),
      hv.cutSum_mul_wordProd hw hμ', mul_assoc]
  · rw [zero_mul, mul_zero]
  · intro x y _ _ hx hy
    rw [add_mul, mul_add, hx, hy]
  · intro c x _ hx
    rw [smul_mul_assoc, mul_smul_comm, hx]

/-- The sum along a cut of an element of degree `0` has degree `0`. -/
theorem IsCuntzFamily.cutSum_mem_graded [StarModule ℂ B] (hv : IsCuntzFamily v)
    (hw : ∀ i, 0 < w i) (m : ℕ) {p : B} (hp : p ∈ graded v w 0) :
    cutSum v hw m p ∈ graded v w 0 := by
  refine Submodule.sum_mem _ fun μ _ => ?_
  have h1 : wordProd v μ ∈ graded v w (weight w μ) := by
    have h := wordUnit_mem_graded (v := v) (w := w) (p := (μ, [])) (k := weight w μ) (by simp)
    simpa [wordUnit] using h
  have h2 := hv.mul_mem_graded (hv.mul_mem_graded h1 hp) (star_mem_graded h1)
  have e : ((weight w μ : ℤ) + 0 + -(weight w μ : ℤ)) = 0 := by ring
  rwa [e] at h2

end Cuntz

namespace Haagerup

namespace IzumiSystem

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (S : IzumiSystem A)

/-! ### The projections that `α g` moves -/

/-- The substitution of the letters made by `α g`: it fixes `s` and sends `t h` to
`t (h - g)`. -/
def letterShift (g : ZMod 3) : Letter → Letter
  | none => none
  | some h => some (h - g)

/-- Shifting a letter does not change its weight. -/
theorem letterWeight_letterShift (g : ZMod 3) (i : Letter) :
    letterWeight (letterShift g i) = letterWeight i := by
  cases i <;> rfl

/-- The automorphism `S.α g` permutes the generators `S.v i` by the shift of the letters. -/
theorem α_v (g : ZMod 3) (i : Letter) : S.α g (S.v i) = S.v (letterShift g i) := by
  cases i with
  | none => exact S.α_s g
  | some h => exact S.α_t g h

/-- The projection `∑ μ, v_μ t₀ t₀⋆ (v_μ)⋆`, the sum over the cut at `m`. -/
noncomputable def outerProj (m : ℕ) : A :=
  cutSum S.v letterWeight_pos m (S.t 0 * star (S.t 0))

/-- The elements `S.outerProj m` have degree zero. -/
theorem outerProj_mem_gr (m : ℕ) : S.outerProj m ∈ S.gr 0 :=
  S.cuntz.cutSum_mem_graded letterWeight_pos m
    (S.mul_mem_gr_of_eq (S.t_mem_gr 0) (S.star_mem_gr_of_eq (S.t_mem_gr 0) rfl) (by norm_num))

/-- `S.outerProj m` is self-adjoint. -/
theorem star_outerProj (m : ℕ) : star (S.outerProj m) = S.outerProj m := by
  rw [outerProj, star_cutSum, star_mul, star_star]

/-- `S.outerProj m` is idempotent. -/
theorem outerProj_mul_self (m : ℕ) : S.outerProj m * S.outerProj m = S.outerProj m := by
  rw [outerProj, S.cuntz.cutSum_mul_cutSum, mul_assoc, ← mul_assoc (star (S.t 0)),
    S.star_t_mul_t, if_pos rfl, one_mul]

/-- `S.outerProj m` commutes with the elements of `level S.v letterWeight 0 0 m`. -/
theorem mul_outerProj_comm {m : ℕ} {b : A} (hb : b ∈ level S.v letterWeight 0 0 m) :
    b * S.outerProj m = S.outerProj m * b :=
  S.cuntz.mul_cutSum_comm letterWeight_pos hb _

/-- The projection of level `m` is orthogonal to its image under `α g` for `g ≠ 0`. -/
theorem outerProj_mul_α {g : ZMod 3} (hg : g ≠ 0) (m : ℕ) :
    S.outerProj m * S.α g (S.outerProj m) = 0 := by
  refine S.cuntz.cutSum_mul_map_cutSum letterWeight_pos (S.α g : A →+* A)
    (fun y => map_star (S.α g) y) (fun i => S.α_v g i) (letterWeight_letterShift g) m ?_
  have h1 : (S.α g : A →+* A) (S.t 0 * star (S.t 0)) = S.t (0 - g) * star (S.t (0 - g)) := by
    show S.α g (S.t 0 * star (S.t 0)) = _
    rw [map_mul, map_star, S.α_t]
  have h2 : (0 : ZMod 3) ≠ 0 - g := by
    rw [zero_sub]
    exact fun h => hg (by rw [← neg_neg g, ← h, neg_zero])
  rw [h1, mul_assoc, ← mul_assoc (star (S.t 0)), S.star_t_mul_t, if_neg h2, zero_mul, mul_zero]

/-- For `g ≠ 0` the product of the image of `S.outerProj m` under `S.α g` with `S.outerProj m` is
zero. -/
theorem α_outerProj_mul {g : ZMod 3} (hg : g ≠ 0) (m : ℕ) :
    S.α g (S.outerProj m) * S.outerProj m = 0 := by
  have h := congrArg star (S.outerProj_mul_α hg m)
  rwa [star_mul, ← map_star, S.star_outerProj, star_zero] at h

/-- The projection of level `m` is independent of the level `m` of the part of degree `0` for
the weight functional. -/
theorem ω_mul_outerProj {m : ℕ} {b : A} (hb : b ∈ level S.v letterWeight 0 0 m) :
    S.ω (b * S.outerProj m) = (d : ℂ)⁻¹ * S.ω b := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
  · rintro _ ⟨⟨μ, ν⟩, ⟨hμ, hν, -⟩, rfl⟩
    have hμ' : μ ∈ cut letterWeight m := hμ
    have hν' : ν ∈ cut letterWeight m := hν
    have h1 : wordProd S.v μ ∈ S.gr (weight letterWeight μ) := by
      have h := wordUnit_mem_graded (v := S.v) (w := letterWeight) (p := (μ, []))
        (k := weight letterWeight μ) (by simp)
      simpa [wordUnit] using h
    have h2 : wordUnit S.v (μ, ν) * S.outerProj m =
        wordProd S.v μ * (S.t 0 * star (S.t 0) * star (wordProd S.v ν)) := by
      rw [outerProj, wordUnit, mul_assoc,
        S.cuntz.star_wordProd_mul_cutSum letterWeight_pos hν']
    have h3 : S.ω (S.t 0 * star (S.t 0)) = (d : ℂ)⁻¹ := by
      have h := S.ω_wordUnit ([some 0], [some 0])
      simpa [wordUnit, weight, letterWeight] using h
    rw [h2, S.ω_mul_comm _ _ h1, mul_assoc (S.t 0 * star (S.t 0)),
      S.cuntz.star_wordProd_mul_wordProd_of_mem_cut hν' hμ', S.ω_wordUnit, zpow_natCast]
    by_cases hμν : μ = ν
    · subst hμν
      rw [if_pos rfl, if_pos rfl, mul_one, h3, mul_comm]
    · rw [if_neg (fun e => hμν e.symm), if_neg hμν, mul_zero, map_zero, mul_zero, mul_zero]
  · rw [zero_mul, map_zero, mul_zero]
  · intro x y _ _ hx hy
    rw [add_mul, map_add, map_add, hx, hy, mul_add]
  · intro c x _ hx
    rw [smul_mul_assoc, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- The two-norm of `a x` for `a` of the level `m` and the projection `x` of level `m`. -/
theorem ω_star_mul_outerProj {m : ℕ} {a : A} (ha : a ∈ level S.v letterWeight 0 0 m) :
    S.ω (star (a * S.outerProj m) * (a * S.outerProj m)) = (d : ℂ)⁻¹ * S.ω (star a * a) := by
  have h1 : star a * a ∈ level S.v letterWeight 0 0 m :=
    S.cuntz.mul_mem_level (star_mem_level ha) ha
  have h2 : star (a * S.outerProj m) * (a * S.outerProj m) = star a * a * S.outerProj m := by
    rw [star_mul, S.star_outerProj, mul_assoc, ← mul_assoc (star a), ← mul_assoc,
      ← S.mul_outerProj_comm h1, mul_assoc (star a * a), S.outerProj_mul_self]
  rw [h2, S.ω_mul_outerProj h1]

/-! ### The operators -/

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {D : TracialData K}

/-- The operator of `S.Γ a 0` is the one representing `π (S.coreΓ a)`. -/
theorem op_Γ_zero (π : S.twistedCore →⋆ₐ[ℂ] D.alg) (a : S.gr 0) :
    S.op π (S.Γ a 0) = D.rep (π (S.coreΓ a)) :=
  S.op_of_mem π (S.Γ_zero_mem_twistedCore a.2)

/-- The squared two-norm of the vector of `Γ(y, 0)`. -/
theorem norm_vec_π_coreΓ_sq (π : S.twistedCore →⋆ₐ[ℂ] D.alg) (hπ : ∀ T, D.tr (π T) = S.Tr T)
    (y : S.gr 0) : ‖D.vec (π (S.coreΓ y))‖ ^ 2 = (S.ω (star (y : A) * y)).re := by
  have h1 : star (y : A) ∈ S.gr 0 := S.star_mem_gr_of_eq y.2 (by norm_num)
  have h2 : star (y : A) * y ∈ S.gr 0 := S.mul_mem_gr_of_eq h1 y.2 (by norm_num)
  rw [D.norm_vec_sq, S.star_π_coreΓ π y h1, S.π_coreΓ_mul π _ _ h2, S.tr_π_coreΓ π hπ]

/-- **The action of `ZMod 3` on the small algebra of the model is outer.** For `g ≠ 0`, an
operator `u` of the von Neumann algebra of the small algebra with `Γ(a, 0) u = u Γ(α g a, 0)` for
all `a` of degree `0` is zero. -/
theorem eq_zero_of_forall_op_mul_eq (π : S.twistedCore →⋆ₐ[ℂ] D.alg)
    (hπ : ∀ T, D.tr (π T) = S.Tr T) {g : ZMod 3} (hg : g ≠ 0) {u : D.Space →L[ℂ] D.Space}
    (hu : u ∈ D.subAlg (S.algN π))
    (h : ∀ a ∈ S.gr 0, S.op π (S.Γ a 0) * u = u * S.op π (S.Γ (S.α g a) 0)) : u = 0 := by
  have huv : u ∈ D.vnAlg := TracialData.subAlg_le_vnAlg _ hu
  refine D.eq_zero_of_apply_Ω_eq_zero huv ?_
  by_contra hne
  have hpos : 0 < ‖u D.Ω‖ := norm_pos_iff.mpr hne
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr d_pos
  have hε : 0 < ‖u D.Ω‖ / (1 + Real.sqrt d) := div_pos hpos (by linarith)
  obtain ⟨b, hb, hbε⟩ := TracialData.exists_mem_norm_apply_Ω_sub_lt hu hε
  obtain ⟨a, rfl⟩ := S.exists_eq_π_coreΓ_of_mem_algN π hb
  have ha0 : (a : A) ∈ graded S.v letterWeight (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) := by
    rw [Nat.cast_zero, sub_zero]
    exact a.2
  obtain ⟨m, hm⟩ := (S.cuntz.mem_graded_iff_exists_mem_level letterWeight_pos 0 0 (a : A)).1 ha0
  -- the projection of level `m` and its image
  have hx0 : S.outerProj m ∈ S.gr 0 := S.outerProj_mem_gr m
  have hαx0 : S.α g (S.outerProj m) ∈ S.gr 0 := S.α_mem_graded g 0 _ hx0
  have hax0 : (a : A) * S.outerProj m ∈ S.gr 0 := S.mul_mem_gr_of_eq a.2 hx0 (by norm_num)
  set X : D.Space →L[ℂ] D.Space := D.rep (π (S.coreΓ ⟨S.outerProj m, hx0⟩)) with hX
  set Bo : D.Space →L[ℂ] D.Space := D.rep (π (S.coreΓ a)) with hBo
  have hXv : X ∈ D.vnAlg := D.rep_mem_vnAlg _
  have hBv : Bo ∈ D.vnAlg := D.rep_mem_vnAlg _
  have hXX : X * X = X := by
    have h0 : S.outerProj m * S.outerProj m ∈ S.gr 0 := by
      rw [S.outerProj_mul_self]
      exact hx0
    rw [hX, ← D.rep_mul, S.π_coreΓ_mul π _ _ h0]
    congr 3
    exact Subtype.ext (S.outerProj_mul_self m)
  have hXs : star X = X := by
    have h0 : star (S.outerProj m) ∈ S.gr 0 := by
      rw [S.star_outerProj]
      exact hx0
    rw [hX, ← D.rep_star, S.star_π_coreΓ π _ h0]
    congr 3
    exact Subtype.ext (S.star_outerProj m)
  have hXn : ‖X‖ ≤ 1 := IsStarProjection.norm_le X ⟨hXX, hXs⟩
  have hBX : Bo * X = X * Bo := by
    have h1 : (a : A) * S.outerProj m = S.outerProj m * a := S.mul_outerProj_comm hm
    have h0 : S.outerProj m * (a : A) ∈ S.gr 0 := by
      rw [← h1]
      exact hax0
    rw [hX, hBo, ← D.rep_mul, ← D.rep_mul, S.π_coreΓ_mul π _ _ hax0, S.π_coreΓ_mul π _ _ h0]
    congr 3
    exact Subtype.ext h1
  have hXuX : X * u * X = 0 := by
    have h1 := h _ hx0
    rw [S.op_Γ_zero π ⟨_, hx0⟩, S.op_Γ_zero π ⟨_, hαx0⟩] at h1
    have h0 : S.α g (S.outerProj m) * S.outerProj m ∈ S.gr 0 := by
      rw [S.α_outerProj_mul hg]
      exact zero_mem _
    have h2 : D.rep (π (S.coreΓ ⟨S.α g (S.outerProj m), hαx0⟩)) * X = 0 := by
      rw [hX, ← D.rep_mul, S.π_coreΓ_mul π _ _ h0]
      have h3 : (⟨S.α g (S.outerProj m) * S.outerProj m, h0⟩ : S.gr 0) = 0 :=
        Subtype.ext (S.α_outerProj_mul hg m)
      rw [h3, map_zero, map_zero, ← D.repHom_apply, map_zero]
    rw [h1, mul_assoc, h2, mul_zero]
  have hkey : Bo * X = X * ((Bo - u) * X) := by
    rw [sub_mul, mul_sub, ← mul_assoc X u X, hXuX, sub_zero, ← mul_assoc, ← hBX, mul_assoc, hXX]
  -- the estimate
  have hest : ‖(Bo * X) D.Ω‖ ≤ ‖u D.Ω - D.vec (π (S.coreΓ a))‖ := by
    have h1 : ‖((Bo - u) * X) D.Ω‖ ≤ ‖X‖ * ‖(Bo - u) D.Ω‖ :=
      D.norm_mul_apply_Ω_le (sub_mem hBv huv) hXv
    have h2 : (Bo - u) D.Ω = -(u D.Ω - D.vec (π (S.coreΓ a))) := by
      rw [sub_apply, hBo, D.rep_Ω, neg_sub]
    have h3 : ‖(Bo * X) D.Ω‖ ≤ ‖X‖ * ‖((Bo - u) * X) D.Ω‖ := by
      rw [hkey]
      exact X.le_opNorm _
    rw [h2, norm_neg] at h1
    have h4 := norm_nonneg X
    have h5 := norm_nonneg (((Bo - u) * X) D.Ω)
    have h6 := norm_nonneg (u D.Ω - D.vec (π (S.coreΓ a)))
    nlinarith
  -- the two-norms
  have hvec : (Bo * X) D.Ω = D.vec (π (S.coreΓ ⟨(a : A) * S.outerProj m, hax0⟩)) := by
    rw [mul_apply_eq_comp, hX, hBo, D.rep_Ω, D.rep_vec, S.π_coreΓ_mul π _ _ hax0]
  have hn1 : ‖(Bo * X) D.Ω‖ ^ 2 = d⁻¹ * (S.ω (star (a : A) * a)).re := by
    rw [hvec, S.norm_vec_π_coreΓ_sq π hπ]
    show (S.ω (star ((a : A) * S.outerProj m) * ((a : A) * S.outerProj m))).re = _
    rw [S.ω_star_mul_outerProj hm, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hn2 : ‖D.vec (π (S.coreΓ a))‖ ^ 2 = (S.ω (star (a : A) * a)).re :=
    S.norm_vec_π_coreΓ_sq π hπ a
  have hle : ‖D.vec (π (S.coreΓ a))‖ ≤ Real.sqrt d * ‖u D.Ω - D.vec (π (S.coreΓ a))‖ := by
    have h1 : ‖D.vec (π (S.coreΓ a))‖ ^ 2 = d * ‖(Bo * X) D.Ω‖ ^ 2 := by
      rw [hn1, hn2, ← mul_assoc, mul_inv_cancel₀ d_pos.ne', one_mul]
    have h2 : ‖D.vec (π (S.coreΓ a))‖ ^ 2 ≤
        (Real.sqrt d * ‖u D.Ω - D.vec (π (S.coreΓ a))‖) ^ 2 := by
      rw [h1, mul_pow, Real.sq_sqrt d_pos.le]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hest 2) d_pos.le
    exact le_of_sq_le_sq h2 (mul_nonneg hsd.le (norm_nonneg _))
  have hfin : ‖u D.Ω‖ < ‖u D.Ω‖ := by
    have h1 : ‖u D.Ω‖ ≤ ‖u D.Ω - D.vec (π (S.coreΓ a))‖ + ‖D.vec (π (S.coreΓ a))‖ := by
      have h := norm_add_le (u D.Ω - D.vec (π (S.coreΓ a))) (D.vec (π (S.coreΓ a)))
      rwa [sub_add_cancel] at h
    have h2 : (1 + Real.sqrt d) * (‖u D.Ω‖ / (1 + Real.sqrt d)) = ‖u D.Ω‖ := by
      field_simp
    have h3 : (1 + Real.sqrt d) * ‖u D.Ω - D.vec (π (S.coreΓ a))‖ <
        (1 + Real.sqrt d) * (‖u D.Ω‖ / (1 + Real.sqrt d)) :=
      mul_lt_mul_of_pos_left hbε (by linarith)
    rw [h2] at h3
    linarith
  exact lt_irrefl _ hfin

end IzumiSystem

end Haagerup
