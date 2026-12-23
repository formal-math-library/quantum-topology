/-
The amplification of the von Neumann algebra of a free group.
-/
import Canon.Lemmas.VonNeumann.EllTwoReindex
import Canon.Lemmas.VonNeumann.FiniteDimAverage
import Canon.Lemmas.VonNeumann.SquareZeroDilation
import Canon.Lemmas.VonNeumann.WeakClosure
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.GroupTheory.FreeGroup.Orbit
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.SetTheory.Cardinal.Free

/-!
# The amplified von Neumann algebra of a free group

Let `F` be the free group on two letters.  The operators on `ℓ²(F × ℕ)` which commute with the
right translations of the first factor form the von Neumann algebra `L(F) ⊗̄ B(ℓ²(ℕ))`.

It is not the weak closure of an increasing union of finite-dimensional `*`-algebras: averaging
over these algebras would give a finitely additive probability on `F` invariant under left
translations, and the words of `F` sorted by their first letter admit none.  It is nevertheless
the weak closure of a countable union of finite-dimensional `*`-algebras which is not increasing:
a contraction cut down to finitely many blocks is the corner of an operator of square zero whose
`*`-algebra is finite dimensional.

## Main statements

* `FreeGroupAmplification.not_exists_monotone`
* `FreeGroupAmplification.exists_countable_family`
-/

open scoped InnerProductSpace ComplexConjugate Topology
open Filter ContinuousLinearMapWOT

noncomputable section

namespace FreeGroupAmplification

open GroupVonNeumann

/-- The free group on two letters. -/
abbrev F : Type := FreeGroup Bool

/-- The Hilbert space `ℓ²(F × ℕ)`. -/
abbrev Space : Type := GroupL2 (F × ℕ)

/-- The bounded operators on `ℓ²(F × ℕ)`. -/
abbrev Op : Type := Space →L[ℂ] Space

/-- The unitary operator which permutes the basis vectors by `σ`. -/
def permOp (σ : Equiv.Perm (F × ℕ)) : Op :=
  ((lpReindex σ).toContinuousLinearEquiv : Space →L[ℂ] Space)

/-- The coordinates of a permuted vector. -/
theorem permOp_apply (σ : Equiv.Perm (F × ℕ)) (f : Space) (i : F × ℕ) :
    permOp σ f i = f (σ.symm i) :=
  rfl

/-- A permutation of the basis vectors sends the vector at `i` to the one at `σ i`. -/
theorem permOp_delta (σ : Equiv.Perm (F × ℕ)) (i : F × ℕ) :
    permOp σ (delta i) = delta (σ i) := by
  ext j
  rw [permOp_apply]
  by_cases h : j = σ i
  · subst h
    rw [σ.symm_apply_apply, delta_apply_self, delta_apply_self]
  · rw [delta_apply_ne fun h' => h (by rw [← h', σ.apply_symm_apply]), delta_apply_ne h]

/-- The adjoint of a permutation of the basis vectors is the inverse permutation. -/
theorem star_permOp (σ : Equiv.Perm (F × ℕ)) : star (permOp σ) = permOp σ.symm := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  unfold permOp
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  rfl

/-- Cutting down to a set of indices is self-adjoint. -/
theorem star_restrictProj (S : Set (F × ℕ)) : star (restrictProj S) = restrictProj S := by
  classical
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  by_cases hi : i ∈ S
  · rw [restrictProj_apply_of_mem _ hi, restrictProj_apply_of_mem _ hi]
  · rw [restrictProj_apply_of_notMem _ hi, restrictProj_apply_of_notMem _ hi]
    simp

/-- Right translation of the first factor. -/
def rightShift (h : F) : Op :=
  permOp ((Equiv.mulRight h).prodCongr (Equiv.refl ℕ))

/-- Left translation of the first factor. -/
def leftShift (g : F) : Op :=
  permOp ((Equiv.mulLeft g).prodCongr (Equiv.refl ℕ))

/-- Permutation of the second factor. -/
def blockPerm (e : Equiv.Perm ℕ) : Op :=
  permOp ((Equiv.refl F).prodCongr e)

/-- The adjoint of a right translation is the translation by the inverse. -/
theorem star_rightShift (h : F) : star (rightShift h) = rightShift h⁻¹ := by
  rw [rightShift, star_permOp]
  congr 1
  ext ⟨a, n⟩ <;> simp

/-- The von Neumann algebra of the operators commuting with the right translations. -/
def algebra : VonNeumannAlgebra Space where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range rightShift)
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

/-- An operator lies in the algebra when it commutes with the right translations. -/
theorem mem_algebra_iff {x : Op} :
    x ∈ algebra ↔ ∀ h, rightShift h * x = x * rightShift h := by
  show x ∈ StarSubalgebra.centralizer ℂ (Set.range rightShift) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · exact fun hx h => (hx _ ⟨h, rfl⟩).1
  · rintro hx _ ⟨h, rfl⟩
    exact ⟨hx h, star_rightShift h ▸ hx h⁻¹⟩

/-- The left translations lie in the algebra. -/
theorem leftShift_mem (g : F) : leftShift g ∈ algebra := by
  refine mem_algebra_iff.2 fun h => ext_delta fun i => ?_
  obtain ⟨a, n⟩ := i
  simp [leftShift, rightShift, permOp_delta, mul_assoc]

/-- The permutations of the blocks lie in the algebra. -/
theorem blockPerm_mem (e : Equiv.Perm ℕ) : blockPerm e ∈ algebra := by
  refine mem_algebra_iff.2 fun h => ext_delta fun i => ?_
  obtain ⟨a, n⟩ := i
  simp [blockPerm, rightShift, permOp_delta]

/-- The weak operator closure of a set of operators of the algebra stays in the algebra. -/
theorem closure_subset_algebra {s : Set Op} (hs : s ⊆ (algebra : Set Op)) :
    closure (ofCLM '' s : Set (Space →WOT[ℂ] Space)) ⊆ ofCLM '' (algebra : Set Op) := by
  have hclosed : IsClosed {T : Space →WOT[ℂ] Space | ∀ (h : F) (v w : Space),
      ⟪star (rightShift h) v, T w⟫_ℂ = ⟪v, T (rightShift h w)⟫_ℂ} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun h => isClosed_iInter fun v => isClosed_iInter fun w => ?_
    exact isClosed_eq (continuous_iff.mp continuous_id _ _) (continuous_iff.mp continuous_id _ _)
  intro T hT
  have hmem := closure_minimal ?_ hclosed hT
  · refine ⟨T.toCLM, mem_algebra_iff.2 fun h => ?_, rfl⟩
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_
    have := hmem h v w
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] at this
    exact this
  · rintro _ ⟨a, ha, rfl⟩ h v w
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun x : Op => ⟪v, x w⟫_ℂ) (mem_algebra_iff.1 (hs ha) h)

/-! ### There is no invariant mean on the free group -/

open FreeGroup in
/-- The free group on two letters has no finitely additive probability which is invariant under
left translations. -/
theorem false_of_invariant_mean (μ : Set F → ℝ) (hpos : ∀ S, 0 ≤ μ S) (huniv : μ Set.univ = 1)
    (hadd : ∀ S T, Disjoint S T → μ (S ∪ T) = μ S + μ T)
    (hinv : ∀ g S, μ ((fun k => g * k) ⁻¹' S) = μ S) : False := by
  -- the words which start with a letter have measure one with those which start with its inverse
  have key : ∀ a : Bool, 1 ≤ μ (startsWith (a, true)) + μ (startsWith (a, false)) := fun a => by
    have hsub : (startsWith (a, false))ᶜ ⊆ (fun k => mk [(a, true)] * k) ⁻¹' startsWith (a, true) :=
      fun k hk => startsWith_mk_mul k hk
    have h1 := hadd _ _ (disjoint_compl_right (a := startsWith (a, false)))
    rw [Set.union_compl_self, huniv] at h1
    have h2 := hadd _ _ (disjoint_sdiff_self_right (x := (startsWith (a, false))ᶜ)
      (y := (fun k => mk [(a, true)] * k) ⁻¹' startsWith (a, true)))
    rw [Set.union_sdiff_cancel hsub, hinv] at h2
    linarith [hpos ((fun k => mk [(a, true)] * k) ⁻¹' startsWith (a, true) \
      (startsWith (a, false))ᶜ)]
  have d : ∀ v w : Bool × Bool, v ≠ w → Disjoint (startsWith v) (startsWith w) := fun v w h =>
    startsWith.disjoint_iff_ne.2 h
  set U := startsWith (true, true) ∪ startsWith (true, false) ∪ startsWith (false, true) ∪
    startsWith (false, false)
  have hU : μ U ≤ 1 := by
    have h := hadd U Uᶜ disjoint_compl_right
    rw [Set.union_compl_self, huniv] at h
    linarith [hpos Uᶜ]
  rw [hadd _ _ (((d _ _ (by decide)).union_left (d _ _ (by decide))).union_left
      (d _ _ (by decide))),
    hadd _ _ ((d _ _ (by decide)).union_left (d _ _ (by decide))),
    hadd _ _ (d _ _ (by decide))] at hU
  linarith [key true, key false]

/-! ### No increasing approximation -/

/-- The basis vector at the unit in the first block. -/
def origin : Space := delta (1, 0)

/-- The indices over the inverse of a set. -/
def lift (S : Set F) : Set (F × ℕ) := {i | i.1⁻¹ ∈ S}

/-- A right translation carries the projection on a set to the one on a translate of it. -/
theorem restrictProj_lift_mul_rightShift (S : Set F) (h : F) :
    restrictProj (lift S) * rightShift h =
      rightShift h * restrictProj (lift ((fun k => h⁻¹ * k) ⁻¹' S)) := by
  classical
  refine ContinuousLinearMap.ext fun f => lp.ext (funext fun i => ?_)
  show restrictProj (lift S) (rightShift h f) i = rightShift h (restrictProj _ f) i
  rw [restrictProj_apply, rightShift, permOp_apply, restrictProj_apply,
    Set.indicator_apply, Set.indicator_apply, permOp_apply]
  obtain ⟨a, n⟩ := i
  refine if_congr ?_ rfl rfl
  simp [lift, Equiv.prodCongr]

/-- The amplified algebra of the free group is not the weak closure of an increasing sequence of
finite-dimensional `*`-algebras. -/
theorem not_exists_monotone :
    ¬ ∃ A : ℕ → StarSubalgebra ℂ Op, Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
      ofCLM '' (algebra : Set Op) = closure (ofCLM '' ⋃ n, (A n : Set Op)) := by
  classical
  rintro ⟨A, hA, hfin, hM⟩
  have hle : ∀ n, ∀ a ∈ A n, a ∈ algebra := fun n a ha => by
    have h : ofCLM a ∈ ofCLM '' (algebra : Set Op) :=
      hM ▸ subset_closure ⟨a, Set.mem_iUnion.2 ⟨n, ha⟩, rfl⟩
    obtain ⟨a', ha', he⟩ := h
    exact (ofCLM_injective he) ▸ ha'
  choose d b hbmem hbone hbcomm using fun n => FiniteDimAverage.exists_average (A n)
  let Φ : ℕ → Set F → Op := fun n S =>
    ∑ i, b n i * restrictProj (lift S) * star (b n i)
  have hterm : ∀ n S (v w : Space), ⟪v, Φ n S w⟫_ℂ =
      ∑ i, ⟪star (b n i) v, restrictProj (lift S) (star (b n i) w)⟫_ℂ := fun n S v w => by
    simp only [Φ, _root_.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hnorm : ∀ n (v : Space), ∑ i, ‖star (b n i) v‖ ^ 2 = ‖v‖ ^ 2 := fun n v => by
    have h := congrArg (fun T : Op => (⟪v, T v⟫_ℂ).re) (hbone n)
    simp only [_root_.sum_apply, inner_sum, Complex.re_sum,
      one_apply_eq_self] at h
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  have hbound : ∀ n S (v w : Space), ‖⟪v, Φ n S w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ := fun n S v w => by
    rw [hterm]
    have hle1 : ∀ u, ‖restrictProj (lift S) u‖ ≤ ‖u‖ := fun u => by
      exact (norm_restrictLin_le (lift S) u).trans_eq (one_mul _)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      ((Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖star (b n i) v‖)
        fun i => ‖star (b n i) w‖).trans ?_))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hle1 _) (norm_nonneg _))
    · rw [hnorm, hnorm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  -- the limit of the averages along an ultrafilter
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hlim : ∀ S v w, ∃ c : ℂ, Tendsto (fun n => ⟪v, Φ n S w⟫_ℂ) p (𝓝 c) := fun S v w => by
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (‖v‖ * ‖w‖)).ultrafilter_le_nhds
      (p.map fun n => ⟪v, Φ n S w⟫_ℂ) (le_principal_iff.2 <| Filter.Eventually.of_forall
        (f := (p : Filter ℕ)) fun n => by simpa using hbound n S v w)
    exact ⟨c, hc⟩
  choose β hβ using hlim
  have hβbound : ∀ S v w, ‖β S v w‖ ≤ ‖v‖ * ‖w‖ := fun S v w =>
    le_of_tendsto' (hβ S v w).norm fun n => hbound n S v w
  have hvec : ∀ S v, ∃ u : Space, ∀ w, β S v w = ⟪u, w⟫_ℂ := fun S v => by
    let φ : Space →ₗ[ℂ] ℂ :=
      { toFun := β S v
        map_add' := fun x y => tendsto_nhds_unique (hβ S v (x + y))
          (by simpa [inner_add_right] using (hβ S v x).add (hβ S v y))
        map_smul' := fun r x => tendsto_nhds_unique (hβ S v (r • x))
          (by simpa [inner_smul_right] using (hβ S v x).const_mul r) }
    refine ⟨(InnerProductSpace.toDual ℂ Space).symm
      (φ.mkContinuous ‖v‖ fun w => hβbound S v w), fun w => ?_⟩
    rw [InnerProductSpace.toDual_symm_apply]
    rfl
  have hvec' : ∀ S w, ∃ t : Space, ∀ v, β S v w = ⟪v, t⟫_ℂ := fun S w => by
    let φ : Space →ₗ[ℂ] ℂ :=
      { toFun := fun v => conj (β S v w)
        map_add' := fun x y => by
          rw [tendsto_nhds_unique (hβ S (x + y) w)
            (by simpa [inner_add_left] using (hβ S x w).add (hβ S y w)), map_add]
        map_smul' := fun r x => by
          rw [tendsto_nhds_unique (hβ S (r • x) w)
            (by simpa [inner_smul_left] using (hβ S x w).const_mul (conj r))]
          simp }
    refine ⟨(InnerProductSpace.toDual ℂ Space).symm (φ.mkContinuous ‖w‖ fun v => by
      simpa [φ, mul_comm] using hβbound S v w), fun v => ?_⟩
    rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
    simp [φ]
  -- the limit commutes with the algebra
  have hcomm : ∀ S v w, ∀ x ∈ algebra, β S v (x w) = β S (star x v) w := fun S v w x hx => by
    obtain ⟨u, hu⟩ := hvec S v
    obtain ⟨t, ht⟩ := hvec' S w
    have hclosed : IsClosed {T : Space →WOT[ℂ] Space | ⟪u, T w⟫_ℂ = ⟪v, T t⟫_ℂ} :=
      isClosed_eq (continuous_iff.mp continuous_id _ _) (continuous_iff.mp continuous_id _ _)
    have hsub : ofCLM '' (⋃ n, (A n : Set Op)) ⊆
        {T : Space →WOT[ℂ] Space | ⟪u, T w⟫_ℂ = ⟪v, T t⟫_ℂ} := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ha
      show ⟪u, a w⟫_ℂ = ⟪v, a t⟫_ℂ
      rw [← hu, ← ContinuousLinearMap.adjoint_inner_left a t v, ← ht]
      refine tendsto_nhds_unique (hβ S v (a w)) ((hβ S _ w).congr' ?_)
      filter_upwards [Ultrafilter.of_le atTop (Ici_mem_atTop m)] with n hn
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun T : Op => ⟪v, T w⟫_ℂ) (hbcomm n _ a (hA hn hm))
    have h := closure_minimal hsub hclosed (hM ▸ Set.mem_image_of_mem ofCLM hx)
    rw [hu, ht, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact h
  let μ : Set F → ℝ := fun S => (β S origin origin).re
  have horigin : ⟪origin, origin⟫_ℂ = 1 := by
    rw [origin, inner_delta_left, delta_apply_self]
  refine false_of_invariant_mean μ (fun S => ?_) ?_ (fun S T hST => ?_) fun g S => ?_
  · refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (hβ S origin origin))
      fun n => ?_
    simp only [Function.comp, hterm, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [lp.inner_eq_tsum]
    set u := star (b n i) origin
    rw [Complex.re_tsum (lp.summable_inner u _)]
    refine tsum_nonneg fun j => ?_
    by_cases hj : j ∈ lift S
    · rw [restrictProj_apply_of_mem _ hj]
      exact inner_self_nonneg (𝕜 := ℂ) (x := u j)
    · rw [restrictProj_apply_of_notMem _ hj]
      simp
  · have hΦ : ∀ n, Φ n Set.univ = 1 := fun n => by
      have h1 : restrictProj (lift (Set.univ : Set F)) = 1 :=
        ContinuousLinearMap.ext fun f => lp.ext (funext fun i =>
          restrictProj_apply_of_mem f (Set.mem_univ _))
      simp only [Φ, h1, mul_one, hbone]
    have h := tendsto_nhds_unique (hβ Set.univ origin origin)
      (tendsto_const_nhds.congr fun n => by rw [hΦ])
    show (β Set.univ origin origin).re = 1
    rw [h, one_apply_eq_self, horigin, Complex.one_re]
  · have hΦ : ∀ n, Φ n (S ∪ T) = Φ n S + Φ n T := fun n => by
      have h1 : restrictProj (lift (S ∪ T)) = restrictProj (lift S) + restrictProj (lift T) := by
        refine ContinuousLinearMap.ext fun f => lp.ext (funext fun i => ?_)
        show restrictProj (lift (S ∪ T)) f i =
          restrictProj (lift S) f i + restrictProj (lift T) f i
        rw [restrictProj_apply, restrictProj_apply, restrictProj_apply]
        by_cases hi : i.1⁻¹ ∈ S
        · have hi' : i.1⁻¹ ∉ T := Set.disjoint_left.1 hST hi
          simp [lift, hi, hi']
        · by_cases hi' : i.1⁻¹ ∈ T <;> simp [lift, hi, hi']
      simp only [Φ, h1, mul_add, add_mul, Finset.sum_add_distrib]
    have h := tendsto_nhds_unique (hβ (S ∪ T) origin origin)
      (((hβ S origin origin).add (hβ T origin origin)).congr fun n => by
        rw [hΦ, ← inner_add_right]; rfl)
    simp [μ, h]
  · have hL : rightShift g⁻¹ origin = leftShift g⁻¹ origin := by
      simp [rightShift, leftShift, origin, permOp_delta]
    have h1 : β S (rightShift g⁻¹ origin) (rightShift g⁻¹ origin) =
        β ((fun k => g * k) ⁻¹' S) origin origin := by
      refine tendsto_nhds_unique (hβ S _ _)
        ((hβ ((fun k => g * k) ⁻¹' S) origin origin).congr fun n => ?_)
      rw [hterm, hterm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hc : ∀ v, star (b n i) (rightShift g⁻¹ v) = rightShift g⁻¹ (star (b n i) v) := fun v =>
        congrArg (fun T : Op => T v)
          (mem_algebra_iff.1 (star_mem (hle n _ (hbmem n i))) g⁻¹).symm
      have hp := congrArg (fun T : Op => T (star (b n i) origin))
        (restrictProj_lift_mul_rightShift S g⁻¹)
      simp only [mul_apply_eq_comp, inv_inv] at hp
      rw [hc, hp]
      exact (LinearIsometryEquiv.inner_map_map (lpReindex _) _ _).symm
    have h2 : β S (leftShift g⁻¹ origin) (leftShift g⁻¹ origin) = β S origin origin := by
      rw [hcomm S _ _ _ (leftShift_mem _), leftShift, star_permOp, origin, permOp_delta,
        permOp_delta, Equiv.symm_apply_apply]
    show (β _ origin origin).re = (β S origin origin).re
    rw [← h1, hL, h2]

/-! ### A countable approximation which is not increasing -/

/-- The first `n` blocks. -/
def cut (n : ℕ) : Op := restrictProj {i : F × ℕ | i.2 < n}

/-- The projection on finitely many blocks lies in the algebra. -/
theorem cut_mem (n : ℕ) : cut n ∈ algebra := by
  refine mem_algebra_iff.2 fun h => ContinuousLinearMap.ext fun f => lp.ext (funext fun i => ?_)
  obtain ⟨a, k⟩ := i
  show rightShift h (cut n f) (a, k) = cut n (rightShift h f) (a, k)
  rw [rightShift, permOp_apply, cut, restrictProj_apply, restrictProj_apply,
    Set.indicator_apply, Set.indicator_apply, permOp_apply]
  refine if_congr ?_ rfl rfl
  rfl

/-- The projection on finitely many blocks is idempotent. -/
theorem cut_mul_self (n : ℕ) : cut n * cut n = cut n :=
  ContinuousLinearMap.ext fun f => lp.ext <| funext fun i => by
    show cut n (cut n f) i = cut n f i
    rw [cut, restrictProj_apply, restrictProj_apply]
    by_cases hi : i ∈ {i : F × ℕ | i.2 < n}
    · rw [Set.indicator_of_mem hi, restrictProj_apply_of_mem _ hi, Set.indicator_of_mem hi]
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]

/-- The permutation which exchanges the first `n` blocks with the next `n` after `m`. -/
def shiftBy (n m : ℕ) : Equiv.Perm ℕ :=
  if h : n ≤ m then
    { toFun := fun k => if k < n then k + m else if m ≤ k ∧ k < m + n then k - m else k
      invFun := fun k => if k < n then k + m else if m ≤ k ∧ k < m + n then k - m else k
      left_inv := fun k => by grind
      right_inv := fun k => by grind }
  else 1

/-- The first `n` blocks move up by `m`. -/
theorem shiftBy_of_lt {n m k : ℕ} (hm : n ≤ m) (hk : k < n) : shiftBy n m k = k + m := by
  simp [shiftBy, hm, hk]

/-- The first `n` blocks, moved to the blocks from `m` on. -/
def moved (n m : ℕ) : Op := blockPerm (shiftBy n m) * cut n

/-- The projection on finitely many blocks is self-adjoint. -/
theorem star_cut (n : ℕ) : star (cut n) = cut n := star_restrictProj _

/-- The initial projection of a moved copy of the first blocks. -/
theorem star_moved_mul_self (n m : ℕ) : star (moved n m) * moved n m = cut n := by
  have hu : star (blockPerm (shiftBy n m)) * blockPerm (shiftBy n m) = 1 := by
    rw [blockPerm, star_permOp]
    refine ext_delta fun i => ?_
    rw [mul_apply_eq_comp, permOp_delta, permOp_delta, Equiv.symm_apply_apply, one_apply_eq_self]
  rw [moved, star_mul, star_cut, mul_assoc, ← mul_assoc (star _), hu, one_mul, cut_mul_self]

/-- The projection on the first blocks on a basis vector. -/
theorem cut_delta (n : ℕ) (i : F × ℕ) :
    cut n (delta i) = if i.2 < n then delta i else 0 := by
  refine lp.ext (funext fun j => ?_)
  by_cases hi : i.2 < n
  · rw [if_pos hi, cut]
    by_cases hj : j ∈ {i : F × ℕ | i.2 < n}
    · rw [restrictProj_apply_of_mem _ hj]
    · rw [restrictProj_apply_of_notMem _ hj, delta_apply_ne]
      rintro rfl
      exact hj hi
  · rw [if_neg hi, cut]
    by_cases hj : j ∈ {i : F × ℕ | i.2 < n}
    · rw [restrictProj_apply_of_mem _ hj, delta_apply_ne]
      · simp
      · rintro rfl
        exact hi hj
    · rw [restrictProj_apply_of_notMem _ hj]
      simp

/-- A moved copy of the first blocks on a basis vector. -/
theorem moved_delta {n m : ℕ} (hm : n ≤ m) (i : F × ℕ) :
    moved n m (delta i) = if i.2 < n then delta (i.1, i.2 + m) else 0 := by
  rw [moved, mul_apply_eq_comp, cut_delta]
  split_ifs with hi
  · rw [blockPerm, permOp_delta]
    congr 1
    exact Prod.ext rfl (shiftBy_of_lt hm hi)
  · simp

/-- A moved copy is orthogonal to the first blocks. -/
theorem cut_mul_moved {n m : ℕ} (hm : n ≤ m) : cut n * moved n m = 0 := by
  refine ext_delta fun i => ?_
  rw [mul_apply_eq_comp, moved_delta hm]
  split_ifs
  · rw [cut_delta, if_neg (by simp only; omega)]
    rfl
  · simp

/-- Two moved copies apart from each other are orthogonal. -/
theorem star_moved_mul_moved {n m m' : ℕ} (hm : n ≤ m) (h : m + n ≤ m') :
    star (moved n m') * moved n m = 0 := by
  refine ext_delta fun i => ext_inner_left ℂ fun v => ?_
  rw [mul_apply_eq_comp, moved_delta hm, _root_.zero_apply, inner_zero_right]
  split_ifs with hi
  · have hz : ∀ j, ⟪delta j, star (moved n m') (delta (i.1, i.2 + m))⟫_ℂ = 0 := fun j => by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        moved_delta (by omega)]
      split_ifs with hj
      · rw [inner_delta_left, delta_apply_ne]
        intro he
        have := congrArg Prod.snd he
        simp only at this
        omega
      · exact inner_zero_left _
    have hzero : star (moved n m') (delta (i.1, i.2 + m)) = 0 :=
      lp.ext (funext fun j => by rw [← inner_delta_left, hz]; rfl)
    rw [hzero, inner_zero_right]
  · simp

/-- The corner has the same matrix coefficients inside the first blocks. -/
theorem cut_apply_apply (n : ℕ) (x : Op) (i j : F × ℕ) (hi : i.2 < n) (hj : j.2 < n) :
    ⟪delta i, (cut n * x * cut n) (delta j)⟫_ℂ = ⟪delta i, x (delta j)⟫_ℂ := by
  have hd : ∀ k : F × ℕ, k.2 < n → cut n (delta k) = delta k := fun k hk => by
    rw [cut_delta, if_pos hk]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hd j hj,
    ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, star_cut,
    hd i hi]

/-- The inner product with a real multiple. -/
theorem real_smul_eq (r : ℝ) (v w : Space) : ⟪v, r • w⟫_ℂ = (r : ℂ) * ⟪v, w⟫_ℂ := by
  rw [show r • w = (r : ℂ) • w from (Complex.coe_smul r w).symm, inner_smul_right]

/-- Convergence of the matrix coefficients of a bounded sequence gives convergence in the weak
operator topology. -/
theorem tendsto_ofCLM {y : ℕ → Op} {x : Op} {C : ℝ} (hC : ∀ n, ‖y n - x‖ ≤ C)
    (h : ∀ i j, Tendsto (fun n => ⟪delta i, (y n - x) (delta j)⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n => ofCLM (y n)) atTop (𝓝 (ofCLM x)) := by
  classical
  have hdense : ∀ v : Space, v ∈ closure (Submodule.span ℂ (Set.range
      (delta : F × ℕ → Space)) : Set Space) := fun v => by
    refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) v)
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun i _ => ?_)
    have hi : (lp.single 2 i (v i) : Space) = v i • delta i := by
      refine lp.ext (funext fun j => ?_)
      show (lp.single 2 i (v i) : Space) j = v i * delta i j
      by_cases hj : j = i
      · subst hj
        rw [lp.single_apply_self, delta_apply_self, mul_one]
      · rw [lp.single_apply_ne _ _ _ hj, delta_apply_ne hj, mul_zero]
    rw [hi]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- bounded functionals which tend to zero on a spanning set tend to zero
  have key : ∀ (f : ℕ → Space →L[ℂ] ℂ) (K : ℝ), (∀ n, ‖f n‖ ≤ K) →
      (∀ i, Tendsto (fun n => f n (delta i)) atTop (𝓝 0)) →
      ∀ v, Tendsto (fun n => f n v) atTop (𝓝 0) := fun f K hK hf v => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK' : (0 : ℝ) ≤ K := (norm_nonneg _).trans (hK 0)
    obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 (hdense v) (ε / (2 * (K + 1))) (by positivity)
    have hw0 : Tendsto (fun n => f n w) atTop (𝓝 0) := by
      clear hvw
      induction hw using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hf i
      | zero => simp
      | add a b _ _ ha hb => simpa using ha.add hb
      | smul r a _ ha => simpa using ha.const_mul r
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hw0 (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have h1 : ‖f n (v - w)‖ ≤ K * dist v w := by
      rw [dist_eq_norm]
      exact ((f n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _))
    have h2 : K * dist v w ≤ ε / 2 := by
      have h3 := (lt_div_iff₀ (by positivity)).1 hvw
      nlinarith [dist_nonneg (x := v) (y := w)]
    have h4 := hN n hn
    rw [dist_zero_right] at h4
    calc ‖f n v‖ = ‖f n (v - w) + f n w‖ := by rw [← map_add, sub_add_cancel]
      _ < ε := lt_of_le_of_lt (norm_add_le _ _) (by linarith)
  rw [tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  -- first the right vector, then the left one
  have hright : ∀ i, Tendsto (fun n => ⟪delta i, (y n - x) v⟫_ℂ) atTop (𝓝 0) := fun i =>
    key (fun n => (innerSL ℂ (delta i)).comp (y n - x)) C (fun n => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm, norm_delta, one_mul]
      exact hC n) (fun j => h i j) v
  have hleft : Tendsto (fun n => ⟪(y n - x) v, w⟫_ℂ) atTop (𝓝 0) :=
    key (fun n => innerSL ℂ ((y n - x) v)) (C * ‖v‖) (fun n => by
      rw [innerSL_apply_norm]
      exact ((y n - x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) (fun i => by
      have := (Complex.continuous_conj.tendsto _).comp (hright i)
      simpa [Function.comp_def, inner_conj_symm, inner_sub_left] using this) w
  have hlim := (Complex.continuous_conj.tendsto _).comp hleft
  rw [map_zero] at hlim
  simpa [Function.comp_def, inner_conj_symm, inner_sub_right, tendsto_sub_nhds_zero_iff,
    _root_.sub_apply] using hlim

open Classical in
/-- The amplified algebra of the free group is the weak closure of a countable union of
finite-dimensional `*`-algebras. -/
theorem exists_countable_family :
    ∃ A : ℕ → StarSubalgebra ℂ Op, (∀ n, FiniteDimensional ℂ (A n)) ∧
      ofCLM '' (algebra : Set Op) = closure (ofCLM '' ⋃ n, (A n : Set Op)) := by
  have : Countable F := inferInstanceAs (Countable (FreeGroup Bool))
  -- a countable set of contractions, dense for the matrix coefficients
  let coeff : Op → (F × ℕ) × (F × ℕ) → ℂ := fun x p => ⟪delta p.1, x (delta p.2)⟫_ℂ
  obtain ⟨D, hD, hdense⟩ :=
    TopologicalSpace.exists_countable_dense (coeff '' {x | x ∈ algebra ∧ ‖x‖ ≤ 1})
  have hne : D.Nonempty := by
    obtain ⟨d, hd⟩ := hdense.nonempty (h := ⟨⟨coeff 0, 0, ⟨zero_mem _, by simp⟩, rfl⟩⟩)
    exact ⟨d, hd⟩
  obtain ⟨e, he⟩ := hD.exists_eq_range hne
  choose z hz hzc using fun k : ℕ => (e k).2
  let a : ℕ → ℕ → Op := fun n k => cut n * z k * cut n
  have hcut : ∀ n, ‖cut n‖ ≤ 1 := fun n =>
    (restrictLin _).mkContinuous_norm_le zero_le_one (norm_restrictLin_le _)
  have hfam : ∀ n k, ∃ (A : StarSubalgebra ℂ Op) (y : Op), FiniteDimensional ℂ A ∧
      (A : Set Op) ⊆ algebra ∧ y ∈ A ∧ ‖y‖ ≤ 4 ∧ cut n * y * cut n = a n k := fun n k => by
    refine SquareZeroDilation.exists_finiteDimensional_corner algebra (star_cut n) (cut_mul_self n)
      (star_moved_mul_self n n) (star_moved_mul_self n (2 * n)) (cut_mul_moved le_rfl)
      (cut_mul_moved (by omega)) (star_moved_mul_moved le_rfl (by omega)) (cut_mem n)
      (mul_mem (blockPerm_mem _) (cut_mem n)) (mul_mem (blockPerm_mem _) (cut_mem n))
      (mul_mem (mul_mem (cut_mem n) (hz k).1) (cut_mem n)) ?_ ?_ ?_
    · refine (norm_mul_le _ _).trans (mul_le_one₀ ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
        (hcut n))
      exact mul_le_one₀ (hcut n) (norm_nonneg _) (hz k).2
    · show cut n * (cut n * z k * cut n) = cut n * z k * cut n
      simp only [← mul_assoc, cut_mul_self]
    · show cut n * z k * cut n * cut n = cut n * z k * cut n
      simp only [mul_assoc, cut_mul_self]
  choose A y hfin hsub hmem hnorm hcorner using hfam
  refine ⟨fun m => A m.unpair.1 m.unpair.2, fun m => hfin _ _, Set.Subset.antisymm ?_
    (closure_subset_algebra (Set.iUnion_subset fun m => hsub _ _))⟩
  rintro _ ⟨x, hx, rfl⟩
  set r : ℝ := ‖x‖ + 1 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set x' : Op := r⁻¹ • x
  have hx' : x' ∈ algebra ∧ ‖x'‖ ≤ 1 := by
    refine ⟨?_, ?_⟩
    · rw [show x' = (r⁻¹ : ℂ) • x by rw [← Complex.ofReal_inv, Complex.coe_smul]; rfl]
      exact algebra.toSubalgebra.smul_mem hx _
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr0)]
      exact inv_mul_le_one_of_le₀ (by rw [hr]; linarith) hr0.le
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
    (hdense ⟨coeff x', x', hx', rfl⟩)
  have hs' : ∀ n, ∃ k, e k = s n := fun n => by
    have := hs n
    rw [he] at this
    exact this
  choose k hk using hs'
  refine mem_closure_of_tendsto (f := fun n => ofCLM (r • y n (k n)))
    (tendsto_ofCLM (C := r * 4 + ‖x‖) (fun n => ?_) fun i j => ?_)
    (Eventually.of_forall fun n => ⟨_, Set.mem_iUnion.2 ⟨Nat.pair n (k n), ?_⟩, rfl⟩)
  · refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left
      (hnorm n _) hr0.le
  · have hc : Tendsto (fun n => coeff (z (k n)) (i, j)) atTop (𝓝 (coeff x' (i, j))) := by
      have h := ((continuous_apply (i, j)).comp continuous_subtype_val).tendsto _ |>.comp hlim
      refine h.congr fun n => ?_
      simp only [Function.comp, ← hk, hzc]
    have hev : ∀ᶠ n in atTop, ⟪delta i, (r • y n (k n) - x) (delta j)⟫_ℂ =
        (r : ℂ) * coeff (z (k n)) (i, j) - (r : ℂ) * coeff x' (i, j) := by
      filter_upwards [eventually_gt_atTop i.2, eventually_gt_atTop j.2] with n hi hj
      have hdil : ⟪delta i, y n (k n) (delta j)⟫_ℂ = coeff (z (k n)) (i, j) := by
        rw [← cut_apply_apply n _ i j hi hj, hcorner, cut_apply_apply n _ i j hi hj]
      have hxx : x = r • x' := by rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
      rw [hxx, _root_.sub_apply, _root_.smul_apply, _root_.smul_apply, inner_sub_right,
        real_smul_eq, real_smul_eq, hdil]
    refine (tendsto_congr' hev).2 ?_
    simpa using (hc.const_mul (r : ℂ)).sub_const ((r : ℂ) * coeff x' (i, j))
  · simp only [Nat.unpair_pair]
    rw [show r • y n (k n) = (r : ℂ) • y n (k n) from (Complex.coe_smul r _).symm]
    exact (A n (k n)).toSubalgebra.smul_mem (hmem n (k n)) _

end FreeGroupAmplification
