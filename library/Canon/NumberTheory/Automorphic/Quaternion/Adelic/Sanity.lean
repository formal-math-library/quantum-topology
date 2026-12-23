import Canon.NumberTheory.Automorphic.Quaternion.Adelic

open Filter TensorProduct RestrictedTensorProduct Matrix MeasureTheory
open scoped RestrictedProduct

noncomputable section

namespace GlobalHeckeAlgebra

variable {V : Type*} {A : V → Type*} [∀ v, NonUnitalSemiring (A v)] [∀ v, Module ℂ (A v)]
  {ε : ∀ v, A v} {P : ∀ v, A v → Prop}

/-- The distinguished tuple `(ε_v)_v`. -/
abbrev unitTuple (ε : ∀ v, A v) : Tuple ε := ⟨ε, Eventually.of_forall fun _ => rfl⟩

section Mul

variable [∀ v, IsScalarTower ℂ (A v) (A v)] [∀ v, SMulCommClass ℂ (A v) (A v)]
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))]

/-- `⊗ ε_v` is an idempotent of `H` when every `ε_v` is. -/
theorem isIdempotentElem_tprod_unitTuple (h : ∀ v, IsIdempotentElem (ε v)) :
    IsIdempotentElem (tprod ℂ ε (unitTuple ε) : GlobalHeckeAlgebra A ε) := by
  unfold IsIdempotentElem
  simp only [RestrictedTensorProduct.mul_def, RestrictedTensorProduct.lmul,
    RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply']
  exact congrArg (tprod ℂ ε) (Subtype.ext (funext fun v => (h v).eq))

/-- `(⊗ ε_v)(⊗ x_v) = ⊗ x_v` when `ε_v x_v = x_v` for every `v`. -/
theorem tprod_unitTuple_mul (x : Tuple ε) (h : ∀ v, ε v * x.1 v = x.1 v) :
    (tprod ℂ ε (unitTuple ε) : GlobalHeckeAlgebra A ε) * tprod ℂ ε x = tprod ℂ ε x := by
  simp only [RestrictedTensorProduct.mul_def, RestrictedTensorProduct.lmul,
    RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply']
  exact congrArg (tprod ℂ ε) (Subtype.ext (funext h))

/-- An elementary idempotent is idempotent when the local elementary idempotents are. -/
theorem IsElementaryIdempotent.isIdempotentElem (hP : ∀ v a, P v a → IsIdempotentElem a)
    {ξ : RestrictedTensorProduct ℂ A ε} (hξ : IsElementaryIdempotent P ξ) : IsIdempotentElem ξ := by
  unfold IsElementaryIdempotent at hξ
  obtain ⟨x, hx, rfl⟩ := hξ
  unfold IsIdempotentElem
  simp only [RestrictedTensorProduct.mul_def, RestrictedTensorProduct.lmul,
    RestrictedTensorProduct.map₂, RestrictedTensorProduct.map₂Aux,
    RestrictedTensorProduct.lift_tprod, RestrictedMultilinearMap.coe_mk, LinearMap.mul_apply']
  exact congrArg (tprod ℂ ε) (Subtype.ext (funext fun v => (hP v _ (hx v)).eq))

end Mul

/-- If every `ε_v` is a local elementary idempotent, `⊗ ε_v` is an elementary idempotent. -/
theorem isElementaryIdempotent_unitTuple (hP : ∀ v, P v (ε v)) :
    IsElementaryIdempotent P (tprod ℂ ε (unitTuple ε)) :=
  ⟨unitTuple ε, hP, rfl⟩

/-- With no local elementary idempotents (and at least one place), nothing is elementary. -/
theorem not_isElementaryIdempotent_of_false [Nonempty V] (ξ : RestrictedTensorProduct ℂ A ε) :
    ¬ IsElementaryIdempotent (fun (v : V) (_ : A v) => False) ξ := by
  unfold IsElementaryIdempotent
  rintro ⟨x, hx, -⟩
  exact hx (Classical.arbitrary V)

/-- `⊗ ε_v ∈ H_1` when every `ε_v` comes from a function. -/
theorem tprod_unitTuple_mem_functionPart (B : ∀ v, Submodule ℂ (A v)) (hB : ∀ v, ε v ∈ B v) :
    tprod ℂ ε (unitTuple ε) ∈ functionPart B :=
  Submodule.subset_span ⟨unitTuple ε, hB, rfl⟩

/-- If at one place no measure comes from a function, `H_1 = 0`. -/
theorem functionPart_eq_bot (B : ∀ v, Submodule ℂ (A v)) (v₀ : V) (hB : B v₀ = ⊥) :
    functionPart (ε := ε) B = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have h0 : x.1 v₀ = 0 := by
    have := hx v₀
    rwa [hB, Submodule.mem_bot] at this
  simpa only [zero_smul, add_zero] using
    (tprod ℂ ε).map_relation x x x v₀ 0 0 (fun _ _ => ⟨rfl, rfl⟩) (by simp only [h0, smul_zero,
      add_zero])

/-- Degenerate case: if one `H_{v₀}` is trivial, so is `H = ⊗_{ε_v} H_v`. -/
theorem subsingleton_of_subsingleton {H : V → Type*} [∀ v, AddCommMonoid (H v)]
    [∀ v, Module ℂ (H v)] {ε : ∀ v, H v} (v₀ : V) [Subsingleton (H v₀)] :
    Subsingleton (GlobalHeckeAlgebra H ε) := by
  have h0 (x : Tuple ε) : tprod ℂ ε x = 0 := by
    simpa only [zero_smul, add_zero] using
      (tprod ℂ ε).map_relation x x x v₀ 0 0 (fun _ _ => ⟨rfl, rfl⟩) (Subsingleton.elim _ _)
  have hc (c : GlobalHeckeAlgebra H ε) : c = 0 := by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (relations ℂ ε) c
    induction f using Finsupp.induction_linear with
    | zero => exact Submodule.Quotient.mk_zero _
    | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, hf, hg]
      exact add_zero (0 : GlobalHeckeAlgebra H ε)
    | single x r =>
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul]
      exact (congrArg (r • ·) (h0 x)).trans (smul_zero r)
  exact ⟨fun a b => (hc a).trans (hc b).symm⟩

/-- `H ≃ H_S ⊗ Ĥ_S` sends `⊗ x_v` to `(⊗_{v ∈ S} x_v) ⊗ (⊗_{v ∉ S} x_v)`. -/
theorem equivTensorAway_tprod {H : V → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module ℂ (H v)]
    (ε : ∀ v, H v) (S : Set V) (hS : S.Finite) (x : Tuple ε) (y : Tuple fun v : ↥Sᶜ => ε v)
    (hy : ∀ v, y.1 v = x.1 v) :
    equivTensorAway ε S hS (tprod ℂ ε x) =
      PiTensorProduct.tprod ℂ (fun v : S => x.1 v) ⊗ₜ RestrictedTensorProduct.tprod ℂ _ y :=
  (lift_tprod _ x).trans <| congrArg (PiTensorProduct.tprod ℂ (fun v : S => x.1 v) ⊗ₜ[ℂ] ·) <|
    congrArg (RestrictedTensorProduct.tprod ℂ _) <| Subtype.ext <| funext fun v => (hy v).symm

end GlobalHeckeAlgebra

namespace QuaternionAlgebra

attribute [local instance] localUnitTopology

variable {F M L : Type*} [Field F] [Ring M] [Algebra F M] [Field L] [Algebra F L]

/-- Every `1 ⊗ b_i` lies in the lattice `L_v`. -/
theorem one_tmul_mem_localLattice (b : Module.Basis (Fin 4) F M) (O : Subring L) (i : Fin 4) :
    (1 : L) ⊗ₜ[F] b i ∈ localLattice b O := by
  simp only [localLattice, Set.mem_ofPred_eq]
  intro j
  rw [← Algebra.TensorProduct.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [O.one_mem, O.zero_mem]

/-- `a ⊗ b_i ∉ L_v` when `a ∉ O`: the lattice is not all of `L ⊗[F] M`. -/
theorem tmul_not_mem_localLattice (b : Module.Basis (Fin 4) F M) (O : Subring L) (i : Fin 4)
    {a : L} (ha : a ∉ O) : a ⊗ₜ[F] b i ∉ localLattice b O := by
  simp only [localLattice, Set.mem_ofPred_eq, not_forall]
  refine ⟨i, ?_⟩
  rw [← Algebra.TensorProduct.basis_repr_symm_apply', map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  exact ha

/-- `M(2, F)` is split over every extension `L`: `L ⊗ M(2, F) ≃ₐ[L] M(2, L)`. -/
theorem isSplitAt_matrix : IsSplitAt F (Matrix (Fin 2) (Fin 2) F) L :=
  ⟨{ (matrixEquivTensor (Fin 2) F L).symm with
    commutes' := fun a => by
      change (matrixEquivTensor (Fin 2) F L).symm (a ⊗ₜ 1) = _
      rw [matrixEquivTensor_apply_symm]
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_one, map_zero, map_one] }⟩

/-- The commutative algebra `F⁴ = Fin 4 → F` (four-dimensional) is split over no `L`. -/
theorem not_isSplitAt_pi : ¬ IsSplitAt F (Fin 4 → F) L := by
  rintro ⟨e⟩
  have h := congrArg e (mul_comm (e.symm (Matrix.single 0 1 1)) (e.symm (Matrix.single 1 0 1)))
  rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply] at h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Matrix.single_mul_single_same, Matrix.single_apply, mul_one] at h00
  exact one_ne_zero h00

section Hecke

variable (L) [TopologicalSpace L] [NonarchimedeanRing L]

/-- The indicator of a compact open subgroup of `G'_v` lies in `H'_v`, bi-invariant or not. -/
theorem indicator_mem_localHeckeAlgebra (K₀ U : Subgroup (L ⊗[F] M)ˣ)
    (hU : IsOpen (U : Set (L ⊗[F] M)ˣ)) (hc : IsCompact (U : Set (L ⊗[F] M)ˣ))
    (hcl : IsClosed (U : Set (L ⊗[F] M)ˣ)) :
    Set.indicator (U : Set (L ⊗[F] M)ˣ) 1 ∈ localHeckeAlgebra F M L K₀ := by
  show HasCompactSupport (Set.indicator (U : Set (L ⊗[F] M)ˣ) (1 : (L ⊗[F] M)ˣ → ℂ)) ∧
    ∃ K : Subgroup (L ⊗[F] M)ˣ, IsOpen (K : Set (L ⊗[F] M)ˣ) ∧ ∀ g, ∀ k ∈ K,
      Set.indicator (U : Set (L ⊗[F] M)ˣ) (1 : (L ⊗[F] M)ˣ → ℂ) (g * k) =
        Set.indicator (U : Set (L ⊗[F] M)ˣ) 1 g
  refine ⟨HasCompactSupport.intro' hc hcl fun x hx => Set.indicator_of_notMem hx _, U, hU,
    fun g k hk => ?_⟩
  by_cases hg : g ∈ U
  · rw [Set.indicator_of_mem (show g * k ∈ (U : Set (L ⊗[F] M)ˣ) from U.mul_mem hg hk),
      Set.indicator_of_mem (show g ∈ (U : Set (L ⊗[F] M)ˣ) from hg)]
    rfl
  · have hgk : g * k ∉ U := fun h => hg (by
      simpa only [mul_inv_cancel_right] using U.mul_mem h (U.inv_mem hk))
    rw [Set.indicator_of_notMem (show g * k ∉ (U : Set (L ⊗[F] M)ˣ) from hgk),
      Set.indicator_of_notMem (show g ∉ (U : Set (L ⊗[F] M)ˣ) from hg)]

/-- The constant function `1` is not in `H'_v` when `G'_v` is not compact. -/
theorem one_not_mem_localHeckeAlgebra (K₀ : Subgroup (L ⊗[F] M)ˣ)
    (h : ¬ CompactSpace (L ⊗[F] M)ˣ) : (1 : (L ⊗[F] M)ˣ → ℂ) ∉ localHeckeAlgebra F M L K₀ := by
  intro hmem
  have hc : HasCompactSupport (1 : (L ⊗[F] M)ˣ → ℂ) := (show HasCompactSupport _ ∧ _ from hmem).1
  exact h (isCompact_univ_iff.mp (IsCompact.of_isClosed_subset hc isClosed_univ
    fun x _ => subset_closure (Function.mem_support.mpr one_ne_zero)))

variable [Module.Finite F M]

/-- `H'_v` is closed under convolution. -/
theorem localConvolution_mem {K₀ : Subgroup (L ⊗[F] M)ˣ} (f g : localHeckeAlgebra F M L K₀) :
    localConvolution F M L K₀ f g ∈ localHeckeAlgebra F M L K₀ :=
  (f * g).2

attribute [local instance] localUnitMeasurableSpace in
/-- For `K₀` compact open, `1_{K₀}` is an idempotent of `H'_v` (`vol(K₀) = 1`). -/
theorem isIdempotentElem_indicator [SecondCountableTopology L] (K₀ : Subgroup (L ⊗[F] M)ˣ)
    (hU : IsOpen (K₀ : Set (L ⊗[F] M)ˣ)) (hc : IsCompact (K₀ : Set (L ⊗[F] M)ˣ)) :
    IsIdempotentElem (⟨_, indicator_mem_localHeckeAlgebra L K₀ K₀ hU hc
      (K₀.isClosed_of_isOpen hU)⟩ : localHeckeAlgebra F M L K₀) := by
  have : BorelSpace (L ⊗[F] M)ˣ := ⟨rfl⟩
  have hex : ∃ μ : Measure (L ⊗[F] M)ˣ, μ.IsHaarMeasure ∧ SFinite μ ∧ μ K₀ = 1 := by
    have : LocallyCompactSpace (L ⊗[F] M)ˣ :=
      hc.locallyCompactSpace_of_mem_nhds_of_group (hU.mem_nhds K₀.one_mem)
    let K' : TopologicalSpace.PositiveCompacts (L ⊗[F] M)ˣ :=
      ⟨⟨K₀, hc⟩, by simpa only [hU.interior_eq] using ⟨1, K₀.one_mem⟩⟩
    exact ⟨Measure.haarMeasure K', inferInstance, inferInstance, Measure.haarMeasure_self⟩
  have hμ : localHaar F M L K₀ K₀ = 1 := by
    unfold localHaar
    rw [dif_pos hex]
    exact hex.choose_spec.2.2
  refine Subtype.ext <| funext fun x => ?_
  change ∫ y, Set.indicator (K₀ : Set (L ⊗[F] M)ˣ) (1 : (L ⊗[F] M)ˣ → ℂ) y *
      Set.indicator (K₀ : Set (L ⊗[F] M)ˣ) 1 (y⁻¹ * x) ∂localHaar F M L K₀ =
    Set.indicator (K₀ : Set (L ⊗[F] M)ˣ) 1 x
  by_cases hx : x ∈ K₀
  · have e : (fun y => Set.indicator (K₀ : Set (L ⊗[F] M)ˣ) (1 : (L ⊗[F] M)ˣ → ℂ) y *
        Set.indicator (K₀ : Set (L ⊗[F] M)ˣ) 1 (y⁻¹ * x)) =
        Set.indicator (K₀ : Set (L ⊗[F] M)ˣ) (fun _ => (1 : ℂ)) := by
      funext y
      by_cases hy : y ∈ K₀
      · rw [Set.indicator_of_mem (SetLike.mem_coe.2 hy), Set.indicator_of_mem
          (SetLike.mem_coe.2 (K₀.mul_mem (K₀.inv_mem hy) hx)),
          Set.indicator_of_mem (SetLike.mem_coe.2 hy)]
        simp only [Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem (fun h => hy (SetLike.mem_coe.1 h)), zero_mul,
          Set.indicator_of_notMem (fun h => hy (SetLike.mem_coe.1 h))]
    rw [e, integral_indicator_const _ (K₀.isClosed_of_isOpen hU).measurableSet,
      Set.indicator_of_mem (SetLike.mem_coe.2 hx), measureReal_def, hμ]
    simp only [ENNReal.toReal_one, one_smul, Pi.one_apply]
  · rw [Set.indicator_of_notMem (fun h => hx (SetLike.mem_coe.1 h))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ K₀
    · have hyx : y⁻¹ * x ∉ K₀ := fun h => hx (by
        simpa only [mul_inv_cancel_left] using K₀.mul_mem hy h)
      simp only [Pi.zero_apply]
      rw [Set.indicator_of_notMem (fun h => hyx (SetLike.mem_coe.1 h)), mul_zero]
    · simp only [Pi.zero_apply]
      rw [Set.indicator_of_notMem (fun h => hy (SetLike.mem_coe.1 h)), zero_mul]

end Hecke

variable {V : Type*} {K : V → Type*} [∀ v, Field (K v)] [∀ v, Algebra F (K v)]
  {O : ∀ v, Subring (K v)}

namespace SplittingFamily

variable (s : SplittingFamily F M K O) (Kst : ∀ v, Subgroup (GL (Fin 2) (K v)))
  (abv : ∀ v, AbsoluteValue (K v) ℝ)

include s in
/-- Almost every place splits. -/
theorem eventually_isSplitAt : ∀ᶠ v in cofinite, IsSplitAt F M (K v) :=
  s.integral.mono fun _ ⟨h, _⟩ => h

/-- At a non-split place the scalars of absolute value `1` lie in `K'_v`. -/
theorem algebraMap_mem_maximalCompact {v : V} (h : ¬ IsSplitAt F M (K v)) (a : (K v)ˣ)
    (ha : abv v a = 1) :
    Units.map (algebraMap (K v) (K v ⊗[F] M) : K v →* K v ⊗[F] M) a ∈
      s.maximalCompact Kst abv v := by
  have := Module.Free.of_basis (Algebra.TensorProduct.basis (K v) s.basis)
  rw [s.maximalCompact_of_not_isSplit Kst abv h, MonoidHom.mem_ker]
  refine Units.ext ?_
  change abv v (Algebra.norm (K v) (algebraMap (K v) (K v ⊗[F] M) (a : K v))) = 1
  rw [Algebra.norm_algebraMap, map_pow, ha, one_pow]

/-- At a non-split place the scalars of absolute value `≠ 1` are not in `K'_v`. -/
theorem algebraMap_not_mem_maximalCompact {v : V} (h : ¬ IsSplitAt F M (K v)) (a : (K v)ˣ)
    (ha : abv v a ≠ 1) :
    Units.map (algebraMap (K v) (K v ⊗[F] M) : K v →* K v ⊗[F] M) a ∉
      s.maximalCompact Kst abv v := by
  have := Module.Free.of_basis (Algebra.TensorProduct.basis (K v) s.basis)
  rw [s.maximalCompact_of_not_isSplit Kst abv h, MonoidHom.mem_ker]
  intro hmem
  have h1 := congrArg Units.val hmem
  change abv v (Algebra.norm (K v) (algebraMap (K v) (K v ⊗[F] M) (a : K v))) = 1 at h1
  rw [Algebra.norm_algebraMap, map_pow,
    Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (K v) s.basis),
    Fintype.card_fin] at h1
  exact ha ((pow_eq_one_iff_of_nonneg ((abv v).nonneg _) (by decide)).mp h1)

/-- At a split place a scalar lies in `K'_v` iff the scalar matrix lies in `K_v`. -/
theorem algebraMap_mem_maximalCompact_iff {v : V} (h : IsSplitAt F M (K v)) (a : (K v)ˣ) :
    Units.map (algebraMap (K v) (K v ⊗[F] M) : K v →* K v ⊗[F] M) a ∈
      s.maximalCompact Kst abv v ↔
    Units.map (algebraMap (K v) (Matrix (Fin 2) (Fin 2) (K v)) :
      K v →* Matrix (Fin 2) (Fin 2) (K v)) a ∈ Kst v := by
  rw [s.maximalCompact_of_isSplit Kst abv h, Subgroup.mem_comap]
  have e : Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))
      (Units.map (algebraMap (K v) (K v ⊗[F] M) : K v →* K v ⊗[F] M) a) =
      Units.map (algebraMap (K v) (Matrix (Fin 2) (Fin 2) (K v)) :
        K v →* Matrix (Fin 2) (Fin 2) (K v)) a :=
    Units.ext ((s.iso v h).commutes (a : K v))
  exact Iff.of_eq (congrArg (· ∈ Kst v) e)

/-- Almost every component of an element of `G'_A` is carried by `θ_v` into `K_v`. -/
theorem adeleGroup_eventually_integral (x : s.adeleGroup Kst abv) :
    ∀ᶠ v in cofinite, ∃ h : IsSplitAt F M (K v),
      Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v)) (x v) ∈ Kst v := by
  filter_upwards [x.2, s.integral] with v hx hv
  obtain ⟨h, -⟩ := hv
  refine ⟨h, ?_⟩
  have hx' : x v ∈ s.maximalCompact Kst abv v := hx
  rw [s.maximalCompact_of_isSplit Kst abv h] at hx'
  exact hx'

/-- A family of local units outside `K'_v` at infinitely many places is not in `G'_A`. -/
theorem not_exists_adeleGroup_of_infinite (g : ∀ v, (K v ⊗[F] M)ˣ)
    (hg : {v | g v ∉ s.maximalCompact Kst abv v}.Infinite) :
    ¬ ∃ x : s.adeleGroup Kst abv, ⇑x = g := by
  rintro ⟨x, rfl⟩
  exact hg (Filter.eventually_cofinite.mp x.2)

/-- A family of local units outside `K'_v` at only finitely many places lies in `G'_A`. -/
theorem exists_adeleGroup_of_finite (g : ∀ v, (K v ⊗[F] M)ˣ)
    (hg : {v | g v ∉ s.maximalCompact Kst abv v}.Finite) :
    ∃ x : s.adeleGroup Kst abv, ⇑x = g :=
  ⟨⟨g, Filter.eventually_cofinite.mpr hg⟩, rfl⟩

/-- In the restricted-product topology of `G'_A`, `∏_v K'_v` is open when every `K'_v` is. -/
theorem isOpen_adeleGroup_forall_mem [∀ v, TopologicalSpace (K v)]
    (hU : ∀ v, IsOpen (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)) :
    IsOpen {x : s.adeleGroup Kst abv | ∀ v, x v ∈ s.maximalCompact Kst abv v} :=
  RestrictedProduct.isOpen_forall_mem hU

/-- `G'_A ≃ G'_S × Ĝ'_S`: the `G'_S`-component of the image of `x` is `(x_v)_{v ∈ S}`. -/
theorem adeleGroupEquivProd_fst_apply (S : Set V) (hS : S.Finite) (x : s.adeleGroup Kst abv)
    (v : S) : (s.adeleGroupEquivProd Kst abv S hS x).1 v = x v :=
  rfl

/-- If `x_v ∈ K'_v` at every `v ∉ S` (whatever `x_v` is at `v ∈ S`), the `Ĝ'_S`-part of the image
of `x` lies in `∏_{v ∉ S} K'_v`: the components outside `K'_v` all go to the `G'_S` factor. -/
theorem adeleGroupEquivProd_snd_mem (S : Set V) (hS : S.Finite) (x : s.adeleGroup Kst abv)
    (hx : ∀ v ∉ S, x v ∈ s.maximalCompact Kst abv v) (w : ↥Sᶜ) :
    (s.adeleGroupEquivProd Kst abv S hS x).2 w ∈ s.maximalCompact Kst abv w :=
  hx w w.2

/-- `θ` is `θ_v` in every component `v ∉ S`. -/
theorem awayEquiv_apply (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v))
    (x : Πʳ (v : ↥Sᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v]) (v : ↥Sᶜ) :
    ((s.awayEquiv Kst abv S hS x v : GL (Fin 2) (K v)) : Matrix (Fin 2) (Fin 2) (K v)) =
      s.iso v (hS v v.2) (x v : K v ⊗[F] M) :=
  rfl

/-- `θ` carries the `K'_v`-component condition exactly onto the `K_v`-component condition. -/
theorem awayEquiv_mem_iff (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v))
    (x : Πʳ (v : ↥Sᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v]) (v : ↥Sᶜ) :
    s.awayEquiv Kst abv S hS x v ∈ Kst v ↔ x v ∈ s.maximalCompact Kst abv v := by
  rw [s.maximalCompact_of_isSplit Kst abv (hS v v.2), Subgroup.mem_comap]
  exact Iff.rfl

/-- `ε'_v(1) = 1`. -/
theorem unitIdempotent_one (v : V) : s.unitIdempotent Kst abv v 1 = 1 :=
  Set.indicator_of_mem (s := (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ))
    (s.maximalCompact Kst abv v).one_mem _

/-- `ε'_v` vanishes off `K'_v`. -/
theorem unitIdempotent_eq_zero {v : V} {g : (K v ⊗[F] M)ˣ}
    (hg : g ∉ s.maximalCompact Kst abv v) : s.unitIdempotent Kst abv v g = 0 :=
  Set.indicator_of_notMem (s := (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)) hg _

/-- `ε'_v ∈ H'_v` when `K'_v` is compact open: the hypothesis of `H'` is satisfiable. -/
theorem unitIdempotent_mem [∀ v, TopologicalSpace (K v)] [∀ v, NonarchimedeanRing (K v)] (v : V)
    (hU : IsOpen (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ))
    (hc : IsCompact (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ))
    (hcl : IsClosed (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)) :
    s.unitIdempotent Kst abv v ∈ localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v) :=
  indicator_mem_localHeckeAlgebra (K v) _ _ hU hc hcl

/-- `θ_v` of a scalar is the scalar matrix: `θ(a ⊗ 1) = a · 1` in every component `v ∉ S`. -/
theorem awayEquiv_algebraMap (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v))
    (x : Πʳ (v : ↥Sᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v]) (v : ↥Sᶜ) (a : K v)
    (hx : (x v : K v ⊗[F] M) = algebraMap (K v) (K v ⊗[F] M) a) :
    ((s.awayEquiv Kst abv S hS x v : GL (Fin 2) (K v)) : Matrix (Fin 2) (Fin 2) (K v)) =
      algebraMap (K v) (Matrix (Fin 2) (Fin 2) (K v)) a := by
  rw [awayEquiv_apply, hx]
  exact (s.iso v (hS v v.2)).commutes a

/-- Degenerate case `S = V`: `Ĝ'_S` is the trivial group. -/
theorem subsingleton_away_univ :
    Subsingleton (Πʳ (v : ↥(Set.univ : Set V)ᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v]) :=
  ⟨fun _ _ => Subtype.ext <| funext fun v => absurd (Set.mem_univ v.1) v.2⟩

/-- For finite `S`, `G'_A ≃ G'_S × Ĝ'_S` keeps the components: `(x_v)_{v ∈ S}` and `x_v`, `v ∉ S`,
and its inverse reassembles them. -/
theorem adeleGroupEquivProd_symm_apply (S : Set V) (hS : S.Finite)
    (y : (∀ v : S, (K v ⊗[F] M)ˣ) ×
      Πʳ (v : ↥Sᶜ), [(K v ⊗[F] M)ˣ, s.maximalCompact Kst abv v]) (v : V) (hv : v ∉ S) :
    (s.adeleGroupEquivProd Kst abv S hS).symm y v = y.2 ⟨v, hv⟩ :=
  dif_neg hv

section Hecke

variable [∀ v, TopologicalSpace (K v)] [∀ v, NonarchimedeanRing (K v)]
  (hε : ∀ v, s.unitIdempotent Kst abv v ∈
    localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))

/-- `ε'_v` is an idempotent of `H'_v` when `K'_v` is compact open. -/
theorem unitIdempotent_isIdempotentElem [Module.Finite F M] [∀ v, SecondCountableTopology (K v)]
    (v : V) (hU : IsOpen (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ))
    (hc : IsCompact (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)) :
    IsIdempotentElem (⟨_, hε v⟩ : localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)) :=
  isIdempotentElem_indicator (K v) _ hU hc

/-- `⊗ ε'_v` is an idempotent of `H'` when every `K'_v` is compact open. -/
theorem isIdempotentElem_tprod_globalHeckeAlgebra [Module.Finite F M]
    [∀ v, SecondCountableTopology (K v)]
    [Fact (∀ᶠ v in cofinite, IsIdempotentElem
      (⟨_, hε v⟩ : localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)))]
    (hU : ∀ v, IsOpen (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ))
    (hc : ∀ v, IsCompact (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)) :
    IsIdempotentElem
      (RestrictedTensorProduct.tprod ℂ _ (GlobalHeckeAlgebra.unitTuple _) :
        s.globalHeckeAlgebra Kst abv hε) :=
  GlobalHeckeAlgebra.isIdempotentElem_tprod_unitTuple fun v =>
    s.unitIdempotent_isIdempotentElem Kst abv hε v (hU v) (hc v)

/-- Degenerate case: a pure tensor of `H'` with a vanishing factor is `0`. -/
theorem globalHeckeAlgebra_tprod_eq_zero (x : Tuple fun v => (⟨_, hε v⟩ :
      localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)))
    (v₀ : V) (h0 : x.1 v₀ = 0) :
    (RestrictedTensorProduct.tprod ℂ _ x : s.globalHeckeAlgebra Kst abv hε) = 0 := by
  simpa only [zero_smul, add_zero] using
    (RestrictedTensorProduct.tprod ℂ _).map_relation x x x v₀ 0 0 (fun _ _ => ⟨rfl, rfl⟩)
      (by simp only [h0, smul_zero, add_zero])

/-- `H'_v ≃ H_v` is the pull-back along `θ_v⁻¹`: its image of `f` takes the value `f(g)` at
`θ_v(g)`. -/
theorem localHeckeEquiv_apply (v : V) (h : IsSplitAt F M (K v))
    (f : localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)) (g : (K v ⊗[F] M)ˣ) :
    (s.localHeckeEquiv Kst abv v h f : GL (Fin 2) (K v) → ℂ)
        (Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v)) g) =
      (f : (K v ⊗[F] M)ˣ → ℂ) g :=
  congrArg f.1 (Units.ext ((s.iso v h).symm_apply_apply (g : K v ⊗[F] M)))

/-- `θ_v` carries `ε'_v = 1_{K'_v}` to `ε_v = 1_{K_v}`. -/
theorem localHeckeEquiv_indicator (v : V) (h : IsSplitAt F M (K v))
    (hε' : Set.indicator (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ) 1 ∈
      localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v))
    (hεG : Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 ∈
      compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ) :
    s.localHeckeEquiv Kst abv v h ⟨_, hε'⟩ = ⟨_, hεG⟩ := by
  refine Subtype.ext <| funext fun g => ?_
  have e : Units.map (s.iso v h : K v ⊗[F] M →* Matrix (Fin 2) (Fin 2) (K v))
      (Units.map ((s.iso v h).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M) g) = g :=
    Units.ext ((s.iso v h).apply_symm_apply (g : Matrix (Fin 2) (Fin 2) (K v)))
  have hmem : Units.map ((s.iso v h).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M) g ∈
      s.maximalCompact Kst abv v ↔ g ∈ Kst v := by
    rw [s.maximalCompact_of_isSplit Kst abv h, Subgroup.mem_comap, e]
  change Set.indicator (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ) 1
    (Units.map ((s.iso v h).symm : Matrix (Fin 2) (Fin 2) (K v) →* K v ⊗[F] M) g) =
      Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 g
  by_cases hg : g ∈ Kst v
  · rw [Set.indicator_of_mem (SetLike.mem_coe.2 (hmem.2 hg)),
      Set.indicator_of_mem (SetLike.mem_coe.2 hg)]
    rfl
  · rw [Set.indicator_of_notMem (fun h' => hg (hmem.1 (SetLike.mem_coe.1 h'))),
      Set.indicator_of_notMem (fun h' => hg (SetLike.mem_coe.1 h'))]

/-- `Ĥ'_S ≃ Ĥ_S` sends a pure tensor `⊗ f_v` to the pure tensor of the pull-backs `f_v ∘ θ_v⁻¹`. -/
theorem awayHeckeEquiv_tprod (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v))
    (hεG : ∀ v : ↥Sᶜ, Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 ∈
      compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ)
    (x : Tuple fun v : ↥Sᶜ =>
      (⟨_, hε v⟩ : localHeckeAlgebra F M (K v) (s.maximalCompact Kst abv v)))
    (y : Tuple fun v : ↥Sᶜ =>
      (⟨_, hεG v⟩ : compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ))
    (hy : ∀ v, y.1 v = s.localHeckeEquiv Kst abv v (hS v v.2) (x.1 v)) :
    s.awayHeckeEquiv Kst abv S hS (fun v => hε v) hεG (RestrictedTensorProduct.tprod ℂ _ x) =
      RestrictedTensorProduct.tprod ℂ _ y :=
  (lift_tprod _ _).trans <| congrArg (RestrictedTensorProduct.tprod ℂ _) <| Subtype.ext <|
    funext fun v => (hy v).symm

/-- The isomorphism `Ĥ'_S ≃ Ĥ_S` sends `⊗ ε'_v` to `⊗ ε_v`. -/
theorem awayHeckeEquiv_tprod_unitTuple (S : Set V) (hS : ∀ v ∉ S, IsSplitAt F M (K v))
    (hεG : ∀ v : ↥Sᶜ, Set.indicator (Kst v : Set (GL (Fin 2) (K v))) 1 ∈
      compactlySupportedSmooth (GL (Fin 2) (K v)) ℂ) :
    s.awayHeckeEquiv Kst abv S hS (fun v => hε v) hεG
        (RestrictedTensorProduct.tprod ℂ _ (GlobalHeckeAlgebra.unitTuple _)) =
      RestrictedTensorProduct.tprod ℂ _ (GlobalHeckeAlgebra.unitTuple _) :=
  (lift_tprod _ _).trans <| congrArg (RestrictedTensorProduct.tprod ℂ _) <| Subtype.ext <|
    funext fun v => s.localHeckeEquiv_indicator Kst abv v (hS v v.2) (hε v) (hεG v)

end Hecke

end SplittingFamily

end QuaternionAlgebra

end
