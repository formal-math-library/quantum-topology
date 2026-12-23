import Canon.Other.Proofs.FiniteType.DrinfeldQuantization.EnvelopingPower
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Casimir
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.HighestVectors
import Canon.Other.Proofs.QuantumGroup.DrinfeldCategory

/-!
# The Casimir operator and the action of the Casimir tensor

An invariant non-degenerate form on the character lattice of a root datum of finite type gives a
quasitriangular tensor in the Lie algebra extended by the central coordinates. The product of its
factors is the Casimir operator of every weight representation at parameter one and its action in
two legs is the action of the Casimir tensor.

## Main results

* `Canon.WeightRepresentation.exists_casimirData`
* `Canon.WeightRepresentation.isCasimirTensorAction_pairEval`
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Canon.FiniteType

variable {k : Type*} [CommRing k] {g : Type*} [LieRing g] [LieAlgebra k g] {A : Type*} [Ring A]
  [Algebra k A]

/-- The product of the values of the two factors of a tensor. -/
def quadraticValue (ρ : g →ₗ⁅k⁆ A) : g ⊗[k] g →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ TensorProduct.map ρ.toLinearMap ρ.toLinearMap

/-- The quadratic value of a simple tensor. -/
@[simp]
theorem quadraticValue_tmul (ρ : g →ₗ⁅k⁆ A) (a b : g) :
    quadraticValue ρ (a ⊗ₜ b) = ρ a * ρ b := by
  simp [quadraticValue]

/-- The quadratic value commutes with `g` up to the action on the tensor. -/
theorem quadraticValue_lie (ρ : g →ₗ⁅k⁆ A) (x : g) (s : g ⊗[k] g) :
    ρ x * quadraticValue ρ s - quadraticValue ρ s * ρ x = quadraticValue ρ ⁅x, s⁆ := by
  induction s with
  | zero => simp
  | add a b ha hb =>
    rw [lie_add, map_add, map_add, ← ha, ← hb]
    simp only [mul_add, add_mul]
    abel
  | tmul a b =>
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, quadraticValue_tmul, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, mul_sub, sub_mul, mul_assoc]
    abel

/-- The quadratic value of an invariant tensor commutes with `g`. -/
theorem commute_quadraticValue (ρ : g →ₗ⁅k⁆ A) {s : g ⊗[k] g} (hs : IsQuasitriangularTensor s)
    (x : g) : Commute (ρ x) (quadraticValue ρ s) :=
  sub_eq_zero.1 (by rw [quadraticValue_lie, hs.invariant, map_zero])

/-- The quadratic value of a symmetric tensor in the sum of two commuting actions is the sum of
the two values and twice the mixed one. -/
theorem quadraticValue_sum {n : ℕ} (φ : EnvelopingPower k g n →ₐ[k] A) {i j : Fin n} (hij : i ≠ j)
    (ρ σ τ : g →ₗ⁅k⁆ A) (hρ : ∀ x, φ (leg i x) = ρ x) (hσ : ∀ x, φ (leg j x) = σ x)
    (hτ : ∀ x, τ x = ρ x + σ x) {s : g ⊗[k] g} (hs : TensorProduct.comm k g g s = s) :
    quadraticValue τ s = quadraticValue ρ s + quadraticValue σ s +
      2 • φ (EnvelopingPower.placeTwo i j s) := by
  have h : ∀ u, quadraticValue τ u = quadraticValue ρ u + quadraticValue σ u +
      (φ (EnvelopingPower.placeTwo i j u) +
        φ (EnvelopingPower.placeTwo i j (TensorProduct.comm k g g u))) := fun u => by
    induction u with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]; abel
    | tmul a b =>
      simp only [quadraticValue_tmul, TensorProduct.comm_tmul, EnvelopingPower.placeTwo_tmul,
        map_mul, hρ, hσ, hτ, mul_add, add_mul]
      rw [show σ a * ρ b = ρ b * σ a by
        rw [← hρ, ← hσ, ← map_mul, ← map_mul, (commute_leg hij.symm a b).eq]]
      abel
  rw [h, hs, two_nsmul]

end Canon.FiniteType

namespace Canon.WeightRepresentation

open FiniteType SerreAlgebra

attribute [local instance] endAlgebra

universe u v w

variable {k : Type u} [Field k] [CharZero k] {I : Type w} [DecidableEq I] [Fintype I]
  {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ X) (hD : D.IsFiniteType)
  (B : X →ₗ[ℤ] X →ₗ[ℤ] k)

omit [CharZero k] [DecidableEq I] [Fintype I] in
/-- An invariant form is given on a root by the coroot. -/
theorem two_mul_form_root
    (hinv : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) (i : I) (μ : X) :
    2 * B (R.root i) μ = B (R.root i) (R.root i) * (R.coroot i μ : k) := by
  have h := hinv i (R.root i) μ
  simp only [RootDatum.reflection_apply, R.coroot_root, D.a_self, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul] at h
  push_cast at h
  linear_combination h.symm

omit [DecidableEq I] [Fintype I] in
/-- A non-degenerate invariant form is non-zero on every root. -/
theorem form_root_self_ne_zero (hn : Function.Injective (B.liftBaseChange k))
    (hinv : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) (i : I) :
    B (R.root i) (R.root i) ≠ 0 := fun h0 => by
  have h1 : (1 : k) ⊗ₜ[ℤ] R.root i = 0 := hn (by
    refine LinearMap.ext fun μ => ?_
    have := two_mul_form_root B hinv i μ
    rw [h0, zero_mul, mul_eq_zero, or_iff_right (two_ne_zero' k)] at this
    simpa using this)
  have h2 := congrArg (TensorProduct.rid ℤ k ∘ LinearMap.lTensor k (R.coroot i)) h1
  simp [R.coroot_root, D.a_self] at h2

include hD in
/-- A quasitriangular tensor in the extended Lie algebra whose product of factors has the
Casimir value on every weight vector killed by all `e i`. -/
theorem exists_casimirData (hs : ∀ μ ν, B μ ν = B ν μ)
    (hn : Function.Injective (B.liftBaseChange k))
    (hinv : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν) :
    ∃ t : (D.lieAlgebra k × (ι → k)) ⊗[k] (D.lieAlgebra k × (ι → k)), IsQuasitriangularTensor t ∧
      ∀ (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (μ : X), ∀ v ∈ V.weightSpace μ,
        (∀ i, V.E i v = 0) →
          quadraticValue (extendedAction V b hD) t v = PowerSeries.C (casimirValue B R μ) • v := by
  classical
  have hbb := fun i => form_root_self_ne_zero B hn hinv i
  set wv : I → k := fun i => 2 / B (R.root i) (R.root i) with hwv
  have hw0 : ∀ i, wv i ≠ 0 := fun i => div_ne_zero two_ne_zero (hbb i)
  have hBw : ∀ i μ, B (R.root i) μ = (R.coroot i μ : k) / wv i := fun i μ => by
    rw [hwv, div_div_eq_mul_div, eq_div_iff (two_ne_zero' k)]
    linear_combination two_mul_form_root B hinv i μ
  obtain ⟨Bg, hsymm, hinvg, hwg⟩ := exists_invariantForm (k := k) hD wv fun i j => by
    have h1 := hBw i (R.root j)
    have h2 := hBw j (R.root i)
    rw [R.coroot_root] at h1 h2
    rw [hs, h1, div_eq_div_iff (hw0 i) (hw0 j)] at h2
    exact h2.symm
  obtain ⟨t₀, -, hts, hti, hval⟩ := exists_casimirTensor hD hsymm hinvg hwg hw0
  set C₀ : ι → ι → k := fun l m => B (b l) (b m)
  set inl : D.lieAlgebra k →ₗ[k] D.lieAlgebra k × (ι → k) := LinearMap.inl k _ _
  set t : (D.lieAlgebra k × (ι → k)) ⊗[k] (D.lieAlgebra k × (ι → k)) :=
    TensorProduct.map inl inl t₀ +
      ∑ l, ∑ m, C₀ l m • ((0, Pi.single l 1) ⊗ₜ (0, Pi.single m 1)) with ht
  refine ⟨t, ⟨?_, fun x => ?_⟩, fun V μ v hv hE => ?_⟩
  · rw [ht, map_add, map_sum]
    congr 1
    · have : ∀ s, TensorProduct.comm k _ _ (TensorProduct.map inl inl s) =
          TensorProduct.map inl inl (TensorProduct.comm k _ _ s) := fun s => by
        induction s with
        | zero => simp
        | add a c ha hc => simp [ha, hc]
        | tmul a c => simp
      rw [this, hts]
    · rw [Finset.sum_congr rfl fun l _ => map_sum _ _ _, Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by
        simp [C₀, hs (b l) (b m)]
  · obtain ⟨x, c⟩ := x
    have h1 : ∀ s, ⁅((x, c) : D.lieAlgebra k × (ι → k)), TensorProduct.map inl inl s⁆ =
        TensorProduct.map inl inl (TensorProduct.map (LieAlgebra.ad k _ x) LinearMap.id s +
          TensorProduct.map LinearMap.id (LieAlgebra.ad k _ x) s) := fun s => by
      induction s with
      | zero => simp
      | add a d ha hd =>
        simp only [map_add, lie_add] at ha hd ⊢
        rw [ha, hd]
        abel
      | tmul a d =>
        simp [inl, TensorProduct.LieModule.lie_tmul_right, LieRing.of_associative_ring_bracket]
    have h2 : ∀ l, ⁅((x, c) : D.lieAlgebra k × (ι → k)),
        ((0, Pi.single l 1) : D.lieAlgebra k × (ι → k))⁆ = 0 := fun l => by
      simp [LieRing.of_associative_ring_bracket, mul_comm]
    rw [ht, lie_add, h1, hti, map_zero, zero_add, lie_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [lie_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [lie_smul, TensorProduct.LieModule.lie_tmul_right, h2, h2, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero, smul_zero]
  obtain ⟨c, hc⟩ := exists_mulVec_cartan hD fun i => (R.coroot i μ : k)
  have hin : ∀ s, quadraticValue (extendedAction V b hD) (TensorProduct.map inl inl s) =
      quadraticValue (lieAction V) s := fun s => by
    induction s with
    | zero => simp
    | add a d ha hd => simp [ha, hd]
    | tmul a d => simp [inl, extendedAction_apply]
  have hlie : quadraticValue (lieAction V) t₀ v = PowerSeries.C ((∑ i, c i * R.coroot i μ / wv i) +
      ∑ β ∈ hD.finite_positiveRoots.toFinset, ∑ i, (β i : k) * R.coroot i μ / wv i) • v := by
    let _ : Module k V.space := Module.compHom V.space PowerSeries.C
    let ρ : Module.End (PowerSeries k) V.space →ₐ[k] Module.End k V.space :=
      { toFun := fun f =>
          { toFun := f
            map_add' := f.map_add
            map_smul' := fun r x => f.map_smul (PowerSeries.C r) x }
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    let π : D.lieAlgebra k →ₗ⁅k⁆ Module.End k V.space := ρ.toLieHom.comp (lieAction V)
    have hπ : ∀ s, actProduct π s v = quadraticValue (lieAction V) s v := fun s => by
      induction s with
      | zero => simp
      | add a d ha hd => simp [ha, hd]
      | tmul a d => rw [actProduct_tmul, quadraticValue_tmul]; rfl
    rw [← hπ]
    exact hval V.space π v (fun i => (R.coroot i μ : k)) c (fun i => by
        change lieAction V _ v = _
        rw [(lieAction_gen V i).1, V.weightScalar_apply _ hv]
        exact congrArg (· • v) (map_intCast (PowerSeries.C : k →+* PowerSeries k) _).symm)
      (fun i => by
        change lieAction V _ v = 0
        rw [(lieAction_gen V i).2.1]
        exact hE i) hc
  have hcent : ∀ l, extendedAction V b hD ((0, Pi.single l 1) : D.lieAlgebra k × (ι → k)) v =
      PowerSeries.C (centralValue R b hD l μ) • v := fun l => by
    rw [extendedAction_apply, map_zero, zero_add,
      Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp), Pi.single_eq_same, one_smul,
      centralScalar, V.weightScalar_apply _ hv]
  set ζ : ι → k := fun l => centralValue R b hD l μ
  have hζ : ∀ l, ζ l = (b.repr μ l : k) - ∑ i, c i * (b.repr (R.root i) l : k) := fun l => by
    refine congrArg (_ - ·) ?_
    simp only [← hc, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← coordCoefficient_spec b hD l i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  let q : (ι → k) →ₗ[k] (ι → k) →ₗ[k] k :=
    ∑ l, ∑ m, C₀ l m • (LinearMap.proj l).smulRight (LinearMap.proj m : (ι → k) →ₗ[k] k)
  have hq : ∀ x y, q x y = ∑ l, ∑ m, C₀ l m * (x l * y m) := fun x y => by simp [q]
  have hqB : ∀ x y : X, q (fun l => (b.repr x l : k)) (fun l => (b.repr y l : k)) = B x y :=
    fun x y => by
      conv_rhs => rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [hq, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, zsmul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by simp only [C₀]; ring
  have hqζ : q ζ ζ = B μ μ - ∑ i, c i * R.coroot i μ / wv i := by
    have e : ζ = (fun l => (b.repr μ l : k)) -
        ∑ i, c i • (fun l => (b.repr (R.root i) l : k)) :=
      funext fun l => by simp [hζ, Finset.sum_apply]
    have h3 : ∀ i, ∑ j, c j * B (R.root j) (R.root i) = B (R.root i) μ := fun i => by
      rw [Finset.sum_congr rfl fun j _ => congrArg (c j * ·) (hs (R.root j) (R.root i))]
      simp only [hBw, R.coroot_root, ← hc, div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hqB, smul_eq_mul, h3, hs μ]
    simp only [hBw, sub_self, mul_zero, Finset.sum_const_zero, sub_zero, mul_div_assoc]
  have hroots : ∑ β ∈ hD.finite_positiveRoots.toFinset, ∑ i, (β i : k) * R.coroot i μ / wv i =
      ∑ᶠ β ∈ D.positiveRoots, B μ (R.rootHom β) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hD.finite_positiveRoots]
    refine Finset.sum_congr rfl fun β _ => ?_
    conv_rhs => rw [← Finsupp.univ_sum_single β]
    simp only [map_sum, R.rootHom_single, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      zsmul_eq_mul, hs μ, hBw]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ l, quadraticValue (extendedAction V b hD) (∑ m, C₀ l m •
      (((0, Pi.single l 1) : D.lieAlgebra k × (ι → k)) ⊗ₜ[k]
        ((0, Pi.single m 1) : D.lieAlgebra k × (ι → k)))) v =
      PowerSeries.C (∑ m, C₀ l m * (ζ m * ζ l)) • v := fun l => by
    rw [map_sum, LinearMap.sum_apply, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, endAlgebra_smul, LinearMap.smul_apply, quadraticValue_tmul,
      Module.End.mul_apply, hcent, map_smul, hcent, smul_smul, smul_smul, map_mul, map_mul,
      mul_assoc]
  rw [ht, map_add, hin, LinearMap.add_apply, hlie, map_sum, LinearMap.sum_apply,
    Finset.sum_congr rfl fun l _ => hterm l, ← Finset.sum_smul, ← map_sum, ← add_smul, ← map_add]
  rw [casimirValue, ← hroots]
  refine congrArg (fun z => PowerSeries.C z • v) ?_
  have hsum : ∑ l, ∑ m, C₀ l m * (ζ m * ζ l) = q ζ ζ := by
    rw [hq]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  linear_combination hsum + hqζ

variable {b hD B} {t : (D.lieAlgebra k × (ι → k)) ⊗[k] (D.lieAlgebra k × (ι → k))}

/-- The product of the factors of such a tensor is the Casimir operator. -/
theorem isCasimirOperator_quadraticValue (hs : ∀ μ ν, B μ ν = B ν μ)
    (hn : Function.Injective (B.liftBaseChange k))
    (hinv : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν)
    (ht : IsQuasitriangularTensor t)
    (hval : ∀ (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (μ : X), ∀ v ∈ V.weightSpace μ,
      (∀ i, V.E i v = 0) →
        quadraticValue (extendedAction V b hD) t v = PowerSeries.C (casimirValue B R μ) • v)
    (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    IsCasimirOperator B V (quadraticValue (extendedAction V b hD) t) := by
  classical
  have hc := fun x => commute_quadraticValue (extendedAction V b hD) ht x
  have hl : ∀ x, Commute (lieAction V x) (quadraticValue (extendedAction V b hD) t) := fun x => by
    simpa [extendedAction_apply] using hc (x, 0)
  have hE : ∀ i, quadraticValue (extendedAction V b hD) t * V.E i =
      V.E i * quadraticValue (extendedAction V b hD) t := fun i => by
    have := hl (genE k (Matrix.of D.a) i)
    rw [(lieAction_gen V i).2.1] at this
    exact this.eq.symm
  have hF : ∀ i, quadraticValue (extendedAction V b hD) t * V.F i =
      V.F i * quadraticValue (extendedAction V b hD) t := fun i => by
    have := hl (genF k (Matrix.of D.a) i)
    rw [(lieAction_gen V i).2.2] at this
    exact this.eq.symm
  refine ⟨hD, hs, hn, hinv, hE, hF, map_mem_of_comm_coord b _ fun l => ?_, hval V,
    fun T hTE hTF _ hT => ?_⟩
  · rw [← extendedAction_coord V b hD l]
    exact (hc _).eq.symm
  · refine sub_eq_zero.1 (eq_zero_of_highest V hD _ (fun i => ?_) (fun i => ?_) fun μ v hv
      hE' => ?_)
    · rw [sub_mul, mul_sub, hTE, hE]
    · rw [sub_mul, mul_sub, hTF, hF]
    · rw [LinearMap.sub_apply, hT μ v hv hE', hval V μ v hv hE', PowerSeries.algebraMap_eq,
        sub_self]

variable (b hD) in
/-- The action of two legs on a tensor product. -/
def pairEval (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    EnvelopingPower k (D.lieAlgebra k × (ι → k)) 2 →ₐ[k]
      Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) :=
  EnvelopingPower.lift
    ![rightFactor.toLieHom.comp (extendedAction V b hD),
      leftFactor.toLieHom.comp (extendedAction W b hD)]
    fun i j h x y => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · exact commute_factors _ _
      · exact (commute_factors _ _).symm
      · exact absurd rfl h

/-- The values of the action of two legs. -/
theorem pairEval_leg (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))
    (x : D.lieAlgebra k × (ι → k)) :
    pairEval b hD V W (leg 0 x) = (extendedAction V b hD x).rTensor W.space ∧
      pairEval b hD V W (leg 1 x) = (extendedAction W b hD x).lTensor V.space :=
  ⟨EnvelopingPower.lift_leg _ _ 0 x, EnvelopingPower.lift_leg _ _ 1 x⟩

/-- The tensor in two legs is the action of the Casimir tensor. -/
theorem isCasimirTensorAction_pairEval (hs : ∀ μ ν, B μ ν = B ν μ)
    (hn : Function.Injective (B.liftBaseChange k))
    (hinv : ∀ i μ ν, B (R.reflection i μ) (R.reflection i ν) = B μ ν)
    (ht : IsQuasitriangularTensor t)
    (hval : ∀ (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) (μ : X), ∀ v ∈ V.weightSpace μ,
      (∀ i, V.E i v = 0) →
        quadraticValue (extendedAction V b hD) t v = PowerSeries.C (casimirValue B R μ) • v)
    (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    IsCasimirTensorAction B V W (pairEval b hD V W (EnvelopingPower.placeTwo 0 1 t)) := by
  have hop := isCasimirOperator_quadraticValue hs hn hinv ht hval
  refine ⟨_, _, _, hop V, hop W, hop (tensor V W), ?_⟩
  let ρ : D.lieAlgebra k × (ι → k) →ₗ⁅k⁆
      Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) :=
    rightFactor.toLieHom.comp (extendedAction V b hD)
  let σ : D.lieAlgebra k × (ι → k) →ₗ⁅k⁆
      Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) :=
    leftFactor.toLieHom.comp (extendedAction W b hD)
  have hρ : ∀ s, quadraticValue ρ s = rightFactor (quadraticValue (extendedAction V b hD) s) :=
    fun s => by
      induction s with
      | zero => simp
      | add a d ha hd => rw [map_add, map_add, map_add, ha, hd]
      | tmul a d => rw [quadraticValue_tmul, quadraticValue_tmul, map_mul]; rfl
  have hσ : ∀ s, quadraticValue σ s = leftFactor (quadraticValue (extendedAction W b hD) s) :=
    fun s => by
      induction s with
      | zero => simp
      | add a d ha hd => rw [map_add, map_add, map_add, ha, hd]
      | tmul a d => rw [quadraticValue_tmul, quadraticValue_tmul, map_mul]; rfl
  rw [quadraticValue_sum (pairEval b hD V W) (i := 0) (j := 1) (by decide) ρ σ
    (extendedAction (tensor V W) b hD) (fun x => (pairEval_leg V W x).1)
    (fun x => (pairEval_leg V W x).2) (extendedAction_tensor V W b hD) ht.symm, hρ, hσ, two_smul,
    two_smul]
  rfl

end Canon.WeightRepresentation
