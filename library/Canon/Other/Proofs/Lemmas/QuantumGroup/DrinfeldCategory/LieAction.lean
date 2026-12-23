import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Classical
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightRepresentationSupport
import Canon.Other.Proofs.QuantumGroup.WeightRepresentation.Category
import Mathlib.Algebra.Lie.Prod

/-!
# The Lie algebra of a reductive group acting on weight representations at parameter one

The operators of a weight representation at the parameter one satisfy Serre's relations; over
formal power series it is a module of Serre's Lie
algebra, and, with a basis of the character lattice, of its product with the central coordinates:
the coordinate of the weight minus its part in the span of the coroots. Morphisms commute with
this action, it is primitive on tensor products, and a map that commutes with it keeps weights.

## Main definitions

* `Canon.WeightRepresentation.lieAction`: the action of Serre's Lie algebra.
* `Canon.WeightRepresentation.extendedAction`: the action of the product with the central part.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

/-- At parameter one the quantum integers are the integers. -/
theorem qInt_unit_one {R : Type*} [CommRing R] (n : ℤ) : qInt (1 : Rˣ) n = (n : R) := by
  rw [qInt, qNat]
  simp only [one_zpow, Units.val_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rcases le_or_gt 0 n with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · rw [if_neg (not_le.2 h)]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
    simp

namespace SerreAlgebra

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] {A : Matrix I I ℤ}
  {L : Type*} [LieRing L] [LieAlgebra k L]

/-- Homomorphisms out of Serre's Lie algebra that agree on every `e i` and `f i` are equal. -/
theorem lieHom_ext {φ ψ : Matrix.ToLieAlgebra k A →ₗ⁅k⁆ L}
    (he : ∀ i, φ (genE k A i) = ψ (genE k A i)) (hf : ∀ i, φ (genF k A i) = ψ (genF k A i)) :
    φ = ψ :=
  LieHom.ext fun y => eq_top_of_genE_genF_mem A
    { LinearMap.eqLocus φ.toLinearMap ψ.toLinearMap with
      lie_mem' := fun {x y} hx hy => show φ ⁅x, y⁆ = ψ ⁅x, y⁆ by
        rw [φ.map_lie, ψ.map_lie, show φ x = ψ x from hx, show φ y = ψ y from hy] }
    he hf y

omit [DecidableEq I] in
/-- Over a field, in finite type, every vector is in the image of the Cartan matrix. -/
theorem exists_mulVec_cartan [Fintype I] {D : CartanDatum I} {K : Type*} [Field K] [CharZero K]
    (hD : D.IsFiniteType) (r : I → K) : ∃ u : I → K, ∀ i, ∑ j, (D.a i j : K) * u j = r i := by
  let T : (I → K) →ₗ[K] (I → K) :=
    LinearMap.pi fun i => ∑ j, (D.a i j : K) • LinearMap.proj j
  have hT : ∀ u i, T u i = ∑ j, (D.a i j : K) * u j := fun u i => by simp [T]
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun u hu =>
    eq_zero_of_cartan_mulVec hD fun i => (hT u i).symm.trans (congrFun hu i)
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.1 hinj r
  exact ⟨u, fun i => (hT u i).symm.trans (congrFun hu i)⟩

omit [DecidableEq I] in
/-- Over a field, in finite type, every vector is a combination of the rows of the Cartan
matrix. -/
theorem exists_vecMul_cartan [Fintype I] {D : CartanDatum I} {K : Type*} [Field K] [CharZero K]
    (hD : D.IsFiniteType) (r : I → K) : ∃ c : I → K, ∀ i, ∑ j, c j * (D.a j i : K) = r i := by
  obtain ⟨u, hu⟩ := exists_mulVec_cartan hD fun i => r i / D.d i
  refine ⟨fun j => D.d j * u j, fun i => ?_⟩
  have hd : (D.d i : K) ≠ 0 := Nat.cast_ne_zero.2 (D.d_pos i).ne'
  have h := hu i
  rw [eq_div_iff hd, Finset.sum_mul] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : (D.d j : K) * (D.a j i : K) = (D.d i : K) * (D.a i j : K) := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) (D.symmetrizable j i)
  linear_combination u j * hs

end SerreAlgebra

namespace WeightRepresentation

open SerreAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {k : Type u} [Field k]

/-- Endomorphisms of a module over formal power series, as an algebra over the coefficients. -/
abbrev endAlgebra (M : Type*) [AddCommGroup M] [Module (PowerSeries k) M] :
    Algebra k (Module.End (PowerSeries k) M) :=
  ((algebraMap (PowerSeries k) (Module.End (PowerSeries k) M)).comp PowerSeries.C).toAlgebra'
    fun r x => Algebra.commutes (PowerSeries.C r) x

attribute [local instance] endAlgebra

section Operators

variable {M N : Type*} [AddCommGroup M] [Module (PowerSeries k) M] [AddCommGroup N]
  [Module (PowerSeries k) N]

/-- A coefficient acts as the constant series. -/
theorem endAlgebra_smul (c : k) (f : Module.End (PowerSeries k) M) :
    c • f = PowerSeries.C c • f := by
  rw [Algebra.smul_def (PowerSeries.C c) f]
  rfl

/-- The action on the left factor, over the coefficients. -/
def rightFactor : Module.End (PowerSeries k) M →ₐ[k]
    Module.End (PowerSeries k) (M ⊗[PowerSeries k] N) :=
  { (Module.End.rTensorAlgHom (PowerSeries k) M N).toRingHom with
    commutes' := fun c => (Module.End.rTensorAlgHom (PowerSeries k) M N).commutes
      (PowerSeries.C c) }

/-- The action on the right factor, over the coefficients. -/
def leftFactor : Module.End (PowerSeries k) N →ₐ[k]
    Module.End (PowerSeries k) (M ⊗[PowerSeries k] N) :=
  { (Module.End.lTensorAlgHom (PowerSeries k) N M).toRingHom with
    commutes' := fun c => (Module.End.lTensorAlgHom (PowerSeries k) N M).commutes
      (PowerSeries.C c) }

@[simp]
theorem rightFactor_apply (f : Module.End (PowerSeries k) M) :
    rightFactor (N := N) f = f.rTensor N := rfl

@[simp]
theorem leftFactor_apply (f : Module.End (PowerSeries k) N) :
    leftFactor (M := M) f = f.lTensor M := rfl

/-- The two factors commute. -/
theorem commute_factors (f : Module.End (PowerSeries k) M) (g : Module.End (PowerSeries k) N) :
    Commute (rightFactor (N := N) f) (leftFactor (M := M) g) :=
  TensorProduct.ext' fun _ _ => rfl

end Operators

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  [DecidableEq I] (V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

omit [DecidableEq I] in
/-- The operators of a weight representation at parameter one satisfy Serre's
relations, over any ring. -/
theorem isSerreFamily {S : Type u} [CommRing S] (V : WeightRepresentation R (1 : Sˣ)) :
    IsSerreFamily (Matrix.of D.a) (Module.End S V.space)
      (fun i => V.weightScalar fun μ => (R.coroot i μ : S)) V.E V.F := by
  have key : ∀ (x : I → Module.End S V.space) (i j : I), i ≠ j →
      D.quantumSerre (1 : (S)ˣ) x i j = 0 →
      ((fun y => ⁅x i, y⁆)^[(-D.a i j).toNat]) ⁅x i, x j⁆ = 0 := by
    intro x i j hij h
    have ha : D.a i j ≤ 0 := D.a_nonpos hij
    have hit : ∀ (m : ℕ) (y : Module.End S V.space), ((fun z => ⁅x i, z⁆)^[m]) y =
        (ExpAdjoint.adjoint S (x i) ^ m) y := fun m => by
      induction m with
      | zero => intro y; rfl
      | succ m ih =>
        intro y
        rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ih]
        rfl
    rw [hit, ← h, show ⁅x i, x j⁆ = ExpAdjoint.adjoint S (x i) (x j) from rfl,
      ← Module.End.mul_apply, ← pow_succ, ExpAdjoint.adjoint_pow_apply, CartanDatum.quantumSerre,
      show (1 - D.a i j).toNat = (-D.a i j).toNat + 1 by omega]
    simp [qBinom_unit_one]
  refine ⟨fun i j => ?_, fun i => V.ext_weight fun μ v hv => ?_, fun i j h => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · exact V.ext_weight fun μ v hv => by
      simp [LieRing.of_associative_ring_bracket, V.weightScalar_apply _ hv, smul_smul, mul_comm]
  · simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      V.E_F_self i μ v hv, one_pow, qInt_unit_one, V.weightScalar_apply _ hv]
  · rw [LieRing.of_associative_ring_bracket, V.E_F_ne i j h, sub_self]
  · refine V.ext_weight fun μ v hv => ?_
    simp [LieRing.of_associative_ring_bracket, V.weightScalar_apply _ hv,
      V.weightScalar_apply _ (V.E_mem j μ v hv), R.coroot_root, add_smul]
    simp [Int.cast_smul_eq_zsmul]
  · refine V.ext_weight fun μ v hv => ?_
    simp [LieRing.of_associative_ring_bracket, V.weightScalar_apply _ hv,
      V.weightScalar_apply _ (V.F_mem j μ v hv), R.coroot_root, sub_smul]
    simp [Int.cast_smul_eq_zsmul]
  all_goals rcases eq_or_ne i j with rfl | h
  · simp [D.a_self i]
  · exact key V.E i j h (V.serre_E i j h)
  · simp [D.a_self i]
  · exact key V.F i j h (V.serre_F i j h)

/-- The action of Serre's Lie algebra. -/
def lieAction : D.lieAlgebra k →ₗ⁅k⁆ Module.End (PowerSeries k) V.space :=
  SerreAlgebra.lift (isSerreFamily V)

/-- The values of the action on the generators. -/
theorem lieAction_gen (i : I) :
    lieAction V (genH k (Matrix.of D.a) i) =
        V.weightScalar (fun μ => (R.coroot i μ : PowerSeries k)) ∧
      lieAction V (genE k (Matrix.of D.a) i) = V.E i ∧
        lieAction V (genF k (Matrix.of D.a) i) = V.F i :=
  SerreAlgebra.lift_gen (isSerreFamily V) i

omit [DecidableEq I] in
/-- At parameter one every `K i` is the identity. -/
theorem K_one (i : I) : V.K i = 1 ∧ V.Kinv i = 1 :=
  ⟨V.ext_weight fun μ v hv => by simp [V.K_apply i hv, KValue],
    V.ext_weight fun μ v hv => by simp [V.Kinv_apply i hv, KValue]⟩

/-- The action on a tensor product is primitive. -/
theorem lieAction_tensor (x : D.lieAlgebra k) :
    lieAction (tensor V W) x =
      (lieAction V x).rTensor W.space + (lieAction W x).lTensor V.space := by
  let ψ : D.lieAlgebra k →ₗ⁅k⁆ Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space) :=
    { (rightFactor.toLinearMap ∘ₗ (lieAction V).toLinearMap) +
        (leftFactor.toLinearMap ∘ₗ (lieAction W).toLinearMap) with
      map_lie' := fun {y z} => by
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.add_apply,
          LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          LieHom.coe_toLinearMap, LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub,
          map_mul, mul_add, add_mul, (commute_factors (lieAction V z) (lieAction W y)).eq,
          (commute_factors (lieAction V y) (lieAction W z)).eq]
        abel }
  refine LieHom.congr_fun (lieHom_ext (φ := lieAction (tensor V W)) (ψ := ψ) (fun i => ?_)
    fun i => ?_) x
  · refine (lieAction_gen (tensor V W) i).2.1.trans ?_
    change V.tensorE W i = (lieAction V _).rTensor W.space + (lieAction W _).lTensor V.space
    rw [(lieAction_gen V i).2.1, (lieAction_gen W i).2.1]
    exact TensorProduct.ext' fun v w => by simp [tensorE_tmul, (K_one W i).1]
  · refine (lieAction_gen (tensor V W) i).2.2.trans ?_
    change V.tensorF W i = (lieAction V _).rTensor W.space + (lieAction W _).lTensor V.space
    rw [(lieAction_gen V i).2.2, (lieAction_gen W i).2.2]
    exact TensorProduct.ext' fun v w => by simp [tensorF_tmul, (K_one V i).2]

/-- A morphism commutes with the action. -/
theorem lieAction_natural {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)} (f : V ⟶ W)
    (x : D.lieAlgebra k) :
    f.toLinearMap ∘ₗ lieAction V x = lieAction W x ∘ₗ f.toLinearMap := by
  let S : LieSubalgebra k (D.lieAlgebra k) :=
    { carrier := {y | f.toLinearMap ∘ₗ lieAction V y = lieAction W y ∘ₗ f.toLinearMap}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        rw [map_smul, map_smul, endAlgebra_smul, endAlgebra_smul, LinearMap.comp_smul,
          LinearMap.smul_comp, ha]
      lie_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket,
          Module.End.mul_eq_comp, LinearMap.comp_sub, LinearMap.sub_comp] at ha hb ⊢
        rw [← LinearMap.comp_assoc (lieAction V b) (lieAction V a),
          ← LinearMap.comp_assoc (lieAction V a) (lieAction V b), ha, hb, LinearMap.comp_assoc,
          LinearMap.comp_assoc, ha, hb]
        simp only [LinearMap.comp_assoc] }
  refine eq_top_of_genE_genF_mem (Matrix.of D.a) S (fun i => ?_) (fun i => ?_) x
  · change f.toLinearMap ∘ₗ lieAction V _ = lieAction W _ ∘ₗ f.toLinearMap
    rw [(lieAction_gen V i).2.1, (lieAction_gen W i).2.1]
    exact LinearMap.ext fun v => f.comm_E i v
  · change f.toLinearMap ∘ₗ lieAction V _ = lieAction W _ ∘ₗ f.toLinearMap
    rw [(lieAction_gen V i).2.2, (lieAction_gen W i).2.2]
    exact LinearMap.ext fun v => f.comm_F i v

section Central

variable {ι : Type*} (b : Module.Basis ι ℤ X)

/-- The operator that is the `l`-th coordinate on each weight. -/
def coordScalar (l : ι) : Module.End (PowerSeries k) V.space :=
  V.weightScalar fun μ => PowerSeries.C (b.repr μ l : k)

variable [CharZero k]

omit [DecidableEq I] in
/-- A map that commutes with every coordinate keeps weights. -/
theorem map_mem_of_comm_coord {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    (f : V.space →ₗ[PowerSeries k] W.space)
    (h : ∀ l, f ∘ₗ coordScalar V b l = coordScalar W b l ∘ₗ f) (μ : X) :
    ∀ v ∈ V.weightSpace μ, f v ∈ W.weightSpace μ := by
  classical
  intro v hv
  have hne : ∀ ν, ν ≠ μ → W.weightProj ν (f v) = 0 := by
    intro ν hν
    obtain ⟨l, hl⟩ : ∃ l, b.repr ν l ≠ b.repr μ l := by
      by_contra hc
      exact hν (b.repr.injective (Finsupp.ext fun l => not_not.1 fun e => hc ⟨l, e⟩))
    have hP : W.weightProj ν ∘ₗ coordScalar W b l =
        PowerSeries.C (b.repr ν l : k) • W.weightProj ν := W.ext_weight fun γ w hw => by
      rcases eq_or_ne γ ν with rfl | hγ
      · simp [coordScalar, W.weightScalar_apply _ hw, W.weightProj_self hw]
      · simp [coordScalar, W.weightScalar_apply _ hw, W.weightProj_ne hγ hw]
    have e := congrArg (W.weightProj ν) (LinearMap.congr_fun (h l) v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coordScalar, V.weightScalar_apply _ hv,
      map_smul, map_smul] at e
    have e2 := LinearMap.congr_fun hP (f v)
    rw [LinearMap.comp_apply, LinearMap.smul_apply] at e2
    rw [e2, ← sub_eq_zero, ← sub_smul, ← map_sub] at e
    exact ((sub_ne_zero.2 (by exact_mod_cast hl.symm)).isUnit.map PowerSeries.C).smul_eq_zero.1 e
  obtain ⟨s, hs⟩ := W.exists_weights
  have hs' : ∀ γ ∉ insert μ s, W.weightSpace γ = ⊥ := fun γ hγ =>
    hs γ fun hc => hγ (Finset.mem_insert_of_mem hc)
  have hsum := LinearMap.congr_fun (W.sum_weightProj hs') (f v)
  rw [LinearMap.sum_apply, Module.End.one_apply,
    Finset.sum_eq_single μ (fun γ _ hγ => hne γ hγ) (by simp)] at hsum
  exact hsum ▸ W.weightProj_mem μ _

variable [Fintype I] (hD : D.IsFiniteType)

/-- The combination of the `h j` whose bracket with `e i` is the coordinate of the root `α i`. -/
def coordCoefficient (R : RootDatum D X) (l : ι) : I → k :=
  (exists_vecMul_cartan hD fun i => (b.repr (R.root i) l : k)).choose

omit [DecidableEq I] in
/-- The defining property of `coordCoefficient`. -/
theorem coordCoefficient_spec (l : ι) (i : I) :
    ∑ j, coordCoefficient b hD R l j * (D.a j i : k) = (b.repr (R.root i) l : k) :=
  (exists_vecMul_cartan hD fun i => (b.repr (R.root i) l : k)).choose_spec i

variable (R) in
/-- The central coordinate of a weight. -/
def centralValue (l : ι) (μ : X) : k :=
  (b.repr μ l : k) - ∑ j, coordCoefficient b hD R l j * (R.coroot j μ : k)

omit [DecidableEq I] in
/-- The central coordinates are additive. -/
theorem centralValue_add (l : ι) (μ ν : X) :
    centralValue R b hD (k := k) l (μ + ν) =
      centralValue R b hD l μ + centralValue R b hD l ν := by
  simp only [centralValue, map_add, Finsupp.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib]
  ring

omit [DecidableEq I] in
/-- The central coordinates of a simple root vanish. -/
theorem centralValue_root (l : ι) (i : I) : centralValue R b hD (k := k) l (R.root i) = 0 := by
  simp [centralValue, R.coroot_root, coordCoefficient_spec]

/-- The central operators. -/
def centralScalar (l : ι) : Module.End (PowerSeries k) V.space :=
  V.weightScalar fun μ => PowerSeries.C (centralValue R b hD l μ)

/-- The coordinate is the central operator plus the action of the coroots. -/
theorem coordScalar_eq (l : ι) : coordScalar V b l = centralScalar V b hD l +
    lieAction V (∑ j, coordCoefficient (k := k) b hD R l j • genH k (Matrix.of D.a) j) := by
  refine V.ext_weight fun μ v hv => ?_
  simp only [coordScalar, centralScalar, map_sum, map_smul, endAlgebra_smul,
    (lieAction_gen V _).1, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    V.weightScalar_apply _ hv, smul_smul, ← Finset.sum_smul, ← add_smul]
  rw [centralValue, map_sub, map_sum, sub_add_eq_add_sub]
  simp [map_mul]

/-- The central operators commute with the action. -/
theorem commute_centralScalar (l : ι) (x : D.lieAlgebra k) :
    Commute (centralScalar V b hD l) (lieAction V x) := by
  let S : LieSubalgebra k (D.lieAlgebra k) :=
    { carrier := {y | Commute (centralScalar V b hD l) (lieAction V y)}
      add_mem' := fun {a c} ha hc => by
        simpa using Commute.add_right (a := centralScalar V b hD l) ha hc
      zero_mem' := by simp
      smul_mem' := fun c a ha => by
        simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢
        exact Commute.smul_right ha c
      lie_mem' := fun {a c} ha hc => by
        simp only [Set.mem_ofPred_eq, LieHom.map_lie, LieRing.of_associative_ring_bracket]
          at ha hc ⊢
        exact (Commute.mul_right ha hc).sub_right (Commute.mul_right hc ha) }
  refine eq_top_of_genE_genF_mem (Matrix.of D.a) S (fun i => ?_) (fun i => ?_) x
  · change Commute _ (lieAction V _)
    rw [(lieAction_gen V i).2.1]
    exact V.ext_weight fun μ v hv => by
      simp [centralScalar, V.weightScalar_apply _ hv, V.weightScalar_apply _ (V.E_mem i μ v hv),
        centralValue_add, centralValue_root]
  · change Commute _ (lieAction V _)
    rw [(lieAction_gen V i).2.2]
    refine V.ext_weight fun μ v hv => ?_
    have e : centralValue R b hD (k := k) l (μ - R.root i) = centralValue R b hD l μ := by
      have := centralValue_add (R := R) (k := k) b hD l (μ - R.root i) (R.root i)
      rwa [sub_add_cancel, centralValue_root, add_zero, eq_comm] at this
    simp [centralScalar, V.weightScalar_apply _ hv, V.weightScalar_apply _ (V.F_mem i μ v hv), e]

variable [Fintype ι]

/-- The action of the Lie algebra extended by the central coordinates. -/
def extendedAction : D.lieAlgebra k × (ι → k) →ₗ⁅k⁆ Module.End (PowerSeries k) V.space :=
  { (lieAction V).toLinearMap.coprod
      (Fintype.linearCombination k (centralScalar V b hD)) with
    map_lie' := fun {x y} => by
      have hcc : ∀ l m, Commute (centralScalar V b hD l) (centralScalar V b hD m) := fun l m =>
        V.ext_weight fun μ v hv => by
          simp [centralScalar, V.weightScalar_apply _ hv, smul_smul, mul_comm]
      have hc : ∀ (c : ι → k) (u : D.lieAlgebra k),
          Commute (Fintype.linearCombination k (centralScalar V b hD) c) (lieAction V u) := by
        intro c u
        rw [Fintype.linearCombination_apply]
        exact Commute.sum_left _ _ _ fun l _ => (commute_centralScalar V b hD l u).smul_left _
      have hc' : Commute (Fintype.linearCombination k (centralScalar V b hD) x.2)
          (Fintype.linearCombination k (centralScalar V b hD) y.2) := by
        simp only [Fintype.linearCombination_apply]
        exact Commute.sum_left _ _ _ fun l _ => Commute.sum_right _ _ _ fun m _ =>
          ((hcc l m).smul_left _).smul_right _
      have h0 : ⁅x.2, y.2⁆ = 0 := by
        simp [LieRing.of_associative_ring_bracket, mul_comm]
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearMap.coprod_apply,
        LieAlgebra.Prod.bracket_apply, LieHom.coe_toLinearMap, LieHom.map_lie, h0, map_zero,
        add_zero, LieRing.of_associative_ring_bracket, mul_add, add_mul, (hc x.2 y.1).eq,
        (hc y.2 x.1).eq, hc'.eq]
      abel }

/-- The extended action, by components. -/
theorem extendedAction_apply (x : D.lieAlgebra k) (c : ι → k) :
    extendedAction V b hD (x, c) = lieAction V x + ∑ l, c l • centralScalar V b hD l := by
  show ((lieAction V).toLinearMap.coprod (Fintype.linearCombination k (centralScalar V b hD)))
    (x, c) = _
  simp [Fintype.linearCombination_apply]

/-- The coordinates lie in the image of the extended action. -/
theorem extendedAction_coord [DecidableEq ι] (l : ι) :
    extendedAction V b hD
        (∑ j, coordCoefficient (k := k) b hD R l j • genH k (Matrix.of D.a) j, Pi.single l 1) =
      coordScalar V b l := by
  rw [extendedAction_apply, coordScalar_eq V b hD l, add_comm]
  congr 1
  rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)]
  simp

/-- The extended action on a tensor product is primitive. -/
theorem extendedAction_tensor (x : D.lieAlgebra k × (ι → k)) :
    extendedAction (tensor V W) b hD x =
      (extendedAction V b hD x).rTensor W.space + (extendedAction W b hD x).lTensor V.space := by
  obtain ⟨x, c⟩ := x
  rw [extendedAction_apply, extendedAction_apply, extendedAction_apply, lieAction_tensor]
  have h : ∀ l, centralScalar (tensor V W) b hD l =
      ((centralScalar V b hD l).rTensor W.space + (centralScalar W b hD l).lTensor V.space :
        Module.End (PowerSeries k) (V.space ⊗[PowerSeries k] W.space)) := fun l => by
    refine V.ext_tensor W fun μ ν v hv w hw => ?_
    refine ((tensor V W).weightScalar_apply _ (V.tmul_mem_tensorWeightSpace W hv hw)).trans ?_
    simp [centralScalar, V.weightScalar_apply _ hv, W.weightScalar_apply _ hw, centralValue_add,
      add_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  simp only [← rightFactor_apply, ← leftFactor_apply, map_add, map_sum, map_smul] at h ⊢
  simp only [h, smul_add, Finset.sum_add_distrib]
  abel

/-- A morphism commutes with the extended action. -/
theorem extendedAction_natural {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)} (f : V ⟶ W)
    (x : D.lieAlgebra k × (ι → k)) :
    f.toLinearMap ∘ₗ extendedAction V b hD x = extendedAction W b hD x ∘ₗ f.toLinearMap := by
  obtain ⟨x, c⟩ := x
  rw [extendedAction_apply, extendedAction_apply, LinearMap.comp_add, LinearMap.add_comp,
    lieAction_natural f x]
  congr 1
  refine V.ext_weight fun μ v hv => ?_
  simp [endAlgebra_smul, centralScalar, V.weightScalar_apply _ hv,
    W.weightScalar_apply _ (f.map_mem μ v hv), map_sum, map_smul]

omit [CharZero k] [Fintype I] [Fintype ι] in
/-- A map that commutes with the action and keeps weights commutes with every `E i` and `F i`. -/
theorem comm_of_lieAction {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    (f : V.space →ₗ[PowerSeries k] W.space)
    (h : ∀ x, f ∘ₗ lieAction V x = lieAction W x ∘ₗ f) (i : I) :
    (∀ v, f (V.E i v) = W.E i (f v)) ∧ ∀ v, f (V.F i v) = W.F i (f v) :=
  ⟨fun v => by
      have := LinearMap.congr_fun (h (genE k (Matrix.of D.a) i)) v
      rwa [(lieAction_gen V i).2.1, (lieAction_gen W i).2.1] at this,
    fun v => by
      have := LinearMap.congr_fun (h (genF k (Matrix.of D.a) i)) v
      rwa [(lieAction_gen V i).2.2, (lieAction_gen W i).2.2] at this⟩

/-- A map that commutes with the extended action is a morphism. -/
def homOfExtended {V W : WeightRepresentation R (1 : (PowerSeries k)ˣ)}
    (f : V.space →ₗ[PowerSeries k] W.space)
    (h : ∀ x, f ∘ₗ extendedAction V b hD x = extendedAction W b hD x ∘ₗ f) : V ⟶ W where
  toLinearMap := f
  map_mem := map_mem_of_comm_coord b f fun l => by
    classical
    have := h (∑ j, coordCoefficient (k := k) b hD R l j • genH k (Matrix.of D.a) j, Pi.single l 1)
    rwa [extendedAction_coord V b hD l, extendedAction_coord W b hD l] at this
  comm_E i := (comm_of_lieAction f (fun x => by
    have := h (x, 0)
    simpa [extendedAction_apply] using this) i).1
  comm_F i := (comm_of_lieAction f (fun x => by
    have := h (x, 0)
    simpa [extendedAction_apply] using this) i).2

end Central

end WeightRepresentation

end Canon
