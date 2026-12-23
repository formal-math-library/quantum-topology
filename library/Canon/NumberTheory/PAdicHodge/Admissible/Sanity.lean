import Canon.Lemmas.ComplementaryLemmas.ScalingAction
import Canon.NumberTheory.PAdicHodge.Admissible
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Instances.Rat

universe u v w

open TensorProduct

namespace PeriodSanity

/-- The group `{±1} = ℤˣ` under a new name, so that it acts on rings only trivially. -/
def Sgn : Type := ℤˣ

/-- The group structure of `ℤˣ`. -/
instance : CommGroup Sgn := inferInstanceAs (CommGroup ℤˣ)

/-- The discrete topology. -/
instance : TopologicalSpace Sgn := ⊥

/-- The discrete topology. -/
instance : DiscreteTopology Sgn := ⟨rfl⟩

/-- `Sgn` acts trivially on every semiring. -/
instance (R : Type*) [Semiring R] : MulSemiringAction Sgn R where
  smul _ r := r
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action commutes with every scalar action. -/
instance (S R : Type*) [Semiring R] [SMul S R] : SMulCommClass Sgn S R := ⟨fun _ _ _ => rfl⟩

/-- The trivial action is continuous. -/
instance (R : Type*) [Semiring R] [TopologicalSpace R] : ContinuousSMul Sgn R := ⟨continuous_snd⟩

/-- The element `-1` of `Sgn`. -/
def sgnNeg : Sgn := (-1 : ℤˣ)

/-- The sign character `Sgn → ℚ`. -/
def sgn : Sgn →* ℚ := (Int.castRingHom ℚ).toMonoidHom.comp (Units.coeHom ℤ)

/-- The sign representation of `Sgn` on `ℚ` (an `E`-linear representation, `E = ℚ`). -/
noncomputable def signRepr : Representation ℚ Sgn ℚ where
  toFun g := sgn g • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

/-- The sign representation as a semilinear `ℚ`-representation (trivial action on `ℚ`). -/
noncomputable def signSemilinear : SemilinearRep Sgn ℚ ℚ where
  act := (Module.toAddMonoidEnd ℚ ℚ).toMonoidHom.comp sgn
  finite := inferInstance
  act_smul g a x := mul_left_comm (sgn g) a x
  continuous_act := continuous_prod_of_discrete_left.mpr fun g =>
    (continuous_const.mul continuous_id : Continuous fun x : ℚ => sgn g * x)

open CategoryTheory MonoidalCategory in
/-- All of `FDRep E G` as an ambient category `Rep(G)` (the source's first guiding
example). -/
def allReps (E : Type u) [Field E] (G : Type v) [Group G] : FDRep.AmbientSubcategory E G where
  property := ⊤
  isClosedUnderSubobjects := ⟨fun _ _ _ => trivial⟩
  isClosedUnderQuotients := ⟨fun _ _ _ => trivial⟩
  isClosedUnderBinaryProducts := ⟨fun _ _ => trivial⟩
  tensor_mem _ _ _ _ := trivial
  dual_mem _ _ := trivial
  exists_finrank_ne_zero := ⟨𝟙_ (FDRep E G), trivial, by
    change Module.finrank E E ≠ 0
    rw [Module.finrank_self]
    exact one_ne_zero⟩

end PeriodSanity

open PeriodSanity

namespace Representation

variable {E : Type u} {G : Type v} (B : Type w) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

/-- `D_B(E) = B^G`: for the trivial line `E`, `b ⊗ 1 ∈ D_B(E)` iff `b ∈ B^G`.
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
theorem tmul_one_mem_periodModule_trivial_iff (b : B) :
    b ⊗ₜ[E] (1 : E) ∈ periodModule B (trivial E G E) ↔ b ∈ FixedPoints.subalgebra E B G := by
  constructor
  · intro h g
    have h' := congrArg (_root_.TensorProduct.rid E B) (h g)
    simpa using h'
  · intro h g
    have hg : g • b = b := h g
    simp [hg]

/-- `α_B(E)` is the identity of `B`: it sends `b ⊗ (1 ⊗ 1)` to `b ⊗ 1`.
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
theorem periodComparison_trivial_tmul_one (b : B) :
    periodComparison B (trivial E G E)
      (b ⊗ₜ ⟨1 ⊗ₜ 1, (tmul_one_mem_periodModule_trivial_iff B 1).2 (one_mem _)⟩) = b ⊗ₜ 1 := by
  rw [periodComparison, LinearMap.liftBaseChange_tmul]
  change b • ((1 : B) ⊗ₜ[E] (1 : E)) = b ⊗ₜ 1
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- The trivial line `E` is `B`-admissible for every `(E,G)`-ring `B`: `α_B(E)` is
bijective.
Catalogue: nt-def-k-admissible-representation-fontaine-s-admissibility-formali. -/
theorem isPeriodAdmissible_trivial : IsPeriodAdmissible B (trivial E G E) := by
  let one : periodModule B (trivial E G E) :=
    ⟨1 ⊗ₜ 1, (tmul_one_mem_periodModule_trivial_iff B 1).2 (one_mem _)⟩
  have key : ∀ d : periodModule B (trivial E G E),
      ∃ c : FixedPoints.subalgebra E B G, d = c • one := fun d => by
    have hd : (d : B ⊗[E] E) = _root_.TensorProduct.rid E B d ⊗ₜ 1 := by
      rw [← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
    have hF : _root_.TensorProduct.rid E B d ∈ FixedPoints.subalgebra E B G :=
      (tmul_one_mem_periodModule_trivial_iff B _).1 (by rw [← hd]; exact d.2)
    refine ⟨⟨_, hF⟩, Subtype.ext (hd.trans ?_)⟩
    change _ = _root_.TensorProduct.rid E B d • ((1 : B) ⊗ₜ[E] (1 : E))
    rw [smul_tmul', smul_eq_mul, mul_one]
  have inv : ∀ y,
      _root_.TensorProduct.rid E B (periodComparison B (trivial E G E) y) ⊗ₜ one = y := by
    intro y
    induction y using _root_.TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, add_tmul, hy, hy']
    | tmul b d =>
      obtain ⟨c, rfl⟩ := key d
      rw [← _root_.TensorProduct.smul_tmul]
      congr 1
      rw [periodComparison, LinearMap.liftBaseChange_tmul]
      change _root_.TensorProduct.rid E B ((c • b) • ((1 : B) ⊗ₜ[E] (1 : E))) = c • b
      rw [smul_tmul', smul_eq_mul, mul_one, _root_.TensorProduct.rid_tmul, one_smul]
  refine ⟨fun y y' h => ?_, fun x => ⟨_root_.TensorProduct.rid E B x ⊗ₜ one, ?_⟩⟩
  · rw [← inv y, ← inv y', h]
  · rw [periodComparison, LinearMap.liftBaseChange_tmul]
    change _root_.TensorProduct.rid E B x • ((1 : B) ⊗ₜ[E] (1 : E)) = x
    rw [smul_tmul', smul_eq_mul, mul_one, ← _root_.TensorProduct.rid_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- `D_B` of the sign representation of `{±1}` on `ℚ`, with `B = ℚ` (trivial action), is zero.
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
theorem periodModule_sign_eq_bot : periodModule ℚ signRepr = ⊥ := by
  have hsg : sgn sgnNeg = -1 := by
    show (((-1 : ℤˣ) : ℤ) : ℚ) = -1
    simp
  have hs : ∀ r : ℚ, sgnNeg • r = r := fun _ => rfl
  have h2 : ∀ z : ℚ ⊗[ℚ] ℚ, _root_.TensorProduct.rid ℚ ℚ
      ((ofDistribMulAction ℚ Sgn ℚ).tprod signRepr sgnNeg z) =
        -_root_.TensorProduct.rid ℚ ℚ z := by
    intro z
    induction z using _root_.TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [signRepr, hs, hsg]
    | add z z' hz hz' => simp only [map_add, hz, hz', neg_add]
  refine (Submodule.eq_bot_iff _).2 fun d hd => ?_
  have h1 := congrArg (_root_.TensorProduct.rid ℚ ℚ) (hd sgnNeg)
  rw [h2] at h1
  have h3 : _root_.TensorProduct.rid ℚ ℚ d + _root_.TensorProduct.rid ℚ ℚ d = 0 := by
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  rw [← two_mul] at h3
  exact (_root_.TensorProduct.rid ℚ ℚ).map_eq_zero_iff.1
    ((mul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- Non-instance: the sign representation of `{±1}` on `ℚ` is not `ℚ`-admissible (`D = 0`).
Catalogue: nt-def-k-admissible-representation-fontaine-s-admissibility-formali. -/
theorem not_isPeriodAdmissible_sign : ¬ IsPeriodAdmissible ℚ signRepr := by
  intro h
  obtain ⟨y, hy⟩ := h.2 (1 ⊗ₜ 1)
  have h0 : ∀ y, periodComparison ℚ signRepr y = 0 := fun y => by
    induction y using _root_.TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b d =>
      have hd : (d : ℚ ⊗[ℚ] ℚ) = 0 := (Submodule.eq_bot_iff _).1 periodModule_sign_eq_bot d d.2
      rw [periodComparison, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, hd, smul_zero]
    | add y y' hy hy' => rw [map_add, hy, hy', add_zero]
  rw [h0] at hy
  have := congrArg (_root_.TensorProduct.rid ℚ ℚ) hy
  simp at this

variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module E V] [AddCommGroup V₁] [Module E V₁]
  [AddCommGroup V₂] [Module E V₂]

/-- The tensor structure map on pure invariant tensors: `(b ⊗ v) ⊗ (b' ⊗ w) ↦ bb' ⊗ (v ⊗ w)`.
Catalogue: nt-con-multiplicative-tensor-structure-map-for-d-b. -/
theorem periodMul_tmul_tmul (ρ₁ : Representation E G V₁) (ρ₂ : Representation E G V₂)
    (b b' : B) (v : V₁) (w : V₂) (hx : b ⊗ₜ[E] v ∈ periodModule B ρ₁)
    (hy : b' ⊗ₜ[E] w ∈ periodModule B ρ₂) :
    (periodMul B ρ₁ ρ₂ (⟨b ⊗ₜ v, hx⟩ ⊗ₜ ⟨b' ⊗ₜ w, hy⟩) : B ⊗[E] (V₁ ⊗[E] V₂)) =
      (b * b') ⊗ₜ (v ⊗ₜ w) := by
  exact AlgebraTensorModule.distribBaseChange_symm_tmul (R := E) (A := B) v w b b'

/-- Unit compatibility: on `D_B(E) ⊗ D_B(E)` the tensor structure map sends `1 ⊗ 1` to the unit
`1 ⊗ (1 ⊗ 1)` of `D_B(E ⊗ E)`.
Catalogue: nt-con-multiplicative-tensor-structure-map-for-d-b. -/
theorem periodMul_one_one (h : (1 : B) ⊗ₜ[E] (1 : E) ∈ periodModule B (trivial E G E)) :
    (periodMul B (trivial E G E) (trivial E G E) (⟨1 ⊗ₜ 1, h⟩ ⊗ₜ ⟨1 ⊗ₜ 1, h⟩) :
      B ⊗[E] (E ⊗[E] E)) = 1 ⊗ₜ (1 ⊗ₜ 1) := by
  rw [periodMul_tmul_tmul, mul_one]

/-- The duality pairing on pure invariant tensors: `⟨b ⊗ v, b' ⊗ φ⟩ = φ(v) · bb'`.
Catalogue: nt-con-duality-pairing-on-d-b. -/
theorem periodPairing_tmul_tmul (ρ : Representation E G V) (b b' : B) (v : V)
    (φ : Module.Dual E V) (hx : b ⊗ₜ[E] v ∈ periodModule B ρ)
    (hy : b' ⊗ₜ[E] φ ∈ periodModule B ρ.dual) :
    (periodPairing B ρ ⟨b' ⊗ₜ φ, hy⟩ ⟨b ⊗ₜ v, hx⟩ : B) = φ v • (b * b') := by
  show AlgebraTensorModule.rid E B B (LinearMap.baseChange B (contractRight E V)
      (periodMul B ρ ρ.dual (⟨b ⊗ₜ v, hx⟩ ⊗ₜ ⟨b' ⊗ₜ φ, hy⟩) :
        B ⊗[E] (V ⊗[E] Module.Dual E V))) = _
  rw [periodMul_tmul_tmul, LinearMap.baseChange_tmul, contractRight_apply,
    AlgebraTensorModule.rid_tmul]

/-- On the trivial line, the pairing of `1 ⊗ 1 ∈ D_B(E)` with `1 ⊗ id ∈ D_B(E*)` is `1`.
Catalogue: nt-con-duality-pairing-on-d-b. -/
theorem periodPairing_trivial_one (hx : (1 : B) ⊗ₜ[E] (1 : E) ∈ periodModule B (trivial E G E))
    (hy : (1 : B) ⊗ₜ[E] (LinearMap.id : Module.Dual E E) ∈ periodModule B (trivial E G E).dual) :
    (periodPairing B (trivial E G E) ⟨1 ⊗ₜ LinearMap.id, hy⟩ ⟨1 ⊗ₜ 1, hx⟩ : B) = 1 := by
  rw [periodPairing_tmul_tmul, LinearMap.id_apply, one_smul, mul_one]

/-- The case `D*_B(E) = B^G`: a linear map `f : E → B` lies in `D*_B(E)` iff `f(1) ∈ B^G`.
Catalogue: nt-def-contravariant-dual-functor-d-b. -/
theorem mem_dualPeriodModule_trivial_iff (f : E →ₗ[E] B) :
    f ∈ dualPeriodModule B (trivial E G E) ↔ f 1 ∈ FixedPoints.subalgebra E B G := by
  constructor
  · intro h g
    have h1 := h g 1
    rw [trivial_apply] at h1
    exact h1.symm
  · intro h g v
    have hv : f v = v • f 1 := by simpa using map_smul f v 1
    have hg : g • f 1 = f 1 := h g
    rw [trivial_apply, hv, smul_comm g v (f 1), hg]

/-- Agreement: `D*_B(V)` is the `G`-invariants of `Hom_E(V, B)` under Mathlib's `linHom`.
Catalogue: nt-def-contravariant-dual-functor-d-b. -/
theorem mem_dualPeriodModule_iff_mem_invariants (ρ : Representation E G V) (f : V →ₗ[E] B) :
    f ∈ dualPeriodModule B ρ ↔ f ∈ (linHom ρ (ofDistribMulAction E G B)).invariants := by
  rw [mem_invariants]
  constructor
  · intro h g
    ext v
    have hv : f (ρ g⁻¹ v) = g⁻¹ • f v := h g⁻¹ v
    simp [hv]
  · intro h g v
    have := LinearMap.congr_fun (h g) (ρ g v)
    simp only [linHom_apply, LinearMap.comp_apply, ofDistribMulAction_apply_apply,
      inv_self_apply] at this
    exact this.symm

variable {W : Type*} [AddCommGroup W] [Module E W]

/-- `D_B` preserves identities: `D_B(id_V) = id_{D_B(V)}`.
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
theorem periodModule.map_id (ρ : Representation E G V) :
    periodModule.map B (IntertwiningMap.id ρ) = LinearMap.id :=
  LinearMap.ext fun d => Subtype.ext <| by
    change (LinearMap.id : V →ₗ[E] V).baseChange B d = d
    rw [LinearMap.baseChange_id, LinearMap.id_apply]

/-- Naturality of `α_B` on pure tensors: `(id_B ⊗ f)(α_B(V)(b ⊗ d)) = α_B(W)(b ⊗ D_B(f)(d))`.
Catalogue: nt-def-the-functor-d-b-and-the-comparison-map-v. -/
theorem periodComparison_map_tmul {ρ : Representation E G V} {σ : Representation E G W}
    (f : ρ.IntertwiningMap σ) (b : B) (d : periodModule B ρ) :
    f.toLinearMap.baseChange B (periodComparison B ρ (b ⊗ₜ d)) =
      periodComparison B σ (b ⊗ₜ periodModule.map B f d) := by
  rw [periodComparison, periodComparison, LinearMap.liftBaseChange_tmul,
    LinearMap.liftBaseChange_tmul, LinearMap.map_smul]
  rfl

/-- `D*_B` on morphisms is precomposition: `D*_B(f)(φ)(v) = φ(f(v))`.
Catalogue: nt-def-contravariant-dual-functor-d-b. -/
theorem dualPeriodModule.map_apply {ρ : Representation E G V} {σ : Representation E G W}
    (f : ρ.IntertwiningMap σ) (φ : dualPeriodModule B σ) (v : V) :
    (dualPeriodModule.map B f φ : V →ₗ[E] B) v = (φ : W →ₗ[E] B) (f v) :=
  rfl

/-- Every element of `D_B(E)` is `c · (1 ⊗ 1)` with `c ∈ F`. -/
theorem exists_eq_smul_periodModule_trivial
    (h1 : (1 : B) ⊗ₜ[E] (1 : E) ∈ periodModule B (trivial E G E))
    (d : periodModule B (trivial E G E)) :
    ∃ c : FixedPoints.subalgebra E B G, d = c • ⟨1 ⊗ₜ 1, h1⟩ := by
  have hd : (d : B ⊗[E] E) = _root_.TensorProduct.rid E B d ⊗ₜ 1 := by
    rw [← _root_.TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
  have hF : _root_.TensorProduct.rid E B d ∈ FixedPoints.subalgebra E B G :=
    (tmul_one_mem_periodModule_trivial_iff B _).1 (by rw [← hd]; exact d.2)
  refine ⟨⟨_, hF⟩, Subtype.ext (hd.trans ?_)⟩
  change _ = _root_.TensorProduct.rid E B d • ((1 : B) ⊗ₜ[E] (1 : E))
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- If `D_B(E) = F · one`, then `D_B(E) ⊗_F D_B(E) = F · (one ⊗ one)`. -/
theorem exists_eq_smul_tmul_of_forall_eq_smul {one : periodModule B (trivial E G E)}
    (key : ∀ d : periodModule B (trivial E G E), ∃ c : FixedPoints.subalgebra E B G, d = c • one)
    (x : periodModule B (trivial E G E) ⊗[FixedPoints.subalgebra E B G]
      periodModule B (trivial E G E)) :
    ∃ c : FixedPoints.subalgebra E B G, x = c • (one ⊗ₜ one) := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul d d' =>
    obtain ⟨c, rfl⟩ := key d
    obtain ⟨c', rfl⟩ := key d'
    exact ⟨c * c', by rw [tmul_smul, ← smul_tmul', smul_smul, mul_comm]⟩
  | add x y hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨c', rfl⟩ := hy
    exact ⟨c + c', (add_smul _ _ _).symm⟩

/-- On the trivial line the tensor structure map `D_B(E) ⊗_F D_B(E) → D_B(E ⊗ E)` is bijective
(the unit constraint is an isomorphism), for every `(E,G)`-ring `B`.
Catalogue: nt-con-multiplicative-tensor-structure-map-for-d-b. -/
theorem periodMul_trivial_bijective :
    Function.Bijective (periodMul B (trivial E G E) (trivial E G E)) := by
  have h1 := (tmul_one_mem_periodModule_trivial_iff (E := E) (G := G) B 1).2 (one_mem _)
  let one : periodModule B (trivial E G E) := ⟨1 ⊗ₜ 1, h1⟩
  have key : ∀ d : periodModule B (trivial E G E), ∃ c : FixedPoints.subalgebra E B G,
      d = c • one := exists_eq_smul_periodModule_trivial B h1
  have span := exists_eq_smul_tmul_of_forall_eq_smul B key
  let r : B ⊗[E] (E ⊗[E] E) ≃ₗ[E] B :=
    (_root_.TensorProduct.congr (LinearEquiv.refl E B) (_root_.TensorProduct.lid E E)).trans
      (_root_.TensorProduct.rid E B)
  have hr : ∀ c : B, r (c ⊗ₜ (1 ⊗ₜ 1)) = c := fun c => by
    simp [r]
  have hs : ∀ c : B, r.symm c = c ⊗ₜ (1 ⊗ₜ 1) := fun c => by
    simp only [r, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      _root_.TensorProduct.rid_symm_apply, _root_.TensorProduct.congr_symm_tmul,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply, _root_.TensorProduct.lid_symm_apply]
  have hz : ∀ z : B ⊗[E] (E ⊗[E] E), z = r z ⊗ₜ (1 ⊗ₜ 1) := fun z => by
    rw [← hs, r.symm_apply_apply]
  have hmul : ∀ c : FixedPoints.subalgebra E B G,
      (periodMul B (trivial E G E) (trivial E G E) (c • (one ⊗ₜ one)) :
        B ⊗[E] (E ⊗[E] E)) = (c : B) ⊗ₜ (1 ⊗ₜ 1) := fun c => by
    rw [map_smul, Submodule.coe_smul, periodMul_tmul_tmul, mul_one]
    change (c : B) • ((1 : B) ⊗ₜ[E] ((1 : E) ⊗ₜ[E] (1 : E))) = _
    rw [smul_tmul', smul_eq_mul, mul_one]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · obtain ⟨c, rfl⟩ := span x
    obtain ⟨c', rfl⟩ := span y
    have h := congrArg
      (fun z : periodModule B ((trivial E G E).tprod (trivial E G E)) =>
        r (z : B ⊗[E] (E ⊗[E] E))) hxy
    simp only [hmul, hr] at h
    rw [show c = c' from Subtype.ext h]
  · have hc : r z ∈ FixedPoints.subalgebra E B G := fun g => by
      have h := congrArg r (z.2 g)
      rw [hz z] at h
      simpa [hr] using h
    exact ⟨⟨r z, hc⟩ • (one ⊗ₜ one), Subtype.ext ((hmul _).trans (hz z).symm)⟩

/-- Every element of `D_B(E*)` is `c · (1 ⊗ id)` with `c ∈ F`. -/
theorem exists_eq_smul_periodModule_trivial_dual
    (hD : (1 : B) ⊗ₜ[E] (LinearMap.id : Module.Dual E E) ∈ periodModule B (trivial E G E).dual)
    (y : periodModule B (trivial E G E).dual) :
    ∃ c : FixedPoints.subalgebra E B G, y = c • ⟨1 ⊗ₜ LinearMap.id, hD⟩ := by
  let r : B ⊗[E] Module.Dual E E ≃ₗ[E] B :=
    (_root_.TensorProduct.congr (LinearEquiv.refl E B) (LinearMap.ringLmapEquivSelf E E E)).trans
      (_root_.TensorProduct.rid E B)
  have hr : ∀ c : B, r (c ⊗ₜ LinearMap.id) = c := fun c => by
    simp [r]
  have hz : ∀ z : B ⊗[E] Module.Dual E E, z = r z ⊗ₜ LinearMap.id := fun z => by
    conv_lhs => rw [← r.symm_apply_apply z]
    simp only [r, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      _root_.TensorProduct.rid_symm_apply, _root_.TensorProduct.congr_symm_tmul,
      LinearEquiv.refl_symm, LinearEquiv.refl_apply]
    congr 1
    ext
    simp [LinearMap.ringLmapEquivSelf]
  have hc : r y ∈ FixedPoints.subalgebra E B G := fun g => by
    have h := congrArg r (y.2 g)
    rw [hz y] at h
    simpa [Module.Dual.transpose_apply, hr] using h
  refine ⟨⟨r y, hc⟩, Subtype.ext ((hz y).trans ?_)⟩
  change _ = r y • ((1 : B) ⊗ₜ[E] (LinearMap.id : Module.Dual E E))
  rw [smul_tmul', smul_eq_mul, mul_one]

/-- On the trivial line the duality pairing is perfect: `periodPairing : D_B(E*) → D_B(E)^∨` is
bijective, for every `(E,G)`-ring `B`.
Catalogue: nt-con-duality-pairing-on-d-b. -/
theorem periodPairing_trivial_bijective :
    Function.Bijective (periodPairing B (trivial E G E)) := by
  have h1 := (tmul_one_mem_periodModule_trivial_iff (E := E) (G := G) B 1).2 (one_mem _)
  let one : periodModule B (trivial E G E) := ⟨1 ⊗ₜ 1, h1⟩
  have hD : (1 : B) ⊗ₜ[E] (LinearMap.id : Module.Dual E E) ∈
      periodModule B (trivial E G E).dual := fun g => by
    simp [Module.Dual.transpose_apply]
  let oneD : periodModule B (trivial E G E).dual := ⟨1 ⊗ₜ LinearMap.id, hD⟩
  have spanD : ∀ y : periodModule B (trivial E G E).dual,
      ∃ c : FixedPoints.subalgebra E B G, y = c • oneD :=
    exists_eq_smul_periodModule_trivial_dual B hD
  have hpair : periodPairing B (trivial E G E) oneD one = 1 :=
    Subtype.ext (periodPairing_trivial_one B h1 hD)
  refine ⟨fun y y' hyy => ?_, fun l => ?_⟩
  · obtain ⟨c, rfl⟩ := spanD y
    obtain ⟨c', rfl⟩ := spanD y'
    have h := LinearMap.congr_fun hyy one
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hpair,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
    rw [h]
  · refine ⟨(l one : FixedPoints.subalgebra E B G) • oneD, LinearMap.ext fun x => ?_⟩
    obtain ⟨c, rfl⟩ := exists_eq_smul_periodModule_trivial B h1 x
    rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply, hpair,
      LinearMap.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

end Representation

namespace PeriodSanity

section Domain

variable {E G : Type u} (B : Type*) [Field E] [Group G] [CommRing B] [Algebra E B]
  [MulSemiringAction G B] [SMulCommClass G E B]

local notation "𝔽" => FixedPoints.subalgebra E B G

/-- Helper (Fontaine, remark after 1.4.1): under (G-R3), `F = B^G` is a field. -/
theorem isField_fixedPoints [Nontrivial B]
    (hB : ∀ b : B, b ≠ 0 → (∀ g : G, ∃ c : E, g • b = c • b) → IsUnit b) : IsField (𝔽) where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm a b := Subtype.ext (mul_comm (a : B) b)
  mul_inv_cancel {a} ha := by
    obtain ⟨u, hu⟩ := hB a (fun h => ha (Subtype.ext h)) fun g => ⟨1, (a.2 g).trans
      (one_smul E (a : B)).symm⟩
    refine ⟨⟨(u⁻¹ : Bˣ), fun g => ?_⟩, Subtype.ext (hu ▸ u.mul_inv)⟩
    have h1 : g • ((u : B) * (u⁻¹ : Bˣ)) = 1 := by rw [u.mul_inv, smul_one]
    rw [smul_mul', hu, show g • (a : B) = a from a.2 g, ← hu] at h1
    exact u.mul_right_inj.1 (h1.trans u.mul_inv.symm)

variable {V : Type*} [AddCommGroup V] [Module E V] (ρ : Representation E G V)

/-- `G` acts semilinearly on `B ⊗_E V`: `g(b · y) = g(b) · g(y)`. -/
theorem tprod_smul (g : G) (b : B) (y : B ⊗[E] V) :
    (Representation.ofDistribMulAction E G B).tprod ρ g (b • y) =
      (g • b) • (Representation.ofDistribMulAction E G B).tprod ρ g y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul b' v => simp [smul_tmul', smul_mul']
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]

variable [IsDomain B]

/-- Helper (Fontaine 1.6.1, Artin's argument): `G`-invariant vectors of `B ⊗_E V` that are
`F`-linearly independent are `B`-linearly independent, for a domain `B` whose fractions `b'/b` fixed
by `G` lie in `F`. -/
theorem linearIndependent_of_invariant {ι : Type*}
    (hB : ∀ b b' : B, b ≠ 0 → (∀ g : G, g • b * b' = b * g • b') → ∃ c : 𝔽, b' = c * b)
    (d : ι → B ⊗[E] V)
    (hd : ∀ i (g : G), (Representation.ofDistribMulAction E G B).tprod ρ g (d i) = d i)
    (hli : LinearIndependent (𝔽) d) : LinearIndependent B d := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro c hc i hi
  by_contra hci
  have hfix : ∀ j ∈ s, ∃ e : 𝔽, c j = e * c i := by
    refine fun j hj => hB _ _ hci fun g => ?_
    have h0 : ∑ k ∈ s, (c i * g • c k - g • c i * c k) • d k = 0 := by
      have h : ∑ k ∈ s, (g • c k) • d k = 0 := by
        rw [← map_zero ((Representation.ofDistribMulAction E G B).tprod ρ g), ← hc, map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [tprod_smul, hd]
      calc ∑ k ∈ s, (c i * g • c k - g • c i * c k) • d k =
            ∑ k ∈ s, (c i • (g • c k) • d k - (g • c i) • c k • d k) :=
            Finset.sum_congr rfl fun k _ => (sub_smul (c i * g • c k) _ (d k)).trans
              (congrArg₂ (· - ·) (mul_smul (c i) _ _) (mul_smul (g • c i) _ _))
        _ = 0 := by rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, h, hc,
          smul_zero, smul_zero, sub_zero]
    have h1 : ∑ k ∈ s.erase i, (c i * g • c k - g • c i * c k) • d k = 0 := by
      rw [Finset.sum_erase s (by rw [mul_comm, sub_self, zero_smul])]
      exact h0
    by_cases hji : j = i
    · rw [hji, mul_comm]
    · exact (sub_eq_zero.1 (ih _ (Finset.erase_ssubset hi) _ h1 j
        (Finset.mem_erase.2 ⟨hji, hj⟩))).symm
  choose! e he using hfix
  have h2 : c i • ∑ j ∈ s, e j • d j = 0 := by
    rw [← hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [he j hj, mul_comm, mul_smul, Subalgebra.smul_def]
  have h3 := linearIndependent_iff'.1 hli s e ((smul_eq_zero_iff_right hci).1 h2) i hi
  exact hci (by rw [he i hi, h3, ZeroMemClass.coe_zero, zero_mul])

/-- (G-R2) for a domain `B` whose fractions fixed by `G` lie in the field `F`. -/
theorem injective_periodComparison_of_isDomain (hF : IsField (𝔽))
    (hB : ∀ b b' : B, b ≠ 0 → (∀ g : G, g • b * b' = b * g • b') → ∃ c : 𝔽, b' = c * b) :
    Function.Injective (Representation.periodComparison B ρ) := by
  have : Module.Free (𝔽) (Representation.periodModule B ρ) := by
    let _ : Field (𝔽) := hF.toField
    exact Module.Free.of_divisionRing (𝔽) (Representation.periodModule B ρ)
  let b := Module.Free.chooseBasis (𝔽) (Representation.periodModule B ρ)
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis B b).span_eq ?_
  have hb : Representation.periodComparison B ρ ∘ Algebra.TensorProduct.basis B b =
      fun i => (b i : B ⊗[E] V) := by
    funext i
    rw [Function.comp_apply, Algebra.TensorProduct.basis_apply, Representation.periodComparison,
      LinearMap.liftBaseChange_tmul, one_smul, Submodule.subtype_apply]
  rw [hb]
  have hF : LinearIndependent (𝔽) fun i => (b i : B ⊗[E] V) := by
    have h0 : LinearIndependent (𝔽) b := b.linearIndependent
    rw [linearIndependent_iff'ₛ] at h0 ⊢
    intro t c c' hc i hi
    refine h0 t c c' (Subtype.ext ?_) i hi
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using hc
  exact linearIndependent_of_invariant B ρ hB _ (fun i g => (b i).2 g) hF

end Domain

/-- (G-R2) for a field `B`: `α_B(V) : B ⊗_F D_B(V) → B ⊗_E V` is injective. -/
theorem injective_periodComparison_of_field {E G : Type u} (B : Type*) [Field E] [Group G] [Field B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] {V : Type*} [AddCommGroup V]
    [Module E V] (ρ : Representation E G V) :
    Function.Injective (Representation.periodComparison B ρ) :=
  injective_periodComparison_of_isDomain B ρ
    (isField_fixedPoints B fun _ hb _ => isUnit_iff_ne_zero.2 hb) fun b b' hb h =>
      ⟨⟨b' / b, fun g => by
        have hg : g • b ≠ 0 := (smul_ne_zero_iff_ne g).2 hb
        rw [smul_div₀', div_eq_div_iff hg hb, mul_comm, ← h g, mul_comm]⟩,
        (div_mul_cancel₀ b' hb).symm⟩

end PeriodSanity

namespace MulSemiringAction

/-- Degenerate: the zero ring is not `G`-regular (`G`-regular rings are nonzero), for every
`Rep(G)`.
Catalogue: nt-def-g-regular-ring. -/
theorem not_isGRegular_of_subsingleton (E : Type u) (G : Type v) (B : Type w) [Field E] [Group G]
    [CommRing B] [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] [Subsingleton B]
    (R : FDRep.AmbientSubcategory E G) : ¬ IsGRegular E G B R :=
  fun h => not_nontrivial B h.nontrivial

/-- Non-instance (G-R3): `ℚ[X]` with trivial action of `{±1}` is not `G`-regular, for every
`Rep(G)`, as `ℚ·X` is `G`-stable and `X` is not a unit.
Catalogue: nt-def-g-regular-ring. -/
theorem not_isGRegular_polynomial (R : FDRep.AmbientSubcategory ℚ Sgn) :
    ¬ IsGRegular ℚ Sgn (Polynomial ℚ) R := fun h =>
  Polynomial.not_isUnit_X (h.isUnit_of_smul_mem_line Polynomial.X Polynomial.X_ne_zero
    fun _ => ⟨1, (one_smul ℚ Polynomial.X).symm⟩)

/-- Fontaine, remark after 1.4.1: the invariants `F = B^G` of a `G`-regular ring are a field.
Catalogue: nt-def-g-regular-ring. -/
theorem IsGRegular.isField_fixedPoints {E G : Type u} {B : Type w} [Field E] [Group G] [CommRing B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] {R : FDRep.AmbientSubcategory E G}
    (h : IsGRegular E G B R) : IsField (FixedPoints.subalgebra E B G) :=
  haveI := h.nontrivial
  PeriodSanity.isField_fixedPoints B h.isUnit_of_smul_mem_line

/-- Fontaine, Corollary 1.6.6: a domain `B` whose fractions `b'/b` fixed by `G` all lie in
`F = B^G` is `G`-regular when it satisfies (G-R3).
Catalogue: nt-def-g-regular-ring. -/
theorem isGRegular_of_isDomain (E G : Type u) (B : Type w) [Field E] [Group G] [CommRing B]
    [IsDomain B] [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B]
    (R : FDRep.AmbientSubcategory E G)
    (hF : ∀ b b' : B, b ≠ 0 → (∀ g : G, g • b * b' = b * g • b') →
      ∃ c : FixedPoints.subalgebra E B G, b' = c * b)
    (h3 : ∀ b : B, b ≠ 0 → (∀ g : G, ∃ c : E, g • b = c • b) → IsUnit b) :
    IsGRegular E G B R where
  nontrivial := inferInstance
  isReduced := inferInstance
  injective_periodComparison V _ := PeriodSanity.injective_periodComparison_of_isDomain B V.ρ
    (PeriodSanity.isField_fixedPoints B h3) hF
  isUnit_of_smul_mem_line := h3

/-- Lines over `E`, not over `F = B^G`: for `g ∈ ℂˣ` acting on `B = ℂ[X]` by `P ↦ P(gX)`, so that
`F = ℂ`, the line `ℂ·X` is stable and `X` is no unit, but `B` is `G`-regular over `E = ℝ`, since
only constants span a stable line over `ℝ`.
Catalogue: nt-def-g-regular-ring. -/
theorem isGRegular_scaling (R : FDRep.AmbientSubcategory ℝ ComplementaryLemmas.Scaling) :
    IsGRegular ℝ ComplementaryLemmas.Scaling (Polynomial ℂ) R := by
  refine isGRegular_of_isDomain _ _ _ R (fun P Q hP h => ?_) fun P hP h => ?_
  · obtain ⟨c, hc⟩ := ComplementaryLemmas.Scaling.exists_eq_C_mul hP h
    exact ⟨⟨Polynomial.C c, fun g => Polynomial.C_comp⟩, hc⟩
  · have h0 := ComplementaryLemmas.Scaling.eq_C_of_smul_mem_line h
    rw [h0] at hP ⊢
    exact Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 fun h1 => hP (by rw [h1, Polynomial.C_0]))

/-- Test (Fontaine, Proposition 1.6.1): every `(E,G)`-ring that is a field is `G`-regular, for
every choice of `Rep(G)`.
Catalogue: nt-def-g-regular-ring. -/
theorem isGRegular_of_field (E G : Type u) (B : Type w) [Field E] [Group G] [Field B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B]
    (R : FDRep.AmbientSubcategory E G) : IsGRegular E G B R where
  nontrivial := inferInstance
  isReduced := inferInstance
  injective_periodComparison V _ := PeriodSanity.injective_periodComparison_of_field B V.ρ
  isUnit_of_smul_mem_line _ hb _ := isUnit_iff_ne_zero.2 hb

/-- Test instance: `K̄ = ℚ̄_2` with its action of `G_{ℚ_2} = Gal(ℚ̄_2/ℚ_2)` is `G_{ℚ_2}`-regular
(`E = ℚ_2`, `G = G_K`, `B = K̄`, the ring of `K̄`-admissibility) for `Rep(G)` all of
`FDRep ℚ_2 G_{ℚ_2}`; a field, so Fontaine 1.6.1 applies.
Catalogue: nt-def-g-regular-ring. -/
theorem isGRegular_algebraicClosure_padic_two :
    IsGRegular ℚ_[2] (AlgebraicClosure ℚ_[2] ≃ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2])
      (AlgebraicClosure ℚ_[2]) (allReps _ _) :=
  isGRegular_of_field _ _ _ _

end MulSemiringAction

namespace FDRep

/-- The trivial line lies in `Rep^B(G)`, for every `(E,G)`-ring `B`.
Catalogue: nt-def-category-of-b-admissible-f-representations. -/
theorem admissible_trivial {E G : Type u} (B : Type w) [Field E] [Group G] [CommRing B]
    [Algebra E B] [MulSemiringAction G B] [SMulCommClass G E B] :
    admissible B (FDRep.of (Representation.trivial E G E)) :=
  Representation.isPeriodAdmissible_trivial (E := E) (G := G) B

/-- Non-instance: the sign representation of `{±1}` on `ℚ` is not in `Rep^ℚ({±1})`.
Catalogue: nt-def-category-of-b-admissible-f-representations. -/
theorem not_admissible_sign : ¬ admissible ℚ (FDRep.of signRepr) :=
  Representation.not_isPeriodAdmissible_sign

end FDRep

namespace SemilinearRep

variable (G : Type u) (B : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [MulSemiringAction G B]
  [ContinuousSMul G B]

/-- `B` itself as a `B`-representation of `G` (`X = B¹`, the action of `G` on `B`). -/
def selfRep : SemilinearRep G B B where
  act := DistribMulAction.toAddMonoidEnd G B
  finite := inferInstance
  act_smul g b x := smul_mul' g b x
  continuous_act := continuous_smul

/-- Agreement: the invariants of `B¹` are `B^G` (Mathlib's `FixedPoints.subring`).
Catalogue: nt-def-trivial-k-representation. -/
theorem mem_invariants_selfRep_iff (x : B) :
    x ∈ (selfRep G B).invariants ↔ x ∈ FixedPoints.subring B G :=
  Iff.rfl

/-- On `B¹` the comparison map sends `b ⊗ 1` to `b`.
Catalogue: nt-def-trivial-k-representation. -/
theorem comparison_selfRep_tmul_one (b : B) :
    (selfRep G B).comparison (b ⊗ₜ ⟨1, fun g => smul_one g⟩) = b := by
  rw [comparison, LinearMap.liftBaseChange_tmul]
  exact mul_one b

/-- `B¹` (for `B = K̄`, `G = G_K`: `K̄` with its Galois action) is trivial.
Catalogue: nt-def-trivial-k-representation. -/
theorem isComparisonIso_selfRep : (selfRep G B).IsComparisonIso := by
  let one : (selfRep G B).invariants := ⟨1, fun g => smul_one g⟩
  have key : ∀ x : (selfRep G B).invariants, ∃ c : FixedPoints.subring B G, x = c • one :=
    fun x => ⟨⟨x, x.2⟩, Subtype.ext (mul_one (x : B)).symm⟩
  have inv : ∀ y, (selfRep G B).comparison y ⊗ₜ one = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_tmul]
    | add y y' hy hy' => rw [map_add, add_tmul, hy, hy']
    | tmul b x =>
      obtain ⟨c, rfl⟩ := key x
      rw [← _root_.TensorProduct.smul_tmul]
      congr 1
      rw [comparison, LinearMap.liftBaseChange_tmul]
      exact mul_one (c • b)
  refine ⟨fun y y' h => ?_, fun b => ⟨b ⊗ₜ one, ?_⟩⟩
  · rw [← inv y, ← inv y', h]
  · rw [comparison, LinearMap.liftBaseChange_tmul]
    exact mul_one b

/-- Non-instance: the sign representation of `{±1}` on `ℚ` (trivial action on `ℚ`) is not trivial.
Catalogue: nt-def-trivial-k-representation. -/
theorem not_isComparisonIso_sign : ¬ signSemilinear.IsComparisonIso := by
  intro h
  have hsg : sgn sgnNeg = -1 := by
    show (((-1 : ℤˣ) : ℤ) : ℚ) = -1
    simp
  have hX : ∀ x : signSemilinear.invariants, (x : ℚ) = 0 := fun x => by
    have h1 : sgn sgnNeg * (x : ℚ) = x := x.2 sgnNeg
    rw [hsg, neg_one_mul] at h1
    have h3 : (x : ℚ) + x = 0 := by
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    rw [← two_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  obtain ⟨y, hy⟩ := h.2 1
  have h0 : ∀ y, signSemilinear.comparison y = 0 := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul b x => rw [comparison, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, hX x,
        smul_zero]
    | add y y' hy hy' => rw [map_add, hy, hy', add_zero]
  rw [h0] at hy
  exact zero_ne_one hy

end SemilinearRep
