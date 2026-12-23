/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RegularOperators

/-!
# The homology of a factorization without generators as a module with operators of the roots

For a factorization of `0` with a finite-dimensional carrier on a space with a Noetherian ring of
functions, the homology of the differential without generators on regular maps is a finite module
over the functions. The components of the square of the total operator say that the operators of
the roots pass to it and satisfy the relations of the roots there.

## Main definitions

* `MatrixFactorization.EquivariantFactorization.homologyModule`: this module.
-/

noncomputable section

open OblomkovRozansky

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

-- nested instance problems for quotients of submodules of the regular maps
set_option maxSynthPendingDepth 3

namespace EquivariantFactorization

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F)

/-- The parity of regular maps. -/
def regularSign : Module.End ℂ (S.regularModule P.carrier) where
  toFun f := ⟨fun z => P.sign (f.1 z), linearMap_comp_mem_regularMaps P.sign f.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add P.sign _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_smul P.sign _ _)

/-- The torus on regular maps. -/
def regularTorus : ScaledTorus n ℓ →* Module.End ℂ (S.regularModule P.carrier) :=
  regularAction P.rep

theorem regularSign_mul_self : P.regularSign * P.regularSign = 1 :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => P.sign_sign _)

theorem commute_regularSign (s : ScaledTorus n ℓ) : Commute P.regularSign (P.regularTorus s) :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => P.sign_rep _ _)

/-- The torus and the parity on regular maps. -/
def valueAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (S.regularModule P.carrier) :=
  signedAction P.regularTorus P.regularSign P.regularSign_mul_self P.commute_regularSign

theorem valueAction_one (s : ScaledTorus n ℓ) : P.valueAction (s, 1) = P.regularTorus s :=
  signedAction_one_right _ _ _ s

theorem valueAction_neg_one (s : ScaledTorus n ℓ) :
    P.valueAction (s, -1) = P.regularTorus s * P.regularSign :=
  signedAction_neg_one _ _ _ s

theorem iSup_weightVectors_valueAction : ⨆ c, weightVectors P.valueAction c = ⊤ :=
  iSup_weightVectors_signedAction _ _ _ (iSup_weightVectors_regularAction P.rational)

theorem valueAction_smul (x : ScaledTorus n ℓ × ℤˣ) (g : S.ring)
    (f : S.regularModule P.carrier) :
    P.valueAction x (g • f) = S.ringRep (torusIncl G n ℓ x.1) g • P.valueAction x f := by
  obtain ⟨s, u⟩ := x
  refine Subtype.ext (funext fun z => ?_)
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [valueAction_one]
    exact map_smul (P.rep _) _ _
  · simp only [valueAction_neg_one]
    exact (congrArg (P.rep _) (map_smul P.sign _ _)).trans (map_smul (P.rep _) _ _)

/-- The differential without generators has the weight of `t` and is odd. -/
theorem baseOp_valueAction (x : ScaledTorus n ℓ × ℤˣ) (f : S.regularModule P.carrier) :
    P.baseOp (P.valueAction x f) =
      (degreeCharacter n ℓ (-1) x : ℂ) • P.valueAction x (P.baseOp f) := by
  obtain ⟨s, u⟩ := x
  have ht : ∀ g : S.regularModule P.carrier,
      P.baseOp (P.regularTorus s g) = (s.2.2 : ℂ) • P.regularTorus s (P.baseOp g) := fun g => by
    refine Subtype.ext (funext fun z => ?_)
    have h := P.homogeneous.equivariant ((1 : G), s) ∅ ((torusIncl G n ℓ s)⁻¹ • z)
      (g.1 ((torusIncl G n ℓ s)⁻¹ • z))
    rw [show strongIncl G n ℓ ((1 : G), s) = torusIncl G n ℓ s from rfl, smul_inv_smul,
      monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_mul, zpow_one] at h
    exact h
  have hs : ∀ g : S.regularModule P.carrier,
      P.baseOp (P.regularSign g) = -P.regularSign (P.baseOp g) := fun g => by
    refine Subtype.ext (funext fun z => ?_)
    have h := P.homogeneous.parity ∅ z (g.1 z)
    simp only [Finset.card_empty, Nat.cast_zero, add_zero, zpow_one, neg_one_smul] at h
    show P.diff ∅ z (P.sign (g.1 z)) = -P.sign (P.diff ∅ z (g.1 z))
    rw [h, neg_neg]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [valueAction_one, ht]
    simp [degreeCharacter]
  · rw [valueAction_neg_one, Module.End.mul_apply, Module.End.mul_apply, ht, hs, map_neg,
      smul_neg, ← neg_smul]
    simp [degreeCharacter, neg_smul]

/-- The operators of the roots have their weights. -/
theorem rootOp_valueAction (a : Root n ℓ) (x : ScaledTorus n ℓ × ℤˣ)
    (f : S.regularModule P.carrier) :
    P.rootOp a (P.valueAction x f) =
      (rootScale a x.1 : ℂ) • P.valueAction x (P.rootOp a f) := by
  obtain ⟨s, u⟩ := x
  have ht : ∀ g : S.regularModule P.carrier,
      P.rootOp a (P.regularTorus s g) = (rootScale a s : ℂ) • P.regularTorus s (P.rootOp a g) :=
    fun g => by
    refine Subtype.ext (funext fun z => ?_)
    have h := congrFun (BorelSpace.mapRep_lie ((1 : G), s) P.rational a g.2) z
    have hd := P.homogeneous.equivariant ((1 : G), s) {a} ((torusIncl G n ℓ s)⁻¹ • z)
      (g.1 ((torusIncl G n ℓ s)⁻¹ • z))
    rw [show strongIncl G n ℓ ((1 : G), s) = torusIncl G n ℓ s from rfl, smul_inv_smul,
      zpow_one] at hd
    rw [show strongIncl G n ℓ ((1 : G), s) = torusIncl G n ℓ s from rfl,
      BorelSpace.mapRep_apply, Pi.smul_apply] at h
    have hw : (monomialWeight G {a} ((1 : G), s) : ℂ) * (s.2.2 : ℂ) = (rootScale a s : ℂ) := by
      simp [monomialWeight, rootWeight, rootScale, Units.val_inv_eq_inv_val]
    rw [hw] at hd
    show S.lie P.rep a (P.regularTorus s g).1 z +
        P.diff {a} z (P.rep (torusIncl G n ℓ s) (g.1 ((torusIncl G n ℓ s)⁻¹ • z))) =
      (rootScale a s : ℂ) • P.rep (torusIncl G n ℓ s)
        (S.lie P.rep a g.1 ((torusIncl G n ℓ s)⁻¹ • z) +
          P.diff {a} ((torusIncl G n ℓ s)⁻¹ • z) (g.1 ((torusIncl G n ℓ s)⁻¹ • z)))
    rw [map_add, smul_add, hd, h, smul_smul, ← Units.val_mul,
      show rootScale a s * (s.1 a.copy a.row * (s.1 a.copy a.col)⁻¹) = 1 by
        show s.1 a.copy a.col * (s.1 a.copy a.row)⁻¹ * (s.1 a.copy a.row * (s.1 a.copy a.col)⁻¹) = 1
        group,
      Units.val_one, one_smul]
    rfl
  have hs : ∀ g : S.regularModule P.carrier,
      P.rootOp a (P.regularSign g) = P.regularSign (P.rootOp a g) := fun g => by
    refine Subtype.ext (funext fun z => ?_)
    show S.lie P.rep a (fun z => P.sign (g.1 z)) z + P.diff {a} z (P.sign (g.1 z)) =
      P.sign (S.lie P.rep a g.1 z + P.diff {a} z (g.1 z))
    rw [BorelSpace.lie_linearMap P.rational P.sign P.sign_rep a g.2, map_add,
      P.homogeneous.parity]
    simp
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [valueAction_one, ht]
  · rw [valueAction_neg_one, Module.End.mul_apply, ht, hs]
    rfl

variable (hF : F = 0)
include hF

/-- The components of the square of the total operator vanish. -/
theorem total_total_single (f : S.regularModule P.carrier) :
    P.baseOp (P.baseOp f) = 0 ∧ (∀ a, P.rootOp a (P.baseOp f) = P.baseOp (P.rootOp a f)) ∧
      ∀ T : Finset (Root n ℓ), T.card = 2 → P.baseOp f = 0 →
        rootDifferential P.rootOp (rootDifferential P.rootOp (Pi.single ∅ f)) T ∈
          LinearMap.range (P.baseOp.restrictScalars ℂ) := by
  classical
  let x : Finset (Root n ℓ) → S.regularModule P.carrier := Pi.single ∅ f
  let xv : Finset (Root n ℓ) → S.Point → P.carrier := fun U => (x U).1
  have hxv : xv ∈ S.cochains P.carrier := fun U => (x U).2
  let y : Finset (Root n ℓ) → S.regularModule P.carrier :=
    fun U => ⟨P.total xv U, P.total_mem_cochains hxv U⟩
  have hy : ∀ U, U.card ≤ 1 →
      y U = (-1 : ℂ) ^ U.card • P.baseOp (x U) + rootDifferential P.rootOp x U := fun U hU =>
    Subtype.ext (by
      show P.total xv U = _
      rw [P.total_apply_eq x U, P.higherPart_eq_zero (fun V hV => absurd hV (by omega)), add_zero])
  have hy0 : y ∅ = P.baseOp f := by
    rw [hy ∅ (by simp), rootDifferential_apply_congr P.rootOp (y := 0)
      (fun V hV => absurd hV (by simp)), map_zero]
    simp [x]
  have hy1 : ∀ a, y {a} = P.rootOp a f := fun a => by
    rw [hy {a} (by simp), show x {a} = 0 from Pi.single_eq_of_ne (Finset.singleton_ne_empty a) f,
      map_zero, smul_zero, zero_add, rootDifferential_single_empty_singleton]
  have htot : ∀ T, P.total (fun U => (y U).1) T = 0 := fun T => by
    show P.total (P.total xv) T = 0
    rw [show P.total (P.total xv) = S.potentialMul F xv from P.total_total xv hxv]
    funext z
    simp [BorelSpace.potentialMul, congrFun hF z]
  have h : ∀ T : Finset (Root n ℓ), (∀ U, U.card + 2 ≤ T.card → y U = 0) →
      (-1 : ℂ) ^ T.card • P.baseOp (y T) + rootDifferential P.rootOp y T = 0 := fun T hT =>
    Subtype.ext (by
      have := htot T
      rw [P.total_apply_eq y T,
        P.higherPart_eq_zero (fun U hU => by rw [hT U hU]; rfl), add_zero] at this
      exact this)
  refine ⟨?_, fun a => ?_, fun T hT hf => ?_⟩
  · have h0 := h ∅ (fun U hU => absurd hU (by simp))
    rw [rootDifferential_apply_congr P.rootOp (y := 0)
      (fun V hV => absurd hV (by simp)), map_zero] at h0
    simpa [hy0] using h0
  · have h1 := h {a} (fun U hU => absurd hU (by simp))
    rw [rootDifferential_apply_congr P.rootOp (y := Pi.single ∅ (P.baseOp f)) (fun V hV => by
        rw [show V = ∅ by simpa using hV, hy0, Pi.single_eq_same]),
      rootDifferential_single_empty_singleton, hy1] at h1
    simp only [Finset.card_singleton, pow_one, neg_smul, one_smul, neg_add_eq_zero] at h1
    exact h1.symm
  · have h2 := h T (fun U hU => by
      rw [show U = ∅ from Finset.card_eq_zero.1 (by omega), hy0, hf])
    rw [rootDifferential_apply_congr P.rootOp (y := rootDifferential P.rootOp x) (fun V hV => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (show V.card = 1 by omega)
      rw [hy1, rootDifferential_single_empty_singleton]), hT, neg_one_sq, one_smul] at h2
    exact ⟨-y T, by rw [map_neg]; exact neg_eq_of_add_eq_zero_right h2⟩

omit hF

/-- The boundaries inside the cycles. -/
abbrev baseBoundaries : Submodule S.ring (LinearMap.ker P.baseOp) :=
  (LinearMap.range P.baseOp).submoduleOf (LinearMap.ker P.baseOp)

/-- The torus and the parity on the cycles. -/
def cycleAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (LinearMap.ker P.baseOp) :=
  restrictAction P.valueAction ((LinearMap.ker P.baseOp).restrictScalars ℂ) fun x f hf => by
    show P.baseOp (P.valueAction x f) = 0
    rw [P.baseOp_valueAction, show P.baseOp f = 0 from hf, map_zero, smul_zero]

/-- The operators of the roots on the cycles. -/
def cycleOperator (hF : F = 0) (a : Root n ℓ) : Module.End ℂ (LinearMap.ker P.baseOp) :=
  (P.rootOp a).restrict (p := (LinearMap.ker P.baseOp).restrictScalars ℂ)
    (q := (LinearMap.ker P.baseOp).restrictScalars ℂ) fun f hf => by
      show P.baseOp (P.rootOp a f) = 0
      rw [← (P.total_total_single hF f).2.1 a, show P.baseOp f = 0 from hf, map_zero]

theorem cycleAction_mem_baseBoundaries (x : ScaledTorus n ℓ × ℤˣ)
    {f : LinearMap.ker P.baseOp} (hf : f ∈ P.baseBoundaries) :
    P.cycleAction x f ∈ P.baseBoundaries := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨((degreeCharacter n ℓ (-1) x : ℂ)⁻¹ • P.valueAction x g), ?_⟩
  rw [LinearMap.map_smul_of_tower, P.baseOp_valueAction, smul_smul,
    inv_mul_cancel₀ (Units.ne_zero _), one_smul, hg]
  rfl

theorem cycleOperator_mem_baseBoundaries (hF : F = 0) (a : Root n ℓ)
    {f : LinearMap.ker P.baseOp} (hf : f ∈ P.baseBoundaries) :
    P.cycleOperator hF a f ∈ P.baseBoundaries := by
  obtain ⟨g, hg⟩ := hf
  refine ⟨P.rootOp a g, ?_⟩
  rw [← (P.total_total_single hF g).2.1 a, hg]
  rfl

/-- The torus and the parity on the homology. -/
def homologyAction : ScaledTorus n ℓ × ℤˣ →*
    Module.End ℂ (LinearMap.ker P.baseOp ⧸ P.baseBoundaries) where
  toFun x := (P.baseBoundaries.restrictScalars ℂ).mapQ (P.baseBoundaries.restrictScalars ℂ)
    (P.cycleAction x) fun _ hf => P.cycleAction_mem_baseBoundaries x hf
  map_one' := LinearMap.ext fun y => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (map_one P.cycleAction) f)
  map_mul' x x' := LinearMap.ext fun y => by
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (map_mul P.cycleAction x x') f)

/-- The operators of the roots on the homology. -/
def homologyOperator (hF : F = 0) (a : Root n ℓ) :
    Module.End ℂ (LinearMap.ker P.baseOp ⧸ P.baseBoundaries) :=
  (P.baseBoundaries.restrictScalars ℂ).mapQ (P.baseBoundaries.restrictScalars ℂ)
    (P.cycleOperator hF a) fun _ hf => P.cycleOperator_mem_baseBoundaries hF a hf

/-- The class of a cycle. -/
def baseClass : LinearMap.ker P.baseOp →ₗ[S.ring] LinearMap.ker P.baseOp ⧸ P.baseBoundaries :=
  P.baseBoundaries.mkQ

theorem rootDifferential_cycle_mem (hF : F = 0) (f : LinearMap.ker P.baseOp)
    {T : Finset (Root n ℓ)} (hT : T.card = 2) :
    rootDifferential (P.cycleOperator hF)
      (rootDifferential (P.cycleOperator hF) (Pi.single ∅ f)) T ∈ P.baseBoundaries := by
  classical
  obtain ⟨g, hg⟩ := (P.total_total_single hF f.1).2.2 T hT f.2
  let i : LinearMap.ker P.baseOp →ₗ[ℂ] S.regularModule P.carrier :=
    (LinearMap.ker P.baseOp).subtype.restrictScalars ℂ
  have hi : ∀ (z : Finset (Root n ℓ) → LinearMap.ker P.baseOp) (U : Finset (Root n ℓ)),
      i (rootDifferential (P.cycleOperator hF) z U) =
        rootDifferential P.rootOp (fun V => i (z V)) U :=
    fun z U => rootDifferential_map i (fun _ _ => rfl) z U
  have hs : (fun V => i ((Pi.single ∅ f : Finset (Root n ℓ) → LinearMap.ker P.baseOp) V)) =
      Pi.single ∅ f.1 := funext fun U => by
    rcases eq_or_ne U ∅ with rfl | hU
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hU, Pi.single_eq_of_ne hU, map_zero]
  refine ⟨g, ?_⟩
  show P.baseOp g = i (rootDifferential (P.cycleOperator hF)
    (rootDifferential (P.cycleOperator hF) (Pi.single ∅ f)) T)
  rw [hi, funext (hi (Pi.single ∅ f)), hs]
  exact hg

theorem rootRelations_homologyOperator (hF : F = 0) : RootRelations (P.homologyOperator hF) :=
  rootRelations_mapQ_of_apply_single (P.cycleOperator hF) (P.baseBoundaries.restrictScalars ℂ)
    (fun a _ hf => P.cycleOperator_mem_baseBoundaries hF a hf)
    fun f _ hT => P.rootDifferential_cycle_mem hF f hT

theorem homologyAction_smul (x : ScaledTorus n ℓ × ℤˣ) (g : S.ring)
    (y : LinearMap.ker P.baseOp ⧸ P.baseBoundaries) :
    P.homologyAction x (g • y) = S.ringRep (torusIncl G n ℓ x.1) g • P.homologyAction x y := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h : P.cycleAction x (g • f) = S.ringRep (torusIncl G n ℓ x.1) g • P.cycleAction x f :=
    Subtype.ext (P.valueAction_smul x g f.1)
  exact congrArg Submodule.Quotient.mk h

theorem iSup_weightVectors_homologyAction : ⨆ c, weightVectors P.homologyAction c = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h : ⨆ c, weightVectors P.cycleAction c = ⊤ :=
    iSup_weightVectors_restrictAction _ _ fun v _ =>
      orbit_mem_span_characters P.iSup_weightVectors_valueAction v
  have hf : f ∈ ⨆ c, weightVectors P.cycleAction c := h ▸ Submodule.mem_top
  induction hf using Submodule.iSup_induction' with
  | zero => exact zero_mem _
  | add v w _ _ hv hw => exact add_mem (hv trivial) (hw trivial)
  | mem c v hv =>
    exact Submodule.mem_iSup_of_mem c fun x =>
      (congrArg Submodule.Quotient.mk (hv x)).trans (map_smul (P.baseClass.restrictScalars ℂ) _ v)

theorem homologyOperator_smul (hF : F = 0) (a : Root n ℓ) (g : S.ring)
    (y : LinearMap.ker P.baseOp ⧸ P.baseBoundaries) :
    P.homologyOperator hF a (g • y) =
      S.rootDerivation a g • y + g • P.homologyOperator hF a y := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h : P.cycleOperator hF a (g • f) = S.rootDerivation a g • f + g • P.cycleOperator hF a f :=
    Subtype.ext (P.rootOp_smul a g f.1)
  exact congrArg Submodule.Quotient.mk h

theorem homologyOperator_action (hF : F = 0) (a : Root n ℓ) (x : ScaledTorus n ℓ × ℤˣ)
    (y : LinearMap.ker P.baseOp ⧸ P.baseBoundaries) :
    P.homologyOperator hF a (P.homologyAction x y) =
      (rootScale a x.1 : ℂ) • P.homologyAction x (P.homologyOperator hF a y) := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h : P.cycleOperator hF a (P.cycleAction x f) =
      (rootScale a x.1 : ℂ) • P.cycleAction x (P.cycleOperator hF a f) :=
    Subtype.ext (P.rootOp_valueAction a x f.1)
  exact (congrArg Submodule.Quotient.mk h).trans (map_smul (P.baseClass.restrictScalars ℂ) _ _)

theorem exists_homologyOperator_pow_eq_zero (hF : F = 0) (a : Root n ℓ)
    (y : LinearMap.ker P.baseOp ⧸ P.baseBoundaries) :
    ∃ k : ℕ, (P.homologyOperator hF a ^ k) y = 0 := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨k, hk⟩ := P.exists_rootOp_pow_eq_zero a f.1
  refine ⟨k, ?_⟩
  have key : ∀ j, ∃ hj : (P.rootOp a ^ j) f.1 ∈ LinearMap.ker P.baseOp,
      (P.homologyOperator hF a ^ j) (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk ⟨_, hj⟩ := fun j => by
    induction j with
    | zero => exact ⟨f.2, rfl⟩
    | succ j ih =>
      obtain ⟨hj, e⟩ := ih
      simp only [pow_succ', Module.End.mul_apply, e]
      exact ⟨(P.cycleOperator hF a ⟨_, hj⟩).2, rfl⟩
  obtain ⟨hj, e⟩ := key k
  rw [e, show (⟨_, hj⟩ : LinearMap.ker P.baseOp) = 0 from Subtype.ext hk]
  rfl

theorem finite_homology [IsNoetherianRing S.ring] [FiniteDimensional ℂ P.carrier] :
    Module.Finite S.ring (LinearMap.ker P.baseOp ⧸ P.baseBoundaries) := by
  have : Module.Finite S.ring (LinearMap.ker P.baseOp) :=
    Module.Finite.of_injective (LinearMap.ker P.baseOp).subtype
      (LinearMap.ker P.baseOp).injective_subtype
  exact Module.Finite.of_surjective P.baseBoundaries.mkQ P.baseBoundaries.mkQ_surjective

/-- The homology of the differential without generators, with the operators of the roots. -/
def homologyModule (hF : F = 0) [IsNoetherianRing S.ring] [FiniteDimensional ℂ P.carrier] :
    RootModule S where
  carrier := LinearMap.ker P.baseOp ⧸ P.baseBoundaries
  addCommGroup := Submodule.Quotient.addCommGroup _
  complexModule := Submodule.Quotient.module' _
  module := Submodule.Quotient.module _
  scalarTower := Submodule.Quotient.isScalarTower _ _
  action := P.homologyAction
  action_smul := P.homologyAction_smul
  iSup_weightVectors := P.iSup_weightVectors_homologyAction
  operator := P.homologyOperator hF
  operator_smul := P.homologyOperator_smul hF
  operator_action := P.homologyOperator_action hF
  relations := P.rootRelations_homologyOperator hF
  nilpotent := P.exists_homologyOperator_pow_eq_zero hF
  finite := P.finite_homology

end EquivariantFactorization

end MatrixFactorization
