import Canon.Lemmas.OblomkovRozansky.FreeModuleCone
import Canon.Lemmas.OblomkovRozansky.InvariantForms
import Canon.MatrixFactorization.Equivariant.Linear

/-!
# Equivariant factorisations as free modules over the invariant forms

A factorisation on whose representation `G` acts trivially is the free module over the invariant
forms with a semilinear operator of the weight of `t`. An equivariant chain map between two such
modules, given on generators, is a map of factorisations, and an equivariant homotopy is a
homotopy. So two factorisations with chain maps to one module with acyclic cones are isomorphic
up to homotopy.

## Main results

* `MatrixFactorization.EquivariantFactorization.isSemilinearFactor_freeTotal`,
  `MatrixFactorization.EquivariantFactorization.intertwinesUpTo_freeTotal`.
* `MatrixFactorization.EquivariantFactorization.nonempty_iso_of_cones`.
-/

noncomputable section

open CategoryTheory OblomkovRozansky TensorProduct

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

theorem degreeCharacter_zero : degreeCharacter n ℓ 0 = 1 :=
  MonoidHom.ext fun x => by simp [degreeCharacter]

theorem degreeCharacter_neg_one : degreeCharacter n ℓ (-1) = (degreeCharacter n ℓ 1)⁻¹ :=
  MonoidHom.ext fun x => by simp [degreeCharacter, mul_comm]

namespace EquivariantFactorization

variable {F : S.Point → ℂ} (X Y : MixedFactorization S F)

/-- The group `G` acts trivially on the representation. -/
def LeftTrivial : Prop :=
  ∀ (g : G) w, X.rep ((g, 1, 1) : EquivGroup G n ℓ) w = w

/-- The torus and the parity on the representation. -/
def generatorAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ X.carrier :=
  signedAction (X.rep.comp (torusIncl G n ℓ)) X.sign (sign_mul_self X.sign_sign)
    (commute_sign X.sign_rep)

theorem iSup_weightVectors_generatorAction :
    ⨆ χ, weightVectors X.generatorAction χ = ⊤ :=
  iSup_weightVectors_signedAction _ _ _ X.rational.iSup_weightVectors

/-- The torus and the parity on the free module of invariant cochains. -/
abbrev freeAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ (S.InvariantForms ⊗[ℂ] X.carrier) :=
  tensorAction S.invariantAction X.generatorAction

/-- The free module as invariant cochains. -/
abbrev toForms : S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ]
    Finset (Root n ℓ) → S.Point → X.carrier :=
  tensorToForms (Root n ℓ) S.leftInvariants X.carrier

theorem toForms_mem (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    X.toForms x ∈ S.invariantCochains X.carrier :=
  (range_tensorToForms (I := Root n ℓ) (R := S.leftInvariants) (V := X.carrier)).le
    (LinearMap.mem_range_self _ x)

theorem toForms_mem_cochains (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    X.toForms x ∈ S.cochains X.carrier :=
  BorelSpace.mem_cochains_of_mem_invariantCochains (X.toForms_mem x)

theorem toForms_smul (ω : S.InvariantForms) (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    X.toForms (ω • x) = Forms.scalarMul ω.coeff (X.toForms x) :=
  congrArg Subtype.val (formsInEquiv_smul ω x)

theorem toForms_one_tmul (v : X.carrier) :
    X.toForms ((1 : S.InvariantForms) ⊗ₜ v) = Forms.single ∅ fun _ => v := by
  funext T z
  by_cases h : T = ∅
  · subst h
    simp [ScalarForms.coeff_one, Forms.single_apply_self]
  · simp [ScalarForms.coeff_one, Forms.single_apply_ne h]

theorem toForms_tmul (ω : S.InvariantForms) (v : X.carrier) :
    X.toForms (ω ⊗ₜ v) = Forms.scalarMul ω.coeff (Forms.single ∅ fun _ => v) := by
  rw [← toForms_one_tmul, ← toForms_smul, smul_tmul', smul_eq_mul, mul_one]

variable {X Y} (hX : X.LeftTrivial) (hY : Y.LeftTrivial)

include hX in
theorem total_mem_invariantCochains {m : Finset (Root n ℓ) → S.Point → X.carrier}
    (hm : m ∈ S.invariantCochains X.carrier) : X.total m ∈ S.invariantCochains X.carrier :=
  add_mem (BorelSpace.ceOn_mem_invariantCochains X.rational hX _ hm)
    (BorelSpace.act_mem_invariantCochains X.homogeneous X.sign_sign hX hX hm)

/-- The total operator on the free module over the invariant forms. -/
def freeTotal : Module.End ℂ (S.InvariantForms ⊗[ℂ] X.carrier) where
  toFun x := (formsInEquiv _ _ _).symm
    ⟨X.total (X.toForms x), total_mem_invariantCochains hX (X.toForms_mem x)⟩
  map_add' x y := by
    rw [← map_add]
    refine congrArg _ (Subtype.ext ?_)
    simp only [map_add, Submodule.coe_add]
    exact X.total_add (X.toForms_mem_cochains x) (X.toForms_mem_cochains y)
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    refine congrArg _ (Subtype.ext ?_)
    simp only [map_smul, SetLike.val_smul, total, BorelSpace.totalOp, BorelSpace.ce,
      BorelSpace.ceOn_smul X.rational c (X.toForms_mem_cochains x), BorelSpace.act_smul, smul_add]

theorem toForms_freeTotal (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    X.toForms (freeTotal hX x) = X.total (X.toForms x) :=
  congrArg Subtype.val ((formsInEquiv _ _ _).apply_symm_apply _)

/-- The potential as an invariant form. -/
def invariantPotential (hF : F ∈ S.leftInvariants) : S.InvariantForms :=
  ScalarForms.mk (Forms.single ∅ F) (single_mem_formsIn ∅ (regularMaps_complex.2 hF))

theorem parity_invariantPotential (hF : F ∈ S.leftInvariants) :
    ScalarForms.parity (invariantPotential hF) = invariantPotential hF :=
  ScalarForms.ext <| by
    simp [invariantPotential, Forms.totalSign_single]

/-- A factorisation with trivial `G` is a semilinear free factorisation over the invariant
forms. -/
theorem isSemilinearFactor_freeTotal (hF : F ∈ S.leftInvariants) :
    IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF)
      (freeTotal hX) where
  map_smul ω x := tensorToForms_injective <| by
    show X.toForms _ = X.toForms _
    rw [map_add, toForms_freeTotal, toForms_smul, toForms_smul, toForms_smul, toForms_freeTotal,
      BorelSpace.coeff_invariantCe, ScalarForms.coeff_parity]
    exact totalOp_scalarMul X.rational X.sign_sign X.homogeneous.parity
      (BorelSpace.mem_cochains_of_mem_invariantCochains ω.coeff_mem) (X.toForms_mem_cochains x)
  sq x := tensorToForms_injective <| by
    show X.toForms _ = X.toForms _
    rw [toForms_freeTotal, toForms_freeTotal, toForms_smul]
    refine (X.total_total _ (X.toForms_mem_cochains x)).trans ?_
    simp [invariantPotential, Forms.single_empty_scalarMul]
    rfl

variable (X) in
/-- The free module in the cochains. -/
def toCochains : S.InvariantForms ⊗[ℂ] X.carrier →ₗ[ℂ] S.cochains X.carrier :=
  X.toForms.codRestrict _ X.toForms_mem_cochains

variable (X) in
/-- The inclusion in the cochains commutes with the torus and the parity. -/
theorem intertwinesUpTo_toCochains :
    IntertwinesUpTo X.freeAction
      (signedAction (cochainAction S X.rep) (cochainSign S X.sign)
        (cochainSign_mul_self X.sign_sign) (commute_cochainSign X.sign_rep)) 1 X.toCochains := by
  rintro ⟨s, u⟩ x
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul ω v =>
    refine Subtype.ext (funext fun T => funext fun z => ?_)
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [signedAction_one_right, cochainAction, restrictAction, toCochains, tensorAction_tmul,
        BorelSpace.invariantAction_one_right, generatorAction,
        BorelSpace.coeff_invariantTorusAction, formsAction_apply, smul_smul]
    · simp [signedAction_neg_one, cochainAction, restrictAction, cochainSign, toCochains,
        tensorAction_tmul, BorelSpace.invariantAction_neg_one, generatorAction,
        BorelSpace.coeff_invariantTorusAction, formsAction_apply, Forms.totalSign, smul_smul]

/-- The operator of the free module has the weight of `t`. -/
theorem intertwinesUpTo_freeTotal :
    IntertwinesUpTo X.freeAction X.freeAction (degreeCharacter n ℓ 1) (freeTotal hX) := by
  rintro ⟨s, u⟩ x
  refine tensorToForms_injective ?_
  show X.toForms _ = X.toForms _
  have hrep : ∀ y, X.toForms (X.freeAction (s, u) y) =
      (signedAction (cochainAction S X.rep) (cochainSign S X.sign)
        (cochainSign_mul_self X.sign_sign) (commute_cochainSign X.sign_rep) (s, u)
        (X.toCochains y)).1 := fun y => by
    rw [X.intertwinesUpTo_toCochains (s, u) y]
    simp [toCochains]
  have hte : ∀ m ∈ S.cochains X.carrier, (s.2.2 : ℂ) • formsAction S X.rep s (X.total m) =
      X.total (formsAction S X.rep s m) := fun m hm => by
    have h₁ := BorelSpace.ceOn_formRep (s := ((1 : G), s)) X.rational Finset.univ hm
    have h₂ := BorelSpace.act_formRep ((1 : G), s) X.sign_sign X.homogeneous m
    rw [zpow_one] at h₂
    show (s.2.2 : ℂ) • S.formRep X.rep ((1 : G), s) (X.total m) = X.total (formsAction S X.rep s m)
    rw [total, BorelSpace.totalOp, BorelSpace.formRep_add, smul_add, ← h₂]
    exact congrArg (· + _) h₁.symm
  have hsign : ∀ m ∈ S.cochains X.carrier,
      Forms.totalSign X.sign (X.total m) = -X.total (Forms.totalSign X.sign m) := fun m hm => by
    simp only [total, BorelSpace.totalOp, Forms.totalSign_add, BorelSpace.ce,
      BorelSpace.totalSign_ceOn X.rational X.sign_rep hm,
      BorelSpace.totalSign_act X.sign_sign X.homogeneous.parity, neg_add, zpow_one, neg_one_smul]
  have ht : (s.2.2 : ℂ) ≠ 0 := s.2.2.ne_zero
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_smul, hrep, toForms_freeTotal, hrep]
    simp only [signedAction_one_right]
    show formsAction S X.rep s (X.toForms (freeTotal hX x)) =
      _ • X.total (formsAction S X.rep s (X.toForms x))
    rw [toForms_freeTotal]
    rw [← hte _ (X.toForms_mem_cochains x), smul_smul]
    simp [degreeCharacter, ht]
  · rw [map_smul, hrep, toForms_freeTotal, hrep]
    simp only [signedAction_neg_one]
    show formsAction S X.rep s (Forms.totalSign X.sign (X.toForms (freeTotal hX x))) =
      _ • X.total (formsAction S X.rep s (Forms.totalSign X.sign (X.toForms x)))
    rw [toForms_freeTotal]
    rw [hsign _ (X.toForms_mem_cochains x), map_neg,
      ← hte _ (BorelSpace.totalSign_mem_cochains X.sign (X.toForms_mem_cochains x)), smul_smul]
    simp [degreeCharacter, ht]

/-- The field with given columns in the invariant forms. -/
def fieldOfColumns (L : X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier) :
    S.Field X.carrier Y.carrier :=
  fun T z => LinearMap.proj z ∘ₗ LinearMap.proj T ∘ₗ Y.toForms ∘ₗ L

theorem fieldOfColumns_sub (L L' : X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier) :
    fieldOfColumns (L - L') = fieldOfColumns L - fieldOfColumns L' :=
  funext fun T => funext fun z => LinearMap.ext fun v => by simp [fieldOfColumns]

variable {L : X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier}

include hX hY in
/-- Columns intertwining up to the character of `p` give a field homogeneous of degree `p`. -/
theorem isHomogeneous_fieldOfColumns {p : ℤ}
    (hL : IntertwinesUpTo X.generatorAction Y.freeAction (degreeCharacter n ℓ p) L) :
    S.IsHomogeneous X.rep X.sign Y.rep Y.sign p (fieldOfColumns L) := by
  have hreg : ∀ T w, (fun z => fieldOfColumns L T z w) ∈ regularMaps S.leftInvariants Y.carrier :=
    fun T w => Y.toForms_mem (L w) T
  have hreg' : ∀ T w, (fun z => fieldOfColumns L T z w) ∈ regularMaps S.ring Y.carrier :=
    fun T w => Y.toForms_mem_cochains (L w) T
  have h : IntertwinesUpTo X.generatorAction
      (signedAction (cochainAction S Y.rep) (cochainSign S Y.sign)
        (cochainSign_mul_self Y.sign_sign) (commute_cochainSign Y.sign_rep))
      (degreeCharacter n ℓ p) (fieldColumns (fieldOfColumns L) hreg') := fun x w => by
    show _ = _ • Y.toCochains (L (X.generatorAction x w))
    rw [← map_smul, ← hL x w]
    refine (Y.intertwinesUpTo_toCochains x (L w)).trans ?_
    simp
  obtain ⟨hpar, htorus⟩ :=
    (fieldColumns_intertwinesUpTo_iff X.sign_sign X.sign_rep Y.sign_sign Y.sign_rep p _ hreg').1 h
  exact BorelSpace.isHomogeneous_of_leftInvariant hX hY hreg hpar htorus

/-- A field with given columns acts on the free module by their extension. -/
theorem act_fieldOfColumns {p : ℤ} {τ : S.InvariantForms →ₐ[ℂ] S.InvariantForms}
    (hτ : ∀ ω, (τ ω).coeff = Forms.parityTwist p ω.coeff)
    (hpar : ∀ T z w, Y.sign (fieldOfColumns L T z w) =
      (-1 : ℂ) ^ (p + T.card) • fieldOfColumns L T z (X.sign w))
    (x : S.InvariantForms ⊗[ℂ] X.carrier) :
    S.act X.sign Y.sign (fieldOfColumns L) (X.toForms x) = Y.toForms (extend τ L x) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [map_add, BorelSpace.act_add, hx, hy]
  | tmul ω v =>
    rw [toForms_tmul, BorelSpace.act_scalarMul X.sign_sign hpar, extend_tmul, toForms_smul, hτ]
    refine congrArg (Forms.scalarMul _) (funext fun T => funext fun z => ?_)
    rw [BorelSpace.act_single_const]
    rfl

theorem act_fieldOfColumns_const (L : X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier)
    (v : X.carrier) :
    S.act X.sign Y.sign (fieldOfColumns L) (Forms.single ∅ fun _ => v) = Y.toForms (L v) :=
  funext fun T => funext fun z => BorelSpace.act_single_const v T z

/-- The map of factorisations of an equivariant chain map given on generators. -/
def homOfColumns (hL : IsEquivariantChainMap X.generatorAction Y.freeAction (freeTotal hX)
    (freeTotal hY) L) : X ⟶ Y where
  field := fieldOfColumns L
  homogeneous := isHomogeneous_fieldOfColumns hX hY (degreeCharacter_zero.symm ▸ hL.1)
  comm := by
    have hf : S.IsHomogeneous X.rep X.sign Y.rep Y.sign 0 (fieldOfColumns L) :=
      isHomogeneous_fieldOfColumns hX hY (degreeCharacter_zero.symm ▸ hL.1)
    refine comm_of_const X.rational Y.rational X.sign_sign Y.sign_sign hf.regular hf.parity
      X.homogeneous.parity Y.homogeneous.parity fun v => ?_
    have h := LinearMap.congr_fun hL.2 v
    rw [homDifferential_apply, LinearMap.zero_apply, neg_one_smul, add_neg_eq_zero] at h
    show S.act X.sign Y.sign _ (X.total _) = Y.total _
    rw [act_fieldOfColumns_const, ← toForms_freeTotal hY, h, ← X.toForms_one_tmul,
      ← toForms_freeTotal hX, act_fieldOfColumns (τ := AlgHom.id ℂ S.InvariantForms)
        (fun ω => (Forms.parityTwist_zero ω.coeff).symm) hf.parity]

include hX hY in
/-- An equivariant homotopy of columns gives a homotopy of maps. -/
theorem homotopic_of_columns {f g : X ⟶ Y}
    {Lf Lg : X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier}
    (hf : f.field = fieldOfColumns Lf) (hg : g.field = fieldOfColumns Lg)
    (h : IsEquivariantlyHomotopic ScalarForms.parity (degreeCharacter n ℓ 1) X.generatorAction
      Y.freeAction (freeTotal hX) (freeTotal hY) Lf Lg) :
    homotopic f g := by
  obtain ⟨k, hk, e⟩ := h
  have hk' := isHomogeneous_fieldOfColumns hX hY (degreeCharacter_neg_one.symm ▸ hk)
  refine ⟨fieldOfColumns k, hk', homotopy_of_const X.rational Y.rational X.sign_sign Y.sign_sign
    (fun T z w => ?_) hk'.regular hk'.parity X.homogeneous.parity Y.homogeneous.parity
    fun v => ?_⟩
  · simp [f.homogeneous.parity, g.homogeneous.parity, smul_sub]
  · have he := congrArg Y.toForms (LinearMap.congr_fun e v)
    rw [homDifferential_apply, one_smul, map_add, LinearMap.sub_apply] at he
    show _ = Y.total _ + S.act X.sign Y.sign _ (X.total _)
    rw [hf, hg, ← fieldOfColumns_sub, act_fieldOfColumns_const, act_fieldOfColumns_const,
      LinearMap.sub_apply, ← X.toForms_one_tmul, ← toForms_freeTotal hX,
      ← toForms_freeTotal hY, act_fieldOfColumns (τ := ScalarForms.parity)
        (fun ω => (ScalarForms.coeff_parity ω).trans (Forms.parityTwist_neg_one ω.coeff).symm)
        hk'.parity]
    exact he.symm

/-- The field of the identity has the generators as columns. -/
theorem id_field_eq (X : MixedFactorization S F) :
    Hom.field (𝟙 X) = fieldOfColumns (TensorProduct.mk ℂ S.InvariantForms X.carrier 1) :=
  BorelSpace.field_ext_of_const (σ := X.sign) (σ' := X.sign) fun v => by
    rw [id_field, BorelSpace.act_idField X.sign_sign, act_fieldOfColumns_const,
      TensorProduct.mk_apply, toForms_one_tmul]

/-- The field of a composite has the composite columns. -/
theorem comp_field_eq {Z : MixedFactorization S F} {f : X ⟶ Y} {g : Y ⟶ Z}
    {Lf : X.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Y.carrier}
    {Lg : Y.carrier →ₗ[ℂ] S.InvariantForms ⊗[ℂ] Z.carrier}
    (hf : f.field = fieldOfColumns Lf) (hg : g.field = fieldOfColumns Lg) :
    (f ≫ g).field = fieldOfColumns (extend (AlgHom.id ℂ S.InvariantForms) Lg ∘ₗ Lf) :=
  BorelSpace.field_ext_of_const (σ := X.sign) (σ' := Z.sign) fun v => by
    rw [comp_field, BorelSpace.act_compField Y.sign_sign, hf, hg, act_fieldOfColumns_const,
      act_fieldOfColumns_const, act_fieldOfColumns (τ := AlgHom.id ℂ S.InvariantForms)
        (fun ω => (Forms.parityTwist_zero ω.coeff).symm) (hg ▸ g.homogeneous.parity)]
    rfl

/-- Two factorisations with trivial `G` and equivariant chain maps to one module over the
invariant forms, whose cones are acyclic from both, are isomorphic up to homotopy. -/
theorem nonempty_iso_of_cones {N : Type*} [AddCommGroup N] [Module ℂ N]
    [Module S.InvariantForms N] [IsScalarTower ℂ S.InvariantForms N]
    {ρN : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ N} {D : Module.End ℂ N}
    (hF : F ∈ S.leftInvariants)
    (hN : IsSemilinearFactor ScalarForms.parity S.invariantCe (invariantPotential hF) D)
    (hsmul : ∀ s ω x, ρN s (ω • x) = S.invariantAction s ω • ρN s x)
    {u : X.carrier →ₗ[ℂ] N}
    (hu : IsEquivariantChainMap X.generatorAction ρN (freeTotal hX) D u)
    {v : Y.carrier →ₗ[ℂ] N}
    (hv : IsEquivariantChainMap Y.generatorAction ρN (freeTotal hY) D v)
    (hXX : IsAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) X.generatorAction
      (coneAction ScalarForms.parity (degreeCharacter n ℓ 1) ρN X.freeAction) (freeTotal hX)
      (coneOperator ScalarForms.parity D (freeTotal hX) u))
    (hYX : IsAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Y.generatorAction
      (coneAction ScalarForms.parity (degreeCharacter n ℓ 1) ρN X.freeAction) (freeTotal hY)
      (coneOperator ScalarForms.parity D (freeTotal hX) u))
    (hXY : IsAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) X.generatorAction
      (coneAction ScalarForms.parity (degreeCharacter n ℓ 1) ρN Y.freeAction) (freeTotal hX)
      (coneOperator ScalarForms.parity D (freeTotal hY) v))
    (hYY : IsAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) Y.generatorAction
      (coneAction ScalarForms.parity (degreeCharacter n ℓ 1) ρN Y.freeAction) (freeTotal hY)
      (coneOperator ScalarForms.parity D (freeTotal hY) v)) :
    Nonempty (((CategoryTheory.Quotient.functor homotopic).obj X :
        LargeHomotopyCategory S F (split := false)) ≅
          (CategoryTheory.Quotient.functor homotopic).obj Y) := by
  obtain ⟨f, g, hf, hg, hgf, hfg⟩ := exists_homotopyEquiv_of_cones hN
    (isSemilinearFactor_freeTotal hX hF) (isSemilinearFactor_freeTotal hY hF)
    ScalarForms.parity_parity BorelSpace.parity_invariantCe BorelSpace.invariantAction_one
    BorelSpace.invariantAction_mul BorelSpace.parity_invariantAction hsmul hu hv hXX hYX hXY hYY
  refine ⟨⟨(CategoryTheory.Quotient.functor homotopic).map (homOfColumns hX hY hf),
    (CategoryTheory.Quotient.functor homotopic).map (homOfColumns hY hX hg), ?_, ?_⟩⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ (homotopic_of_columns hX hX
      (comp_field_eq (f := homOfColumns hX hY hf) (g := homOfColumns hY hX hg) rfl rfl)
      (id_field_eq X) hgf)
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _ (homotopic_of_columns hY hY
      (comp_field_eq (f := homOfColumns hY hX hg) (g := homOfColumns hX hY hf) rfl rfl)
      (id_field_eq Y) hfg)

end EquivariantFactorization

end MatrixFactorization
