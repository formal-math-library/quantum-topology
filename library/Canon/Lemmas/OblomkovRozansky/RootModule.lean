/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.RingDerivations

/-!
# Modules over the functions with operators of the roots

A module over the regular functions of a space with compatible weights of the torus and the parity
and locally nilpotent operators of the roots that satisfy their relations and the Leibniz rule is
the algebraic form of an equivariant module. Its forms are a complex: on a semi-invariant cover
they are a module with weights, for the torus, the parity and the degree of the forms.

## Main definitions

* `MatrixFactorization.RootOperators`: a module with operators of the roots.
* `MatrixFactorization.RootModule`: such a module, finite, with the relations.
* `MatrixFactorization.RootOperators.formsModule`: its forms as a module with weights.
* `MatrixFactorization.RootModule.sub`: a stable submodule.
-/

noncomputable section

open OblomkovRozansky LocalizedCech MvPolynomial

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The torus, the parity and the counter of the degree of forms. -/
abbrev FormsTorus (n ℓ : ℕ) : Type := (ScaledTorus n ℓ × ℤˣ) × ℂˣ

/-- The weight of the generator of a root. -/
def generatorWeight (a : Root n ℓ) : FormsTorus n ℓ →* ℂˣ where
  toFun x := rootScale a x.1.1 * x.1.1.2.2⁻¹ *
    Units.map (Int.castRingHom ℂ).toMonoidHom x.1.2 * x.2
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_inv]
    ac_rfl

/-- The weight of a monomial in the generators. -/
def formWeight (T : Finset (Root n ℓ)) : FormsTorus n ℓ →* ℂˣ :=
  ∏ a ∈ T, generatorWeight a

/-- The weight of the differential of forms. -/
def formsDegree (n ℓ : ℕ) : FormsTorus n ℓ →* ℂˣ :=
  (degreeCharacter n ℓ (-1)).comp (MonoidHom.fst _ _) * (MonoidHom.snd _ _)⁻¹

theorem rootScale_mul_inv_generatorWeight (a : Root n ℓ) (x : FormsTorus n ℓ) :
    rootScale a x.1.1 * (generatorWeight a x)⁻¹ = formsDegree n ℓ x := by
  obtain ⟨⟨s, u⟩, r⟩ := x
  refine Units.ext ?_
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [generatorWeight, formsDegree, degreeCharacter, Units.val_inv_eq_inv_val] <;>
    field_simp

theorem generatorWeight_bracket (a : Root n ℓ) (j : Fin n) (h₁ : a.row < j) (h₂ : j < a.col)
    (x : FormsTorus n ℓ) :
    (generatorWeight (Root.mk a.copy a.row j h₁) x)⁻¹ *
      (generatorWeight (Root.mk a.copy j a.col h₂) x)⁻¹ * generatorWeight a x =
        formsDegree n ℓ x := by
  obtain ⟨⟨s, u⟩, r⟩ := x
  refine Units.ext ?_
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [generatorWeight, formsDegree, degreeCharacter, rootScale, Units.val_inv_eq_inv_val] <;>
    field_simp

theorem formWeight_insert {a : Root n ℓ} {T : Finset (Root n ℓ)} (h : a ∉ T)
    (x : FormsTorus n ℓ) :
    formWeight (insert a T) x = generatorWeight a x * formWeight T x := by
  simp [formWeight, Finset.prod_insert h]

namespace BorelSpace.CoverFamily

variable {S : BorelSpace G R₀ n ℓ} {ι : Type} (φ : S.CoverFamily ι)

/-- The characters of the functions of a cover on the torus with parity and counter. -/
def formsCharacter (i : ι) : FormsTorus n ℓ →* ℂˣ :=
  (φ.signedWeight i).comp (MonoidHom.fst _ _)

/-- The values of a polynomial in the indices, as regular functions. -/
def evalRing : MvPolynomial ι ℂ →ₐ[ℂ] S.ring where
  toFun p := ⟨(φ.eval p : S.Point → ℂ), (φ.eval p).2.1.1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p q := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' p q := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

theorem evalRing_X_torus (i : ι) (s : ScaledTorus n ℓ) :
    S.ringRep (torusIncl G n ℓ s) (φ.evalRing (X i)) =
      (φ.weight i s : ℂ) • φ.evalRing (X i) := by
  refine Subtype.ext (funext fun z => ?_)
  show (φ.eval (X i) : S.Point → ℂ) ((torusIncl G n ℓ s)⁻¹ • z) =
    (φ.weight i s : ℂ) * (φ.eval (X i) : S.Point → ℂ) z
  simp [eval, φ.fn_smul]

theorem rootDerivation_evalRing (a : Root n ℓ) (p : MvPolynomial ι ℂ) :
    S.rootDerivation a (φ.evalRing p) = 0 :=
  S.rootDerivation_eq_zero a (φ.eval p).2

end BorelSpace.CoverFamily

/-- A module over the regular functions with weights and operators of the roots. -/
structure RootOperators (S : BorelSpace G R₀ n ℓ) where
  /-- The underlying space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [complexModule : Module ℂ carrier]
  [module : Module S.ring carrier]
  [scalarTower : IsScalarTower ℂ S.ring carrier]
  /-- The torus and the parity. -/
  action : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ carrier
  action_smul : ∀ (x : ScaledTorus n ℓ × ℤˣ) (f : S.ring) (m : carrier),
    action x (f • m) = S.ringRep (torusIncl G n ℓ x.1) f • action x m
  iSup_weightVectors : ⨆ c, weightVectors action c = ⊤
  /-- The operators of the roots. -/
  operator : Root n ℓ → Module.End ℂ carrier
  operator_smul : ∀ (a : Root n ℓ) (f : S.ring) (m : carrier),
    operator a (f • m) = S.rootDerivation a f • m + f • operator a m
  operator_action : ∀ (a : Root n ℓ) (x : ScaledTorus n ℓ × ℤˣ) (m : carrier),
    operator a (action x m) = (rootScale a x.1 : ℂ) • action x (operator a m)

/-- A finite module with operators of the roots that satisfy their relations and are locally
nilpotent. -/
structure RootModule (S : BorelSpace G R₀ n ℓ) extends RootOperators S where
  relations : RootRelations operator
  nilpotent : ∀ a m, ∃ k : ℕ, (operator a ^ k) m = 0
  finite : Module.Finite S.ring carrier

namespace RootOperators

variable {S : BorelSpace G R₀ n ℓ}

instance instAddCommGroup (M : RootOperators S) : AddCommGroup M.carrier :=
  M.addCommGroup

instance instComplexModule (M : RootOperators S) : Module ℂ M.carrier :=
  M.complexModule

instance instModule (M : RootOperators S) : Module S.ring M.carrier :=
  M.module

instance instScalarTower (M : RootOperators S) : IsScalarTower ℂ S.ring M.carrier :=
  M.scalarTower

variable (M : RootOperators S)

/-- The action on the forms. -/
def formsAction : FormsTorus n ℓ →* Module.End ℂ (Finset (Root n ℓ) → M.carrier) where
  toFun x := LinearMap.pi fun T =>
    (formWeight T x : ℂ) • (M.action x.1 ∘ₗ LinearMap.proj T)
  map_one' := LinearMap.ext fun m => funext fun T => by simp
  map_mul' x y := LinearMap.ext fun m => funext fun T => by
    simp [smul_smul]

theorem formsAction_apply (x : FormsTorus n ℓ) (m : Finset (Root n ℓ) → M.carrier)
    (T : Finset (Root n ℓ)) :
    M.formsAction x m T = (formWeight T x : ℂ) • M.action x.1 (m T) :=
  rfl

theorem formsExt_formsAction (a : Root n ℓ) (x : FormsTorus n ℓ)
    (m : Finset (Root n ℓ) → M.carrier) :
    formsExt a (M.formsAction x m) =
      ((generatorWeight a x)⁻¹ : ℂˣ) • M.formsAction x (formsExt a m) := by
  funext T
  show (if a ∈ T then Forms.shuffle {a} (T.erase a) • M.formsAction x m (T.erase a) else 0) =
    ((generatorWeight a x)⁻¹ : ℂˣ) • (formWeight T x : ℂ) • M.action x.1
      (if a ∈ T then Forms.shuffle {a} (T.erase a) • m (T.erase a) else 0)
  split_ifs with h
  · rw [formsAction_apply, map_smul, Units.smul_def, smul_smul, smul_smul, smul_smul]
    congr 1
    have e := formWeight_insert (Finset.notMem_erase a T) x
    rw [Finset.insert_erase h] at e
    rw [e]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp

theorem formsInt_formsAction (a : Root n ℓ) (x : FormsTorus n ℓ)
    (m : Finset (Root n ℓ) → M.carrier) :
    formsInt a (M.formsAction x m) =
      (generatorWeight a x : ℂˣ) • M.formsAction x (formsInt a m) := by
  funext T
  show (if a ∈ T then 0 else Forms.shuffle {a} T • M.formsAction x m (insert a T)) =
    (generatorWeight a x : ℂˣ) • (formWeight T x : ℂ) • M.action x.1
      (if a ∈ T then 0 else Forms.shuffle {a} T • m (insert a T))
  split_ifs with h
  · simp
  · rw [formsAction_apply, map_smul, Units.smul_def, smul_smul, smul_smul, smul_smul,
      formWeight_insert h]
    congr 1
    simp only [Units.val_mul]
    ring

/-- The differential of forms has the weight of `formsDegree`. -/
theorem rootDifferential_formsAction (x : FormsTorus n ℓ)
    (m : Finset (Root n ℓ) → M.carrier) :
    rootDifferential M.operator (M.formsAction x m) =
      (formsDegree n ℓ x : ℂ) • M.formsAction x (rootDifferential M.operator m) := by
  have hop : ∀ a, formsMap (Root n ℓ) (M.operator a) (M.formsAction x m) =
      (rootScale a x.1.1) • M.formsAction x (formsMap (Root n ℓ) (M.operator a) m) := fun a => by
    funext T
    show M.operator a ((formWeight T x : ℂ) • M.action x.1 (m T)) =
      (rootScale a x.1.1) • (formWeight T x : ℂ) • M.action x.1 (M.operator a (m T))
    rw [map_smul, M.operator_action, smul_comm, Units.smul_def]
  simp only [rootDifferential, rootBracket, LinearMap.sub_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_sub, map_sum, smul_sub, Finset.smul_sum, ← Units.smul_def]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun a _ => ?_)
    (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_)
  · rw [hop, LinearMap.map_smul_of_tower, formsExt_formsAction, smul_smul,
      rootScale_mul_inv_generatorWeight]
  · rw [formsInt_formsAction, LinearMap.map_smul_of_tower, formsExt_formsAction, smul_smul,
      LinearMap.map_smul_of_tower, formsExt_formsAction, smul_smul,
      ← generatorWeight_bracket a j.1 j.2.1 j.2.2 x]
    congr 1
    ac_rfl

theorem rootDifferential_smul (m : Finset (Root n ℓ) → M.carrier) {f : S.ring}
    (hf : ∀ a, S.rootDerivation a f = 0) :
    rootDifferential M.operator (f • m) = f • rootDifferential M.operator m := by
  let L : M.carrier →ₗ[ℂ] M.carrier :=
    { toFun := fun v => f • v
      map_add' := smul_add f
      map_smul' := fun c v => smul_comm f c v }
  funext T
  exact (rootDifferential_map L (fun a v => by
    show f • M.operator a v = M.operator a (f • v)
    rw [M.operator_smul, hf, zero_smul, zero_add]) m T).symm

theorem iSup_weightVectors_formsAction : ⨆ c, weightVectors M.formsAction c = ⊤ := by
  classical
  refine eq_top_iff.2 fun m _ => ?_
  rw [← Finset.univ_sum_single m]
  refine Submodule.sum_mem _ fun T _ => ?_
  generalize m T = w
  have hm : w ∈ ⨆ c, weightVectors M.action c := M.iSup_weightVectors ▸ Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | zero => simp
  | add v w _ _ hv hw => rw [Pi.single_add]; exact add_mem hv hw
  | mem c v hv =>
    refine Submodule.mem_iSup_of_mem
      (toCharacter (formWeight T) * c.comp (MonoidHom.fst _ _)) fun x => funext fun U => ?_
    rw [formsAction_apply]
    rcases eq_or_ne U T with rfl | hU
    · simp [hv x.1, smul_smul, toCharacter]
    · simp [hU]

variable {ι : Type} (φ : S.CoverFamily ι)

/-- The forms as a module with weights. -/
def formsModule : WeightedModule φ.formsCharacter (formsDegree n ℓ) where
  carrier := Finset (Root n ℓ) → M.carrier
  module := Module.compHom _ φ.evalRing.toRingHom
  scalarTower := by
    let := Module.compHom (Finset (Root n ℓ) → M.carrier) φ.evalRing.toRingHom
    refine ⟨fun c p m => ?_⟩
    show φ.evalRing (c • p) • m = c • φ.evalRing p • m
    rw [map_smul, smul_assoc]
  action := M.formsAction
  action_smul x i m := funext fun T => by
    show (formWeight T x : ℂ) • M.action x.1 (φ.evalRing (X i) • m T) =
      (φ.weight i x.1.1 : ℂ) • φ.evalRing (X i) • (formWeight T x : ℂ) • M.action x.1 (m T)
    rw [M.action_smul, φ.evalRing_X_torus, smul_assoc, smul_comm (φ.evalRing (X i))
      (formWeight T x : ℂ), smul_comm (formWeight T x : ℂ) (φ.weight i x.1.1 : ℂ)]
  differential :=
    letI := Module.compHom (Finset (Root n ℓ) → M.carrier) φ.evalRing.toRingHom
    { toFun := rootDifferential M.operator
      map_add' := map_add _
      map_smul' := fun p m => M.rootDifferential_smul m fun a => φ.rootDerivation_evalRing a p }
  differential_action := M.rootDifferential_formsAction
  iSup_weightVectors := M.iSup_weightVectors_formsAction

variable {M} {N : RootOperators S}

/-- A map of the modules that commutes with the weights and the operators. -/
structure IsHom (f : M.carrier →ₗ[S.ring] N.carrier) : Prop where
  map_action : ∀ x m, N.action x (f m) = f (M.action x m)
  map_operator : ∀ a m, f (M.operator a m) = N.operator a (f m)

/-- A map on the forms. -/
def formsHom (f : M.carrier →ₗ[S.ring] N.carrier) :
    (M.formsModule φ).carrier →ₗ[MvPolynomial ι ℂ] (N.formsModule φ).carrier where
  toFun m := fun T => f (m T)
  map_add' m m' := funext fun T => map_add f (m T) (m' T)
  map_smul' p m := funext fun T => map_smul f (φ.evalRing p) (m T)

theorem IsHom.formsHom_action {f : M.carrier →ₗ[S.ring] N.carrier} (hf : IsHom f)
    (x : FormsTorus n ℓ) (m : (M.formsModule φ).carrier) :
    (N.formsModule φ).action x (formsHom φ f m) = formsHom φ f ((M.formsModule φ).action x m) :=
  funext fun T => by
    show (formWeight T x : ℂ) • N.action x.1 (f (m T)) =
      f ((formWeight T x : ℂ) • M.action x.1 (m T))
    rw [hf.map_action, LinearMap.map_smul_of_tower]

theorem IsHom.formsHom_differential {f : M.carrier →ₗ[S.ring] N.carrier} (hf : IsHom f)
    (m : (M.formsModule φ).carrier) :
    formsHom φ f ((M.formsModule φ).differential m) =
      (N.formsModule φ).differential (formsHom φ f m) :=
  funext fun T => rootDifferential_map (f.restrictScalars ℂ) hf.map_operator m T

theorem formsHom_injective {f : M.carrier →ₗ[S.ring] N.carrier} (hf : Function.Injective f) :
    Function.Injective (formsHom φ f) := fun _ _ h => funext fun T => hf (congrFun h T)

theorem formsHom_surjective {f : M.carrier →ₗ[S.ring] N.carrier} (hf : Function.Surjective f) :
    Function.Surjective (formsHom φ f) := fun y =>
  ⟨fun T => (hf (y T)).choose, funext fun T => (hf (y T)).choose_spec⟩

theorem ker_formsHom {K : RootOperators S} {g : K.carrier →ₗ[S.ring] M.carrier}
    {f : M.carrier →ₗ[S.ring] N.carrier} (h : LinearMap.ker f = LinearMap.range g) :
    LinearMap.ker (formsHom φ f) = LinearMap.range (formsHom φ g) := by
  refine le_antisymm (fun m hm => ?_) ?_
  · have hm' : ∀ T, ∃ k, g k = m T := fun T => by
      have : m T ∈ LinearMap.ker f := congrFun hm T
      rwa [h] at this
    exact ⟨fun T => (hm' T).choose, funext fun T => (hm' T).choose_spec⟩
  · rintro _ ⟨k, rfl⟩
    exact funext fun T => (h.ge ⟨k T, rfl⟩ :)

end RootOperators

namespace RootModule

variable {S : BorelSpace G R₀ n ℓ} (M : RootModule S) {ι : Type} (φ : S.CoverFamily ι)

theorem formsModule_differential_mul_self :
    (M.formsModule φ).differential * (M.formsModule φ).differential = 0 :=
  LinearMap.ext fun m => LinearMap.congr_fun (rootDifferential_mul_self M.relations) m

/-- A submodule stable under the weights and the operators. -/
def sub [IsNoetherianRing S.ring] (U : Submodule S.ring M.carrier)
    (hact : ∀ x, ∀ m ∈ U, M.action x m ∈ U) (hop : ∀ a, ∀ m ∈ U, M.operator a m ∈ U) :
    RootModule S where
  carrier := U
  addCommGroup := inferInstance
  complexModule := inferInstance
  module := inferInstance
  action := restrictAction M.action (U.restrictScalars ℂ) hact
  action_smul x f m := Subtype.ext (M.action_smul x f m)
  iSup_weightVectors := iSup_weightVectors_restrictAction _ _ fun v _ =>
    orbit_mem_span_characters M.iSup_weightVectors v
  operator a := (M.operator a).restrict (p := U.restrictScalars ℂ) (q := U.restrictScalars ℂ)
    (hop a)
  operator_smul a f m := Subtype.ext (M.operator_smul a f m)
  operator_action a x m := Subtype.ext (M.operator_action a x m)
  relations := M.relations.restrict (U.restrictScalars ℂ) hop
  nilpotent a := exists_restrict_pow_apply_eq_zero (U.restrictScalars ℂ) (hop a) (M.nilpotent a)
  finite :=
    haveI := M.finite
    Module.Finite.of_injective U.subtype U.injective_subtype

theorem isHom_sub_subtype [IsNoetherianRing S.ring] (U : Submodule S.ring M.carrier)
    (hact : ∀ x, ∀ m ∈ U, M.action x m ∈ U) (hop : ∀ a, ∀ m ∈ U, M.operator a m ∈ U) :
    RootOperators.IsHom (M := (M.sub U hact hop).toRootOperators) (N := M.toRootOperators)
      U.subtype :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

end RootModule

end MatrixFactorization
