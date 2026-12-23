import Canon.ClassicalLanglands.TensorConnection
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BasicOpenModule
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.RingTheory.BalancedLocalization
import Canon.Lemmas.SatakeTheory.RankOne.ScalarExtension

/-!
# Extension of scalars on affine opens

Let `φ` be a map from the functions of a scheme to a sheaf of rings which is quasi-coherent as a
module over the functions, acting from the left. For a quasi-coherent module `M` the presheaf
`D ⊗ M` localizes on affine opens: its associated sheaf has the same sections there and is
quasi-coherent.

## Main results

* `SatakeTheory.RankOne.isLocalizingPresheaf_scalarPresheaf`
* `SatakeTheory.RankOne.bijective_pairsSection`, `SatakeTheory.RankOne.isQuasicoherent_scalarExtension`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ClassicalLanglands

namespace SatakeTheory.RankOne

variable {X : Scheme.{u}} {D : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (φ : X.ringCatSheaf ⟶ D) {U V : X.Opens}

/-- Modules over the sheaf of rings as modules over the functions. -/
abbrev toFunctions : SheafOfModules.{u} D ⥤ X.Modules := SheafOfModules.restrictScalars φ

/-- The sections of the sheaf of rings. -/
def Operators (_ : X.ringCatSheaf ⟶ D) (U : X.Opens) : Type u := D.obj.obj (op U)

instance : Ring (Operators φ U) := inferInstanceAs (Ring (D.obj.obj (op U)))

/-- Multiplication by a function. -/
def functionOperator (U : X.Opens) : Γ(X, U) →+* Operators φ U := (φ.hom.app (op U)).hom

/-- Restriction of functions. -/
def restrictFunctions (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom

theorem restrictFunctions_self (a : Γ(X, U)) : restrictFunctions le_rfl a = a :=
  ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) a

/-- Restriction of operators. -/
def operatorRes (h : V ≤ U) : Operators φ U →+* Operators φ V := (D.obj.map (homOfLE h).op).hom

theorem operatorRes_functionOperator (h : V ≤ U) (a : Γ(X, U)) :
    operatorRes φ h (functionOperator φ U a) = functionOperator φ V (restrictFunctions h a) :=
  (ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE h).op) a).symm

variable (g : Γ(X, U))

/-- Operators as a module over the functions, from the left. -/
@[implicit_reducible]
def functionsModule : Module Γ(X, U) (Operators φ U) := Module.compHom _ (functionOperator φ U)

/-- Operators on a basic open as a module over the functions on the open, from the left. -/
@[implicit_reducible]
def basicOpenFunctionsModule : Module Γ(X, U) (Operators φ (X.basicOpen g)) :=
  Module.compHom _ ((functionOperator φ _).comp (restrictFunctions (X.basicOpen_le g)))

attribute [local instance] functionsModule basicOpenFunctionsModule Scheme.Modules.basicOpenModule

/-- Restriction of operators, linear over the functions acting from the left. -/
def operatorResLeft : Operators φ U →ₗ[Γ(X, U)] Operators φ (X.basicOpen g) where
  toFun := operatorRes φ (X.basicOpen_le g)
  map_add' := map_add _
  map_smul' r P := (map_mul (operatorRes φ (X.basicOpen_le g)) (functionOperator φ U r) P).trans
    (congrArg (· * operatorRes φ (X.basicOpen_le g) P)
      (operatorRes_functionOperator φ (X.basicOpen_le g) r))

/-- Right multiplication by functions. -/
def rightFunction (r : Γ(X, U)) : Module.End Γ(X, U) (Operators φ U) where
  toFun P := P * functionOperator φ U r
  map_add' P Q := add_mul P Q _
  map_smul' a P := mul_assoc (functionOperator φ U a) P _

/-- Right multiplication by restricted functions on a basic open. -/
def rightFunctionBasicOpen : Γ(X, U) →+* Module.End Γ(X, U) (Operators φ (X.basicOpen g)) where
  toFun r :=
    { toFun := fun P => P * functionOperator φ _ (restrictFunctions (X.basicOpen_le g) r)
      map_add' := fun P Q => add_mul P Q _
      map_smul' := fun a P =>
        mul_assoc (functionOperator φ _ (restrictFunctions (X.basicOpen_le g) a)) P _ }
  map_one' := LinearMap.ext fun P => by
    change P * _ = P
    rw [map_one, map_one, mul_one]
  map_mul' r s := LinearMap.ext fun P => by
    change P * _ = P * _ * _
    rw [mul_comm r s, map_mul, map_mul, mul_assoc]
  map_zero' := LinearMap.ext fun P => by
    change P * _ = 0
    rw [map_zero, map_zero, mul_zero]
  map_add' r s := LinearMap.ext fun P => by
    change P * _ = P * _ + P * _
    rw [map_add, map_add, mul_add]

theorem rightFunctionBasicOpen_apply (r : Γ(X, U)) (P : Operators φ (X.basicOpen g)) :
    rightFunctionBasicOpen φ g r P =
      P * functionOperator φ _ (restrictFunctions (X.basicOpen_le g) r) :=
  rfl

theorem isUnit_rightFunctionBasicOpen : IsUnit (rightFunctionBasicOpen φ g g) := by
  have hg : IsUnit (restrictFunctions (X.basicOpen_le g) g) :=
    X.toRingedSpace.isUnit_res_basicOpen g
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hg
  let w : Module.End Γ(X, U) (Operators φ (X.basicOpen g)) :=
    { toFun := fun P => P * functionOperator φ _ b
      map_add' := fun P Q => add_mul P Q _
      map_smul' := fun a P =>
        mul_assoc (functionOperator φ _ (restrictFunctions (X.basicOpen_le g) a)) P _ }
  refine ⟨⟨rightFunctionBasicOpen φ g g, w, LinearMap.ext fun P => ?_, LinearMap.ext fun P => ?_⟩,
    rfl⟩
  · change P * functionOperator φ _ b *
      functionOperator φ _ (restrictFunctions (X.basicOpen_le g) g) = P
    rw [mul_assoc, ← map_mul, mul_comm, hb, map_one, mul_one]
  · change P * functionOperator φ _ (restrictFunctions (X.basicOpen_le g) g) *
      functionOperator φ _ b = P
    rw [mul_assoc, ← map_mul, hb, map_one, mul_one]

/-- On an affine open the operators on a basic open are those on the open with the function
inverted on the left. -/
theorem isLocalizedModule_operatorResLeft (hU : IsAffineOpen U)
    (hD : ((toFunctions φ).obj (SheafOfModules.unit D)).IsQuasicoherent) :
    IsLocalizedModule (Submonoid.powers g) (operatorResLeft φ g) :=
  Scheme.Modules.isLocalizedModule_resBasicOpen
    ((toFunctions φ).obj (SheafOfModules.unit D)) g hU

variable (M : X.Modules)

/-- Sections of the presheaf `D ⊗ M`. -/
abbrev ScalarPairs (U : X.Opens) : Type u := (scalarBimodule φ).TensorObj M.val U

/-- An open as a neighbourhood of itself. -/
abbrev selfNhds (U : X.Opens) : RelativeBimodule.Nhds (𝟙 X.toTopCat) U := ⟨U, le_rfl⟩

/-- Sections of `D ⊗ M` as a module over the functions, from the left. -/
@[implicit_reducible]
def scalarPairsModule (U : X.Opens) : Module Γ(X, U) (ScalarPairs φ M U) :=
  Module.compHom (R := D.obj.obj (op U)) _ (functionOperator φ U)

attribute [local instance] scalarPairsModule

/-- An operator tensor a section over the same open. -/
def scalarTmul (P : Operators φ U) : Γ(M, U) →+ ScalarPairs φ M U :=
  AddMonoidHom.mk' (fun m => (scalarBimodule φ).tmul (M := M.val) (selfNhds U) P m)
    fun m n => (scalarBimodule φ).tmul_add (M := M.val) (selfNhds U) P m n

/-- The pairing is additive in the operator. -/
theorem scalarTmul_add (P Q : Operators φ U) (m : Γ(M, U)) :
    scalarTmul φ M (P + Q) m = scalarTmul φ M P m + scalarTmul φ M Q m :=
  (scalarBimodule φ).add_tmul (M := M.val) (selfNhds U) P Q m

/-- Functions act on the left factor. -/
theorem smul_scalarTmul (r : Γ(X, U)) (P : Operators φ U) (m : Γ(M, U)) :
    r • scalarTmul φ M P m = scalarTmul φ M (functionOperator φ U r * P) m :=
  (scalarBimodule φ).smul_tmul (M := M.val) (selfNhds U) (functionOperator φ U r) P m

/-- The pairing is balanced. -/
theorem scalarTmul_mul (r : Γ(X, U)) (P : Operators φ U) (m : Γ(M, U)) :
    scalarTmul φ M (P * functionOperator φ U r) m = scalarTmul φ M P (r • m) := by
  have h := (scalarBimodule φ).act_tmul (M := M.val) (selfNhds U) r P m
  change scalarTmul φ M (P * functionOperator φ U (restrictFunctions le_rfl r)) m =
    scalarTmul φ M P (r • m) at h
  rwa [restrictFunctions_self] at h

/-- Restriction of sections of `D ⊗ M`. -/
def resPairs (h : V ≤ U) : ScalarPairs φ M U →+ ScalarPairs φ M V :=
  ((scalarBimodule φ).restrict (M := M.val) (homOfLE h)).toAddMonoidHom

/-- Restriction of a pair. -/
theorem resPairs_tmul (h : V ≤ U) (P : Operators φ U) (m : Γ(M, U)) :
    resPairs φ M h (scalarTmul φ M P m) = scalarTmul φ M (operatorRes φ h P) (M.res h m) :=
  ((scalarBimodule φ).restrict_tmul (M := M.val) (homOfLE h) (selfNhds U) P m).trans
    ((scalarBimodule φ).tmul_map (M := M.val) (RelativeBimodule.nhdsMap (homOfLE h) (selfNhds U))
      (V' := selfNhds V) (homOfLE h) _ m).symm

/-- Restriction is semilinear. -/
theorem resPairs_smul (h : V ≤ U) (r : Γ(X, U)) (x : ScalarPairs φ M U) :
    resPairs φ M h (r • x) = restrictFunctions h r • resPairs φ M h x :=
  (((scalarBimodule φ).restrict (M := M.val) (homOfLE h)).map_smulₛₗ (functionOperator φ U r)
    x).trans (congrArg (fun P : Operators φ V =>
      HSMul.hSMul (α := D.obj.obj (op V)) P (resPairs φ M h x))
      (operatorRes_functionOperator φ h r))

/-- Additive maps out of `D ⊗ M` over an open agree if they agree on pairs. -/
theorem scalarPairs_ext {G : Type*} [AddCommGroup G] {α β : ScalarPairs φ M U →+ G}
    (h : ∀ P m, α (scalarTmul φ M P m) = β (scalarTmul φ M P m)) : α = β :=
  (scalarBimodule φ).tensor_ext fun W t m => by
    rw [← (scalarBimodule φ).tmul_map (M := M.val) W (V' := ⟨U, le_rfl⟩) (homOfLE W.2) t m]
    exact h t _

variable (hD : ((toFunctions φ).obj (SheafOfModules.unit D)).IsQuasicoherent)
  [M.IsQuasicoherent]

include hD in
/-- Up to a power of `g`, pairs on `D(g)` come from the affine open. -/
theorem exists_lift_scalarTmul (hU : IsAffineOpen U) (Q : Operators φ (X.basicOpen g))
    (y : Γ(M, X.basicOpen g)) :
    ∃ (N : ℕ) (x : ScalarPairs φ M U), resPairs φ M (X.basicOpen_le g) x =
      restrictFunctions (X.basicOpen_le g) g ^ N • scalarTmul φ M Q y := by
  have hV : X.basicOpen g ≤ U := X.basicOpen_le g
  obtain ⟨n, m, hm⟩ :=
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (M := M) hU).exists_lift g y
  have hm' : M.res hV m = restrictFunctions hV g ^ n • y := hm
  have hg : IsUnit (restrictFunctions hV g ^ n) := (X.toRingedSpace.isUnit_res_basicOpen g).pow n
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv'.1 hg
  have := isLocalizedModule_operatorResLeft φ g hU hD
  obtain ⟨⟨P, _, N, rfl⟩, hP⟩ := IsLocalizedModule.surj (Submonoid.powers g)
    (operatorResLeft φ g) (Q * functionOperator φ _ c)
  have hP' : functionOperator φ _ (restrictFunctions hV (g ^ N)) * (Q * functionOperator φ _ c) =
      operatorRes φ hV P := hP
  let a := restrictFunctions hV g
  have e : operatorRes φ hV P * functionOperator φ _ (a ^ n) =
      functionOperator φ _ (a ^ N) * Q := by
    rw [← hP', mul_assoc, mul_assoc, ← map_mul, hc, map_one, mul_one, map_pow]
  refine ⟨N, scalarTmul φ M P m, (resPairs_tmul φ M hV P m).trans ?_⟩
  refine (congrArg (scalarTmul φ M (operatorRes φ hV P)) hm').trans ?_
  refine (scalarTmul_mul φ M (a ^ n) _ y).symm.trans ?_
  exact (congrArg (fun R => scalarTmul φ M R y) e).trans (smul_scalarTmul φ M (a ^ N) Q y).symm

include hD in
/-- Up to a power of `g`, sections on `D(g)` come from the affine open. -/
theorem exists_lift_scalarPairs (hU : IsAffineOpen U) (z : ScalarPairs φ M (X.basicOpen g)) :
    ∃ (N : ℕ) (x : ScalarPairs φ M U), resPairs φ M (X.basicOpen_le g) x =
      restrictFunctions (X.basicOpen_le g) g ^ N • z := by
  let ρ := resPairs φ M (X.basicOpen_le g)
  let a := restrictFunctions (X.basicOpen_le g) g
  have hρ : ∀ (i : ℕ) (x : ScalarPairs φ M U) (N : ℕ) (z : ScalarPairs φ M (X.basicOpen g)),
      ρ x = a ^ N • z → ρ (g ^ i • x) = a ^ (i + N) • z := fun i x N z hx => by
    refine (resPairs_smul φ M _ (g ^ i) x).trans ?_
    refine (congrArg₂ (· • ·) (map_pow (restrictFunctions _) g i) hx).trans ?_
    rw [smul_smul, ← pow_add]
  let S : AddSubgroup (ScalarPairs φ M (X.basicOpen g)) :=
    { carrier := {z | ∃ (N : ℕ) (x : ScalarPairs φ M U), ρ x = a ^ N • z}
      zero_mem' := ⟨0, 0, (map_zero ρ).trans (smul_zero _).symm⟩
      add_mem' := by
        rintro z w ⟨N, x, hx⟩ ⟨N', x', hx'⟩
        refine ⟨N + N', g ^ N' • x + g ^ N • x', ?_⟩
        refine (map_add ρ _ _).trans ((congrArg₂ (· + ·)
          (hρ N' x N z hx) (hρ N x' N' w hx')).trans ?_)
        rw [smul_add, add_comm N N']
      neg_mem' := by
        rintro z ⟨N, x, hx⟩
        exact ⟨N, -x, (map_neg ρ x).trans ((congrArg Neg.neg hx).trans (smul_neg _ _).symm)⟩ }
  have h : (QuotientAddGroup.mk' S : ScalarPairs φ M (X.basicOpen g) →+ _) = 0 :=
    scalarPairs_ext φ M fun Q y =>
      (QuotientAddGroup.eq_zero_iff _).2 (exists_lift_scalarTmul φ g M hD hU Q y)
  exact (QuotientAddGroup.eq_zero_iff z).1 (DFunLike.congr_fun h z)

omit [M.IsQuasicoherent] in
/-- A pairing on `D(g)` balanced over the functions on the affine open is balanced over those on
`D(g)`. -/
theorem balanced_of_basicOpen {G : Type*} [AddCommGroup G] (hU : IsAffineOpen U)
    (b' : Operators φ (X.basicOpen g) →+ Γ(M, X.basicOpen g) →+ G)
    (h : ∀ r Q y, b' (rightFunctionBasicOpen φ g r Q) y = b' Q (r • y))
    (r : Γ(X, X.basicOpen g)) (Q : Operators φ (X.basicOpen g)) (y : Γ(M, X.basicOpen g)) :
    b' (Q * functionOperator φ _ r) y = b' Q (r • y) := by
  have hV : X.basicOpen g ≤ U := X.basicOpen_le g
  let := (restrictFunctions hV).toAlgebra
  have : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) := hU.isLocalization_basicOpen g
  obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers g) r
  have ha' : r * restrictFunctions hV (g ^ n) = restrictFunctions hV a := ha
  have hg : IsUnit (restrictFunctions hV (g ^ n)) := by
    rw [map_pow]
    exact (X.toRingedSpace.isUnit_res_basicOpen g).pow n
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv'.1 hg
  let Q' := Q * functionOperator φ _ c
  have h₁ : Q * functionOperator φ _ r = rightFunctionBasicOpen φ g a Q' := by
    rw [rightFunctionBasicOpen_apply, mul_assoc, ← map_mul, ← ha', mul_left_comm, hc, mul_one]
  have h₂ : Q = rightFunctionBasicOpen φ g (g ^ n) Q' := by
    rw [rightFunctionBasicOpen_apply, mul_assoc, ← map_mul, hc, map_one, mul_one]
  have h₃ : a • y = g ^ n • r • y :=
    (congrArg (· • y) ha'.symm).trans ((congrArg (· • y) (mul_comm r _)).trans (mul_smul _ r y))
  exact (congrArg (fun R => b' R y) h₁).trans <| (h a Q' y).trans <| (congrArg (b' Q') h₃).trans <|
    (h (g ^ n) Q' (r • y)).symm.trans (congrArg (fun R => b' R (r • y)) h₂).symm

include hD in
/-- A section on an affine open vanishing on `D(g)` is killed by a power of `g`. -/
theorem exists_torsion_scalarPairs (hU : IsAffineOpen U) (x : ScalarPairs φ M U)
    (hx : resPairs φ M (X.basicOpen_le g) x = 0) : ∃ n : ℕ, g ^ n • x = 0 := by
  have hV : X.basicOpen g ≤ U := X.basicOpen_le g
  let G := LocalizedModule (Submonoid.powers g) (ScalarPairs φ M U)
  let ι : ScalarPairs φ M U →ₗ[Γ(X, U)] G := LocalizedModule.mkLinearMap _ _
  have := isLocalizedModule_operatorResLeft φ g hU hD
  have := Scheme.Modules.isLocalizedModule_resBasicOpen M g hU
  let b : Operators φ U →ₗ[Γ(X, U)] Γ(M, U) →+ G :=
    { toFun := fun P => ι.toAddMonoidHom.comp (scalarTmul φ M P)
      map_add' := fun P Q => AddMonoidHom.ext fun m =>
        (congrArg ι (scalarTmul_add φ M P Q m)).trans (map_add ι _ _)
      map_smul' := fun a P => AddMonoidHom.ext fun m =>
        (congrArg ι (smul_scalarTmul φ M a P m).symm).trans (map_smul ι a _) }
  have hG : IsUnit (algebraMap Γ(X, U) (Module.End Γ(X, U) G) g) :=
    IsLocalizedModule.map_units ι (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)
  have hright : ∀ r P, operatorResLeft φ g (rightFunction φ r P) =
      rightFunctionBasicOpen φ g r (operatorResLeft φ g P) := fun r P =>
    (map_mul (operatorRes φ hV) P (functionOperator φ U r)).trans
      (congrArg (operatorRes φ hV P * ·) (operatorRes_functionOperator φ hV r))
  obtain ⟨b', hb', -, hbal⟩ := IsLocalizedModule.Away.exists_balanced_lift
    (T := Operators φ U) (T' := Operators φ (X.basicOpen g)) hG
    (operatorResLeft φ g) (M.resBasicOpen g) (rightFunction φ) (rightFunctionBasicOpen φ g) hright
    (isUnit_rightFunctionBasicOpen φ g) b fun r P m => congrArg ι (scalarTmul_mul φ M r P m)
  have hbalV := balanced_of_basicOpen φ g M hU b' hbal
  let ψ := (scalarBimodule φ).additiveLift (M := M.val) (U := X.basicOpen g)
    (fun W => AddMonoidHom.mk'
      (fun t : Operators φ (X.basicOpen g) =>
        (b' t).comp (AddMonoidHom.mk' (fun m : Γ(M, W.1) => M.res W.2 m) fun _ _ => map_add _ _ _))
      fun t t' => AddMonoidHom.ext fun m =>
        DFunLike.congr_fun (map_add b' t t') (M.res W.2 m))
    (fun W r t m => (hbalV (restrictFunctions W.2 r) t (M.res W.2 m)).trans
      (congrArg (b' t) (M.res_smul W.2 r m).symm))
    fun W W' j t m => (congrArg (b' t) (M.res_res j.le W'.2 m)).symm
  have hψι : ψ.comp (resPairs φ M hV) = ι.toAddMonoidHom := scalarPairs_ext φ M fun P m => by
    refine (congrArg ψ (resPairs_tmul φ M hV P m)).trans ?_
    refine ((scalarBimodule φ).additiveLift_tmul (M := M.val) _ _ _
      (selfNhds (X.basicOpen g)) _ _).trans ?_
    refine (congrArg (b' _) (M.res_self _)).trans ?_
    exact hb' P m
  have h0 : ι x = 0 := (DFunLike.congr_fun hψι x).symm.trans ((congrArg ψ hx).trans (map_zero ψ))
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) ι).1 h0
  exact ⟨n, hn⟩

/-- `D ⊗ M` as a presheaf of modules over the functions, which act from the left. -/
abbrev scalarPresheaf : X.PresheafOfModules :=
  (PresheafOfModules.restrictScalars φ.hom).obj ((scalarBimodule φ).tensorObj M.val)

include hD in
/-- The presheaf `D ⊗ M` turns basic opens of affine opens into localizations. -/
theorem isLocalizingPresheaf_scalarPresheaf :
    Scheme.Modules.IsLocalizingPresheaf (scalarPresheaf φ M) := fun _ hU g =>
  (RingHom.isBaseChangeMap_iff_of_away g (hU.isLocalization_basicOpen g)
    (resPairs_smul φ M (X.basicOpen_le g))).2
    ⟨exists_lift_scalarPairs φ g M hD hU, exists_torsion_scalarPairs φ g M hD hU⟩

/-- Extension of scalars to the sheaf of rings. -/
abbrev scalarExtension : X.Modules ⥤ SheafOfModules.{u} D :=
  SheafOfModules.forget _ ⋙ (scalarBimodule φ).tensor ⋙ PresheafOfModules.sheafification (𝟙 D.obj)

/-- The map from `D(U) ⊗ M(U)` to the sections of the associated sheaf. -/
def pairsSection (U : X.Opens) :
    ScalarPairs φ M U →+ ((scalarExtension φ).obj M).val.obj (op U) :=
  ((((PresheafOfModules.sheafificationAdjunction (𝟙 D.obj)).unit.app
    ((scalarBimodule φ).tensorObj M.val)).app (op U)).hom).toAddMonoidHom

omit [M.IsQuasicoherent] in
/-- The map to sections is linear over the functions. -/
theorem pairsSection_smul (r : Γ(X, U)) (x : ScalarPairs φ M U) :
    pairsSection φ M U (r • x) = HSMul.hSMul
      (β := Γ((toFunctions φ).obj ((scalarExtension φ).obj M), U)) r
        (pairsSection φ M U x) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 D.obj)).unit.app
    ((scalarBimodule φ).tensorObj M.val)).app (op U)).hom.map_smul (functionOperator φ U r) x

omit [M.IsQuasicoherent] in
/-- The map to sections commutes with restriction. -/
theorem res_pairsSection (h : V ≤ U) (x : ScalarPairs φ M U) :
    ((toFunctions φ).obj ((scalarExtension φ).obj M)).res h
      (pairsSection φ M U x) = pairsSection φ M V (resPairs φ M h x) :=
  (PresheafOfModules.naturality_apply ((PresheafOfModules.sheafificationAdjunction
    (𝟙 D.obj)).unit.app ((scalarBimodule φ).tensorObj M.val)) (homOfLE h).op x).symm

include hD in
/-- On an affine open the sections of the associated sheaf are `D(U) ⊗ M(U)`. -/
theorem bijective_pairsSection (hU : IsAffineOpen U) : Function.Bijective (pairsSection φ M U) :=
  Scheme.Modules.bijective_sheafificationSection (isLocalizingPresheaf_scalarPresheaf φ M hD) hU

include hD in
/-- Extension of scalars keeps quasi-coherence. -/
theorem isQuasicoherent_scalarExtension :
    ((toFunctions φ).obj ((scalarExtension φ).obj M)).IsQuasicoherent := by
  refine (Scheme.Modules.isQuasicoherent_iff_forall_isLocalizingOn _).2 fun U hU => ?_
  refine ⟨fun g y => ?_, fun g t ht => ?_⟩
  · obtain ⟨y, rfl⟩ := (bijective_pairsSection φ M hD (hU.basicOpen g)).2 y
    obtain ⟨n, x, hx⟩ := exists_lift_scalarPairs φ g M hD hU y
    refine ⟨n, pairsSection φ M U x, ?_⟩
    exact (res_pairsSection φ M _ x).trans ((congrArg _ hx).trans (pairsSection_smul φ M _ y))
  · obtain ⟨x, rfl⟩ := (bijective_pairsSection φ M hD hU).2 t
    obtain ⟨n, hn⟩ := exists_torsion_scalarPairs φ g M hD hU x
      ((bijective_pairsSection φ M hD (hU.basicOpen g)).1
        ((res_pairsSection φ M _ x).symm.trans (ht.trans (map_zero _).symm)))
    exact ⟨n, (pairsSection_smul φ M _ x).symm.trans ((congrArg _ hn).trans (map_zero _))⟩

section Maps

variable {L : X.Modules} {N : SheafOfModules.{u} D}

/-- The map from pairs to sections is linear over the operators. -/
theorem pairsSection_tmul (Q : Operators φ U) (m : Γ(L, U)) :
    pairsSection φ L U (scalarTmul φ L Q m) =
      HSMul.hSMul (α := D.obj.obj (op U)) Q (pairsSection φ L U (scalarTmul φ L 1 m)) := by
  refine Eq.trans (congrArg (pairsSection φ L U) ?_)
    ((((PresheafOfModules.sheafificationAdjunction (𝟙 D.obj)).unit.app
      ((scalarBimodule φ).tensorObj L.val)).app (op U)).hom.map_smul (Q : D.obj.obj (op U)) _)
  exact ((congrArg (fun P => scalarTmul φ L P m) (mul_one Q).symm).trans
    ((scalarBimodule φ).smul_tmul (M := L.val) (selfNhds U) Q (1 : Operators φ U) m).symm)

/-- A map out of an extended module, on pairs. -/
theorem scalarExtension_hom_app (g : (scalarExtension φ).obj L ⟶ N) (Q : Operators φ U)
    (m : Γ(L, U)) : g.val.app (op U) (pairsSection φ L U (scalarTmul φ L Q m)) =
      HSMul.hSMul (α := D.obj.obj (op U)) Q
        (g.val.app (op U) (pairsSection φ L U (scalarTmul φ L 1 m))) :=
  (congrArg (g.val.app (op U)) (pairsSection_tmul φ Q m)).trans
    ((g.val.app (op U)).hom.map_smul (Q : D.obj.obj (op U)) _)

/-- A map adjoint to a map of modules over the functions, on pairs. -/
theorem scalarAdjunction_symm_app (ψ : L ⟶ (toFunctions φ).obj N) (Q : Operators φ U)
    (m : Γ(L, U)) :
    (((scalarAdjunction φ).homEquiv L N).symm ψ).val.app (op U)
      (pairsSection φ L U (scalarTmul φ L Q m)) =
        HSMul.hSMul (α := D.obj.obj (op U)) (β := N.val.obj (op U)) Q (ψ.app U m) := by
  refine (scalarExtension_hom_app φ _ Q m).trans
    (congrArg (HSMul.hSMul (α := D.obj.obj (op U)) Q) ?_)
  have h := ((scalarAdjunction φ).homEquiv_unit L N _).symm.trans
    (((scalarAdjunction φ).homEquiv L N).apply_symm_apply ψ)
  exact congr(($h).val.app (op U) m)

/-- The action map on a pair. -/
theorem scalarAdjunction_counit_app (Q : Operators φ U) (s : Γ((toFunctions φ).obj N, U)) :
    ((scalarAdjunction φ).counit.app N).val.app (op U)
        (pairsSection φ ((toFunctions φ).obj N) U (scalarTmul φ _ Q s)) =
      HSMul.hSMul (α := D.obj.obj (op U)) (β := N.val.obj (op U)) Q s := by
  have h := (scalarAdjunction φ).homEquiv_symm_id N
  exact congr(($h).val.app (op U) _).symm.trans (scalarAdjunction_symm_app φ (𝟙 _) Q s)

end Maps

end SatakeTheory.RankOne
