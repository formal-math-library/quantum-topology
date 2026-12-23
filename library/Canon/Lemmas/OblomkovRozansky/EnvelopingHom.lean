import Canon.Lemmas.FurtherTheory.EquivariantResolution.StrictTarget
import Canon.Lemmas.FurtherNotions.ChevalleyEilenberg
import Canon.OblomkovRozansky.ClosureInvariants.Derived

/-!
# The derived invariants as equivariant maps

The Chevalley–Eilenberg complex of `𝔫^ℓ` is `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ`.  Let `M` be the module of a
factorization, with a differential `D` that commutes with the unipotent radicals.  The derived
invariants are the `U(𝔫^ℓ)`-linear maps from the complex to `M`, with the differential `D + d_ce`.

## Main definitions

* `OblomkovRozansky.EnvelopingHom.differential`: the differential of the complex.
* `OblomkovRozansky.EnvelopingHom.Sections`: the module `M` over `U(𝔫^ℓ)`.
* `OblomkovRozansky.EnvelopingHom.homFactorization`: the `U(𝔫^ℓ)`-linear maps from the complex
  to `M`, as a factorization.

## Main results

* `OblomkovRozansky.EnvelopingHom.differential_tmul`: the formula for the differential.
* `OblomkovRozansky.EnvelopingHom.derivedInvariants_eq`: the derived invariants are that
  factorization.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory.EquivariantResolution
  FurtherNotions.ChevalleyEilenberg TensorProduct

namespace OblomkovRozansky.EnvelopingHom

variable {n ℓ : ℕ}

/-! ### The Chevalley–Eilenberg complex -/

variable (n ℓ) in
/-- The module `U(𝔫^ℓ) ⊗ Λ 𝔫^ℓ` of the Chevalley–Eilenberg complex. -/
abbrev CEComplex : Type :=
  Env n ℓ ⊗[ℂ] ExteriorAlgebra ℂ (nilradical n ℓ)

variable (n ℓ) in
/-- The differential of the Chevalley–Eilenberg complex. -/
def differential : Module.End (Env n ℓ) (CEComplex n ℓ) :=
  chainsEquiv.symm.toLinearMap ∘ₗ
    { toFun := boundary n ℓ, map_add' := map_add _, map_smul' := boundary_smul } ∘ₗ
      chainsEquiv.toLinearMap

/-- The formula of Chevalley and Eilenberg.  The factors of a product are counted from zero. -/
theorem differential_tmul (u : Env n ℓ) (L : List (nilradical n ℓ)) :
    differential n ℓ (u ⊗ₜ (L.map (ExteriorAlgebra.ι ℂ)).prod) =
      ∑ i : Fin L.length, (-1 : ℂ) ^ (i : ℕ) • (u * UniversalEnvelopingAlgebra.ι ℂ L[i]) ⊗ₜ
        ((L.eraseIdx i).map (ExteriorAlgebra.ι ℂ)).prod +
      ∑ i : Fin L.length, ∑ j : Fin L.length, if i < j then (-1 : ℂ) ^ (i + j : ℕ) • u ⊗ₜ
        (ExteriorAlgebra.ι ℂ ⁅L[i], L[j]⁆ *
          (((L.eraseIdx j).eraseIdx i).map (ExteriorAlgebra.ι ℂ)).prod) else 0 := by
  refine chainsEquiv.symm_apply_eq.2 ?_
  refine (Function.LeftInverse.injective reversal_reversal) ?_
  exact (ceChain_reversal _).symm.trans (ceChain_resolutionEquiv u L)

/-- The factor `(-1) ^ p` on `U(𝔫^ℓ) ⊗ Λ^p 𝔫^ℓ`. -/
def degree : Module.End (Env n ℓ) (CEComplex n ℓ) :=
  CliffordAlgebra.involute.toLinearMap.baseChange (Env n ℓ)

theorem degree_tmul (u : Env n ℓ) (L : List (nilradical n ℓ)) :
    degree (u ⊗ₜ (L.map (ExteriorAlgebra.ι ℂ)).prod) =
      (-1 : ℂ) ^ L.length • u ⊗ₜ (L.map (ExteriorAlgebra.ι ℂ)).prod := by
  refine (LinearMap.baseChange_tmul _ _ _).trans ?_
  rw [← TensorProduct.tmul_smul]
  exact congrArg (u ⊗ₜ ·) (CliffordAlgebra.involute_prod_map_ι L)

/-! ### The module of a factorization -/

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ} {graded : Bool}

section Sections

variable {F : S.Point → ℂ} (Q : MixedFactorization S F graded)

/-- The module of a factorization: the regular maps to its representation. -/
def Sections : Type :=
  regularMaps S.ring Q.carrier

instance : AddCommGroup (Sections Q) :=
  inferInstanceAs (AddCommGroup (regularMaps S.ring Q.carrier))

instance : Module ℂ (Sections Q) :=
  inferInstanceAs (Module ℂ (regularMaps S.ring Q.carrier))

/-- The root vectors act by the derivatives of the action of the group. -/
instance : Module (Env n ℓ) (Sections Q) :=
  Module.compHom (regularMaps S.ring Q.carrier)
    (liftRoots (sectionRoot Q) (isRootFamily_lieLinear Q.rational)).toRingHom

instance : IsScalarTower ℂ (Env n ℓ) (Sections Q) :=
  ⟨fun c u m => LinearMap.congr_fun
    (map_smul (liftRoots (sectionRoot Q) (isRootFamily_lieLinear Q.rational)) c u) m⟩

instance : Module S.invariantRing (Sections Q) where
  smul a m := ⟨fun z => a.1 z • m.1 z, smul_mem_regularMaps a.2.1 m.2⟩
  one_smul m := Subtype.ext (one_smul S.invariantRing m.1)
  mul_smul a b m := Subtype.ext (mul_smul a b m.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a m m' := Subtype.ext (smul_add a m.1 m'.1)
  add_smul a b m := Subtype.ext (add_smul a b m.1)
  zero_smul m := Subtype.ext (zero_smul S.invariantRing m.1)

variable {Q}

theorem envRoot_smul (a : Root n ℓ) (m : Sections Q) : envRoot a • m = sectionRoot Q a m :=
  LinearMap.congr_fun (liftRoots_envRoot (isRootFamily_lieLinear Q.rational) a) m

/-- A linear map that commutes with the root vectors is linear over `U(𝔫^ℓ)`. -/
theorem map_env_smul (L : Sections Q →ₗ[ℂ] Sections Q)
    (hL : ∀ (a : Root n ℓ) m, L (sectionRoot Q a m) = sectionRoot Q a (L m)) (u : Env n ℓ)
    (m : Sections Q) : L (u • m) = u • L m := by
  induction u using env_induction_left generalizing m with
  | one => rw [one_smul, one_smul]
  | add u v hu hv => rw [add_smul, add_smul, map_add, hu, hv]
  | smul c u hu => rw [smul_assoc, smul_assoc, map_smul, hu]
  | mul a u hu =>
    rw [mul_smul, mul_smul, ← hu]
    exact (congrArg L (envRoot_smul a _)).trans ((hL a _).trans (envRoot_smul a _).symm)

instance : SMulCommClass (Env n ℓ) S.invariantRing (Sections Q) where
  smul_comm u a m := by
    refine (map_env_smul ⟨⟨(a • ·), smul_add a⟩, fun c m => Subtype.ext (smul_comm a c m.1)⟩
      (fun r m => ?_) u m).symm
    have h := map_smul (FurtherNotions.DerivedInvariants.rootVector Q.rational r) a
      ⟨fun _ => m.1, fun _ => m.2⟩
    exact Subtype.ext (congrFun (congrArg Subtype.val h) ∅).symm

variable (Q)

/-- The sign of the parity on the module of a factorization. -/
def parity : Module.End (Env n ℓ) (Sections Q) where
  toFun := sectionParity Q
  map_add' := map_add _
  map_smul' := map_env_smul (sectionParity Q) (sectionParity_sectionRoot Q)

variable {Q}

/-- The differential `D` of a factorization without corrections. -/
def moduleDifferential (hQ : ∀ T, T ≠ ∅ → Q.diff T = 0) : Module.End (Env n ℓ) (Sections Q) where
  toFun := diffForm Q ∅ ()
  map_add' := map_add _
  map_smul' := map_env_smul (diffForm Q ∅ ()) (diffForm_sectionRoot hQ)

/-- The `U(𝔫^ℓ)`-linear maps from the Chevalley–Eilenberg complex to the module of a factorization
without corrections.  The value is the pair of the sign of their grading and the differential
`D + d_ce`, where `D` has the sign of the degree in the complex. -/
def homFactorization (hQ : ∀ T, T ≠ ∅ → Q.diff T = 0) :
    Module.End S.invariantRing (CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) ×
      Module.End S.invariantRing (CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) :=
  ({ toFun := fun φ => parity Q ∘ₗ φ ∘ₗ degree
     map_add' := fun _ _ => LinearMap.ext fun _ => map_add (parity Q) _ _
     map_smul' := fun a _ => LinearMap.ext fun _ => Subtype.ext (funext fun z =>
        map_smul Q.sign (a.1 z) _) },
    { toFun := fun φ => moduleDifferential hQ ∘ₗ φ ∘ₗ degree
      map_add' := fun _ _ => LinearMap.ext fun _ => map_add (moduleDifferential hQ) _ _
      map_smul' := fun a _ => LinearMap.ext fun _ => Subtype.ext (funext fun z =>
        map_smul (Q.diff ∅ z) (a.1 z) _) } +
      LinearMap.lcomp S.invariantRing (Sections Q) (differential n ℓ))

variable (Q)

/-- The cochain of a `U(𝔫^ℓ)`-linear map: its values on the products of root vectors in increasing
order. -/
def cochain : (CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) ≃ₗ[S.invariantRing]
    S.cochainModule Q.carrier :=
  ((Algebra.TensorProduct.basis (Env n ℓ) (rootBasis n ℓ).ExteriorAlgebra).constr
    S.invariantRing).symm.trans
    { toFun := fun m => ⟨fun T => (m T).1, fun T => (m T).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun m T => ⟨m.1 T, m.2 T⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {Q}

theorem cochain_apply (φ : CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) (T : Finset (Root n ℓ)) :
    (cochain Q φ).1 T = (φ (1 ⊗ₜ (rootBasis n ℓ).ExteriorAlgebra T)).1 :=
  congrArg (fun c => (φ c).1) (Algebra.TensorProduct.basis_apply _ T)

/-- The part `d_ce` of the differential, on cochains. -/
theorem cochain_comp_differential (φ : CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) :
    (cochain Q (φ ∘ₗ differential n ℓ)).1 = S.ce Q.rep (cochain Q φ).1 := by
  let ψ : Chains n ℓ →ₗ[Env n ℓ] Sections Q := φ ∘ₗ chainsEquiv.symm.toLinearMap
  let m : Finset (Root n ℓ) → Unit → regularMaps S.ring Q.carrier := fun T _ => ψ (monomial T)
  have hT : ∀ T : Finset (Root n ℓ),
      chainsEquiv (1 ⊗ₜ (rootBasis n ℓ).ExteriorAlgebra T) = monomial T := fun T => by
    rw [chainsEquiv_tmul, exteriorEnd_basis, one_smul]
  have hm : (cochain Q φ).1 = points m := funext fun T => by
    rw [cochain_apply, ← chainsEquiv.symm_apply_eq.2 (hT T).symm]
    rfl
  have h := ceForm_map (x := leftRoot) (x' := sectionRoot Q) (ψ.restrictScalars ℂ)
    (fun a v => (map_smul ψ (envRoot a) v).trans (envRoot_smul a (ψ v))) (universalForm n ℓ)
  rw [hm, ce_points Q.rational]
  funext T
  rw [cochain_apply]
  have hd : (φ ∘ₗ differential n ℓ) (1 ⊗ₜ (rootBasis n ℓ).ExteriorAlgebra T) =
      ψ (boundary n ℓ (monomial T)) := by rw [← hT]; rfl
  rw [hd, boundary_monomial]
  exact congrArg Subtype.val (congrFun (congrFun h T) ()).symm

theorem apply_degree (φ : CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) (T : Finset (Root n ℓ)) :
    (φ (degree (1 ⊗ₜ (rootBasis n ℓ).ExteriorAlgebra T))).1 =
      (-1 : ℂ) ^ T.card • (cochain Q φ).1 T := by
  have h : (rootBasis n ℓ).ExteriorAlgebra T =
      (((List.ofFn (T.orderEmbOfFin rfl)).map rootVector).map (ExteriorAlgebra.ι ℂ)).prod := by
    rw [ExteriorAlgebra.basis_apply_ofCard (rootBasis n ℓ) rfl, List.map_map, List.map_ofFn]
    refine (ExteriorAlgebra.ιMulti_apply _).trans ?_
    exact congrArg (fun f => (List.ofFn f).prod)
      (funext fun i => congrArg (ExteriorAlgebra.ι ℂ) (rootBasis_apply _))
  rw [cochain_apply, h, degree_tmul, List.length_map, List.length_ofFn, φ.map_smul_of_tower]
  rfl

end Sections

variable {F : S.invariantRing} (Q : MixedFactorization S F.1 graded)
  (hQ : ∀ T, T ≠ ∅ → Q.diff T = 0)

theorem derivedInvariants_fst (φ : CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) :
    (derivedInvariants Q).1 (cochain Q φ) = cochain Q ((homFactorization hQ).1 φ) := by
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  rw [cochain_apply]
  have h := congrFun (apply_degree φ T) z
  refine Eq.trans ?_ (congrArg Q.sign h).symm
  exact (map_smul Q.sign _ _).symm

theorem derivedInvariants_snd (φ : CEComplex n ℓ →ₗ[Env n ℓ] Sections Q) :
    (derivedInvariants Q).2 (cochain Q φ) = cochain Q ((homFactorization hQ).2 φ) := by
  have hd : Q.diff = Forms.single ∅ (Q.diff ∅) := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self]
    · rw [hQ T hT, Forms.single_apply_ne hT]
  have hodd : ∀ z w, Q.sign (Q.diff ∅ z w) = -Q.diff ∅ z (Q.sign w) := fun z w => by
    simpa using Q.isTorusHomogeneous.2.1 ∅ z w
  have h₁ : S.act Q.sign Q.sign Q.diff (cochain Q φ).1 =
      (cochain Q (moduleDifferential hQ ∘ₗ φ ∘ₗ degree)).1 := by
    rw [hd]
    refine (act_single_empty Q.sign_sign hodd _).trans (funext fun T => funext fun z => ?_)
    rw [cochain_apply]
    refine Eq.trans ?_ (congrArg (Q.diff ∅ z) (congrFun (apply_degree φ T) z)).symm
    exact (map_smul (Q.diff ∅ z) _ _).symm
  refine Subtype.ext ?_
  show S.ce Q.rep (cochain Q φ).1 + S.act Q.sign Q.sign Q.diff (cochain Q φ).1 = _
  rw [h₁, ← cochain_comp_differential, add_comm]
  exact congrArg Subtype.val (map_add (cochain Q) _ _).symm

/-- The derived invariants of a factorization without corrections are the `U(𝔫^ℓ)`-linear maps from
the Chevalley–Eilenberg complex to its module, with the differential `D + d_ce`. -/
theorem derivedInvariants_eq : derivedInvariants Q =
    ((cochain Q).conj (homFactorization hQ).1, (cochain Q).conj (homFactorization hQ).2) := by
  have h := (cochain Q).apply_symm_apply
  exact Prod.ext
    (LinearMap.ext fun m => (congrArg (derivedInvariants Q).1 (h m)).symm.trans
      (derivedInvariants_fst Q hQ _))
    (LinearMap.ext fun m => (congrArg (derivedInvariants Q).2 (h m)).symm.trans
      (derivedInvariants_snd Q hQ _))

end OblomkovRozansky.EnvelopingHom
