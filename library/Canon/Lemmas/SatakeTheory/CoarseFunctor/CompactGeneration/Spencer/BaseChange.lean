import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DerivedTransfer
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Fibres.Logarithm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.FormsModel
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.InjectiveTest
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.PullbackForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.TensorInvariants

/-!
# Base change of the complexes that corepresent forms

Let `G` and `H` be Lie algebras over a field of characteristic zero, and let `X` be a complex over
a ring `D` that corepresents the forms on `G` with values in `E ⊗ K`, the tensor product over
functions that `H` kills.  Let `T` be a `(D', D)`-bimodule with an element `t` on which `G` acts in
the same way from both sides, and such that the maps from `T` to an injective module are its
invariants under `H`.  If the closed forms on `H` with values in injective modules are exact, the
tensor product of `T` and `X` corepresents the forms on `G × H`, up to a quasi-isomorphism.

The comparison is the pullback of forms, followed by the evaluation at `t`.

## Main results

* `SatakeTheory.CoarseFunctor.Spencer.exists_comparison`: the comparison.
* `SatakeTheory.CoarseFunctor.Spencer.exists_quasiIso_leftTensor`: it is a quasi-isomorphism.
-/

universe u

noncomputable section

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm BalancedTensorProduct
open MulOpposite (op)
open SatakeTheory.CoarseFunctor.Fibres
open SatakeTheory.CoarseFunctor.Point (FieldAction)
open scoped TensorProduct

attribute [local instance] SatakeTheory.CoarseFunctor.Fibres.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Spencer

section Comparison

variable {A S L L' D D' : Type u} [CommRing A] [CommRing S] [Algebra A S] [LieRing L] [Module A L]
  [LieRingModule L S] [LieRing L'] [Module A L'] [LieRingModule L' S] [Ring D] [Ring D']
  {ρ : ConstantAction A S L D} {ρ' : ConstantAction A S L' D'} {T : Type u} [AddCommGroup T]
  [Module D' T] [Module Dᵐᵒᵖ T] [SMulCommClass Dᵐᵒᵖ D' T] {t : T}
  (hS : ∀ s, ρ'.coeff s • t = op (ρ.coeff s) • t) {γ : L' →ₗ[A] L}
  (hL : ∀ x, ρ'.field x • t = op (ρ.field (γ x)) • t)

/-- Evaluation of the maps out of a bimodule at an element on which the functions act in the same
way from both sides. -/
def evaluate (K : ModuleCat.{u} D') :
    ρ.Representation ((homFunctor D' D T).obj K) →ₗ[S] ρ'.Representation K where
  toFun φ := ρ'.toRepresentation ((ρ.toRepresentation.symm φ : T →ₗ[D'] K) t)
  map_add' _ _ := rfl
  map_smul' s φ := congrArg ρ'.toRepresentation
    ((congrArg (ρ.toRepresentation.symm φ : T →ₗ[D'] K) (hS s).symm).trans (map_smul _ _ _))

include hL in
/-- It is equivariant if the vector fields act on the element in the same way too. -/
theorem evaluate_lie (K : ModuleCat.{u} D') (x : L')
    (φ : ρ.Representation ((homFunctor D' D T).obj K)) :
    evaluate hS K ⁅γ x, φ⁆ = ⁅x, evaluate hS K φ⁆ :=
  congrArg ρ'.toRepresentation
    ((congrArg (ρ.toRepresentation.symm φ : T →ₗ[D'] K) (hL x).symm).trans (map_smul _ _ _))

variable {E : Type u} [AddCommGroup E] [Module S E]

include hL in
/-- Evaluation on tensor products is equivariant. -/
theorem lTensor_evaluate_lie [LieRingModule L E] [IsEquivariantModule S L E] [LieRingModule L' E]
    [IsEquivariantModule S L' E] (hE : ∀ x (e : E), ⁅γ x, e⁆ = ⁅x, e⁆) (K : ModuleCat.{u} D')
    (x : L') (n : E ⊗[S] ρ.Representation ((homFunctor D' D T).obj K)) :
    (evaluate hS K).lTensor E ⁅γ x, n⁆ = ⁅x, (evaluate hS K).lTensor E n⁆ := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul e φ =>
    rw [lie_tmul, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      lie_tmul, hE, evaluate_lie hS hL]
  | add m n hm hn => simp only [lie_add, map_add, hm, hn]

variable [Module A E] [IsScalarTower A S E]

variable (γ E) in
/-- The pullback of forms with values in the maps out of a bimodule. -/
def inflation (K : ModuleCat.{u} D') (p : ℕ) :
    (L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj K)) →+
      (L' [⋀^Fin p]→ₗ[A] E ⊗[S] ρ'.Representation K) :=
  pullbackForm γ (((evaluate hS K).lTensor E).restrictScalars A) p

theorem map_inflation {K K' : ModuleCat.{u} D'} (f : K ⟶ K') {p : ℕ}
    (θ : L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj K)) :
    (((ρ'.map f.hom).lTensor E).restrictScalars A).compAlternatingMap (inflation hS γ E K p θ) =
      inflation hS γ E K' p ((((ρ.map ((homFunctor D' D T).map f).hom).lTensor E).restrictScalars
        A).compAlternatingMap θ) := by
  refine AlternatingMap.ext fun v => ?_
  change (ρ'.map f.hom).lTensor E ((evaluate hS K).lTensor E _) =
    (evaluate hS K').lTensor E ((ρ.map ((homFunctor D' D T).map f).hom).lTensor E _)
  rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  rfl

variable [LieRingModule L A] [LieRinehartRing A L] [IsFlatConnection A L S] [LieRingModule L' A]
  [LieRinehartRing A L'] [IsFlatConnection A L' S] [LieRingModule L E] [IsFlatConnection A L E]
  [IsEquivariantModule S L E] [LieRingModule L' E] [IsFlatConnection A L' E]
  [IsEquivariantModule S L' E] (hγ : ∀ x y, γ ⁅x, y⁆ = ⁅γ x, γ y⁆)
  (hE : ∀ x (e : E), ⁅γ x, e⁆ = ⁅x, e⁆)

include hL hγ hE in
/-- The pullback of forms commutes with the differentials. -/
theorem diff_inflation {K : ModuleCat.{u} D'} (p : ℕ)
    (θ : L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj K)) :
    diff p (inflation hS γ E K p θ) = inflation hS γ E K (p + 1) (diff p θ) :=
  diff_pullbackForm hγ (lTensor_evaluate_lie hS hL hE K) p θ

variable [SMulCommClass D' Dᵐᵒᵖ T] (X : FormsModel ρ E) (Z : FormsModel ρ' E)

include hL hγ hE in
/-- **Maps out of the tensor product of a complex that corepresents forms** are forms. -/
theorem exists_comparison :
    ∃ u : Z.complex ⟶ ((leftTensor D' D T).mapHomologicalComplex _).obj X.complex,
      ∀ (p : ℕ) (K : ModuleCat.{u} D') (f : (leftTensor D' D T).obj (X.complex.X p) ⟶ K),
        Z.forms p K (u.f p ≫ f) = inflation hS γ E K p
          (X.forms p _ ((leftTensorAdjunction D' D T).homEquiv _ _ f)) := by
  let adj := leftTensorAdjunction D' D T
  let u (p : ℕ) : Z.complex.X p ⟶ (leftTensor D' D T).obj (X.complex.X p) :=
    (Z.forms p _).symm (inflation hS γ E _ p (X.forms p _ (adj.unit.app (X.complex.X p))))
  have h (p : ℕ) (K : ModuleCat.{u} D') (f : (leftTensor D' D T).obj (X.complex.X p) ⟶ K) :
      Z.forms p K (u p ≫ f) = inflation hS γ E K p (X.forms p _ (adj.homEquiv _ _ f)) := by
    rw [Z.forms_comp, AddEquiv.apply_symm_apply, map_inflation, ← X.forms_comp,
      adj.homEquiv_unit]
  refine ⟨⟨u, ?_⟩, h⟩
  rintro _ p rfl
  refine (Z.forms (p + 1) _).injective ((h (p + 1) _ ((leftTensor D' D T).map
    (X.complex.d (p + 1) p))).trans (Eq.trans ?_ (Z.forms_d p (u p)).symm))
  rw [AddEquiv.apply_symm_apply, diff_inflation hS hL hγ hE, ← X.forms_d, adj.homEquiv_unit,
    adj.unit_naturality]

/-- The comparison is a quasi-isomorphism if the pullback of forms with values in injective modules
is bijective on cohomology. -/
theorem quasiIso_of_inflation
    {u : Z.complex ⟶ ((leftTensor D' D T).mapHomologicalComplex _).obj X.complex}
    (hu : ∀ (p : ℕ) (K : ModuleCat.{u} D') (f : (leftTensor D' D T).obj (X.complex.X p) ⟶ K),
      Z.forms p K (u.f p ≫ f) = inflation hS γ E K p
        (X.forms p _ ((leftTensorAdjunction D' D T).homEquiv _ _ f)))
    (hd : ∀ (I : ModuleCat.{u} D') [Injective I] (p : ℕ)
      (φ : L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj I)),
      diff p (inflation hS γ E I p φ) = 0 → diff p φ = 0)
    (h₀ : ∀ (I : ModuleCat.{u} D') [Injective I]
      (θ : L' [⋀^Fin 0]→ₗ[A] E ⊗[S] ρ'.Representation I), diff 0 θ = 0 →
      ∃! φ, inflation hS γ E I 0 φ = θ)
    (h₁ : ∀ (I : ModuleCat.{u} D') [Injective I] (p : ℕ)
      (θ : L' [⋀^Fin (p + 1)]→ₗ[A] E ⊗[S] ρ'.Representation I), diff (p + 1) θ = 0 →
      ∃ φ η, θ = inflation hS γ E I (p + 1) φ + diff p η)
    (h₂ : ∀ (I : ModuleCat.{u} D') [Injective I] (p : ℕ)
      (φ : L [⋀^Fin (p + 1)]→ₗ[A] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj I)) η,
      diff p η = inflation hS γ E I (p + 1) φ → ∃ φ', diff p φ' = φ) : QuasiIso u := by
  let adj := leftTensorAdjunction D' D T
  let Y := ((leftTensor D' D T).mapHomologicalComplex _).obj X.complex
  let e (p : ℕ) (I : ModuleCat.{u} D') :
      (Y.X p ⟶ I) ≃+ (L [⋀^Fin p]→ₗ[A] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj I)) :=
    AddEquiv.trans { adj.homEquiv _ _ with map_add' := fun _ _ => rfl } (X.forms p _)
  have he (p : ℕ) {I : ModuleCat.{u} D'} (g : Y.X p ⟶ I) :
      e (p + 1) I (Y.d (p + 1) p ≫ g) = diff p (e p I g) :=
    (congrArg (X.forms (p + 1) _) (adj.homEquiv_naturality_left _ _)).trans (X.forms_d p _)
  have hu (p : ℕ) {I : ModuleCat.{u} D'} (g : Y.X p ⟶ I) :
      Z.forms p I (u.f p ≫ g) = inflation hS γ E I p (e p I g) := hu p I g
  have hg (p : ℕ) {I : ModuleCat.{u} D'} [Injective I] {φ} {θ} (h : diff p θ = 0)
      (hφ : diff p (inflation hS γ E I p φ) = diff p θ) : Y.d (p + 1) p ≫ (e p I).symm φ = 0 := by
    refine (e (p + 1) I).injective ?_
    rw [he, AddEquiv.apply_symm_apply, map_zero, hd I p φ (hφ.trans h)]
  refine ⟨fun p => ?_⟩
  cases p with
  | zero =>
    refine quasiIsoAt_of_injective u 1 0 0 (by simp) (by simp) (fun I _ f hf => ?_)
      fun I _ g hg h hgh => ⟨0, ?_⟩
    · have hθ : diff 0 (Z.forms 0 I f) = 0 := by rw [← Z.forms_d, hf, map_zero]
      obtain ⟨φ, hφ, -⟩ := h₀ I _ hθ
      refine ⟨(e 0 I).symm φ, hg 0 hθ (by rw [hφ]), 0, (Z.forms 0 I).injective ?_⟩
      rw [Limits.comp_zero, add_zero, hu, AddEquiv.apply_symm_apply, hφ]
    · rw [Limits.comp_zero]
      refine (e 0 I).injective ((h₀ I 0 (map_zero _)).unique ?_ ?_)
      · rw [← hu, hgh, HomologicalComplex.shape _ _ _ (by simp), Limits.zero_comp, map_zero]
      · rw [map_zero, map_zero]
  | succ p =>
    refine quasiIsoAt_of_injective u (p + 2) (p + 1) p (by simp) (by simp) (fun I _ f hf => ?_)
      fun I _ g hg h hgh => ?_
    · have hθ : diff (p + 1) (Z.forms (p + 1) I f) = 0 := by rw [← Z.forms_d, hf, map_zero]
      obtain ⟨φ, η, hφ⟩ := h₁ I p _ hθ
      refine ⟨(e (p + 1) I).symm φ, hg (p + 1) hθ (by rw [hφ, map_add, diff_diff, add_zero]),
        (Z.forms p I).symm η, (Z.forms (p + 1) I).injective ?_⟩
      rw [map_add, hu, Z.forms_d, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hφ]
    · obtain ⟨φ, hφ⟩ := h₂ I p (e (p + 1) I g) (Z.forms p I h) (by rw [← hu, hgh, Z.forms_d])
      refine ⟨(e p I).symm φ, (e (p + 1) I).injective ?_⟩
      rw [he, AddEquiv.apply_symm_apply, hφ]

end Comparison

section Product

variable {k G H S D D' : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S] [LieRing G]
  [Module k G] [LieRingModule G k] [LieRinehartRing k G] [LieRingModule G S]
  [IsFlatConnection k G S] [LieRing H] [Module k H] [LieRingModule H k] [LieRinehartRing k H]
  [LieRingModule (G × H) k]
  [LieRinehartRing k (G × H)] [LieRingModule (G × H) S] [IsFlatConnection k (G × H) S] [Ring D]
  [Ring D'] {ρ : ConstantAction k S G D} {ρ' : ConstantAction k S (G × H) D'}
  {ρH : FieldAction k H D'} {T : Type u} [AddCommGroup T] [Module D' T] [Module Dᵐᵒᵖ T]
  [SMulCommClass Dᵐᵒᵖ D' T] {t : T} {E : Type u} [AddCommGroup E] [Module S E] [Module k E]
  [IsScalarTower k S E] [Module.Finite S E] [Module.Projective S E] [LieRingModule G E]
  [IsFlatConnection k G E] [IsEquivariantModule S G E] [LieRingModule (G × H) E]
  [IsFlatConnection k (G × H) E] [IsEquivariantModule S (G × H) E]
  (hk : ∀ (y : H) (a : k), ⁅y, a⁆ = 0) (hk' : ∀ (y : H) (a : k), ⁅((0, y) : G × H), a⁆ = 0)
  (hHS : ∀ (y : H) (s : S), ⁅((0, y) : G × H), s⁆ = 0)
  (hE : ∀ (x : G × H) (e : E), ⁅x.1, e⁆ = ⁅x, e⁆)
  (hcoeff : ∀ a : k, ρH.coeff a = ρ'.coeff (algebraMap k S a))
  (hfield : ∀ y, ρH.field y = ρ'.field (0, y)) (hS : ∀ s, ρ'.coeff s • t = op (ρ.coeff s) • t)
  (hL : ∀ x, ρ'.field x • t = op (ρ.field x.1) • t)

include hk hk' hHS hE hcoeff hfield hL

/-- **The pullback of forms from a factor** is injective, and bijective on cohomology, if the values
are the invariants of the other factor and the closed forms on it are exact. -/
theorem inflation_fst (I : ModuleCat.{u} D')
    (hex : ∀ (p : ℕ) (φ : H [⋀^Fin (p + 1)]→ₗ[k] ρH.Connection I),
      diff (p + 1) φ = 0 → ∃ η, diff p η = φ)
    (hev : ∀ i : I, (∀ y, ρH.field y • i = 0) → ∃! φ : T →ₗ[D'] I, φ t = i) :
    (∀ p, Function.Injective (inflation hS (LinearMap.fst k G H) E I p)) ∧
      (∀ θ : (G × H) [⋀^Fin 0]→ₗ[k] E ⊗[S] ρ'.Representation I, diff 0 θ = 0 →
        ∃ φ, inflation hS (LinearMap.fst k G H) E I 0 φ = θ) ∧
      (∀ p (θ : (G × H) [⋀^Fin (p + 1)]→ₗ[k] E ⊗[S] ρ'.Representation I), diff (p + 1) θ = 0 →
        ∃ φ η, θ = inflation hS (LinearMap.fst k G H) E I (p + 1) φ + diff p η) ∧
      ∀ p (φ : G [⋀^Fin (p + 1)]→ₗ[k] E ⊗[S] ρ.Representation ((homFunctor D' D T).obj I)) η,
        diff p η = inflation hS (LinearMap.fst k G H) E I (p + 1) φ → ∃ φ', diff p φ' = φ := by
  let j := ((evaluate hS I).lTensor E).restrictScalars k
  let : LieRingModule H (ρ'.Representation I) := restrictRightModule G H _
  let : LieRingModule H (E ⊗[S] ρ'.Representation I) := restrictRightModule G H _
  have hflat (N : Type u) [AddCommGroup N] [Module k N] [LieRingModule (G × H) N]
      [IsFlatConnection k (G × H) N] :
      letI := restrictRightModule G H N
      IsFlatConnection k H N :=
    letI := restrictRightModule G H N
    { smul_lie := fun a y n => by
        have h := IsFlatConnection.smul_lie a ((0, y) : G × H) n
        rwa [Prod.smul_mk, smul_zero] at h
      lie_smul := fun y a n => by
        have h := IsFlatConnection.lie_smul ((0, y) : G × H) a n
        rwa [hk', ← hk y a] at h }
  have := hflat (ρ'.Representation I)
  have := hflat (E ⊗[S] ρ'.Representation I)
  have hj : Function.Injective j := by
    refine Module.Flat.lTensor_preserves_injective_linearMap _
      ((injective_iff_map_eq_zero _).2 fun φ h => ?_)
    exact (hev 0 fun y => smul_zero _).unique h (LinearMap.zero_apply t)
  have hHN (y : H) (s : S) (n : ρ'.Representation I) : ⁅y, s • n⁆ = s • ⁅y, n⁆ := by
    change ⁅((0, y) : G × H), s • n⁆ = _
    rw [IsEquivariantModule.lie_smul, hHS, zero_smul, zero_add]
    rfl
  have hHE (y : H) (e : E) (n : ρ'.Representation I) : ⁅y, e ⊗ₜ[S] n⁆ = e ⊗ₜ ⁅y, n⁆ := by
    change ⁅((0, y) : G × H), e ⊗ₜ[S] n⁆ = _
    rw [lie_tmul, ← hE, zero_lie, TensorProduct.zero_tmul, zero_add]
    rfl
  have hjH (n : E ⊗[S] ρ'.Representation I) :
      n ∈ LinearMap.range j ↔ ∀ y : H, ⁅((0, y) : G × H), n⁆ = 0 := by
    refine mem_range_lTensor_iff hHN hHE (i := evaluate hS I) (fun n => ⟨?_, fun h => ?_⟩) n
    · rintro ⟨φ, rfl⟩ y
      refine (evaluate_lie hS (γ := LinearMap.fst k G H) hL I (0, y) φ).symm.trans ?_
      rw [LinearMap.fst_apply, zero_lie, map_zero]
    · obtain ⟨φ, hφ, -⟩ := hev (ρ'.toRepresentation.symm n) fun y => by
        rw [hfield]
        exact h y
      exact ⟨ρ.toRepresentation φ, hφ⟩
  have hH (p : ℕ) (φ : H [⋀^Fin (p + 1)]→ₗ[k] E ⊗[S] ρ'.Representation I)
      (hφ : diff (p + 1) φ = 0) : ∃ η, diff p η = φ := by
    refine exists_diff_eq_of_tensor hHN hHE (fun φ hφ => ?_) φ hφ
    let e : ρ'.Representation I ≃ₗ[k] ρH.Connection I :=
      { ρ'.toRepresentation.symm.trans ρH.toConnection with
        map_smul' := fun a n => congrArg (fun d : D' => ρH.toConnection
          (d • ρ'.toRepresentation.symm n)) (hcoeff a).symm }
    have he (y : H) (n : ρ'.Representation I) : e ⁅y, n⁆ = ⁅y, e n⁆ :=
      congrArg (fun d : D' => ρH.toConnection (d • ρ'.toRepresentation.symm n)) (hfield y).symm
    obtain ⟨η, hη⟩ := hex p (e.toLinearMap.compAlternatingMap φ) (by
      rw [Point.diff_compAlternatingMap (g := e.toLinearMap) he, hφ]
      exact AlternatingMap.ext fun _ => map_zero e)
    refine ⟨e.symm.toLinearMap.compAlternatingMap η, ?_⟩
    rw [Point.diff_compAlternatingMap (g := e.symm.toLinearMap) fun y n => ?_, hη]
    · exact AlternatingMap.ext fun _ => e.symm_apply_apply _
    · exact e.injective ((e.apply_symm_apply _).trans
        ((he y _).trans (congrArg (Bracket.bracket y) (e.apply_symm_apply n))).symm)
  refine ⟨fun p φ ψ h => AlternatingMap.ext fun v => hj ?_, fun θ hθ => ?_, fun p θ hθ => ?_,
    fun p φ η h => ?_⟩
  · exact DFunLike.congr_fun h fun i => (v i, 0)
  · obtain ⟨φ, hφ⟩ := exists_form_of_invariant hj hjH (θ := θ)
      (fun v => congrArg θ (Subsingleton.elim _ _)) fun y => by
        rw [← curryLeft_diff_zero, hθ, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]
    exact ⟨φ, AlternatingMap.ext fun v => (hφ v).symm⟩
  · obtain ⟨φ, η, h⟩ := exists_eq_fst_add_diff (fun _ _ => rfl) hk hH hj hjH θ fun y => by
      rw [hθ, AlternatingMap.curryLeft_zero, LinearMap.zero_apply]
    exact ⟨φ, η, AlternatingMap.ext h⟩
  · exact exists_diff_eq_of_fst (fun _ _ => rfl) hk hH hj
      (fun x m => lTensor_evaluate_lie hS (γ := LinearMap.fst k G H) hL hE I (x, 0) m) hjH φ η
      fun v => DFunLike.congr_fun h v

include hS in
/-- **The tensor product with a bimodule of a complex that corepresents forms** corepresents the
forms on a product. -/
theorem exists_quasiIso_leftTensor [SMulCommClass D' Dᵐᵒᵖ T]
    (hex : ∀ (I : ModuleCat.{u} D') [Injective I] (p : ℕ)
      (φ : H [⋀^Fin (p + 1)]→ₗ[k] ρH.Connection I), diff (p + 1) φ = 0 → ∃ η, diff p η = φ)
    (hev : ∀ (I : ModuleCat.{u} D') [Injective I] (i : I), (∀ y, ρH.field y • i = 0) →
      ∃! φ : T →ₗ[D'] I, φ t = i) (X : FormsModel ρ E) (Z : FormsModel ρ' E) :
    ∃ u : Z.complex ⟶ ((leftTensor D' D T).mapHomologicalComplex _).obj X.complex, QuasiIso u := by
  obtain ⟨u, hu⟩ := exists_comparison hS (γ := LinearMap.fst k G H) hL (fun _ _ => rfl) hE X Z
  have h (I : ModuleCat.{u} D') [Injective I] :=
    inflation_fst (E := E) hk hk' hHS hE hcoeff hfield hS hL I (hex I) (hev I)
  refine ⟨u, quasiIso_of_inflation hS X Z hu (fun I _ p φ hφ => (h I).1 (p + 1) ?_)
    (fun I _ θ hθ => ?_) (fun I _ => (h I).2.2.1) fun I _ => (h I).2.2.2⟩
  · rw [map_zero, ← hφ]
    exact (diff_inflation hS hL (fun _ _ => rfl) hE p φ).symm
  · obtain ⟨φ, hφ⟩ := (h I).2.1 θ hθ
    exact ⟨φ, hφ, fun ψ hψ => (h I).1 0 (hψ.trans hφ.symm)⟩

end Product

end SatakeTheory.CoarseFunctor.Spencer

end
