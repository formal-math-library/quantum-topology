import Canon.NumberTheory.PAdicHodge.Sen.CRepresentation
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants
import Mathlib.CategoryTheory.GradedObject.Single

open CategoryTheory TensorProduct DirectSum Module

universe u v

namespace SemilinearModuleCat

section Rep

variable {C : Type u} {Γ : Type v} [Field C] [TopologicalSpace C] [IsTopologicalRing C] [Group Γ]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MulSemiringAction Γ C] [ContinuousSMul Γ C]

/-- Every object of `Rep_{C_K}(G_K)` is a `C`-representation in the sense of Fontaine–Ouyang
(`SemilinearRep`: finite type, module topology, semilinear, continuous), with the same action.
Catalogue: nt-def-c-k-semilinear-representation. -/
theorem exists_semilinearRep_of_continuousFD (W : ContinuousFDSemilinearModuleCat C Γ) :
    letI := moduleTopology C W.obj
    haveI : IsModuleTopology C W.obj := ⟨rfl⟩
    ∃ ρ : SemilinearRep Γ C W.obj, ∀ g w, ρ.act g w = W.obj.act g w :=
  letI := moduleTopology C W.obj
  haveI : IsModuleTopology C W.obj := ⟨rfl⟩
  ⟨⟨W.obj.act, W.property.1, W.obj.act_smul, W.property.2⟩, fun _ _ => rfl⟩

omit [IsTopologicalGroup Γ] in
/-- `C_K` with its own `G_K`-action is an object of `Rep_{C_K}(G_K)`, and its cocycle in
the basis `1` is `μ(g) = 1`.
Catalogue: nt-def-c-k-semilinear-representation. -/
theorem unit_mem_continuousFiniteDimensional :
    continuousFiniteDimensional C Γ (unit C Γ) ∧ ∀ g : Γ, (unit C Γ).act g (1 : C) = (1 : C) := by
  refine ⟨⟨(inferInstance : FiniteDimensional C C), ?_⟩, fun g => (smul_one g : g • (1 : C) = 1)⟩
  show letI := moduleTopology C C; Continuous fun x : Γ × C => x.1 • x.2
  rw [← eq_moduleTopology C C]
  exact continuous_smul

/-- `Rep_{C_K}(G_K) → Rep_A(G)` at `A = C` (`SemilinearRepCat`): same module, same action, the
module topology; a morphism goes to the same equivariant linear map.
Catalogue: nt-def-c-k-semilinear-representation. -/
noncomputable def continuousFDToSemilinearRepCat :
    ContinuousFDSemilinearModuleCat C Γ ⥤ SemilinearRepCat Γ C where
  obj W :=
    letI := moduleTopology C W.obj
    haveI : IsModuleTopology C W.obj := ⟨rfl⟩
    ⟨W.obj, ⟨W.obj.act, W.property.1, W.obj.act_smul, W.property.2⟩⟩
  map f := ⟨f.hom.hom, f.hom.comm⟩

/-- `Rep_A(G) → Rep_{C_K}(G_K)` at `A = C`: same module, same action; a morphism goes to the same
equivariant linear map.
Catalogue: nt-def-c-k-semilinear-representation. -/
noncomputable def semilinearRepCatToContinuousFD :
    SemilinearRepCat Γ C ⥤ ContinuousFDSemilinearModuleCat C Γ where
  obj X := ⟨⟨X, X.rep.act, X.rep.act_smul⟩, X.rep.finite, by
    have e : moduleTopology C X = X.isTopologicalSpace := (eq_moduleTopology C X).symm
    show @Continuous (Γ × X) X (@instTopologicalSpaceProd Γ X _ (moduleTopology C X))
      (moduleTopology C X) fun x => X.rep.act x.1 x.2
    rw [e]
    exact X.rep.continuous_act⟩
  map f := ObjectProperty.homMk ⟨f.hom, f.comm⟩

/-- `Rep_{C_K}(G_K) ≌ Rep_A(G)` at `A = C` (Brinon–Conrad Def. 15.2.3, `SemilinearRepCat`).
Catalogue: nt-def-c-k-semilinear-representation. -/
noncomputable def continuousFDEquivSemilinearRepCat :
    ContinuousFDSemilinearModuleCat C Γ ≌ SemilinearRepCat Γ C :=
  CategoryTheory.Equivalence.mk continuousFDToSemilinearRepCat semilinearRepCatToContinuousFD
    (NatIso.ofComponents fun W => ObjectProperty.isoMk _ (Iso.refl W.obj))
    (NatIso.ofComponents fun _ =>
      ⟨⟨LinearMap.id, fun _ _ => rfl⟩, ⟨LinearMap.id, fun _ _ => rfl⟩, rfl, rfl⟩)

/-- Agreement with Canon's `SemilinearRepCat Γ C` (`Rep_A(G)` at `A = C`): the equivalence
`continuousFDEquivSemilinearRepCat` keeps the action in both directions and sends a morphism to
the same `C`-linear `Γ`-equivariant map in both directions.
Catalogue: nt-def-c-k-semilinear-representation. -/
theorem continuousFDEquivSemilinearRepCat_agree :
    (∀ (W : ContinuousFDSemilinearModuleCat C Γ) (g : Γ) (w : W.obj),
      (continuousFDEquivSemilinearRepCat.functor.obj W).rep.act g w = W.obj.act g w) ∧
    (∀ (X : SemilinearRepCat Γ C) (g : Γ) (x : X),
      (continuousFDEquivSemilinearRepCat.inverse.obj X).obj.act g x = X.rep.act g x) ∧
    (∀ {W W' : ContinuousFDSemilinearModuleCat C Γ} (f : W ⟶ W'),
      (continuousFDEquivSemilinearRepCat.functor.map f).hom = f.hom.hom) ∧
    (∀ {X X' : SemilinearRepCat Γ C} (f : X ⟶ X'),
      (continuousFDEquivSemilinearRepCat.inverse.map f).hom.hom = f.hom) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

end Rep

section Dual

variable {C : Type u} {Γ : Type v} [Field C] [Group Γ] [MulSemiringAction Γ C]

/-- The evaluation `W ⊗ W^∨ → C_K` is `G_K`-equivariant: `(g·l)(g·w) = g(l(w))`.
Catalogue: nt-def-dual-of-a-c-k-representation. -/
theorem dual_act_apply_act (W : SemilinearModuleCat C Γ) (g : Γ) (l : W →ₗ[C] C) (w : W) :
    (show W →ₗ[C] C from (W.dual).act g l) (W.act g w) = g • l w := by
  have h : W.act g⁻¹ (W.act g w) = w := by
    show (W.act g⁻¹ * W.act g) w = w
    rw [← map_mul W.act, inv_mul_cancel, map_one]; rfl
  show g • l (W.act g⁻¹ (W.act g w)) = g • l w
  rw [h]

/-- The identity `C_K → C_K` is a `G_K`-invariant element of `(C_K)^∨` (the unit is self-dual).
Catalogue: nt-def-dual-of-a-c-k-representation. -/
theorem id_mem_invariants_dual_unit (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] C]
    [SMulCommClass Γ ℚ_[p] C] :
    (show (unit C Γ).dual from (LinearMap.id : C →ₗ[C] C)) ∈ (unit C Γ).dual.invariants p :=
  fun g => LinearMap.ext fun c => smul_inv_smul g (@id C c)

/-- `(C ⊗_{ℚ_p} V)^{G}` is Fontaine's `D_C(V) = (C ⊗_{ℚ_p} V)^G` (`Representation.periodModule`).
Catalogue: nt-con-base-change-functor-v-c-k-v. -/
theorem invariants_baseChange (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] C] [SMulCommClass Γ ℚ_[p] C]
    {V : Type u} [AddCommGroup V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Γ V) :
    (baseChange p (C := C) ρ).invariants p = Representation.periodModule C ρ :=
  Submodule.ext fun _ => Iff.rfl

/-- The base change of a finite-dimensional `ℚ_p`-representation is finite-dimensional over `C_K`.
Catalogue: nt-con-base-change-functor-v-c-k-v. -/
theorem finiteDimensional_baseChange (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] C]
    [SMulCommClass Γ ℚ_[p] C] {V : Type u} [AddCommGroup V] [Module ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] (ρ : Representation ℚ_[p] Γ V) :
    FiniteDimensional C (baseChange p (C := C) ρ) :=
  (inferInstance : Module.Finite C (C ⊗[ℚ_[p]] V))

/-- Functoriality of base change on identities: `1 ⊗ id_V = id_{C_K ⊗ V}`.
Catalogue: nt-con-base-change-functor-v-c-k-v. -/
theorem baseChangeMap_id (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] C] [SMulCommClass Γ ℚ_[p] C]
    {V : Type u} [AddCommGroup V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Γ V) :
    baseChangeMap p (C := C) (Representation.IntertwiningMap.id ρ) = 𝟙 (baseChange p ρ) :=
  Hom.ext LinearMap.baseChange_id

end Dual

section Galois

variable {p : ℕ} [Fact p.Prime] {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  {C : Type u} [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
  [SMulCommClass Gal(Kbar/K) ℚ_[p] C]

omit [MulSemiringAction Gal(Kbar/K) C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C] in
private theorem cycPow_mul (g : Gal(Kbar/K)) (a b : ℤ) :
    algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ a) g : ℤ_[p]) : ℚ_[p]) *
      algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ b) g : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (a + b)) g : ℤ_[p]) : ℚ_[p]) := by
  rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply, MonoidHom.zpow_apply, ← map_mul,
    ← PadicInt.coe_mul, ← Units.val_mul, ← zpow_add]

omit [MulSemiringAction Gal(Kbar/K) C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C] in
private theorem cycPow_zero (g : Gal(Kbar/K)) :
    algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (0 : ℤ)) g : ℤ_[p]) : ℚ_[p]) =
      1 := by
  rw [MonoidHom.zpow_apply, zpow_zero, Units.val_one, PadicInt.coe_one, map_one]

variable (p)

/-- Test (the case `q = -r`): for `W = C_K(r)`, `W{-r}` is one-dimensional over `K = C_K^{G_K}`.
Catalogue: nt-def-the-k-vector-space-w-q. -/
theorem finrank_hodgeTatePiece_tateTwist_unit (r : ℤ) :
    finrank (FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K))
      (((unit C Gal(Kbar/K)).tateTwist p r).hodgeTatePiece p (-r)) = 1 := by
  have key : ∀ c : C, c ∈ ((unit C Gal(Kbar/K)).tateTwist p r).hodgeTatePiece p (-r) ↔
      c ∈ FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K) := fun c => by
    show (∀ g : Gal(Kbar/K),
      algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (-r)) g : ℤ_[p]) : ℚ_[p]) •
        algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ r) g : ℤ_[p]) : ℚ_[p]) •
          g • c = c) ↔ ∀ g : Gal(Kbar/K), g • c = c
    refine forall_congr' fun g => ?_
    rw [smul_smul, cycPow_mul, neg_add_cancel, cycPow_zero, one_smul]
  let e : ((unit C Gal(Kbar/K)).tateTwist p r).hodgeTatePiece p (-r) ≃ₗ[
      FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)] FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K) :=
    { toFun := fun x => ⟨x.1, (key x.1).1 x.2⟩
      invFun := fun y => ⟨y.1, (key y.1).2 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, finrank_self]

/-- `W{0} = W^{G_K}`: the twist by `χ^0` is trivial.
Catalogue: nt-def-the-k-vector-space-w-q. -/
theorem hodgeTatePiece_zero (W : SemilinearModuleCat C Gal(Kbar/K)) :
    W.hodgeTatePiece p 0 = W.invariants p :=
  Submodule.ext fun w => by
    show (∀ g : Gal(Kbar/K), algebraMap ℚ_[p] C
      (((cyclotomicCharacter.galHom p K Kbar ^ (0 : ℤ)) g : ℤ_[p]) : ℚ_[p]) • W.act g w = w) ↔
        ∀ g : Gal(Kbar/K), W.act g w = w
    simp only [cycPow_zero, one_smul]

/-- `W{q}` and `W[q]` are the same subset of `W` (the basis-fixed form of `W[q] = ℚ_p(-q) ⊗ W{q}`):
`χ(g)^q g(w) = w` for all `g` iff `g(w) = χ(g)^{-q} w` for all `g`.
Catalogue: nt-def-the-k-subspace-w-q-of-w. -/
theorem coe_hodgeTatePiece_eq_hodgeTateEigenspace (W : SemilinearModuleCat C Gal(Kbar/K))
    (q : ℤ) : (W.hodgeTatePiece p q : Set W) = W.hodgeTateEigenspace p q := by
  ext w
  show (∀ g : Gal(Kbar/K),
      algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ q) g : ℤ_[p]) : ℚ_[p]) •
        W.act g w = w) ↔ ∀ g : Gal(Kbar/K), W.act g w =
      algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (-q)) g : ℤ_[p]) : ℚ_[p]) • w
  refine forall_congr' fun g => ?_
  constructor
  · intro h
    conv_rhs => rw [← h]
    rw [smul_smul, cycPow_mul, neg_add_cancel, cycPow_zero, one_smul]
  · intro h
    rw [h, smul_smul, cycPow_mul, add_neg_cancel, cycPow_zero, one_smul]

/-- `1 ∈ C_K(r)[-r]`, since `g(1) = 1 = χ(g)^{r} χ(g)^{-r}`.
Catalogue: nt-def-the-k-subspace-w-q-of-w. -/
theorem one_mem_hodgeTateEigenspace_tateTwist_unit (r : ℤ) :
    (1 : C) ∈ ((unit C Gal(Kbar/K)).tateTwist p r).hodgeTateEigenspace p (-r) := by
  intro g
  show algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ r) g : ℤ_[p]) : ℚ_[p]) •
      g • (1 : C) =
    algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (-(-r))) g : ℤ_[p]) : ℚ_[p]) •
      (1 : C)
  simp only [smul_one, smul_eq_mul, mul_one, neg_neg]

/-- `ξ_W` on the `q`-th summand is `c ⊗ w ↦ c w`, for every `q`.
Catalogue: nt-con-the-map-w. -/
theorem hodgeTateComparison_lof (W : SemilinearModuleCat C Gal(Kbar/K)) (q : ℤ) (c : C)
    (w : W.hodgeTatePiece p q) :
    W.hodgeTateComparison p (lof C ℤ (fun q => C ⊗[FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)]
      W.hodgeTatePiece p q) q (c ⊗ₜ w)) = c • (w : W) := by
  simp only [hodgeTateComparison, toModule_lof, LinearMap.liftBaseChange_tmul,
    Submodule.subtype_apply]

/-- `ξ_W` is a morphism from the `(C_K,G_K)`-module `⊕_q C_K(-q) ⊗_K W{q}` (`hodgeTateDomain`):
on the `q`-th summand `g(c ⊗ w) = χ(g)^{-q} g(c) ⊗ w`, and the bundled `ξ_W` sends it to `g(c w)`.
Catalogue: nt-con-the-map-w. -/
theorem hodgeTateComparisonHom_act_lof (W : SemilinearModuleCat C Gal(Kbar/K)) (q : ℤ)
    (g : Gal(Kbar/K)) (c : C) (w : W.hodgeTatePiece p q) :
    (W.hodgeTateDomain p).act g (lof C ℤ (fun q => (W.hodgeTateSummand p q).carrier) q
      (show (W.hodgeTateSummand p q).carrier from c ⊗ₜ w)) =
      lof C ℤ (fun q => (W.hodgeTateSummand p q).carrier) q
        (show (W.hodgeTateSummand p q).carrier from (algebraMap ℚ_[p] C
          (((cyclotomicCharacter.galHom p K Kbar ^ (-q)) g : ℤ_[p]) : ℚ_[p]) * g • c) ⊗ₜ w) ∧
    (W.hodgeTateComparisonHom p).hom ((W.hodgeTateDomain p).act g
      (lof C ℤ (fun q => (W.hodgeTateSummand p q).carrier) q
        (show (W.hodgeTateSummand p q).carrier from c ⊗ₜ w))) = W.act g (c • (w : W)) := by
  refine ⟨?_, ?_⟩
  · rw [← smul_eq_mul, ← smul_tmul']
    exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  · exact ((W.hodgeTateComparisonHom p).comm g _).trans
      (congrArg (W.act g) (hodgeTateComparison_lof p W q c w))

/-- Degenerate case `W = C_K`: the unit is Hodge–Tate of weight 0, so `ξ_{C_K}` is surjective
(`1 ∈ C_K{0}` and `c ⊗ 1 ↦ c` on the weight-0 summand).
Catalogue: nt-con-the-map-w. -/
theorem hodgeTateComparison_unit_surjective :
    Function.Surjective ((unit C Gal(Kbar/K)).hodgeTateComparison p) := by
  intro c
  have h1 : (show (unit C Gal(Kbar/K)).carrier from (1 : C)) ∈
      (unit C Gal(Kbar/K)).hodgeTatePiece p 0 := by
    intro g
    show algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (0 : ℤ)) g : ℤ_[p]) :
      ℚ_[p]) • (g • (1 : C)) = 1
    rw [cycPow_zero, one_smul, smul_one]
  refine ⟨lof C ℤ _ 0 ((show C from c) ⊗ₜ ⟨_, h1⟩), ?_⟩
  rw [hodgeTateComparison_lof]
  exact mul_one (show C from c)

end Galois

end SemilinearModuleCat

namespace GradedVectCat

variable {F : Type u} [Field F]

/-- `F⟨r⟩` is one-dimensional in degree `r` and zero in every other degree.
Catalogue: nt-def-graded-vector-space. -/
theorem finrank_line (r : ℤ) :
    finrank F (line F r r) = 1 ∧ ∀ q, q ≠ r → finrank F (line F r q) = 0 := by
  refine ⟨?_, fun q hq => ?_⟩
  · show finrank F ↥(if r = r then ⊤ else ⊥ : Submodule F F) = 1
    rw [if_pos rfl, finrank_top, finrank_self]
  · show finrank F ↥(if q = r then ⊤ else ⊥ : Submodule F F) = 0
    rw [if_neg hq, finrank_bot]

/-- `F⟨r⟩^∨` and `F⟨-r⟩` have the same dimension in every degree (`F⟨r⟩^∨ = F⟨-r⟩`).
Catalogue: nt-def-graded-vector-space. -/
theorem finrank_dual_line (r q : ℤ) :
    finrank F ((line F r).dual q) = finrank F (line F (-r) q) := by
  show finrank F (Module.Dual F ↥(if -q = r then ⊤ else ⊥ : Submodule F F)) =
    finrank F ↥(if q = -r then ⊤ else ⊥ : Submodule F F)
  rw [Subspace.dual_finrank_eq]
  by_cases h : q = -r
  · rw [if_pos h, if_pos (show -q = r by omega)]
  · rw [if_neg h, if_neg (show ¬-q = r by omega)]

/-- `F⟨r⟩` is an object of `Gr_{F,f}` (finite total dimension); `F` in every degree is not.
Catalogue: nt-def-graded-vector-space. -/
theorem line_mem_fdGradedVectCat_not_const (r : ℤ) :
    (∃ X : FDGradedVectCat F, X.obj = line F r) ∧
      ¬ ∃ X : FDGradedVectCat F, X.obj = (fun _ => ModuleCat.of F F : GradedVectCat F) := by
  refine ⟨⟨⟨line F r, ?_⟩, rfl⟩, ?_⟩
  · have hsub : ∀ q, q ≠ r → Subsingleton (line F r q) := fun q hq => by
      show Subsingleton ↥(if q = r then ⊤ else ⊥ : Submodule F F)
      rw [if_neg hq]
      infer_instance
    have : Module.Finite F (line F r r) :=
      show Module.Finite F ↥(if r = r then ⊤ else ⊥ : Submodule F F) from inferInstance
    refine Module.Finite.of_surjective (lof F ℤ (fun q => line F r q) r) fun x => ⟨x r, ?_⟩
    refine DirectSum.ext fun q => ?_
    by_cases hq : q = r
    · subst hq
      rw [lof_apply]
    · exact (hsub q hq).elim _ _
  · rintro ⟨X, hX⟩
    have h := X.property
    rw [hX] at h
    have : Module.Finite F (Π₀ _ : ℤ, F) := h
    have := Module.Finite.finite_basis (DFinsupp.basis fun _ : ℤ => Module.Basis.singleton Unit F)
    have : Finite ℤ := Finite.of_injective (fun i : ℤ => (⟨i, ()⟩ : Σ _ : ℤ, Unit))
      (fun a b h => congrArg Sigma.fst h)
    exact not_finite ℤ

/-- Agreement with Mathlib: `F⟨r⟩` (`GradedVectCat.line F r`) is Mathlib's
`GradedObject.single r` applied to `F`, the graded object that is `F` in degree `r` and initial
elsewhere (at `r = 0`, `GradedObject.single₀`, the unit of the graded monoidal structure).
See more: Brinon–Conrad, CMI notes, Definition 2.4.1 (`F⟨r⟩`, `F` concentrated in degree `r`).
Catalogue: nt-def-graded-vector-space. -/
noncomputable def lineIsoSingle (r : ℤ) :
    line F r ≅ (GradedObject.single r).obj (ModuleCat.of F F) :=
  GradedObject.isoMk _ _ fun q => by
    by_cases h : q = r
    · subst h
      exact (LinearEquiv.toModuleIso (LinearEquiv.ofEq _ _ (if_pos rfl) ≪≫ₗ Submodule.topEquiv))
        ≪≫ (GradedObject.singleObjApplyIso q (ModuleCat.of F F)).symm
    · refine Limits.IsInitial.uniqueUpToIso ?_ (GradedObject.isInitialSingleObjApply r _ q h)
      have : Subsingleton (line F r q) := by
        show Subsingleton ↥(if q = r then ⊤ else ⊥ : Submodule F F)
        rw [if_neg h]; infer_instance
      exact ModuleCat.isZero_of_subsingleton _ |>.isInitial

/-- Agreement with Mathlib: `F⟨r⟩ ≅ (GradedObject.single r).obj F` in `Gr_F` (`lineIsoSingle`).
See more: Brinon–Conrad, CMI notes, Definition 2.4.1 (`F⟨r⟩`, `F` concentrated in degree `r`).
Catalogue: nt-def-graded-vector-space. -/
theorem nonempty_line_iso_single (r : ℤ) :
    Nonempty (line F r ≅ (GradedObject.single r).obj (ModuleCat.of F F)) :=
  ⟨lineIsoSingle r⟩

end GradedVectCat
