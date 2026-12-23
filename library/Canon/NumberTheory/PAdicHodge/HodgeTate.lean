import Canon.NumberTheory.PAdicHodge.Sen.CRepresentation
import Canon.NumberTheory.PAdicHodge.Admissible.PeriodRing
import Mathlib.Algebra.Polynomial.Laurent

open CategoryTheory TensorProduct DirectSum LaurentPolynomial

noncomputable section

universe u

variable (p : ℕ) [Fact p.Prime] {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  (C : Type u) [Field C] [Algebra ℚ_[p] C] [MulSemiringAction Gal(Kbar/K) C]
  [SMulCommClass Gal(Kbar/K) ℚ_[p] C]

local notation "χ" => cyclotomicCharacter.galHom p K Kbar
local notation "𝕂" => FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)

/-- The Hodge–Tate ring `B_HT = ⊕_q C_K(q) = C_K[t, t⁻¹]`, a type synonym of Mathlib's Laurent
polynomials carrying the `G_K`-action `g(t^i) = χ(g)^i t^i` (`p` records `χ`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
def HodgeTateRing (_p : ℕ) (C : Type u) [Field C] : Type u := C[T;T⁻¹]

namespace HodgeTateRing

/-- `B_HT` is a commutative ring (that of `C_K[t, t⁻¹]`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
instance instCommRing : CommRing (HodgeTateRing p C) := inferInstanceAs (CommRing C[T;T⁻¹])

/-- `B_HT` is an `S`-algebra through `C_K` (so a `C_K`-, `K`- and `ℚ_p`-algebra).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
instance instAlgebra {S : Type*} [CommSemiring S] [Algebra S C] : Algebra S (HodgeTateRing p C) :=
  inferInstanceAs (Algebra S C[T;T⁻¹])

/-- The scalar towers `S → C_K → B_HT`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
instance instIsScalarTower {S : Type*} [CommSemiring S] [Algebra S C] :
    IsScalarTower S C (HodgeTateRing p C) :=
  inferInstanceAs (IsScalarTower S C C[T;T⁻¹])

/-- `t^n ∈ B_HT` (`t` the fixed basis of `ℤ_p(1)`), a term of type `B_HT`, on which `G_K` acts by
`g(t^n) = χ(g)^n t^n` (Mathlib's `T n : C[T;T⁻¹]` carries the coefficientwise action instead).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
def t (n : ℤ) : HodgeTateRing p C := T n

/-- The ring identification `C_K[t, t⁻¹] ≃ B_HT` (the identity of Laurent polynomials), sending
Mathlib's `C[T;T⁻¹]` to the type `B_HT` carrying the `G_K`-action.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
def ofLaurentPolynomial : C[T;T⁻¹] ≃+* HodgeTateRing p C := RingEquiv.refl _

/-- `g ∈ G_K` on `B_HT`: the ring map `Σ c_i t^i ↦ Σ χ(g)^i g(c_i) t^i`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
def galAct (g : Gal(Kbar/K)) : C[T;T⁻¹] →+* C[T;T⁻¹] :=
  AddMonoidAlgebra.liftNCRingHom
    (AddMonoidAlgebra.singleZeroRingHom.comp (MulSemiringAction.toRingHom _ C g))
    { toFun := fun m => .single m.toAdd (algebraMap ℚ_[p] C ((χ g ^ m.toAdd : ℤ_[p]ˣ) : ℤ_[p]))
      map_one' := by
        simp only [toAdd_one, zpow_zero, Units.val_one, PadicInt.coe_one, map_one]
        rfl
      map_mul' := fun m n => by
        simp only [toAdd_mul, zpow_add, Units.val_mul, PadicInt.coe_mul, map_mul,
          AddMonoidAlgebra.single_mul_single] }
    fun _ _ => Commute.all _ _

omit [SMulCommClass Gal(Kbar/K) ℚ_[p] C] in
/-- `g(c t^m) = g(c) · χ(g)^m t^m`, the value of `galAct` on a monomial.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
@[simp] theorem galAct_single (g : Gal(Kbar/K)) (m : ℤ) (c : C) :
    galAct p C g (.single m c) =
      .single 0 (g • c) * .single m (algebraMap ℚ_[p] C ((χ g ^ m : ℤ_[p]ˣ) : ℤ_[p])) :=
  AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _

/-- The `G_K`-action on `B_HT`, by ring automorphisms, semilinear over `C_K`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
instance instMulSemiringAction : MulSemiringAction Gal(Kbar/K) (HodgeTateRing p C) where
  smul g := galAct p C g
  one_smul f := RingHom.congr_fun (g := RingHom.id _) (AddMonoidAlgebra.ringHom_ext
    (fun r => by simp only [galAct_single, one_smul, map_one, zpow_zero, Units.val_one,
      PadicInt.coe_one, AddMonoidAlgebra.single_mul_single, mul_one, add_zero]; rfl)
    (fun m => by simp only [galAct_single, one_smul, map_one, one_zpow, Units.val_one,
      PadicInt.coe_one, AddMonoidAlgebra.single_mul_single, one_mul, zero_add]; rfl)) f
  mul_smul g h f := RingHom.congr_fun (g := (galAct p C g).comp (galAct p C h))
    (AddMonoidAlgebra.ringHom_ext
      (fun r => by simp only [RingHom.comp_apply, galAct_single, map_mul, mul_smul, zpow_zero,
        Units.val_one, PadicInt.coe_one, map_one, AddMonoidAlgebra.single_mul_single, mul_one,
        add_zero])
      (fun m => by simp only [RingHom.comp_apply, galAct_single, map_mul, mul_zpow, Units.val_mul,
        PadicInt.coe_mul, smul_one, smul_algebraMap, AddMonoidAlgebra.single_mul_single, one_mul,
        add_zero, zero_add, mul_comm])) f
  smul_zero g := map_zero (galAct p C g)
  smul_add g := map_add (galAct p C g)
  smul_one g := map_one (galAct p C g)
  smul_mul g := map_mul (galAct p C g)

/-- `G_K` acts `ℚ_p`-linearly on `B_HT`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
instance instSMulCommClass : SMulCommClass Gal(Kbar/K) ℚ_[p] (HodgeTateRing p C) :=
  ⟨fun g a f => by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    congr 1
    show galAct p C g (.single 0 _) = .single 0 _
    simp only [galAct_single, smul_algebraMap, zpow_zero, Units.val_one, PadicInt.coe_one,
      map_one, AddMonoidAlgebra.single_mul_single, mul_one, add_zero]⟩

/-- `B_HT` as a period ring over `ℚ_p` for `G_K`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.7.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.1.
See more: Fontaine, Le corps des périodes p-adiques, 1.5.5.
Catalogue: nt-def-hodge-tate-ring. -/
def periodRing : PeriodRing ℚ_[p] Gal(Kbar/K) := PeriodRing.of (HodgeTateRing p C)

end HodgeTateRing

namespace SemilinearModuleCat

/-- `D_K(W) = ⊕_q W{q}`, `W{q} = (C_K(q) ⊗ W)^{G_K}` in degree `q`, a functor to `Gr_K`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.2.
Catalogue: nt-def-the-functor-d-k-rep-c-k-g-k-gr-k. -/
def hodgeTateFunctor : SemilinearModuleCat C Gal(Kbar/K) ⥤ GradedObject ℤ (ModuleCat.{u} 𝕂) where
  obj W q := ModuleCat.of 𝕂 (W.hodgeTatePiece p q)
  map {W W'} f q := ModuleCat.ofHom ((f.hom.restrictScalars 𝕂).restrict fun w hw g => show
      algebraMap ℚ_[p] C (((χ ^ q) g : ℤ_[p]) : ℚ_[p]) • W'.act g (f.hom w) = f.hom w by
    rw [← f.comm, ← map_smul]; exact congrArg f.hom (hw g))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `g(ι_i y) = ι_i(g y)` in a direct sum `⊕_i M_i` of `(C_K, G_K)`-modules.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
theorem directSum_act_of {ι : Type} [DecidableEq ι] (M : ι → SemilinearModuleCat C Gal(Kbar/K))
    (g : Gal(Kbar/K)) (i : ι) (y : M i) :
    (directSum M).act g (DirectSum.of (fun i => (M i).carrier) i y) =
      DirectSum.of (fun i => (M i).carrier) i ((M i).act g y) :=
  DirectSum.map_of (fun i => (M i).act g) i y

/-- `⊕_i f_i` commutes with `G_K` when every `f_i` does.
Definition obligation of `directSumMap` (its `G_K`-equivariance).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
private theorem directSumMap_comm {ι : Type} {M N : ι → SemilinearModuleCat C Gal(Kbar/K)}
    (f : ∀ i, M i ⟶ N i) (g : Gal(Kbar/K)) (x : ⨁ i, (M i).carrier) :
    DirectSum.lmap (fun i => (f i).hom) (DirectSum.map (fun i => (M i).act g) x) =
      DirectSum.map (fun i => (N i).act g) (DirectSum.lmap (fun i => (f i).hom) x) :=
  DirectSum.ext fun i => (DirectSum.lmap_apply _ _ i).trans
    ((congrArg (f i).hom (DirectSum.map_apply (fun i => (M i).act g) i x)).trans
      (((f i).comm g (x i)).trans
        ((congrArg ((N i).act g) (DirectSum.lmap_apply (fun i => (f i).hom) x i)).symm.trans
          (DirectSum.map_apply (fun i => (N i).act g) i _).symm)))

/-- `⊕_i f_i : ⊕_i M_i → ⊕_i N_i` for morphisms `f_i : M_i → N_i` of `(C_K, G_K)`-modules, typed
against the carriers of `directSum` (the morphism part of `V` is an instance of it).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
def directSumMap {ι : Type} {M N : ι → SemilinearModuleCat C Gal(Kbar/K)}
    (f : ∀ i, M i ⟶ N i) : directSum M ⟶ directSum N :=
  ⟨DirectSum.lmap fun i => (f i).hom, directSumMap_comm C f⟩

/-- The degree-`q` summand `C_K(-q) ⊗_K D_q` of `V(D)`, `g(c ⊗ d) = χ(g)^{-q} g(c) ⊗ d`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
def hodgeTateRealizationSummand (D : GradedObject ℤ (ModuleCat.{u} 𝕂)) (q : ℤ) :
    SemilinearModuleCat C Gal(Kbar/K) :=
  (extendScalars (R := 𝕂) (D q)).twist (χ ^ (-q))

/-- `g` on `C_K(-q) ⊗_K D_q` is `χ(g)^{-q} (g ⊗ 1)`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
theorem hodgeTateRealizationSummand_act (D : GradedObject ℤ (ModuleCat.{u} 𝕂)) (q : ℤ)
    (g : Gal(Kbar/K)) (x : C ⊗[𝕂] D q) :
    (hodgeTateRealizationSummand p C D q).act g x =
      algebraMap ℚ_[p] C (((χ ^ (-q)) g : ℤ_[p]) : ℚ_[p]) •
        LinearMap.rTensor (D q) (DistribSMul.toLinearMap 𝕂 C g) x :=
  rfl

/-- `1 ⊗ f_q : C_K(-q) ⊗_K D_q → C_K(-q) ⊗_K D'_q` commutes with `G_K`.
Definition obligation of `hodgeTateRealizationSummandMap` (its `G_K`-equivariance).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
private theorem hodgeTateRealizationSummandMap_comm {D D' : GradedObject ℤ (ModuleCat.{u} 𝕂)}
    (f : D ⟶ D') (q : ℤ) (g : Gal(Kbar/K)) (x : C ⊗[𝕂] D q) :
    (f q).hom.baseChange C ((hodgeTateRealizationSummand p C D q).act g x) =
      (hodgeTateRealizationSummand p C D' q).act g ((f q).hom.baseChange C x) := by
  rw [hodgeTateRealizationSummand_act, hodgeTateRealizationSummand_act, map_smul]
  congr 1
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c v => simp only [LinearMap.rTensor_tmul, LinearMap.baseChange_tmul]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- `1 ⊗ f_q : C_K(-q) ⊗_K D_q → C_K(-q) ⊗_K D'_q`, a morphism of `(C_K, G_K)`-modules.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
def hodgeTateRealizationSummandMap {D D' : GradedObject ℤ (ModuleCat.{u} 𝕂)} (f : D ⟶ D')
    (q : ℤ) : hodgeTateRealizationSummand p C D q ⟶ hodgeTateRealizationSummand p C D' q :=
  ⟨(f q).hom.baseChange C, hodgeTateRealizationSummandMap_comm p C f q⟩

/-- The object part of `V`: `V(D) = ⊕_q C_K(-q) ⊗_K D_q`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
def hodgeTateRealizationObj (D : GradedObject ℤ (ModuleCat.{u} 𝕂)) :
    SemilinearModuleCat C Gal(Kbar/K) :=
  directSum (hodgeTateRealizationSummand p C D)

/-- The morphism part of `V`: `V(f) = ⊕_q (1 ⊗ f_q)`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
def hodgeTateRealizationMap {D D' : GradedObject ℤ (ModuleCat.{u} 𝕂)} (f : D ⟶ D') :
    hodgeTateRealizationObj p C D ⟶ hodgeTateRealizationObj p C D' :=
  directSumMap C (hodgeTateRealizationSummandMap p C f)

/-- `⊕_i 1_{M_i} = 1`.
Definition obligation of `hodgeTateRealization` (its `map_id`, through
`hodgeTateRealizationMap_id`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
private theorem directSumMap_id {ι : Type} (M : ι → SemilinearModuleCat C Gal(Kbar/K)) :
    directSumMap C (fun i => 𝟙 (M i)) = 𝟙 (directSum M) :=
  Hom.ext DirectSum.lmap_id

/-- `⊕_i (f_i ≫ f'_i) = (⊕_i f_i) ≫ (⊕_i f'_i)`.
Definition obligation of `hodgeTateRealization` (its `map_comp`, through
`hodgeTateRealizationMap_comp`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
private theorem directSumMap_comp {ι : Type} {M N P : ι → SemilinearModuleCat C Gal(Kbar/K)}
    (f : ∀ i, M i ⟶ N i) (f' : ∀ i, N i ⟶ P i) :
    directSumMap C (fun i => f i ≫ f' i) = directSumMap C f ≫ directSumMap C f' :=
  Hom.ext (DirectSum.lmap_comp _ _)

/-- `V(1_D) = 1`.
Definition obligation of `hodgeTateRealization` (its `map_id`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
private theorem hodgeTateRealizationMap_id (D : GradedObject ℤ (ModuleCat.{u} 𝕂)) :
    hodgeTateRealizationMap p C (𝟙 D) = 𝟙 (hodgeTateRealizationObj p C D) :=
  (congrArg (directSumMap C) (funext fun _ => Hom.ext LinearMap.baseChange_id)).trans
    (directSumMap_id C _)

/-- `V(f ≫ f') = V(f) ≫ V(f')`.
Definition obligation of `hodgeTateRealization` (its `map_comp`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
private theorem hodgeTateRealizationMap_comp {D D' D'' : GradedObject ℤ (ModuleCat.{u} 𝕂)}
    (f : D ⟶ D') (f' : D' ⟶ D'') :
    hodgeTateRealizationMap p C (f ≫ f') =
      hodgeTateRealizationMap p C f ≫ hodgeTateRealizationMap p C f' :=
  (congrArg (directSumMap C) (funext fun _ => Hom.ext (LinearMap.baseChange_comp _ _))).trans
    (directSumMap_comp C _ _)

/-- `V(D) = gr^0(B_HT ⊗_K D) = ⊕_q C_K(-q) ⊗_K D_q`, a functor `Gr_K → (C_K, G_K)`-modules
(objects `hodgeTateRealizationObj`, morphisms `hodgeTateRealizationMap`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, unnumbered (prose).
Catalogue: nt-con-the-functor-v-gr-k-f-rep-c-k-g-k. -/
def hodgeTateRealization :
    GradedObject ℤ (ModuleCat.{u} 𝕂) ⥤ SemilinearModuleCat C Gal(Kbar/K) where
  obj := hodgeTateRealizationObj p C
  map := hodgeTateRealizationMap p C
  map_id := hodgeTateRealizationMap_id p C
  map_comp := hodgeTateRealizationMap_comp p C

/-- `γ_W : B_HT ⊗_K D(W) → B_HT ⊗_{C_K} W`, `b ⊗ w ↦ b t^q ⊗ w` for `w ∈ W{q}`, `B_HT`-linear.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 22, equation (2.4.5).
Catalogue: nt-con-hodge-tate-comparison-morphism. -/
def hodgeTateRingComparison (W : SemilinearModuleCat C Gal(Kbar/K)) :
    HodgeTateRing p C ⊗[𝕂] (⨁ q : ℤ, W.hodgeTatePiece p q) →ₗ[HodgeTateRing p C]
      HodgeTateRing p C ⊗[C] W :=
  LinearMap.liftBaseChange _ (DirectSum.toModule 𝕂 ℤ _ fun q =>
    ((TensorProduct.mk C (HodgeTateRing p C) W (T q)).restrictScalars 𝕂) ∘ₗ
      (W.hodgeTatePiece p q).subtype)

/-- `W ∈ Rep_{C_K}(G_K)` is Hodge–Tate: `ξ_W : ⊕_q C_K(-q) ⊗_K W{q} → W` is bijective.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.12.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered (prose before 3.8).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3, continued.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98, prose.
Catalogue: nt-def-hodge-tate-representation. -/
def IsHodgeTate (W : SemilinearModuleCat C Gal(Kbar/K)) : Prop :=
  Function.Bijective (W.hodgeTateComparison p)

end SemilinearModuleCat

namespace Representation

variable {V : Type u} [AddCommGroup V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V)

/-- A `p`-adic representation `V` is Hodge–Tate when `C_K ⊗_{ℚ_p} V` is.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.12.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered (prose before 3.8).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3, continued.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98, prose.
Catalogue: nt-def-hodge-tate-representation. -/
def IsHodgeTate : Prop := (SemilinearModuleCat.baseChange p (C := C) ρ).IsHodgeTate p

/-- `D_HT(V) = D_K(C_K ⊗_{ℚ_p} V)`, graded by `q ↦ (C_K(q) ⊗_{ℚ_p} V)^{G_K}`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.12.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered (prose before 3.8).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3, continued.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98, prose.
Catalogue: nt-def-hodge-tate-representation. -/
def hodgeTateModule : GradedObject ℤ (ModuleCat.{u} 𝕂) :=
  (SemilinearModuleCat.hodgeTateFunctor p C).obj (SemilinearModuleCat.baseChange p ρ)

end Representation

/-- `Rep_HT(G_K)`: the Hodge–Tate objects of `Rep_{ℚ_p}(G_K)` (a full subcategory).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.12.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered (prose before 3.8).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3, continued.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98, prose.
Catalogue: nt-def-hodge-tate-representation. -/
def FDRep.hodgeTate (C₀ : Type) [Field C₀] [Algebra ℚ_[p] C₀] [MulSemiringAction Gal(Kbar/K) C₀]
    [SMulCommClass Gal(Kbar/K) ℚ_[p] C₀] : ObjectProperty (FDRep ℚ_[p] Gal(Kbar/K)) :=
  fun V => Representation.IsHodgeTate p C₀ V.ρ

/-- The functor `D_HT : Rep_{ℚ_p}(G_K) → Gr_K`, `V ↦ D_K(C_K ⊗_{ℚ_p} V)` (the objects
`Representation.hodgeTateModule`), `f ↦ D_K(1 ⊗ f)`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.12.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3.
See more: Fontaine, Représentations p-adiques semi-stables, §3.7, unnumbered (prose before 3.8).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.3.4.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition 5.3, continued.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §5.2.5, p. 98, prose.
Catalogue: nt-def-hodge-tate-representation. -/
def FDRep.hodgeTateFunctor (C₀ : Type) [Field C₀] [Algebra ℚ_[p] C₀]
    [MulSemiringAction Gal(Kbar/K) C₀] [SMulCommClass Gal(Kbar/K) ℚ_[p] C₀] :
    FDRep ℚ_[p] Gal(Kbar/K) ⥤
      GradedObject ℤ (ModuleCat (FixedPoints.subalgebra ℚ_[p] C₀ Gal(Kbar/K))) where
  obj V := (SemilinearModuleCat.hodgeTateFunctor p C₀).obj (SemilinearModuleCat.baseChange p V.ρ)
  map {V W} f := (SemilinearModuleCat.hodgeTateFunctor p C₀).map
    (SemilinearModuleCat.baseChangeMap p
      (LinearMap.intertwiningMap_of_isIntertwiningMap V.ρ W.ρ f.hom.hom.hom
        fun g w => congrArg (fun h => h.hom.hom w) (f.comm g)))
  map_id _ := (congrArg (SemilinearModuleCat.hodgeTateFunctor p C₀).map
    (SemilinearModuleCat.Hom.ext LinearMap.baseChange_id)).trans
      ((SemilinearModuleCat.hodgeTateFunctor p C₀).map_id _)
  map_comp _ _ := (congrArg (SemilinearModuleCat.hodgeTateFunctor p C₀).map
    (SemilinearModuleCat.Hom.ext (LinearMap.baseChange_comp _ _))).trans
      ((SemilinearModuleCat.hodgeTateFunctor p C₀).map_comp _ _)

end
