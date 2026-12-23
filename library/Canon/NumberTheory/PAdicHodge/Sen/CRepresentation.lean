import Canon.NumberTheory.PAdicHodge.Semilinear
import Mathlib.Algebra.DirectSum.Module

open CategoryTheory TensorProduct DirectSum

noncomputable section

universe u v

namespace SemilinearModuleCat

variable (C : Type u) (Γ : Type v) [Field C] [Group Γ] [MulSemiringAction Γ C]

/-- The trivial object `C_K` of `Rep_{C_K}(G_K)`: `C` with its own `Γ`-action (`μ(g) = 1`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 13, prose (unnumbered,
following Example 2.2.2).
Catalogue: nt-def-dual-of-a-c-k-representation. -/
def unit : SemilinearModuleCat C Γ where
  carrier := C
  act := DistribMulAction.toAddMonoidEnd Γ C
  act_smul g c x := smul_mul' g c x

/-- The dual `W^∨ = Hom_{C_K}(W, C_K)` of a `(C,Γ)`-module, with `(g·l)(w) = g(l(g⁻¹ w))`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 13, prose (unnumbered,
following Example 2.2.2).
Catalogue: nt-def-dual-of-a-c-k-representation. -/
def dual (W : SemilinearModuleCat C Γ) : SemilinearModuleCat C Γ := ihom W (unit C Γ)

/-- `W ∈ Rep_{C_K}(G_K)`: finite-dimensional, `Γ × W → W` continuous for the module topology.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.2.1.
Catalogue: nt-def-c-k-semilinear-representation. -/
def continuousFiniteDimensional [TopologicalSpace C] [TopologicalSpace Γ] :
    ObjectProperty (SemilinearModuleCat C Γ) := fun W =>
  FiniteDimensional C W ∧
    letI := moduleTopology C W
    Continuous fun x : Γ × W => W.act x.1 x.2

variable {C Γ} {p : ℕ} [Fact p.Prime] [Algebra ℚ_[p] C] [SMulCommClass Γ ℚ_[p] C]

/-- The twist `W(ψ)` by a character `ψ : Γ → ℤ_p^×`: `W` with `g` acting by `ψ(g) g`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, eq. (2.3.1), p. 15–16, prose.
Catalogue: nt-def-the-k-vector-space-w-q. -/
def twist (M : SemilinearModuleCat C Γ) (ψ : Γ →* ℤ_[p]ˣ) : SemilinearModuleCat C Γ where
  carrier := M
  act :=
    { toFun := fun g =>
        DistribMulAction.toAddMonoidEnd C M (algebraMap ℚ_[p] C ((ψ g : ℤ_[p]) : ℚ_[p])) * M.act g
      map_one' := AddMonoidHom.ext fun w => show
          algebraMap ℚ_[p] C ((ψ 1 : ℤ_[p]) : ℚ_[p]) • M.act 1 w = w by
        rw [map_one ψ, map_one M.act, Units.val_one, PadicInt.coe_one, map_one, one_smul]; rfl
      map_mul' := fun g h => AddMonoidHom.ext fun w => show
          algebraMap ℚ_[p] C ((ψ (g * h) : ℤ_[p]) : ℚ_[p]) • M.act (g * h) w =
            algebraMap ℚ_[p] C ((ψ g : ℤ_[p]) : ℚ_[p]) •
              M.act g (algebraMap ℚ_[p] C ((ψ h : ℤ_[p]) : ℚ_[p]) • M.act h w) by
        rw [M.act_smul, smul_algebraMap, smul_smul, map_mul ψ, Units.val_mul, PadicInt.coe_mul,
          map_mul, map_mul M.act]; rfl }
  act_smul g c w := show algebraMap ℚ_[p] C ((ψ g : ℤ_[p]) : ℚ_[p]) • M.act g (c • w) =
      (g • c) • algebraMap ℚ_[p] C ((ψ g : ℤ_[p]) : ℚ_[p]) • M.act g w by
    rw [M.act_smul, smul_smul, smul_smul, mul_comm]

variable (p)

/-- `W^Γ`, a module over `K = C^Γ`. For `W = W(q)` it is `W{q}`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, eq. (2.3.1), p. 15–16, prose.
Catalogue: nt-def-the-k-vector-space-w-q. -/
def invariants (W : SemilinearModuleCat C Γ) : Submodule (FixedPoints.subalgebra ℚ_[p] C Γ) W where
  carrier := {w | ∀ g, W.act g w = w}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c w hw g := by rw [Subalgebra.smul_def, W.act_smul, c.2 g, hw g]

/-- The base change `C_K ⊗_{ℚ_p} V` of a `ℚ_p`-representation, `g(c ⊗ v) = g(c) ⊗ g(v)`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Example 2.2.2.
Catalogue: nt-con-base-change-functor-v-c-k-v. -/
def baseChange {V : Type u} [AddCommGroup V] [Module ℚ_[p] V]
    (ρ : Representation ℚ_[p] Γ V) : SemilinearModuleCat C Γ where
  carrier := C ⊗[ℚ_[p]] V
  act :=
    { toFun := fun g => ((Representation.ofDistribMulAction ℚ_[p] Γ C).tprod ρ g).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun x => by simp only [map_one]; rfl
      map_mul' := fun g h => AddMonoidHom.ext fun x => by simp only [map_mul]; rfl }
  act_smul g c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul b v =>
      show (Representation.ofDistribMulAction ℚ_[p] Γ C).tprod _ g (c • b ⊗ₜ[ℚ_[p]] v) =
        (g • c) • (Representation.ofDistribMulAction ℚ_[p] Γ C).tprod _ g (b ⊗ₜ[ℚ_[p]] v)
      simp only [Representation.tprod_apply, smul_tmul', map_tmul,
        Representation.ofDistribMulAction_apply_apply, smul_eq_mul, smul_mul']
    | add x y hx hy => simp only [smul_add, map_add] at hx hy ⊢; rw [hx, hy]

/-- The base-change functor on morphisms: `1 ⊗ f : C_K ⊗_{ℚ_p} V → C_K ⊗_{ℚ_p} V'` for a
`Γ`-equivariant `ℚ_p`-linear `f` (objects: `baseChange`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Example 2.2.2.
Catalogue: nt-con-base-change-functor-v-c-k-v. -/
def baseChangeMap {V V' : Type u} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup V']
    [Module ℚ_[p] V'] {ρ : Representation ℚ_[p] Γ V} {σ : Representation ℚ_[p] Γ V'}
    (f : ρ.IntertwiningMap σ) : baseChange p (C := C) ρ ⟶ baseChange p σ :=
  ⟨f.toLinearMap.baseChange C, fun g x => by
    show f.toLinearMap.baseChange C ((Representation.ofDistribMulAction ℚ_[p] Γ C).tprod ρ g x) =
      (Representation.ofDistribMulAction ℚ_[p] Γ C).tprod σ g (f.toLinearMap.baseChange C x)
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v => simp only [Representation.tprod_apply, map_tmul, LinearMap.baseChange_tmul,
        Representation.IntertwiningMap.coe_toLinearMap,
        Representation.IntertwiningMap.isIntertwining]
    | add x y hx hy => simp only [map_add, hx, hy]⟩

/-- The direct sum `⊕_i M_i` of `(C,Γ)`-modules, `g` acting summandwise.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 16, prose (preceding
Lemma 2.3.1).
Catalogue: nt-con-the-map-w. -/
def directSum {ι : Type} (M : ι → SemilinearModuleCat C Γ) : SemilinearModuleCat C Γ where
  carrier := ⨁ i, M i
  act :=
    { toFun := fun g => DirectSum.map fun i => (M i).act g
      map_one' := AddMonoidHom.ext fun x => DirectSum.ext fun i => show (M i).act 1 (x i) = x i by
        rw [map_one]; rfl
      map_mul' := fun g h => AddMonoidHom.ext fun x => DirectSum.ext fun i => show
          (M i).act (g * h) (x i) = (M i).act g ((M i).act h (x i)) by
        rw [map_mul]; rfl }
  act_smul g c x := DirectSum.ext fun i => show
      (M i).act g (c • x i) = (g • c) • (M i).act g (x i) from (M i).act_smul g c (x i)

variable {R : Type*} [CommRing R] [Algebra R C] [SMulCommClass Γ R C] in
/-- The scalar extension `C ⊗_R V` of an `R`-module (`R ⊆ C^Γ`), `g(c ⊗ v) = g(c) ⊗ v`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 16, prose (preceding
Lemma 2.3.1).
Catalogue: nt-con-the-map-w. -/
def extendScalars (V : Type u) [AddCommGroup V] [Module R V] : SemilinearModuleCat C Γ where
  carrier := C ⊗[R] V
  act :=
    { toFun := fun g => (LinearMap.rTensor V (DistribSMul.toLinearMap R C g)).toAddMonoidHom
      map_one' := AddMonoidHom.ext fun x => by
        show LinearMap.rTensor V (DistribSMul.toLinearMap R C (1 : Γ)) x = x
        rw [show DistribSMul.toLinearMap R C (1 : Γ) = LinearMap.id from
          LinearMap.ext (one_smul Γ), LinearMap.rTensor_id, LinearMap.id_apply]
      map_mul' := fun g h => AddMonoidHom.ext fun x => by
        show LinearMap.rTensor V (DistribSMul.toLinearMap R C (g * h)) x =
          LinearMap.rTensor V (DistribSMul.toLinearMap R C g)
            (LinearMap.rTensor V (DistribSMul.toLinearMap R C h) x)
        rw [show DistribSMul.toLinearMap R C (g * h) =
          DistribSMul.toLinearMap R C g ∘ₗ DistribSMul.toLinearMap R C h from
          LinearMap.ext (mul_smul g h), LinearMap.rTensor_comp, LinearMap.comp_apply] }
  act_smul g c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul b v =>
      show LinearMap.rTensor V (DistribSMul.toLinearMap R C g) (c • b ⊗ₜ[R] v) =
        (g • c) • LinearMap.rTensor V (DistribSMul.toLinearMap R C g) (b ⊗ₜ[R] v)
      simp only [smul_tmul', LinearMap.rTensor_tmul, DistribSMul.toLinearMap_apply, smul_eq_mul,
        smul_mul']
    | add x y hx hy => simp only [smul_add, map_add] at hx hy ⊢; rw [hx, hy]

variable {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
  [MulSemiringAction Gal(Kbar/K) C] [SMulCommClass Gal(Kbar/K) ℚ_[p] C]
  (W : SemilinearModuleCat C Gal(Kbar/K))

/-- The Tate twist `W(q) = W ⊗ ℚ_p(q)`, `g` acting by `χ(g)^q g` (a basis of `ℤ_p(1)` fixed).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, eq. (2.3.1), p. 15–16, prose.
Catalogue: nt-def-the-k-vector-space-w-q. -/
def tateTwist (q : ℤ) : SemilinearModuleCat C Gal(Kbar/K) :=
  W.twist (cyclotomicCharacter.galHom p K Kbar ^ q)

/-- `W{q} = W(q)^{G_K}`, a `K`-subspace of `W(q)` (whose carrier is that of `W`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, eq. (2.3.1), p. 15–16, prose.
Catalogue: nt-def-the-k-vector-space-w-q. -/
def hodgeTatePiece (q : ℤ) : Submodule (FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)) W :=
  (W.tateTwist p q).invariants p

/-- `W[q] = {w ∈ W : g(w) = χ(g)^{-q} w for all g ∈ G_K}`, a `K`-subspace of `W`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Remark 2.3.2.
Catalogue: nt-def-the-k-subspace-w-q-of-w. -/
def hodgeTateEigenspace (q : ℤ) : Submodule (FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)) W where
  carrier := {w | ∀ g, W.act g w =
    algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (-q)) g : ℤ_[p]) : ℚ_[p]) • w}
  add_mem' ha hb g := by rw [map_add, ha g, hb g, smul_add]
  zero_mem' g := by rw [map_zero, smul_zero]
  smul_mem' c w hw g := by
    rw [Subalgebra.smul_def, W.act_smul, c.2 g, hw g, smul_smul, smul_smul, mul_comm]

/-- `ξ_W : ⊕_q C_K(-q) ⊗_K W{q} → W`, `c ⊗ w ↦ c w` on the `q`-th summand, as a `C_K`-linear map
(the underlying map of `hodgeTateComparisonHom`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 16, prose (preceding
Lemma 2.3.1).
Catalogue: nt-con-the-map-w. -/
def hodgeTateComparison :
    (⨁ q : ℤ, C ⊗[FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)] W.hodgeTatePiece p q) →ₗ[C] W :=
  DirectSum.toModule C ℤ W fun q => (W.hodgeTatePiece p q).subtype.liftBaseChange C

/-- The summand `C_K(-q) ⊗_K W{q}`, `g(c ⊗ w) = χ(g)^{-q} g(c) ⊗ w`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 16, prose (preceding
Lemma 2.3.1).
Catalogue: nt-con-the-map-w. -/
def hodgeTateSummand (q : ℤ) : SemilinearModuleCat C Gal(Kbar/K) :=
  (extendScalars (R := FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)) (W.hodgeTatePiece p q)).twist
    (cyclotomicCharacter.galHom p K Kbar ^ (-q))

/-- The domain `⊕_q C_K(-q) ⊗_K W{q}` of `ξ_W`, an object of `SemilinearModuleCat C G_K`.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 16, prose (preceding
Lemma 2.3.1).
Catalogue: nt-con-the-map-w. -/
def hodgeTateDomain : SemilinearModuleCat C Gal(Kbar/K) :=
  directSum fun q : ℤ => W.hodgeTateSummand p q

/-- `ξ_W : ⊕_q C_K(-q) ⊗_K W{q} → W` as a morphism of `(C_K, G_K)`-modules (hom: the map
`hodgeTateComparison`).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, p. 16, prose (preceding
Lemma 2.3.1).
Catalogue: nt-con-the-map-w. -/
def hodgeTateComparisonHom : W.hodgeTateDomain p ⟶ W :=
  ⟨W.hodgeTateComparison p, fun g x => by
    let D := ⨁ q : ℤ, C ⊗[FixedPoints.subalgebra ℚ_[p] C Gal(Kbar/K)] W.hodgeTatePiece p q
    let A : D →+ D := (W.hodgeTateDomain p).act g
    let a : ℤ → C := fun q =>
      algebraMap ℚ_[p] C (((cyclotomicCharacter.galHom p K Kbar ^ (-q)) g : ℤ_[p]) : ℚ_[p])
    have hA : ∀ q (c : C) (w : W.hodgeTatePiece p q),
        A (of _ q (c ⊗ₜ w)) = of _ q ((a q * g • c) ⊗ₜ w) := fun q c w => by
      rw [← smul_eq_mul, ← smul_tmul']
      exact DFinsupp.mapRange_single (hf := fun _ => map_zero _)
    have key : ∀ x : D,
        W.hodgeTateComparison p (A x) = W.act g (W.hodgeTateComparison p x) := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of q y =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul c w =>
          have hw : algebraMap ℚ_[p] C
              (((cyclotomicCharacter.galHom p K Kbar ^ q) g : ℤ_[p]) : ℚ_[p]) •
                W.act g (w : W) = w := w.2 g
          have hχ : a q * algebraMap ℚ_[p] C
                (((cyclotomicCharacter.galHom p K Kbar ^ q) g : ℤ_[p]) : ℚ_[p]) = 1 := by
            rw [← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← MonoidHom.mul_apply,
              ← zpow_add, neg_add_cancel, zpow_zero, MonoidHom.one_apply, Units.val_one,
              PadicInt.coe_one, map_one]
          rw [hA, ← DirectSum.lof_eq_of C, ← DirectSum.lof_eq_of C, hodgeTateComparison,
            DirectSum.toModule_lof, DirectSum.toModule_lof, LinearMap.liftBaseChange_tmul,
            LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, W.act_smul]
          conv_lhs => rw [← hw]
          rw [smul_smul, mul_right_comm, hχ, one_mul]
        | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    exact key x⟩

end SemilinearModuleCat

/-- `Rep_{C_K}(G_K)`: finite-dimensional continuous `(C,Γ)`-modules, `Γ`-equivariant linear maps.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.2.1.
Catalogue: nt-def-c-k-semilinear-representation. -/
abbrev ContinuousFDSemilinearModuleCat (C : Type u) (Γ : Type v) [Field C] [TopologicalSpace C]
    [IsTopologicalRing C] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [MulSemiringAction Γ C] [ContinuousSMul Γ C] : Type _ :=
  (SemilinearModuleCat.continuousFiniteDimensional C Γ).FullSubcategory

namespace GradedVectCat

variable (F : Type u) [Field F]

/-- `F⟨r⟩`: `F` concentrated in degree `r` (the subspace `F` in degree `r`, `0` elsewhere).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.1.
See more: Costello, TCFTs and Calabi–Yau categories, §2.7, unnumbered.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), §3.1.8.
Catalogue: nt-def-graded-vector-space. -/
def line (r : ℤ) : GradedVectCat F := fun q =>
  ModuleCat.of F ↥(if q = r then ⊤ else ⊥ : Submodule F F)

variable {F}

/-- The dual `D^∨`, `(D^∨)_q = (D_{-q})^∨` (`F`-linear duals).
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.1.
See more: Costello, TCFTs and Calabi–Yau categories, §2.7, unnumbered.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), §3.1.8.
Catalogue: nt-def-graded-vector-space. -/
def dual (D : GradedVectCat F) : GradedVectCat F := fun q =>
  ModuleCat.of F (Module.Dual F (D (-q)))

end GradedVectCat

/-- `Gr_{F,f}`: graded `F`-vector spaces `D = ⊕_q D_q` of finite total dimension.
See more: Brinon–Conrad, CMI Summer School notes on p-adic Hodge theory, Definition 2.4.1.
See more: Costello, TCFTs and Calabi–Yau categories, §2.7, unnumbered.
See more: Kock, Frobenius algebras and 2D topological quantum field theories (notes), §3.1.8.
Catalogue: nt-def-graded-vector-space. -/
abbrev FDGradedVectCat (F : Type u) [Field F] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun D : GradedVectCat F => FiniteDimensional F (⨁ q, D q)

end
