import Canon.NumberTheory.PAdicHodge.CrystallinePeriodRing.Bcris
import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule.Category

open Polynomial TensorProduct CategoryTheory
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

section Functor

variable {G : Type} [Group G] {K₀ B : Type*} [Field K₀] [Algebra ℚ_[p] K₀] [CommRing B]
  [Algebra K₀ B] [Algebra ℚ_[p] B] [IsScalarTower ℚ_[p] K₀ B]

/-- The functor `D_B` from finite-dimensional `ℚ_p`-representations of `G` (`FDRep ℚ_[p] G`) to
`K₀`-vector spaces, sending `V` to `PeriodData.invariants p act V.ρ` and a morphism `f` to
`(1 ⊗ f)|_{D_B(V)}`, for a `K₀`-linear action of `G` on `B`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131, prose before Def. 6.29.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, p. 33, prose.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, §8, prose (before §8.1).
See more: Brinon–Conrad, *CMI notes*, pp. 144–145, prose (following Proposition 9.2.11).
See more: Brinon–Conrad, *CMI notes*, p. 116, prose (preview of §9.2).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131 (`D_st`), before 6.29.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered.
Catalogue: nt-con-dcris-functor. -/
def invariantsFunctor (act : G → B →ₐ[K₀] B) : FDRep ℚ_[p] G ⥤ ModuleCat K₀ where
  obj V := ModuleCat.of K₀ (PeriodData.invariants p act V.ρ)
  map {V W} f := ModuleCat.ofHom (invariantsMap p act f.hom.hom.hom fun g ↦
    LinearMap.ext fun w ↦ congrArg (fun h ↦ h.hom.hom w) (f.comm g))
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (by
    change AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) (LinearMap.id : V →ₗ[ℚ_[p]] V) x.1
      = x.1
    rw [AlgebraTensorModule.map_id, LinearMap.id_apply]))
  map_comp {U V W} f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (by
    change AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) (g.hom.hom.hom ∘ₗ f.hom.hom.hom) x.1
      = AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) g.hom.hom.hom
        (AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) f.hom.hom.hom x.1)
    generalize x.1 = y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b w => simp only [AlgebraTensorModule.map_tmul, LinearMap.id_apply, LinearMap.comp_apply]
    | add y z hy hz => simp only [map_add, hy, hz]))

end Functor

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {Bcris BdR K₀ K : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  [Field BdR] [Field K₀] [Field K] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K₀ Bcris]
  [Algebra K BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]

/-- The functor `D_cris : V ↦ (B_cris ⊗_{ℚ_p} V)^{G_K}` to `K₀`-vector spaces.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131, prose before Def. 6.29.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, p. 33, prose.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, §8, prose (before §8.1).
See more: Brinon–Conrad, *CMI notes*, pp. 144–145, prose (following Proposition 9.2.11).
See more: Brinon–Conrad, *CMI notes*, p. 116, prose (preview of §9.2).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131 (`D_st`), before 6.29.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered.
Catalogue: nt-con-dcris-functor. -/
def dcrisFunctor (P : PeriodData p K₀ K Kbar G Bcris BdR) : FDRep ℚ_[p] G ⥤ ModuleCat K₀ :=
  invariantsFunctor p P.act

variable {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- `α_cris(V) : B_cris ⊗_{K₀} D_cris(V) → B_cris ⊗_{ℚ_p} V`, `b ⊗ d ↦ b · d`, `B_cris`-linear.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131, prose before Def. 6.29.
See more: Bhatt–Morrow–Scholze, *Integral p-adic Hodge theory*, p. 33, prose.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, §8, prose (before §8.1).
See more: Brinon–Conrad, *CMI notes*, pp. 144–145, prose (following Proposition 9.2.11).
See more: Brinon–Conrad, *CMI notes*, p. 116, prose (preview of §9.2).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131 (`D_st`), before 6.29.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered.
Catalogue: nt-con-dcris-functor. -/
def alphaCris (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) :
    Bcris ⊗[K₀] PeriodData.invariants p P.act ρ →ₗ[Bcris] Bcris ⊗[ℚ_[p]] V :=
  (PeriodData.invariants p P.act ρ).subtype.liftBaseChange Bcris

/-- `φ ⊗ 1` on `D_cris(V) = (B_cris ⊗_{ℚ_p} V)^G`, `σ`-semilinear (`φ` commutes with `G` on
`B_cris`): the Frobenius of the filtered `φ`-module `D_cris(V)`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, p. 131, prose before Def. 6.29.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered.
Catalogue: nt-con-dcris-functor. -/
def dcrisFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p P.act ρ →ₛₗ[P.sigma] PeriodData.invariants p P.act ρ where
  toFun x := ⟨P.frobenius.toLinearMap.rTensor V x, by
    have hx := x.2
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
      LinearMap.id_coe, id_eq] at hx ⊢
    intro g
    have key : ∀ y, AlgebraTensorModule.map (P.act g).toLinearMap (ρ g)
        (P.frobenius.toLinearMap.rTensor V y) = P.frobenius.toLinearMap.rTensor V
          (AlgebraTensorModule.map (P.act g).toLinearMap (ρ g) y) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b w =>
        simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
          P.frobenius_act]
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    rw [key, hx g]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext <| by
    suffices h : ∀ y, P.frobenius.toLinearMap.rTensor V (a • y) =
        P.sigma a • P.frobenius.toLinearMap.rTensor V y from h x.1
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul b w =>
      rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul',
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, Algebra.smul_def, Algebra.smul_def,
        map_mul, P.frobenius_algebraMap]
    | add y z hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

variable [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ K₀] [MulSemiringAction Γ K]
  {hΓ : ∀ (g : Γ) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D]

/-- `φ ⊗ φ` on `B_st ⊗_{K₀} D`, `σ`-semilinear.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, pp. 139–140, lead-in to 6.52.
Catalogue: nt-con-the-filtered-n-module-bst-d-with-gk-action. -/
def PeriodData.bstTensorDFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) :
    Bst Bcris ⊗[K₀] D →ₛₗ[P.sigma] Bst Bcris ⊗[K₀] D :=
  TensorProduct.map
    ({ toFun := P.bstFrobenius p
       map_add' := map_add _
       map_smul' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
          Polynomial.algebraMap_apply]
        congr 1
        simp only [PeriodData.bstFrobenius, map_natCast, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_C,
          RingHom.coe_coe, P.frobenius_algebraMap, aeval_C, algebraMap_eq] } :
      Bst Bcris →ₛₗ[P.sigma] Bst Bcris) M.phi

variable (Bcris) in
/-- `N = N_v ⊗ 1 + 1 ⊗ N` on `B_st ⊗_{K₀} D`, `K₀`-linear.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, pp. 139–140, lead-in to 6.52.
Catalogue: nt-con-the-filtered-n-module-bst-d-with-gk-action. -/
def bstTensorDMonodromy (v : KbarValuation p Kbar) {σ : K₀ →+* K₀}
    (M : FilteredPhiNModule p σ Γ K hΓ D) :
    Bst Bcris ⊗[K₀] D →ₗ[K₀] Bst Bcris ⊗[K₀] D :=
  ((Bst.monodromy p v).restrictScalars K₀).rTensor D + M.monodromy.lTensor (Bst Bcris)

variable (D) in
/-- `g ∈ G` acting on `B_st ⊗_{K₀} D` by `g(b ⊗ d) = g(b) ⊗ d`, `K₀`-linear.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, pp. 139–140, lead-in to 6.52.
Catalogue: nt-con-the-filtered-n-module-bst-d-with-gk-action. -/
def PeriodData.bstTensorDAction (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) :
    Bst Bcris ⊗[K₀] D →ₗ[K₀] Bst Bcris ⊗[K₀] D :=
  (P.bstAction p g).toLinearMap.rTensor D

/-- `Fil^i(K ⊗_{K₀} (B_st ⊗ D))`: the preimage of `Fil^i(B_dR ⊗_K D_K) = Σ_a Fil^a B_dR ⊗ Fil^{i-a}`
under `ι_K ⊗ 1 : K ⊗_{K₀} (B_st ⊗_{K₀} D) → B_dR ⊗_{K₀} D = B_dR ⊗_K D_K`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, pp. 139–140, lead-in to 6.52.
Catalogue: nt-con-the-filtered-n-module-bst-d-with-gk-action. -/
def PeriodData.bstTensorDFil (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (ι : Bst Bcris →ₐ[Bcris] BdR) (i : ℤ) :
    Submodule K (K ⊗[K₀] (Bst Bcris ⊗[K₀] D)) :=
  (FilteredPhiNModule.tensorFil P.fil M.fil i).comap
    ((AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm.toLinearMap ∘ₗ
      (TensorProduct.map (ι.restrictScalars K₀).toLinearMap
        (LinearMap.id : D →ₗ[K₀] D)).liftBaseChange K)

/-- `V_st(D) = {x ∈ B_st ⊗_{K₀} D | φ x = x, N x = 0, 1 ⊗ x ∈ Fil⁰(K ⊗_{K₀} (B_st ⊗ D))}`, a
`ℚ_p`-subspace (`σ` fixes `ℚ_p`, as `φ` is `ℚ_p`-linear on `B_cris ≠ 0`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.52.
See more: Brinon–Conrad, *CMI notes*, pp. 145–146, eq. (9.2.3)–(9.2.4), prose.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.2, unnumbered.
Catalogue: nt-con-the-quasi-inverse-functor-vst-and-its-contravariant-variant. -/
def PeriodData.vStSubmodule (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR) : Submodule ℚ_[p] (Bst Bcris ⊗[K₀] D) where
  carrier := {x | P.bstTensorDFrobenius p M x = x ∧ bstTensorDMonodromy p Bcris v M x = 0 ∧
    (1 : K) ⊗ₜ[K₀] x ∈ P.bstTensorDFil p M ι 0}
  add_mem' := fun ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ ↦ ⟨by rw [map_add, h1, h1'],
    by rw [map_add, h2, h2', add_zero], by rw [tmul_add]; exact add_mem h3 h3'⟩
  zero_mem' := ⟨map_zero _, map_zero _, by rw [tmul_zero]; exact zero_mem _⟩
  smul_mem' c x := fun ⟨h1, h2, h3⟩ ↦ by
    have hσ : P.sigma (algebraMap ℚ_[p] K₀ c) = algebraMap ℚ_[p] K₀ c := by
      obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
      have : Nontrivial Bcris := nontrivial_of_ne _ _ hg
      apply (algebraMap K₀ Bcris).injective
      rw [← P.frobenius_algebraMap, ← IsScalarTower.algebraMap_apply ℚ_[p] K₀ Bcris c,
        AlgHom.commutes]
    rw [← algebraMap_smul K₀ c x]
    exact ⟨by rw [map_smulₛₗ, h1, hσ], by rw [map_smul, h2, smul_zero],
      by rw [tmul_smul]; exact Submodule.smul_of_tower_mem _ _ h3⟩

/-- The `ℚ_p`-representation of `G` on `V_st(D)`, `g ↦ (g ⊗ 1)|_{V_st(D)}` (`g ⊗ 1` is
`bstTensorDAction`), for a `B_cris`-embedding `ι` that is `G`-equivariant (`hι`; `ι_log` is): for
a general `ι`, `V_st(D)` is not `G`-stable.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.52.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.2, unnumbered.
Catalogue: nt-con-the-quasi-inverse-functor-vst-and-its-contravariant-variant. -/
def PeriodData.vStRep (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR)
    (hι : ∀ g f, ι (P.bstAction p g f) = P.actDR g (ι f)) :
    Representation ℚ_[p] G (P.vStSubmodule p M v ι) where
  toFun g :=
    { toFun := fun x ↦ ⟨(P.bstAction p g).toLinearMap.rTensor D x, by
        obtain ⟨h1, h2, h3⟩ := x.2
        have hc : ∀ b, P.bstFrobenius p (P.bstAction p g b) =
            P.bstAction p g (P.bstFrobenius p b) := fun b ↦ by
          have : (P.bstFrobenius p).comp ((P.bstAction p g).restrictScalars ℚ_[p]) =
              ((P.bstAction p g).restrictScalars ℚ_[p]).comp (P.bstFrobenius p) := by
            refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
            · simp only [PeriodData.bstFrobenius, map_natCast, PeriodData.bstAction,
                AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply,
                CAlgHom_apply, map_C, RingHom.coe_coe, aeval_C, algebraMap_eq, P.frobenius_act]
            · simp only [PeriodData.bstFrobenius, map_natCast, PeriodData.bstAction,
                AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply,
                map_X, aeval_X, Polynomial.map_add, map_C, RingHom.coe_coe, P.frobenius_cocycle,
                map_mul, map_add, aeval_C, algebraMap_eq, Polynomial.map_mul,
                Polynomial.map_natCast, mul_add]
          exact congrArg (fun F : Bst Bcris →ₐ[ℚ_[p]] Bst Bcris ↦ F b) this
        have hN : ∀ b, Bst.monodromy p v (P.bstAction p g b) =
            P.bstAction p g (Bst.monodromy p v b) := fun b ↦ by
          simp only [Bst.monodromy, PeriodData.bstAction, AlgHom.coe_comp,
            AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, ← comp_eq_aeval,
            LinearMap.smul_apply, smul_eq_C_mul, derivative_C, Polynomial.map_neg, neg_comp,
            derivative_comp, derivative_add, derivative_X, add_zero, one_mul, derivative_map,
            Polynomial.map_mul, map_C, mul_comp, C_comp, RingHom.coe_coe, map_neg,
            IsScalarTower.algebraMap_apply ℚ_[p] K₀ Bcris, AlgHom.commutes]
        let gK : BdR →ₗ[K] BdR :=
          { toFun := P.actDR g
            map_add' := map_add _
            map_smul' := fun a b ↦ by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, P.actDR_algebraMap,
                RingHom.id_apply] }
        refine ⟨?_, ?_, ?_⟩
        · have key : ∀ y, P.bstTensorDFrobenius p M ((P.bstAction p g).toLinearMap.rTensor D y) =
              (P.bstAction p g).toLinearMap.rTensor D (P.bstTensorDFrobenius p M y) := fun y ↦ by
            induction y using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b d =>
              simp only [PeriodData.bstTensorDFrobenius, map_tmul,
                LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply,
                hc]
            | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
          rw [key, h1]
        · have key : ∀ y,
              bstTensorDMonodromy p Bcris v M ((P.bstAction p g).toLinearMap.rTensor D y) =
                (P.bstAction p g).toLinearMap.rTensor D (bstTensorDMonodromy p Bcris v M y) :=
              fun y ↦ by
            induction y using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b d =>
              simp only [bstTensorDMonodromy, LinearMap.add_apply,
                LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.coe_restrictScalars,
                AlgHom.toLinearMap_apply, map_add, hN]
            | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
          rw [key, h2, map_zero]
        · have key : ∀ y, (AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm
              (TensorProduct.map (ι.restrictScalars K₀).toLinearMap (LinearMap.id : D →ₗ[K₀] D)
                ((P.bstAction p g).toLinearMap.rTensor D y)) = gK.rTensor _
              ((AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm
                (TensorProduct.map (ι.restrictScalars K₀).toLinearMap
                  (LinearMap.id : D →ₗ[K₀] D) y)) := fun y ↦ by
            induction y using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b d =>
              simp only [LinearMap.rTensor_tmul, map_tmul,
                AlgHom.toLinearMap_apply, AlgHom.coe_restrictScalars', LinearMap.id_apply,
                AlgebraTensorModule.cancelBaseChange_symm_tmul, hι]
              rfl
            | add y z hy hz => simp only [map_add, hy, hz]
          have hfil : ∀ j, FilteredPhiNModule.tensorFil P.fil M.fil j ≤
              (FilteredPhiNModule.tensorFil P.fil M.fil j).comap (gK.rTensor _) := fun j ↦
            iSup_le fun a ↦ Submodule.map₂_le.2 fun b hb d hd ↦
              Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ (P.actDR_mem_fil g a b hb) hd)
          simp only [PeriodData.bstTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
            LinearMap.liftBaseChange_tmul, one_smul, LinearEquiv.coe_coe] at h3 ⊢
          rw [key]
          exact hfil _ h3⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change (P.bstAction p g).toLinearMap.rTensor D (c • x.1) =
          c • (P.bstAction p g).toLinearMap.rTensor D x.1
        rw [← algebraMap_smul K₀ c x.1, map_smul, algebraMap_smul]) }
  map_one' := by
    have h1 : P.bstAction p 1 = AlgHom.id K₀ (Bst Bcris) := by
      have hc : P.cocycle 1 = 0 := by
        have := P.cocycle_mul 1 1
        rw [one_mul, P.act_one, AlgHom.id_apply] at this
        exact left_eq_add.1 this
      refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
      · simp only [PeriodData.bstAction, P.act_one, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, CAlgHom_apply,
          map_C, RingHom.coe_coe, AlgHom.coe_id, id_eq, aeval_C, algebraMap_eq]
      · simp only [PeriodData.bstAction, hc, map_zero, add_zero, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
          AlgHom.coe_id, id_eq]
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change (P.bstAction p 1).toLinearMap.rTensor D x.1 = x.1
    rw [h1, AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]
  map_mul' g h := by
    have key : P.bstAction p (g * h) = (P.bstAction p g).comp (P.bstAction p h) := by
      refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
      · simp only [PeriodData.bstAction, P.act_mul, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          coe_mapAlgHom, Function.comp_apply, CAlgHom_apply, map_C, RingHom.coe_coe, aeval_C,
          algebraMap_eq]
      · simp only [PeriodData.bstAction, P.cocycle_mul, map_add, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
          Polynomial.map_add, map_C, RingHom.coe_coe, aeval_C, algebraMap_eq, add_assoc]
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change (P.bstAction p (g * h)).toLinearMap.rTensor D x.1 =
      (P.bstAction p g).toLinearMap.rTensor D ((P.bstAction p h).toLinearMap.rTensor D x.1)
    rw [key, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply]

/-- `V_st(f) : V_st(D₁) → V_st(D₂)`, the restriction of `1 ⊗ f` for a morphism `f` of filtered
`(φ, N)`-modules (`f` commutes with `φ`, `N` and preserves the filtrations), `ℚ_p`-linear.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 6.52.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.2, unnumbered.
Catalogue: nt-con-the-quasi-inverse-functor-vst-and-its-contravariant-variant. -/
def PeriodData.vStMap (P : PeriodData p K₀ K Kbar G Bcris BdR) {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
    {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁} {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂}
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (f : M₁.Hom M₂) :
    P.vStSubmodule p M₁ v ι →ₗ[ℚ_[p]] P.vStSubmodule p M₂ v ι where
  toFun x := ⟨f.toLinearMap.lTensor (Bst Bcris) x, by
    obtain ⟨h1, h2, h3⟩ := x.2
    refine ⟨?_, ?_, ?_⟩
    · have key : ∀ y, P.bstTensorDFrobenius p M₂ (f.toLinearMap.lTensor (Bst Bcris) y) =
          f.toLinearMap.lTensor (Bst Bcris) (P.bstTensorDFrobenius p M₁ y) := fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b d =>
          simp only [PeriodData.bstTensorDFrobenius, map_tmul, LinearMap.lTensor_tmul,
            LinearMap.coe_mk, AddHom.coe_mk, f.map_phi]
        | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      rw [key, h1]
    · have key : ∀ y, bstTensorDMonodromy p Bcris v M₂ (f.toLinearMap.lTensor (Bst Bcris) y) =
          f.toLinearMap.lTensor (Bst Bcris) (bstTensorDMonodromy p Bcris v M₁ y) := fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b d =>
          simp only [bstTensorDMonodromy, LinearMap.add_apply, LinearMap.rTensor_tmul,
            LinearMap.lTensor_tmul, map_add, f.map_monodromy]
        | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      rw [key, h2, map_zero]
    · have key : ∀ y, (AlgebraTensorModule.cancelBaseChange K₀ K K BdR D₂).symm
          (TensorProduct.map (ι.restrictScalars K₀).toLinearMap (LinearMap.id : D₂ →ₗ[K₀] D₂)
            (f.toLinearMap.lTensor (Bst Bcris) y)) =
          (f.toLinearMap.baseChange K).lTensor BdR
          ((AlgebraTensorModule.cancelBaseChange K₀ K K BdR D₁).symm
            (TensorProduct.map (ι.restrictScalars K₀).toLinearMap
              (LinearMap.id : D₁ →ₗ[K₀] D₁) y)) := fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b d =>
          simp only [LinearMap.lTensor_tmul, map_tmul, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars', LinearMap.id_apply,
            AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul]
        | add y z hy hz => simp only [map_add, hy, hz]
      have hfil : ∀ j, FilteredPhiNModule.tensorFil P.fil M₁.fil j ≤
          (FilteredPhiNModule.tensorFil P.fil M₂.fil j).comap
            ((f.toLinearMap.baseChange K).lTensor BdR) := fun j ↦
        iSup_le fun a ↦ Submodule.map₂_le.2 fun b hb d hd ↦
          Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ hb (f.map_fil _ d hd))
      simp only [PeriodData.bstTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
        LinearMap.liftBaseChange_tmul, one_smul, LinearEquiv.coe_coe] at h3 ⊢
      rw [key]
      exact hfil _ h3⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (by
    change f.toLinearMap.lTensor (Bst Bcris) (c • x.1) = c • f.toLinearMap.lTensor (Bst Bcris) x.1
    rw [← algebraMap_smul K₀ c x.1, map_smul, algebraMap_smul])

end PAdicHodge
