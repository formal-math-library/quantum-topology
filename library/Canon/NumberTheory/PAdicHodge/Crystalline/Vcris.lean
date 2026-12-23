import Canon.NumberTheory.PAdicHodge.Crystalline
import Canon.NumberTheory.GaloisCohomology.Selmer

open TensorProduct CategoryTheory
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

variable {Kbar : Type*} [NormedField Kbar] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {Bcris BdR K₀ K : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  [Field BdR] [Field K₀] [Field K] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K₀ Bcris]
  [Algebra K BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
  [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ K₀] [MulSemiringAction Γ K]
  {hΓ : ∀ (g : Γ) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D]

/-- `φ ⊗ φ_D` on `B_cris ⊗_{K₀} D`, `σ`-semilinear.
See more: Brinon–Conrad, *CMI notes*, p. 134, prose, unnumbered (defining Vcris after (9.1.5)).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.5.1.
Catalogue: nt-def-vcris-functor. -/
def PeriodData.bcrisTensorDFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) : Bcris ⊗[K₀] D →ₛₗ[P.sigma] Bcris ⊗[K₀] D :=
  TensorProduct.map
    ({ toFun := P.frobenius
       map_add' := map_add _
       map_smul' := fun a b ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, P.frobenius_algebraMap] } :
      Bcris →ₛₗ[P.sigma] Bcris) M.phi

/-- `Fil^i(K ⊗_{K₀} (B_cris ⊗ D))`: the preimage of `Fil^i(B_dR ⊗_K D_K)` under `B_cris ⊆ B_dR`.
See more: Brinon–Conrad, *CMI notes*, p. 134, prose, unnumbered (defining Vcris after (9.1.5)).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.5.1.
Catalogue: nt-def-vcris-functor. -/
def PeriodData.bcrisTensorDFil (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (i : ℤ) :
    Submodule K (K ⊗[K₀] (Bcris ⊗[K₀] D)) :=
  (FilteredPhiNModule.tensorFil P.fil M.fil i).comap
    ((AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm.toLinearMap ∘ₗ
      (TensorProduct.map (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap
        (LinearMap.id : D →ₗ[K₀] D)).liftBaseChange K)

/-- `V_cris(D) = Fil⁰(B_cris ⊗_{K₀} D)^{φ=1}` for `D ∈ MF^φ_K` (`N = 0`), a `ℚ_p`-subspace.
See more: Brinon–Conrad, *CMI notes*, p. 134, prose, unnumbered (defining Vcris after (9.1.5)).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.5.1.
Catalogue: nt-def-vcris-functor. -/
def PeriodData.vCrisSubmodule (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (_hN : M.monodromy = 0) :
    Submodule ℚ_[p] (Bcris ⊗[K₀] D) where
  carrier := {x | P.bcrisTensorDFrobenius p M x = x ∧ (1 : K) ⊗ₜ[K₀] x ∈ P.bcrisTensorDFil p M 0}
  add_mem' := fun ⟨h1, h3⟩ ⟨h1', h3'⟩ ↦ ⟨by rw [map_add, h1, h1'],
    by rw [tmul_add]; exact add_mem h3 h3'⟩
  zero_mem' := ⟨map_zero _, by rw [tmul_zero]; exact zero_mem _⟩
  smul_mem' c x := fun ⟨h1, h3⟩ ↦ by
    have hσ : P.sigma (algebraMap ℚ_[p] K₀ c) = algebraMap ℚ_[p] K₀ c := by
      obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
      have : Nontrivial Bcris := nontrivial_of_ne _ _ hg
      apply (algebraMap K₀ Bcris).injective
      rw [← P.frobenius_algebraMap, ← IsScalarTower.algebraMap_apply ℚ_[p] K₀ Bcris c,
        AlgHom.commutes]
    rw [← algebraMap_smul K₀ c x]
    exact ⟨by rw [map_smulₛₗ, h1, hσ], by rw [tmul_smul]; exact Submodule.smul_of_tower_mem _ _ h3⟩

/-- The `ℚ_p`-representation `g ↦ (g ⊗ 1)|_{V_cris(D)}` of `G`.
See more: Brinon–Conrad, *CMI notes*, p. 134, prose, unnumbered (defining Vcris after (9.1.5)).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.5.1.
Catalogue: nt-def-vcris-functor. -/
def PeriodData.vCrisRep (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0) :
    Representation ℚ_[p] G (P.vCrisSubmodule p M hN) where
  toFun g :=
    { toFun := fun x ↦ ⟨(P.act g).toLinearMap.rTensor D x, by
        obtain ⟨h1, h3⟩ := x.2
        let gK : BdR →ₗ[K] BdR :=
          { toFun := P.actDR g
            map_add' := map_add _
            map_smul' := fun a b ↦ by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, P.actDR_algebraMap,
                RingHom.id_apply] }
        refine ⟨?_, ?_⟩
        · have key : ∀ y, P.bcrisTensorDFrobenius p M ((P.act g).toLinearMap.rTensor D y) =
              (P.act g).toLinearMap.rTensor D (P.bcrisTensorDFrobenius p M y) := fun y ↦ by
            induction y using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b d => simp only [PeriodData.bcrisTensorDFrobenius, map_tmul,
                LinearMap.rTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk, AlgHom.toLinearMap_apply,
                P.frobenius_act]
            | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
          rw [key, h1]
        · have key : ∀ y, (AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm
              (TensorProduct.map (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap
                (LinearMap.id : D →ₗ[K₀] D) ((P.act g).toLinearMap.rTensor D y)) = gK.rTensor _
              ((AlgebraTensorModule.cancelBaseChange K₀ K K BdR D).symm
                (TensorProduct.map (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap
                  (LinearMap.id : D →ₗ[K₀] D) y)) := fun y ↦ by
            induction y using TensorProduct.induction_on with
            | zero => simp only [map_zero]
            | tmul b d =>
              simp only [LinearMap.rTensor_tmul, map_tmul, AlgHom.toLinearMap_apply,
                IsScalarTower.coe_toAlgHom', LinearMap.id_apply,
                AlgebraTensorModule.cancelBaseChange_symm_tmul, ← P.actDR_algebraMap_bcris]
              rfl
            | add y z hy hz => simp only [map_add, hy, hz]
          have hfil : ∀ j, FilteredPhiNModule.tensorFil P.fil M.fil j ≤
              (FilteredPhiNModule.tensorFil P.fil M.fil j).comap (gK.rTensor _) := fun j ↦
            iSup_le fun a ↦ Submodule.map₂_le.2 fun b hb d hd ↦
              Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ (P.actDR_mem_fil g a b hb) hd)
          simp only [PeriodData.bcrisTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
            LinearMap.liftBaseChange_tmul, one_smul, LinearEquiv.coe_coe] at h3 ⊢
          rw [key]
          exact hfil _ h3⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change (P.act g).toLinearMap.rTensor D (c • x.1) = c • (P.act g).toLinearMap.rTensor D x.1
        rw [← algebraMap_smul K₀ c x.1, map_smul, algebraMap_smul]) }
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change (P.act 1).toLinearMap.rTensor D x.1 = x.1
    rw [P.act_one, AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply])
  map_mul' g h := LinearMap.ext fun x ↦ Subtype.ext (by
    change (P.act (g * h)).toLinearMap.rTensor D x.1 =
      (P.act g).toLinearMap.rTensor D ((P.act h).toLinearMap.rTensor D x.1)
    rw [P.act_mul, AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply])

/-- `V_cris(f) = (1 ⊗ f)|_{V_cris(D₁)}` for a morphism `f : D₁ → D₂` of `MF^φ_K`, `ℚ_p`-linear.
See more: Brinon–Conrad, *CMI notes*, p. 134, prose, unnumbered (defining Vcris after (9.1.5)).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.5.1.
Catalogue: nt-def-vcris-functor. -/
def PeriodData.vCrisMap (P : PeriodData p K₀ K Kbar G Bcris BdR) {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
    {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁} {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂}
    (hN₁ : M₁.monodromy = 0) (hN₂ : M₂.monodromy = 0) (f : M₁.Hom M₂) :
    P.vCrisSubmodule p M₁ hN₁ →ₗ[ℚ_[p]] P.vCrisSubmodule p M₂ hN₂ where
  toFun x := ⟨f.toLinearMap.lTensor Bcris x, by
    obtain ⟨h1, h3⟩ := x.2
    refine ⟨?_, ?_⟩
    · have key : ∀ y, P.bcrisTensorDFrobenius p M₂ (f.toLinearMap.lTensor Bcris y) =
          f.toLinearMap.lTensor Bcris (P.bcrisTensorDFrobenius p M₁ y) := fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b d => simp only [PeriodData.bcrisTensorDFrobenius, map_tmul,
            LinearMap.lTensor_tmul, LinearMap.coe_mk, AddHom.coe_mk, f.map_phi]
        | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
      rw [key, h1]
    · have key : ∀ y, (AlgebraTensorModule.cancelBaseChange K₀ K K BdR D₂).symm
          (TensorProduct.map (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap
            (LinearMap.id : D₂ →ₗ[K₀] D₂) (f.toLinearMap.lTensor Bcris y)) =
          (f.toLinearMap.baseChange K).lTensor BdR
          ((AlgebraTensorModule.cancelBaseChange K₀ K K BdR D₁).symm
            (TensorProduct.map (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap
              (LinearMap.id : D₁ →ₗ[K₀] D₁) y)) := fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b d => simp only [LinearMap.lTensor_tmul, map_tmul, LinearMap.id_apply,
            AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul]
        | add y z hy hz => simp only [map_add, hy, hz]
      have hfil : ∀ j, FilteredPhiNModule.tensorFil P.fil M₁.fil j ≤
          (FilteredPhiNModule.tensorFil P.fil M₂.fil j).comap
            ((f.toLinearMap.baseChange K).lTensor BdR) := fun j ↦
        iSup_le fun a ↦ Submodule.map₂_le.2 fun b hb d hd ↦
          Submodule.mem_iSup_of_mem a (Submodule.apply_mem_map₂ _ hb (f.map_fil _ d hd))
      simp only [PeriodData.bcrisTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
        LinearMap.liftBaseChange_tmul, one_smul, LinearEquiv.coe_coe] at h3 ⊢
      rw [key]
      exact hfil _ h3⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (by
    change f.toLinearMap.lTensor Bcris (c • x.1) = c • f.toLinearMap.lTensor Bcris x.1
    rw [← algebraMap_smul K₀ c x.1, map_smul, algebraMap_smul])

/-- `V*_cris(D) = Hom_{Fil,φ}(D, B_cris)`: the `K₀`-linear `f : D → B_cris` with `f ∘ φ_D = φ ∘ f`
whose extension `D_K → K ⊗_{K₀} B_cris → B_dR` maps `Fil^i D_K` into `Fil^i B_dR`; a `ℚ_p`-space.
See more: Brinon–Conrad, *CMI notes*, statement of Proposition 9.1.11, p. 135.
Catalogue: nt-def-the-contravariant-functor-vcris. -/
def PeriodData.vCrisDual (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (_hN : M.monodromy = 0) :
    Submodule ℚ_[p] (D →ₗ[K₀] Bcris) where
  carrier := {f | (∀ d, f (M.phi d) = P.frobenius (f d)) ∧ ∀ i, ∀ x ∈ M.fil i,
    (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap.liftBaseChange K (f.baseChange K x) ∈ P.fil i}
  add_mem' := fun ⟨h1, h2⟩ ⟨h1', h2'⟩ ↦ ⟨fun d ↦ by simp only [LinearMap.add_apply, h1, h1',
    map_add], fun i x hx ↦ by
    rw [LinearMap.baseChange_add, LinearMap.add_apply, map_add]
    exact add_mem (h2 i x hx) (h2' i x hx)⟩
  zero_mem' := ⟨fun d ↦ by simp only [LinearMap.zero_apply, map_zero], fun i x _ ↦ by
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply, map_zero]; exact zero_mem _⟩
  smul_mem' c f := fun ⟨h1, h2⟩ ↦ ⟨fun d ↦ by simp only [LinearMap.smul_apply, h1, map_smul],
    fun i x hx ↦ by
      rw [← algebraMap_smul K₀ c f, LinearMap.baseChange_smul, LinearMap.smul_apply,
        LinearMap.map_smul_of_tower]
      exact Submodule.smul_of_tower_mem _ _ (h2 i x hx)⟩

/-- The `ℚ_p`-representation `(g f)(d) = g(f(d))` of `G` on `V*_cris(D)`.
See more: Brinon–Conrad, *CMI notes*, statement of Proposition 9.1.11, p. 135.
Catalogue: nt-def-the-contravariant-functor-vcris. -/
def PeriodData.vCrisDualRep (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0) :
    Representation ℚ_[p] G (P.vCrisDual p M hN) where
  toFun g :=
    { toFun := fun f ↦ ⟨(P.act g).toLinearMap ∘ₗ f.1, by
        obtain ⟨h1, h2⟩ := f.2
        let gK : BdR →ₗ[K] BdR :=
          { toFun := P.actDR g
            map_add' := map_add _
            map_smul' := fun a b ↦ by
              rw [Algebra.smul_def, Algebra.smul_def, map_mul, P.actDR_algebraMap,
                RingHom.id_apply] }
        have key : ∀ x : K ⊗[K₀] D,
            (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap.liftBaseChange K
              (((P.act g).toLinearMap ∘ₗ f.1).baseChange K x) =
            gK ((IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap.liftBaseChange K
              (f.1.baseChange K x)) := fun x ↦ by
          induction x using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | tmul k d =>
            simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
              LinearMap.comp_apply, AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom',
              map_smul]
            change _ = k • P.actDR g _
            rw [P.actDR_algebraMap_bcris]
          | add x y hx hy => simp only [map_add, hx, hy]
        exact ⟨fun d ↦ by
            simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h1, P.frobenius_act],
          fun i x hx ↦ by rw [key]; exact P.actDR_mem_fil g _ _ (h2 i x hx)⟩⟩
      map_add' := fun f f' ↦ Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun c f ↦ Subtype.ext (LinearMap.ext fun d ↦ by
        change P.act g (c • f.1 d) = c • P.act g (f.1 d)
        rw [← algebraMap_smul K₀ c (f.1 d), map_smul, algebraMap_smul]) }
  map_one' := LinearMap.ext fun f ↦ Subtype.ext (by
    change (P.act 1).toLinearMap ∘ₗ f.1 = f.1
    rw [P.act_one, AlgHom.toLinearMap_id, LinearMap.id_comp])
  map_mul' g h := LinearMap.ext fun f ↦ Subtype.ext (by
    change (P.act (g * h)).toLinearMap ∘ₗ f.1 =
      (P.act g).toLinearMap ∘ₗ ((P.act h).toLinearMap ∘ₗ f.1)
    rw [P.act_mul, AlgHom.comp_toLinearMap, LinearMap.comp_assoc])

/-- `V*_cris(f) : V*_cris(D₂) → V*_cris(D₁)`, `u ↦ u ∘ f`, for a morphism `f : D₁ → D₂` of `MF^φ_K`
(contravariant), `ℚ_p`-linear.
See more: Brinon–Conrad, *CMI notes*, statement of Proposition 9.1.11, p. 135.
Catalogue: nt-def-the-contravariant-functor-vcris. -/
def PeriodData.vCrisDualMap (P : PeriodData p K₀ K Kbar G Bcris BdR) {D₁ D₂ : Type*}
    [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
    {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁} {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂}
    (hN₁ : M₁.monodromy = 0) (hN₂ : M₂.monodromy = 0) (f : M₁.Hom M₂) :
    P.vCrisDual p M₂ hN₂ →ₗ[ℚ_[p]] P.vCrisDual p M₁ hN₁ where
  toFun u := ⟨u.1 ∘ₗ f.toLinearMap, by
    obtain ⟨h1, h2⟩ := u.2
    refine ⟨fun d ↦ by rw [LinearMap.comp_apply, f.map_phi, h1, LinearMap.comp_apply],
      fun i x hx ↦ ?_⟩
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact h2 i _ (f.map_fil i x hx)⟩
  map_add' u v := Subtype.ext (LinearMap.add_comp _ _ _)
  map_smul' c u := Subtype.ext (LinearMap.smul_comp _ _ _)

section Cohomology

variable {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]

/-- The extension `E_c` of `ℚ_p` by `W` of a `1`-cocycle `c`: `W × ℚ_p`,
`g(w, a) = (g w + a c(g), a)`, so `0 → W → E_c → ℚ_p → 0` and `g ẽ - ẽ = c(g)` for the lift
`ẽ = (0, 1)` of `1`.
See more: Brinon–Conrad, *CMI notes*, p. 122, unnumbered (`Ext¹ ≃ H¹`).
Catalogue: nt-not-crystalline-local-condition-in-galois-cohomology-h-1-cris. -/
def cocycleExtension (ρ : Representation ℚ_[p] G W) (c : G → W)
    (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) : Representation ℚ_[p] G (W × ℚ_[p]) where
  toFun g := ((ρ g).comp (LinearMap.fst ℚ_[p] W ℚ_[p]) + (LinearMap.toSpanSingleton ℚ_[p] W
    (c g)).comp (LinearMap.snd ℚ_[p] W ℚ_[p])).prod (LinearMap.snd ℚ_[p] W ℚ_[p])
  map_one' := by
    have h1 : c 1 = 0 := by
      have := hc 1 1
      rw [one_mul, map_one, Module.End.one_apply] at this
      exact left_eq_add.1 this
    exact LinearMap.ext fun x ↦ Prod.ext (by
      simp only [map_one, h1, LinearMap.toSpanSingleton_zero, LinearMap.zero_comp, add_zero,
        LinearMap.prod_apply, LinearMap.coe_comp, LinearMap.coe_fst, LinearMap.coe_snd,
        Function.prod_apply, Function.comp_apply, Module.End.one_apply, Prod.mk.eta]) rfl
  map_mul' g h := LinearMap.ext fun x ↦ Prod.ext (by
    simp only [map_mul, hc, LinearMap.prod_apply, LinearMap.coe_snd, Function.prod_apply,
      LinearMap.add_apply, LinearMap.coe_comp, LinearMap.coe_fst, Function.comp_apply,
      Module.End.mul_apply, LinearMap.toSpanSingleton_apply, smul_add, map_add, map_smul]
    abel) rfl

variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep ℚ_[p] G) [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousConstSMul ℚ_[p] A]
  (hA : Continuous fun x : G × A ↦ A.ρ x.1 x.2)

open ContinuousCohomology in
/-- The classes in `H¹_cont(G, W)` of a continuous cocycle `c` whose extension `E_c` is
`B`-admissible, for a `K₀`-algebra `B` with `G`-action `act`.
See more: Brinon–Conrad, *CMI notes*, p. 122, unnumbered (`H¹_cris`); p. 125, unnumbered (`H¹_st`).
Catalogue: nt-not-crystalline-local-condition-in-galois-cohomology-h-1-cris. -/
def admissibleClasses {B : Type*} [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B]
    [IsScalarTower ℚ_[p] K₀ B] (act : G → B →ₐ[K₀] B) : Set (inhomogeneousCohomology A hA 1) :=
  {x | ∃ z : (inhomogeneousCochains A hA).cycles 1, (inhomogeneousCochains A hA).homologyπ 1 z = x ∧
    IsAdmissible p act (cocycleExtension p A.ρ
      (fun g ↦ (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z)
        fun _ ↦ g) fun g h ↦ by
        have hz := congrArg (fun φ ↦ (show C(Fin 2 → G, A) from φ.hom z) ![g, h])
          ((inhomogeneousCochains A hA).iCycles_d 1 2)
        change (_root_.inhomogeneousCochains.d A 1).hom
          (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z) ![g, h] = 0
          at hz
        have e1 : (fun i : Fin 1 ↦ ![g, h] i.succ) = fun _ ↦ h :=
          funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
        have e2 : Fin.contractNth 0 (· * ·) ![g, h] = fun _ ↦ g * h :=
          funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
        have e3 : Fin.contractNth 1 (· * ·) ![g, h] = fun _ ↦ g :=
          funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
        rw [_root_.inhomogeneousCochains.d_hom_apply, Fin.sum_univ_two] at hz
        simp only [e1, e2, e3, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, zero_add, pow_one,
          Nat.reduceAdd, neg_one_sq, neg_smul, one_smul] at hz
        rw [eq_neg_of_add_eq_zero_left hz]
        abel)}

/-- `H¹_cris(G, W)`: the classes whose extension of `ℚ_p` by `W` is crystalline.
See more: Brinon–Conrad, *CMI notes*, p. 122, unnumbered.
Catalogue: nt-not-crystalline-local-condition-in-galois-cohomology-h-1-cris. -/
def PeriodData.crystallineClasses (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    Set (ContinuousCohomology.inhomogeneousCohomology A hA 1) :=
  admissibleClasses p A hA P.act

/-- `H¹_st(G, W)`: the classes whose extension of `ℚ_p` by `W` is semistable (`W = ℚ_p(1)`).
See more: Brinon–Conrad, *CMI notes*, p. 125, unnumbered.
Catalogue: nt-not-semistable-local-condition-in-galois-cohomology-h-1-st-g-qp. -/
def PeriodData.semistableClasses (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    Set (ContinuousCohomology.inhomogeneousCohomology A hA 1) :=
  admissibleClasses p A hA (P.bstAction p)

end Cohomology

end PAdicHodge
