import Canon.NumberTheory.PAdicHodge.Crystalline.Vcris
import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing.Sanity

open TensorProduct CategoryTheory PAdicHodge ContinuousCohomology

noncomputable section

namespace VcrisSanity

variable (p : ℕ) [Fact p.Prime]

variable {Kbar : Type*} [NormedField Kbar] {G : Type} [Group G]
  [MulSemiringAction G Kbar] {Bcris BdR K₀ K : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]
  [Field BdR] [Field K₀] [Field K] [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K₀ Bcris]
  [Algebra K BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
  [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ K₀] [MulSemiringAction Γ K]
  {hΓ : ∀ (g : Γ) (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D] (P : PeriodData p K₀ K Kbar G Bcris BdR)

omit [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR] in
include P in
/-- Period data force `p ≠ 1` in `B_cris` (`B_cris ≠ 0`, `κ` not a coboundary). -/
theorem algebraMap_p_ne (h : algebraMap K₀ Bcris (algebraMap ℚ_[p] K₀ p) = 1) : False := by
  obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
  have : Nontrivial Bcris := nontrivial_of_ne _ _ hg
  rw [← IsScalarTower.algebraMap_apply, ← map_one (algebraMap ℚ_[p] Bcris)] at h
  exact (Fact.out : p.Prime).ne_one (Nat.cast_eq_one.1 ((algebraMap ℚ_[p] Bcris).injective h))

/-- `p ≠ 0` in `K₀`. -/
theorem p_ne_zero : algebraMap ℚ_[p] K₀ p ≠ 0 :=
  (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- Degenerate: `1 ⊗ 1 ∈ V_cris(K₀)` for the unit object (`ℚ_p ⊆ V_cris(K₀)`). -/
theorem one_tmul_one_mem_vCrisSubmodule_unit [Subsingleton Γ] [RingHomSurjective P.sigma] :
    (1 : Bcris) ⊗ₜ[K₀] (1 : K₀) ∈
      P.vCrisSubmodule p (FilteredPhiNModule.unit p P.sigma Γ K hΓ) rfl := by
  refine ⟨?_, ?_⟩
  · simp only [PeriodData.bcrisTensorDFrobenius, FilteredPhiNModule.unit,
      FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial, map_tmul, LinearMap.coe_mk,
      AddHom.coe_mk, map_one, one_mul]
  · rw [PeriodData.bcrisTensorDFil, Submodule.mem_comap, LinearMap.comp_apply,
      LinearMap.liftBaseChange_tmul, one_smul]
    simp only [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply,
      LinearEquiv.coe_coe, AlgebraTensorModule.cancelBaseChange_symm_tmul]
    exact Submodule.mem_iSup_of_mem 0 (Submodule.apply_mem_map₂ _ P.one_mem_fil_zero (by
      simp only [FilteredPhiNModule.unit, FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial,
        sub_self, Std.le_refl, ↓reduceIte, Submodule.mem_top]))

/-- Exclusion: `1 ⊗ 1 ∉ V_cris(K₀, φ = pσ)` (any filtration): `φ(1 ⊗ 1) = p (1 ⊗ 1)`. -/
theorem one_tmul_one_not_mem_vCrisSubmodule_rankOne [Subsingleton Γ] [RingHomSurjective P.sigma]
    (r : ℤ) : (1 : Bcris) ⊗ₜ[K₀] (1 : K₀) ∉ P.vCrisSubmodule p
      (FilteredPhiNModule.rankOne p P.sigma Γ K hΓ _ (p_ne_zero p) r) rfl := by
  rintro ⟨h1, -⟩
  simp only [PeriodData.bcrisTensorDFrobenius, FilteredPhiNModule.rankOne,
    FilteredPhiNModule.mkTrivial, map_tmul, LinearMap.coe_mk, AddHom.coe_mk, map_one,
    mul_one] at h1
  have h2 := congrArg (TensorProduct.rid K₀ Bcris) h1
  rw [rid_tmul, rid_tmul, one_smul, Algebra.smul_def, mul_one] at h2
  exact algebraMap_p_ne p P h2

variable [NormedAlgebra ℚ_[p] Kbar]

/-- `B_cris ⊗ D → B_st ⊗ D`, `b ⊗ d ↦ b ⊗ d` (`B_cris ⊆ B_st = B_cris[u]`). -/
abbrev incl : Bcris ⊗[K₀] D →ₗ[K₀] Bst Bcris ⊗[K₀] D :=
  (IsScalarTower.toAlgHom K₀ Bcris (Bst Bcris)).toLinearMap.rTensor D

/-- Agreement: for `N = 0`, `V_cris(D) = V_st(D) ∩ (B_cris ⊗ D)` (for every `v` and `ι`). -/
theorem mem_vCrisSubmodule_iff (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0)
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR) (x : Bcris ⊗[K₀] D) :
    x ∈ P.vCrisSubmodule p M hN ↔ incl x ∈ P.vStSubmodule p M v ι := by
  have hF : ∀ y, P.bstTensorDFrobenius p M (incl y) = incl (P.bcrisTensorDFrobenius p M y) :=
    fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b d =>
        simp [PeriodData.bstTensorDFrobenius, PeriodData.bcrisTensorDFrobenius,
          PeriodData.bstFrobenius]
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  have hN' : ∀ y, bstTensorDMonodromy p Bcris v M (incl y) = 0 := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b d => simp [bstTensorDMonodromy, Bst.monodromy, hN]
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
  have hι : ∀ y, TensorProduct.map (ι.restrictScalars K₀).toLinearMap (LinearMap.id : D →ₗ[K₀] D)
      (incl y) = TensorProduct.map (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap
        (LinearMap.id : D →ₗ[K₀] D) y := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b d =>
      have hb := ι.commutes b
      rw [Polynomial.algebraMap_eq] at hb
      simp [hb]
    | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  have hFil : (1 : K) ⊗ₜ[K₀] incl x ∈ P.bstTensorDFil p M ι 0 ↔
      (1 : K) ⊗ₜ[K₀] x ∈ P.bcrisTensorDFil p M 0 := by
    simp only [PeriodData.bstTensorDFil, PeriodData.bcrisTensorDFil, Submodule.mem_comap,
      LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, one_smul, LinearEquiv.coe_coe, hι]
  have hinj : Function.Injective (incl (K₀ := K₀) (Bcris := Bcris) (D := D)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ fun a b h ↦
      Polynomial.C_injective (by simpa using h)
  constructor
  · rintro ⟨h1, h3⟩
    exact ⟨by rw [hF, h1], hN' x, hFil.2 h3⟩
  · rintro ⟨h1, -, h3⟩
    exact ⟨hinj (by rw [← hF, h1]), hFil.1 h3⟩

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- Agreement: `V_cris(D) → B_st ⊗ D` is `G`-equivariant (`g ⊗ 1` on both sides). -/
theorem incl_vCrisRep (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0)
    (g : G) (x : P.vCrisSubmodule p M hN) :
    incl (P.vCrisRep p M hN g x).1 = P.bstTensorDAction p D g (incl x.1) := by
  change incl ((P.act g).toLinearMap.rTensor D x.1) = _
  induction x.1 using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b d => simp [PeriodData.bstTensorDAction, PeriodData.bstAction]
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `V_cris` preserves identities: `V_cris(id_D) = id`. -/
theorem vCrisMap_id (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0)
    (x : P.vCrisSubmodule p M hN) :
    P.vCrisMap p hN hN (⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ hx ↦ by rw [LinearMap.baseChange_id]; exact hx⟩ : M.Hom M) x = x := by
  refine Subtype.ext ?_
  change (LinearMap.id : D →ₗ[K₀] D).lTensor Bcris x.1 = x.1
  rw [LinearMap.lTensor_id, LinearMap.id_apply]

section Functor

variable {D₁ D₂ D₃ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
  [AddCommGroup D₃] [Module K₀ D₃]

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `V_cris` preserves composition: `V_cris(h) = V_cris(f') ∘ V_cris(f)` when `h = f' ∘ f`. -/
theorem vCrisMap_comp {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁}
    {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂} {M₃ : FilteredPhiNModule p P.sigma Γ K hΓ D₃}
    (hN₁ : M₁.monodromy = 0) (hN₂ : M₂.monodromy = 0) (hN₃ : M₃.monodromy = 0)
    (f : M₁.Hom M₂) (f' : M₂.Hom M₃) (h : M₁.Hom M₃)
    (hh : h.toLinearMap = f'.toLinearMap ∘ₗ f.toLinearMap) :
    P.vCrisMap p hN₁ hN₃ h = P.vCrisMap p hN₂ hN₃ f' ∘ₗ P.vCrisMap p hN₁ hN₂ f := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change h.toLinearMap.lTensor Bcris x.1 =
    f'.toLinearMap.lTensor Bcris (f.toLinearMap.lTensor Bcris x.1)
  rw [hh, LinearMap.lTensor_comp, LinearMap.comp_apply]

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `V_cris(f)` is `G`-equivariant: `V_cris(f) ∘ (g ⊗ 1) = (g ⊗ 1) ∘ V_cris(f)`. -/
theorem vCrisMap_vCrisRep {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁}
    {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂} (hN₁ : M₁.monodromy = 0)
    (hN₂ : M₂.monodromy = 0) (f : M₁.Hom M₂)
    (g : G)
    (x : P.vCrisSubmodule p M₁ hN₁) :
    P.vCrisMap p hN₁ hN₂ f (P.vCrisRep p M₁ hN₁ g x) =
      P.vCrisRep p M₂ hN₂ g (P.vCrisMap p hN₁ hN₂ f x) := by
  refine Subtype.ext ?_
  change f.toLinearMap.lTensor Bcris ((P.act g).toLinearMap.rTensor D₁ x.1) =
    (P.act g).toLinearMap.rTensor D₂ (f.toLinearMap.lTensor Bcris x.1)
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

end Functor

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- The structure map `K₀ → B_cris` lies in `V*_cris(K₀)` for the unit object. -/
theorem algebraMap_mem_vCrisDual_unit [Subsingleton Γ] [RingHomSurjective P.sigma] :
    Algebra.linearMap K₀ Bcris ∈ P.vCrisDual p (FilteredPhiNModule.unit p P.sigma Γ K hΓ) rfl := by
  have h0 : ∀ x : K ⊗[K₀] K₀, (IsScalarTower.toAlgHom K₀ Bcris BdR).toLinearMap.liftBaseChange K
      ((Algebra.linearMap K₀ Bcris).baseChange K x) ∈ P.fil 0 := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul k a =>
      rw [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul]
      refine Submodule.smul_mem _ k ?_
      rw [AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom', Algebra.linearMap_apply,
        ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K₀ K BdR,
        Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ P.one_mem_fil_zero
    | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  refine ⟨fun d ↦ ?_, fun i x hx ↦ ?_⟩
  · simp only [FilteredPhiNModule.unit, FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial,
      LinearMap.coe_mk, AddHom.coe_mk, one_mul, Algebra.linearMap_apply, P.frobenius_algebraMap]
  · rcases le_or_gt i 0 with hi | hi
    · exact P.fil_antitone hi (h0 x)
    · have hx0 : x = 0 := by
        simpa [FilteredPhiNModule.unit, FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial,
          not_le.2 hi] using hx
      rw [hx0, map_zero, map_zero]
      exact zero_mem _

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- Exclusion: the structure map is not `φ`-compatible on `(K₀, φ = pσ)`: `p ≠ 1`. -/
theorem algebraMap_not_mem_vCrisDual_rankOne [Subsingleton Γ] [RingHomSurjective P.sigma]
    (r : ℤ) : Algebra.linearMap K₀ Bcris ∉ P.vCrisDual p
      (FilteredPhiNModule.rankOne p P.sigma Γ K hΓ _ (p_ne_zero p) r) rfl := by
  rintro ⟨h1, -⟩
  have h2 := h1 1
  simp only [FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial, LinearMap.coe_mk,
    AddHom.coe_mk, map_one, mul_one, Algebra.linearMap_apply] at h2
  exact algebraMap_p_ne p P h2

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- Exclusion: if `1 ∉ Fil¹ B_dR`, the structure map is not in `V*_cris(K₀, φ = σ, Fil¹ = D_K)`. -/
theorem algebraMap_not_mem_vCrisDual_fil [Subsingleton Γ] [RingHomSurjective P.sigma]
    (h1 : (1 : BdR) ∉ P.fil 1) : Algebra.linearMap K₀ Bcris ∉ P.vCrisDual p
      (FilteredPhiNModule.rankOne p P.sigma Γ K hΓ 1 one_ne_zero 1) rfl := by
  rintro ⟨-, h2⟩
  apply h1
  have h3 := h2 1 ((1 : K) ⊗ₜ (1 : K₀)) (by
    simp [FilteredPhiNModule.rankOne, FilteredPhiNModule.mkTrivial])
  simpa only [LinearMap.baseChange_tmul, Algebra.linearMap_apply, map_one,
    LinearMap.liftBaseChange_tmul, AlgHom.toLinearMap_apply, one_smul] using h3

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- Agreement: the `G`-actions on `V*_cris(D)` and `V_cris(D)` are compatible with the pairing
`⟨u, b ⊗ d⟩ = b u(d) ∈ B_cris`: `⟨g u, g x⟩ = g ⟨u, x⟩`. -/
theorem vCrisDualRep_pairing (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0)
    (g : G)
    (u : P.vCrisDual p M hN) (x : P.vCrisSubmodule p M hN) :
    LinearMap.mul' K₀ Bcris ((P.vCrisDualRep p M hN g u).1.lTensor Bcris
        (P.vCrisRep p M hN g x).1) =
      P.act g (LinearMap.mul' K₀ Bcris (u.1.lTensor Bcris x.1)) := by
  change LinearMap.mul' K₀ Bcris (((P.act g).toLinearMap ∘ₗ u.1).lTensor Bcris
    ((P.act g).toLinearMap.rTensor D x.1)) = _
  induction x.1 using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b d =>
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, LinearMap.mul'_apply, map_mul]
  | add y z hy hz => simp only [map_add, hy, hz]

section Functor

variable {D₁ D₂ D₃ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
  [AddCommGroup D₃] [Module K₀ D₃]

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `V*_cris` preserves identities: `V*_cris(id_D) = id`. -/
theorem vCrisDualMap_id (M : FilteredPhiNModule p P.sigma Γ K hΓ D) (hN : M.monodromy = 0)
    (u : P.vCrisDual p M hN) :
    P.vCrisDualMap p hN hN (⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
      fun _ _ hx ↦ by rw [LinearMap.baseChange_id]; exact hx⟩ : M.Hom M) u = u :=
  Subtype.ext (LinearMap.comp_id _)

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `V*_cris` is contravariant: `V*_cris(h) = V*_cris(f) ∘ V*_cris(f')` when `h = f' ∘ f`. -/
theorem vCrisDualMap_comp {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁}
    {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂} {M₃ : FilteredPhiNModule p P.sigma Γ K hΓ D₃}
    (hN₁ : M₁.monodromy = 0) (hN₂ : M₂.monodromy = 0) (hN₃ : M₃.monodromy = 0)
    (f : M₁.Hom M₂) (f' : M₂.Hom M₃) (h : M₁.Hom M₃)
    (hh : h.toLinearMap = f'.toLinearMap ∘ₗ f.toLinearMap) :
    P.vCrisDualMap p hN₁ hN₃ h = P.vCrisDualMap p hN₁ hN₂ f ∘ₗ P.vCrisDualMap p hN₂ hN₃ f' := by
  refine LinearMap.ext fun u ↦ Subtype.ext ?_
  change u.1 ∘ₗ h.toLinearMap = (u.1 ∘ₗ f'.toLinearMap) ∘ₗ f.toLinearMap
  rw [hh, LinearMap.comp_assoc]

omit [NormedAlgebra ℚ_[p] Kbar] in
/-- `V*_cris(f)` is `G`-equivariant: `(g u) ∘ f = g (u ∘ f)`. -/
theorem vCrisDualMap_vCrisDualRep {M₁ : FilteredPhiNModule p P.sigma Γ K hΓ D₁}
    {M₂ : FilteredPhiNModule p P.sigma Γ K hΓ D₂} (hN₁ : M₁.monodromy = 0)
    (hN₂ : M₂.monodromy = 0) (f : M₁.Hom M₂)
    (g : G)
    (u : P.vCrisDual p M₂ hN₂) :
    P.vCrisDualMap p hN₁ hN₂ f (P.vCrisDualRep p M₂ hN₂ g u) =
      P.vCrisDualRep p M₁ hN₁ g (P.vCrisDualMap p hN₁ hN₂ f u) := by
  refine Subtype.ext ?_
  change ((P.act g).toLinearMap ∘ₗ u.1) ∘ₗ f.toLinearMap =
    (P.act g).toLinearMap ∘ₗ (u.1 ∘ₗ f.toLinearMap)
  rw [LinearMap.comp_assoc]

end Functor

section Cohomology

variable {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]

/-- `E_c`: the lift `(0, 1)` of `1` moves by the cocycle, `g (0, 1) = (c(g), 1)`. -/
theorem cocycleExtension_lift (ρ : Representation ℚ_[p] G W) (c : G → W)
    (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (g : G) :
    cocycleExtension p ρ c hc g (0, 1) = (c g, 1) := by
  simp [cocycleExtension]

/-- `E_c`: `W = W × 0 ⊆ E_c` is a subrepresentation, `g (w, 0) = (g w, 0)`. -/
theorem cocycleExtension_inl (ρ : Representation ℚ_[p] G W) (c : G → W)
    (hc : ∀ g h, c (g * h) = c g + ρ g (c h)) (g : G) (w : W) :
    cocycleExtension p ρ c hc g (w, 0) = (ρ g w, 0) := by
  simp [cocycleExtension]

variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep ℚ_[p] G) [TopologicalSpace A]
  [IsTopologicalAddGroup A] [ContinuousConstSMul ℚ_[p] A]
  (hA : Continuous fun x : G × A ↦ A.ρ x.1 x.2)

/-- The cochain of a cycle `z` satisfies the cocycle identity `z(gh) = z(g) + g z(h)`. -/
theorem cycle_cocycle (z : (inhomogeneousCochains A hA).cycles 1) (g h : G) :
    (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z) (fun _ ↦ g * h) =
      (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z) (fun _ ↦ g) +
        A.ρ g ((show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z)
          fun _ ↦ h) := by
  have hz := congrArg (fun φ ↦ (show C(Fin 2 → G, A) from φ.hom z) ![g, h])
    ((inhomogeneousCochains A hA).iCycles_d 1 2)
  change (_root_.inhomogeneousCochains.d A 1).hom
    (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom z) ![g, h] = 0 at hz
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
  abel

/-- Non-instance: with a trivial action on a nonzero `B`, only the split class is admissible
(`α_B` lands in `G`-invariants, so `E_c` is trivial and `c = 0`). -/
theorem admissibleClasses_trivial_subset {B : Type*} [CommRing B] [Nontrivial B] [Algebra ℚ_[p] B]
    (act : G → B →ₐ[ℚ_[p]] B) (hact : ∀ g b, act g b = b) :
    admissibleClasses p A hA act ⊆ {0} := by
  rintro x ⟨z, rfl, had⟩
  set F : C(Fin 1 → G, A) := ((inhomogeneousCochains A hA).iCycles 1).hom z with hFdef
  set E := cocycleExtension p A.ρ (fun g ↦ F fun _ ↦ g) (cycle_cocycle p A hA z) with hE
  have had' : IsAdmissible p act E := had
  have hsmul : ∀ g (b : B) (y : B ⊗[ℚ_[p]] (A × ℚ_[p])), AlgebraTensorModule.map
      (act g).toLinearMap (E g) (b • y) = b • AlgebraTensorModule.map (act g).toLinearMap (E g) y :=
    fun g b y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp only [smul_zero, map_zero]
      | tmul b' w => simp [smul_tmul', hact]
      | add y y' hy hy' => rw [smul_add, map_add, map_add, hy, hy', smul_add]
  have hfix : ∀ g u, AlgebraTensorModule.map (act g).toLinearMap (E g)
      ((PeriodData.invariants p act E).subtype.liftBaseChange B u) =
        (PeriodData.invariants p act E).subtype.liftBaseChange B u := fun g u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b d =>
      have hd := d.2
      simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
        LinearMap.id_coe, id_eq] at hd
      rw [LinearMap.liftBaseChange_tmul, hsmul, Submodule.subtype_apply, hd g]
    | add u u' hu hu' => simp only [map_add, hu, hu']
  obtain ⟨y, hy⟩ := had'.2 ((1 : B) ⊗ₜ ((0 : A), (1 : ℚ_[p])))
  have hF0 : ∀ g, F (fun _ ↦ g) = 0 := fun g ↦ by
    have h := hfix g y
    rw [hy, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, map_one] at h
    have hEg : E g ((0 : A), (1 : ℚ_[p])) = (F fun _ ↦ g, 1) := by
      rw [hE, cocycleExtension_lift]
    rw [hEg, ← sub_eq_zero, ← tmul_sub, Prod.mk_sub_mk, sub_self, sub_zero] at h
    have h' := congrArg ((LinearMap.fst ℚ_[p] A ℚ_[p]).lTensor B) h
    rw [LinearMap.lTensor_tmul, LinearMap.fst_apply, map_zero] at h'
    have hinj : Function.Injective fun w : A ↦ (1 : B) ⊗ₜ[ℚ_[p]] w := by
      have := Module.Flat.rTensor_preserves_injective_linearMap (M := A)
        (Algebra.linearMap ℚ_[p] B) (algebraMap ℚ_[p] B).injective
      intro w w' hw
      apply (TensorProduct.lid ℚ_[p] A).symm.injective
      apply this
      simpa using hw
    exact hinj (h'.trans (tmul_zero _ _).symm)
  have hz0 : z = 0 := by
    have hmono := (ModuleCat.mono_iff_injective ((inhomogeneousCochains A hA).iCycles 1)).1
      inferInstance
    apply hmono
    rw [map_zero]
    change F = 0
    refine ContinuousMap.ext fun f ↦ ?_
    rw [show f = fun _ ↦ f 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
    exact hF0 _
  rw [hz0, map_zero]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- With `B^G = K₀`, a trivial representation `V` (of any dimension) is `B`-admissible: in a
basis of `V` an invariant of `B ⊗ V` has `K₀`-coordinates, and `b ⊗ v ↦ b ⊗ (1 ⊗ v)` inverts
`α_B(V)`. -/
theorem isAdmissible_of_trivial {B V : Type*} [CommRing B] [Algebra K₀ B] [Algebra ℚ_[p] B]
    [IsScalarTower ℚ_[p] K₀ B] [AddCommGroup V] [Module ℚ_[p] V] (act : G → B →ₐ[K₀] B)
    (hact : ∀ b, (∀ g, act g b = b) → b ∈ Set.range (algebraMap K₀ B))
    (ρ : Representation ℚ_[p] G V) (hρ : ∀ g v, ρ g v = v) : IsAdmissible p act ρ := by
  classical
  set D := PeriodData.invariants p act ρ
  have hmem : ∀ x, x ∈ D ↔ ∀ g, AlgebraTensorModule.map (act g).toLinearMap (ρ g) x = x :=
    fun x ↦ by
      simp only [D, PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
        LinearMap.id_coe, id_eq]
  have hone : ∀ v : V, (1 : B) ⊗ₜ[ℚ_[p]] v ∈ D := fun v ↦ (hmem _).2 fun g ↦ by
    rw [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, map_one, hρ]
  set bV := Module.Basis.ofVectorSpace ℚ_[p] V
  set e := equivFinsuppOfBasisRight (M := B) bV
  have hcoord : ∀ g x i, e (AlgebraTensorModule.map (act g).toLinearMap (ρ g) x) i =
      act g (e x i) := fun g x i ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    | tmul b v =>
      rw [AlgebraTensorModule.map_tmul, hρ, equivFinsuppOfBasisRight_apply_tmul_apply,
        equivFinsuppOfBasisRight_apply_tmul_apply, AlgHom.toLinearMap_apply,
        ← algebraMap_smul K₀ (bV.repr v i) b, map_smul, algebraMap_smul]
    | add x y hx hy => simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy]
  have hspan : ∀ x ∈ D, x ∈ Submodule.span K₀ (Set.range fun v : V ↦ (1 : B) ⊗ₜ[ℚ_[p]] v) :=
    fun x hx ↦ by
      have hc : ∀ i, ∃ a : K₀, algebraMap K₀ B a = e x i := fun i ↦
        hact _ fun g ↦ by rw [← hcoord, (hmem x).1 hx g]
      choose a ha using hc
      rw [← e.symm_apply_apply x, equivFinsuppOfBasisRight_symm_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← ha i, ← mul_one (algebraMap K₀ B (a i)), ← Algebra.smul_def, ← smul_tmul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hle : Submodule.span K₀ (Set.range fun v : V ↦ (1 : B) ⊗ₜ[ℚ_[p]] v) ≤ D :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hone)
  let ι1 : V →ₗ[ℚ_[p]] D :=
    { toFun := fun v ↦ ⟨_, hone v⟩
      map_add' := fun v w ↦ Subtype.ext (tmul_add _ _ _)
      map_smul' := fun c v ↦ Subtype.ext (tmul_smul _ _ _) }
  let β : B ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] B ⊗[K₀] D := TensorProduct.lift (LinearMap.mk₂ ℚ_[p]
    (fun b v ↦ b ⊗ₜ[K₀] ι1 v) (fun b b' v ↦ add_tmul _ _ _) (fun c b v ↦ smul_tmul' _ _ _ |>.symm)
    (fun b v v' ↦ by rw [map_add, tmul_add]) (fun c b v ↦ by
      rw [map_smul, ← algebraMap_smul K₀ c (ι1 v), tmul_smul, algebraMap_smul]))
  set α := D.subtype.liftBaseChange B
  have hαβ : ∀ y, α (β y) = y := fun y ↦ by
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b v =>
      simp only [β, lift.tmul, LinearMap.mk₂_apply, α, LinearMap.liftBaseChange_tmul,
        Submodule.subtype_apply, ι1, LinearMap.coe_mk, AddHom.coe_mk, smul_tmul', smul_eq_mul,
        mul_one]
    | add y z hy hz => rw [map_add, map_add, hy, hz]
  have hβα : ∀ z, β (α z) = z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b d =>
      obtain ⟨x, hx⟩ := d
      induction hspan x hx using Submodule.span_induction generalizing b with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        simp only [α, LinearMap.liftBaseChange_tmul, Submodule.subtype_apply, smul_tmul',
          smul_eq_mul, mul_one, β, lift.tmul, LinearMap.mk₂_apply]
        rfl
      | zero =>
        rw [show (⟨0, hx⟩ : D) = 0 from rfl, tmul_zero, map_zero, map_zero]
      | add y y' hy hy' ihy ihy' =>
        rw [show (⟨y + y', hx⟩ : D) = ⟨y, hle hy⟩ + ⟨y', hle hy'⟩ from rfl, tmul_add, map_add,
          map_add, ihy _ (hle hy), ihy' _ (hle hy')]
      | smul a y hy ihy =>
        rw [show (⟨a • y, hx⟩ : D) = a • ⟨y, hle hy⟩ from rfl, ← smul_tmul, ihy _ (hle hy)]
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  exact ⟨fun z z' h ↦ by rw [← hβα z, ← hβα z', h], fun y ↦ ⟨β y, hαβ y⟩⟩

/-- Degenerate: for `B = K₀ = ℚ_p` with trivial action and `W` trivial, the split class `0` is
admissible (`E_0 = W ⊕ ℚ_p` is trivial). -/
theorem zero_mem_admissibleClasses (act : G → ℚ_[p] →ₐ[ℚ_[p]] ℚ_[p]) (hact : ∀ g b, act g b = b)
    (hρ : ∀ g (w : A), A.ρ g w = w) : 0 ∈ admissibleClasses p A hA act := by
  refine ⟨0, map_zero _, ?_⟩
  set E := cocycleExtension p A.ρ
    (fun g ↦ (show C(Fin 1 → G, A) from ((inhomogeneousCochains A hA).iCycles 1).hom 0)
      fun _ ↦ g) (cycle_cocycle p A hA 0) with hE
  have hE1 : ∀ g v, E g v = v := fun g v ↦ by
    simp [hE, cocycleExtension, hρ]
    exact Prod.ext (add_eq_left.2 (smul_eq_zero_of_right _ rfl)) rfl
  have hinv : ∀ y, y ∈ PeriodData.invariants p act E := fun y ↦ by
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.id_coe,
      id_eq]
    intro g
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul b d => rw [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, hact, hE1]
    | add y y' hy hy' => rw [map_add, hy, hy']
  set α := (PeriodData.invariants p act E).subtype.liftBaseChange ℚ_[p]
  have key : ∀ u, u = (1 : ℚ_[p]) ⊗ₜ (⟨α u, hinv _⟩ : PeriodData.invariants p act E) := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero =>
      rw [show (⟨α 0, hinv _⟩ : PeriodData.invariants p act E) = 0 from Subtype.ext (map_zero α),
        tmul_zero]
    | tmul b d =>
      rw [show (⟨α (b ⊗ₜ d), hinv _⟩ : PeriodData.invariants p act E) = b • d from
        Subtype.ext (by simp [α]), ← smul_tmul, smul_eq_mul, mul_one]
    | add u u' hu hu' =>
      rw [show (⟨α (u + u'), hinv _⟩ : PeriodData.invariants p act E) =
        ⟨α u, hinv _⟩ + ⟨α u', hinv _⟩ from Subtype.ext (map_add α u u'), tmul_add, ← hu, ← hu']
  refine ⟨fun u u' h ↦ ?_, fun y ↦ ⟨1 ⊗ₜ ⟨y, hinv y⟩, by simp⟩⟩
  exact (key u).trans ((congrArg (fun d : PeriodData.invariants p act E ↦
    (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] d) (Subtype.ext h)).trans (key u').symm)

omit [IsTopologicalGroup G] [ContinuousConstSMul ℚ_[p] A] in
include hA in
/-- Continuity of `E_c` is automatic for a continuous cocycle on a finite-dimensional `W` with its
canonical topology. -/
theorem isContinuousRep_cocycleExtension [IsModuleTopology ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    (c : C(Fin 1 → G, A)) (hc) :
    IsContinuousRep p (FDRep.of (cocycleExtension p A.ρ (fun g ↦ c fun _ ↦ g) hc)) := by
  intro v
  change @Continuous G (A × ℚ_[p]) _ (moduleTopology ℚ_[p] (A × ℚ_[p]))
    fun g ↦ (A.ρ g v.1 + v.2 • c (fun _ ↦ g), v.2)
  rw [← eq_moduleTopology (R := ℚ_[p]) (A := A × ℚ_[p])]
  exact ((hA.comp (continuous_id.prodMk continuous_const)).add (continuous_const.smul
    (c.continuous.comp (continuous_pi fun _ ↦ continuous_id)))).prodMk continuous_const

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- Agreement: `H¹_cris` is the set of classes whose extension `E_c` lies in `Rep_cris`. -/
theorem mem_crystallineClasses_iff [IsModuleTopology ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    (x : inhomogeneousCohomology A hA 1) :
    x ∈ P.crystallineClasses p A hA ↔ ∃ z : (inhomogeneousCochains A hA).cycles 1,
      (inhomogeneousCochains A hA).homologyπ 1 z = x ∧ repCris p P (FDRep.of
        (cocycleExtension p A.ρ (fun g ↦ (show C(Fin 1 → G, A) from
          ((inhomogeneousCochains A hA).iCycles 1).hom z) fun _ ↦ g)
          (cycle_cocycle p A hA z))) := by
  constructor
  · rintro ⟨z, hz, had⟩
    exact ⟨z, hz, isContinuousRep_cocycleExtension p A hA _ _, had⟩
  · rintro ⟨z, hz, -, had⟩
    exact ⟨z, hz, had⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- Agreement: `H¹_st` is the set of classes whose extension `E_c` lies in `Rep_st`. -/
theorem mem_semistableClasses_iff [IsModuleTopology ℚ_[p] A] [FiniteDimensional ℚ_[p] A]
    (x : inhomogeneousCohomology A hA 1) :
    x ∈ P.semistableClasses p A hA ↔ ∃ z : (inhomogeneousCochains A hA).cycles 1,
      (inhomogeneousCochains A hA).homologyπ 1 z = x ∧ repSt p P (FDRep.of
        (cocycleExtension p A.ρ (fun g ↦ (show C(Fin 1 → G, A) from
          ((inhomogeneousCochains A hA).iCycles 1).hom z) fun _ ↦ g)
          (cycle_cocycle p A hA z))) := by
  constructor
  · rintro ⟨z, hz, had⟩
    exact ⟨z, hz, isContinuousRep_cocycleExtension p A hA _ _, had⟩
  · rintro ⟨z, hz, -, had⟩
    exact ⟨z, hz, had⟩

omit [NormedAlgebra ℚ_[p] Kbar] [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] in
/-- Degenerate: for `W` with trivial `G`-action the split class `0` lies in `H¹_st(G, W)`
(`E_0 = W ⊕ ℚ_p` is trivial and `B_st^G = K₀`). -/
theorem zero_mem_semistableClasses (hρ : ∀ g (w : A), A.ρ g w = w) :
    0 ∈ P.semistableClasses p A hA := by
  refine ⟨0, map_zero _, isAdmissible_of_trivial p _
    (fun b hb ↦ (SemistablePeriodRingSanity.bstAction_eq_self_iff p P b).1 hb) _ fun g v ↦ ?_⟩
  refine Prod.ext ?_ rfl
  change A.ρ g v.1 + v.2 • (show C(Fin 1 → G, A) from
    ((inhomogeneousCochains A hA).iCycles 1).hom 0) (fun _ ↦ g) = v.1
  rw [hρ, map_zero]
  exact add_eq_left.2 (smul_eq_zero_of_right _ rfl)

end Cohomology

end VcrisSanity
