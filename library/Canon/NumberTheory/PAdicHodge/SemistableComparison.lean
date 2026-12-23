import Canon.NumberTheory.PAdicHodge.SemistablePeriodRing

open Polynomial TensorProduct CategoryTheory
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

variable {R M : Type*} [Field R] [CharZero R] [AddCommGroup M] [Module R M] in
/-- The change-of-logarithm map `ν(x) = Σ_{n ≥ 0} (cⁿ/n!) N₀ⁿ(x)` for a locally nilpotent `N₀`
(the sum is finite), an `R`-linear endomorphism.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.1, unnumbered (continuation).
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
def changeOfLog (N : Module.End R M) (hN : ∀ x, ∃ n, (N ^ n) x = 0) (c : R) : M →ₗ[R] M where
  toFun x := ∑ᶠ n : ℕ, (c ^ n / n.factorial) • (N ^ n) x
  map_add' x y := by
    have h : ∀ z, Function.HasFiniteSupport fun n : ℕ ↦ (c ^ n / n.factorial) • (N ^ n) z :=
      fun z ↦ by
        obtain ⟨k, hk⟩ := hN z
        refine (Set.finite_Iio k).subset fun n hn ↦ ?_
        by_contra h
        apply hn
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        dsimp only
        rw [show (N ^ (k + j)) z = 0 by rw [add_comm, pow_add, Module.End.mul_apply, hk, map_zero],
          smul_zero]
    simp only [map_add, smul_add]
    exact finsum_add_distrib (h x) (h y)
  map_smul' a x := by
    rw [RingHom.id_apply, smul_finsum]
    exact finsum_congr fun n ↦ by rw [map_smul, smul_smul, smul_smul, mul_comm]

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K]

/-- `ν = Σ (cⁿ/n!) N₀ⁿ` on `K ⊗_{K₀} B_st`, `N₀` the `K ⊗_{K₀} B_cris`-derivation extending the
monodromy `N_{v₀}` (`N₀ⁿ (k ⊗ f) = 0` once `n > deg f`); `c = log p ∈ K`. With the library's
`N_{v₀}(u) = −v₀(p)` and `ι_log(u) = ℓ + log p` (`v₀(p) = 1`, `log₀ p = 0`), `ι_K ∘ ν = ι₀_K`, so
`Fil^r = ν(Fil^r_0)`; the source's `ι = ι₀ ∘ ν`, `Fil^r = ν⁻¹(Fil^r_0)` is the same map at `−c`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.1, unnumbered (continuation).
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
def bstChangeOfLog [CharZero K] (v₀ : KbarValuation p Kbar) (c : K) :
    K ⊗[K₀] Bst Bcris →ₗ[K] K ⊗[K₀] Bst Bcris :=
  changeOfLog (((Bst.monodromy p v₀).restrictScalars K₀).baseChange K) (fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul k f =>
      refine ⟨f.natDegree + 1, ?_⟩
      rw [← LinearMap.baseChange_pow, LinearMap.baseChange_tmul, Module.End.pow_apply,
        LinearMap.coe_restrictScalars, ← Module.End.pow_apply, Bst.monodromy, smul_pow,
        LinearMap.smul_apply, Module.End.pow_apply, iterate_derivative_eq_zero (Nat.lt_succ_self _),
        smul_zero, tmul_zero]
    | add x y hx hy =>
      obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := And.intro hx hy
      refine ⟨m + n, ?_⟩
      rw [map_add, pow_add, Module.End.mul_apply, Module.End.mul_apply, hn, map_zero, add_zero,
        ← Module.End.mul_apply, (Commute.pow_pow_self _ m n).eq, Module.End.mul_apply, hm,
        map_zero]) c

variable {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR]

/-- `Fil^r(K ⊗_{K₀} B_st) = ι_K⁻¹(Fil^r B_dR)`, `ι_K` the `K`-linear extension of a
`B_cris`-embedding `ι : B_st → B_dR` (`Fil^r` for `ι_log`, `Fil^r_0` for `ι_{log₀}`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.1, unnumbered (continuation).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.1, unnumbered.
Catalogue: nt-con-the-automorphism-and-the-change-of-logarithm-formula-for-the. -/
def bstFil (P : PeriodData p K₀ K Kbar G Bcris BdR) (ι : Bst Bcris →ₐ[Bcris] BdR) (r : ℤ) :
    Submodule K (K ⊗[K₀] Bst Bcris) :=
  (P.fil r).comap ((ι.restrictScalars K₀).toLinearMap.liftBaseChange K)

variable [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*} [AddCommGroup V]
  [Module ℚ_[p] V]

/-- The Frobenius `φ ⊗ 1` of `B_st ⊗_{ℚ_p} V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.1, unnumbered.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
def bstTensorFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    Bst Bcris ⊗[ℚ_[p]] V →ₗ[ℚ_[p]] Bst Bcris ⊗[ℚ_[p]] V :=
  (P.bstFrobenius p).toLinearMap.rTensor V

/-- The monodromy `N_v ⊗ 1` of `B_st ⊗_{ℚ_p} V`, `K₀`-linear.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.1, unnumbered.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
def bstTensorMonodromy (v : KbarValuation p Kbar) :
    Bst Bcris ⊗[ℚ_[p]] V →ₗ[K₀] Bst Bcris ⊗[ℚ_[p]] V :=
  AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀) LinearMap.id

/-- The diagonal action `g(b ⊗ w) = g b ⊗ g w` of `g ∈ G` on `B_st ⊗_{ℚ_p} V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.1, unnumbered.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
def bstTensorAction (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V)
    (g : G) : Bst Bcris ⊗[ℚ_[p]] V →ₗ[K₀] Bst Bcris ⊗[ℚ_[p]] V :=
  AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g)

/-- `Fil^i(B_st ⊗ V)_K = Fil^i(B_st)_K ⊗_{ℚ_p} V`: the `K`-span of the images of
`Fil^i(B_st)_K` under `x ↦ x ⊗ w`, `w ∈ V`, in `K ⊗_{K₀} (B_st ⊗_{ℚ_p} V)`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.1, unnumbered.
Catalogue: nt-con-b-st-and-b-st-v-as-n-g-modules-filtr-s. -/
def bstTensorFil (P : PeriodData p K₀ K Kbar G Bcris BdR) (ι : Bst Bcris →ₐ[Bcris] BdR) (i : ℤ) :
    Submodule K (K ⊗[K₀] (Bst Bcris ⊗[ℚ_[p]] V)) :=
  ⨆ w : V, (bstFil p P ι i).map (LinearMap.baseChange K
    { toFun := fun b ↦ b ⊗ₜ[ℚ_[p]] w
      map_add' := fun _ _ ↦ add_tmul _ _ _
      map_smul' := fun a b ↦ (smul_tmul' a b w).symm })

/-- `D*_st(V) = Hom_{ℚ_p[G]}(V, B_st)`, the `G`-equivariant maps, a `K₀`-space.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.7 (p. 162).
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
def dstDual (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) :
    Submodule K₀ (V →ₗ[ℚ_[p]] Bst Bcris) where
  carrier := {f | ∀ g w, f (ρ g w) = P.bstAction p g (f w)}
  add_mem' hf hf' g w := by simp only [LinearMap.add_apply, hf g w, hf' g w, map_add]
  zero_mem' g w := by simp only [LinearMap.zero_apply, map_zero]
  smul_mem' a f hf g w := by simp only [LinearMap.smul_apply, hf g w, map_smul]

variable {W : Type*} [AddCommGroup W] [Module ℚ_[p] W]

/-- `D*_st(f) : D*_st(W) → D*_st(V)`, `h ↦ h ∘ f`, for a `G`-map `f : V → W` (contravariant).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.7 (p. 162).
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
def dstDualMap (P : PeriodData p K₀ K Kbar G Bcris BdR) {ρ : Representation ℚ_[p] G V}
    {ρ' : Representation ℚ_[p] G W} (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g, f ∘ₗ ρ g = ρ' g ∘ₗ f) :
    dstDual p P ρ' →ₗ[K₀] dstDual p P ρ where
  toFun h := ⟨h.1 ∘ₗ f, fun g w ↦ by
    rw [LinearMap.comp_apply, ← LinearMap.comp_apply f (ρ g), hf g, LinearMap.comp_apply]
    exact h.2 g (f w)⟩
  map_add' h h' := Subtype.ext (LinearMap.add_comp f h'.1 h.1)
  map_smul' a h := Subtype.ext (LinearMap.smul_comp a h.1 f)

/-- The Frobenius `h ↦ φ ∘ h` of `D*_st(V)`, `σ`-semilinear (`φ` commutes with `G` on `B_st`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.7 (p. 162).
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
def dstDualFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) :
    dstDual p P ρ →ₛₗ[P.sigma] dstDual p P ρ where
  toFun h := ⟨(P.bstFrobenius p).toLinearMap ∘ₗ h.1, fun g w ↦ by
    have hc : (P.bstFrobenius p).comp ((P.bstAction p g).restrictScalars ℚ_[p]) =
        ((P.bstAction p g).restrictScalars ℚ_[p]).comp (P.bstFrobenius p) := by
      refine Polynomial.algHom_ext' (AlgHom.ext fun b ↦ ?_) ?_
      · simp only [PeriodData.bstFrobenius, map_natCast, PeriodData.bstAction, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, CAlgHom_apply, map_C,
          RingHom.coe_coe, aeval_C, algebraMap_eq, P.frobenius_act]
      · simp only [PeriodData.bstFrobenius, map_natCast, PeriodData.bstAction, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_X, aeval_X,
          Polynomial.map_add, map_C, RingHom.coe_coe, P.frobenius_cocycle, map_mul, map_add,
          aeval_C, algebraMap_eq, Polynomial.map_mul, Polynomial.map_natCast, mul_add]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, h.2 g w]
    exact AlgHom.congr_fun hc (h.1 w)⟩
  map_add' h h' := Subtype.ext (LinearMap.comp_add h.1 h'.1 _)
  map_smul' a h := Subtype.ext <| LinearMap.ext fun w ↦ by
    change P.bstFrobenius p (a • h.1 w) = P.sigma a • P.bstFrobenius p (h.1 w)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_apply]
    congr 1
    simp only [PeriodData.bstFrobenius, map_natCast, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
      coe_mapAlgHom, Function.comp_apply, map_C, RingHom.coe_coe, P.frobenius_algebraMap, aeval_C,
      algebraMap_eq]

/-- The monodromy `h ↦ N_v ∘ h` of `D*_st(V)`, `K₀`-linear (`N_v` commutes with `G` on `B_st`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.7 (p. 162).
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
def dstDualMonodromy (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (ρ : Representation ℚ_[p] G V) : dstDual p P ρ →ₗ[K₀] dstDual p P ρ where
  toFun h := ⟨((Bst.monodromy p v).restrictScalars ℚ_[p]) ∘ₗ h.1, fun g w ↦ by
    simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, h.2 g w]
    simp only [Bst.monodromy, PeriodData.bstAction, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
      coe_mapAlgHom, Function.comp_apply, ← comp_eq_aeval, LinearMap.smul_apply, smul_eq_C_mul,
      derivative_C, Polynomial.map_neg, neg_comp, derivative_comp, derivative_add,
      derivative_X, add_zero, one_mul, derivative_map, Polynomial.map_mul, map_C, mul_comp, C_comp,
      RingHom.coe_coe, map_neg, IsScalarTower.algebraMap_apply ℚ_[p] K₀ Bcris, AlgHom.commutes]⟩
  map_add' h h' := Subtype.ext (LinearMap.comp_add h.1 h'.1 _)
  map_smul' a h := Subtype.ext <| LinearMap.ext fun w ↦
    ((Bst.monodromy p v).restrictScalars K₀).map_smul a (h.1 w)

variable {G' : Type*} [Group G'] [MulSemiringAction G' K₀] [MulSemiringAction G' K]
  {hG' : ∀ (g : G') (a : K₀), algebraMap K₀ K (g • a) = g • algebraMap K₀ K a}
  {D : Type*} [AddCommGroup D] [Module K₀ D]

/-- `V*_st(D) = Hom(D, B_st)` in filtered `(φ, N)`-modules: `K₀`-linear `f` with `f φ = φ f`,
`f N = N_v f` and `f_K(Fil^i D_K) ⊆ Fil^i(B_st)_K`, a `ℚ_p`-space.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.7 (p. 162).
Catalogue: nt-con-contravariant-description-d-st-v-st-of-the-semi-stable-compa. -/
def vstDual (P : PeriodData p K₀ K Kbar G Bcris BdR) [RingHomSurjective P.sigma]
    (v : KbarValuation p Kbar) (ι : Bst Bcris →ₐ[Bcris] BdR)
    (M : FilteredPhiNModule p P.sigma G' K hG' D) : Submodule ℚ_[p] (D →ₗ[K₀] Bst Bcris) where
  carrier := {f | (∀ d, f (M.phi d) = P.bstFrobenius p (f d)) ∧
    (∀ d, f (M.monodromy d) = Bst.monodromy p v (f d)) ∧
    ∀ i, (M.fil i).map (f.baseChange K) ≤ bstFil p P ι i}
  add_mem' {f f'} hf hf' := ⟨fun d ↦ by simp only [LinearMap.add_apply, hf.1 d, hf'.1 d, map_add],
    fun d ↦ by simp only [LinearMap.add_apply, hf.2.1 d, hf'.2.1 d, map_add],
    fun i ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ by
      rw [Submodule.mem_comap, LinearMap.baseChange_add, LinearMap.add_apply]
      exact add_mem (hf.2.2 i (Submodule.mem_map_of_mem hx))
        (hf'.2.2 i (Submodule.mem_map_of_mem hx))⟩
  zero_mem' := ⟨fun d ↦ by simp only [LinearMap.zero_apply, map_zero],
    fun d ↦ by simp only [LinearMap.zero_apply, map_zero],
    fun i ↦ by simp only [LinearMap.baseChange_zero, Submodule.map_zero, bot_le]⟩
  smul_mem' a f hf := by
    have e : a • f = algebraMap ℚ_[p] K₀ a • f :=
      LinearMap.ext fun d ↦ (algebraMap_smul K₀ a (f d)).symm
    refine ⟨fun d ↦ ?_, fun d ↦ ?_, fun i ↦ ?_⟩
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.1 d, map_smul]
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2.1 d, LinearMap.map_smul_of_tower]
    · rw [e, LinearMap.baseChange_smul]
      exact Submodule.map_le_iff_le_comap.2 fun x hx ↦ Submodule.mem_comap.2 <|
        Submodule.smul_of_tower_mem _ (algebraMap ℚ_[p] K₀ a)
          (hf.2.2 i (Submodule.mem_map_of_mem hx))

variable [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar] [IsScalarTower K Kbar BdR]
  [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]

/-- A filtered `(φ, N)`-module `D` is admissible: `G'` acts trivially on `D` (an object of
`MF_K(φ, N)`), and there are a semi-stable `V` and a `K₀`-linear isomorphism `e : D_st(V) ≃ D`
carrying `φ ⊗ 1`, `N_v ⊗ 1` and the filtration of `D_st(V)_K` to `φ`, `N` and `Fil^• D_K`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.3.3, unnumbered.
See more: Brinon–Conrad, *CMI Summer School notes on p-adic Hodge theory*, Definition 9.3.8.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Exercise 6.54 (p. 141).
Catalogue: nt-def-admissible-filtered-phi-n-module. -/
def _root_.FilteredPhiNModule.IsAdmissible (P : PeriodData p K₀ K Kbar G Bcris BdR)
    [RingHomSurjective P.sigma] (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p P.sigma G' K hG' D) : Prop :=
  (∀ g d, M.act g d = d) ∧ ∃ (V : FDRep ℚ_[p] G) (_ : repSt p P V)
    (e : PeriodData.invariants p (P.bstAction p) V.ρ ≃ₗ[K₀] D),
    (∀ x, (e.symm (M.phi (e x))).1 = bstTensorFrobenius (K₀ := K₀) (V := V) p P x.1) ∧
    (∀ x, (e.symm (M.monodromy (e x))).1 = bstTensorMonodromy (K₀ := K₀) (V := V) p v x.1) ∧
    ∀ i, (dstFil p P log V.ρ i).map (e.toLinearMap.baseChange K) = M.fil i

/-- A filtered `φ`-module (`N = 0`) is admissible: admissible as a filtered `(φ, N)`-module.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.5.2 (p. 165).
Catalogue: nt-def-admissible-filtered-module. -/
def _root_.FilteredPhiNModule.IsAdmissiblePhiModule (P : PeriodData p K₀ K Kbar G Bcris BdR)
    [RingHomSurjective P.sigma] (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p P.sigma G' K hG' D) : Prop :=
  M.monodromy = 0 ∧ M.IsAdmissible p P v log

end PAdicHodge

variable {p : ℕ} {L₀ : Type*} [Field L₀] {σ : L₀ →+* L₀} [RingHomSurjective σ] {G : Type*} [Group G]
  [MulSemiringAction G L₀] {D : Type*} [AddCommGroup D] [Module L₀ D]

/-- `D_st(V)` for `(v, log)` from `D₀` for `(v₀, log₀)`: the same `φ` and `G`-action, `N = a N₀`
(`a = v(p)`, fixed by `σ` and `G`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.2, unnumbered.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
def PhiNGModule.rescaleMonodromy (M : PhiNGModule p σ G D) (a : L₀) (ha : σ a = a)
    (hGa : ∀ g : G, g • a = a) : PhiNGModule p σ G D :=
  { M with
    monodromy := a • M.monodromy
    monodromy_phi := fun d ↦ by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, M.monodromy_phi, map_smulₛₗ, ha]
      exact smul_comm a p _
    act_monodromy := fun g d ↦ by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ,
        MulSemiringAction.toRingHom_apply, hGa, M.act_monodromy] }

/-- `ν⁻¹(Fil^r_0 D_K)`, `ν = Σ (cⁿ/n!) N₀ⁿ` on `D_K` (`N₀` extended to `D_K`, locally nilpotent).
With the library's `N(u) = −v(p)`, `ι(u) = ℓ + log p`, `Fil^r D_K` for `(v, log)` is this at
`c = −log p`, i.e. `ν_{log p}(Fil^r_0 D_K)` (the source writes `ν⁻¹` with `c = log p`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.2, unnumbered.
Catalogue: nt-con-how-d-st-v-as-a-filtered-n-module-changes-with-the-choice-of. -/
def FilteredPhiNModule.changeOfLogFil {L : Type*} [Field L] [CharZero L] [Algebra L₀ L]
    [MulSemiringAction G L]
    {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a}
    (M : FilteredPhiNModule p σ G L hG D) (hN : ∀ x, ∃ n, (M.monodromy.baseChange L ^ n) x = 0)
    (c : L) (r : ℤ) : Submodule L (L ⊗[L₀] D) :=
  (M.fil r).comap (PAdicHodge.changeOfLog (M.monodromy.baseChange L) hN c)
