import Canon.NumberTheory.PAdicHodge.PotentiallySemistable.Admissible
import Canon.NumberTheory.LocalField.LubinTate
import Canon.RingTheory.FormalGroup.TateModule
import Mathlib.LinearAlgebra.TensorProduct.Pi

open Polynomial TensorProduct
noncomputable section

namespace FilteredPhiRNModule

variable {K₀ : Type*} [Field K₀]

/-- `Δ` with `K₀` acting through `τ`: `a · d = τ(a) d`. For `τ = σ^{-m}`, `K ⊗_{K₀} Twist τ Δ` is
`Δ_{K,m} = K φ^{-m} ⊗_{K₀} Δ`, and `Twist τ Δ` is the summand `φ^m ⊗ Δ` of `ℚ_p[φ] ⊗ Δ`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.25.
Catalogue: nt-def-filtered-r-n-module-over-k. -/
def Twist (_τ : K₀ ≃+* K₀) (Δ : Type*) : Type _ := Δ

/-- The additive group of `Twist τ Δ`, that of `Δ`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.25.
Catalogue: nt-def-filtered-r-n-module-over-k. -/
instance (τ : K₀ ≃+* K₀) (Δ : Type*) [AddCommGroup Δ] : AddCommGroup (Twist τ Δ) :=
  inferInstanceAs (AddCommGroup Δ)

/-- The twisted `K₀`-structure `a · d = τ(a) d` on `Twist τ Δ`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.25.
Catalogue: nt-def-filtered-r-n-module-over-k. -/
instance (τ : K₀ ≃+* K₀) (Δ : Type*) [AddCommGroup Δ] [Module K₀ Δ] : Module K₀ (Twist τ Δ) :=
  Module.compHom (M := Δ) (τ : K₀ →+* K₀)

/-- The twisted action is `a · d = τ(a) d`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.25.
Catalogue: nt-def-filtered-r-n-module-over-k. -/
@[simp] lemma Twist.smul_def (τ : K₀ ≃+* K₀) {Δ : Type*} [AddCommGroup Δ] [Module K₀ Δ] (a : K₀)
    (d : Twist τ Δ) : a • d = (τ a • @id Δ d : Δ) := rfl

/-- A `K₀`-linear `f : Δ → Δ` acting on `Twist τ Δ` (still `K₀`-linear).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Exercise 7.26.
Catalogue: nt-con-associating-a-filtered-n-module-to-a-filtered-r-n-module. -/
def Twist.mapLinear {τ : K₀ ≃+* K₀} {Δ : Type*} [AddCommGroup Δ] [Module K₀ Δ] (f : Δ →ₗ[K₀] Δ) :
    Twist τ Δ →ₗ[K₀] Twist τ Δ where
  toFun := f
  map_add' := f.map_add
  map_smul' a d := f.map_smul (τ a) d

/-- The `K₀`-space `D = ℚ_p[φ] ⊗_{ℚ_p[φ^r]} Δ = ⊕_{m<r} φ^m ⊗ Δ`, slot `m` being `Δ` twisted by
`σ^{-m}` (`a (φ^m ⊗ d) = φ^m ⊗ σ^{-m}(a) d`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Exercise 7.26.
Catalogue: nt-con-associating-a-filtered-n-module-to-a-filtered-r-n-module. -/
abbrev Induced (σ : K₀ ≃+* K₀) (r : ℕ) (Δ : Type*) : Type _ :=
  (m : Fin r) → Twist (σ⁻¹ ^ (m : ℕ)) Δ

end FilteredPhiRNModule

open FilteredPhiRNModule

variable (p : ℕ) [Fact p.Prime]

/-- A filtered `(φ^r, N)`-module over `K`: a `K₀`-space `Δ`, a `σ^r`-semilinear `φ_r`, a
`K₀`-linear `N` with `N φ_r = p^r φ_r N`, and for `m = 0, …, r − 1` a decreasing, exhaustive,
separated filtration of `Δ_{K,m} = K φ^{-m} ⊗_{K₀} Δ` by `K`-subspaces. `σ` is the (bijective)
Frobenius of `K₀`; `r = 0` leaves no filtration.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.25.
Catalogue: nt-def-filtered-r-n-module-over-k. -/
structure FilteredPhiRNModule {K₀ : Type*} [Field K₀] (σ : K₀ ≃+* K₀) (r : ℕ) (K : Type*) [Field K]
    [Algebra K₀ K] (Δ : Type*) [AddCommGroup Δ] [Module K₀ Δ] where
  /-- The `σ^r`-semilinear `φ_r`. -/
  phiR : Δ →ₛₗ[((σ ^ r : K₀ ≃+* K₀) : K₀ →+* K₀)] Δ
  /-- The monodromy `N`. -/
  monodromy : Δ →ₗ[K₀] Δ
  monodromy_phiR : ∀ d, monodromy (phiR d) = p ^ r • phiR (monodromy d)
  /-- `Fil^i Δ_{K,m}`. -/
  fil : (m : Fin r) → ℤ → Submodule K (K ⊗[K₀] Twist (σ⁻¹ ^ (m : ℕ)) Δ)
  fil_antitone : ∀ m, Antitone (fil m)
  iSup_fil : ∀ m, ⨆ i, fil m i = ⊤
  iInf_fil : ∀ m, ⨅ i, fil m i = ⊥

namespace FilteredPhiRNModule

variable {p} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {r : ℕ} {K : Type*} [Field K] [Algebra K₀ K]
  {Δ : Type*} [AddCommGroup Δ] [Module K₀ Δ] (M : FilteredPhiRNModule p σ r K Δ)

/-- `φ` on `D = ⊕ φ^m ⊗ Δ`: `φ^m ⊗ d ↦ φ^{m+1} ⊗ d` for `m < r − 1`, `φ^{r−1} ⊗ d ↦ 1 ⊗ φ_r d`;
`σ`-semilinear.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Exercise 7.26.
Catalogue: nt-con-associating-a-filtered-n-module-to-a-filtered-r-n-module. -/
def inducedPhi : Induced σ r Δ →ₛₗ[(σ : K₀ →+* K₀)] Induced σ r Δ where
  toFun x m := if (m : ℕ) = 0 then M.phiR (x ⟨r - 1, by have := m.isLt; omega⟩)
    else x ⟨m - 1, by have := m.isLt; omega⟩
  map_add' x y := funext fun m ↦ by
    by_cases h : (m : ℕ) = 0
    · simp only [Pi.add_apply, h, ↓reduceIte]; exact map_add M.phiR _ _
    · simp only [Pi.add_apply, h, ↓reduceIte]; rfl
  map_smul' a x := funext fun m ↦ by
    by_cases h : (m : ℕ) = 0
    · simp only [Pi.smul_apply, h, ↓reduceIte]
      have hr : (σ ^ r) ((σ⁻¹ ^ (r - 1)) a) = (σ⁻¹ ^ (m : ℕ)) (σ a) := by
        obtain ⟨k, hk⟩ : ∃ k, r = k + 1 := ⟨r - 1, by have := m.isLt; omega⟩
        rw [h, pow_zero, hk, Nat.add_sub_cancel, ← RingAut.mul_apply, pow_succ', mul_assoc,
          inv_pow, mul_inv_cancel, mul_one, RingAut.one_apply]
      change M.phiR (@HSMul.hSMul K₀ Δ Δ _ ((σ⁻¹ ^ (r - 1)) a) (x ⟨r - 1, _⟩)) =
        @HSMul.hSMul K₀ Δ Δ _ ((σ⁻¹ ^ (m : ℕ)) (σ a)) (M.phiR (x ⟨r - 1, _⟩))
      refine (M.phiR.map_smulₛₗ ((σ⁻¹ ^ (r - 1)) a) (x ⟨r - 1, _⟩)).trans ?_
      rw [RingEquiv.coe_toRingHom, hr]
    · simp only [Pi.smul_apply, h, ↓reduceIte]
      have hm : (σ⁻¹ ^ ((m : ℕ) - 1)) a = (σ⁻¹ ^ (m : ℕ)) (σ a) := by
        obtain ⟨k, hk⟩ : ∃ k, (m : ℕ) = k + 1 := ⟨m - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel, ← RingAut.mul_apply, pow_succ, mul_assoc, inv_mul_cancel,
          mul_one]
      change @HSMul.hSMul K₀ Δ Δ _ ((σ⁻¹ ^ ((m : ℕ) - 1)) a) (x ⟨m - 1, _⟩) =
        @HSMul.hSMul K₀ Δ Δ _ ((σ⁻¹ ^ (m : ℕ)) (σ a)) (x ⟨m - 1, _⟩)
      rw [hm]

/-- `N` on `D = ⊕ φ^m ⊗ Δ`: `N(φ^m ⊗ d) = p^m φ^m ⊗ N d` (from `N φ = p φ N`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Exercise 7.26.
Catalogue: nt-con-associating-a-filtered-n-module-to-a-filtered-r-n-module. -/
def inducedMonodromy : Induced σ r Δ →ₗ[K₀] Induced σ r Δ :=
  LinearMap.pi fun m ↦ p ^ (m : ℕ) • (Twist.mapLinear M.monodromy).comp (LinearMap.proj m)

/-- The filtration of `D_K = K ⊗_{K₀} D = ⊕_m Δ_{K,m}`: `Fil^i D_K = ⊕_m Fil^i Δ_{K,m}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Exercise 7.26.
Catalogue: nt-con-associating-a-filtered-n-module-to-a-filtered-r-n-module. -/
def inducedFil (i : ℤ) : Submodule K (K ⊗[K₀] Induced σ r Δ) :=
  (Submodule.pi Set.univ fun m ↦ M.fil m i).comap
    (TensorProduct.piRight K₀ K K fun m : Fin r ↦ Twist (σ⁻¹ ^ (m : ℕ)) Δ).toLinearMap

end FilteredPhiRNModule

namespace PAdicHodge

section Rep

variable (Kbar : Type*) [Field Kbar] [Algebra ℚ_[p] Kbar] (G : Type) [Group G] [TopologicalSpace G]
  [MulSemiringAction G Kbar] [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar]

/-- A `ℚ_{p^r}`-representation of `G = G_K`: a continuous `p`-adic representation `V` with a
`ℚ_{p^r}`-vector-space structure (`ℚ_{p^r} ⊆ K̄`, a `ℚ_p`-algebra map into `End_{ℚ_p}(V)`) for
which `G` acts semilinearly: `g(λ v) = g(λ) g(v)`; `dim_{ℚ_p} V = r dim_{ℚ_{p^r}} V`. As for
upstream `HasUnramifiedStructure`, `K̄` is algebraically closed (so `[ℚ_{p^r} : ℚ_p] = r`) and `G`
acts `ℚ_p`-linearly on `K̄` (so `G` stabilises `ℚ_{p^r}`). It is de Rham (semi-stable, crystalline)
if `toFDRep` is.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, Definition 7.23.
Catalogue: nt-def-qpr-representation-of-gk. -/
structure UnramifiedRep [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar] (r : ℕ) where
  /-- The underlying `p`-adic representation. -/
  toFDRep : FDRep ℚ_[p] G
  /-- The `ℚ_{p^r}`-structure. -/
  scalar : UnramifiedExt p Kbar r →ₐ[ℚ_[p]] Module.End ℚ_[p] toFDRep
  semilinear : ∀ (g : G) (a b : UnramifiedExt p Kbar r), (b : Kbar) = g • (a : Kbar) →
    toFDRep.ρ g * scalar a = scalar b * toFDRep.ρ g
  continuous : IsContinuousRep p toFDRep

/-- `V(r) = V_p(LT)`, `LT` the Lubin–Tate formal `A`-module for `π = ±p`: a `ℚ_{p^r}`-representation
with a bijection onto the rational Tate module `V(LT) ⊆ (LT(K̄))^ℕ` carrying `+`, the action of `A`
and that of `G` to `+_F`, `[a]_F` and `g` coordinatewise (upstream `V(F)` has no vector-space
structure yet, so it is transported). The valuation of `K̄` extends that of `ℚ_p`;
`A = 𝒪_{ℚ_{p^r}}`: `A ↪ ℚ_{p^r}` with image `{x | v(x) ≤ 1}` (the integral closure of `ℤ_p`, as
`v` restricts to the unique extension of `v_p` to `ℚ_{p^r}`); and `A → 𝒪_K̄` and `A → ℚ_{p^r} ⊆ K̄`
agree in `K̄`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, Examples (2).
Catalogue: nt-con-the-qpr-representation-v-r-attached-to-a-lubin-tate-formal-g. -/
structure LubinTateRep (r : ℕ) (A : Type*) [CommRing A] (π : A) [Valued Kbar NNReal]
    [Algebra A (Valued.integer Kbar)] [Algebra A (UnramifiedExt p Kbar r)]
    extends UnramifiedRep p Kbar G r where
  /-- The valuation of `K̄` extends the `p`-adic one. -/
  valuation_extends : ∀ x : ℚ_[p], Valued.v (algebraMap ℚ_[p] Kbar x) = ‖x‖₊
  algebraMap_injective : Function.Injective (algebraMap A (UnramifiedExt p Kbar r))
  /-- `A` is the ring of integers of `ℚ_{p^r}`. -/
  mem_range_iff : ∀ x : UnramifiedExt p Kbar r,
    x ∈ Set.range (algebraMap A (UnramifiedExt p Kbar r)) ↔ Valued.v (x : Kbar) ≤ 1
  /-- The two maps `A → K̄` agree. -/
  algebraMap_compat : ∀ a : A,
    ((algebraMap A (Valued.integer Kbar) a : Valued.integer Kbar) : Kbar) =
      (algebraMap A (UnramifiedExt p Kbar r) a : Kbar)
  uniformizer : π = p ∨ π = -p
  /-- The Lubin–Tate formal module. -/
  lt : LubinTateModule A π
  /-- `V(r) ≅ V_p(LT)`. -/
  equiv : toFDRep ≃ lt.law.toFormalGroup.rationalTateModule Kbar p
  equiv_add : ∀ v w n, ((equiv (v + w)).1 n).val =
    lt.law.toFormalGroup.evalAdd ((equiv v).1 n).val ((equiv w).1 n).val
  equiv_smul : ∀ (a : A) v n, ((equiv (scalar (algebraMap A _ a) v)).1 n).val =
    lt.evalSMul Kbar a ((equiv v).1 n).val
  equiv_act : ∀ (g : G) v n,
    (((equiv (toFDRep.ρ g v)).1 n).val : Kbar) = g • (((equiv v).1 n).val : Kbar)

end Rep

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K] {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris]
  [Algebra ℚ_[p] BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR]
  [Algebra K Kbar] [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar] [TopologicalSpace G]
  (P : PeriodData p K₀ K Kbar G Bcris BdR)

/-- `Δ` is admissible: the associated `D = ℚ_p[φ] ⊗_{ℚ_p[φ^r]} Δ` is an admissible filtered
`(φ, N)`-module (upstream `FilteredPhiNModule.IsAdmissible`): `σ` is the Frobenius of `P`, and
there are a semi-stable `V` and `e : D_st(V) ≃ D` carrying `φ ⊗ 1`, `N ⊗ 1`, `Fil` to `φ`, `N`,
`Fil`. The source has `r ≥ 1`; for `r = 0`, `D = 0` and every `Δ` with `σ` the Frobenius of `P` is
admissible (through the zero representation).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-def-admissible-filtered-r-n-module. -/
def _root_.FilteredPhiRNModule.IsAdmissible (v : KbarValuation p Kbar)
    (log : GaloisLogarithm p Kbar G) {σ : K₀ ≃+* K₀} {r : ℕ} {Δ : Type*} [AddCommGroup Δ]
    [Module K₀ Δ] (M : FilteredPhiRNModule p σ r K Δ) : Prop :=
  (σ : K₀ →+* K₀) = P.sigma ∧ ∃ (V : FDRep ℚ_[p] G) (_ : repSt p P V)
    (e : PeriodData.invariants p (P.bstAction p) V.ρ ≃ₗ[K₀] Induced σ r Δ),
    (∀ x, (e.symm (FilteredPhiRNModule.inducedPhi M (e x))).1 =
      bstTensorFrobenius (K₀ := K₀) (V := V) p P x.1) ∧
    (∀ x, (e.symm (FilteredPhiRNModule.inducedMonodromy M (e x))).1 =
      bstTensorMonodromy (K₀ := K₀) (V := V) p v x.1) ∧
    ∀ i, (dstFil p P log V.ρ i).map (e.toLinearMap.baseChange K) =
      FilteredPhiRNModule.inducedFil M i

variable {r : ℕ} [SMulCommClass G ℚ_[p] Kbar] [IsAlgClosed Kbar]
  (ι : UnramifiedExt p Kbar r →ₐ[ℚ_[p]] Bcris)

/-- `D_{st,r}(V) = (B_st ⊗_{ℚ_{p^r}} V)^G ⊆ D_st(V)`, for `ι : ℚ_{p^r} → B_cris` (`ℚ_{p^r} ⊆ P₀`,
compatible with `K̄ → B_dR`): the `x ∈ D_st(V)` with `(ι(a) ⊗ 1) x = (1 ⊗ a) x` for `a ∈ ℚ_{p^r}`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-con-the-functor-dst-r-for-qpr-representations. -/
def dstR (_hι : ∀ a, algebraMap Bcris BdR (ι a) = algebraMap Kbar BdR a)
    (V : UnramifiedRep p Kbar G r) : Submodule K₀ (Bst Bcris ⊗[ℚ_[p]] V.toFDRep) :=
  PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ ⊓ ⨅ a, LinearMap.eqLocus
    (AlgebraTensorModule.map (LinearMap.mulLeft K₀ (C (ι a) : Bst Bcris)) LinearMap.id)
    (AlgebraTensorModule.map (LinearMap.id : Bst Bcris →ₗ[K₀] Bst Bcris) (V.scalar a))

/-- `φ^n ⊗ 1` on `D_st(V)`, `σ^n`-semilinear (`φ^m d` lies in the `m`-th summand).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-con-the-filtered-r-n-module-structure-on-dst-r-v-for-semi-stable. -/
def dstFrobeniusPow {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (ρ : Representation ℚ_[p] G V)
    (n : ℕ) : PeriodData.invariants p (P.bstAction p) ρ →ₛₗ[P.sigma ^ n]
      PeriodData.invariants p (P.bstAction p) ρ where
  toFun := (dstFrobenius p P ρ)^[n]
  map_add' := iterate_map_add (dstFrobenius p P ρ) n
  map_smul' c x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smulₛₗ, Function.iterate_succ_apply',
        RingHom.coe_pow, RingHom.coe_pow, Function.iterate_succ_apply']

variable {ι} {hι : ∀ a, algebraMap Bcris BdR (ι a) = algebraMap Kbar BdR a}
  {V : UnramifiedRep p Kbar G r}

/-- `N` on `D_{st,r}(V)`: the restriction of `N ⊗ 1` of `D_st(V)` (`N` is `B_cris`-linear).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-con-the-filtered-r-n-module-structure-on-dst-r-v-for-semi-stable. -/
def dstRMonodromy (v : KbarValuation p Kbar) :
    dstR p P ι hι V →ₗ[K₀] dstR p P ι hι V :=
  (AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
    (LinearMap.id : V.toFDRep →ₗ[ℚ_[p]] V.toFDRep)).restrict fun x hx ↦ by
    refine Submodule.mem_inf.2 ⟨(dstMonodromy p P v V.toFDRep.ρ ⟨x, (Submodule.mem_inf.1 hx).1⟩).2,
      Submodule.mem_iInf _ |>.2 fun a ↦ ?_⟩
    have hd := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 hx).2 a
    simp only [LinearMap.mem_eqLocus] at hd ⊢
    have hc : LinearMap.mulLeft K₀ (C (ι a) : Bst Bcris) ∘ₗ
        (Bst.monodromy p v).restrictScalars K₀ =
        ((Bst.monodromy p v).restrictScalars K₀) ∘ₗ LinearMap.mulLeft K₀ (C (ι a)) :=
      LinearMap.ext fun b ↦ by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.coe_restrictScalars,
          ← smul_eq_C_mul, map_smul]
    have hf : AlgebraTensorModule.map (LinearMap.mulLeft K₀ (C (ι a) : Bst Bcris))
        (LinearMap.id : V.toFDRep →ₗ[ℚ_[p]] V.toFDRep) ∘ₗ
        AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀) LinearMap.id =
        AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀) LinearMap.id ∘ₗ
        AlgebraTensorModule.map (LinearMap.mulLeft K₀ (C (ι a) : Bst Bcris)) LinearMap.id := by
      rw [← AlgebraTensorModule.map_comp, ← AlgebraTensorModule.map_comp, hc]
    have hg : AlgebraTensorModule.map (LinearMap.id : Bst Bcris →ₗ[K₀] Bst Bcris) (V.scalar a) ∘ₗ
        AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀) LinearMap.id =
        AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀) LinearMap.id ∘ₗ
        AlgebraTensorModule.map LinearMap.id (V.scalar a) := by
      rw [← AlgebraTensorModule.map_comp, ← AlgebraTensorModule.map_comp, LinearMap.id_comp,
        LinearMap.comp_id, LinearMap.id_comp, LinearMap.comp_id]
    rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply, hd, ← LinearMap.comp_apply, ← hg]
    rfl

/-- `φ_r = φ^r ⊗ 1` on `D_{st,r}(V)`, `σ^r`-semilinear: `φ^r` preserves `D_{st,r}(V)` as
`φ^r` fixes `ι(ℚ_{p^r})` (`hφ`; `φ|_{ℚ_{p^r}} = σ` has order `r`).
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-con-the-filtered-r-n-module-structure-on-dst-r-v-for-semi-stable. -/
def dstRFrobenius (hφ : ∀ a, P.frobenius^[r] (ι a) = ι a) :
    dstR p P ι hι V →ₛₗ[P.sigma ^ r] dstR p P ι hι V where
  toFun x := ⟨(dstFrobeniusPow p P V.toFDRep.ρ r ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩).1, by
    refine Submodule.mem_inf.2 ⟨(dstFrobeniusPow p P V.toFDRep.ρ r _).2,
      (Submodule.mem_iInf _).2 fun a ↦ ?_⟩
    have hx := (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 x.2).2 a
    rw [LinearMap.mem_eqLocus] at hx ⊢
    have hF : ∀ n (z : PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ),
        ((dstFrobenius p P V.toFDRep.ρ)^[n] z).1 =
          ((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep)^[n] z.1 := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        rfl
    have hC : ∀ c, P.bstFrobenius p (C c) = C (P.frobenius c) := fun c ↦ by
      simp only [PeriodData.bstFrobenius, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
        coe_mapAlgHom, Function.comp_apply, map_C, RingHom.coe_coe, aeval_C, algebraMap_eq]
    have hf : ∀ n c y, ((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep)^[n]
        (AlgebraTensorModule.map (LinearMap.mulLeft K₀ (C c : Bst Bcris))
          (LinearMap.id : V.toFDRep →ₗ[ℚ_[p]] V.toFDRep) y) =
        AlgebraTensorModule.map (LinearMap.mulLeft K₀ (C (P.frobenius^[n] c) : Bst Bcris))
          (LinearMap.id : V.toFDRep →ₗ[ℚ_[p]] V.toFDRep)
          (((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep)^[n] y) := by
      intro n
      induction n with
      | zero => intro c y; rfl
      | succ n ih =>
        intro c y
        simp only [Function.iterate_succ_apply', ih]
        generalize P.frobenius^[n] c = c'
        generalize ((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep)^[n] y = z
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b w =>
          simp only [AlgebraTensorModule.map_tmul, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
            AlgHom.toLinearMap_apply, map_mul, hC, LinearMap.id_coe, id_eq]
        | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    have hg : Function.Commute ((P.bstFrobenius p).toLinearMap.rTensor V.toFDRep)
        (AlgebraTensorModule.map (LinearMap.id : Bst Bcris →ₗ[K₀] Bst Bcris) (V.scalar a)) :=
      fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b w =>
          simp only [AlgebraTensorModule.map_tmul, LinearMap.rTensor_tmul, LinearMap.id_coe, id_eq]
        | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    change AlgebraTensorModule.map _ _ ((dstFrobenius p P V.toFDRep.ρ)^[r] _).1 =
      AlgebraTensorModule.map _ _ ((dstFrobenius p P V.toFDRep.ρ)^[r] _).1
    rw [hF]
    conv_lhs => rw [← hφ a]
    rw [← hf r (ι a) x.1, hx]
    exact (hg.iterate_left r) x.1⟩
  map_add' x y := Subtype.ext (congrArg Subtype.val
    (map_add (dstFrobeniusPow p P V.toFDRep.ρ r) ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩
      ⟨y.1, (Submodule.mem_inf.1 y.2).1⟩) :)
  map_smul' c x := Subtype.ext (congrArg Subtype.val
    (map_smulₛₗ (dstFrobeniusPow p P V.toFDRep.ρ r) c ⟨x.1, (Submodule.mem_inf.1 x.2).1⟩) :)

variable (σ : K₀ ≃+* K₀) (hσ : ∀ a, σ a = P.sigma a)

/-- The `K₀`-linear `Δ⁽ᵐ⁾ → K ⊗_{K₀} D_st(V)`, `d ↦ 1 ⊗ φ^m d` (`Δ = D_{st,r}(V)`, `Δ⁽ᵐ⁾` its
`σ^{-m}`-twist); its `K`-linear extension identifies `Δ_{K,m}` with
`K φ^m(Δ) = (B_dR σ^{-m} ⊗ V)^G`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-con-the-filtered-r-n-module-structure-on-dst-r-v-for-semi-stable. -/
def dstRTwistMap (m : ℕ) : Twist (σ⁻¹ ^ m) (dstR p P ι hι V) →ₗ[K₀]
    K ⊗[K₀] PeriodData.invariants p (P.bstAction p) V.toFDRep.ρ where
  toFun d := (1 : K) ⊗ₜ dstFrobeniusPow p P V.toFDRep.ρ m
    ⟨(@id (dstR p P ι hι V) d).1, (Submodule.mem_inf.1 (@id (dstR p P ι hι V) d).2).1⟩
  map_add' d e := by rw [← tmul_add, ← map_add]; rfl
  map_smul' a d := by
    have h1 : (P.sigma ^ m) ((σ⁻¹ ^ m) a) = a := by
      rw [RingHom.coe_pow, show ⇑P.sigma = ⇑σ from funext fun b ↦ (hσ b).symm, ← RingAut.coe_pow,
        ← RingAut.mul_apply, inv_pow, mul_inv_cancel, RingAut.one_apply]
    rw [RingHom.id_apply, ← tmul_smul]
    congr 1
    conv_rhs => rw [← h1]
    rw [← map_smulₛₗ]
    rfl

/-- `Fil^i Δ_{K,m}` on `Δ = D_{st,r}(V)`, `m < r`: the preimage of `Fil^i (K ⊗ D_st(V))` (from
`Fil^i B_dR`, upstream `dstFil`) under `k ⊗ d ↦ k ⊗ φ^m d`, i.e. induced by `B_dR σ^{-m} ⊗ V`.
See more: Fontaine–Ouyang, *Theory of p-adic Galois representations*, §7.2.8, unnumbered.
Catalogue: nt-con-the-filtered-r-n-module-structure-on-dst-r-v-for-semi-stable. -/
def dstRFil (log : GaloisLogarithm p Kbar G) (m : Fin r) (i : ℤ) :
    Submodule K (K ⊗[K₀] Twist (σ⁻¹ ^ (m : ℕ)) (dstR p P ι hι V)) :=
  (dstFil p P log V.toFDRep.ρ i).comap ((dstRTwistMap p P σ hσ m).liftBaseChange K)

end PAdicHodge
