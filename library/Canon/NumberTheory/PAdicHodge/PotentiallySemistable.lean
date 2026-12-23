import Canon.NumberTheory.PAdicHodge.SemistableComparison
import Mathlib.Topology.Algebra.OpenSubgroup

open Polynomial TensorProduct CategoryTheory
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

section Relative

variable {G : Type} [Group G] {K₀ B V : Type*} [Field K₀] [CommRing B] [Algebra K₀ B]
  [Algebra ℚ_[p] B] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ B] [AddCommGroup V] [Module ℚ_[p] V]

/-- `B^{G_L}`, the elements of `B` fixed by the subgroup `H = G_L` (`L₀` for `B_cris`, `B_st`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.3.
Catalogue: nt-con-relative-period-functors-d-dr-l-d-cris-l-d-st-l-for-a-finite. -/
def fixedSubalgebra (act : G → B →ₐ[K₀] B) (H : Subgroup G) : Subalgebra K₀ B where
  carrier := {b | ∀ h ∈ H, act h b = b}
  mul_mem' {a b} ha hb h hh := by rw [map_mul, ha h hh, hb h hh]
  add_mem' {a b} ha hb h hh := by rw [map_add, ha h hh, hb h hh]
  algebraMap_mem' a h _ := (act h).commutes a

/-- `D_{B,L}(V) = (B ⊗_{ℚ_p} V)^{G_L}`, a `B^{G_L}`-module (`D_st,L`, `D_cris,L`, `D_dR,L` for
`B_st`, `B_cris`, `B_dR`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.3.
Catalogue: nt-con-relative-period-functors-d-dr-l-d-cris-l-d-st-l-for-a-finite. -/
def relInvariants (act : G → B →ₐ[K₀] B) (H : Subgroup G) (ρ : Representation ℚ_[p] G V) :
    Submodule (fixedSubalgebra act H) (B ⊗[ℚ_[p]] V) where
  carrier := {x | ∀ h ∈ H, AlgebraTensorModule.map (act h).toLinearMap (ρ h) x = x}
  add_mem' {x y} hx hy h hh := by rw [map_add, hx h hh, hy h hh]
  zero_mem' h _ := map_zero _
  smul_mem' s {x} hx h hh := by
    have key : ∀ y : B ⊗[ℚ_[p]] V, AlgebraTensorModule.map (act h).toLinearMap (ρ h)
        ((s : B) • y) = (s : B) • AlgebraTensorModule.map (act h).toLinearMap (ρ h) y :=
      fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul b w =>
          simp only [smul_tmul', AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
            smul_eq_mul, map_mul, s.2 h hh]
        | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    rw [Subalgebra.smul_def, key, hx h hh]

variable [TopologicalSpace G]

/-- `P₀ = ⋃_L B^{G_L}`: the elements of `B` fixed by some open subgroup of `G`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.4.
Catalogue: nt-con-the-direct-limit-potentially-semi-stable-period-functor-d-ps. -/
def smoothSubalgebra (act : G → B →ₐ[K₀] B) : Subalgebra K₀ B where
  carrier := {b | ∃ U : OpenSubgroup G, ∀ h ∈ U, act h b = b}
  mul_mem' {a b} := fun ⟨U, hU⟩ ⟨W, hW⟩ ↦ ⟨U ⊓ W, fun h hh ↦ by
    rw [map_mul, hU h (OpenSubgroup.mem_inf.1 hh).1, hW h (OpenSubgroup.mem_inf.1 hh).2]⟩
  add_mem' {a b} := fun ⟨U, hU⟩ ⟨W, hW⟩ ↦ ⟨U ⊓ W, fun h hh ↦ by
    rw [map_add, hU h (OpenSubgroup.mem_inf.1 hh).1, hW h (OpenSubgroup.mem_inf.1 hh).2]⟩
  algebraMap_mem' a := ⟨⊤, fun h _ ↦ (act h).commutes a⟩

/-- `lim.ind._L D_{B,L}(V)`, realised as `⋃_L (B ⊗ V)^{G_L} ⊆ B ⊗ V` (the transition maps are the
inclusions), a `P₀`-module (`D_pst` for `B_st`, `D_pcris` for `B_cris`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.4.
Catalogue: nt-con-the-direct-limit-potentially-semi-stable-period-functor-d-ps. -/
def smoothVectors (act : G → B →ₐ[K₀] B) (ρ : Representation ℚ_[p] G V) :
    Submodule (smoothSubalgebra act) (B ⊗[ℚ_[p]] V) where
  carrier := {x | ∃ U : OpenSubgroup G, ∀ h ∈ U,
    AlgebraTensorModule.map (act h).toLinearMap (ρ h) x = x}
  add_mem' {x y} := fun ⟨U, hU⟩ ⟨W, hW⟩ ↦ ⟨U ⊓ W, fun h hh ↦ by
    rw [map_add, hU h (OpenSubgroup.mem_inf.1 hh).1, hW h (OpenSubgroup.mem_inf.1 hh).2]⟩
  zero_mem' := ⟨⊤, fun _ _ ↦ map_zero _⟩
  smul_mem' s {x} := fun ⟨W, hW⟩ ↦ by
    obtain ⟨U, hU⟩ := s.2
    refine ⟨U ⊓ W, fun h hh ↦ ?_⟩
    have key : ∀ y : B ⊗[ℚ_[p]] V, AlgebraTensorModule.map (act h).toLinearMap (ρ h)
        ((s : B) • y) = (s : B) • AlgebraTensorModule.map (act h).toLinearMap (ρ h) y :=
      fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul b w =>
          simp only [smul_tmul', AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
            smul_eq_mul, map_mul, hU h (OpenSubgroup.mem_inf.1 hh).1]
        | add y z hy hz => simp only [smul_add, map_add, hy, hz]
    rw [Subalgebra.smul_def, key, hW h (OpenSubgroup.mem_inf.1 hh).2]

end Relative

variable {Kbar : Type*} [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] {Bcris : Type*}
  [CommRing Bcris] [Algebra ℚ_[p] Bcris] {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris]
  [Algebra K₀ K] {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR] [Algebra K BdR] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR]
  [IsScalarTower K₀ Bcris BdR] [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {V : Type*}
  [AddCommGroup V] [Module ℚ_[p] V] [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K]
  [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR] [Algebra K Kbar]
  [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar]

/-- `g ∈ G` on `B_dR` as a `K₀`-algebra map (it extends `g` on `B_cris`); `D_dR,L` is
`relInvariants` for it.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.3.
Catalogue: nt-con-relative-period-functors-d-dr-l-d-cris-l-d-st-l-for-a-finite. -/
def PeriodData.actDRAlgHom (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) : BdR →ₐ[K₀] BdR :=
  { P.actDR g with
    commutes' := fun a ↦ by
      change P.actDR g (algebraMap K₀ BdR a) = algebraMap K₀ BdR a
      rw [IsScalarTower.algebraMap_apply K₀ Bcris BdR, P.actDR_algebraMap_bcris,
        (P.act g).commutes] }

/-- For `V` semi-stable and `(v, log)` chosen, the monodromy `N` of `D_dR(V) = θ(K ⊗_{K₀} D_st(V))`,
`θ = (ι_log ⊗ 1)_K` (injective for `V` semi-stable): `N = θ (N_v ⊗ 1)_K θ⁻¹`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.4, unnumbered.
Catalogue: nt-con-monodromy-operator-and-k0-structure-on-d-dr-v-for-a-semi-sta. -/
def ddrMonodromy (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (log : GaloisLogarithm p Kbar G) (ρ : Representation ℚ_[p] G V)
    (hθ : Function.Injective ((dstToDeRham p P log ρ).liftBaseChange K)) :
    LinearMap.range ((dstToDeRham p P log ρ).liftBaseChange K) →ₗ[K]
      LinearMap.range ((dstToDeRham p P log ρ).liftBaseChange K) :=
  (LinearEquiv.ofInjective _ hθ).toLinearMap ∘ₗ (dstMonodromy p P v ρ).baseChange K ∘ₗ
    (LinearEquiv.ofInjective _ hθ).symm.toLinearMap

/-- See more: Fontaine, *Représentations p-adiques semi-stables*, §5.2.4, unnumbered.
Catalogue: nt-con-monodromy-operator-and-k0-structure-on-d-dr-v-for-a-semi-sta. -/
def ddrFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR) (log : GaloisLogarithm p Kbar G)
    (ρ : Representation ℚ_[p] G V) (hι : Function.Injective (dstToDeRham p P log ρ)) :
    LinearMap.range (dstToDeRham p P log ρ) →ₛₗ[P.sigma] LinearMap.range (dstToDeRham p P log ρ) :=
  (LinearEquiv.ofInjective _ hι).toLinearMap.comp
    ((dstFrobenius p P ρ).comp (LinearEquiv.ofInjective _ hι).symm.toLinearMap)

variable [TopologicalSpace G]

/-- `V` is semi-stable over `L` (`V ∈ Rep^{st,L}`): continuous, `dim_{L₀} D_st,L(V) = dim V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.8(ii).
Catalogue: nt-def-admissible-object-of-ml-n-relative-to-a-fixed-galois-extensi. -/
def IsSemistableOver (P : PeriodData p K₀ K Kbar G Bcris BdR) (H : Subgroup G)
    (W : FDRep ℚ_[p] G) : Prop :=
  IsContinuousRep p W ∧ Module.finrank (fixedSubalgebra (P.bstAction p) H)
    (relInvariants p (P.bstAction p) H W.ρ) = Module.finrank ℚ_[p] W

/-- `V` has good reduction over `L`: continuous, `dim_{L₀} D_cris,L(V) = dim V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.8(iii).
Catalogue: nt-def-potentially-crystalline-representation. -/
def HasGoodReductionOver (P : PeriodData p K₀ K Kbar G Bcris BdR) (H : Subgroup G)
    (W : FDRep ℚ_[p] G) : Prop :=
  IsContinuousRep p W ∧
    Module.finrank (fixedSubalgebra P.act H) (relInvariants p P.act H W.ρ) = Module.finrank ℚ_[p] W

/-- `V` is potentially crystalline: continuous, `dim_{P₀} D_pcris(V) = dim V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.8(iii).
Catalogue: nt-def-potentially-crystalline-representation. -/
def IsPotentiallyCrystalline (P : PeriodData p K₀ K Kbar G Bcris BdR) (W : FDRep ℚ_[p] G) : Prop :=
  IsContinuousRep p W ∧
    Module.finrank (smoothSubalgebra P.act) (smoothVectors p P.act W.ρ) = Module.finrank ℚ_[p] W

/-- `V` is potentially semi-stable: continuous, `dim_{P₀} D_pst(V) = dim V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.1.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.6.
Catalogue: nt-def-potentially-semi-stable-representation.
Catalogue: nt-def-admissible-discrete-n-g-module. -/
def IsPotentiallySemistable (P : PeriodData p K₀ K Kbar G Bcris BdR) (W : FDRep ℚ_[p] G) : Prop :=
  IsContinuousRep p W ∧ Module.finrank (smoothSubalgebra (P.bstAction p))
    (smoothVectors p (P.bstAction p) W.ρ) = Module.finrank ℚ_[p] W

variable {L₀ L D : Type*} [Field L₀] [Field L] [Algebra L₀ L] [Algebra L₀ Bcris] [Algebra L BdR]
  [Algebra L₀ BdR] [IsScalarTower L₀ L BdR] [IsScalarTower L₀ Bcris BdR] {σ : L₀ →+* L₀}
  [RingHomSurjective σ] [MulSemiringAction G L₀] [MulSemiringAction G L]
  {hG : ∀ (g : G) (a : L₀), algebraMap L₀ L (g • a) = g • algebraMap L₀ L a} [AddCommGroup D]
  [Module L₀ D] [Algebra ℚ_[p] L₀] [IsScalarTower ℚ_[p] L₀ Bcris]

/-- `V_st,L(D) = {x ∈ B_st ⊗_{L₀} D | N x = 0, φ x = x, 1 ⊗ x ∈ Fil^0 (B_st ⊗ D)_L}`, `N = N_v ⊗ 1 +
1 ⊗ N`, `φ = φ ⊗ φ`, `Fil^i (B_st)_L = ι_L⁻¹(Fil^i B_dR)`, tensor filtration; `hσ`: `φ` is
`σ`-semilinear on `L₀`, so `σ` fixes `ℚ_p` and `V_st,L(D)` is a `ℚ_p`-subspace. `ι` is any
`B_cris`-embedding; the source's is `ι_log = Bst.logEmbedding p log P.logQuot`. `G` acts by
`vstAction`. `V_pst(D)` is the case `(L₀, L) = (P₀, K̄)`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.5.
Catalogue: nt-con-realization-functors-v-st-l-and-v-pst. -/
def vstRel (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (ι : Bst Bcris →ₐ[Bcris] BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hσ : ∀ a, P.frobenius (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (σ a)) :
    Submodule ℚ_[p] (Bst Bcris ⊗[L₀] D) where
  carrier := {x | (TensorProduct.map ((Bst.monodromy p v).restrictScalars L₀) LinearMap.id +
      TensorProduct.map LinearMap.id M.monodromy :
        Bst Bcris ⊗[L₀] D →ₗ[L₀] Bst Bcris ⊗[L₀] D) x = 0 ∧
    TensorProduct.map ({
      toFun := P.bstFrobenius p
      map_add' := map_add _
      map_smul' := fun a f ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
          Polynomial.algebraMap_apply]
        congr 1
        simp only [PeriodData.bstFrobenius, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
          coe_mapAlgHom, Function.comp_apply, map_C, RingHom.coe_coe, hσ, aeval_C,
          algebraMap_eq] } : Bst Bcris →ₛₗ[σ] Bst Bcris) M.phi x = x ∧
    AlgebraTensorModule.distribBaseChange L₀ L (Bst Bcris) D (1 ⊗ₜ x) ∈
      FilteredPhiNModule.tensorFil (fun i ↦ (Submodule.span L (P.fil i : Set BdR)).comap
        ((ι.restrictScalars L₀).toLinearMap.liftBaseChange L)) M.fil 0}
  add_mem' {x y} hx hy := ⟨by rw [map_add, hx.1, hy.1, add_zero],
    by rw [map_add, hx.2.1, hy.2.1], by rw [tmul_add, map_add]; exact add_mem hx.2.2 hy.2.2⟩
  zero_mem' := ⟨map_zero _, map_zero _, by rw [tmul_zero, map_zero]; exact zero_mem _⟩
  smul_mem' a x hx := by
    have : Nontrivial Bcris := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      obtain ⟨g, hg⟩ := P.cocycle_not_coboundary 0
      exact hg (Subsingleton.elim _ _)
    have hq : σ (algebraMap ℚ_[p] L₀ a) = algebraMap ℚ_[p] L₀ a :=
      (algebraMap L₀ Bcris).injective <| by
        rw [← hσ, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rw [← algebraMap_smul L₀ a x]
    refine ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smulₛₗ, hx.2.1, hq], ?_⟩
    rw [tmul_smul, ← algebraMap_smul L (algebraMap ℚ_[p] L₀ a), map_smul]
    exact Submodule.smul_mem _ _ hx.2.2

/-- The diagonal action `g(b ⊗ d) = g b ⊗ g d` of `g ∈ G` on `B_st ⊗_{L₀} D`, `g`-semilinear over
`L₀`; `hact`: `G` acts on `L₀ ⊆ B_cris` as on `B_cris`. `V_st,L(D)` is stable under it.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.5.
Catalogue: nt-con-realization-functors-v-st-l-and-v-pst. -/
def vstAction (P : PeriodData p K₀ K Kbar G Bcris BdR) (M : FilteredPhiNModule p σ G L hG D)
    (hact : ∀ g a, P.act g (algebraMap L₀ Bcris a) = algebraMap L₀ Bcris (g • a)) (g : G) :
    Bst Bcris ⊗[L₀] D →ₛₗ[MulSemiringAction.toRingHom G L₀ g] Bst Bcris ⊗[L₀] D :=
  TensorProduct.map ({
    toFun := P.bstAction p g
    map_add' := map_add _
    map_smul' := fun a f ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
        Polynomial.algebraMap_apply]
      congr 1
      simp only [PeriodData.bstAction, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
        coe_mapAlgHom, Function.comp_apply, map_C, RingHom.coe_coe, hact, aeval_C,
        algebraMap_eq, MulSemiringAction.toRingHom_apply] } :
      Bst Bcris →ₛₗ[MulSemiringAction.toRingHom G L₀ g] Bst Bcris) (M.act g)

variable [IsScalarTower ℚ_[p] L₀ BdR]

/-- `e : D → B_st ⊗ V` identifies the filtered `(φ, N, G)`-module `D` with `X ⊆ B_st ⊗ V`:
`e` is injective with image `X` and carries `φ`, `N`, `g` to `φ ⊗ 1`, `N_v ⊗ 1`, `g ⊗ g`, and
`Fil^i D_L` is the preimage of `Fil^i B_dR ⊗ V` under `((ι_log ⊗ 1) ∘ e)_L`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.6.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.8(ii).
Catalogue: nt-def-admissible-discrete-n-g-module. -/
def _root_.FilteredPhiNModule.IsPeriodEmbedding (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p σ G L hG D) (W : FDRep ℚ_[p] G) (X : Set (Bst Bcris ⊗[ℚ_[p]] W))
    (e : D →ₗ[L₀] Bst Bcris ⊗[ℚ_[p]] W) : Prop :=
  Function.Injective e ∧ Set.range e = X ∧
    (∀ d, e (M.phi d) = bstTensorFrobenius (V := W) p P (e d)) ∧
    (∀ d, e (M.monodromy d) = bstTensorMonodromy (K₀ := K₀) (V := W) p v (e d)) ∧
    (∀ g d, e (M.act g d) = bstTensorAction p P W.ρ g (e d)) ∧
    ∀ i, M.fil i = (Submodule.span L {x | ∃ b ∈ P.fil i, ∃ w : W, x = b ⊗ₜ[ℚ_[p]] w}).comap
      ((AlgebraTensorModule.map ((Bst.logEmbedding p log P.logQuot).restrictScalars L₀).toLinearMap
        (LinearMap.id : W →ₗ[ℚ_[p]] W) ∘ₗ e).liftBaseChange L)

/-- `D ∈ ML(φ, N)` is admissible (`D ∈ MF^ad_{L/K}(φ, N)`): `L₀ = B_cris^{G_L}`, `L = B_dR^{G_L}`,
`G_L` acts trivially, and `D ≅ D_st,L(V)` for some `V ∈ Rep^{st,L}`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.8(ii).
Catalogue: nt-def-admissible-object-of-ml-n-relative-to-a-fixed-galois-extensi. -/
def _root_.FilteredPhiNModule.IsAdmissibleOver (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G) (H : Subgroup G)
    (M : FilteredPhiNModule p σ G L hG D) : Prop :=
  (∀ b, b ∈ Set.range (algebraMap L₀ Bcris) ↔ b ∈ fixedSubalgebra P.act H) ∧
    (∀ b, b ∈ Set.range (algebraMap L BdR) ↔ b ∈ fixedSubalgebra (P.actDRAlgHom p) H) ∧
    (∀ h ∈ H, ∀ d, M.act h d = d) ∧ ∃ (W : FDRep ℚ_[p] G) (e : D →ₗ[L₀] Bst Bcris ⊗[ℚ_[p]] W),
      IsSemistableOver p P H W ∧
        M.IsPeriodEmbedding p P v log W (relInvariants p (P.bstAction p) H W.ρ) e

/-- A discrete `(φ, N, G)`-module `D` is admissible (`D ∈ MF^ad_{K/K}(φ, N)`): `L₀ = P₀`, `L = K̄`
(inside `B_dR`), `D` is discrete, and `D ≅ D_pst(V)` for some potentially semi-stable `V`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.6.6.
Catalogue: nt-def-admissible-discrete-n-g-module. -/
def _root_.FilteredPhiNModule.IsAdmissibleDiscrete (P : PeriodData p K₀ K Kbar G Bcris BdR)
    (v : KbarValuation p Kbar) (log : GaloisLogarithm p Kbar G)
    (M : FilteredPhiNModule p σ G L hG D) : Prop :=
  (∀ b, b ∈ Set.range (algebraMap L₀ Bcris) ↔ b ∈ smoothSubalgebra P.act) ∧
    (∀ b, b ∈ Set.range (algebraMap L BdR) ↔ b ∈ Set.range (algebraMap Kbar BdR)) ∧
    (∀ d, IsOpen {g : G | M.act g d = d}) ∧
    ∃ (W : FDRep ℚ_[p] G) (e : D →ₗ[L₀] Bst Bcris ⊗[ℚ_[p]] W), IsPotentiallySemistable p P W ∧
      M.IsPeriodEmbedding p P v log W (smoothVectors p (P.bstAction p) W.ρ) e

/-- A `p`-adic realization on a category `𝓜` of (mixed) motives over `K` (not defined in the
source): a functor `M ↦ H_p(M)` to finite-dimensional continuous `ℚ_p`-representations of `G_K`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §6.3.1, unnumbered.
Catalogue: nt-def-p-adic-realization-of-a-motive. -/
structure PAdicRealization (G : Type) [Group G] [TopologicalSpace G] (𝓜 : Type*) [Category 𝓜] where
  /-- `M ↦ H_p(M)`. -/
  functor : 𝓜 ⥤ FDRep ℚ_[p] G
  isContinuous : ∀ M, IsContinuousRep p (functor.obj M)

end PAdicHodge
