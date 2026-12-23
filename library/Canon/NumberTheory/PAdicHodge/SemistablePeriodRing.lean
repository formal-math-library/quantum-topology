import Canon.NumberTheory.PAdicHodge.FilteredPhiNModule
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.Module.ModuleTopology

open Polynomial TensorProduct CategoryTheory
noncomputable section

namespace PAdicHodge

variable (p : ℕ) [Fact p.Prime]

/-- A valuation `v : K̄ → ℚ ∪ {∞}` on a normed `ℚ_p`-algebra `K̄`, with valuation ring
`𝒪_K̄ = {x | ‖x‖ ≤ 1}`; since `‖p‖ < 1` in `K̄`, this forces `v(p) > 0`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
structure KbarValuation (Kbar : Type*) [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] where
  /-- The valuation. -/
  toAddValuation : AddValuation Kbar (WithTop ℚ)
  nonneg_iff : ∀ x, 0 ≤ toAddValuation x ↔ ‖x‖ ≤ 1

/-- A `G`-equivariant `log : K̄^× → K̄` (`log(xy) = log x + log y`, `log(gx) = g log x`) on a normed
`ℚ_p`-algebra `K̄`, equal to `Σ_{n ≥ 1} (−1)^{n+1} (x − 1)^n / n` when `‖x − 1‖ < 1`; `log p` is
free, `log 0` unconstrained.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
structure GaloisLogarithm (Kbar : Type*) [NormedField Kbar] [NormedAlgebra ℚ_[p] Kbar] (G : Type*)
    [Group G] [MulSemiringAction G Kbar] where
  /-- The logarithm. -/
  toFun : Kbar → Kbar
  map_mul : ∀ x y, x ≠ 0 → y ≠ 0 → toFun (x * y) = toFun x + toFun y
  map_smul : ∀ (g : G) x, toFun (g • x) = g • toFun x
  hasSum : ∀ x : Kbar, ‖x - 1‖ < 1 →
    HasSum (fun n : ℕ ↦ (-1 : Kbar) ^ n * (x - 1) ^ (n + 1) / ((n : Kbar) + 1)) (toFun x)

/-- The semi-stable period ring `B_st = B_cris[u]`, `u = log[p̃]`, as a `B_cris`-algebra.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
abbrev Bst (Bcris : Type*) [CommRing Bcris] : Type _ := Bcris[X]

/-- The Exposé II inputs: the `K₀`-linear action of `G` on `B_cris` with `B_cris^G = K₀`, its
Frobenius `φ` (injective, `σ`-semilinear over `K₀`, commuting with `G`), the unit `t = log[ε]` of
`B_cris` (`g t = χ(g) t` for the cyclotomic character `χ`, `φ(t) = p t`), the cocycle
`κ(g) = g(log[p̃]) − log[p̃]` (`= c(g) t`, so `φ(κ(g)) = p κ(g)`; not a coboundary, since
`log[p̃] ∉ B_cris`, so that `B_st^G = K₀`), the action of `G` on `B_dR` (extending those on `B_cris`
and `K̄`) with `B_dR^G = K`, the `G`-invariant valuation `v_dR` of `B_dR`, for which `B_dR` is
complete (`v_dR(t) = 1`, and `v_dR = 0` on `K^×` and `K̄^×`), and `ℓ = log([p̃]/p) ∈ B_dR` with
`v_dR(ℓ) ≥ 1`, `g ℓ = ℓ + κ(g)` and `B_cris[ℓ] ≅ B_st`. The valuation gives `B_dR⁺ = {v_dR ≥ 0}` and
the filtration `Fil^i B_dR = t^i B_dR⁺` (`PeriodData.fil`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
structure PeriodData (K₀ K Kbar : Type*) (G : Type) (Bcris BdR : Type*) [Field K₀] [Field K]
    [NormedField Kbar] [Group G] [MulSemiringAction G Kbar] [CommRing Bcris] [Field BdR]
    [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR]
    [Algebra Kbar BdR] where
  /-- The action of `g ∈ G` on `B_cris`. -/
  act : G → Bcris →ₐ[K₀] Bcris
  act_one : act 1 = AlgHom.id K₀ Bcris
  act_mul : ∀ g h, act (g * h) = (act g).comp (act h)
  mem_range_iff_forall_act : ∀ b, b ∈ Set.range (algebraMap K₀ Bcris) ↔ ∀ g, act g b = b
  /-- The absolute Frobenius `σ` of `K₀`. -/
  sigma : K₀ →+* K₀
  /-- The Frobenius of `B_cris`. -/
  frobenius : Bcris →ₐ[ℚ_[p]] Bcris
  frobenius_algebraMap : ∀ a, frobenius (algebraMap K₀ Bcris a) = algebraMap K₀ Bcris (sigma a)
  frobenius_injective : Function.Injective frobenius
  frobenius_act : ∀ g b, frobenius (act g b) = act g (frobenius b)
  /-- The cyclotomic character `χ`. -/
  character : G →* ℤ_[p]ˣ
  /-- The period `t = log[ε]`. -/
  period : Bcrisˣ
  act_period : ∀ g, act g period = algebraMap ℚ_[p] Bcris (character g : ℤ_[p]) * period
  frobenius_period : frobenius period = p * period
  /-- `κ(g) = g(log[p̃]) − log[p̃]`. -/
  cocycle : G → Bcris
  cocycle_mul : ∀ g h, cocycle (g * h) = cocycle g + act g (cocycle h)
  frobenius_cocycle : ∀ g, frobenius (cocycle g) = p * cocycle g
  cocycle_not_coboundary : ∀ c, ∃ g, cocycle g ≠ c - act g c
  /-- The action of `g ∈ G` on `B_dR`. -/
  actDR : G → BdR →+* BdR
  actDR_one : actDR 1 = RingHom.id BdR
  actDR_mul : ∀ g h, actDR (g * h) = (actDR g).comp (actDR h)
  actDR_algebraMap_bcris : ∀ g b,
    actDR g (algebraMap Bcris BdR b) = algebraMap Bcris BdR (act g b)
  actDR_algebraMap_kbar : ∀ (g : G) x, actDR g (algebraMap Kbar BdR x) = algebraMap Kbar BdR (g • x)
  mem_range_iff_forall_actDR : ∀ x, x ∈ Set.range (algebraMap K BdR) ↔ ∀ g, actDR g x = x
  /-- The valuation `v_dR` of `B_dR`. -/
  ord : AddValuation BdR (WithTop ℤ)
  ord_period : ord (algebraMap Bcris BdR period) = 1
  ord_algebraMap_nonneg : ∀ a, 0 ≤ ord (algebraMap K BdR a)
  ord_algebraMap_kbar_nonneg : ∀ x, 0 ≤ ord (algebraMap Kbar BdR x)
  ord_actDR : ∀ g x, ord (actDR g x) = ord x
  exists_sum : ∀ a : ℕ → BdR, (∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ ord (a n)) →
    ∃ x, ∀ n : ℕ, ((n : ℤ) : WithTop ℤ) ≤ ord (x - ∑ i ∈ Finset.range n, a i)
  /-- `ℓ = log([p̃]/p)`. -/
  logQuot : BdR
  actDR_logQuot : ∀ g, actDR g logQuot = logQuot + algebraMap Bcris BdR (cocycle g)
  one_le_ord_logQuot : 1 ≤ ord logQuot
  transcendental_logQuot : Transcendental Bcris logQuot

namespace PeriodData

variable {p} {K₀ K Kbar : Type*} {G : Type} {Bcris BdR : Type*} [Field K₀] [Field K]
  [NormedField Kbar] [Group G] [MulSemiringAction G Kbar] [CommRing Bcris] [Field BdR]
  [Algebra K₀ Bcris] [Algebra ℚ_[p] Bcris] [Algebra K BdR] [Algebra Bcris BdR] [Algebra Kbar BdR]
  (P : PeriodData p K₀ K Kbar G Bcris BdR)

/-- The filtration `Fil^i B_dR = t^i B_dR⁺ = {x | v_dR(x) ≥ i}` of `B_dR` by `K`-subspaces.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
def fil (i : ℤ) : Submodule K BdR where
  carrier := {x | (i : WithTop ℤ) ≤ P.ord x}
  add_mem' hx hy := P.ord.map_le_add hx hy
  zero_mem' := by
    rw [Set.mem_ofPred_eq, AddValuation.map_zero]
    exact le_top
  smul_mem' a x hx := by
    rw [Set.mem_ofPred_eq, Algebra.smul_def, AddValuation.map_mul]
    exact hx.trans (le_add_of_nonneg_left (P.ord_algebraMap_nonneg a))

theorem mem_fil {i : ℤ} {x : BdR} : x ∈ P.fil i ↔ (i : WithTop ℤ) ≤ P.ord x :=
  Iff.rfl

theorem fil_antitone : Antitone P.fil :=
  fun _ _ hij _ hx ↦ (WithTop.coe_le_coe.2 hij).trans hx

theorem iSup_fil : ⨆ i, P.fil i = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_mem _
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff P.ord).not.2 hx)
    exact Submodule.mem_iSup_of_mem n (P.mem_fil.2 hn.le)

theorem iInf_fil : ⨅ i, P.fil i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  by_contra h0
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.top_iff P.ord).not.2 h0)
  have h := P.mem_fil.1 ((Submodule.mem_iInf _).1 hx (n + 1))
  rw [← hn, WithTop.coe_le_coe] at h
  omega

theorem one_mem_fil_zero : (1 : BdR) ∈ P.fil 0 := by
  rw [mem_fil, AddValuation.map_one, WithTop.coe_zero]

theorem actDR_algebraMap (g : G) (a : K) :
    P.actDR g (algebraMap K BdR a) = algebraMap K BdR a :=
  (P.mem_range_iff_forall_actDR _).1 ⟨a, rfl⟩ g

theorem actDR_mem_fil (g : G) (i : ℤ) (x : BdR) (hx : x ∈ P.fil i) : P.actDR g x ∈ P.fil i := by
  rwa [mem_fil, P.ord_actDR]

end PeriodData

variable {Kbar : Type*} [NormedField Kbar] {Bcris : Type*} [CommRing Bcris] [Algebra ℚ_[p] Bcris]

variable [NormedAlgebra ℚ_[p] Kbar] in
/-- The monodromy `N_v = −v(p) · d/du` of `B_st` attached to `v` (`N(log[x]) = −v(x⁽⁰⁾)`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
def Bst.monodromy (v : KbarValuation p Kbar) : Bst Bcris →ₗ[Bcris] Bst Bcris :=
  -(algebraMap ℚ_[p] Bcris ((v.toAddValuation (p : Kbar)).untopD 0 : ℚ)) • derivative

variable {G : Type} [Group G] [MulSemiringAction G Kbar] {BdR : Type*} [Field BdR]
  [Algebra Bcris BdR] [Algebra Kbar BdR]

variable [NormedAlgebra ℚ_[p] Kbar] in
/-- The `B_cris`-embedding `ι_log : B_st → B_dR` attached to `log`: `u ↦ log([p̃]/p) + log p`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
def Bst.logEmbedding (log : GaloisLogarithm p Kbar G) (ℓ : BdR) : Bst Bcris →ₐ[Bcris] BdR :=
  aeval (ℓ + algebraMap Kbar BdR (log.toFun p))

variable {K₀ K : Type*} [Field K₀] [Field K] [Algebra K₀ Bcris] [Algebra K BdR]

/-- `g ∈ G` acting on `B_st = B_cris[u]`: `g` on coefficients and `u ↦ u + κ(g)`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.1, unnumbered (p. 155).
Catalogue: nt-con-choice-of-valuation-logarithm-monodromy-operator-n-and-embed. -/
def PeriodData.bstAction (P : PeriodData p K₀ K Kbar G Bcris BdR) (g : G) :
    Bst Bcris →ₐ[K₀] Bst Bcris :=
  ((aeval (X + C (P.cocycle g))).restrictScalars K₀).comp (mapAlgHom (P.act g))

/-- The Frobenius of `B_st`: `φ` on coefficients and `u ↦ p u`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-extension-of-to-b-st. -/
def PeriodData.bstFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR) :
    Bst Bcris →ₐ[ℚ_[p]] Bst Bcris :=
  ((aeval (C (p : Bcris) * X)).restrictScalars ℚ_[p]).comp (mapAlgHom P.frobenius)

variable [Algebra ℚ_[p] K₀] [IsScalarTower ℚ_[p] K₀ Bcris] {B : Type*} [CommRing B] [Algebra K₀ B]
  [Algebra ℚ_[p] B] [IsScalarTower ℚ_[p] K₀ B] {V W : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [AddCommGroup W] [Module ℚ_[p] W]

/-- `D_B(V) = (B ⊗_{ℚ_p} V)^G`, a `K₀`-space (`G` acting diagonally, `K₀ ⊆ B^G`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
def PeriodData.invariants (act : G → B →ₐ[K₀] B) (ρ : Representation ℚ_[p] G V) :
    Submodule K₀ (B ⊗[ℚ_[p]] V) :=
  ⨅ g, LinearMap.eqLocus (AlgebraTensorModule.map (act g).toLinearMap (ρ g)) LinearMap.id

/-- `V` is `B`-admissible: `α_B(V) : B ⊗_{K₀} D_B(V) → B ⊗_{ℚ_p} V`, `b ⊗ d ↦ b d`, is bijective.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
def IsAdmissible (act : G → B →ₐ[K₀] B) (ρ : Representation ℚ_[p] G V) : Prop :=
  Function.Bijective ((PeriodData.invariants p act ρ).subtype.liftBaseChange B)

/-- `D_B(f) : D_B(V) → D_B(W)`, the restriction of `1 ⊗ f` for a `G`-map `f` (`D_st`, `D_cris`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-d-st-and-d-cris-as-functors-into-filtered-n-modules-modules. -/
def invariantsMap (act : G → B →ₐ[K₀] B) {ρ : Representation ℚ_[p] G V}
    {σ : Representation ℚ_[p] G W} (f : V →ₗ[ℚ_[p]] W) (hf : ∀ g, f ∘ₗ ρ g = σ g ∘ₗ f) :
    PeriodData.invariants p act ρ →ₗ[K₀] PeriodData.invariants p act σ :=
  (AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) f).restrict fun x hx ↦ by
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
      LinearMap.id_coe] at hx ⊢
    intro g
    have key : ∀ y, AlgebraTensorModule.map (act g).toLinearMap (σ g)
        (AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) f y) =
        AlgebraTensorModule.map (LinearMap.id : B →ₗ[K₀] B) f
          (AlgebraTensorModule.map (act g).toLinearMap (ρ g) y) := fun y ↦ by
        induction y using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | tmul b w =>
          have h : σ g (f w) = f (ρ g w) := (LinearMap.congr_fun (hf g) w).symm
          simp only [AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq, h]
        | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    exact (key x).trans (congrArg _ (hx g))

section Topological
variable [TopologicalSpace G]

/-- `V` is a `p`-adic representation: each `g ↦ g v` is continuous (`V` with its `ℚ_p`-topology).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
def IsContinuousRep (V : FDRep ℚ_[p] G) : Prop :=
  ∀ v : V, @Continuous G V _ (moduleTopology ℚ_[p] V) fun g ↦ V.ρ g v

/-- The crystalline representations: continuous and `B_cris`-admissible.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
def repCris (P : PeriodData p K₀ K Kbar G Bcris BdR) : ObjectProperty (FDRep ℚ_[p] G) :=
  fun V ↦ IsContinuousRep p V ∧ IsAdmissible p P.act V.ρ

/-- The semi-stable representations: continuous and `B_st`-admissible.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
def repSt (P : PeriodData p K₀ K Kbar G Bcris BdR) : ObjectProperty (FDRep ℚ_[p] G) :=
  fun V ↦ IsContinuousRep p V ∧ IsAdmissible p (P.bstAction p) V.ρ

/-- `Rep_cris(G)`, the full subcategory cut out by the property `repCris p P`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
abbrev RepCris (P : PeriodData p K₀ K Kbar G Bcris BdR) := (repCris p P).FullSubcategory

/-- `Rep_st(G)`, the full subcategory cut out by the property `repSt p P`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.4, unnumbered (p. 156).
Catalogue: nt-def-the-categories-rep-cris-g-and-rep-st-g. -/
abbrev RepSt (P : PeriodData p K₀ K Kbar G Bcris BdR) := (repSt p P).FullSubcategory

end Topological

/-- `D_cris(V) → D_st(V)`, the restriction of `B_cris ⊗ V → B_st ⊗ V` induced by `B_cris ⊆ B_st`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-d-st-and-d-cris-as-functors-into-filtered-n-modules-modules. -/
def dcrisToDst (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p P.act ρ →ₗ[K₀] PeriodData.invariants p (P.bstAction p) ρ :=
  (AlgebraTensorModule.map (IsScalarTower.toAlgHom K₀ Bcris (Bst Bcris)).toLinearMap
    (LinearMap.id : V →ₗ[ℚ_[p]] V)).restrict fun x hx ↦ by
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
      LinearMap.id_coe, id_eq] at hx ⊢
    intro g
    have key : ∀ z, AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g)
        (AlgebraTensorModule.map (IsScalarTower.toAlgHom K₀ Bcris (Bst Bcris)).toLinearMap
          (LinearMap.id : V →ₗ[ℚ_[p]] V) z) =
        AlgebraTensorModule.map (IsScalarTower.toAlgHom K₀ Bcris (Bst Bcris)).toLinearMap
          (LinearMap.id : V →ₗ[ℚ_[p]] V)
          (AlgebraTensorModule.map (P.act g).toLinearMap (ρ g) z) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b w =>
        simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_coe,
          id_eq, IsScalarTower.toAlgHom_apply, Polynomial.algebraMap_eq, PeriodData.bstAction,
          AlgHom.coe_comp, AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply,
          map_C, RingHom.coe_coe, aeval_C]
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    rw [key, hx g]

/-- `φ ⊗ 1` on `D_st(V)`, `σ`-semilinear (`φ` commutes with `G` on `B_st`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-d-st-and-d-cris-as-functors-into-filtered-n-modules-modules. -/
def dstFrobenius (P : PeriodData p K₀ K Kbar G Bcris BdR) (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p (P.bstAction p) ρ →ₛₗ[P.sigma]
      PeriodData.invariants p (P.bstAction p) ρ where
  toFun x := ⟨(P.bstFrobenius p).toLinearMap.rTensor V x, by
    have hx := x.2
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
      LinearMap.id_coe, id_eq] at hx ⊢
    intro g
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
    have key : ∀ y, AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g)
        ((P.bstFrobenius p).toLinearMap.rTensor V y) = (P.bstFrobenius p).toLinearMap.rTensor V
          (AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g) y) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b w =>
        simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply]
        rw [← AlgHom.restrictScalars_apply ℚ_[p] (P.bstAction p g), ← AlgHom.comp_apply, ← hc]
        rfl
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    rw [key, hx g]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext <| by
    have hφ : ∀ b : Bst Bcris, P.bstFrobenius p (a • b) = P.sigma a • P.bstFrobenius p b := by
      intro b
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, Polynomial.algebraMap_apply,
        Polynomial.algebraMap_apply]
      congr 1
      simp only [PeriodData.bstFrobenius, map_natCast, AlgHom.coe_comp,
        AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, map_C, RingHom.coe_coe,
        P.frobenius_algebraMap, aeval_C, algebraMap_eq]
    suffices h : ∀ y, (P.bstFrobenius p).toLinearMap.rTensor V (a • y) =
        P.sigma a • (P.bstFrobenius p).toLinearMap.rTensor V y from h x.1
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul b w =>
      rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_tmul',
        AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, hφ]
    | add y z hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

variable [NormedAlgebra ℚ_[p] Kbar] in
/-- `N ⊗ 1` on `D_st(V)`, `K₀`-linear (`N_v` commutes with `G` on `B_st`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-d-st-and-d-cris-as-functors-into-filtered-n-modules-modules. -/
def dstMonodromy (P : PeriodData p K₀ K Kbar G Bcris BdR) (v : KbarValuation p Kbar)
    (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p (P.bstAction p) ρ →ₗ[K₀] PeriodData.invariants p (P.bstAction p) ρ :=
  (AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
    (LinearMap.id : V →ₗ[ℚ_[p]] V)).restrict fun x hx ↦ by
    simp only [PeriodData.invariants, Submodule.mem_iInf, LinearMap.mem_eqLocus,
      LinearMap.id_coe, id_eq] at hx ⊢
    intro g
    have hN : ∀ f, Bst.monodromy p v (P.bstAction p g f) = P.bstAction p g (Bst.monodromy p v f) :=
      fun f ↦ by
        simp only [Bst.monodromy, PeriodData.bstAction, AlgHom.coe_comp,
          AlgHom.coe_restrictScalars', coe_mapAlgHom, Function.comp_apply, ← comp_eq_aeval,
          LinearMap.smul_apply, smul_eq_C_mul, derivative_C, Polynomial.map_neg, neg_comp,
          derivative_comp, derivative_add, derivative_X, add_zero, one_mul, derivative_map,
          Polynomial.map_mul, map_C, mul_comp, C_comp, RingHom.coe_coe, map_neg,
          IsScalarTower.algebraMap_apply ℚ_[p] K₀ Bcris, AlgHom.commutes]
    have key : ∀ y, AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g)
        (AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
          (LinearMap.id : V →ₗ[ℚ_[p]] V) y) =
        AlgebraTensorModule.map ((Bst.monodromy p v).restrictScalars K₀)
          (LinearMap.id : V →ₗ[ℚ_[p]] V)
          (AlgebraTensorModule.map (P.bstAction p g).toLinearMap (ρ g) y) := fun y ↦ by
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul b w =>
        simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
          LinearMap.coe_restrictScalars, LinearMap.id_coe, id_eq, hN]
      | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
    rw [key, hx g]

variable [Algebra K₀ K] [Algebra K₀ BdR] [IsScalarTower K₀ K BdR] [IsScalarTower K₀ Bcris BdR]
  [Algebra ℚ_[p] BdR] [Algebra ℚ_[p] K] [IsScalarTower ℚ_[p] K BdR] [IsScalarTower ℚ_[p] K₀ BdR]
  [NormedAlgebra ℚ_[p] Kbar] [Algebra K Kbar]

/-- `ι ⊗ 1 : D_st(V) → B_dR ⊗ V`, `K₀`-linear; its `K`-linear extension is `ι_K ⊗ 1` on `D_st(V)_K`.
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-d-st-and-d-cris-as-functors-into-filtered-n-modules-modules. -/
def dstToDeRham [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (log : GaloisLogarithm p Kbar G)
    (ρ : Representation ℚ_[p] G V) :
    PeriodData.invariants p (P.bstAction p) ρ →ₗ[K₀] BdR ⊗[ℚ_[p]] V :=
  AlgebraTensorModule.map ((Bst.logEmbedding p log P.logQuot).restrictScalars K₀).toLinearMap
    LinearMap.id ∘ₗ (PeriodData.invariants p (P.bstAction p) ρ).subtype

/-- The filtration of `D_st(V)_K = K ⊗_{K₀} D_st(V)` induced by `ι_K`: the preimage of
`Fil^i(B_dR ⊗ V) = Fil^i B_dR ⊗ V` (`D_cris(V) = ker N ⊆ D_st(V)`, with `N ⊗ 1`, `φ ⊗ 1`).
See more: Fontaine, *Représentations p-adiques semi-stables*, §5.1.6, unnumbered (p. 157).
Catalogue: nt-con-d-st-and-d-cris-as-functors-into-filtered-n-modules-modules. -/
def dstFil [IsScalarTower K Kbar BdR] [IsScalarTower ℚ_[p] K Kbar]
    (P : PeriodData p K₀ K Kbar G Bcris BdR) (log : GaloisLogarithm p Kbar G)
    (ρ : Representation ℚ_[p] G V) (i : ℤ) :
    Submodule K (K ⊗[K₀] PeriodData.invariants p (P.bstAction p) ρ) :=
  (Submodule.span K {x | ∃ b ∈ P.fil i, ∃ w : V, x = b ⊗ₜ[ℚ_[p]] w}).comap
    ((dstToDeRham p P log ρ).liftBaseChange K)

end PAdicHodge
