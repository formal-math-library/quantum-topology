import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Invariants
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace InvariantsSanity

open CategoryTheory IntermediateField Topology

variable (p : ℕ) (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]

/-- For `B = K̄`, `L = K̄^{H_K}` contains `K_∞`: `H_K` is the group of `K_∞`, not of `K` or `K_1`.
Catalogue: nt-con-the-subring-l-dr-of-b-dr. -/
theorem pPowCyclotomic_subset_cyclotomicSubring :
    (pPowCyclotomic p K Kbar : Set Kbar) ⊆
      ((FixedPoints.cyclotomicSubring p K Kbar Kbar : Subring Kbar) : Set Kbar) :=
  fun x hx h => (_root_.mem_fixingSubgroup_iff Gal(Kbar/K)).1 h.2 x hx

/-- An element moved by some `σ ∈ H_K` is not in `L_dR`: `L_dR` is not all of `B_dR`.
Catalogue: nt-con-the-subring-l-dr-of-b-dr. -/
theorem not_mem_cyclotomicSubring {B : Type*} [CommRing B] [MulSemiringAction Gal(Kbar/K) B]
    {σ : Gal(Kbar/K)} (hσ : σ ∈ (pPowCyclotomic p K Kbar).fixingSubgroup) {b : B}
    (hb : σ • b ≠ b) : b ∉ FixedPoints.cyclotomicSubring p K Kbar B :=
  fun h => hb (h ⟨σ, hσ⟩)

/-- If `G_K` acts trivially on `B_dR`, then `L_dR` is all of `B_dR`.
Catalogue: nt-con-the-subring-l-dr-of-b-dr. -/
theorem cyclotomicSubring_eq_top {B : Type*} [CommRing B] [MulSemiringAction Gal(Kbar/K) B]
    (htriv : ∀ (g : Gal(Kbar/K)) (b : B), g • b = b) :
    FixedPoints.cyclotomicSubring p K Kbar B = ⊤ :=
  eq_top_iff.2 fun _ _ _ => htriv _ _

variable {B : Type*} [CommRing B] [MulSemiringAction Gal(Kbar/K) B] (Bplus : Subring B)
  [IsInvariantSubring Gal(Kbar/K) Bplus]

/-- `(B_dR⁺)^{H_K} = B_dR⁺ ∩ L_dR` inside `B_dR`.
Catalogue: nt-con-the-ring-of-h-k-invariants-l-dr-of-b-dr. -/
theorem cyclotomicSubringPlus_map_subtype :
    (FixedPoints.cyclotomicSubringPlus p K Kbar Bplus).map Bplus.subtype =
      Bplus ⊓ FixedPoints.cyclotomicSubring p K Kbar B := by
  ext x
  rw [Subring.mem_map, Subring.mem_inf]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun h => congrArg Subtype.val (hy h)⟩
  · rintro ⟨hx, hfix⟩
    exact ⟨⟨x, hx⟩, fun h => Subtype.ext (hfix h), rfl⟩

/-- If `G_K` acts trivially on `B_dR`, then `L_dR⁺` is all of `B_dR⁺`.
Catalogue: nt-con-the-ring-of-h-k-invariants-l-dr-of-b-dr. -/
theorem cyclotomicSubringPlus_eq_top (htriv : ∀ (g : Gal(Kbar/K)) (b : B), g • b = b) :
    FixedPoints.cyclotomicSubringPlus p K Kbar Bplus = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Subtype.ext (htriv _ _)

/-- If `B_dR` is indiscrete, so is `K_∞[[t]]` with `τ_dR`.
Catalogue: nt-def-the-de-rham-topology-on-k-infty-t. -/
theorem deRhamTopology_indiscrete [TopologicalSpace B] [IndiscreteTopology B]
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+*
      FixedPoints.cyclotomicSubringPlus p K Kbar Bplus) :
    @IndiscreteTopology _ (PowerSeries.deRhamTopology p K Kbar Bplus ι) :=
  let _ := PowerSeries.deRhamTopology p K Kbar Bplus ι
  (IsInducing.subtypeVal.comp
    (IsInducing.subtypeVal.comp (⟨rfl⟩ : IsInducing ι))).indiscreteTopology

/-- If `B_dR` is discrete and `ι` injective, `K_∞[[t]]` with `τ_dR` is discrete.
Catalogue: nt-def-the-de-rham-topology-on-k-infty-t. -/
theorem deRhamTopology_discrete [TopologicalSpace B] [DiscreteTopology B]
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+*
      FixedPoints.cyclotomicSubringPlus p K Kbar Bplus)
    (hι : Function.Injective ι) :
    @DiscreteTopology _ (PowerSeries.deRhamTopology p K Kbar Bplus ι) :=
  let _ := PowerSeries.deRhamTopology p K Kbar Bplus ι
  (IsEmbedding.mk ⟨rfl⟩ hι).discreteTopology

section RepCat

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [MulSemiringAction G A] [ContinuousSMul G A]

/-- A morphism of `Rep_A(G)` maps `G`-invariant vectors to `G`-invariant vectors.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
theorem hom_map_invariant {X Y : SemilinearRepCat G A} (f : SemilinearRepCat.Hom X Y) {x : X}
    (hx : ∀ g, X.rep.act g x = x) (g : G) : Y.rep.act g (f.hom x) = f.hom x := by
  rw [← f.comm, hx]

/-- Morphisms of `Rep_A(G)` are continuous for the natural (module) topologies.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
theorem continuous_hom {X Y : SemilinearRepCat G A} (f : SemilinearRepCat.Hom X Y) :
    Continuous f.hom := by
  have : ContinuousAdd Y := IsModuleTopology.toContinuousAdd A Y
  exact IsModuleTopology.continuous_of_linearMap f.hom

/-- The zero representation of `Rep_A(G)`, on the zero module.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
def zeroRep : SemilinearRepCat G A where
  carrier := PUnit
  rep :=
    { act := 1
      finite := inferInstance
      act_smul := fun _ _ _ => Subsingleton.elim _ _
      continuous_act := continuous_of_const fun _ _ => Subsingleton.elim _ _ }

/-- The zero representation is terminal: every object has exactly one morphism to it.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
theorem subsingleton_hom_zeroRep (X : SemilinearRepCat G A) :
    Subsingleton (X ⟶ (zeroRep : SemilinearRepCat G A)) :=
  ⟨fun _ _ => SemilinearRepCat.Hom.ext (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)⟩

end RepCat

/-- On an object of `Rep_{L_dR⁺}(Γ_K)`, `Γ_K = G_K/H_K`: every `h ∈ H_K` acts as the identity.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
theorem cyclotomic_act_of_mem {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B] (Bplus : Subring B)
    [IsInvariantSubring Gal(Kbar/K) Bplus] (X : SemilinearRepCat.cyclotomic p K Kbar Bplus)
    {h : Gal(Kbar/K)} (hh : h ∈ (pPowCyclotomic p K Kbar).fixingSubgroup) (x : X) :
    X.rep.act (QuotientGroup.mk h) x = x := by
  have h1 : (QuotientGroup.mk h : Gal(Kbar/K) ⧸ (pPowCyclotomic p K Kbar).fixingSubgroup) = 1 :=
    (QuotientGroup.eq_one_iff h).2 hh
  simp only [h1, map_one, AddMonoid.End.coe_one, id_eq]

/-- The zero module is an object of `Rep_{L_dR⁺}(Γ_K)`: the category is not empty.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
theorem nonempty_cyclotomic {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B] (Bplus : Subring B)
    [IsInvariantSubring Gal(Kbar/K) Bplus] :
    Nonempty (SemilinearRepCat.cyclotomic p K Kbar Bplus) :=
  ⟨zeroRep⟩

section Lattice

/-- The zero `(B,G)`-module. -/
abbrev zeroObj (B : Type*) (G : Type*) [CommRing B] [Group G] [MulSemiringAction G B] :
    SemilinearModuleCat B G where
  carrier := PUnit
  act := 1
  act_smul _ _ _ := Subsingleton.elim _ _

variable (G : Type*) {R : Type*} [Group G] [TopologicalSpace G] [CommRing R] [TopologicalSpace R]
  [MulSemiringAction G R] (Rplus : Subring R)

/-- The zero representation is an object of `Rep_{B_dR}(G_K)` (lattice `0`).
Catalogue: nt-def-the-category-rep-b-dr-g-k. -/
theorem zeroObj_hasContinuousLattice :
    SemilinearModuleCat.hasContinuousLattice G Rplus (zeroObj R G) :=
  ⟨⊥, ⟨Submodule.fg_bot, eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _⟩,
    by
      have : Subsingleton (⊥ : Submodule Rplus (zeroObj R G)) :=
        ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
      exact Module.Free.of_subsingleton _ _,
    fun _ _ _ => (Submodule.mem_bot _).2 (Subsingleton.elim _ _),
    by let _ := moduleTopology Rplus (⊥ : Submodule Rplus (zeroObj R G))
       exact continuous_of_const fun _ _ => Subsingleton.elim _ _⟩

/-- An object of `Rep_{B_dR}(G_K)` is finite-dimensional over `B_dR`.
Catalogue: nt-def-the-category-rep-b-dr-g-k. -/
theorem finite_of_hasContinuousLattice {W : SemilinearModuleCat R G}
    (h : SemilinearModuleCat.hasContinuousLattice G Rplus W) : Module.Finite R W := by
  obtain ⟨Λ, hlat, -⟩ := h
  obtain ⟨s, hs⟩ := hlat.fg
  exact ⟨⟨s, by rw [← hlat.span_eq_top, ← hs, Submodule.span_span_of_tower]⟩⟩

/-- `ℤ`, written multiplicatively, with the indiscrete topology. -/
def IndZ : Type := Multiplicative ℤ

instance : Group IndZ := inferInstanceAs (Group (Multiplicative ℤ))
instance : TopologicalSpace IndZ := ⊤

/-- `IndZ` acts trivially on `ℚ`. -/
instance : MulSemiringAction IndZ ℚ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The exponent `n` of `g = ofAdd n ∈ IndZ`. -/
def IndZ.exp (g : IndZ) : ℤ := Multiplicative.toAdd (g : Multiplicative ℤ)

/-- `ℚ` with `n ∈ ℤ` acting by `2ⁿ`: a discontinuous action for the indiscrete topology on `ℤ`. -/
abbrev twistTwo : SemilinearModuleCat ℚ IndZ where
  carrier := ℚ
  act :=
    { toFun := fun g => AddMonoidHom.mulLeft ((2 : ℚ) ^ g.exp)
      map_one' := AddMonoidHom.ext fun x => show (2 : ℚ) ^ (0 : ℤ) * x = x by
        rw [zpow_zero, one_mul]
      map_mul' := fun a b => AddMonoidHom.ext fun x =>
        show (2 : ℚ) ^ (a.exp + b.exp) * x = 2 ^ a.exp * (2 ^ b.exp * x) by
          rw [zpow_add₀ two_ne_zero, mul_assoc] }
  act_smul g e m := show (2 : ℚ) ^ g.exp * (e * m) = e * (2 ^ g.exp * m) from mul_left_comm _ _ _

/-- Non-instance: `ℚ` with the discontinuous action `n ↦ 2ⁿ` has no continuous lattice, over any
subring `B⁺ ⊆ ℚ` (continuity is not implied by the lattice).
Catalogue: nt-def-the-category-rep-b-dr-g-k. -/
theorem twistTwo_not_hasContinuousLattice (Bplus : Subring ℚ) :
    ¬ SemilinearModuleCat.hasContinuousLattice IndZ Bplus twistTwo := by
  rintro ⟨Λ, hlat, -, hΛ, hcont⟩
  let _ := moduleTopology Bplus Λ
  have : IsModuleTopology Bplus Λ := ⟨rfl⟩
  have : ContinuousSMul Bplus ℚ :=
    ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  obtain ⟨x, hxΛ, hx0⟩ : ∃ x ∈ Λ, x ≠ (0 : ℚ) := by
    by_contra! h
    have hs := hlat.span_eq_top
    rw [(Submodule.eq_bot_iff Λ).2 h, Submodule.bot_coe, Submodule.span_zero_singleton] at hs
    exact bot_ne_top hs
  have hf : Continuous fun g : IndZ => ((⟨twistTwo.act g x, hΛ g x hxΛ⟩ : Λ) : ℚ) :=
    (IsModuleTopology.continuous_of_linearMap Λ.subtype).comp
      (hcont.comp (continuous_id.prodMk (continuous_const (y := (⟨x, hxΛ⟩ : Λ)))))
  have h1 : (1 : IndZ) ∈ (fun g : IndZ => ((⟨twistTwo.act g x, hΛ g x hxΛ⟩ : Λ) : ℚ)) ⁻¹'
      {y | y ≠ 2 * x} := show (2 : ℚ) ^ (0 : ℤ) * x ≠ 2 * x by
    rw [zpow_zero, one_mul]
    intro h
    exact hx0 (by linarith)
  rcases (TopologicalSpace.isOpen_top_iff _).1 (isOpen_ne.preimage hf) with h | h
  · rw [h] at h1
    exact h1
  · exact Set.eq_univ_iff_forall.1 h (Multiplicative.ofAdd 1)
      (show (2 : ℚ) ^ (1 : ℤ) * x = 2 * x by rw [zpow_one])

/-- An object of `Rep_{L_dR}(Γ_K)` is finite-dimensional over `L_dR = B^{H_K}`.
Catalogue: nt-def-the-category-rep-l-dr-k. -/
theorem cyclotomic_finite {B : Type*} [CommRing B] [TopologicalSpace B]
    [MulSemiringAction Gal(Kbar/K) B] (Bplus : Subring B)
    (W : LatticeSemilinearRepCat.cyclotomic p K Kbar Bplus) :
    Module.Finite (FixedPoints.subring B (pPowCyclotomic p K Kbar).fixingSubgroup) W.obj :=
  finite_of_hasContinuousLattice (Gal(Kbar/K) ⧸ (pPowCyclotomic p K Kbar).fixingSubgroup)
    (Bplus.comap (FixedPoints.subring B (pPowCyclotomic p K Kbar).fixingSubgroup).subtype)
    W.property

/-- The lattices of `Rep_{L_dR}(Γ_K)` are over `L_dR⁺ = B⁺ ∩ L_dR`, not over `L_dR` itself.
Catalogue: nt-def-the-category-rep-l-dr-k. -/
theorem cyclotomic_lattice {B : Type*} [CommRing B] [TopologicalSpace B]
    [MulSemiringAction Gal(Kbar/K) B] (Bplus : Subring B)
    (W : LatticeSemilinearRepCat.cyclotomic p K Kbar Bplus) :
    ∃ Λ : Submodule (Bplus.comap
        (FixedPoints.subring B (pPowCyclotomic p K Kbar).fixingSubgroup).subtype) W.obj,
      Λ.IsLattice (FixedPoints.subring B (pPowCyclotomic p K Kbar).fixingSubgroup) := by
  obtain ⟨Λ, h, -⟩ := W.property
  exact ⟨Λ, h⟩

/-- The zero representation is an object of `Rep_{L_dR}(Γ_K)`.
Catalogue: nt-def-the-category-rep-l-dr-k. -/
theorem cyclotomic_zeroObj {B : Type*} [CommRing B] [TopologicalSpace B]
    [MulSemiringAction Gal(Kbar/K) B] (Bplus : Subring B) :
    Nonempty (LatticeSemilinearRepCat.cyclotomic p K Kbar Bplus) :=
  ⟨⟨zeroObj _ _, zeroObj_hasContinuousLattice _ _⟩⟩

end Lattice

section Oracle

open TensorProduct

/-- Example 15.4.9: for `V ∈ Rep_{ℚ_p}(G_K)`, `B ⊗_{ℚ_p} V` is an object of `Rep_B(G_K)` (`B` a
`ℚ_p`-algebra with `ℤ_p ⊆ B⁺`, `G_K` acting `ℚ_p`-linearly and continuously, `W ≅ B ⊗ V` with `g`
acting as `g ⊗ ρ(g)`). The `G_K`-stable `ℤ_p`-lattice `T ⊆ V`, which the source gets from the
compactness of `G_K`, is a hypothesis; the `B⁺`-lattice is the `B⁺`-span of `1 ⊗ T`.
Catalogue: nt-def-the-category-rep-b-dr-g-k. -/
theorem test_tensor_hasContinuousLattice [Fact p.Prime] {B : Type*} [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [Algebra ℚ_[p] B]
    [MulSemiringAction Gal(Kbar/K) B] [SMulCommClass Gal(Kbar/K) ℚ_[p] B]
    [ContinuousSMul Gal(Kbar/K) B] (Bplus : Subring B) [IsInvariantSubring Gal(Kbar/K) Bplus]
    (hZp : ∀ x : ℤ_[p], algebraMap ℚ_[p] B x ∈ Bplus)
    (hcont : Continuous fun x : ℚ_[p] => algebraMap ℚ_[p] B x)
    {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    [TopologicalSpace V] [IsModuleTopology ℚ_[p] V] (ρ : Representation ℚ_[p] Gal(Kbar/K) V)
    (hρ : Continuous fun q : Gal(Kbar/K) × V => ρ q.1 q.2)
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] (T : Submodule ℤ_[p] V)
    [T.IsLattice ℚ_[p]] [Module.Free ℤ_[p] T] (hT : ∀ g, ∀ v ∈ T, ρ g v ∈ T)
    (W : SemilinearModuleCat B Gal(Kbar/K)) (e : W ≃ₗ[B] B ⊗[ℚ_[p]] V)
    (he : ∀ g (b : B) (v : V), e (W.act g (e.symm (b ⊗ₜ v))) = (g • b) ⊗ₜ ρ g v) :
    SemilinearModuleCat.hasContinuousLattice Gal(Kbar/K) Bplus W := by
  classical
  let bT := Module.Free.chooseBasis ℤ_[p] T
  let bV := bT.extendOfIsLattice ℚ_[p]
  let bW := (Algebra.TensorProduct.basis B bV).map e.symm
  have hbW : ∀ i, bW i = e.symm (1 ⊗ₜ (bT i : V)) := fun i => by
    simp [bW, bV]
  have hli : LinearIndependent Bplus bW :=
    bW.linearIndependent.restrict_scalars fun _ _ h => Subtype.ext <| by
      simpa only [Subring.smul_def, smul_eq_mul, mul_one] using h
  let Λ := Submodule.span Bplus (Set.range bW)
  let bΛ : Module.Basis _ Bplus Λ := .span hli
  have hgen : ∀ v ∈ T, e.symm (1 ⊗ₜ v) ∈ Λ := by
    intro v hv
    have hv' : v = ∑ i, algebraMap ℤ_[p] ℚ_[p] (bT.repr ⟨v, hv⟩ i) • bV i := by
      have h := congrArg Subtype.val (bT.sum_repr ⟨v, hv⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Module.Basis.extendOfIsLattice_apply, algebraMap_smul]
    rw [hv', tmul_sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have : e.symm (1 ⊗ₜ (algebraMap ℤ_[p] ℚ_[p] (bT.repr ⟨v, hv⟩ i) • bV i)) =
        (⟨_, hZp (bT.repr ⟨v, hv⟩ i)⟩ : Bplus) • bW i := by
      rw [tmul_smul, ← algebraMap_smul B, map_smul, hbW]
      simp [bV]
      rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hact : ∀ g i, W.act g (bW i) = e.symm (1 ⊗ₜ ρ g (bV i)) := fun g i => by
    apply e.injective
    rw [hbW, he, smul_one, LinearEquiv.apply_symm_apply]
    simp [bV]
  have hΛG : ∀ (g : Gal(Kbar/K)), ∀ x ∈ Λ, W.act g x ∈ Λ := by
    intro g x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hact]
      exact hgen _ (hT g _ (by simp [bV]))
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      have h : W.act g (r • x) = (⟨g • (r : B), IsInvariantSubring.smul_mem g r.2⟩ : Bplus) •
          W.act g x := W.act_smul g r x
      rw [h]
      exact Submodule.smul_mem _ _ hx
  refine ⟨Λ, ⟨Submodule.fg_span (Set.finite_range _), ?_⟩, .of_basis bΛ, hΛG, ?_⟩
  · rw [Submodule.span_span_of_tower, bW.span_eq]
  · let _ : TopologicalSpace Λ := moduleTopology Bplus Λ
    have : IsModuleTopology Bplus Λ := ⟨rfl⟩
    have : ContinuousAdd Λ := IsModuleTopology.toContinuousAdd Bplus Λ
    have hbΛ : ∀ i, (bΛ i : W) = bW i := Module.Basis.coe_span_apply hli
    have hsum : ∀ y : Λ, (y : W) = ∑ i, (bΛ.repr y i : B) • bW i := fun y => by
      conv_lhs => rw [← bΛ.sum_repr y]
      simp only [Submodule.coe_sum, Submodule.coe_smul, Subring.smul_def, hbΛ]
    have hrepr : ∀ (y : Λ) j, (bΛ.repr y j : B) = bW.repr y j := fun y j => by
      rw [hsum y, bW.repr_sum_self]
    have hmat : ∀ g i j, bW.repr (W.act g (bW i)) j =
        algebraMap ℚ_[p] B (bV.repr (ρ g (bV i)) j) := fun g i j => by
      rw [hact]
      simp [bW]
    have hF : ∀ (q : Gal(Kbar/K) × Λ) j,
        (bΛ.repr ⟨W.act q.1 q.2, hΛG q.1 q.2 q.2.2⟩ j : B) =
        ∑ i, q.1 • (bΛ.repr q.2 i : B) * algebraMap ℚ_[p] B (bV.repr (ρ q.1 (bV i)) j) := by
      rintro ⟨g, x⟩ j
      rw [hrepr]
      change bW.repr (W.act g x) j = _
      rw [hsum x]
      simp only [map_sum, W.act_smul, LinearEquiv.map_smul, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, hmat]
    have hsymm : Continuous bΛ.equivFun.symm :=
      IsModuleTopology.continuous_of_linearMap bΛ.equivFun.symm.toLinearMap
    have hcoord : ∀ i, Continuous fun y : Λ => (bΛ.repr y i : B) := fun i =>
      continuous_subtype_val.comp (IsModuleTopology.continuous_of_linearMap
        ((LinearMap.proj i).comp bΛ.equivFun.toLinearMap))
    have hV : ∀ i j, Continuous fun g : Gal(Kbar/K) => bV.repr (ρ g (bV i)) j := fun i j =>
      (IsModuleTopology.continuous_of_linearMap ((LinearMap.proj j).comp
        bV.equivFun.toLinearMap)).comp (hρ.comp (continuous_id.prodMk continuous_const))
    have key : Continuous fun q : Gal(Kbar/K) × Λ =>
        bΛ.equivFun ⟨W.act q.1 q.2, hΛG q.1 q.2 q.2.2⟩ := by
      refine continuous_pi fun j => ?_
      refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
      exact (continuous_finsetSum _ fun i _ =>
        (continuous_fst.smul ((hcoord i).comp continuous_snd)).mul
          (hcont.comp ((hV i j).comp continuous_fst))).congr fun q => (hF q j).symm
    convert hsymm.comp key using 1
    funext q
    simp

end Oracle

/-- `Gal(ℂ/ℝ)` acts continuously on `ℂ`: it is discrete and each element is `ℝ`-linear. -/
instance continuousSMul_galComplexReal_prepWitness : ContinuousSMul Gal(ℂ/ℝ) ℂ where
  continuous_smul := continuous_prod_of_discrete_left.2 fun σ =>
    LinearMap.continuous_of_finiteDimensional σ.toLinearMap

/-- The unit object `ℂ` of `Rep_ℂ(Gal(ℂ/ℝ))`: `ℂ` as a module over itself, `σ` acting by `σ`
(complex conjugation for the non-trivial `σ`). A continuous semilinear representation on a finite
(free, rank one) `ℂ`-module.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
noncomputable def complexConj_prepWitness : SemilinearRepCat Gal(ℂ/ℝ) ℂ where
  carrier := ℂ
  rep :=
    { act :=
        { toFun := fun σ => (σ.toRingEquiv.toAddEquiv.toAddMonoidHom : AddMonoid.End ℂ)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      finite := Module.Finite.self ℂ
      act_smul := fun σ b x => map_mul σ b x
      continuous_act := continuous_smul (M := Gal(ℂ/ℝ)) (X := ℂ) }

/-- The endomorphism `x ↦ 2x` of `complexConj_prepWitness` in `Rep_ℂ(Gal(ℂ/ℝ))`: `ℂ`-linear and
`Gal(ℂ/ℝ)`-equivariant, as `σ(2) = 2`; neither zero nor the identity, on a non-zero object with a
non-trivial action.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
noncomputable def complexConjTwo_prepWitness :
    SemilinearRepCat.Hom complexConj_prepWitness complexConj_prepWitness where
  hom := (2 : ℂ) • LinearMap.id
  comm σ x := by
    change (2 : ℂ) * σ (show ℂ from x) = σ (2 * show ℂ from x)
    rw [map_mul, map_ofNat]

/-- `complexConjTwo_prepWitness` is not the identity morphism of `Rep_ℂ(Gal(ℂ/ℝ))`.
Catalogue: nt-def-the-categories-rep-b-dr-g-k-and-rep-l-dr-gamma-k. -/
theorem complexConjTwo_prepWitness_ne_id :
    complexConjTwo_prepWitness ≠ 𝟙 complexConj_prepWitness := fun h => by
  have := congrArg (fun f : complexConj_prepWitness ⟶ complexConj_prepWitness =>
    f.hom (1 : ℂ)) h
  change (2 : ℂ) * 1 = 1 at this
  norm_num at this

end InvariantsSanity
