import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.LinearPeriodRing
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.Decompletion
import Mathlib.RingTheory.PowerSeries.Derivative

namespace DecompletionSanity

open CategoryTheory IntermediateField

section Connection

variable {F : Type*} [Field F]

/-- The connection is along `d/dt`: `∇₀(t v) = v + t ∇₀(v)` (not `t d/dt`, not a linear map).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
theorem conn_X_smul (V : MeromorphicConnectionCat F) (v : V) :
    V.conn (HahnSeries.single (1 : ℤ) (1 : F) • v) =
      v + HahnSeries.single (1 : ℤ) (1 : F) • V.conn v := by
  rw [V.conn_smul, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp

/-- A meromorphic connection is `F`-linear: `∇₀(c v) = c ∇₀(v)` for constants `c ∈ F`.
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
theorem conn_C_smul (V : MeromorphicConnectionCat F) (c : F) (v : V) :
    V.conn ((HahnSeries.C c : LaurentSeries F) • v) =
      (HahnSeries.C c : LaurentSeries F) • V.conn v := by
  rw [V.conn_smul, LaurentSeries.derivative_apply, HahnSeries.C_apply,
    LaurentSeries.hasseDeriv_single]
  simp

/-- Non-instance: the zero map is a meromorphic connection only on the zero space.
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
theorem subsingleton_of_conn_eq_zero (V : MeromorphicConnectionCat F) (h : ∀ v, V.conn v = 0) :
    Subsingleton V := by
  have key : ∀ v : V, v = 0 := fun v => by
    have hv := conn_X_smul V v
    rw [h, h, smul_zero, add_zero] at hv
    exact hv.symm
  exact ⟨fun a b => by rw [key a, key b]⟩

end Connection

section PowerSeries

variable {F R : Type*} [Field F] [CommRing R]

/-- `t` is not invertible in `F[[t]]` (`ι` injective): `F[[t]]` is not `F((t))`.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem mul_X_ne_one (ι : LaurentSeries F →+* R) (hι : Function.Injective ι) {u : R}
    (hu : u ∈ LaurentSeries.powerSeriesRange ι) :
    u * ι (HahnSeries.single (1 : ℤ) (1 : F)) ≠ 1 := by
  obtain ⟨g, rfl⟩ := hu
  intro h
  rw [RingHom.comp_apply, ← map_mul, ← map_one ι] at h
  have h2 := hι h
  rw [← HahnSeries.ofPowerSeries_X, ← map_mul, ← map_one (HahnSeries.ofPowerSeries ℤ F)] at h2
  have h3 := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective h2)
  simp at h3

end PowerSeries

variable (p : ℕ) (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]

set_option quotPrecheck false in
local notation "𝐇" => (pPowCyclotomic p K Kbar).fixingSubgroup

section PowerSeriesCategory

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B]

/-- The unit object: `K_∞[[t]]` itself, with its `Γ_K`-action, is an object of
`Rep_{K_∞[[t]]}(Γ_K)`.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem nonempty_powerSeries
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+* FixedPoints.cyclotomicSubring p K Kbar B)
    [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range] :
    Nonempty (SemilinearRepCat.powerSeries p K Kbar ι) :=
  ⟨{ carrier := ι.range
     rep :=
      { act := DistribMulAction.toAddMonoidEnd _ _
        finite := inferInstance
        act_smul := fun g a x => smul_mul' g a x
        continuous_act := continuous_smul } }⟩

/-- Degenerate case: the zero module (`PUnit`, trivial action) is an object of
`Rep_{K_∞[[t]]}(Γ_K)`.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem exists_subsingleton_powerSeries
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+* FixedPoints.cyclotomicSubring p K Kbar B)
    [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range] :
    ∃ X : SemilinearRepCat.powerSeries p K Kbar ι, Subsingleton X :=
  ⟨{ carrier := PUnit
     rep :=
      { act := 1
        finite := inferInstance
        act_smul := fun _ _ _ => Subsingleton.elim _ _
        continuous_act := continuous_of_const fun _ _ => Subsingleton.elim _ _ } },
    inferInstanceAs (Subsingleton PUnit)⟩

omit [IsTopologicalRing B] [ContinuousSMul Gal(Kbar/K) B] in
/-- The topology of the ring of scalars of `Rep_{K_∞[[t]]}(Γ_K)` is the de Rham topology `τ_dR` of
`K_∞[[t]]` (`PowerSeries.deRhamTopology`).
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem isInducing_rangeRestrict (Bplus : Subring B) [IsInvariantSubring Gal(Kbar/K) Bplus]
    (ι : PowerSeries (pPowCyclotomic p K Kbar) →+*
      FixedPoints.cyclotomicSubring p K Kbar Bplus) :
    @Topology.IsInducing _ _ (PowerSeries.deRhamTopology p K Kbar Bplus ι) _ ι.rangeRestrict := by
  let _ := PowerSeries.deRhamTopology p K Kbar Bplus ι
  exact Topology.IsInducing.subtypeVal.of_comp_iff.mp ⟨rfl⟩

open ComplementaryLemmas.LinearPeriodRing in
/-- For `K = ℚ_p` the ring `K̄[[t]]`, with the product topology and `γ(t) = χ(γ)t`, can stand for
`B_dR⁺`: it induces on `K_∞[[t]]` the product topology of the valuation topology of `K_∞`, for which
the continuous actions are the same as for `τ_dR` (Lemma 15.3.7). In this ring `t` is not
invertible.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem nonempty_powerSeries_padicAlgCl (p : ℕ) [Fact p.Prime] :
    Nonempty (SemilinearRepCat.powerSeries p ℚ_[p] (PadicAlgCl p) (incl p)) :=
  nonempty_powerSeries p ℚ_[p] (PadicAlgCl p) (incl p)

open ComplementaryLemmas.LinearPeriodRing in
open scoped PowerSeries.WithPiTopology in
/-- In the same example, the topology of `K_∞[[t]]` is the product topology.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem isInducing_incl_padicAlgCl (p : ℕ) [Fact p.Prime] : Topology.IsInducing (incl p) :=
  isInducing_incl

open ComplementaryLemmas.LinearPeriodRing in
/-- In the same example, `t` does not map the unit object onto itself: the objects are modules over
`K_∞[[t]]`, not over `K_∞((t))`.
Catalogue: nt-def-the-category-rep-k-infty-t-k. -/
theorem exists_X_smul_ne_padicAlgCl (p : ℕ) [Fact p.Prime] :
    ∃ (X : SemilinearRepCat.powerSeries p ℚ_[p] (PadicAlgCl p) (incl p)) (x : X),
      ∀ y : X, (incl p).rangeRestrict PowerSeries.X • y ≠ x :=
  ⟨{ carrier := (incl p).range
     rep :=
      { act := DistribMulAction.toAddMonoidEnd _ _
        finite := inferInstance
        act_smul := fun g a x => smul_mul' g a x
        continuous_act := continuous_smul } },
    (1 : (incl p).range), fun _ h => incl_X_mul_ne_one _ (congrArg Subtype.val h)⟩

end PowerSeriesCategory

section Categories

variable {B : Type*} [CommRing B] [TopologicalSpace B] [MulSemiringAction Gal(Kbar/K) B]
  (ι : LaurentSeries (pPowCyclotomic p K Kbar) →+* FixedPoints.cyclotomicSubring p K Kbar B)

/-- The lattices of `Rep_{K_∞((t))}(Γ_K)` are finite free `K_∞[[t]]`-lattices (not
`K_∞((t))`-subspaces).
Catalogue: nt-def-the-category-rep-k-t-k. -/
theorem laurent_lattice [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range]
    (W : LatticeSemilinearRepCat.laurent p K Kbar ι) :
    ∃ Λ : Submodule ((LaurentSeries.powerSeriesRange ι).comap ι.range.subtype) W.obj,
      Λ.IsLattice ι.range ∧
        Module.Free ((LaurentSeries.powerSeriesRange ι).comap ι.range.subtype) Λ := by
  obtain ⟨Λ, h, hfree, -⟩ := W.property
  exact ⟨Λ, h, hfree⟩

/-- Every object of `Rep_{K_∞((t))}(Γ_K)` is finite over `K_∞((t))` (the lattice spans it).
Catalogue: nt-def-the-category-rep-k-t-k. -/
theorem finite_laurent [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range]
    (W : LatticeSemilinearRepCat.laurent p K Kbar ι) : Module.Finite ι.range W.obj := by
  obtain ⟨Λ, hΛ, -, -⟩ := W.property
  obtain ⟨s, hs⟩ := hΛ.fg
  exact ⟨⟨s, by rw [← hΛ.span_eq_top, ← hs, Submodule.span_span_of_tower]⟩⟩

/-- The zero representation is an object of `Rep_{K_∞((t))}(Γ_K)` (lattice `0`).
Catalogue: nt-def-the-category-rep-k-t-k. -/
theorem nonempty_laurent [IsInvariantSubring (Gal(Kbar/K) ⧸ 𝐇) ι.range] :
    Nonempty (LatticeSemilinearRepCat.laurent p K Kbar ι) := by
  let Rp := (LaurentSeries.powerSeriesRange ι).comap ι.range.subtype
  let Z : SemilinearModuleCat ι.range (Gal(Kbar/K) ⧸ 𝐇) :=
    { carrier := PUnit, act := 1, act_smul := fun _ _ _ => Subsingleton.elim _ _ }
  have : Subsingleton (⊥ : Submodule Rp Z) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  exact ⟨⟨Z, ⊥, ⟨Submodule.fg_bot, eq_top_iff.2 fun x _ => by
      rw [Subsingleton.elim x 0]; exact zero_mem _⟩, Module.Free.of_subsingleton _ _,
    fun _ _ _ => (Submodule.mem_bot _).2 (Subsingleton.elim _ _),
    by let _ := moduleTopology Rp (⊥ : Submodule Rp Z)
       exact continuous_of_const fun _ _ => Subsingleton.elim _ _⟩⟩

end Categories

section Decompletion

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [MulSemiringAction Gal(Kbar/K) B] [ContinuousSMul Gal(Kbar/K) B] (Bplus : Subring B)
  [IsInvariantSubring Gal(Kbar/K) Bplus]

set_option quotPrecheck false in
local notation "𝐋" => FixedPoints.subring Bplus (pPowCyclotomic p K Kbar).fixingSubgroup

/-- For `X` killed by `t^N`, `X_f` is the union of the `Γ_K`-stable finite-dimensional
`K`-subspaces: `x ∈ X_f` iff the `K`-span of the `Γ_K`-orbit of `x` is finite-dimensional.
Catalogue: nt-def-the-decompletion-x-f-of-an-object-of-rep-l-dr-k. -/
theorem mem_decompletion_iff_of_torsion [Algebra K 𝐋] [SMulCommClass (Gal(Kbar/K) ⧸ 𝐇) K 𝐋]
    (t : 𝐋) (X : SemilinearRepCat.cyclotomic p K Kbar Bplus) [Module K X] [IsScalarTower K 𝐋 X]
    {N : ℕ} (hN : ∀ x : X, t ^ N • x = 0) (x : X) :
    x ∈ SemilinearRepCat.decompletion p K Kbar Bplus t X ↔
      FiniteDimensional K (Submodule.span K (Set.range fun γ => X.rep.act γ x)) := by
  constructor
  · intro hx
    obtain ⟨V, hV, hxV⟩ := hx N
    have hT : (Ideal.span {t ^ N} • (⊤ : Submodule 𝐋 X)).restrictScalars K ≤ V := by
      intro y hy
      rw [Submodule.restrictScalars_mem] at hy
      have h0 : Ideal.span {t ^ N} • (⊤ : Submodule 𝐋 X) ≤ ⊥ :=
        Submodule.smul_le.2 fun r hr n _ => by
          obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
          rw [Submodule.mem_bot, mul_smul, hN, smul_zero]
      rw [(Submodule.mem_bot _).1 (h0 hy)]
      exact zero_mem _
    have hle : Submodule.span K (Set.range fun γ => X.rep.act γ x) ≤ V :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun γ => by
        have h := hxV γ
        rwa [sup_eq_left.2 hT] at h)
    exact Submodule.finiteDimensional_of_le hle
  · intro hfin
    exact fun m => ⟨_, hfin, fun γ => Submodule.mem_sup_left (Submodule.subset_span ⟨γ, rfl⟩)⟩

/-- Degenerate case: if `t` is a unit then `t^m X = X` and `X_f = X`.
Catalogue: nt-def-the-decompletion-x-f-of-an-object-of-rep-l-dr-k. -/
theorem decompletion_eq_top_of_isUnit [Algebra K 𝐋] [SMulCommClass (Gal(Kbar/K) ⧸ 𝐇) K 𝐋]
    (t : 𝐋) (ht : IsUnit t) (X : SemilinearRepCat.cyclotomic p K Kbar Bplus) [Module K X]
    [IsScalarTower K 𝐋 X] : SemilinearRepCat.decompletion p K Kbar Bplus t X = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  exact fun m => ⟨⊥, inferInstance, fun γ => Submodule.mem_sup_right (by
    rw [Submodule.restrictScalars_mem]
    obtain ⟨u, hu⟩ := ht.pow m
    rw [← one_smul 𝐋 (X.rep.act γ x), ← u.mul_inv, mul_smul, hu]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top)⟩

/-- `Γ_K`-invariant vectors lie in `X_f` (e.g. `1 ∈ (L_dR⁺)_f`).
Catalogue: nt-def-the-decompletion-x-f-of-an-object-of-rep-l-dr-k. -/
theorem mem_decompletion_of_invariant [Algebra K 𝐋] [SMulCommClass (Gal(Kbar/K) ⧸ 𝐇) K 𝐋]
    (t : 𝐋) (X : SemilinearRepCat.cyclotomic p K Kbar Bplus) [Module K X] [IsScalarTower K 𝐋 X]
    (x : X) (hx : ∀ γ, X.rep.act γ x = x) :
    x ∈ SemilinearRepCat.decompletion p K Kbar Bplus t X :=
  fun _ => ⟨K ∙ x, inferInstance, fun γ => by
    rw [hx]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)⟩

/-- The unit object `L_dR⁺` of `Rep_{L_dR⁺}(Γ_K)`, `K` acting through `K → L_dR⁺`. -/
noncomputable abbrev unitObj : SemilinearRepCat.cyclotomic p K Kbar Bplus where
  carrier := 𝐋
  rep :=
    { act := DistribMulAction.toAddMonoidEnd _ _
      finite := inferInstance
      act_smul := fun g a x => smul_mul' g a x
      continuous_act := continuous_smul }

instance unitObjModule [Algebra K 𝐋] : Module K (unitObj p K Kbar Bplus) :=
  inferInstanceAs (Module K 𝐋)

instance unitObjTower [Algebra K 𝐋] : IsScalarTower K 𝐋 (unitObj p K Kbar Bplus) :=
  inferInstanceAs (IsScalarTower K 𝐋 𝐋)

/-- Test, inclusion half (Example 15.3.4: `(L_dR⁺)_f = K_∞[[t]]`): for the unit object,
`ι(K_∞[[t]]) ⊆ (L_dR⁺)_f`, when `ι(K_∞[[t]]) ⊆ L_dR⁺`, `ι(T) = t`, `γt ∈ K·t` (`γt = χ(γ)t`),
`ι` is `Γ_K`-equivariant on `K_∞`, and `K̄/K` is algebraic (so `Γ_K`-orbits in `K_∞` are finite).
Catalogue: nt-def-the-decompletion-x-f-of-an-object-of-rep-l-dr-k. -/
theorem ofPowerSeries_mem_decompletion_unit [Algebra.IsAlgebraic K Kbar] [Algebra K 𝐋]
    [SMulCommClass (Gal(Kbar/K) ⧸ 𝐇) K 𝐋]
    (ι : LaurentSeries (pPowCyclotomic p K Kbar) →+* FixedPoints.cyclotomicSubring p K Kbar B)
    (hplus : ∀ f : PowerSeries (pPowCyclotomic p K Kbar),
      (ι (HahnSeries.ofPowerSeries ℤ _ f) : B) ∈ Bplus)
    (t : 𝐋) (ht : (ι (HahnSeries.single (1 : ℤ) 1) : B) = ((t : Bplus) : B))
    (hγt : ∀ γ : Gal(Kbar/K) ⧸ 𝐇, ∃ c : K, γ • t = algebraMap K 𝐋 c * t)
    (hequiv : ∀ (σ : Gal(Kbar/K)) (a : pPowCyclotomic p K Kbar),
      ∃ b : pPowCyclotomic p K Kbar, (b : Kbar) = σ a ∧
        σ • (ι (HahnSeries.C a) : B) = ι (HahnSeries.C b))
    (x : 𝐋) (f : PowerSeries (pPowCyclotomic p K Kbar))
    (hx : (ι (HahnSeries.ofPowerSeries ℤ _ f) : B) = ((x : Bplus) : B)) :
    x ∈ SemilinearRepCat.decompletion p K Kbar Bplus t (unitObj p K Kbar Bplus) := by
  classical
  let j0 : PowerSeries (pPowCyclotomic p K Kbar) →+* Bplus :=
    ((FixedPoints.cyclotomicSubring p K Kbar B).subtype.comp
      (ι.comp (HahnSeries.ofPowerSeries ℤ _))).codRestrict Bplus hplus
  let j : PowerSeries (pPowCyclotomic p K Kbar) →+* 𝐋 :=
    j0.codRestrict _ fun g h => Subtype.ext ((ι (HahnSeries.ofPowerSeries ℤ _ g)).2 h)
  have hj : ∀ g, ((j g : Bplus) : B) = ι (HahnSeries.ofPowerSeries ℤ _ g) := fun _ => rfl
  have hjX : j PowerSeries.X = t := by
    apply Subtype.ext; apply Subtype.ext
    rw [hj, HahnSeries.ofPowerSeries_X, ht]
  have hjx : j f = x := by
    apply Subtype.ext; apply Subtype.ext
    rw [hj, hx]
  have hjC : ∀ (σ : Gal(Kbar/K)) (a : pPowCyclotomic p K Kbar), ∃ b : pPowCyclotomic p K Kbar,
      (b : Kbar) = σ a ∧
        (QuotientGroup.mk σ : Gal(Kbar/K) ⧸ 𝐇) • j (PowerSeries.C a) = j (PowerSeries.C b) :=
    fun σ a => by
      obtain ⟨b, hb, he⟩ := hequiv σ a
      refine ⟨b, hb, Subtype.ext (Subtype.ext ?_)⟩
      change σ • ((j (PowerSeries.C a) : Bplus) : B) = _
      rw [hj, hj, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_C, he]
  intro m
  have hfin : ∀ a : pPowCyclotomic p K Kbar, {b : pPowCyclotomic p K Kbar |
      ∃ σ : Gal(Kbar/K), (b : Kbar) = σ a}.Finite := fun a => by
    have hint : IsIntegral K (a : Kbar) := Algebra.IsIntegral.isIntegral _
    refine ((((minpoly K (a : Kbar)).aroots Kbar).toFinset.finite_toSet).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro b ⟨σ, hσ⟩
    simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_aroots, hσ]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [show (σ (a : Kbar)) = (σ : Kbar →ₐ[K] Kbar) a from rfl, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  let S : Set 𝐋 := ⋃ n ∈ Finset.range m, (fun b => j (PowerSeries.C b) * t ^ n) ''
    {b | ∃ σ : Gal(Kbar/K), (b : Kbar) = σ (PowerSeries.coeff n f : pPowCyclotomic p K Kbar)}
  have hS : S.Finite := (Finset.range m).finite_toSet.biUnion fun n _ => (hfin _).image _
  let V : Submodule K (unitObj p K Kbar Bplus) := Submodule.span K S
  refine ⟨V, FiniteDimensional.span_of_finite K hS, fun γ => ?_⟩
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective γ
  obtain ⟨c, hc⟩ := hγt (QuotientGroup.mk σ)
  change (QuotientGroup.mk σ : Gal(Kbar/K) ⧸ 𝐇) • x ∈ _
  rw [← hjx, PowerSeries.eq_X_pow_mul_shift_add_trunc m f, map_add, map_mul, map_pow, hjX,
    ← Polynomial.eval₂_C_X_eq_coe, Polynomial.hom_eval₂, PowerSeries.eval₂_trunc_eq_sum_range,
    smul_add, add_comm]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨b, hb, he⟩ := hjC σ (PowerSeries.coeff n f)
    rw [hjX, RingHom.comp_apply, smul_mul', smul_pow', he, hc, mul_pow, ← map_pow,
      mul_left_comm, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Set.mem_biUnion hn ⟨b, ⟨σ, hb⟩, rfl⟩
  · rw [Submodule.restrictScalars_mem, smul_mul', smul_pow', hc, mul_pow,
      show ∀ a b c : 𝐋, a * b * c = b • (a * c) from fun a b c => by rw [smul_eq_mul]; ring]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

end Decompletion

end DecompletionSanity

namespace DecompletionSanity

open HahnSeries

section Plumbing

variable {F : Type*} [Field F]

/-- The Leibniz rule for `d/dt` on `F((t))`: `(fg)' = f'g + fg'` (Mathlib has no product rule
for `LaurentSeries.derivative`; write a Laurent series as `t^{ord} · (power series)`). -/
theorem laurentDerivative_mul_prep (f g : LaurentSeries F) :
    LaurentSeries.derivative F (f * g) =
      LaurentSeries.derivative F f * g + f * LaurentSeries.derivative F g := by
  have derivative_coeff (f : LaurentSeries F) (n : ℤ) :
      (LaurentSeries.derivative F f).coeff n = ((n : F) + 1) * f.coeff (n + 1) := by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
      Ring.choose_one_right, zsmul_eq_mul]
    push_cast; ring
  have derivative_single_mul (b : ℤ) (c : F) (q : LaurentSeries F) :
      LaurentSeries.derivative F (single b c * q) =
        LaurentSeries.derivative F (single b c) * q +
          single b c * LaurentSeries.derivative F q := by
    ext n
    rw [coeff_add, derivative_coeff, coeff_single_mul, LaurentSeries.derivative_apply,
      LaurentSeries.hasseDeriv_single, coeff_single_mul, coeff_single_mul, derivative_coeff,
      Nat.cast_one, Ring.choose_one_right, zsmul_eq_mul,
      show n - (b - 1) = n + 1 - b by ring, show n - b + 1 = n + 1 - b by ring]
    push_cast; ring
  have derivative_ofPowerSeries (p : PowerSeries F) :
      LaurentSeries.derivative F (ofPowerSeries ℤ F p) =
        ofPowerSeries ℤ F (PowerSeries.derivative F p) := by
    ext n
    rw [derivative_coeff]
    change ((n : F) + 1) * ((p : LaurentSeries F)).coeff (n + 1) =
      ((PowerSeries.derivative F p : PowerSeries F) : LaurentSeries F).coeff n
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    rcases lt_or_ge n 0 with h | h
    · rw [if_pos h]
      rcases eq_or_ne n (-1) with rfl | h1
      · simp
      · rw [if_pos (by lia), mul_zero]
    · rw [if_neg (by lia), if_neg (by lia), PowerSeries.coeff_derivative]
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [show ((k : ℤ) + 1).natAbs = k + 1 by lia, Int.natAbs_natCast]
      push_cast; ring
  have hB (p q : PowerSeries F) :
      LaurentSeries.derivative F (ofPowerSeries ℤ F p * ofPowerSeries ℤ F q) =
        LaurentSeries.derivative F (ofPowerSeries ℤ F p) * ofPowerSeries ℤ F q +
          ofPowerSeries ℤ F p * LaurentSeries.derivative F (ofPowerSeries ℤ F q) := by
    rw [← map_mul, derivative_ofPowerSeries, derivative_ofPowerSeries, derivative_ofPowerSeries,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    ring
  rw [← f.single_order_mul_powerSeriesPart, ← g.single_order_mul_powerSeriesPart]
  generalize f.order = a
  generalize g.order = b
  change LaurentSeries.derivative F (single a 1 * ofPowerSeries ℤ F f.powerSeriesPart *
      (single b 1 * ofPowerSeries ℤ F g.powerSeriesPart)) = _
  generalize f.powerSeriesPart = p
  generalize g.powerSeriesPart = q
  have hs : single (a + b) (1 : F) = single a 1 * single b 1 := by
    rw [single_mul_single, mul_one]
  have e : single a (1 : F) * ofPowerSeries ℤ F p * (single b 1 * ofPowerSeries ℤ F q) =
      single (a + b) 1 * (ofPowerSeries ℤ F p * ofPowerSeries ℤ F q) := by
    rw [hs]; ring
  rw [e, derivative_single_mul, hB, hs, derivative_single_mul, derivative_single_mul,
    derivative_single_mul]
  ring

end Plumbing

section Inhabitants

/-- The unit object of `R_{F,t}`: `F((t))` itself with the connection `∇₀ = d/dt`.
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
noncomputable def laurentUnit_prep (F : Type*) [Field F] : MeromorphicConnectionCat F where
  carrier := LaurentSeries F
  conn := (LaurentSeries.derivative F).toAddMonoidHom
  conn_smul f v := laurentDerivative_mul_prep f v

/-- The unit object `ℚ((t))` of `R_{ℚ,t}`, with `∇₀ = d/dt` (Brinon–Conrad, p. 285): a
one-dimensional `ℚ((t))`-space with a nonzero connection (`∇₀(t) = 1`,
`laurentUnitRat_prepWitness_conn_X`).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
noncomputable def laurentUnitRat_prepWitness : MeromorphicConnectionCat ℚ := laurentUnit_prep ℚ

/-- The connection of the unit object is `d/dt`: `∇₀(t) = 1 ≠ 0`.
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
theorem laurentUnitRat_prepWitness_conn_X :
    laurentUnitRat_prepWitness.conn (single (1 : ℤ) (1 : ℚ) : LaurentSeries ℚ) =
      (1 : LaurentSeries ℚ) := by
  change LaurentSeries.derivative ℚ (single (1 : ℤ) (1 : ℚ)) = 1
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp [← C_apply]

/-- Multiplication by `2` on `ℚ((t))` is horizontal: a non-identity morphism of `R_{ℚ,t}`
(`twoHom_prepWitness_ne_id`).
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
noncomputable def twoHom_prepWitness :
    MeromorphicConnectionCat.Hom laurentUnitRat_prepWitness laurentUnitRat_prepWitness where
  hom := LinearMap.id + LinearMap.id
  comm v := (map_add laurentUnitRat_prepWitness.conn v v).symm

/-- `twoHom_prepWitness` is not the identity.
Catalogue: nt-def-the-category-r-k-t-of-finite-dimensional-k-t-vector-spaces-w. -/
theorem twoHom_prepWitness_ne_id : twoHom_prepWitness.hom ≠ LinearMap.id := by
  intro h
  have h1 : (1 : LaurentSeries ℚ) + 1 = 1 := LinearMap.congr_fun h (1 : LaurentSeries ℚ)
  have h2 := congrArg (fun x : LaurentSeries ℚ => x.coeff 0) h1
  simp only [coeff_add, coeff_one] at h2
  norm_num at h2

end Inhabitants

end DecompletionSanity

