import Canon.NumberTheory.ArithmeticDuality.GlobalScheme
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Complex
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.RingTheory.PowerSeries.Basic

universe u w

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

/-- `g : Spec K → Spec R` sends the point of `Spec K` to the generic point `(0)` of `Spec R`. -/
theorem genericPointMap_apply_asIdeal (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (x : Spec (.of K)) : (genericPointMap R K x).asIdeal = ⊥ := by
  change Ideal.comap (algebraMap R K) x.asIdeal = ⊥
  have := x.isPrime
  rw [Ideal.eq_bot_of_prime x.asIdeal, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).1 (IsFractionRing.injective R K)

/-- Degenerate case `R = K` (dimension `0`): the generic point of `Spec K` is the identity. -/
theorem genericPointMap_self (K : Type u) [Field K] : genericPointMap K K = 𝟙 (Spec (.of K)) := by
  rw [genericPointMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- The closed points `X'` of `X = Spec 𝓞_K` are the nonzero primes (for `K = ℚ`: the
finite primes of `ℚ`). -/
theorem mem_closedPoints_spec_ringOfIntegers_iff (K : Type u) [Field K] [NumberField K]
    (x : Spec (.of (NumberField.RingOfIntegers K))) :
    x ∈ closedPoints (Spec (.of (NumberField.RingOfIntegers K))) ↔ x.asIdeal ≠ ⊥ := by
  refine (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (R := NumberField.RingOfIntegers K) x).trans
    ⟨fun h => Ring.ne_bot_of_isMaximal_of_not_isField h (NumberField.RingOfIntegers.not_isField K),
    fun h => x.isPrime.isMaximal h⟩

/-- The generic point of a smooth complete model lands on the generic point of the curve. -/
theorem SmoothCompleteModel.genericPointMap_apply {k K : Type u} [Field k] [Field K] [Algebra k K]
    (M : SmoothCompleteModel k K) (x : Spec (.of K)) : M.genericPointMap x = genericPoint M.X := by
  have h : (Spec.map M.functionFieldIso.hom) x = IsLocalRing.closedPoint M.X.functionField :=
    (inferInstance : Subsingleton (PrimeSpectrum M.X.functionField)).elim _ _
  show M.X.fromSpecStalk _ ((Spec.map M.functionFieldIso.hom) x) = _
  rw [h]
  exact Scheme.fromSpecStalk_closedPoint

/-- The model is complete: `X → Spec k` is universally closed. -/
theorem SmoothCompleteModel.universallyClosed_toSpec {k K : Type u} [Field k] [Field K]
    [Algebra k K] (M : SmoothCompleteModel k K) : UniversallyClosed M.toSpec := by
  have := M.isProper
  infer_instance

/-- `F_v` for `K_v = K` is the pullback `g^* F` along the generic point. -/
theorem localPullback_self {K : Type u} [Field K] {X : Scheme.{u}} (g : Spec (.of K) ⟶ X)
    (A : Type w) [Category A] : localPullback g K A = Scheme.etaleTopology.overMapPullback A g := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ g = g := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  show Scheme.etaleTopology.overMapPullback A
    (Spec.map (CommRingCat.ofHom (algebraMap K K)) ≫ g) = _
  rw [h]

/-- Pseudofunctoriality: for `K → K_v → K_w`, `F_w` is `F_v` pulled back along
`Spec K_w → Spec K_v`. -/
theorem localPullback_trans {K : Type u} [Field K] {X : Scheme.{u}} (g : Spec (.of K) ⟶ X)
    (Kv Kw : Type u) [Field Kv] [Field Kw] [Algebra K Kv] [Algebra Kv Kw] [Algebra K Kw]
    [IsScalarTower K Kv Kw] (A : Type w) [Category A] :
    Nonempty (localPullback g Kw A ≅ localPullback g Kv A ⋙
      Scheme.etaleTopology.overMapPullback A (Spec.map (CommRingCat.ofHom (algebraMap Kv Kw)))) :=
  ⟨Scheme.etaleTopology.overMapPullbackCongr A (by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq]) ≪≫
    (Scheme.etaleTopology.overMapPullbackComp A _ _).symm⟩

/-- The Galois action is faithful on the tautological point `Spec Ω → Spec Ω` of the presheaf
represented by `Spec Ω`: `σ` fixes it only if `σ = 1`. -/
theorem galoisModule_yoneda_eq_one {Kv : Type u} [Field Kv] (Ω : Type u) [Field Ω]
    [Algebra Kv Ω] (σ : Ω ≃ₐ[Kv] Ω)
    (h : (galoisModule (yoneda.obj (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Kv Ω)))))
      Ω).ρ σ (𝟙 _) = 𝟙 _) : σ = 1 := by
  have h1 := congrArg CommaMorphism.left h
  change Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ 𝟙 _ = 𝟙 _ at h1
  rw [Category.comp_id, ← Spec.map_id, Spec.map_inj] at h1
  ext x
  exact congrArg (fun f => f.hom x) h1

/-- The closed point `i : Spec k → Spec R` lands on the maximal ideal. -/
theorem closedPointMap_apply_asIdeal (R : Type u) [CommRing R] [IsLocalRing R]
    (x : Spec (.of (IsLocalRing.ResidueField R))) :
    (closedPointMap R x).asIdeal = IsLocalRing.maximalIdeal R := by
  change Ideal.comap (IsLocalRing.residue R) x.asIdeal = _
  have := x.isPrime
  rw [Ideal.eq_bot_of_prime x.asIdeal, ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]

end AlgebraicGeometry

/-- For a trivial group the Tate norm `M_G → M^G` is the identity, hence an isomorphism. -/
theorem Rep.isIso_tateNorm_of_subsingleton {R G : Type u} [CommRing R] [Group G] [Fintype G]
    [Subsingleton G] (M : Rep R G) : IsIso M.tateNorm := by
  have h : M.norm.toModuleCatHom = 𝟙 _ := by
    ext x
    simp only [Rep.norm, Representation.norm]
    simp [Fintype.sum_subsingleton _ (1 : G)]
  unfold Rep.tateNorm
  rw [h, Category.id_comp]
  infer_instance

namespace Field

instance : Subsingleton (ℂ ≃ₐ[ℂ] ℂ) :=
  ⟨fun f g => AlgEquiv.ext fun x => (f.commutes x).trans (g.commutes x).symm⟩

/-- Test (complex place, `G_v = 1`): `H^r(K_v, F) = 0` for `r ≥ 1`. -/
theorem localCohomology_complex_pos (M : Rep ℤ (ℂ ≃ₐ[ℂ] ℂ)) (n : ℕ) :
    IsZero (localCohomology ℂ ℂ M ((n + 1 : ℕ) : ℤ)) :=
  (isZero_groupCohomology_succ_of_subsingleton M n).of_iso
    ((TateCohomology.isoGroupCohomology (n + 1)).app M)

/-- Test (complex place, `G_v = 1`): `H^r(K_v, F) = 0` for `r ≤ -2` (Tate, not ordinary,
cohomology: `H^0(1, M) = M`). -/
theorem localCohomology_complex_neg (M : Rep ℤ (ℂ ≃ₐ[ℂ] ℂ)) (n : ℕ) :
    IsZero (localCohomology ℂ ℂ M (-((n + 1 : ℕ) + 1 : ℤ))) :=
  (isZero_groupHomology_succ_of_subsingleton (A := M) n).of_iso
    ((TateCohomology.isoGroupHomology _ (n + 1) rfl).app M)

/-- Test (complex place) in degree `0`, where Tate cohomology is `M^G / N M` and ordinary
cohomology would be `M`: `H^0(K_v, F) = 0`. -/
theorem localCohomology_complex_zero (M : Rep ℤ (ℂ ≃ₐ[ℂ] ℂ)) :
    IsZero (localCohomology ℂ ℂ M 0) := by
  have := M.isIso_tateNorm_of_subsingleton
  change IsZero ((tateComplex M).homology 0)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (-1) 0 1 (by simp) (by simp)]
  have : Epi ((tateComplex M).sc' (-1) 0 1).f := (inferInstance : Epi M.tateNorm)
  rw [ShortComplex.exact_iff_epi]
  · infer_instance
  · exact (cancel_epi ((tateComplex M).sc' (-1) 0 1).f).1
      (by rw [ShortComplex.zero, comp_zero])

/-- Test (complex place) in degree `-1`, where Tate cohomology is `ker N / I_G M`:
`H^{-1}(K_v, F) = 0`. -/
theorem localCohomology_complex_neg_one (M : Rep ℤ (ℂ ≃ₐ[ℂ] ℂ)) :
    IsZero (localCohomology ℂ ℂ M (-1)) := by
  have := M.isIso_tateNorm_of_subsingleton
  change IsZero ((tateComplex M).homology (-1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)]
  have : Mono ((tateComplex M).sc' (-2) (-1) 0).g := (inferInstance : Mono M.tateNorm)
  rw [ShortComplex.exact_iff_mono]
  · infer_instance
  · exact (cancel_mono ((tateComplex M).sc' (-2) (-1) 0).g).1
      (by rw [ShortComplex.zero, zero_comp])

end Field

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  [DiscreteTopology A] (hA : Continuous fun p : G × A => A.ρ p.1 p.2)
  {V : Type*} {Gv : V → Type u} [∀ v, Group (Gv v)] [∀ v, TopologicalSpace (Gv v)]
  [∀ v, IsTopologicalGroup (Gv v)] [∀ v, CompactSpace (Gv v)]
  [∀ v, TotallyDisconnectedSpace (Gv v)] (ι : ∀ v, Gv v →ₜ* G)

/-- With no places, `Ш = H¹(k, A)`. -/
theorem shafarevichTate_of_isEmpty [IsEmpty V] (Av : ∀ v, Rep.{u} k (Gv v))
    [∀ v, TopologicalSpace (Av v)] [∀ v, IsTopologicalAddGroup (Av v)]
    [∀ v, ContinuousConstSMul k (Av v)] [∀ v, DiscreteTopology (Av v)]
    (hAv : ∀ v, Continuous fun p : Gv v × Av v => (Av v).ρ p.1 p.2)
    (φ : ∀ v, Rep.res (ι v).toMonoidHom A ⟶ Av v) (hφ : ∀ v, Continuous (φ v).hom) :
    shafarevichTate A hA ι Av hAv φ hφ = ⊤ :=
  iInf_of_empty _

/-- Agreement: with `A(k_v^s) = A(k^s)`, Poitou–Tate's `Ш¹_S` lies in `Ш`. -/
theorem tateShafarevich_le_shafarevichTate {W : Type*} {Gw : W → Type u} [∀ w, Group (Gw w)]
    [∀ w, Fintype (Gw w)] (κ : ∀ w, Gw w →* G) :
    tateShafarevich A hA ι κ 1 ≤ shafarevichTate A hA ι (fun v => Rep.res (ι v).toMonoidHom A)
      (fun v => by exact hA.comp ((map_continuous (ι v)).prodMap continuous_id))
      (fun _ => 𝟙 _) (fun _ => continuous_id) :=
  fun _ hx => (Submodule.mem_iInf _).2 fun v =>
    LinearMap.mem_ker.2 (congrFun (congrArg Prod.fst (LinearMap.mem_ker.1 hx)) v)

end ContinuousCohomology

namespace Field

/-- An algebraically closed field has dimension `≤ 1`. -/
theorem galoisDimensionLEOne_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    GaloisDimensionLEOne k := by
  intro K _ _ _ L _ _ _ _ y
  have : IsAlgClosed K := IsAlgClosed.of_ringEquiv k K
    (RingEquiv.ofBijective (algebraMap k K) IsAlgClosed.algebraMap_bijective_of_isIntegral)
  have hb : Function.Bijective (algebraMap K L) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  have h1 : Module.finrank K L = 1 := by
    rw [← (AlgEquiv.ofBijective (Algebra.ofId K L) hb).toLinearEquiv.finrank_eq,
      Module.finrank_self]
  exact ⟨algebraMap K L y, by rw [Algebra.norm_algebraMap, h1, pow_one]⟩

/-- `ℝ` does not have dimension `≤ 1`: `-1` is not a norm from `ℂ`. -/
theorem not_galoisDimensionLEOne_real : ¬ GaloisDimensionLEOne ℝ := by
  intro h
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  have : IsGalois ℝ ℂ := {}
  obtain ⟨z, hz⟩ := h ℝ ℂ (-1)
  rw [Algebra.norm_complex_apply] at hz
  linarith [Complex.normSq_nonneg z]

end Field

namespace TopologicalSpace

variable (S : Type u) [TopologicalSpace S]
  [HasSheafify (Opens.grothendieckTopology S) AddCommGrpCat.{u}]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u})]

/-- If `H^{n+1}(S, -)` vanishes then `cd S ≤ n`. -/
theorem cohomologicalDimension_le (n : ℕ)
    (h : ∀ F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}, Subsingleton (F.H (n + 1))) :
    cohomologicalDimension.{u, w} S ≤ n :=
  iInf₂_le n h

/-- If `H^1(S, -)` vanishes then `cd S = 0`. -/
theorem cohomologicalDimension_eq_zero
    (h : ∀ F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}, Subsingleton (F.H 1)) :
    cohomologicalDimension.{u, w} S = 0 :=
  le_antisymm (by exact_mod_cast iInf₂_le (0 : ℕ) h) zero_le

/-- Degenerate case: the empty space has `cd = 0` (`H^1(∅, F) = 0`, every
sheaf on `∅` being zero). -/
theorem cohomologicalDimension_of_isEmpty [IsEmpty S] : cohomologicalDimension.{u, w} S = 0 := by
  refine cohomologicalDimension_eq_zero S fun F => ?_
  have hF : IsZero F := by
    refine IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) F ?_
    refine Functor.isZero _ fun U => ?_
    exact (Sheaf.isTerminalOfBotCover F U.unop fun x _ => isEmptyElim x).isZero
  have : Injective F := Injective.of_iso hF.isoZero.symm inferInstance
  exact Abelian.Ext.subsingleton_of_injective _ F 0

/-- `cd S = ⊤` iff no `H^{n+1}(S, -)` vanishes identically. -/
theorem cohomologicalDimension_eq_top_iff : cohomologicalDimension.{u, w} S = ⊤ ↔
    ∀ n : ℕ, ¬ ∀ F : Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u},
      Subsingleton (F.H (n + 1)) :=
  ⟨fun h n hn => ENat.natCast_ne_top n (top_le_iff.1 (h ▸ iInf₂_le n hn)),
    fun h => iInf₂_eq_top.2 fun n hn => (h n hn).elim⟩

end TopologicalSpace

namespace TopologicalSpace

/-- `ℤ` is a projective abelian group. -/
theorem projective_uliftInt : Projective (AddCommGrpCat.of (ULift.{u} ℤ)) where
  factors {E X} f e he := by
    obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective e).1 he (f (ULift.up 1))
    refine ⟨AddCommGrpCat.ofHom ((zmultiplesHom E y).comp AddEquiv.ulift.toAddMonoidHom), ?_⟩
    ext ⟨n⟩
    change e (n • y) = f ⟨n⟩
    rw [map_zsmul, hy, ← map_zsmul]
    congr 1
    ext
    change n • (1 : ℤ) = n
    rw [smul_eq_mul, mul_one]

variable [HasSheafify (Opens.grothendieckTopology PUnit.{u + 1}) AddCommGrpCat.{u}]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology PUnit.{u + 1}) AddCommGrpCat.{u})]

/-- On a point, global sections `Γ(⊤, -)` preserve epimorphisms: a covering sieve of `⊤` contains
`⊤` itself, so an epimorphism of sheaves is surjective on global sections. -/
instance preservesEpimorphisms_sheafSections_punit :
    ((sheafSections (Opens.grothendieckTopology PUnit.{u + 1}) AddCommGrpCat.{u}).obj
      (Opposite.op ⊤)).PreservesEpimorphisms where
  preserves {F G} φ _ := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    have : Sheaf.IsLocallySurjective φ :=
      (Sheaf.isLocallySurjective_iff_epi' (φ := φ)).2 inferInstance
    obtain ⟨V, f, ⟨t, ht⟩, hx⟩ :=
      Presheaf.imageSieve_mem (Opens.grothendieckTopology PUnit.{u + 1}) φ.hom s PUnit.unit trivial
    obtain rfl : V = ⊤ := eq_top_iff.2 fun x _ => Subsingleton.elim x PUnit.unit ▸ hx
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨t, ht.trans (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)⟩

/-- A point has `cd = 0` (node characterisation 2): the constant sheaf `ℤ` is projective, being
left adjoint to `Γ(⊤, -)`, so `H^1(pt, F) = 0`. Under the `H^n`-for-`H^{n+1}` variant this is
`1`, since `H^0(pt, ℤ) = ℤ ≠ 0`. -/
theorem cohomologicalDimension_punit : cohomologicalDimension.{u, w} PUnit.{u + 1} = 0 := by
  have : Projective ((constantSheaf (Opens.grothendieckTopology PUnit.{u + 1})
      AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift ℤ))) :=
    (constantSheafAdj _ _ isTerminalTop).map_projective _ projective_uliftInt
  exact cohomologicalDimension_eq_zero PUnit.{u + 1} fun F =>
    Abelian.Ext.subsingleton_of_projective _ F 0

end TopologicalSpace

namespace CategoryTheory.CohomologicalSpectralSequence

variable {C : Type*} [Category C] [Abelian C] {E : CohomologicalSpectralSequence C 2}
  {L : ℕ → C}

/-- The edge `L^0 ≅ E₂^{0,0}`. -/
theorem Abutment.nonempty_iso_zero (h : E.Abutment L) : Nonempty (L 0 ≅ (E.page 2).X (0, 0)) := by
  have hz : IsZero ((h.filtration 0 1 : Subobject (L 0)) : C) := by
    rw [show h.filtration 0 1 = ⊥ from h.filtration_succ 0]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  exact ⟨(Subobject.isoOfEqMk ⊤ (𝟙 (L 0)) (Subobject.top_eq_id _)).symm ≪≫
    Subobject.isoOfEq _ _ (h.filtration_zero 0).symm ≪≫ cokernelZeroIsoTarget.symm ≪≫
    cokernelIsoOfEq (hz.eq_of_src 0 (Subobject.ofLE _ _ (h.filtration_antitone (0 + 0)
      (Nat.le_succ 0)))) ≪≫ h.iso 0 0 ≪≫ E.pageXIsoOfEq _ _ 2 (by omega)⟩

/-- The edge `E₂^{1,0} ↪ L^1`. -/
theorem Abutment.exists_mono_one (h : E.Abutment L) :
    ∃ f : (E.page 2).X (1, 0) ⟶ L 1, Mono f := by
  have hz : IsZero ((h.filtration 1 2 : Subobject (L 1)) : C) := by
    rw [show h.filtration 1 2 = ⊥ from h.filtration_succ 1]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  let e : ((h.filtration 1 1 : Subobject (L 1)) : C) ≅ (E.page 2).X (1, 0) :=
    cokernelZeroIsoTarget.symm ≪≫ cokernelIsoOfEq (hz.eq_of_src 0 (Subobject.ofLE _ _
      (h.filtration_antitone (1 + 0) (Nat.le_succ 1)))) ≪≫ h.iso 1 0 ≪≫
      E.pageXIsoOfEq _ _ 2 (by omega)
  exact ⟨e.inv ≫ (h.filtration 1 1).arrow, inferInstance⟩

/-- `L^1 / F^1 L^1 ≅ E_∞^{0,1} = E₃^{0,1}` (not `E₂^{0,1}`: `d₂ : E₂^{0,1} → E₂^{2,0}`). -/
theorem Abutment.nonempty_iso_page_three (h : E.Abutment L) :
    Nonempty (cokernel (Subobject.ofLE _ _ (h.filtration_antitone 1 (Nat.le_succ 0))) ≅
      (E.page 3).X (0, 1)) :=
  ⟨h.iso 0 1 ≪≫ E.pageXIsoOfEq _ _ 3 (by omega)⟩

end CategoryTheory.CohomologicalSpectralSequence

namespace PoincareDualitySpectralSequence

variable {Λ : Type u} [Ring Λ] [HasExt.{u} (ModuleCat.{u} Λ)] {d : ℕ} {H : ℕ → ModuleCat.{u} Λ}
  {HBM : ℤ → AddCommGrpCat.{u}}

/-- The top Borel–Moore group is the `Λ`-dual: `H̃^BM_{2d} ≅ Ext⁰_Λ(H̃_0, Λ)`. -/
theorem nonempty_iso_top (P : PoincareDualitySpectralSequence Λ d H HBM) :
    Nonempty (HBM (2 * d) ≅ AddCommGrpCat.of (Abelian.Ext (H 0) (.of Λ Λ) 0)) := by
  obtain ⟨e⟩ := P.abutment.nonempty_iso_zero
  exact ⟨eqToIso (congrArg HBM (by simp)) ≪≫ e ≪≫ P.e₂Iso 0 0⟩

/-- `Ext¹_Λ(H̃_0, Λ) ↪ H̃^BM_{2d-1}`. -/
theorem exists_mono_ext_one (P : PoincareDualitySpectralSequence Λ d H HBM) :
    ∃ f : AddCommGrpCat.of (Abelian.Ext (H 0) (.of Λ Λ) 1) ⟶ HBM (2 * d - 1), Mono f := by
  obtain ⟨f, hf⟩ := P.abutment.exists_mono_one
  exact ⟨(P.e₂Iso 1 0).inv ≫ f ≫ eqToHom (congrArg HBM (by simp)), inferInstance⟩

end PoincareDualitySpectralSequence

namespace IsDiscreteValuationRing.CompleteOfCharP

/-- `ℤ_p` (characteristic `0`) is not a §III.7 ring. -/
theorem not_padicInt (p : ℕ) [Fact p.Prime] (q : ℕ) : ¬ CompleteOfCharP ℤ_[p] q := fun h =>
  h.ne_zero (CharP.eq ℤ_[p] h.charP (CharP.ofCharZero ℤ_[p]))

/-- The characteristic of a §III.7 ring is a prime. -/
theorem prime {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ}
    (h : CompleteOfCharP R p) : p.Prime := by
  have := h.charP
  exact (CharP.char_is_prime_or_zero R p).resolve_right h.ne_zero

end IsDiscreteValuationRing.CompleteOfCharP

namespace Representation.StableLattice

variable {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]

/-- `0` is never a stable lattice in `V = ℚ_ℓ`. -/
theorem carrier_ne_bot {ρ : Representation ℚ_[ℓ] G ℚ_[ℓ]} (T : ρ.StableLattice) :
    T.carrier ≠ ⊥ := by
  intro h
  have := T.isLattice.span_eq_top
  rw [h, Submodule.bot_coe, Submodule.span_zero_singleton] at this
  exact bot_ne_top this

/-- `ℤ_ℓ ⊆ ℚ_ℓ` is not stable under `ℚ_ℓ^×` acting by multiplication (`ℓ⁻¹ ∉ ℤ_ℓ`). -/
theorem carrier_ne_padicInt
    (T : (Representation.ofDistribMulAction ℚ_[ℓ] ℚ_[ℓ]ˣ ℚ_[ℓ]).StableLattice) :
    T.carrier ≠ Submodule.span ℤ_[ℓ] {1} := by
  intro h
  have hℓ : (ℓ : ℚ_[ℓ])⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)
  have hm := T.mapsTo (Units.mk0 _ hℓ) 1 (h ▸ Submodule.subset_span rfl)
  rw [h, Representation.ofDistribMulAction_apply_apply, Units.smul_mk0, smul_eq_mul, mul_one,
    Submodule.mem_span_singleton] at hm
  obtain ⟨a, ha⟩ := hm
  rw [Algebra.smul_def, mul_one] at ha
  have h1 : ‖(algebraMap ℤ_[ℓ] ℚ_[ℓ] a)‖ ≤ 1 := PadicInt.norm_le_one a
  rw [ha, norm_inv, Padic.norm_p, inv_inv] at h1
  exact absurd h1 (not_le.2 (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt))

/-- `ρ_T` takes values in `Aut_{ℤ_ℓ}(T)`: each `ρ_T(g)` is bijective, with inverse `ρ_T(g⁻¹)`. -/
theorem rep_bijective {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] G V} (T : ρ.StableLattice) (g : G) :
    Function.Bijective (T.rep g) := by
  refine ⟨fun x y h => Subtype.ext ?_, fun y => ⟨⟨ρ g⁻¹ y, T.mapsTo g⁻¹ y y.2⟩, Subtype.ext ?_⟩⟩
  · have h1 : ρ g (x : V) = ρ g y := congrArg Subtype.val h
    simpa using congrArg (ρ g⁻¹) h1
  · show ρ g (ρ g⁻¹ y) = y
    simp

/-- `ρ_T` is the restriction of `ρ`: `T ↪ V` is `G`-equivariant. -/
theorem coe_rep_apply {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [Module ℤ_[ℓ] V]
    [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] G V} (T : ρ.StableLattice) (g : G)
    (x : T.carrier) : (T.rep g x : V) = ρ g x :=
  rfl

end Representation.StableLattice

namespace GlobalSchemeSanity

noncomputable section

section TwoStep

variable {C : Type*} [Category C] [Abelian C]

/-- The page with objects `X` and all differentials zero. -/
def collapsedPage (X : ℤ × ℤ → C) (r : ℤ) :
    HomologicalComplex C (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X := X
  d _ _ := 0

/-- The spectral sequence with page `X` for every `r ≥ 2` and all differentials zero. -/
def collapsed (X : ℤ × ℤ → C) : CohomologicalSpectralSequence C 2 where
  page r _ := collapsedPage X r
  iso r _ pq _ _ := ((collapsedPage X r).isoHomologyπ _ pq rfl rfl).symm ≪≫
    (collapsedPage X r).iCyclesIso pq _ rfl rfl

variable (X : ℤ × ℤ → C) (M : C) (S : Subobject M)

/-- `L^0 = E^{0,0}`, `L^1 = M`, `L^n = E^{n,0}` for `n ≥ 2`. -/
def twoStepL : ℕ → C
  | 0 => X (((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ))
  | 1 => M
  | n + 2 => X (((n + 2 : ℕ) : ℤ), ((0 : ℕ) : ℤ))

/-- `F^p L^1`: `L^1 ⊇ S ⊇ 0`; `F^p L^n = L^n` for `p ≤ n`, `0` after, when `n ≠ 1`. -/
def twoStepFiltration : ∀ n : ℕ, ℕ → Subobject (twoStepL X M n)
  | 1, 0 => ⊤
  | 1, 1 => S
  | 1, _ + 2 => ⊥
  | n, p => if p ≤ n then ⊤ else ⊥

lemma twoStepFiltration_of_ne (n p : ℕ) (hn : n ≠ 1) :
    twoStepFiltration X M S n p = if p ≤ n then ⊤ else ⊥ := by
  match n, hn with
  | 0, _ => rfl
  | _ + 2, _ => rfl

lemma twoStepFiltration_zero (n : ℕ) : twoStepFiltration X M S n 0 = ⊤ := by
  match n with
  | 1 => rfl
  | 0 | _ + 2 => rw [twoStepFiltration_of_ne _ _ _ _ _ (by omega), if_pos (Nat.zero_le _)]

lemma twoStepFiltration_succ (n : ℕ) : twoStepFiltration X M S n (n + 1) = ⊥ := by
  match n with
  | 1 => rfl
  | 0 | _ + 2 => rw [twoStepFiltration_of_ne _ _ _ _ _ (by omega), if_neg (by omega)]

lemma twoStepFiltration_antitone (n : ℕ) : Antitone (twoStepFiltration X M S n) := by
  intro p p' h
  match n with
  | 1 =>
    match p, p' with
    | 0, _ => exact le_top
    | 1, 0 => omega
    | 1, 1 => exact le_rfl
    | 1, _ + 2 => exact bot_le
    | _ + 2, 0 => omega
    | _ + 2, 1 => omega
    | _ + 2, _ + 2 => exact le_rfl
  | 0 | _ + 2 =>
    rw [twoStepFiltration_of_ne _ _ _ _ _ (by omega), twoStepFiltration_of_ne _ _ _ _ _ (by omega)]
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

variable {X M S}

lemma isZero_cokernel_ofLE_of_eq {Y : C} {A B : Subobject Y} (h : A ≤ B) (e : A = B) :
    IsZero (cokernel (Subobject.ofLE A B h)) := by
  subst e
  rw [Subobject.ofLE_refl]
  exact isZero_cokernel_of_epi _

/-- `F/0 ≅ F`. -/
def cokernelOfLEBotIso {Y : C} {A B : Subobject Y} (h : A ≤ B) (e : A = ⊥) :
    cokernel (Subobject.ofLE A B h) ≅ (B : C) :=
  have hz : IsZero (A : C) := by
    rw [e]
    exact (isZero_zero C).of_iso Subobject.botCoeIsoZero
  cokernelIsoOfEq (hz.eq_of_src _ 0) ≪≫ cokernelZeroIsoTarget

/-- `Y/A ≅ coker(A ↪ Y)`. -/
def cokernelOfLETopIso {Y : C} {A B : Subobject Y} (h : A ≤ B) (e : B = ⊤) :
    cokernel (Subobject.ofLE A B h) ≅ cokernel A.arrow := by
  subst e
  exact (cokernelCompIsIso (Subobject.ofLE A ⊤ h) (⊤ : Subobject Y).arrow).symm ≪≫
    cokernelIsoOfEq (Subobject.ofLE_arrow h)

/-- `⊤ ≅ Y`. -/
def topIso (Y : C) : ((⊤ : Subobject Y) : C) ≅ Y := asIso (⊤ : Subobject Y).arrow

variable (X M S)

/-- A collapsed spectral sequence whose `E₂` has, off the row `q = 0`, only `E₂^{0,1}`, abutting to
`L^1 = M` with `F^1 L^1 = S ≅ E^{1,0}` and `L^1 / S ≅ E^{0,1}`, and to `L^n = E^{n,0}` otherwise. -/
def twoStepAbutment (hX : ∀ pq : ℤ × ℤ, (pq.1 < 0 ∨ pq.2 < 0) → IsZero (X pq))
    (hrow : ∀ p q : ℕ, 1 ≤ q → (p, q) ≠ (0, 1) → IsZero (X (p, q)))
    (e₁₀ : (S : C) ≅ X (((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)))
    (e₀₁ : cokernel S.arrow ≅ X (((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ))) :
    (collapsed X).Abutment (twoStepL X M) where
  isFirstQuadrant _ _ pq h := hX pq h
  filtration := twoStepFiltration X M S
  filtration_zero := twoStepFiltration_zero X M S
  filtration_antitone := twoStepFiltration_antitone X M S
  filtration_succ := twoStepFiltration_succ X M S
  iso p q := match p, q with
    | 0, 0 => cokernelOfLEBotIso _ (twoStepFiltration_succ X M S 0) ≪≫
        Subobject.isoOfEq _ _ (twoStepFiltration_zero X M S 0) ≪≫ topIso _
    | 0, 1 => cokernelOfLETopIso _ rfl ≪≫ e₀₁
    | 1, 0 => cokernelOfLEBotIso _ rfl ≪≫ e₁₀
    | 0, q + 2 => (isZero_cokernel_ofLE_of_eq _ (by
        rw [twoStepFiltration_of_ne _ _ _ _ _ (by omega),
          twoStepFiltration_of_ne _ _ _ _ _ (by omega), if_pos (by omega), if_pos (by omega)])).iso
        (hrow 0 (q + 2) (by omega) (by simp))
    | p + 1, q + 1 => (isZero_cokernel_ofLE_of_eq _ (by
        rw [twoStepFiltration_of_ne _ _ _ _ _ (by omega),
          twoStepFiltration_of_ne _ _ _ _ _ (by omega), if_pos (by omega), if_pos (by omega)])).iso
        (hrow (p + 1) (q + 1) (by omega) (by simp))
    | p + 2, 0 => cokernelOfLEBotIso _ (twoStepFiltration_succ X M S (p + 2)) ≪≫
        Subobject.isoOfEq _ _ (by rw [twoStepFiltration_of_ne _ _ _ _ _ (by omega),
          if_pos le_rfl]) ≪≫ topIso _

end TwoStep

section ZModFour

/-- `E₂ = ℤ/2` at `(0, 1)` and `(1, 0)`, `0` elsewhere. -/
def zmodPage (pq : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if pq = (0, 1) ∨ pq = (1, 0) then AddCommGrpCat.of (ZMod 2) else AddCommGrpCat.of PUnit

lemma isZero_zmodPage (pq : ℤ × ℤ) (h : ¬ (pq = (0, 1) ∨ pq = (1, 0))) :
    IsZero (zmodPage pq) := by
  rw [zmodPage, if_neg h]
  exact AddCommGrpCat.isZero_of_subsingleton _

lemma zmodPage_eq (pq : ℤ × ℤ) (h : pq = (0, 1) ∨ pq = (1, 0)) :
    zmodPage pq = AddCommGrpCat.of (ZMod 2) := by
  rw [zmodPage, if_pos h]

/-- `ℤ/2 ↪ ℤ/4`, `x ↦ 2x`. -/
def twoZModFour : ZMod 2 →+ ZMod 4 where
  toFun x := 2 * (x.val : ZMod 4)
  map_zero' := rfl
  map_add' := by decide

/-- `ℤ/4 ↠ ℤ/2`. -/
def zmodFourModTwo : ZMod 4 →+ ZMod 2 where
  toFun x := (x.val : ZMod 2)
  map_zero' := rfl
  map_add' := by decide

/-- `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
def zmodFourComplex : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom twoZModFour) (AddCommGrpCat.ofHom zmodFourModTwo) (by
    ext x
    change zmodFourModTwo (twoZModFour x) = 0
    revert x
    decide)

instance : Mono (AddCommGrpCat.ofHom twoZModFour) :=
  (AddCommGrpCat.mono_iff_injective _).2 fun a b h => by
    have key : ∀ a b : ZMod 2, twoZModFour a = twoZModFour b → a = b := by decide
    exact key a b h

instance : Epi zmodFourComplex.g :=
  (AddCommGrpCat.epi_iff_surjective _).2 fun y => by
    have key : ∀ y : ZMod 2, ∃ x : ZMod 4, zmodFourModTwo x = y := by decide
    exact key y

lemma zmodFourComplex_exact : zmodFourComplex.Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  have key : ∀ x : ZMod 4, zmodFourModTwo x = 0 → ∃ y : ZMod 2, twoZModFour y = x := by decide
  exact key x hx

/-- `E₂^{0,1} = E₂^{1,0} = ℤ/2` abutting to `L^1 = ℤ/4` with
the non-split filtration `F^1 L^1 = 2ℤ/4`; `L^n = 0` for `n ≠ 1`. -/
def zmodFourAbutment :
    (collapsed zmodPage).Abutment (twoStepL zmodPage (AddCommGrpCat.of (ZMod 4))) :=
  twoStepAbutment zmodPage (AddCommGrpCat.of (ZMod 4))
    (Subobject.mk (AddCommGrpCat.ofHom twoZModFour))
    (fun pq h => isZero_zmodPage pq (by
      rcases pq with ⟨a, b⟩
      simp only [Prod.mk.injEq]
      omega))
    (fun p q hq hpq => isZero_zmodPage _ (by
      simp only [Prod.mk.injEq, ne_eq] at hpq ⊢
      omega))
    (Subobject.underlyingIso _ ≪≫ eqToIso (zmodPage_eq _ (by simp)).symm)
    (cokernelIsoOfEq (Subobject.underlyingIso_hom_comp_eq_mk _).symm ≪≫
      cokernelEpiComp _ _ ≪≫
      (colimit.isColimit _).coconePointUniqueUpToIso zmodFourComplex_exact.gIsCokernel ≪≫
      eqToIso (zmodPage_eq _ (by simp)).symm)

end ZModFour

section Iwasawa

variable (p : ℕ) [Fact p.Prime]

/-- `H̃_0 = Λ/(T)`, `H̃_1 = Λ`, `H̃_k = 0` for `k ≥ 2`, over `Λ = Λ(ℤ_p) = ℤ_p[[T]]`. -/
def iwasawaHomology : ℕ → ModuleCat.{0} (PowerSeries ℤ_[p])
  | 0 => ModuleCat.of _ (PowerSeries ℤ_[p] ⧸ Ideal.span {(PowerSeries.X : PowerSeries ℤ_[p])})
  | 1 => ModuleCat.of _ (PowerSeries ℤ_[p])
  | _ + 2 => ModuleCat.of _ PUnit

/-- `E₂^{j,k} = Ext^j_Λ(H̃_k, Λ)` on the first quadrant, `0` off it. -/
def iwasawaPage (jk : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if 0 ≤ jk.1 ∧ 0 ≤ jk.2 then
    AddCommGrpCat.of (Abelian.Ext (iwasawaHomology p jk.2.toNat)
      (ModuleCat.of (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p])) jk.1.toNat)
  else AddCommGrpCat.of PUnit

lemma iwasawaPage_natCast (j k : ℕ) : iwasawaPage p (j, k) =
    AddCommGrpCat.of (Abelian.Ext (iwasawaHomology p k)
      (ModuleCat.of (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p])) j) := by
  simp [iwasawaPage]

lemma isZero_iwasawaPage (j k : ℕ) (hk : 1 ≤ k) (hjk : (j, k) ≠ (0, 1)) :
    IsZero (iwasawaPage p (j, k)) := by
  rw [iwasawaPage_natCast]
  have : Subsingleton (Abelian.Ext (iwasawaHomology p k)
      (ModuleCat.of (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p])) j) := by
    match k, j, hk, hjk with
    | 1, 0, _, h => exact absurd rfl h
    | 1, j + 1, _, _ =>
      have : Projective (iwasawaHomology p 1) := ModuleCat.projective_of_categoryTheory_projective
        (ModuleCat.of (PowerSeries ℤ_[p]) (PowerSeries ℤ_[p]))
      exact Abelian.Ext.subsingleton_of_projective (iwasawaHomology p 1) _ j
    | k + 2, j, _, _ =>
      have hz : IsZero (iwasawaHomology p (k + 2)) :=
        ModuleCat.isZero_of_subsingleton (ModuleCat.of (PowerSeries ℤ_[p]) PUnit)
      rcases j with _ | j
      · exact Abelian.Ext.homEquiv₀.subsingleton_congr.2 ⟨fun f g => hz.eq_of_src f g⟩
      · have : Projective (iwasawaHomology p (k + 2)) := hz.projective
        exact Abelian.Ext.subsingleton_of_projective _ _ j
  exact @AddCommGrpCat.isZero_of_subsingleton _ this

/-- `L^1 = E₂^{1,0} ⊕ E₂^{0,1}`. -/
abbrev iwasawaL1 : AddCommGrpCat.{0} :=
  iwasawaPage p (((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) ⊞ iwasawaPage p (((0 : ℕ) : ℤ), ((1 : ℕ) : ℤ))

/-- `H̃^BM_m = L^{2-m}`. -/
def iwasawaBorelMoore (m : ℤ) : AddCommGrpCat.{0} :=
  twoStepL (iwasawaPage p) (iwasawaL1 p) (2 - m).toNat

/-- Over the Iwasawa algebra
`Λ = Λ(ℤ_p) = ℤ_p[[T]]` with `H̃_0 = Λ/(T)`, `H̃_1 = Λ`, `d = 1`: the antidiagonal `j + k = 1`
carries `E₂^{1,0} = Ext¹_Λ(Λ/(T), Λ) ≅ Λ/(T)` and `E₂^{0,1} = Hom_Λ(Λ, Λ) = Λ`, both nonzero, and
`H̃^BM_1` is filtered with `F^1 = E₂^{1,0}`. -/
def iwasawaPoincareDuality :
    PoincareDualitySpectralSequence (PowerSeries ℤ_[p]) 1 (iwasawaHomology p)
      (iwasawaBorelMoore p) where
  E := collapsed (iwasawaPage p)
  e₂Iso j k := eqToIso (iwasawaPage_natCast p j k)
  abutment := by
    have h : twoStepL (iwasawaPage p) (iwasawaL1 p) =
        fun n : ℕ => iwasawaBorelMoore p (2 * ((1 : ℕ) : ℤ) - n) := by
      funext n
      simp only [iwasawaBorelMoore]
      congr 1
      omega
    exact cast (congrArg (CohomologicalSpectralSequence.Abutment (collapsed (iwasawaPage p))) h)
      (twoStepAbutment (iwasawaPage p) (iwasawaL1 p) (Subobject.mk biprod.inl)
        (fun jk hjk => by
          rw [iwasawaPage, if_neg (by omega)]
          exact AddCommGrpCat.isZero_of_subsingleton _)
        (fun j k hk hjk => isZero_iwasawaPage p j k hk hjk)
        (Subobject.underlyingIso _)
        (cokernelIsoOfEq (Subobject.underlyingIso_hom_comp_eq_mk _).symm ≪≫
          cokernelEpiComp _ _ ≪≫
          (colimit.isColimit _).coconePointUniqueUpToIso (biprod.isCokernelInlCokernelFork _ _)))

end Iwasawa

end

end GlobalSchemeSanity

