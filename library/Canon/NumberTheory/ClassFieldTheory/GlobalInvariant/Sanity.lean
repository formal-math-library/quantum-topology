import Canon.NumberTheory.ClassFieldTheory.GlobalInvariant
import Mathlib.Algebra.Central.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

noncomputable section

open IsDedekindDomain HeightOneSpectrum NumberField CategoryTheory Module WithZero

namespace GlobalInvariantSanity

universe u

/-- `F` as a central simple algebra over itself, the representative of the trivial class. -/
private abbrev selfCSA (F : Type u) [Field F] : CSA.{u, u} F := ⟨AlgCat.of F F⟩

/-- A division algebra of `K`-dimension `1` has invariant `0`, whatever the Hasse datum. -/
private lemma hasseInvariant_eq_zero_of_finrank_eq_one {F : Type u} [Field F]
    (v : Valuation F ℤᵐ⁰) (D : Type*) [DivisionRing D] [Algebra F D] (hD : finrank F D = 1) :
    v.hasseInvariant D = 0 := by
  unfold Valuation.hasseInvariant
  split_ifs with h
  · rw [QuotientAddGroup.eq_zero_iff, Valuation.extendAddVal, hD, Nat.cast_one, div_one]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-log (v (Algebra.norm F (h.2.some.γ : D))),
      by simp only [neg_smul, zsmul_eq_mul, mul_one]⟩
  · rfl

/-- The trivial class `[F] ∈ Br(F)` has local invariant `0`. -/
private lemma localInvariant_trivial {F : Type u} [Field F] (v : Valuation F ℤᵐ⁰) :
    BrauerGroup.localInvariant v (Quotient.mk _ (selfCSA F)) = 0 := by
  classical
  have hK : ∀ a : selfCSA F, IsUnit a ∨ a = 0 := by
    show ∀ a : F, IsUnit a ∨ a = 0
    intro a
    by_cases ha : a = 0
    · exact Or.inr ha
    · exact Or.inl (isUnit_iff_ne_zero.2 ha)
  have hK1 : finrank F (selfCSA F) = 1 := finrank_self F
  have h : ∃ n : ℕ, ∃ D : CSA.{u, u} F,
      (∀ a : D, IsUnit a ∨ a = 0) ∧
        Quotient.mk _ D = (Quotient.mk _ (selfCSA F) : BrauerGroup.{u, u} F) ∧
        finrank F D = n := ⟨1, selfCSA F, hK, rfl, hK1⟩
  rw [BrauerGroup.localInvariant, dif_pos h]
  have hle : Nat.find h ≤ 1 := Nat.find_min' h ⟨selfCSA F, hK, rfl, hK1⟩
  have hn := (Nat.find_spec h).choose_spec.2.2
  have hpos : 0 < finrank F (Nat.find_spec h).choose := Module.finrank_pos
  let _ := DivisionRing.ofIsUnitOrEqZero (Nat.find_spec h).choose_spec.1
  exact hasseInvariant_eq_zero_of_finrank_eq_one v _ (by omega)

/-- Exactness in `Rep k G` is exactness of the underlying linear maps. (Stated for a general `k`:
at `k = ℤ` the `forget₂` instance meets the two `Module ℤ` structures on a representation.) -/
private lemma rep_exact_of_range_eq_ker {k G : Type} [CommRing k] [Group G]
    (S : ShortComplex (Rep k G))
    (h : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap) : S.Exact :=
  (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful _ <|
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 h

section IdeleClass

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (ρ : IdeleGroup.GaloisAction K L)

/-- Degenerate: `H²(K/K) = 0`, the Galois group of `K/K` being trivial.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
theorem ideleClassH2_self_isZero (ρ : IdeleGroup.GaloisAction K K) :
    Limits.IsZero ρ.ideleClassH2 := by
  have : Subsingleton Gal(K/K) :=
    ⟨fun σ τ => AlgEquiv.ext fun x => (σ.commutes x).trans (τ.commutes x).symm⟩
  exact isZero_groupCohomology_succ_of_subsingleton _ 1

/-- Principal idèles `(x, x, …)`, `x ∈ L^×`, map to `0` in `C_L`.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
theorem ideleClassProj_principal (x : Lˣ) :
    ρ.ideleClassProj.hom (Additive.ofMul (IdeleGroup.principal L x)) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    (show Additive.toMul (Additive.ofMul (IdeleGroup.principal L x)) ∈
      (IdeleGroup.principal L).range from MonoidHom.mem_range.2 ⟨x, rfl⟩)

/-- The projection `I_L → C_L` is surjective.
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
theorem ideleClassProj_surjective : Function.Surjective ρ.ideleClassProj.hom := by
  intro c
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective
    (Subgroup.toAddSubgroup (IdeleGroup.principal L).range).toIntSubmodule c
  exact ⟨a, rfl⟩

/-- `σ ∈ Gal(L/K)` acts on `I_L` by `ρ σ` (a left action, not through `σ⁻¹`).
Catalogue: nt-not-h-2-l-k-for-a-galois-extension-of-number-fields-via-the-idel. -/
theorem ideleRep_ρ_apply (σ : Gal(L/K)) (a : IdeleGroup L) :
    ρ.ideleRep.ρ σ (Additive.ofMul a) = Additive.ofMul (ρ.toHom σ a) := rfl

/-- `ρ` commutes with the principal embedding: `ρ σ (y, y, …) = (σ y, σ y, …)` for `y ∈ L^×`
(the equivariance proved inside `ideleClassRep`, restated). -/
theorem toHom_principal (σ : Gal(L/K)) (y : Lˣ) :
    ρ.toHom σ (IdeleGroup.principal L y) = IdeleGroup.principal L (σ • y) := by
  refine Prod.ext (funext fun w => Units.ext ?_) (Subtype.ext (funext fun w => Units.ext ?_))
  · have hw : w.LiesOver (w.comap (algebraMap K L)) := ⟨rfl⟩
    exact (congrFun (ρ.infinite_apply σ (IdeleGroup.principal L y) _) ⟨w, hw⟩).trans
      (congrFun ((ρ.aboveInfinite _).map_diag σ y) ⟨w, hw⟩)
  · let v : HeightOneSpectrum (𝓞 K) := ⟨w.asIdeal.under (𝓞 K),
      (haveI := w.isPrime; inferInstance), Ideal.under_ne_bot (𝓞 K) w.ne_bot⟩
    have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    exact (congrFun (ρ.finite_apply σ (IdeleGroup.principal L y) v) ⟨w, hw⟩).trans
      (congrFun ((ρ.aboveFinite v).map_diag σ y) ⟨w, hw⟩)

/-- The principal embedding `L^× → I_L` is injective (read off at any infinite place). -/
theorem principal_injective : Function.Injective (IdeleGroup.principal L) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace L))
  have h := congrArg (fun a : IdeleGroup L => ((a.1 w : w.Completionˣ) : w.Completion)) hx
  exact Units.ext ((algebraMap L w.Completion).injective (by rw [Units.val_one, map_one]; exact h))

variable (K L) in
/-- `L^×` as a `Gal(L/K)`-module (written additively). -/
abbrev unitsRep : Rep ℤ Gal(L/K) := Rep.ofMulDistribMulAction Gal(L/K) Lˣ

/-- The principal embedding `L^× → I_L` as a morphism of `Gal(L/K)`-modules. -/
def principalHom : unitsRep K L ⟶ ρ.ideleRep :=
  Rep.ofHom ⟨(IdeleGroup.principal L).toAdditive.toIntLinearMap, fun σ => by
    ext y
    exact congrArg Additive.ofMul (toHom_principal ρ σ y.toMul).symm⟩

/-- The short complex `L^× → I_L → C_L` of `Gal(L/K)`-modules. -/
def ideleShortComplex : ShortComplex (Rep ℤ Gal(L/K)) :=
  ShortComplex.mk (principalHom ρ) ρ.ideleClassProj <| by
    ext y
    exact ideleClassProj_principal ρ y.toMul

/-- `1 → L^× → I_L → C_L → 1` is short exact. -/
theorem ideleShortComplex_shortExact : (ideleShortComplex ρ).ShortExact where
  exact := rep_exact_of_range_eq_ker _ <| le_antisymm
    (by
      rintro _ ⟨y, rfl⟩
      exact ideleClassProj_principal ρ y.toMul)
    (fun x hx => by
      obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
      exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩)
  mono_f := (Rep.mono_iff_injective _).2 fun _ _ h =>
    Additive.toMul.injective (principal_injective (congrArg Additive.toMul h))
  epi_g := (Rep.epi_iff_surjective _).2 (ideleClassProj_surjective ρ)

/-- Exactness at `H²(L/K)`: `H²(L/K)'` is the kernel of the connecting map
`δ : H²(G, C_L) → H³(G, L^×)` of `1 → L^× → I_L → C_L → 1`.
Catalogue: nt-con-h-2-l-k-the-image-of-the-local-brauer-groups-in-h-2-l-k. -/
theorem localBrauerImage_eq_ker_δ :
    ρ.localBrauerImage =
      LinearMap.ker (groupCohomology.δ (ideleShortComplex_shortExact ρ) 2 3 rfl).hom :=
  (groupCohomology.mapShortComplex₃_exact (ideleShortComplex_shortExact ρ)
    (i := 2) rfl).moduleCat_range_eq_ker

set_option backward.isDefEq.respectTransparency false in
/-- The source of the map is `H²(G, I_L)`: if it vanishes, so does `H²(L/K)'`.
Catalogue: nt-con-h-2-l-k-the-image-of-the-local-brauer-groups-in-h-2-l-k. -/
theorem localBrauerImage_eq_bot_of_isZero (h : Limits.IsZero (groupCohomology ρ.ideleRep 2)) :
    ρ.localBrauerImage = ⊥ := by
  have := ModuleCat.subsingleton_of_isZero h
  rw [eq_bot_iff]
  rintro _ ⟨y, rfl⟩
  rw [Subsingleton.elim y 0]
  exact (Submodule.mem_bot _).2 (LinearMap.map_zero _)

/-- If `H³(G, L^×) = 0`, every class of `H²(L/K)` lies in `H²(L/K)'`.
Catalogue: nt-con-h-2-l-k-the-image-of-the-local-brauer-groups-in-h-2-l-k. -/
theorem localBrauerImage_eq_top_of_isZero
    (h : Limits.IsZero (groupCohomology (unitsRep K L) 3)) : ρ.localBrauerImage = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hx : x ∈ LinearMap.ker (groupCohomology.δ (ideleShortComplex_shortExact ρ) 2 3 rfl).hom :=
    (ModuleCat.subsingleton_of_isZero h).elim _ _
  exact (SetLike.ext_iff.1 (localBrauerImage_eq_ker_δ ρ) x).2 hx

/-- Supporting lemma (true of any range): every class coming
from `H²(Gal(L/K), I_L)` lies in `H²(L/K)'`. -/
theorem map_mem_localBrauerImage (y : groupCohomology ρ.ideleRep 2) :
    (groupCohomology.map (A := ρ.ideleRep) (MonoidHom.id _) ρ.ideleClassProj 2).hom y ∈
      ρ.localBrauerImage :=
  ⟨y, rfl⟩

/-- Supporting lemma (true of any submodule of `0`): for
`L = K`, `H²(K/K)'` is all of `H²(K/K) = 0`. -/
theorem localBrauerImage_self (ρ : IdeleGroup.GaloisAction K K) : ρ.localBrauerImage = ⊤ := by
  have := ModuleCat.subsingleton_of_isZero (ideleClassH2_self_isZero ρ)
  exact eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem _

end IdeleClass

/-- The trivial class of `Br(K_w)`, `w` archimedean, has invariant `0`.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem archimedeanInvariant_trivial {F : Type u} [Field F] :
    BrauerGroup.archimedeanInvariant (Quotient.mk _ (selfCSA F)) = 0 := by
  rw [BrauerGroup.archimedeanInvariant, if_pos rfl]

/-- A non-trivial class (for `K_w = ℝ`: the class of `ℍ`) has invariant `1/2`.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem archimedeanInvariant_of_ne {F : Type u} [Field F] (x : BrauerGroup.{u, u} F)
    (hx : x ≠ Quotient.mk _ (selfCSA F)) :
    BrauerGroup.archimedeanInvariant x = QuotientAddGroup.mk (2⁻¹ : ℚ) := by
  rw [BrauerGroup.archimedeanInvariant, if_neg hx]

/-- Archimedean invariants are killed by `2` (they lie in `½ℤ/ℤ`).
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem two_nsmul_archimedeanInvariant {F : Type u} [Field F] (x : BrauerGroup.{u, u} F) :
    2 • BrauerGroup.archimedeanInvariant x = 0 := by
  unfold BrauerGroup.archimedeanInvariant
  split_ifs
  · exact smul_zero _
  · rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨1, by rw [one_zsmul, nsmul_eq_mul]; norm_num⟩

variable {K : Type} [Field K] [NumberField K]

/-- The family with every component trivial. -/
def trivialFamily : LocalBrauerFamily K where
  inf _ := Quotient.mk _ (selfCSA _)
  fin _ := Quotient.mk _ (selfCSA _)
  finite_support := Set.finite_empty.subset fun _ hv => hv rfl

open scoped Classical in
/-- The family `β_v = b` at one finite place `v`, trivial elsewhere. -/
def finiteSingle (v : HeightOneSpectrum (𝓞 K)) (b : BrauerGroup.{0, 0} (v.adicCompletion K)) :
    LocalBrauerFamily K where
  inf _ := Quotient.mk _ (selfCSA _)
  fin := Function.update (fun u => Quotient.mk _ (selfCSA (u.adicCompletion K))) v b
  finite_support := (Set.finite_singleton v).subset fun u hu => by
    by_contra h
    exact hu (Function.update_of_ne h _ _)

open scoped Classical in
/-- The family `β_w = b` at one infinite place `w`, trivial elsewhere. -/
def infiniteSingle (w : InfinitePlace K) (b : BrauerGroup.{0, 0} w.Completion) :
    LocalBrauerFamily K where
  inf := Function.update (fun u => Quotient.mk _ (selfCSA u.Completion)) w b
  fin _ := Quotient.mk _ (selfCSA _)
  finite_support := Set.finite_empty.subset fun _ hv => hv rfl

/-- `⊕_v Br(K_v)` is a direct sum: a family has only finitely many non-trivial finite components.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem localBrauerFamily_finite_support (β : LocalBrauerFamily K) :
    {v | β.fin v ≠ Quotient.mk _ (selfCSA (v.adicCompletion K))}.Finite :=
  β.finite_support

/-- Degenerate: `Σ` of the trivial family is `0`.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem sumInvariants_trivial : (trivialFamily : LocalBrauerFamily K).sumInvariants = 0 := by
  simp only [LocalBrauerFamily.sumInvariants, trivialFamily, archimedeanInvariant_trivial,
    localInvariant_trivial, Finset.sum_const_zero, finsum_zero, add_zero]

/-- `Σ` of a class placed at one finite place `v` is its local invariant `inv_v`.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem sumInvariants_finiteSingle (v : HeightOneSpectrum (𝓞 K))
    (b : BrauerGroup.{0, 0} (v.adicCompletion K)) :
    (finiteSingle v b).sumInvariants =
      BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) b := by
  classical
  rw [LocalBrauerFamily.sumInvariants, finsum_eq_single _ v]
  · simp [finiteSingle, archimedeanInvariant_trivial]
  · intro u hu
    simp [finiteSingle, Function.update_of_ne hu, localInvariant_trivial]

/-- `Σ` of a class placed at one infinite place `w` is its archimedean invariant.
Catalogue: nt-con-the-sum-of-local-invariants-map-sigma-direct-sum-of-br-l-v-k. -/
theorem sumInvariants_infiniteSingle (w : InfinitePlace K) (b : BrauerGroup.{0, 0} w.Completion) :
    (infiniteSingle w b).sumInvariants = BrauerGroup.archimedeanInvariant b := by
  classical
  rw [LocalBrauerFamily.sumInvariants, Finset.sum_eq_single w]
  · simp [infiniteSingle, localInvariant_trivial]
  · intro u _ hu
    simp [infiniteSingle, Function.update_of_ne hu, archimedeanInvariant_trivial]
  · intro h
    exact absurd (Finset.mem_univ w) h

variable {H : Type*} [AddCommGroup H] {loc : LocalBrauerFamily K → H}

/-- `inv_K` of the class of a single local class `β_v` (trivial elsewhere) is
`inv_v(β_v)`.
Catalogue: nt-con-global-invariant-map. -/
theorem globalInvariant_finiteSingle (f : GlobalInvariantMap K H loc)
    (v : HeightOneSpectrum (𝓞 K)) (b : BrauerGroup.{0, 0} (v.adicCompletion K)) :
    f.toAddEquiv (loc (finiteSingle v b)) =
      BrauerGroup.localInvariant (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) b := by
  rw [f.map_loc, sumInvariants_finiteSingle]

/-- Non-vacuity: with `H = ℚ/ℤ` and `loc = Σ`, the identity is a global invariant map.
Catalogue: nt-con-global-invariant-map. -/
theorem globalInvariantMap_nonempty :
    Nonempty (GlobalInvariantMap K (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
      LocalBrauerFamily.sumInvariants) :=
  ⟨⟨AddEquiv.refl _, fun _ => rfl⟩⟩

/-- Uniqueness on the image of `loc`: two global invariant maps agree there.
Catalogue: nt-con-global-invariant-map. -/
theorem globalInvariant_unique (f g : GlobalInvariantMap K H loc) (β : LocalBrauerFamily K) :
    f.toAddEquiv (loc β) = g.toAddEquiv (loc β) := by
  rw [f.map_loc, g.map_loc]

variable {L : Type} [Field L] [NumberField L] [Algebra K L] (f : GlobalInvariantMap K H loc)
  (ρ : IdeleGroup.GaloisAction K L) (ι : ρ.ideleClassH2 →+ H)

/-- `inv_{L/K}(x) = Σ_v inv_v(β_v)` whenever `x ∈ H²(L/K)` inflates to the class of `(β_v)_v`.
Catalogue: nt-con-the-isomorphism-inv-l-k-h-l-k-1-n-z-z. -/
theorem relativeInvariant_of_eq_loc (x : ρ.ideleClassH2) (β : LocalBrauerFamily K)
    (hx : ι x = loc β) : f.relativeInvariant ρ ι x = β.sumInvariants := by
  rw [GlobalInvariantMap.relativeInvariant, AddMonoidHom.comp_apply, hx]
  exact f.map_loc β

/-- `inv_{L/K}` is injective when inflation `H²(L/K) → H²(Ω/K)` is.
Catalogue: nt-con-the-isomorphism-inv-l-k-h-l-k-1-n-z-z. -/
theorem relativeInvariant_injective (hι : Function.Injective ι) :
    Function.Injective (f.relativeInvariant ρ ι) :=
  f.toAddEquiv.injective.comp hι

/-- Degenerate: for `L = K`, `inv_{K/K} = 0`, `H²(K/K)` being `0`.
Catalogue: nt-con-the-isomorphism-inv-l-k-h-l-k-1-n-z-z. -/
theorem relativeInvariant_self (ρ : IdeleGroup.GaloisAction K K) (ι : ρ.ideleClassH2 →+ H) :
    f.relativeInvariant ρ ι = 0 := by
  have := ModuleCat.subsingleton_of_isZero (ideleClassH2_self_isZero ρ)
  ext x
  rw [Subsingleton.elim x 0, map_zero, AddMonoidHom.zero_apply]

/-- `inv_{L/K}(u_{L/K}) = 1/[L:K]` once some class has that invariant.
Catalogue: nt-def-fundamental-class-2. -/
theorem relativeInvariant_fundamentalClass
    (h : ∃ u, f.relativeInvariant ρ ι u = QuotientAddGroup.mk (finrank K L : ℚ)⁻¹) :
    f.relativeInvariant ρ ι (f.fundamentalClass ρ ι) = QuotientAddGroup.mk (finrank K L : ℚ)⁻¹ := by
  rw [GlobalInvariantMap.fundamentalClass, dif_pos h]
  exact h.choose_spec

/-- Uniqueness: for injective `inv_{L/K}`, any `u` with `inv_{L/K}(u) = 1/[L:K]` is `u_{L/K}`.
Catalogue: nt-def-fundamental-class-2. -/
theorem fundamentalClass_eq (hinj : Function.Injective (f.relativeInvariant ρ ι))
    (u : ρ.ideleClassH2)
    (hu : f.relativeInvariant ρ ι u = QuotientAddGroup.mk (finrank K L : ℚ)⁻¹) :
    f.fundamentalClass ρ ι = u :=
  hinj ((relativeInvariant_fundamentalClass f ρ ι ⟨u, hu⟩).trans hu.symm)

/-- Degenerate case: for `L = K` (`n = 1`), `inv_{K/K}(u_{K/K}) = 1/[K:K] mod ℤ` holds without
the existence hypothesis.
Catalogue: nt-def-fundamental-class-2. -/
theorem relativeInvariant_fundamentalClass_self (ρ : IdeleGroup.GaloisAction K K)
    (ι : ρ.ideleClassH2 →+ H) :
    f.relativeInvariant ρ ι (f.fundamentalClass ρ ι) =
      QuotientAddGroup.mk (finrank K K : ℚ)⁻¹ := by
  have := ModuleCat.subsingleton_of_isZero (ideleClassH2_self_isZero ρ)
  rw [Subsingleton.elim (f.fundamentalClass ρ ι) 0, map_zero, finrank_self, Nat.cast_one,
    inv_one, eq_comm, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_zmultiples 1

end GlobalInvariantSanity

end
